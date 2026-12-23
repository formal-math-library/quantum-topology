/-
Solutions of the surface relation that fix an element of the Lie algebra.
-/
import Canon.Lemmas.StatementNotions.SurfaceRelations.Count
import Canon.Lemmas.StatementNotions.SurfaceRelations.KillingIdeals

/-!
# Solutions of the surface relation with a common centraliser

Let the matrices `X i` over `K` solve the surface relation, as in `Count.lean`, and let all of them
commute with an element `z ≠ 0` of the Lie algebra `L`.  Then `K` has at most
`card ι * dim 𝔤 - dim L - 2` independent derivations.

The bound for a pair with a common centraliser can be lowered by one, unless the centraliser lies in
an ideal `S` of dimension three.  In that case a derivation moves `z` in `S`, and the derivations
that fix `z` move all `X i` in the centraliser of `z`.

## Main results

* `StatementNotions.SurfaceRelations.finrank_range_add_finrank_fixedPart_add_two_le_or`: the bound for
  a pair.
* `StatementNotions.SurfaceRelations.finrank_derivation_add_two_le_of_lieIdeal`: the count with an
  ideal of dimension three.
* `StatementNotions.SurfaceRelations.finrank_derivation_add_two_le`: the count.
-/

noncomputable section

open Module
open scoped commutatorElement

attribute [local instance 100] LieRing.ofAssociativeRing

namespace StatementNotions.SurfaceRelations

variable {N : ℕ} {k K : Type*} [Field k] [Field K] [CharZero K] [Algebra k K]
  {𝔤 : Submodule K (Matrix (Fin N) (Fin N) K)} {L : LieSubalgebra K (Matrix (Fin N) (Fin N) K)}
  [LieAlgebra.IsKilling K L]

/-- The bound `finrank_range_add_finrank_fixedPart_lt`, with one dimension less unless the
common centraliser lies in an ideal of dimension three. -/
theorem finrank_range_add_finrank_fixedPart_add_two_le_or (h : IsTangentPair k 𝔤 L)
    (X Y : GL (Fin N) K) (hX : ∀ D : Derivation k K K, logDerivative X D ∈ 𝔤)
    (hY : ∀ D : Derivation k K K, logDerivative Y D ∈ 𝔤)
    (hne : fixedPart L.toSubmodule X Y ≠ ⊥) :
    finrank K (LinearMap.range ((logDerivative (k := k) X).prod (logDerivative Y))) +
        finrank K (fixedPart L.toSubmodule X Y) + 2 ≤ 2 * finrank K 𝔤 ∨
      ∃ S : LieIdeal K L, finrank K S = 3 ∧
        ∀ w : L, w.1 ∈ fixedPart L.toSubmodule X Y → w ∈ S := by
  obtain ⟨E, _, _, _, _, z, hz, hzF, h1⟩ := exists_finrank_range_add_le h X Y hX hY hne
  have := isKilling_extendLie E L
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap K E).injective
  rcases finrank_range_add_two_le_or (R := k) (E := E) LinearMap.id (entrywise h.map_mem')
    (entrywise_smul _) (entrywise_lie _) hz (motion h.map_mem' z) fun D => rfl with h2 | ⟨h2, h3⟩
  · exact .inl (by omega)
  obtain ⟨S', hzS, hS'⟩ := exists_lieIdeal_finrank_eq_three h2 h3
  let f (y : L) : extendLie E L := ⟨y.1.map (algebraMap K E), Submodule.subset_span ⟨y, y.2, rfl⟩⟩
  let S : LieIdeal K L :=
    { carrier := {y | f y ∈ S'}
      add_mem' := fun {a b} ha hb => by
        have h4 : f (a + b) = f a + f b := Subtype.ext (Matrix.map_add _ (map_add _) _ _)
        exact (h4 ▸ S'.add_mem ha hb : _)
      zero_mem' := by
        have h4 : f 0 = 0 := Subtype.ext (Matrix.map_zero _ (map_zero _))
        exact (h4 ▸ S'.zero_mem : _)
      smul_mem' := fun c a ha => by
        have h4 : f (c • a) = algebraMap K E c • f a :=
          Subtype.ext (Matrix.ext fun i j => map_mul (algebraMap K E) c (a.1 i j))
        exact (h4 ▸ S'.smul_mem _ ha : _)
      lie_mem := fun {y c} hc => by
        have h4 : f ⁅y, c⁆ = ⁅f y, f c⁆ := Subtype.ext (by
          simp [f, Ring.lie_def, Matrix.map_sub, Matrix.map_mul])
        exact (h4 ▸ S'.lie_mem hc : _) }
  have hS (w : L) (hw : w.1 ∈ fixedPart L.toSubmodule X Y) : w ∈ S := by
    obtain ⟨D, hD⟩ := hzF w.1 hw
    have h4 : f w = entrywise h.map_mem' D z := Subtype.ext hD.symm
    exact (h4 ▸ derivation_mem_lieIdeal (entrywise h.map_mem' D) (entrywise_lie _ D) hzS : _)
  refine .inr ⟨S, le_antisymm ?_ ?_, hS⟩
  · have h4 := finrank_extendScalars E (S.toSubmodule.map L.toSubmodule.subtype)
    have h5 : extendScalars E (S.toSubmodule.map L.toSubmodule.subtype) ≤
        S'.toSubmodule.map (extendLie E L).toSubmodule.subtype := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      exact ⟨f y, hy, rfl⟩
    have h6 := Submodule.finrank_mono h5
    rw [h4, Submodule.finrank_map_subtype_eq, Submodule.finrank_map_subtype_eq] at h6
    exact h6.trans_eq hS'
  · obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    exact three_le_finrank_lieIdeal (z := ⟨y, hy.1⟩) (fun h4 => hy0 (congrArg Subtype.val h4))
      (hS _ hy)

/-- The count when the matrices fix an element of an ideal of dimension three. -/
theorem finrank_derivation_add_two_le_of_lieIdeal {ι : Type*} [Fintype ι] (h : IsTangentPair k 𝔤 L)
    (X : ι → GL (Fin N) K) (hX : ∀ i, ∀ D : Derivation k K K, logDerivative (X i) D ∈ 𝔤)
    (hXL : ∀ i, ∀ y ∈ L, ((X i)⁻¹).val * y * (X i).val ∈ L)
    (hinj : ∀ D : Derivation k K K, (∀ i, (X i).val.map D = 0) → D = 0) (hι : 4 ≤ Fintype.card ι)
    {c d : ι} (hne : c ≠ d)
    (hcd : ∀ D : Derivation k K K, (∀ i, i ≠ c → i ≠ d → (X i).val.map D = 0) →
      (⁅X c, X d⁆ : GL (Fin N) K).val.map D = 0)
    {S : LieIdeal K L} (hS : finrank K S = 3)
    (hcS : ∀ w : L, w.1 ∈ fixedPart L.toSubmodule (X c) (X d) → w ∈ S) {z : L} (hz : z ≠ 0)
    (hzX : ∀ i, (X i).val * z.1 = z.1 * (X i).val) :
    finrank K (Derivation k K K) + finrank K L + 2 ≤ Fintype.card ι * finrank K 𝔤 := by
  classical
  have hzS : z ∈ S := hcS z ⟨z.2, hzX c, hzX d⟩
  -- the complement of the ideal
  let f : S.killingCompl K L →ₗ⁅K⁆ Matrix (Fin N) (Fin N) K := L.incl.comp (S.killingCompl K L).incl
  have hf : Function.Injective f := Subtype.val_injective.comp Subtype.val_injective
  have hL' : LieAlgebra.IsKilling K f.range := by
    have := isKilling_lieIdeal (S.killingCompl K L)
    exact LieAlgebra.isKilling_of_equiv (LieEquiv.ofInjective f hf)
  let C := 𝔤 ⊓ LinearMap.ker (LinearMap.mulLeft K z.1 - LinearMap.mulRight K z.1)
  have hC := finrank_commutant_add_le h.le z
  have hR := two_le_finrank_range_ad (E := K) hz
  have hfin : FiniteDimensional K (Derivation k K K) := by
    refine FiniteDimensional.of_injective (LinearMap.pi fun i => logDerivative (k := k) (X i))
      ((injective_iff_map_eq_zero _).2 fun D hD => hinj D fun i => ?_)
    exact logDerivative_eq_zero_iff.1 (congrFun hD i)
  -- the derivatives of the fixed element
  let p := motion h.map_mem z
  have hp : finrank K (LinearMap.range p) ≤ 3 := by
    rw [← hS]
    refine Submodule.finrank_mono (t := S.toSubmodule) ?_
    rintro _ ⟨D, rfl⟩
    exact derivation_mem_lieIdeal (entrywise h.map_mem D) (entrywise_lie _ D) hzS
  have hpC (D : LinearMap.ker p) (i : ι) : logDerivative (X i) D.1 ∈ C :=
    ⟨hX i _, sub_eq_zero.2 (commute_logDerivative (hzX i) (congrArg Subtype.val D.2))⟩
  -- the derivatives of the matrices
  let s : Finset ι := {c, d}
  let q : LinearMap.ker p →ₗ[K] {i // i ∉ s} → C := LinearMap.pi fun i =>
    ((logDerivative (k := k) (X i)).domRestrict (LinearMap.ker p)).codRestrict C fun D => hpC D i
  let v := ((logDerivative (k := k) (X c)).prod (logDerivative (X d))).comp
    ((LinearMap.ker p).subtype.comp (LinearMap.ker q).subtype)
  have h0 (D : LinearMap.ker q) (i : ι) (hc : i ≠ c) (hd : i ≠ d) : (X i).val.map D.1.1 = 0 :=
    logDerivative_eq_zero_iff.1 (congrArg Subtype.val (congrFun D.2 ⟨i, by simp [s, hc, hd]⟩))
  have hv : Function.Injective v := (injective_iff_map_eq_zero _).2 fun D hD => by
    refine Subtype.ext (Subtype.ext (hinj _ fun i => ?_))
    by_cases hc : i = c
    · exact hc ▸ logDerivative_eq_zero_iff.1 (congrArg Prod.fst hD)
    by_cases hd : i = d
    · exact hd ▸ logDerivative_eq_zero_iff.1 (congrArg Prod.snd hD)
    exact h0 D i hc hd
  have hle : f.range.toSubmodule ≤ C := by
    rintro _ ⟨w, rfl⟩
    exact ⟨h.le w.1.2, congrArg Subtype.val (lie_eq_zero_of_mem_killingCompl hzS w.2)⟩
  have hconj (i : ι) (y) (hy : y ∈ f.range) : ((X i)⁻¹).val * y * (X i).val ∈ f.range := by
    obtain ⟨e, he⟩ := exists_conjugation (X i) (hXL i)
    obtain ⟨w, rfl⟩ := hy
    refine ⟨⟨e w.1, equiv_mem_killingCompl hS hz hzS (Subtype.ext ?_) w.2⟩, he w.1⟩
    rw [he, mul_assoc, ← hzX i, ← mul_assoc, (X i).inv_mul, one_mul]
  have h1 := finrank_add_finrank_le hle (X c) (X d) (hconj c) (hconj d) (LinearMap.range v) <| by
    rintro _ ⟨D, rfl⟩
    exact ⟨hpC D.1 c, hpC D.1 d, logDerivative_of_commutator (hcd _ (h0 D))⟩
  have h2 : fixedPart f.range.toSubmodule (X c) (X d) = ⊥ := (Submodule.eq_bot_iff _).2 <| by
    rintro _ ⟨⟨w, rfl⟩, h2, h3⟩
    exact congrArg Subtype.val ((LieSubmodule.mem_bot _).1
      ((LieIdeal.isCompl_killingCompl S).disjoint.le_bot ⟨hcS w.1 ⟨w.1.2, h2, h3⟩, w.2⟩))
  have h3 := Submodule.finrank_add_eq_of_isCompl
    (LieSubmodule.isCompl_toSubmodule.2 (LieIdeal.isCompl_killingCompl S))
  have h4 : finrank K (S.killingCompl K L) = finrank K f.range :=
    (LieEquiv.ofInjective f hf).toLinearEquiv.finrank_eq
  have h5 := p.finrank_range_add_finrank_ker
  have h6 := q.finrank_range_add_finrank_ker
  have h7 := Submodule.finrank_le (LinearMap.range q)
  rw [LinearMap.finrank_range_of_inj hv, h2, finrank_bot] at h1
  rw [finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_subtype_compl,
    smul_eq_mul, Fintype.card_coe, Finset.card_pair hne] at h7
  have h8 : (Fintype.card ι - 2) * finrank K C + 2 * finrank K C =
      Fintype.card ι * finrank K C := by
    rw [← add_mul, Nat.sub_add_cancel (by lia)]
  have h9 : Fintype.card ι * (finrank K C + 2) ≤ Fintype.card ι * finrank K 𝔤 :=
    Nat.mul_le_mul_left _ ((Nat.add_le_add_left hR _).trans hC)
  rw [mul_add] at h9
  change finrank K S + finrank K (S.killingCompl K L) = finrank K L at h3
  omega

/-- **The count when all matrices fix an element of the Lie algebra.** -/
theorem finrank_derivation_add_two_le {ι : Type*} [Fintype ι] (h : IsTangentPair k 𝔤 L)
    (X : ι → GL (Fin N) K) (hX : ∀ i, ∀ D : Derivation k K K, logDerivative (X i) D ∈ 𝔤)
    (hXL : ∀ i, ∀ y ∈ L, ((X i)⁻¹).val * y * (X i).val ∈ L)
    (hinj : ∀ D : Derivation k K K, (∀ i, (X i).val.map D = 0) → D = 0)
    {a b c d : ι} (hne : Function.Injective ![a, b, c, d])
    (hab : ∀ D : Derivation k K K, (∀ i, i ≠ a → i ≠ b → (X i).val.map D = 0) →
      (⁅X a, X b⁆ : GL (Fin N) K).val.map D = 0)
    (hcd : ∀ D : Derivation k K K, (∀ i, i ≠ c → i ≠ d → (X i).val.map D = 0) →
      (⁅X c, X d⁆ : GL (Fin N) K).val.map D = 0)
    {z : L} (hz : z ≠ 0) (hzX : ∀ i, (X i).val * z.1 = z.1 * (X i).val) :
    finrank K (Derivation k K K) + finrank K L + 2 ≤ Fintype.card ι * finrank K 𝔤 := by
  have hF (i j : ι) : fixedPart L.toSubmodule (X i) (X j) ≠ ⊥ := fun h0 =>
    hz (Subtype.ext ((Submodule.eq_bot_iff _).1 h0 z.1 ⟨z.2, hzX i, hzX j⟩))
  rcases finrank_range_add_finrank_fixedPart_add_two_le_or h (X c) (X d) (hX c) (hX d) (hF c d)
    with h1 | ⟨S, hS, hcS⟩
  · have h2 := finrank_range_add_finrank_fixedPart_lt h (X a) (X b) (hX a) (hX b) (hF a b)
    have h3 := finrank_derivation_add_le_of_pairs h.le X hX hXL hinj hne hcd
    have h4 := finrank_derivation_add_le_of_pairs h.le X hX hXL hinj (injective_swap_pairs hne) hab
    omega
  · have hι := Fintype.card_le_of_injective _ hne
    rw [Fintype.card_fin] at hι
    exact finrank_derivation_add_two_le_of_lieIdeal h X hX hXL hinj hι
      (hne.ne (show (2 : Fin 4) ≠ 3 by decide)) hcd hS hcS hz hzX

end StatementNotions.SurfaceRelations
