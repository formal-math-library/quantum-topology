import Canon.NumberTheory.FunctionField.WeilGroup
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Baire.LocallyCompactRegular

noncomputable section

open FiniteField Polynomial CategoryTheory

namespace FiniteField

variable (k : Type*) [Field k] [Fintype k]

/-- The arithmetic Frobenius of an algebraically closed `Ω ⊇ F_q` has infinite order. -/
theorem frobeniusAlgEquivOfAlgebraic_not_isOfFinOrder (Ω : Type*) [Field Ω] [Algebra k Ω]
    [Algebra.IsAlgebraic k Ω] [IsAlgClosed Ω] :
    ¬IsOfFinOrder (frobeniusAlgEquivOfAlgebraic k Ω) := by
  rw [isOfFinOrder_iff_pow_eq_one]
  rintro ⟨n, hn, h⟩
  refine Set.infinite_univ (α := Ω) ((finite_setOfPred_isRoot
    (X_pow_card_pow_sub_X_ne_zero Ω (p := Fintype.card k) hn.ne' Fintype.one_lt_card)).subset
    fun x _ => ?_)
  have hx := DFunLike.congr_fun h x
  rw [AlgEquiv.coe_pow, coe_frobeniusAlgEquivOfAlgebraic_iterate, AlgEquiv.one_apply] at hx
  simp only [IsRoot.def, eval_sub, eval_pow, eval_X, Set.mem_ofPred_eq, hx, sub_self]

/-- The geometric Frobenius of an algebraically closed `Ω ⊇ F_q` has infinite order. -/
theorem geomFrobenius_not_isOfFinOrder (Ω : Type*) [Field Ω] [Algebra k Ω]
    [Algebra.IsAlgebraic k Ω] [IsAlgClosed Ω] : ¬IsOfFinOrder (geomFrobenius k Ω) := by
  rw [geomFrobenius, isOfFinOrder_inv_iff]
  exact frobeniusAlgEquivOfAlgebraic_not_isOfFinOrder k Ω

/-- `Gal(F̄_q/F_q)` is uncountable (Baire category in the compact Hausdorff Krull topology). -/
theorem not_countable_gal_algebraicClosure : ¬Countable Gal(AlgebraicClosure k/k) := by
  intro hc
  have : T2Space Gal(AlgebraicClosure k/k) := krullTopology_t2
  obtain ⟨g, hg⟩ := nonempty_interior_of_iUnion_of_closed
    (f := fun g : Gal(AlgebraicClosure k/k) => ({g} : Set Gal(AlgebraicClosure k/k)))
    (fun _ => isClosed_singleton) (Set.iUnion_of_singleton _)
  have hopen : IsOpen ({g} : Set Gal(AlgebraicClosure k/k)) := by
    rw [← hg.subset_singleton_iff.mp interior_subset]
    exact isOpen_interior
  have h1 : IsOpen ({1} : Set Gal(AlgebraicClosure k/k)) := by
    have := hopen.preimage (continuous_const_mul g)
    rwa [Set.preimage_mul_left_singleton, inv_mul_cancel] at this
  have := discreteTopology_of_isOpen_singleton_one h1
  have := finite_of_compact_of_discrete (X := Gal(AlgebraicClosure k/k))
  exact frobeniusAlgEquivOfAlgebraic_not_isOfFinOrder k (AlgebraicClosure k)
    (isOfFinOrder_of_finite _)

/-- A cyclic group `⟨g⟩` is countable. -/
theorem countable_zpowers {G : Type*} [Group G] (g : G) : Countable (Subgroup.zpowers g) :=
  Function.Surjective.countable
    (f := fun n : ℤ => (⟨g ^ n, Subgroup.zpow_mem_zpowers g n⟩ : Subgroup.zpowers g)) fun x => by
      obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp x.2
      exact ⟨n, Subtype.ext hn⟩

/-- The range of a homomorphism out of `ℤ` is countable. -/
theorem countable_range_zpowersHom {G : Type*} [Group G] (g : G) :
    Countable (zpowersHom G g).range := by
  have : Countable (Multiplicative ℤ) := inferInstanceAs (Countable ℤ)
  exact Function.Surjective.countable (zpowersHom G g).rangeRestrict_surjective

/-- `W(F̄_q/F_q) ≠ Gal(F̄_q/F_q)`: the Weil group is a proper (countable) subgroup. -/
theorem weilGroup_algebraicClosure_ne_top : weilGroup k (AlgebraicClosure k) ≠ ⊤ := by
  intro h
  apply not_countable_gal_algebraicClosure k
  have : Countable (weilGroup k (AlgebraicClosure k)) := countable_zpowers _
  exact Function.Surjective.countable
    (f := fun x : weilGroup k (AlgebraicClosure k) => (x : Gal(AlgebraicClosure k/k)))
    fun σ => ⟨⟨σ, by rw [h]; exact Subgroup.mem_top σ⟩, rfl⟩

/-- `W(F̄_q/F_q)` is infinite (it is `ℤ`, not a finite cyclic group). -/
theorem weilGroup_algebraicClosure_infinite : Infinite (weilGroup k (AlgebraicClosure k)) :=
  Infinite.of_injective
    (fun n : ℤ => (⟨geomFrobenius k (AlgebraicClosure k) ^ n, Subgroup.zpow_mem_zpowers _ n⟩ :
      weilGroup k (AlgebraicClosure k))) fun _ _ h =>
    injective_zpow_iff_not_isOfFinOrder.mpr
      (geomFrobenius_not_isOfFinOrder k (AlgebraicClosure k)) (congrArg Subtype.val h)

/-- The arithmetic Frobenius `x ↦ x^q` lies in `W(Ω/F_q)` (as `F⁻¹`). -/
theorem frobeniusAlgEquivOfAlgebraic_mem_weilGroup (Ω : Type*) [Field Ω] [Algebra k Ω]
    [Algebra.IsAlgebraic k Ω] : frobeniusAlgEquivOfAlgebraic k Ω ∈ weilGroup k Ω := by
  have h : frobeniusAlgEquivOfAlgebraic k Ω = geomFrobenius k Ω ^ (-1 : ℤ) := by
    rw [zpow_neg_one, geomFrobenius, inv_inv]
  rw [h]
  exact Subgroup.zpow_mem_zpowers _ _

end FiniteField

namespace Field

variable (k K Ks : Type*) [Field k] [Fintype k] [Field K] [Field Ks] [Algebra k K] [Algebra K Ks]
  [Algebra k Ks] [IsScalarTower k K Ks]

/-- `F = φ⁻¹`, so `F^{-1}` is the arithmetic Frobenius. -/
theorem zpowersHom_geomFrobenius_neg_one (Ω : Type*) [Field Ω] [Algebra k Ω]
    [Algebra.IsAlgebraic k Ω] :
    zpowersHom _ (geomFrobenius k Ω) (Multiplicative.ofAdd (-1)) =
      frobeniusAlgEquivOfAlgebraic k Ω := by
  rw [zpowersHom_apply, toAdd_ofAdd, zpow_neg_one, geomFrobenius, inv_inv]

/-- If `σ` acts on the constants as `x ↦ x^q`, its image in `Gal(k̄/k)` is the arithmetic
Frobenius. -/
theorem constantFieldRestriction_eq_frobenius (σ : Gal(Ks/K))
    (hσ : ∀ x ∈ algebraicClosure k Ks, σ x = x ^ Fintype.card k) :
    constantFieldRestriction k K Ks σ = frobeniusAlgEquivOfAlgebraic k (algebraicClosure k Ks) := by
  refine AlgEquiv.ext fun x => Subtype.ext ?_
  simp only [coe_frobeniusAlgEquivOfAlgebraic, IntermediateField.coe_pow]
  exact hσ x x.2

/-- An element of `Gal(Ks/K)` acting on the constants `k̄` as the arithmetic Frobenius lies in
the Weil group. -/
theorem mem_weilGroup_of_forall_constant (σ : Gal(Ks/K))
    (hσ : ∀ x ∈ algebraicClosure k Ks, σ x = x ^ Fintype.card k) : σ ∈ weilGroup k K Ks :=
  Subgroup.mem_comap.mpr (MonoidHom.mem_range.mpr ⟨Multiplicative.ofAdd (-1), by
    rw [zpowersHom_geomFrobenius_neg_one, constantFieldRestriction_eq_frobenius k K Ks σ hσ]⟩)

/-- For `K = F_q` and `Ks = F̄_q`, the Weil group is a proper subgroup of `Gal(F̄_q/F_q)`. -/
theorem weilGroup_finiteField_ne_top : weilGroup k k (AlgebraicClosure k) ≠ ⊤ := by
  intro h
  apply FiniteField.not_countable_gal_algebraicClosure k
  have hinj : Function.Injective (constantFieldRestriction k k (AlgebraicClosure k)) := by
    intro σ τ hστ
    refine AlgEquiv.ext fun x => ?_
    have hx : x ∈ algebraicClosure k (AlgebraicClosure k) :=
      mem_algebraicClosure_iff'.2 (Algebra.IsIntegral.isIntegral x)
    exact congrArg Subtype.val (DFunLike.congr_fun hστ ⟨x, hx⟩)
  have hmem : ∀ σ : Gal(AlgebraicClosure k/k), constantFieldRestriction k k (AlgebraicClosure k) σ ∈
      (zpowersHom _ (geomFrobenius k (algebraicClosure k (AlgebraicClosure k)))).range :=
    fun σ => Subgroup.mem_comap.mp (show σ ∈ weilGroup k k (AlgebraicClosure k) by
      rw [h]; exact Subgroup.mem_top σ)
  have := FiniteField.countable_range_zpowersHom
    (geomFrobenius k (algebraicClosure k (AlgebraicClosure k)))
  exact Function.Injective.countable
    (f := fun σ => (⟨_, hmem σ⟩ : (zpowersHom _ (geomFrobenius k
      (algebraicClosure k (AlgebraicClosure k)))).range))
    fun σ τ e => hinj (congrArg Subtype.val e)

/-- Deligne's degree recovers the Frobenius power: `F^{deg w} = ρ(w)`. -/
theorem zpowersHom_weilDegree {Ω : Type*} [Field Ω] [Algebra k Ω] [Algebra.IsAlgebraic k Ω]
    [IsAlgClosed Ω] {G : Type*} [Group G] (ρ : G →* Gal(Ω/k))
    (x : (zpowersHom Gal(Ω/k) (geomFrobenius k Ω)).range.comap ρ) :
    zpowersHom _ (geomFrobenius k Ω) (ρ.weilDegree x) = ρ x := by
  rw [MonoidHom.weilDegree]
  generalize_proofs hinj
  exact congrArg Subtype.val (MulEquiv.apply_symm_apply (MonoidHom.ofInjective hinj) _)

/-- Frenkel's `ν` takes the value `1` on an element acting on `k̄` as the arithmetic Frobenius
(Deligne's `deg` takes `-1` there). -/
theorem weilArithDegree_of_forall_constant [IsAlgClosed (algebraicClosure k Ks)] (σ : Gal(Ks/K))
    (hσ : ∀ x ∈ algebraicClosure k Ks, σ x = x ^ Fintype.card k) :
    weilArithDegree k K Ks ⟨σ, mem_weilGroup_of_forall_constant k K Ks σ hσ⟩ =
      Multiplicative.ofAdd 1 := by
  have hinj : Function.Injective (zpowersHom _ (geomFrobenius k (algebraicClosure k Ks))) :=
    fun a b hab => Multiplicative.toAdd.injective
      (injective_zpow_iff_not_isOfFinOrder.mpr (FiniteField.geomFrobenius_not_isOfFinOrder k _)
        (by simpa only [zpowersHom_apply] using hab))
  have h1 : zpowersHom _ (geomFrobenius k (algebraicClosure k Ks))
      ((constantFieldRestriction k K Ks).weilDegree
        ⟨σ, mem_weilGroup_of_forall_constant k K Ks σ hσ⟩) = constantFieldRestriction k K Ks σ :=
    zpowersHom_weilDegree k _ _
  rw [constantFieldRestriction_eq_frobenius k K Ks σ hσ,
    ← zpowersHom_geomFrobenius_neg_one] at h1
  exact (congrArg (·⁻¹) (hinj h1)).trans rfl

omit [Fintype k] in
/-- The hypothesis of `weilArithDegree` holds at `Ks = F̄_q`: the constants of `F̄_q` (all of it)
form an algebraically closed field. -/
theorem isAlgClosed_algebraicClosure_algebraicClosure :
    IsAlgClosed (algebraicClosure k (AlgebraicClosure k)) :=
  IsAlgClosure.isAlgClosed k

attribute [local instance] isAlgClosed_algebraicClosure_algebraicClosure

/-- At `K = F_q`, `Ks = F̄_q` (where `IsAlgClosed` of the constants is discharged above), Frenkel's
`ν` sends the arithmetic Frobenius `x ↦ x^q` of `F̄_q` to `1`. -/
theorem weilArithDegree_frobenius_algebraicClosure :
    weilArithDegree k k (AlgebraicClosure k)
      ⟨frobeniusAlgEquivOfAlgebraic k (AlgebraicClosure k),
        mem_weilGroup_of_forall_constant k k _ _ fun x _ => by
          rw [coe_frobeniusAlgEquivOfAlgebraic]⟩ = Multiplicative.ofAdd 1 :=
  weilArithDegree_of_forall_constant k k _ _ fun x _ => by rw [coe_frobeniusAlgEquivOfAlgebraic]

variable {k K Ks} {Kv Kvs : Type*} [Field Kv] [Field Kvs] [Algebra K Kv] [Algebra Kv Kvs]
  [Algebra K Kvs] [IsScalarTower K Kv Kvs] [IsSepClosure K Ks]

/-- `g = σ⁻¹τσ` intertwines: `σ (g x) = τ (σ x)`. -/
theorem galoisMapOfEmbedding_apply (σ : Ks →ₐ[K] Kvs) (τ : Gal(Kvs/Kv)) (x : Ks) :
    σ (galoisMapOfEmbedding σ τ x) = τ (σ x) := by
  let _ : Algebra Ks Kvs := σ.toRingHom.toAlgebra
  have : IsScalarTower K Ks Kvs := IsScalarTower.of_algebraMap_eq fun x => (σ.commutes x).symm
  exact AlgEquiv.restrictNormal_commutes (AlgEquiv.restrictScalarsHom (S := Kv) (A := Kvs) K τ) Ks x

/-- For `K_v = K`, `K_v^s = Ks` and `σ = id`, the map `Gal(Ks/K) → Gal(Ks/K)` is the identity. -/
theorem galoisMapOfEmbedding_id (τ : Gal(Ks/K)) :
    galoisMapOfEmbedding (Kv := K) (AlgHom.id K Ks) τ = τ :=
  AlgEquiv.ext fun x => galoisMapOfEmbedding_apply (AlgHom.id K Ks) τ x

/-- For `σ = id`, the Weil-group map `W_K → W_K` is the identity. -/
theorem weilGroupMapOfEmbedding_id (τ : weilGroup k K Ks) :
    weilGroupMapOfEmbedding (Kv := K) (AlgHom.id K Ks) τ = τ :=
  Subtype.ext (galoisMapOfEmbedding_id _)

variable [Algebra k Kv] [Algebra k Kvs] [IsScalarTower k Kv Kvs] [IsScalarTower k K Kvs]

omit [IsSepClosure K Ks] in
variable (k) in
/-- The map of constants `k̄ ⊆ Ks → k̄_v ⊆ K_v^s` induced by `σ`. -/
def constantsMap (σ : Ks →ₐ[K] Kvs) : algebraicClosure k Ks → algebraicClosure k Kvs :=
  fun x => ⟨σ x, (map_mem_algebraicClosure_iff (σ.restrictScalars k)).2 x.2⟩

omit [Fintype k] [IsSepClosure K Ks] in
theorem constantsMap_injective (σ : Ks →ₐ[K] Kvs) : Function.Injective (constantsMap k σ) :=
  fun _ _ h => Subtype.ext (σ.toRingHom.injective (congrArg Subtype.val h))

omit [IsSepClosure K Ks] in
theorem constantsMap_frobenius (σ : Ks →ₐ[K] Kvs) : Function.Semiconj (constantsMap k σ)
    (frobeniusAlgEquivOfAlgebraic k (algebraicClosure k Ks))
    (frobeniusAlgEquivOfAlgebraic k (algebraicClosure k Kvs)) := by
  intro x
  simp only [coe_frobeniusAlgEquivOfAlgebraic]
  apply Subtype.ext
  show σ ((x ^ Fintype.card k : algebraicClosure k Ks) : Ks) =
    ((constantsMap k σ x ^ Fintype.card k : algebraicClosure k Kvs) : Kvs)
  rw [IntermediateField.coe_pow, IntermediateField.coe_pow, map_pow]
  rfl

omit [IsSepClosure K Ks] in
theorem constantsMap_geomFrobenius_zpow (σ : Ks →ₐ[K] Kvs) (m : ℤ) :
    Function.Semiconj (constantsMap k σ) ⇑(geomFrobenius k (algebraicClosure k Ks) ^ m)
      ⇑(geomFrobenius k (algebraicClosure k Kvs) ^ m) := by
  have hF : Function.Semiconj (constantsMap k σ) (geomFrobenius k (algebraicClosure k Ks))
      (geomFrobenius k (algebraicClosure k Kvs)) :=
    (constantsMap_frobenius σ).inverses_right
      (AlgEquiv.apply_symm_apply (frobeniusAlgEquivOfAlgebraic k _))
      (AlgEquiv.symm_apply_apply (frobeniusAlgEquivOfAlgebraic k _))
  have hpow : ∀ j : ℕ, Function.Semiconj (constantsMap k σ)
      ⇑(geomFrobenius k (algebraicClosure k Ks) ^ j)
      ⇑(geomFrobenius k (algebraicClosure k Kvs) ^ j) := fun j => by
    rw [AlgEquiv.coe_pow, AlgEquiv.coe_pow]
    exact hF.iterate_right j
  rcases m with j | j
  · exact hpow j
  · rw [zpow_negSucc, zpow_negSucc]
    exact (hpow (j + 1)).inverses_right
      (AlgEquiv.apply_symm_apply (geomFrobenius k (algebraicClosure k Ks) ^ (j + 1)))
      (AlgEquiv.symm_apply_apply (geomFrobenius k (algebraicClosure k Kvs) ^ (j + 1)))

omit [Fintype k] in
theorem constantsMap_galoisMapOfEmbedding (σ : Ks →ₐ[K] Kvs) (τ : Gal(Kvs/Kv)) :
    Function.Semiconj (constantsMap k σ)
      (constantFieldRestriction k K Ks (galoisMapOfEmbedding σ τ))
      (constantFieldRestriction k Kv Kvs τ) := fun y =>
  Subtype.ext (galoisMapOfEmbedding_apply σ τ y)

/-- The image of the local Weil group under `τ ↦ σ⁻¹τσ` lies in the global Weil group (proved
here independently of the membership proof inside `weilGroupMapOfEmbedding`). -/
theorem weilGroupMapOfEmbedding_mem (σ : Ks →ₐ[K] Kvs) (τ : weilGroup k Kv Kvs) :
    galoisMapOfEmbedding σ (τ : Gal(Kvs/Kv)) ∈ weilGroup k K Ks := by
  obtain ⟨n, hn⟩ := MonoidHom.mem_range.mp (Subgroup.mem_comap.mp τ.2)
  refine Subgroup.mem_comap.mpr (MonoidHom.mem_range.mpr ⟨n, AlgEquiv.ext fun x =>
    constantsMap_injective (k := k) σ ?_⟩)
  rw [zpowersHom_apply] at hn ⊢
  have h := constantsMap_galoisMapOfEmbedding (k := k) σ (τ : Gal(Kvs/Kv)) x
  rw [← hn] at h
  exact (constantsMap_geomFrobenius_zpow σ (Multiplicative.toAdd n) x).trans h.symm

end Field

namespace Ideal

open scoped Pointwise

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B] [Algebra.IsIntegral A B]
  (p : Ideal A) [p.IsMaximal] [Fintype (A ⧸ p)] (P : Ideal B) [P.IsMaximal] [P.LiesOver p]
  (G : Type*) [Group G] [MulSemiringAction G B] [SMulCommClass G A B]

/-- An element of the decomposition group acting on `B/P` as `x ↦ x^q` (an arithmetic Frobenius at
`P`) lies in the Weil group at `P`. -/
theorem mem_weilGroup_of_isArithFrob (g : G) (hg : g ∈ MulAction.stabilizer G P)
    (hfrob : ∀ b : B, g • b - b ^ Fintype.card (A ⧸ p) ∈ P) : g ∈ weilGroup p P G := by
  let _ : Field (A ⧸ p) := Ideal.Quotient.field p
  let _ : Field (B ⧸ P) := Ideal.Quotient.field P
  refine Subgroup.mem_map.mpr ⟨⟨g, hg⟩, ?_, rfl⟩
  refine Subgroup.mem_comap.mpr (MonoidHom.mem_range.mpr ⟨Multiplicative.ofAdd (-1), ?_⟩)
  rw [Field.zpowersHom_geomFrobenius_neg_one]
  refine AlgEquiv.ext fun b => ?_
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
  simp only [coe_frobeniusAlgEquivOfAlgebraic]
  show Ideal.Quotient.mk P b ^ Fintype.card (A ⧸ p) = Ideal.Quotient.mk P (g • b)
  rw [← map_pow]
  exact (Ideal.Quotient.eq.mpr (hfrob b)).symm

/-- The Weil group at `P` lies in the decomposition group of `P`. -/
theorem weilGroup_le_stabilizer : weilGroup p P G ≤ MulAction.stabilizer G P :=
  Subgroup.map_subtype_le _

section FiniteField

variable (k : Type*) [Field k] [Fintype k]

/-- The residue field `k ⧸ ⊥ ≅ k` of the finite field `k` is finite (helper instance). -/
abbrev fintypeQuotientBot : Fintype (k ⧸ (⊥ : Ideal k)) :=
  Fintype.ofEquiv k (RingEquiv.quotientBot k).symm.toEquiv

omit [Fintype k] in
/-- `⊥` of `F̄_q` lies over `⊥` of `F_q` (helper instance). -/
theorem bot_liesOver_bot_algebraicClosure :
    (⊥ : Ideal (AlgebraicClosure k)).LiesOver (⊥ : Ideal k) :=
  ⟨(Ideal.comap_bot_of_injective _ (algebraMap k (AlgebraicClosure k)).injective).symm⟩

attribute [local instance] fintypeQuotientBot bot_liesOver_bot_algebraicClosure Ideal.bot_isMaximal

/-- The Weil group is not the decomposition group: for `A = F_q`, `B = F̄_q`, `P = ⊥` and
`G = Gal(F̄_q/F_q)` the decomposition group is all of `G` (uncountable), while the Weil group maps
injectively into `⟨F⟩ ≅ ℤ` (countable). -/
theorem weilGroup_bot_algebraicClosure_ne_stabilizer :
    weilGroup (⊥ : Ideal k) (⊥ : Ideal (AlgebraicClosure k)) Gal(AlgebraicClosure k/k) ≠
      MulAction.stabilizer Gal(AlgebraicClosure k/k) (⊥ : Ideal (AlgebraicClosure k)) := by
  intro h
  apply FiniteField.not_countable_gal_algebraicClosure k
  let _ : Field (k ⧸ (⊥ : Ideal k)) := Ideal.Quotient.field _
  let _ : Field (AlgebraicClosure k ⧸ (⊥ : Ideal (AlgebraicClosure k))) := Ideal.Quotient.field _
  have hstab : ∀ g : Gal(AlgebraicClosure k/k),
      g ∈ MulAction.stabilizer Gal(AlgebraicClosure k/k) (⊥ : Ideal (AlgebraicClosure k)) :=
    fun g => by simp [MulAction.mem_stabilizer_iff]
  have hmem : ∀ g : Gal(AlgebraicClosure k/k),
      Quotient.stabilizerHom ⊥ ⊥ _ ⟨g, hstab g⟩ ∈ (zpowersHom _ (geomFrobenius (k ⧸ (⊥ : Ideal k))
        (AlgebraicClosure k ⧸ (⊥ : Ideal (AlgebraicClosure k))))).range := fun g => by
    obtain ⟨s, hs, hsg⟩ := Subgroup.mem_map.mp (show g ∈ weilGroup ⊥ ⊥ _ by rw [h]; exact hstab g)
    obtain rfl : s = ⟨g, hstab g⟩ := Subtype.ext hsg
    exact hs
  have := FiniteField.countable_range_zpowersHom (geomFrobenius (k ⧸ (⊥ : Ideal k))
    (AlgebraicClosure k ⧸ (⊥ : Ideal (AlgebraicClosure k))))
  refine Function.Injective.countable (f := fun g => (⟨_, hmem g⟩ : (zpowersHom _
    (geomFrobenius (k ⧸ (⊥ : Ideal k))
      (AlgebraicClosure k ⧸ (⊥ : Ideal (AlgebraicClosure k))))).range))
    fun g g' e => AlgEquiv.ext fun b => ?_
  have hb := DFunLike.congr_fun (congrArg Subtype.val e) (Ideal.Quotient.mk ⊥ b)
  simp only [Quotient.stabilizerHom_apply] at hb
  simpa [Ideal.Quotient.eq, sub_eq_zero] using hb

end FiniteField

end Ideal

namespace MonoidHom

variable {k : Type*} [Field k] [Fintype k] {Ω : Type*} [Field Ω] [Algebra k Ω]
  [Algebra.IsAlgebraic k Ω] {G : Type*} [Group G]

/-- `X^discr` has exactly one vertex (it is connected, a classifying space). -/
theorem discreteWeilClassifyingSpace_subsingleton_vertices (ρ : G →* Gal(Ω/k)) :
    Subsingleton (ρ.discreteWeilClassifyingSpace.obj (Opposite.op (SimplexCategory.mk 0))) :=
  ⟨fun _ _ => ComposableArrows.ext₀ rfl⟩

/-- For `X₀ = Spec F_q` (`ρ = id`), `X^discr` has countably many edges (one per element of
`W(F̄_q/F_q) ≅ ℤ`), whereas `B Gal(F̄_q/F_q)` has uncountably many. -/
theorem discreteWeilClassifyingSpace_id_countable_edges (k : Type) [Field k] [Fintype k] :
    Countable ((MonoidHom.id Gal(AlgebraicClosure k/k)).discreteWeilClassifyingSpace.obj
      (Opposite.op (SimplexCategory.mk 1))) := by
  have := FiniteField.countable_range_zpowersHom (geomFrobenius k (AlgebraicClosure k))
  have : Countable (MonoidHom.id Gal(AlgebraicClosure k/k)).weilGroup :=
    Function.Injective.countable
      (f := fun x : (MonoidHom.id Gal(AlgebraicClosure k/k)).weilGroup =>
        (⟨x.1, x.2⟩ : (zpowersHom _ (geomFrobenius k (AlgebraicClosure k))).range))
      fun x y h => Subtype.ext (congrArg Subtype.val h)
  refine Function.Injective.countable
    (f := fun F : ComposableArrows
        (SingleObj (MonoidHom.id Gal(AlgebraicClosure k/k)).weilGroup) 1 =>
      (F.hom : (MonoidHom.id Gal(AlgebraicClosure k/k)).weilGroup)) ?_
  intro F G h
  exact ComposableArrows.ext₁ rfl rfl (by
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    exact h)

end MonoidHom

namespace FiniteField

/-- `W(F̄_2/F_2) ≠ Gal(F̄_2/F_2)`. Catches a Weil group equal to the whole Galois group.
Catalogue: rt-def-weil-group-2. -/
theorem weilGroup_zmod_two_ne_top :
    weilGroup (ZMod 2) (AlgebraicClosure (ZMod 2)) ≠ ⊤ :=
  weilGroup_algebraicClosure_ne_top (ZMod 2)

end FiniteField

namespace Field

/-- For `K = F_2`, `Ks = F̄_2` the Weil group is proper. Catches a restriction to the constants
that forgets the Galois action, making `W_K = Gal(Ks/K)`.
Catalogue: rt-def-weil-group. -/
theorem weilGroup_zmod_two_self_ne_top :
    weilGroup (ZMod 2) (ZMod 2) (AlgebraicClosure (ZMod 2)) ≠ ⊤ :=
  weilGroup_finiteField_ne_top (ZMod 2)

/-- Frenkel's `ν` sends the arithmetic Frobenius `x ↦ x^2` of `F̄_2` to `1`. Catches Deligne's
geometric normalisation `deg`, which gives `-1`.
Catalogue: rt-def-weil-group-5. -/
theorem weilArithDegree_zmod_two_frobenius
    [IsAlgClosed (algebraicClosure (ZMod 2) (AlgebraicClosure (ZMod 2)))]
    (τ : weilGroup (ZMod 2) (ZMod 2) (AlgebraicClosure (ZMod 2)))
    (hτ : (τ : Gal(AlgebraicClosure (ZMod 2)/ZMod 2)) =
      frobeniusAlgEquivOfAlgebraic (ZMod 2) (AlgebraicClosure (ZMod 2))) :
    weilArithDegree (ZMod 2) (ZMod 2) (AlgebraicClosure (ZMod 2)) τ =
      Multiplicative.ofAdd 1 := by
  obtain ⟨σ, hσ⟩ := τ
  subst hτ
  exact weilArithDegree_of_forall_constant _ _ _ _ fun x _ => by
    rw [coe_frobeniusAlgEquivOfAlgebraic]

/-- For `σ = id : F̄_2 → F̄_2`, `Gal(F̄_2/F_2) → Gal(F̄_2/F_2)` is the identity. Catches a map
that does not transport `τ` through `σ`.
Catalogue: rt-con-embedding-local-weil-group-global-weil-group. -/
theorem galoisMapOfEmbedding_zmod_two_id (τ : Gal(AlgebraicClosure (ZMod 2)/ZMod 2)) :
    galoisMapOfEmbedding (Kv := ZMod 2) (AlgHom.id (ZMod 2) (AlgebraicClosure (ZMod 2))) τ =
      τ :=
  galoisMapOfEmbedding_id τ

/-- For `σ = id : F̄_2 → F̄_2`, the map of Weil groups is the identity. Catches the trivial map of
Weil groups.
Catalogue: rt-con-embedding-local-weil-group-global-weil-group. -/
theorem weilGroupMapOfEmbedding_zmod_two_id
    (τ : weilGroup (ZMod 2) (ZMod 2) (AlgebraicClosure (ZMod 2))) :
    weilGroupMapOfEmbedding (Kv := ZMod 2) (AlgHom.id (ZMod 2) (AlgebraicClosure (ZMod 2))) τ =
      τ :=
  weilGroupMapOfEmbedding_id τ

end Field

namespace Ideal

/-- At `P = ⊥ ⊆ F̄_2` over `p = ⊥ ⊆ F_2`, the arithmetic Frobenius lies in the Weil group, whatever
the instances. Catches the inertia group (the kernel of the residue action) in its place.
Catalogue: rt-def-weil-group-3. -/
theorem frobenius_mem_weilGroup_zmod_two_bot [Fintype (ZMod 2 ⧸ (⊥ : Ideal (ZMod 2)))]
    [(⊥ : Ideal (ZMod 2)).IsMaximal] [(⊥ : Ideal (AlgebraicClosure (ZMod 2))).IsMaximal]
    [(⊥ : Ideal (AlgebraicClosure (ZMod 2))).LiesOver (⊥ : Ideal (ZMod 2))] :
    frobeniusAlgEquivOfAlgebraic (ZMod 2) (AlgebraicClosure (ZMod 2)) ∈
      weilGroup (⊥ : Ideal (ZMod 2)) (⊥ : Ideal (AlgebraicClosure (ZMod 2)))
        Gal(AlgebraicClosure (ZMod 2)/ZMod 2) := by
  have hc : Fintype.card (ZMod 2 ⧸ (⊥ : Ideal (ZMod 2))) = Fintype.card (ZMod 2) :=
    Fintype.card_congr (RingEquiv.quotientBot (ZMod 2)).toEquiv
  refine mem_weilGroup_of_isArithFrob _ _ _ _ (by simp [MulAction.mem_stabilizer_iff]) fun b => ?_
  rw [hc, AlgEquiv.smul_def, coe_frobeniusAlgEquivOfAlgebraic, sub_self]
  exact zero_mem _

end Ideal

namespace MonoidHom

/-- For `X₀ = Spec F_2` (`ρ = id`), `X^discr` has countably many edges. Catches the nerve of all of
`π₁` (here `Gal(F̄_2/F_2)`, uncountable) in place of the Weil group.
Catalogue: rt-con-discrete-weil-group-weil-discr-classifying-space-x-discr. -/
theorem discreteWeilClassifyingSpace_zmod_two_countable_edges :
    Countable ((MonoidHom.id Gal(AlgebraicClosure (ZMod 2)/ZMod 2)).discreteWeilClassifyingSpace.obj
      (Opposite.op (SimplexCategory.mk 1))) :=
  discreteWeilClassifyingSpace_id_countable_edges (ZMod 2)

end MonoidHom
