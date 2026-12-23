/-
The index of U on the plus homology of a complex with a single tower.
-/
import Canon.Lemmas.NegativeDefiniteFilling.IndexAdditivity
import Canon.Lemmas.NegativeDefiniteFilling.TowerOnto
import Mathlib.Algebra.Algebra.RestrictScalars

/-!
# The index of `U` on `HF⁺` of a single tower

When `HF^∞` is a copy of the Laurent polynomials over a field, the image of `π` in `HF⁺` is
divisible by `U`, meets the kernel of `U` in a line and has finite dimensional cokernel.  So `U`
has finite kernel and cokernel on `HF⁺` and its index is one, the number of towers.

## Main results

* `FloerAnalysis.GradedTower.exists_piLinear`: `π` as a linear map.
* `FloerAnalysis.GradedTower.plusVariable`: `U` on `HF⁺` over the scalars.
* `FloerAnalysis.GradedTower.finiteDimensional_quotient_image`: the image has finite codimension.
* `FloerAnalysis.GradedTower.hasFiniteIndex_and_index_plusVariable`: finite index, equal to one.
-/

open scoped Polynomial LaurentPolynomial
open Polynomial HeegaardFloer HeegaardFloer.PolynomialHomology Module

noncomputable section

namespace FloerAnalysis

namespace IndexAdditivity

variable {K : Type*} [Field K] {A : Type*} [AddCommGroup A] [Module K A]

/-- A divisible part with a line as kernel and finite dimensional cokernel gives index one. -/
theorem hasFiniteIndex_and_index_eq_one (u : Module.End K A) (P : Submodule K A)
    (hinv : ∀ x ∈ P, u x ∈ P) (hdiv : ∀ x ∈ P, ∃ y ∈ P, u y = x)
    [FiniteDimensional K (A ⧸ P)] {g : A} (hg : g ∈ P) (hg0 : g ≠ 0) (hug : u g = 0)
    (hline : ∀ x ∈ P, u x = 0 → x ∈ Submodule.span K {g}) :
    HasFiniteIndex u ∧ u.index = 1 := by
  let uP : Module.End K P := u.restrict hinv
  let uQ : Module.End K (A ⧸ P) := Submodule.mapQ P P u hinv
  have hsurj : Function.Surjective uP := fun ⟨x, hx⟩ => by
    obtain ⟨y, hy, rfl⟩ := hdiv x hx
    exact ⟨⟨y, hy⟩, rfl⟩
  let g' : LinearMap.ker uP := ⟨⟨g, hg⟩, Subtype.ext hug⟩
  have hspan : ∀ x : LinearMap.ker uP, ∃ c : K, c • g' = x := fun x => by
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1
      (hline x.1.1 x.1.2 (congrArg Subtype.val x.2))
    exact ⟨c, Subtype.ext (Subtype.ext hc)⟩
  have hg' : g' ≠ 0 := fun h => hg0 (congrArg (fun x : LinearMap.ker uP => (x : A)) h)
  have hfr : finrank K (LinearMap.ker uP) = 1 := finrank_eq_one g' hg' hspan
  have : FiniteDimensional K (LinearMap.ker uP) := FiniteDimensional.of_finrank_eq_succ hfr
  have hP : HasFiniteIndex uP :=
    ⟨inferInstance, by rw [LinearMap.range_eq_top.2 hsurj]; infer_instance⟩
  have hu : HasFiniteIndex u := by
    constructor
    · let q : LinearMap.ker u →ₗ[K] A ⧸ P := P.mkQ ∘ₗ (LinearMap.ker u).subtype
      have : FiniteDimensional K (LinearMap.ker q) := by
        let r : LinearMap.ker q →ₗ[K] LinearMap.ker uP :=
          { toFun := fun x => ⟨⟨x.1.1, (Submodule.Quotient.mk_eq_zero P).1 x.2⟩,
              Subtype.ext x.1.2⟩
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl }
        exact FiniteDimensional.of_injective r fun x y h =>
          Subtype.ext (Subtype.ext (congrArg (fun z : LinearMap.ker uP => (z : A)) h))
      have : FiniteDimensional K (LinearMap.range q) := inferInstance
      have : FiniteDimensional K (LinearMap.ker u ⧸ LinearMap.ker q) :=
        q.quotKerEquivRange.symm.finiteDimensional
      exact Module.Finite.of_submodule_quotient (LinearMap.ker q)
    · have hle : P ≤ LinearMap.range u := fun x hx => by
        obtain ⟨y, -, rfl⟩ := hdiv x hx
        exact ⟨y, rfl⟩
      exact Module.Finite.of_surjective (Submodule.factor hle) (Submodule.factor_surjective hle)
  refine ⟨hu, ?_⟩
  rw [index_eq_add hP hu ⟨inferInstance, inferInstance⟩ (i := P.subtype) (p := P.mkQ)
    Subtype.val_injective (Submodule.mkQ_surjective _) (LinearMap.exact_subtype_mkQ _)
    rfl (Submodule.mapQ_mkQ P P u).symm (w := uQ), index_eq_zero uQ,
    LinearMap.index_of_surjective hsurj, hfr]
  rfl

end IndexAdditivity

namespace GradedTower

open FlavourLevels PolynomialHomology IndexAdditivity

variable {K : Type*} [Field K] {G : Type*} [Finite G] {c : G → G → ℤ → K} {M : G → ℤ}

omit [Finite G] in
/-- A coordinate of `U` is the coordinate one level higher. -/
private theorem lowerLevel_apply_of_mem (L : Set ℤ) (v : G × L →₀ K) (y : G) (k : L)
    (h : (k : ℤ) + 1 ∈ L) : lowerLevel K G L v (y, k) = v (y, ⟨(k : ℤ) + 1, h⟩) := by
  classical
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, Finsupp.add_apply, Finsupp.add_apply, ha, hb]
  | single p r =>
    obtain ⟨x, i⟩ := p
    simp only [lowerLevel, Finsupp.linearCombination_single]
    by_cases hi : (i : ℤ) - 1 ∈ L
    · rw [dif_pos hi, Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.single_apply,
        Finsupp.single_apply]
      refine if_congr ?_ rfl rfl
      simp only [Prod.mk.injEq, Subtype.ext_iff]
      exact and_congr_right fun _ => by constructor <;> intro e <;> omega
    · rw [dif_neg hi, smul_zero, Finsupp.zero_apply, Finsupp.single_apply, if_neg]
      intro e
      have e' : (i : ℤ) = (k : ℤ) + 1 := congrArg (fun q : G × L => (q.2 : ℤ)) e
      have e2 : (i : ℤ) - 1 = k := by omega
      exact hi (by rw [e2]; exact k.2)

/-- **`π` is a linear map** of the two homologies, of degree zero. -/
theorem exists_piLinear (H : IsGradedBy c M) :
    ∃ p : (levelHomology c Flavour.infinity.levels) →ₗ[K[X]] (levelHomology c Flavour.plus.levels),
      (∀ h g, LevelMapsToPlus c h g ↔ g = p h) ∧
        ∀ k, ∀ h ∈ levelInfinityPiece c M k, p h ∈ levelPlusPiece c M k := by
  have hcyc : ∀ v, levelDifferential c Flavour.infinity.levels v = 0 →
      levelDifferential c Flavour.plus.levels (plusProjection K G v) = 0 := fun v hv => by
    rw [← projection_differential H, hv, map_zero]
  obtain ⟨p, hp⟩ := PolynomialHomology.exists_map (H.commute Flavour.infinity)
    (H.commute Flavour.plus) (plusProjection K G) hcyc
    (fun v => ⟨plusProjection K G v, (projection_differential H v).symm⟩) fun v _ => by
      suffices plusProjection K G (lowerLevel K G Flavour.infinity.levels v) =
          lowerLevel K G Flavour.plus.levels (plusProjection K G v) by
        rw [this, sub_self]
        exact zero_mem _
      refine Finsupp.ext fun ⟨y, i⟩ => ?_
      have hi : (0 : ℤ) ≤ i := i.2
      rw [projection_apply]
      refine (lowerLevel_apply_of_mem Flavour.infinity.levels v y ⟨(i : ℤ), trivial⟩
        trivial).trans (Eq.trans ?_ (lowerLevel_apply_of_mem Flavour.plus.levels
          (plusProjection K G v) y i (show (0 : ℤ) ≤ (i : ℤ) + 1 by omega)).symm)
      symm
      apply projection_apply
  refine ⟨p, fun h g => ?_, fun k h hh => ?_⟩
  · obtain ⟨v, hv, rfl⟩ := exists_cycleClass_eq (H.commute Flavour.infinity) h
    rw [mapsToPlus_iff H v hv g]
    exact ⟨fun h => h.trans (hp v hv).symm, fun h => h.trans (hp v hv)⟩
  · classical
    obtain ⟨v, hv, hs, rfl⟩ := exists_of_mem_piece (H.commute Flavour.infinity) hh
    refine (hp v hv).symm ▸ cycleClass_mem_piece (H.commute Flavour.plus)
      ((Finsupp.mem_supported' K _).2 fun ⟨x, i⟩ hi => ?_)
    rw [projection_apply]
    exact (Finsupp.mem_supported' K _).1 hs _ fun e => hi (by simpa [levelDegree] using e)

variable [Module K ((levelHomology c Flavour.plus.levels))] [IsScalarTower K K[X] ((levelHomology c Flavour.plus.levels))]

variable (c) in
/-- The variable `U` on `HF⁺` as an endomorphism over the scalars. -/
def plusVariable : Module.End K ((levelHomology c Flavour.plus.levels)) :=
  (LinearMap.lsmul K[X] ((levelHomology c Flavour.plus.levels)) X).restrictScalars K

omit [Finite G] in
/-- The variable acts as itself. -/
theorem plusVariable_apply (g : (levelHomology c Flavour.plus.levels)) : plusVariable c g = (X : K[X]) • g :=
  rfl

omit [Finite G] in
/-- `U` is locally nilpotent on `HF⁺`. -/
theorem exists_pow_plusVariable_eq_zero (g : (levelHomology c Flavour.plus.levels)) :
    ∃ n : ℕ, (plusVariable c ^ n) g = 0 := by
  obtain ⟨n, hn⟩ := exists_pow_smul_eq_zero (c := c)
    (show BddBelow Flavour.plus.levels from ⟨0, fun _ h => h⟩) g
  refine ⟨n, ?_⟩
  suffices ∀ n : ℕ, (plusVariable c ^ n) g = (X : K[X]) ^ n • g by rw [this, hn]
  intro n
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', Module.End.mul_apply, ih, plusVariable_apply, pow_succ', mul_smul]

/-- The image of `π` has finite codimension in `HF⁺`: it is everything in high degrees and nothing
is left in low ones. -/
theorem finiteDimensional_quotient_image (H : IsGradedBy c M) :
    FiniteDimensional K ((levelHomology c Flavour.plus.levels) ⧸
      (levelInfinityImage c).restrictScalars K) := by
  classical
  obtain ⟨k₀, hk₀⟩ := exists_piece_eq_bot H
  obtain ⟨k₁, hk₁⟩ := exists_bijective_high H
  let P : Submodule K ((levelHomology c Flavour.plus.levels)) :=
    (levelInfinityImage c).restrictScalars K
  let S : Set (G × Flavour.plus.levels) := {q | levelDegree M q ∈ Set.Ico k₀ k₁}
  have hS : S.Finite := by
    refine (((Set.finite_univ (α := G)).prod (Set.finite_Ico k₀ k₁)).preimage
      (f := fun q : G × Flavour.plus.levels => (q.1, levelDegree M q)) ?_).subset
        fun q hq => ⟨trivial, hq⟩
    rintro ⟨x, i⟩ _ ⟨y, j⟩ _ he
    simp only [levelDegree, Prod.mk.injEq] at he
    obtain ⟨rfl, he⟩ := he
    exact Prod.ext rfl (Subtype.ext (show (i : ℤ) = j by omega))
  let Z : Submodule K (G × Flavour.plus.levels →₀ K) :=
    Finsupp.supported K K S ⊓ LinearMap.ker (levelDifferential c Flavour.plus.levels)
  have : Finite S := hS.to_subtype
  have : FiniteDimensional K (Finsupp.supported K K S) :=
    (Finsupp.supportedEquivFinsupp (R := K) (M := K) S).symm.finiteDimensional
  have : FiniteDimensional K Z := Submodule.finiteDimensional_of_le inf_le_left
  let cl : ∀ v : G × Flavour.plus.levels →₀ K,
      levelDifferential c Flavour.plus.levels v = 0 → (levelHomology c Flavour.plus.levels) :=
    fun v hv => cycleClass (H.commute Flavour.plus) v hv
  let ψ : Z →ₗ[K] ((levelHomology c Flavour.plus.levels)) :=
    { toFun := fun z => cl z.1 z.2.2
      map_add' := fun z z' =>
        PolynomialHomology.cycleClass_add (H.commute Flavour.plus) z.1 z'.1 z.2.2 z'.2.2
      map_smul' := fun r z =>
        (PolynomialHomology.C_smul_cycleClass (H.commute Flavour.plus) r z.1 z.2.2).symm.trans
          (algebraMap_smul K[X] r (cl z.1 z.2.2)) }
  refine Module.Finite.of_surjective (P.mkQ ∘ₗ ψ) fun q => ?_
  obtain ⟨g, rfl⟩ := Submodule.mkQ_surjective P q
  suffices g ∈ P ⊔ LinearMap.range ψ by
    obtain ⟨a, ha, b, ⟨z, rfl⟩, hab⟩ := Submodule.mem_sup.1 this
    refine ⟨z, (Submodule.Quotient.eq _).2 ?_⟩
    rw [← hab, sub_add_cancel_right]
    exact neg_mem ha
  obtain ⟨s, y, hy, rfl⟩ :=
    exists_sum_homogeneous (H.commute Flavour.plus) (H.lowersByOne _) (g : (levelHomology c Flavour.plus.levels))
  refine Submodule.sum_mem (P ⊔ LinearMap.range ψ) fun j _ => ?_
  by_cases hlo : j < k₀
  · have hy' : y j ∈ levelPlusPiece c M j := hy j
    rw [hk₀ j hlo] at hy'
    have h0 : (y j : (levelHomology c Flavour.plus.levels)) = 0 := AddSubgroup.mem_bot.1 hy'
    have hmem : (y j : (levelHomology c Flavour.plus.levels)) ∈ P ⊔ LinearMap.range ψ := h0 ▸ zero_mem _
    exact hmem
  by_cases hhi : k₁ ≤ j
  · obtain ⟨h, -, hh⟩ := (hk₁ j hhi).1 _ (hy j)
    exact Submodule.mem_sup_left (Submodule.subset_span ⟨h, hh⟩)
  obtain ⟨v, hv, hs, e'⟩ := exists_of_mem_piece (H.commute Flavour.plus) (hy j)
  refine Submodule.mem_sup_right ⟨⟨v, ⟨?_, hv⟩⟩, e'⟩
  refine (Finsupp.mem_supported' K _).2 fun q hq => (Finsupp.mem_supported' K _).1 hs q
    fun hqj => hq ?_
  exact show levelDegree M q ∈ Set.Ico k₀ k₁ from
    ⟨by rw [show levelDegree M q = j from hqj]; omega,
      by rw [show levelDegree M q = j from hqj]; omega⟩

/-- **The index of `U` on `HF⁺` of a single tower is one.** -/
theorem hasFiniteIndex_and_index_plusVariable (H : IsGradedBy c M)
    (e : (levelHomology c Flavour.infinity.levels) ≃ₗ[K[X]] K[T;T⁻¹]) :
    HasFiniteIndex (plusVariable c) ∧ (plusVariable c).index = 1 := by
  classical
  obtain ⟨p, hp, hpdeg⟩ := exists_piLinear H
  let P : Submodule K ((levelHomology c Flavour.plus.levels)) := (LinearMap.range p).restrictScalars K
  have hinv : ∀ x ∈ P, plusVariable c x ∈ P := fun x hx => (LinearMap.range p).smul_mem X hx
  have hbij := X_smul_bijective_infinity (c := c) H.finite H.eq_zero_of_neg
  have hdiv : ∀ x ∈ P, ∃ y ∈ P, plusVariable c y = x := by
    rintro x ⟨h, rfl⟩
    obtain ⟨h', rfl⟩ := hbij.2 h
    exact ⟨p h', ⟨h', rfl⟩, (map_smul p X h').symm⟩
  obtain ⟨k₁, hk₁⟩ := exists_bijective_high H
  have hQ : FiniteDimensional K (((levelHomology c Flavour.plus.levels)) ⧸ P) := by
    have hPeq : P = (levelInfinityImage c).restrictScalars K := by
      refine le_antisymm ?_ ?_
      · rintro _ ⟨h, rfl⟩
        exact Submodule.subset_span ⟨h, (hp h _).2 rfl⟩
      · intro g hg
        obtain ⟨h, hh⟩ := (mem_infinityImage_iff H g).1 hg
        exact ⟨h, ((hp h g).1 hh).symm⟩
    rw [hPeq]
    exact finiteDimensional_quotient_image H
  have hparts : ∀ h, (X : K[X]) • p h = 0 → ∃ (s : Finset ℤ) (y : ℤ → (levelHomology c Flavour.infinity.levels)),
      (∀ j, y j ∈ levelInfinityPiece c M j) ∧ ∑ j ∈ s, y j = h ∧
        ∀ j ∈ s, (X : K[X]) • p (y j) = 0 := by
    intro h h0
    obtain ⟨s, y, hy, rfl⟩ :=
      exists_sum_homogeneous (H.commute Flavour.infinity) (H.lowersByOne _) h
    refine ⟨s, y, hy, rfl, fun j hj => ?_⟩
    have := eq_zero_of_sum_eq_zero (H.commute Flavour.plus) (H.lowersByOne _)
      (s := s.image (· - 2)) (x := fun l => (X : K[X]) • p (y (l + 2))) (k := j - 2) (fun l _ => by
        have := X_smul_mem_piece H Flavour.plus (hpdeg _ _ (hy (l + 2)))
        rwa [add_sub_cancel_right] at this)
      (by
        refine (Finset.sum_image fun a _ b _ he => ?_).trans ?_
        · simpa using he
        · refine ((Finset.sum_congr rfl fun l _ => ?_).trans (Finset.smul_sum.symm.trans
            (congrArg (fun g => (X : K[X]) • g) (map_sum p y s).symm))).trans h0
          rw [sub_add_cancel]
          rfl)
      (Finset.mem_image_of_mem _ hj)
    have e2 : p (y (j - 2 + 2)) = p (y j) := by rw [sub_add_cancel]
    exact (congrArg (fun g => (X : K[X]) • g) e2).symm.trans this
  have hpow : ∀ {h h' : (levelHomology c Flavour.infinity.levels)} {i j : ℕ} {b : K},
      (X : K[X]) ^ i • h' = C b • (X : K[X]) ^ j • h → i ≤ j →
        h' = C b • (X : K[X]) ^ (j - i) • h := by
    intro h h' i j b he hij
    have hinj : Function.Injective fun v : (levelHomology c Flavour.infinity.levels) => (X : K[X]) ^ i • v := by
      intro v w hvw
      refine e.injective (mul_left_cancel₀
        (show Polynomial.toLaurent ((X : K[X]) ^ i) ≠ 0 from
          Polynomial.toLaurent_ne_zero.2 (pow_ne_zero _ X_ne_zero)) ?_)
      have h2 := congrArg e hvw
      simp only [map_smul, Algebra.smul_def, LaurentPolynomial.algebraMap_eq_toLaurent] at h2
      exact h2
    apply hinj
    change (X : K[X]) ^ i • h' = (X : K[X]) ^ i • C b • (X : K[X]) ^ (j - i) • h
    rw [he, smul_comm ((X : K[X]) ^ i) (C b), smul_smul ((X : K[X]) ^ i), ← pow_add,
      Nat.add_sub_cancel' hij]
  have hkill : ∀ {h : (levelHomology c Flavour.infinity.levels)}, (X : K[X]) • p h = 0 → ∀ n : ℕ, 0 < n →
      (X : K[X]) ^ n • p h = 0 := by
    intro h h0 n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    rw [pow_succ, mul_smul, h0, smul_zero]
  have hone : (1 : K) ≠ 0 := one_ne_zero
  obtain ⟨h₁, hh₁⟩ : ∃ h₁ : (levelHomology c Flavour.infinity.levels), p h₁ ≠ 0 := by
    obtain ⟨h₀, hh₀⟩ := exists_forall_C_smul_ne_zero (c := c) e
    obtain ⟨k, h', hh', hne'⟩ := exists_mem_piece_forall_C_smul_ne_zero
      (H.commute Flavour.infinity) (H.lowersByOne _) hh₀
    obtain ⟨h'', hh'', hne''⟩ := exists_mem_infinityPiece_add H hh' hne' (k₁ - k).toNat
    refine ⟨h'', fun h0 => hne'' 1 hone ?_⟩
    rw [(hk₁ _ (by omega)).2 h'' hh'' ((hp h'' 0).2 h0.symm), smul_zero]
  obtain ⟨h₂, hh₂, hh₂X⟩ : ∃ h : (levelHomology c Flavour.infinity.levels), p h ≠ 0 ∧ (X : K[X]) • p h = 0 := by
    obtain ⟨n, hn⟩ := exists_pow_smul_eq_zero (c := c)
      (show BddBelow Flavour.plus.levels from ⟨0, fun _ h => h⟩) (p h₁)
    induction n generalizing h₁ with
    | zero => exact absurd (by simpa using hn) hh₁
    | succ n ih =>
      by_cases hX : (X : K[X]) • p h₁ = 0
      · exact ⟨h₁, hh₁, hX⟩
      · exact ih ((X : K[X]) • h₁) (by rwa [map_smul])
          (by rwa [map_smul, smul_smul, ← pow_succ])
  obtain ⟨s, y, hy, rfl, hyX⟩ := hparts h₂ hh₂X
  obtain ⟨j₀, hj₀, hg₀⟩ : ∃ j ∈ s, p (y j) ≠ 0 := by
    rw [map_sum] at hh₂
    exact Finset.exists_ne_zero_of_sum_ne_zero hh₂
  refine hasFiniteIndex_and_index_eq_one (plusVariable c) P hinv hdiv
    (g := (p (y j₀) : (levelHomology c Flavour.plus.levels))) ⟨_, rfl⟩ hg₀ (hyX j₀ hj₀) ?_
  rintro x ⟨h, rfl⟩ hx
  obtain ⟨s', y', hy', rfl, hy'X⟩ := hparts h hx
  rw [map_sum]
  refine Submodule.sum_mem (Submodule.span K _) fun j hj => ?_
  have hy₀ : y j₀ ≠ 0 := fun h => hg₀ (by rw [h, map_zero])
  obtain ⟨i, l, b, he⟩ := exists_pow_smul_eq H e (hy j₀) (hy' j) hy₀
  refine Submodule.mem_span_singleton.2 ?_
  rcases lt_trichotomy i l with hil | rfl | hil
  · refine ⟨0, (zero_smul K _).trans ?_⟩
    rw [hpow he hil.le, map_smul, map_smul, hkill (hyX j₀ hj₀) _ (Nat.sub_pos_of_lt hil),
      smul_zero]
  · refine ⟨b, ?_⟩
    rw [hpow he le_rfl, map_smul, Nat.sub_self, pow_zero, one_smul]
    exact (algebraMap_smul K[X] b _).symm
  · refine ⟨0, (zero_smul K _).trans ?_⟩
    by_contra hne
    have hb : b ≠ 0 := fun hb0 => by
      rw [hb0, map_zero, zero_smul] at he
      have := congrArg e he
      rw [map_smul, map_zero, Algebra.smul_def, LaurentPolynomial.algebraMap_eq_toLaurent,
        mul_eq_zero, Polynomial.toLaurent_eq_zero] at this
      rcases this with h1 | h1
      · exact pow_ne_zero _ X_ne_zero h1
      · exact hne (by rw [e.map_eq_zero_iff.1 h1, map_zero])
    have he' : (X : K[X]) ^ l • y j₀ = C b⁻¹ • (X : K[X]) ^ i • y' j := by
      rw [he, smul_smul (C b⁻¹), ← map_mul, inv_mul_cancel₀ hb, map_one, one_smul]
    refine hg₀ ?_
    rw [hpow he' hil.le, map_smul, map_smul, hkill (hy'X j hj) _ (Nat.sub_pos_of_lt hil),
      smul_zero]

end GradedTower

end FloerAnalysis

end
