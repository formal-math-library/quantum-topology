import Canon.Lemmas.QuantumAffine.AdjointIntegrable
import Canon.Lemmas.QuantumAffine.Borel.RootPair
import Canon.Lemmas.RootSystem.PositiveRoots
import Mathlib.RingTheory.Finiteness.Bilinear

/-!
# Products of two vectors of a degree one system

The parts of a degree one system have roots as nonzero weights, all of multiplicity one.  For
the adjoint action inside an algebra the spans of the products of two parts are again strings
of finite dimension, so their dimensions are invariant under the reflections.

## Main statements

* `QuantumAffine.DegreeOne.mem_roots_and_finrank_le_one`.
* `QuantumAffine.ChevalleyTriples.finrank_pairSpan_foldr`.
-/

open Module QuantumGroup

namespace QuantumAffine

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I}

namespace DegreeOne

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {v : I → Kˣ}
  {W : (I → ℤ) → Submodule K V} {E F : I → End K V} {X : I → V} (D : DegreeOne C v W E F X)
include D

/-- A product of reflections preserves the dimensions of the parts. -/
theorem finrank_part_foldr (L : List I) (β : I → ℤ) :
    finrank K (part E F X (L.foldr C.rootReflection β)) = finrank K (part E F X β) := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    rw [← ih, List.foldr_cons, ← (D.string_part a).finrank_reflect (D.not_root a) (L.foldr _ β)]
    rfl

/-- The nonzero weights are roots, of multiplicity one. -/
theorem mem_roots_and_finrank_le_one (hC : C.IsFiniteType) {β : I → ℤ} (hβ0 : β ≠ 0)
    (hne : part E F X β ≠ ⊥) : β ∈ C.roots ∧ finrank K (part E F X β) ≤ 1 := by
  have hneg : ∀ γ : I → ℤ, γ ≤ 0 → γ ≠ 0 → part E F X γ ≠ ⊥ →
      γ ∈ C.roots ∧ finrank K (part E F X γ) ≤ 1 := by
    intro γ hγ hγ0 hγne
    rw [← neg_neg γ] at hγne
    obtain ⟨h1, h2⟩ := D.finrank_part_le_one hC (neg_nonneg.2 hγ) (neg_ne_zero.2 hγ0) hγne
    rw [neg_neg] at h2
    exact ⟨neg_neg γ ▸ CartanDatum.neg_mem_roots h1, h2⟩
  by_cases hsign : β ≤ 0
  · exact hneg β hsign hβ0 hne
  have hnn : 0 ≤ β := by
    by_contra h
    exact hne (part_eq_bot h hsign)
  obtain ⟨L, hL⟩ := hC.exists_foldr_nonneg_iff (P := {x | x ≤ 0}) (fun x hx => by
      simp only [Set.mem_ofPred_eq, neg_nonpos]
      exact ⟨fun h h' => CartanDatum.ne_zero_of_mem_roots hx (le_antisymm h' h),
        (hC.nonneg_or_nonpos_of_mem_roots hx).resolve_right⟩)
    fun x _ y _ _ h1 h2 => show x + y ≤ 0 from add_nonpos h1 h2
  let φ : (I → ℤ) →+ (I → ℤ) :=
    AddMonoidHom.mk' (L.foldr C.rootReflection) (CartanDatum.foldr_rootReflection_add L)
  have hle : L.foldr C.rootReflection β ≤ 0 := by
    change φ β ≤ 0
    rw [← Finset.univ_sum_single β, map_sum]
    refine Finset.sum_nonpos fun a _ => ?_
    rw [show (Pi.single a (β a) : I → ℤ) = β a • Pi.single a 1 by
      rw [← Pi.single_smul, smul_eq_mul, mul_one], map_zsmul]
    refine smul_nonpos_of_nonneg_of_nonpos (hnn a) ?_
    refine (hC.nonneg_or_nonpos_of_mem_roots
      (CartanDatum.foldr_rootReflection_mem_roots L (C.single_mem_roots a))).resolve_left fun h =>
          ?_
    have := (hL _ (C.single_mem_roots a)).2 h a
    simp at this
  have hback : L.reverse.foldr C.rootReflection (L.foldr C.rootReflection β) = β := by
    simpa using CartanDatum.foldr_rootReflection_reverse L.reverse β
  have hrank := D.finrank_part_foldr L β
  obtain ⟨h1, h2⟩ := hneg _ hle
    (fun h => hβ0 (by rw [← hback, h]; exact (AddMonoidHom.mk' (L.reverse.foldr C.rootReflection)
      (CartanDatum.foldr_rootReflection_add _)).map_zero))
    (fun h => hne (Submodule.finrank_eq_zero.1 (by rw [← hrank, h, finrank_bot])))
  exact ⟨hback ▸ CartanDatum.foldr_rootReflection_mem_roots _ h1, hrank ▸ h2⟩

/-- A nonzero vector spans a part of nonzero weight. -/
theorem part_eq_span (hC : C.IsFiniteType) {β : I → ℤ} (hβ : β ≠ 0) {y : V}
    (hy : y ∈ part E F X β) (hy0 : y ≠ 0) : part E F X β = Submodule.span K {y} := by
  refine (Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem _ _).2 hy) ?_).symm
  rw [finrank_span_singleton hy0]
  exact (D.mem_roots_and_finrank_le_one hC hβ fun h => hy0 ((Submodule.eq_bot_iff _).1 h y hy)).2

end DegreeOne

variable {A : Type*} [Ring A] [Algebra ℂ A]

/-- The span of the products of two parts with weights of sum `μ`. -/
noncomputable def pairSpan (E F : I → End ℂ A) (X : I → A) (μ : I → ℤ) : Submodule ℂ A :=
  ⨆ β, DegreeOne.part E F X β * DegreeOne.part E F X (μ - β)

variable {E F : I → End ℂ A} {X : I → A}

omit [Fintype I] in
/-- A product of two parts lies in the span of its weight. -/
theorem mul_mem_pairSpan {β γ : I → ℤ} {a b : A} (ha : a ∈ DegreeOne.part E F X β)
    (hb : b ∈ DegreeOne.part E F X γ) : a * b ∈ pairSpan E F X (β + γ) := by
  refine Submodule.mem_iSup_of_mem β (Submodule.mul_mem_mul ha ?_)
  rwa [add_sub_cancel_left]

omit [Fintype I] in
/-- To bound the span only the weights with nonzero parts matter. -/
theorem pairSpan_le {μ : I → ℤ} {S : Submodule ℂ A}
    (h : ∀ β γ, β + γ = μ → DegreeOne.part E F X β ≠ ⊥ → DegreeOne.part E F X γ ≠ ⊥ →
      DegreeOne.part E F X β * DegreeOne.part E F X γ ≤ S) : pairSpan E F X μ ≤ S := by
  refine iSup_le fun β => ?_
  by_cases h1 : DegreeOne.part E F X β = ⊥
  · simp [h1]
  by_cases h2 : DegreeOne.part E F X (μ - β) = ⊥
  · simp [h2]
  exact h β _ (add_sub_cancel _ _) h1 h2

namespace ChevalleyTriples

variable {v : I → ℂˣ} {k : I → Aˣ} {e f : I → A}

/-- The raising operators of a triple. -/
noncomputable abbrev adR (k : I → Aˣ) (e : I → A) (i : I) : A →ₗ[ℂ] A := adRaise (e i) (k i)

/-- The lowering operators of a triple. -/
noncomputable abbrev adL (k : I → Aˣ) (f : I → A) (i : I) : A →ₗ[ℂ] A := adLower (f i) (k i)

variable (D : DegreeOne C v (adIntegrable C v k e f) (fun i => adRaise (e i) (k i))
  (fun i => adLower (f i) (k i)) X) (hC : C.IsFiniteType)
include D hC

/-- The spans of products are finite-dimensional. -/
theorem finite_pairSpan (μ : I → ℤ) : Module.Finite ℂ (pairSpan (adR k e) (adL k f) X μ) := by
  classical
  set T := ⨆ β ∈ (hC.finite_roots.insert 0).toFinset, DegreeOne.part (adR k e) (adL k f) X β *
      DegreeOne.part (adR k e) (adL k f) X (μ - β)
  have hT : T.FG := Submodule.fg_biSup _ _ fun β _ =>
    (Submodule.fg_span (DegreeOne.generator_finite _ _ X β)).mul
      (Submodule.fg_span (DegreeOne.generator_finite _ _ X (μ - β)))
  have hle : pairSpan (adR k e) (adL k f) X μ ≤ T := pairSpan_le fun β γ h hβ _ => by
    obtain rfl : γ = μ - β := eq_sub_of_add_eq' h
    refine le_biSup (fun β => DegreeOne.part (adR k e) (adL k f) X β * DegreeOne.part (adR k e)
        (adL k f) X (μ - β)) ((Set.Finite.mem_toFinset _).2 ?_)
    rcases eq_or_ne β 0 with h0 | h0
    · exact .inl h0
    · exact .inr (D.mem_roots_and_finrank_le_one hC h0 hβ).1
  have : Module.Finite ℂ T := .iff_fg.2 hT
  exact Submodule.finiteDimensional_of_le hle

variable (H : ChevalleyTriples C v k e f)
include H

omit hC in
/-- The spans of products are integrable. -/
theorem pairSpan_le_adIntegrable (μ : I → ℤ) : pairSpan (adR k e) (adL k f) X μ ≤ adIntegrable C v
    k e f μ := by
  refine pairSpan_le fun β γ h _ _ => Submodule.mul_le.2 fun a ha b hb => ?_
  rw [← h]
  exact H.mul_mem_adIntegrable (D.part_le _ ha) (D.part_le _ hb)

omit [DecidableEq I] hC D H in
/-- Conjugation on a weight space. -/
theorem adCartan_of_mem {μ : I → ℤ} {y : A} (hy : y ∈ adWeight C v k μ) (i : I) :
    adCartan (k i) y = ((v i ^ C.toWeight μ i : ℂˣ) : ℂ) • y :=
  Module.End.mem_eigenspace_iff.1 ((Submodule.mem_iInf _).1 hy i)

omit [DecidableEq I] hC D H in
/-- Inverse conjugation on a weight space. -/
theorem adCartan_inv_of_mem {μ : I → ℤ} {y : A} (hy : y ∈ adWeight C v k μ) (i : I) :
    adCartan (k i)⁻¹ y = (((v i ^ C.toWeight μ i)⁻¹ : ℂˣ) : ℂ) • y := by
  simp only [adCartan, LinearMap.comp_apply, LinearMap.mulRight_apply, LinearMap.mulLeft_apply,
    inv_inv]
  rw [inv_mul_smul (mem_adWeight.1 hy i), smul_mul_assoc, Units.inv_mul_cancel_right]

variable (hv : ∀ i, ¬ IsOfFinOrder (v i))
  (hSe : ∀ i l, i ≠ l → qSerre ℂ (v i) (C.serreExp i l) (e i) (e l) = 0)
  (hSf : ∀ i l, i ≠ l → qSerre ℂ (v i) (C.serreExp i l) (f i) (f l) = 0)
include hv hSe hSf

/-- The spans of products form strings at each node. -/
theorem string_pairSpan (i : I) : WeightString (v i) (pairSpan (adR k e) (adL k f) X) (Pi.single i
    1) (corootHom C i)
    (adRaise (e i) (k i)) (adLower (f i) (k i)) where
  indep := (H.string_integrable hv hSe hSf hC i).indep.mono (H.pairSpan_le_adIntegrable D)
  ev_root := (D.string i).ev_root
  raise_mem μ y hy := by
    refine (pairSpan_le (S := (pairSpan (adR k e) (adL k f) X (μ + Pi.single i 1)).comap (adRaise
        (e i) (k i)))
      fun β γ h _ _ => Submodule.mul_le.2 fun a ha b hb => ?_) hy
    rw [Submodule.mem_comap, adRaise_mul, ← h,
      adCartan_of_mem (adIntegrable_le _ (D.part_le _ hb)) i]
    refine add_mem ?_ ?_
    · rw [mul_smul_comm, add_right_comm]
      exact Submodule.smul_mem _ _ (mul_mem_pairSpan ((D.string_part i).raise_mem _ _ ha) hb)
    · rw [add_assoc]
      exact mul_mem_pairSpan ha ((D.string_part i).raise_mem _ _ hb)
  lower_mem μ y hy := by
    refine (pairSpan_le (S := (pairSpan (adR k e) (adL k f) X (μ - Pi.single i 1)).comap (adLower
        (f i) (k i)))
      fun β γ h _ _ => Submodule.mul_le.2 fun a ha b hb => ?_) hy
    rw [Submodule.mem_comap, adLower_mul, ← h,
      adCartan_inv_of_mem (adIntegrable_le _ (D.part_le _ ha)) i]
    refine add_mem ?_ ?_
    · rw [← sub_add_eq_add_sub]
      exact mul_mem_pairSpan ((D.string_part i).lower_mem _ _ ha) hb
    · rw [smul_mul_assoc, add_sub_assoc]
      exact Submodule.smul_mem _ _ (mul_mem_pairSpan ha ((D.string_part i).lower_mem _ _ hb))
  comm μ y hy := (H.string_integrable hv hSe hSf hC i).comm μ y (H.pairSpan_le_adIntegrable D μ hy)
  raise_nilpotent μ y hy :=
    (H.string_integrable hv hSe hSf hC i).raise_nilpotent μ y (H.pairSpan_le_adIntegrable D μ hy)
  lower_nilpotent μ y hy :=
    (H.string_integrable hv hSe hSf hC i).lower_nilpotent μ y (H.pairSpan_le_adIntegrable D μ hy)

/-- **A product of reflections preserves the dimensions of the spans of products.** -/
theorem finrank_pairSpan_foldr (L : List I) (μ : I → ℤ) :
    finrank ℂ (pairSpan (adR k e) (adL k f) X (L.foldr C.rootReflection μ)) = finrank ℂ (pairSpan
        (adR k e) (adL k f) X μ) := by
  have := finite_pairSpan D hC
  induction L with
  | nil => rfl
  | cons a L ih =>
    rw [← ih, List.foldr_cons, ← (H.string_pairSpan D hC hv hSe hSf a).finrank_reflect (hv a)
      (L.foldr _ μ)]
    rfl

end ChevalleyTriples

end QuantumAffine
