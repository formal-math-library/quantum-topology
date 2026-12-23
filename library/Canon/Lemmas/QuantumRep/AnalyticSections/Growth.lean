/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherNotions.WeightFiltration.CompactSupport.Algebraic
import Canon.Lemmas.FurtherNotions.WeightFiltration.CompactSupport.Connected

/-!
# The growth of regular functions on a chart

On a separated complex scheme the regular functions on the intersection of two affine opens are sums
of products of functions on the two.  So over a compact part of one chart they grow no faster than a
polynomial in the coordinates of the other.

## Main results

* `StatementNotions.SchemePoints.exists_pairHom_eq_evalHom`: functions on an intersection.
* `StatementNotions.SchemePoints.exists_norm_evalHom_le`: their growth.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial TensorProduct
open StatementNotions.SchemePoints

noncomputable section

namespace StatementNotions.SchemePoints

variable {K : Type} [Field K] [TopologicalSpace K] {X : Over (Spec (CommRingCat.of K))}

/-- On a separated scheme the functions on the intersection of two affine opens are sums of products
of functions on the two opens. -/
theorem exists_pairHom_eq_evalHom [IsSeparated X.hom] {U V : X.left.Opens} (hU : IsAffineOpen U)
    (hV : IsAffineOpen V) [Algebra K Γ(X.left, U)] [Algebra K Γ(X.left, V)]
    (hA : algebraMap K Γ(X.left, U) = constHom U) (hB : algebraMap K Γ(X.left, V) = constHom V)
    (u : Γ(X.left, U ⊓ V)) : ∃ t : Γ(X.left, U) ⊗[K] Γ(X.left, V),
      ∀ (r : analyticPoints X) (hrU : r ∈ pointsIn U) (hrV : r ∈ pointsIn V)
        (hr : r ∈ pointsIn (U ⊓ V)), pairHom hA hB ⟨r, hrU⟩ ⟨r, hrV⟩ t = evalHom r hr u := by
  let A := Γ(X.left, U)
  let B := Γ(X.left, V)
  have eA : hU.fromSpec ≫ X.hom = Spec.map (CommRingCat.ofHom (algebraMap K A)) := by
    rw [fromSpec_comp_hom, hA]
  have eB : hV.fromSpec ≫ X.hom = Spec.map (CommRingCat.ofHom (algebraMap K B)) := by
    rw [fromSpec_comp_hom, hB]
  let ι : pullback hU.fromSpec hV.fromSpec ⟶ Spec (.of (A ⊗[K] B)) :=
    pullback.mapDesc hU.fromSpec hV.fromSpec X.hom ≫ (pullback.congrHom eA eB).hom ≫
      (pullbackSpecIso K A B).hom
  have hι₁ : ι ≫ Spec.map (CommRingCat.ofHom
      (Algebra.TensorProduct.includeLeftRingHom : A →+* A ⊗[K] B)) = pullback.fst _ _ := by
    simp only [ι, Category.assoc, pullbackSpecIso_hom_fst]
    simp only [pullback.congrHom_hom, pullback.mapDesc, pullback.map, Category.comp_id]
    erw [pullback.lift_fst, pullback.lift_fst]
  have hι₂ : ι ≫ Spec.map (CommRingCat.ofHom
      (RingHomClass.toRingHom (Algebra.TensorProduct.includeRight : B →ₐ[K] A ⊗[K] B))) =
      pullback.snd _ _ := by
    simp only [ι, Category.assoc, pullbackSpecIso_hom_snd]
    simp only [pullback.congrHom_hom, pullback.mapDesc, pullback.map, Category.comp_id]
    erw [pullback.lift_snd, pullback.lift_snd]
  let f := pullback.fst hU.fromSpec hV.fromSpec ≫ hU.fromSpec
  have hf : ⊤ ≤ f ⁻¹ᵁ (U ⊓ V) := fun x _ => by
    refine ⟨hU.range_fromSpec.le ⟨_, rfl⟩, ?_⟩
    have : f x = hV.fromSpec (pullback.snd hU.fromSpec hV.fromSpec x) :=
      congrArg (fun g : pullback hU.fromSpec hV.fromSpec ⟶ X.left => g x) pullback.condition
    exact this ▸ hV.range_fromSpec.le ⟨_, rfl⟩
  obtain ⟨t, ht⟩ := (IsClosedImmersion.isAffine_surjective_of_isAffine ι).2
    ((f.appLE (U ⊓ V) ⊤ hf).hom u)
  refine ⟨(Scheme.ΓSpecIso _).hom.hom t, fun r hrU hrV hr => ?_⟩
  let c : Spec (CommRingCat.of K) ⟶ pullback hU.fromSpec hV.fromSpec :=
    pullback.lift (Spec.map (CommRingCat.ofHom (evalHom r hrU)))
      (Spec.map (CommRingCat.ofHom (evalHom r hrV)))
      ((eq_specMap_evalHom hU r hrU).trans (eq_specMap_evalHom hV r hrV).symm)
  have hc : c ≫ f = toHom r := by
    rw [← Category.assoc, pullback.lift_fst, eq_specMap_evalHom]
  have hcι : c ≫ ι = Spec.map (CommRingCat.ofHom (pairHom hA hB ⟨r, hrU⟩ ⟨r, hrV⟩)) := by
    obtain ⟨ω, hω⟩ : ∃ ω, Spec.map ω = c ≫ ι := ⟨_, Spec.map_preimage _⟩
    have h1 : Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom :
        A →+* A ⊗[K] B) ≫ ω) = Spec.map (CommRingCat.ofHom (evalHom r hrU)) := by
      rw [Spec.map_comp, hω, Category.assoc, hι₁, pullback.lift_fst]
    have h2 : Spec.map (CommRingCat.ofHom (RingHomClass.toRingHom
        (Algebra.TensorProduct.includeRight : B →ₐ[K] A ⊗[K] B)) ≫ ω) =
        Spec.map (CommRingCat.ofHom (evalHom r hrV)) := by
      rw [Spec.map_comp, hω, Category.assoc, hι₂, pullback.lift_snd]
    have hl (a : A) : ω.hom (a ⊗ₜ 1) = evalHom r hrU a :=
      DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (Spec.map_injective h1)) a
    have hr (b : B) : ω.hom (1 ⊗ₜ b) = evalHom r hrV b :=
      DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (Spec.map_injective h2)) b
    rw [← hω]
    refine congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun x => ?_))
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      refine Eq.trans ?_ (pairHom_tmul hA hB ⟨r, hrU⟩ ⟨r, hrV⟩ a b).symm
      rw [← hl, ← hr, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  have hc' : ⊤ ≤ c ⁻¹ᵁ ⊤ := fun _ _ => trivial
  have h3 : f.appLE (U ⊓ V) ⊤ hf ≫ c.appLE ⊤ ⊤ hc' =
      (toHom r).appLE (U ⊓ V) ⊤ (le_preimage hr) := by
    rw [Scheme.Hom.appLE_comp_appLE]
    simp only [hc]
  have h4 : ι.appTop ≫ c.appTop ≫ (Scheme.ΓSpecIso (.of K)).hom = (Scheme.ΓSpecIso _).hom ≫
      CommRingCat.ofHom (pairHom hA hB ⟨r, hrU⟩ ⟨r, hrV⟩) := by
    rw [← Category.assoc, ← Scheme.Hom.comp_appTop, hcι, Scheme.ΓSpecIso_naturality]
  have h5 : c.appLE ⊤ ⊤ hc' = c.appTop := Scheme.Hom.appLE_eq_app c
  rw [h5] at h3
  refine (ConcreteCategory.congr_hom h4 t).symm.trans ?_
  refine Eq.trans ?_ (congrArg (fun g => (g ≫ (Scheme.ΓSpecIso (.of K)).hom).hom u) h3)
  exact congrArg (fun z => (c.appTop ≫ (Scheme.ΓSpecIso (.of K)).hom).hom z) ht

/-- Polynomials in finitely many variables have polynomial growth. -/
theorem exists_norm_eval_le_pow {σ : Type*} [Fintype σ] (p : MvPolynomial σ ℂ) :
    ∃ (C : ℝ) (k : ℕ), 0 ≤ C ∧ ∀ y, ‖eval y p‖ ≤ C * (1 + ‖y‖) ^ k := by
  obtain ⟨C, k, hC, h⟩ :=
    FurtherNotions.WeightFiltration.exists_norm_eval_le (rename (Fintype.equivFin σ) p)
  refine ⟨C, k, hC, fun y => ?_⟩
  have h1 := h (y ∘ (Fintype.equivFin σ).symm)
  rw [eval_rename, Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id] at h1
  refine h1.trans ?_
  gcongr
  exact (pi_norm_le_iff_of_nonneg (norm_nonneg y)).2 fun i => norm_le_pi_norm y _

variable {X : Over (Spec (CommRingCat.of ℂ))}

/-- A regular function on the intersection of two affine opens grows no faster than a polynomial on
one of them, over a compact part of the other. -/
theorem exists_norm_evalHom_le [IsSeparated X.hom] [LocallyOfFiniteType X.hom] {U V : X.left.Opens}
    (hU : IsAffineOpen U) (hV : IsAffineOpen V) {σ : Type*} [Fintype σ]
    {π : MvPolynomial σ ℂ →+* Γ(X.left, U)} (hπ : Function.Surjective π)
    (hC : π.comp C = constHom U) (u : Γ(X.left, U ⊓ V)) {S : Set (analyticPoints X)}
    (hS : IsCompact S) (hSV : S ⊆ pointsIn V) :
    ∃ (A : ℝ) (k : ℕ), 0 ≤ A ∧ ∀ (p : analyticPoints X) (hpU : p ∈ pointsIn U)
      (hp : p ∈ pointsIn (U ⊓ V)), p ∈ S →
        ‖evalHom p hp u‖ ≤ A * (1 + ‖coordinates π ⟨p, hpU⟩‖) ^ k := by
  let _ := (constHom U).toAlgebra
  let _ := (constHom V).toAlgebra
  obtain ⟨n, ρ, hρ, hD⟩ := exists_presentation hV
  obtain ⟨t, ht⟩ := exists_pairHom_eq_evalHom hU hV rfl rfl u
  obtain ⟨T, hT⟩ := FurtherNotions.WeightFiltration.exists_eval_eq_pairHom rfl rfl hπ hρ hC hD t
  obtain ⟨A, k, hA, hAk⟩ := exists_norm_eval_le_pow T
  have hc : Continuous fun p : pointsIn V => coordinates ρ p :=
    continuous_pi fun _ => continuous_evalHom _
  obtain ⟨B, hB⟩ := (Subtype.isCompact_iff.2 (by
    rwa [Set.image_preimage_eq_of_subset (by simpa using hSV)]) :
      IsCompact ((↑) ⁻¹' S : Set (pointsIn V))).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨A * (1 + |B|) ^ k, k, by positivity, fun p hpU hp hpS => ?_⟩
  rw [← ht p hpU (hSV hpS) hp, hT]
  refine (hAk _).trans ?_
  rw [mul_assoc, ← mul_pow]
  gcongr
  have h1 : ‖Sum.elim (coordinates π ⟨p, hpU⟩) (coordinates ρ ⟨p, hSV hpS⟩)‖ ≤
      ‖coordinates π ⟨p, hpU⟩‖ + |B| := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
    cases i with
    | inl i =>
      exact (norm_le_pi_norm (coordinates π ⟨p, hpU⟩) i).trans
        (le_add_of_nonneg_right (abs_nonneg B))
    | inr i =>
      exact (norm_le_pi_norm (coordinates ρ ⟨p, hSV hpS⟩) i).trans ((hB ⟨p, hSV hpS⟩ hpS).trans
        ((le_abs_self B).trans (le_add_of_nonneg_left (norm_nonneg _))))
  nlinarith [mul_nonneg (abs_nonneg B) (norm_nonneg (coordinates π ⟨p, hpU⟩))]

end StatementNotions.SchemePoints
