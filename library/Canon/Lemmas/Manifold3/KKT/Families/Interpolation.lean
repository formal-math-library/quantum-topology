/-
The family interpolating two forms on pairs of points.
-/
import Canon.Lemmas.Manifold.DifferentialForm.Leibniz
import Canon.Lemmas.Manifold.DifferentialForm.Local
import Canon.Lemmas.Manifold.Propagator.FormsOn
import Canon.Lemmas.Manifold3.KKT.Families.Primitive
import Canon.Lemmas.Manifold3.KKT.Family

/-!
# Interpolation of two forms

For two-forms `η₀`, `η₁` and a one-form `μ` on `M × M` the form
`η₀ + u (η₁ - η₀) + du ∧ μ` on `ℝ × (M × M)` restricts to `η₀` at `u = 0` and to `η₁` at `u = 1`.
Where `dμ = η₁ - η₀` it is `η₀ + d(u μ)`, so it is closed when `η₀` is.

## Main definitions

* `Manifold3.KKT.parameterWedge β`: the two-form `du ∧ β`.
* `Manifold3.KKT.interpolation η₀ η₁ μ`: the interpolating form.

## Main results

* `Manifold3.KKT.slice_interpolation_zero`, `Manifold3.KKT.slice_interpolation_one`: the ends.
* `Manifold3.KKT.extDeriv_interpolation_eq_zero`: it is closed.
* `Manifold3.KKT.extendsAs_interpolation`: its values at the boundary.
-/

open Set Filter
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold3.KKT

open Manifold

/-- The model space. -/
private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)

section Algebra

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {P' : Type*} [NormedAddCommGroup P'] [NormedSpace ℝ P']

/-- The two-form `du ∧ β` on `ℝ × P`, for a one-form `β` on `P`. -/
def parameterWedge (β : P [⋀^Fin 1]→L[ℝ] ℝ) : (ℝ × P) [⋀^Fin 2]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.alternatizeUncurryFin
    ((ContinuousLinearMap.fst ℝ ℝ P).smulRight
      (β.compContinuousLinearMap (ContinuousLinearMap.snd ℝ ℝ P)))

/-- The value of `du ∧ β`. -/
theorem parameterWedge_apply (β : P [⋀^Fin 1]→L[ℝ] ℝ) (v w : ℝ × P) :
    parameterWedge β ![v, w] = v.1 * β ![w.2] - w.1 * β ![v.2] := by
  have h0 : ∀ a : ℝ × P, (Prod.snd : ℝ × P → P) ∘ ![a] = ![a.2] :=
    fun a => by funext i; fin_cases i; rfl
  have e1 : Fin.removeNth (1 : Fin 2) ![v, w] = ![v] := by funext j; fin_cases j; rfl
  rw [parameterWedge, ContinuousAlternatingMap.alternatizeUncurryFin_apply, Fin.sum_univ_two, e1]
  simp [h0, sub_eq_add_neg]

/-- The form `α₀ + u (α₁ - α₀) + du ∧ β` at the value `u` of the parameter. -/
def interpolate (u : ℝ) (α₀ α₁ : P [⋀^Fin 2]→L[ℝ] ℝ) (β : P [⋀^Fin 1]→L[ℝ] ℝ) :
    (ℝ × P) [⋀^Fin 2]→L[ℝ] ℝ :=
  (α₀ + u • (α₁ - α₀)).compContinuousLinearMap (ContinuousLinearMap.snd ℝ ℝ P) + parameterWedge β

/-- The value of the interpolation. -/
theorem interpolate_apply (u : ℝ) (α₀ α₁ : P [⋀^Fin 2]→L[ℝ] ℝ) (β : P [⋀^Fin 1]→L[ℝ] ℝ)
    (v w : ℝ × P) : interpolate u α₀ α₁ β ![v, w] =
      α₀ ![v.2, w.2] + u * (α₁ ![v.2, w.2] - α₀ ![v.2, w.2]) +
        (v.1 * β ![w.2] - w.1 * β ![v.2]) := by
  have h2 : (Prod.snd : ℝ × P → P) ∘ ![v, w] = ![v.2, w.2] := by
    funext i; fin_cases i <;> rfl
  simp [interpolate, parameterWedge_apply, h2]

/-- Interpolation commutes with pull-back along linear maps of the points. -/
theorem interpolate_comp (u : ℝ) (α₀ α₁ : P [⋀^Fin 2]→L[ℝ] ℝ) (β : P [⋀^Fin 1]→L[ℝ] ℝ)
    (L : P' →L[ℝ] P) :
    (interpolate u α₀ α₁ β).compContinuousLinearMap
        ((ContinuousLinearMap.fst ℝ ℝ P').prod (L.comp (ContinuousLinearMap.snd ℝ ℝ P'))) =
      interpolate u (α₀.compContinuousLinearMap L) (α₁.compContinuousLinearMap L)
        (β.compContinuousLinearMap L) := by
  refine ContinuousAlternatingMap.ext_fin_two fun v w => ?_
  have h1 : ∀ a : ℝ × P', (L : P' → P) ∘ ![a.2] = ![L a.2] := fun a => by
    funext i; fin_cases i; rfl
  have h2 : (L : P' → P) ∘ ![v.2, w.2] = ![L v.2, L w.2] := by
    funext i; fin_cases i <;> rfl
  have h3 : ⇑((ContinuousLinearMap.fst ℝ ℝ P').prod (L.comp (ContinuousLinearMap.snd ℝ ℝ P'))) ∘
      ![v, w] = ![(v.1, L v.2), (w.1, L w.2)] := by
    funext i; fin_cases i <;> rfl
  simp [ContinuousAlternatingMap.compContinuousLinearMap_apply, interpolate_apply, h1, h2, h3]

/-- Interpolation of smooth data is smooth. -/
theorem contDiffOn_interpolate {s : Set P'} {u : P' → ℝ} {α₀ α₁ : P' → P [⋀^Fin 2]→L[ℝ] ℝ}
    {β : P' → P [⋀^Fin 1]→L[ℝ] ℝ} (hu : ContDiffOn ℝ ∞ u s) (h₀ : ContDiffOn ℝ ∞ α₀ s)
    (h₁ : ContDiffOn ℝ ∞ α₁ s) (hβ : ContDiffOn ℝ ∞ β s) :
    ContDiffOn ℝ ∞ (fun q => interpolate (u q) (α₀ q) (α₁ q) (β q)) s := by
  let π₂ : (P [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ] (ℝ × P) [⋀^Fin 2]→L[ℝ] ℝ :=
    ContinuousAlternatingMap.compContinuousLinearMapCLM (ContinuousLinearMap.snd ℝ ℝ P)
  let π₁ : (P [⋀^Fin 1]→L[ℝ] ℝ) →L[ℝ] (ℝ × P) [⋀^Fin 1]→L[ℝ] ℝ :=
    ContinuousAlternatingMap.compContinuousLinearMapCLM (ContinuousLinearMap.snd ℝ ℝ P)
  let S : ((ℝ × P) [⋀^Fin 1]→L[ℝ] ℝ) →L[ℝ] (ℝ × P →L[ℝ] (ℝ × P) [⋀^Fin 1]→L[ℝ] ℝ) :=
    ContinuousLinearMap.smulRightL ℝ (ℝ × P) ((ℝ × P) [⋀^Fin 1]→L[ℝ] ℝ)
      (ContinuousLinearMap.fst ℝ ℝ P)
  let A : (ℝ × P →L[ℝ] (ℝ × P) [⋀^Fin 1]→L[ℝ] ℝ) →L[ℝ] (ℝ × P) [⋀^Fin 2]→L[ℝ] ℝ :=
    ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ (ℝ × P) ℝ
  have ha : ContDiffOn ℝ ∞ (fun q => π₂ (α₀ q + u q • (α₁ q - α₀ q))) s :=
    π₂.contDiff.comp_contDiffOn (h₀.add (hu.smul (h₁.sub h₀)))
  have hb : ContDiffOn ℝ ∞ (fun q => (A.comp (S.comp π₁)) (β q)) s :=
    (A.comp (S.comp π₁)).contDiff.comp_contDiffOn hβ
  exact (ha.add hb).congr fun q _ => rfl

/-- A form of positive degree composed with zero vanishes. -/
theorem compContinuousLinearMap_zero {n : ℕ} {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] (α : B [⋀^Fin (n + 1)]→L[ℝ] ℝ) :
    α.compContinuousLinearMap (0 : A →L[ℝ] B) = 0 :=
  ContinuousAlternatingMap.ext fun _ => α.toContinuousMultilinearMap.map_coord_zero 0 rfl

/-- Interpolation between zero forms vanishes. -/
theorem interpolate_zero (u : ℝ) (α₀ α₁ : P [⋀^Fin 2]→L[ℝ] ℝ) (β : P [⋀^Fin 1]→L[ℝ] ℝ)
    (h₀ : α₀ = 0) (h₁ : α₁ = 0) (hβ : β = 0) : interpolate u α₀ α₁ β = 0 := by
  refine ContinuousAlternatingMap.ext_fin_two fun v w => ?_
  simp [interpolate_apply, h₀, h₁, hβ]

end Algebra

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- The form `η₀ + u (η₁ - η₀) + du ∧ μ` on `ℝ × (M × M)`. -/
def interpolation (η₀ η₁ : (p : M × M) → TangentSpace ((𝓡 3).prod (𝓡 3)) p [⋀^Fin 2]→L[ℝ] ℝ)
    (μ : (p : M × M) → TangentSpace ((𝓡 3).prod (𝓡 3)) p [⋀^Fin 1]→L[ℝ] ℝ) (q : ℝ × (M × M)) :
    TangentSpace familyModel q [⋀^Fin 2]→L[ℝ] ℝ :=
  interpolate (P := E₃ × E₃) q.1 (η₀ q.2) (η₁ q.2) (μ q.2)

variable {η₀ η₁ : (p : M × M) → TangentSpace ((𝓡 3).prod (𝓡 3)) p [⋀^Fin 2]→L[ℝ] ℝ}
  {μ : (p : M × M) → TangentSpace ((𝓡 3).prod (𝓡 3)) p [⋀^Fin 1]→L[ℝ] ℝ}

/-- The value of the interpolation. -/
theorem interpolation_apply (u : ℝ) (p : M × M) (v w : ℝ × (E₃ × E₃)) :
    interpolation η₀ η₁ μ (u, p) ![v, w] =
      η₀ p ![v.2, w.2] + u * (η₁ p ![v.2, w.2] - η₀ p ![v.2, w.2]) +
        (v.1 * μ p ![w.2] - w.1 * μ p ![v.2]) :=
  interpolate_apply (P := E₃ × E₃) u (η₀ p) (η₁ p) (μ p) v w

/-- The slice at `u` of the interpolation. -/
theorem slice_interpolation (u : ℝ) :
    slice (interpolation η₀ η₁ μ) u = fun p => η₀ p + u • (η₁ p - η₀ p) := by
  funext p
  refine ContinuousAlternatingMap.ext_fin_two (E := E₃ × E₃) fun v w => ?_
  have h : (ContinuousLinearMap.inr ℝ ℝ (E₃ × E₃) : E₃ × E₃ → ℝ × (E₃ × E₃)) ∘ ![v, w] =
      ![(0, v), (0, w)] := by
    funext i; fin_cases i <;> rfl
  refine ((congrArg (fun f : Fin 2 → ℝ × (E₃ × E₃) =>
    interpolation η₀ η₁ μ (u, p) f) h).trans (interpolation_apply u p (0, v) (0, w))).trans ?_
  show η₀ p ![v, w] + u * (η₁ p ![v, w] - η₀ p ![v, w]) + (0 * _ - 0 * _) =
    η₀ p ![v, w] + u • (η₁ p ![v, w] - η₀ p ![v, w])
  simp

/-- The slice at zero is the first form. -/
theorem slice_interpolation_zero : slice (interpolation η₀ η₁ μ) 0 = η₀ := by
  rw [slice_interpolation]
  funext p
  simp

/-- The slice at one is the second form. -/
theorem slice_interpolation_one : slice (interpolation η₀ η₁ μ) 1 = η₁ := by
  rw [slice_interpolation]
  funext p
  simp

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
/-- The derivative of `(u, x) ↦ (u, Q x)`. -/
theorem mfderiv_fst_comp_snd {N : Type*} [TopologicalSpace N] [ChartedSpace (ModelProd E₃ E₃) N]
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {Q : P → N} {q : ℝ × P} (hQ : MDifferentiableAt 𝓘(ℝ, P) ((𝓡 3).prod (𝓡 3)) Q q.2) :
    (mfderiv 𝓘(ℝ, ℝ × P) familyModel (fun w : ℝ × P => (w.1, Q w.2)) q :
        ℝ × P →L[ℝ] ℝ × (E₃ × E₃)) =
      (ContinuousLinearMap.fst ℝ ℝ P).prod
        ((mfderiv 𝓘(ℝ, P) ((𝓡 3).prod (𝓡 3)) Q q.2).comp (ContinuousLinearMap.snd ℝ ℝ P)) := by
  have h1 : HasMFDerivAt 𝓘(ℝ, ℝ × P) 𝓘(ℝ, ℝ) (fun w : ℝ × P => w.1) q
      (ContinuousLinearMap.fst ℝ ℝ P) :=
    hasFDerivAt_fst.hasMFDerivAt
  have h2 : HasMFDerivAt 𝓘(ℝ, ℝ × P) 𝓘(ℝ, P) (fun w : ℝ × P => w.2) q
      (ContinuousLinearMap.snd ℝ ℝ P) :=
    hasFDerivAt_snd.hasMFDerivAt
  exact (h1.prodMk (hQ.hasMFDerivAt.comp q h2)).mfderiv

/-- The interpolation pulled back by `(u, x) ↦ (u, Q x)`. -/
theorem interpolation_pullback {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (Q : P → M × M) (q : ℝ × P) :
    (interpolation η₀ η₁ μ (q.1, Q q.2)).compContinuousLinearMap
        (mfderiv 𝓘(ℝ, ℝ × P) familyModel (fun w : ℝ × P => (w.1, Q w.2)) q) =
      interpolate (P := P) q.1
        ((η₀ (Q q.2)).compContinuousLinearMap (mfderiv 𝓘(ℝ, P) ((𝓡 3).prod (𝓡 3)) Q q.2))
        ((η₁ (Q q.2)).compContinuousLinearMap (mfderiv 𝓘(ℝ, P) ((𝓡 3).prod (𝓡 3)) Q q.2))
        ((μ (Q q.2)).compContinuousLinearMap (mfderiv 𝓘(ℝ, P) ((𝓡 3).prod (𝓡 3)) Q q.2)) := by
  by_cases hQ : MDifferentiableAt 𝓘(ℝ, P) ((𝓡 3).prod (𝓡 3)) Q q.2
  · refine Eq.trans ?_ (interpolate_comp (P := E₃ × E₃) (P' := P) q.1 (η₀ (Q q.2)) (η₁ (Q q.2)) (μ (Q q.2))
      (mfderiv 𝓘(ℝ, P) ((𝓡 3).prod (𝓡 3)) Q q.2))
    exact congrArg (fun L : ℝ × P →L[ℝ] ℝ × (E₃ × E₃) =>
      (interpolate (P := E₃ × E₃) q.1 (η₀ (Q q.2)) (η₁ (Q q.2))
        (μ (Q q.2))).compContinuousLinearMap L) (mfderiv_fst_comp_snd hQ)
  · have h : ¬ MDifferentiableAt 𝓘(ℝ, ℝ × P) familyModel (fun w : ℝ × P => (w.1, Q w.2)) q := by
      intro hd
      refine hQ ?_
      have hi : MDifferentiableAt 𝓘(ℝ, P) 𝓘(ℝ, ℝ × P) (fun x : P => (q.1, x)) q.2 :=
        mdifferentiableAt_iff_differentiableAt.2 ((differentiableAt_const _).prodMk differentiableAt_id)
      exact mdifferentiableAt_snd.comp q.2 (hd.comp q.2 hi)
    rw [mfderiv_zero_of_not_mdifferentiableAt h, mfderiv_zero_of_not_mdifferentiableAt hQ]
    exact (compContinuousLinearMap_zero (A := ℝ × P) (B := ℝ × (E₃ × E₃)) _).trans
      (interpolate_zero (P := P) q.1 _ _ _
        (compContinuousLinearMap_zero (A := P) (B := E₃ × E₃) (η₀ (Q q.2)))
        (compContinuousLinearMap_zero (A := P) (B := E₃ × E₃) (η₁ (Q q.2)))
        (compContinuousLinearMap_zero (A := P) (B := E₃ × E₃) (μ (Q q.2)))).symm

variable [IsManifold (𝓡 3) ∞ M]

omit [IsManifold (𝓡 3) ∞ M] in
/-- Two forms with the same boundary value and a primitive of their difference vanishing on the
faces give a family with that boundary value. -/
theorem extendsAs_interpolation {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {k : ℕ}
    {Q : P → M × M} {dom : Set P} {depth : Fin k → P →L[ℝ] ℝ}
    {G : P → E₃} {B : ℝ × P → (ℝ × P) [⋀^Fin 2]→L[ℝ] ℝ}
    (h₀ : HasBoundaryValue η₀ Q dom depth G) (h₁ : HasBoundaryValue η₁ Q dom depth G)
    (hμ : VanishesOnFaces μ Q dom depth)
    (hB : ∀ i, ∀ q : ℝ × P, q.2 ∈ dom → depth i q.2 = 0 → ∀ a b : ℝ × P, depth i a.2 = 0 →
      depth i b.2 = 0 → B q ![a, b] = constantDirectionValue G q ![a, b]) :
    ExtendsAs (interpolation η₀ η₁ μ) Q dom depth B := by
  obtain ⟨F₀, hF₀, hi₀, hf₀⟩ := h₀
  obtain ⟨F₁, hF₁, hi₁, hf₁⟩ := h₁
  obtain ⟨Fμ, hFμ, hiμ, hfμ⟩ := hμ
  refine ⟨fun q => interpolate q.1 (F₀ q.2) (F₁ q.2) (Fμ q.2), ?_, fun q hq hpos => ?_, ?_⟩
  · have hm : MapsTo Prod.snd ((univ : Set ℝ) ×ˢ dom) dom := fun q hq => hq.2
    exact contDiffOn_interpolate contDiff_fst.contDiffOn
      (hF₀.comp contDiff_snd.contDiffOn hm) (hF₁.comp contDiff_snd.contDiffOn hm)
      (hFμ.comp contDiff_snd.contDiffOn hm)
  · show interpolate q.1 (F₀ q.2) (F₁ q.2) (Fμ q.2) = _
    rw [hi₀ q.2 hq hpos, hi₁ q.2 hq hpos, hiμ q.2 hq hpos]
    exact (interpolation_pullback Q q).symm
  · intro i q hq h0 a b ha hb
    rw [hB i q hq h0 a b ha hb, interpolate_apply, hfμ i q.2 hq h0 a.2 ha, hfμ i q.2 hq h0 b.2 hb,
      hf₀ i q.2 hq h0 a.2 b.2 ha hb, hf₁ i q.2 hq h0 a.2 b.2 ha hb]
    simp only [sub_self, mul_zero, add_zero]
    exact congrArg (solidAngleForm (G q.2)) (funext fun j => by fin_cases j <;> rfl)

/-- The one-form `u μ` on `ℝ × (M × M)`. -/
def scaledPrimitive (μ : (p : M × M) → TangentSpace ((𝓡 3).prod (𝓡 3)) p [⋀^Fin 1]→L[ℝ] ℝ) :
    (q : ℝ × (M × M)) → TangentSpace familyModel q [⋀^Fin 1]→L[ℝ] ℝ := fun q =>
  q.1 • Manifold.pullback familyModel ((𝓡 3).prod (𝓡 3)) Prod.snd μ q

/-- `u μ` is smooth where `μ` is. -/
theorem isSmoothFormOn_scaledPrimitive {U : Set (M × M)} (hU : IsOpen U)
    (hμ : IsSmoothFormOn ((𝓡 3).prod (𝓡 3)) U μ) :
    IsSmoothFormOn familyModel (Prod.snd ⁻¹' U) (scaledPrimitive μ) :=
  IsSmoothFormOn.fun_smul (U := univ)
    (by
      rw [inter_univ]
      exact hμ.pullback (hU.preimage continuous_snd) (fun x _ => contMDiff_snd x)
        (mapsTo_preimage _ _))
    contMDiff_fst (subset_univ _)

/-- Near any parameter and any point of an open set where `dμ = η₁ - η₀`, the interpolation is
`η₀ + d(u μ)`. -/
theorem interpolation_eq_add_extDeriv {U : Set (M × M)} (hU : IsOpen U)
    (hμ : IsSmoothFormOn ((𝓡 3).prod (𝓡 3)) U μ)
    (hd : ∀ p ∈ U, Manifold.extDeriv ((𝓡 3).prod (𝓡 3)) μ p = η₁ p - η₀ p) {q : ℝ × (M × M)}
    (hq : q.2 ∈ U) :
    interpolation η₀ η₁ μ q =
      Manifold.pullback familyModel ((𝓡 3).prod (𝓡 3)) Prod.snd η₀ q +
        Manifold.extDeriv familyModel (scaledPrimitive μ) q := by
  have hV : IsOpen (Prod.snd ⁻¹' U : Set (ℝ × (M × M))) := hU.preimage continuous_snd
  have hs : ∀ x ∈ Prod.snd ⁻¹' U,
      ContMDiffAt familyModel ((𝓡 3).prod (𝓡 3)) ∞ (Prod.snd : ℝ × (M × M) → M × M) x :=
    fun x _ => contMDiff_snd x
  have hsm := hμ.pullback hV hs (mapsTo_preimage _ _)
  refine ContinuousAlternatingMap.ext_fin_two fun v w => ?_
  have hf : MDifferentiableAt familyModel 𝓘(ℝ, ℝ) (fun x : ℝ × (M × M) => x.1) q :=
    mdifferentiableAt_fst
  have hL := extDeriv_bilinear_comp_apply (I := familyModel) (ContinuousLinearMap.mul ℝ ℝ) hf
    ((hsm q hq).differentiableWithinAt (by simp)) ![v, w]
  rw [ContinuousAlternatingMap.add_apply]
  refine Eq.trans ?_ (congrArg₂ (· + ·) rfl hL.symm)
  rw [hμ.extDeriv_pullback hV hs (mapsTo_preimage _ _) (show q ∈ Prod.snd ⁻¹' U from hq),
    Fin.sum_univ_two]
  simp only [mfderiv_fst, pullback_apply, mfderiv_snd]
  rw [hd _ hq]
  have h0 : Fin.removeNth (0 : Fin 2) ![v, w] = ![w] := by funext j; fin_cases j; rfl
  have h1 : Fin.removeNth (1 : Fin 2) ![v, w] = ![v] := by funext j; fin_cases j; rfl
  rw [h0, h1]
  refine (interpolation_apply q.1 q.2 v w).trans ?_
  have e2 : (fun i => (![v, w] i).2) = ![v.2, w.2] := by funext i; fin_cases i <;> rfl
  have e1 : ∀ a : TangentSpace familyModel q, (fun i : Fin 1 => (![a] i).2) = ![a.2] := fun a => by
    funext i; fin_cases i; rfl
  show _ = η₀ q.2 (fun i => (![v, w] i).2) +
    (((1 : ℤ) • (v.1 * μ q.2 fun i => (![w] i).2) +
        (-1 : ℤ) ^ 1 • (w.1 * μ q.2 fun i => (![v] i).2)) +
      q.1 * (η₁ q.2 (fun i => (![v, w] i).2) - η₀ q.2 (fun i => (![v, w] i).2)))
  rw [e2, e1, e1]
  simp
  ring!

/-- **The interpolation is smooth** where the data is and `dμ = η₁ - η₀`. -/
theorem isSmoothFormOn_interpolation {U : Set (M × M)} (hU : IsOpen U)
    (h₀ : IsSmoothFormOn ((𝓡 3).prod (𝓡 3)) U η₀)
    (hμ : IsSmoothFormOn ((𝓡 3).prod (𝓡 3)) U μ)
    (hd : ∀ p ∈ U, Manifold.extDeriv ((𝓡 3).prod (𝓡 3)) μ p = η₁ p - η₀ p) :
    IsSmoothFormOn familyModel (Prod.snd ⁻¹' U) (interpolation η₀ η₁ μ) := by
  have hV : IsOpen (Prod.snd ⁻¹' U : Set (ℝ × (M × M))) := hU.preimage continuous_snd
  have hs : ∀ x ∈ Prod.snd ⁻¹' U,
      ContMDiffAt familyModel ((𝓡 3).prod (𝓡 3)) ∞ (Prod.snd : ℝ × (M × M) → M × M) x :=
    fun x _ => contMDiff_snd x
  have hu := isSmoothFormOn_scaledPrimitive hU hμ
  exact ((h₀.pullback hV hs (mapsTo_preimage _ _)).add (hu.extDeriv hV)).congr hV
    fun q hq => interpolation_eq_add_extDeriv hU hμ hd hq

/-- **The interpolation is closed** where `η₀` is and `dμ = η₁ - η₀`. -/
theorem extDeriv_interpolation_eq_zero {U : Set (M × M)} (hU : IsOpen U)
    (h₀ : IsSmoothFormOn ((𝓡 3).prod (𝓡 3)) U η₀)
    (hc : ∀ p ∈ U, Manifold.extDeriv ((𝓡 3).prod (𝓡 3)) η₀ p = 0)
    (hμ : IsSmoothFormOn ((𝓡 3).prod (𝓡 3)) U μ)
    (hd : ∀ p ∈ U, Manifold.extDeriv ((𝓡 3).prod (𝓡 3)) μ p = η₁ p - η₀ p) {q : ℝ × (M × M)}
    (hq : q.2 ∈ U) : Manifold.extDeriv familyModel (interpolation η₀ η₁ μ) q = 0 := by
  have hV : IsOpen (Prod.snd ⁻¹' U : Set (ℝ × (M × M))) := hU.preimage continuous_snd
  have hs : ∀ x ∈ Prod.snd ⁻¹' U,
      ContMDiffAt familyModel ((𝓡 3).prod (𝓡 3)) ∞ (Prod.snd : ℝ × (M × M) → M × M) x :=
    fun x _ => contMDiff_snd x
  have hu := isSmoothFormOn_scaledPrimitive hU hμ
  rw [extDeriv_congr_of_eqOn hV
      (η' := Manifold.pullback familyModel ((𝓡 3).prod (𝓡 3)) Prod.snd η₀ +
        Manifold.extDeriv familyModel (scaledPrimitive μ))
      (fun x hx => interpolation_eq_add_extDeriv hU hμ hd hx)
      (show q ∈ Prod.snd ⁻¹' U from hq),
    (h₀.pullback hV hs (mapsTo_preimage _ _)).extDeriv_add (hu.extDeriv hV)
      (show q ∈ Prod.snd ⁻¹' U from hq),
    h₀.extDeriv_pullback hV hs (mapsTo_preimage _ _) (show q ∈ Prod.snd ⁻¹' U from hq),
    extDeriv_extDeriv_apply hV hu (show q ∈ Prod.snd ⁻¹' U from hq), add_zero]
  refine ContinuousAlternatingMap.ext fun v => ?_
  rw [pullback_apply, hc _ hq]
  rfl

end Manifold3.KKT

end
