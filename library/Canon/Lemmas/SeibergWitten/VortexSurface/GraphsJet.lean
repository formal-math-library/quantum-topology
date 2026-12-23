/-
Derivatives of functions on several surfaces near holomorphic curves.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.DeformedOperators
import Canon.Lemmas.SeibergWitten.VortexSurface.GraphDictionary
import Canon.Lemmas.SeibergWitten.VortexSurface.GraphProper
import Canon.Lemmas.SeibergWitten.VortexSurface.SurfaceField

/-!
# Derivatives of functions on several surfaces

We compare derivatives, and the deformed linearised equation, of a function on finitely many
surfaces near holomorphic curves with those on each surface, also after multiplication by a function
of the time. The normal field of such a function satisfies the corresponding equation.

## Main results

* `SeibergWitten.VortexSurface.surfaceOperator_graphs`: the deformed equation on each surface.
* `SeibergWitten.VortexSurface.inner_value_eq`: the equation of the normal field.
* `SeibergWitten.VortexSurface.norm_values_le`: the size of the normal field and of its equation.
-/

open Complex EmbeddedContact FarFloer.Taubes Filter Manifold MeasureTheory
open MonopoleFloer Set SeibergWitten.LargeField Topology
open scoped ContDiff Matrix Quaternion RealInnerProductSpace

noncomputable section

universe u

namespace SeibergWitten.VortexSurface

section Sum

variable {M : Type u} {n : ℕ} {C : Fin n → Parametrisation M} {X : (k : Fin n) → (C k).Domain → ℂ}
  (g : (sumCurve (.refl (Fin n)) C).Domain → ℂ) {k : Fin n} (z : (C k).Domain)

/-- The derivatives of a function on a union. -/
theorem fieldJet_toSum : fieldJet (onSum (.refl _) X) g (toSum (.refl _) C k z) =
    fieldJet (X k) (fun z => g (toSum (.refl _) C k z)) z := by
  have h (a : ℂ) := congrArg (fun L : ℂ →L[ℝ] ℂ => L a) (mfderiv_toSum (F := g) z)
  exact Prod.ext rfl (Prod.ext (h (X k z)) (h (I * X k z)))

/-- The linear equation on a union, at a point of a piece. -/
theorem surfaceOperator_toSum (hz : z ∈ (C k).interior) :
    surfaceOperator (sumCurve (.refl (Fin n)) C) (onSum (.refl _) X) 0 g (toSum (.refl _) C k z) =
      surfaceOperator (C k) (X k) 0 (fun z => g (toSum (.refl _) C k z)) z := by
  refine (surfaceOperator_zero_eq _ g (toSum_mem_interior.2 hz)).trans
    (Eq.trans ?_ (surfaceOperator_zero_eq _ _ hz).symm)
  exact congrArg (fun j : ℂ × ℂ × ℂ => j.2.1 + I * j.2.2) (fieldJet_toSum g z)

/-- A function that is given on each piece, at a point of a piece. -/
theorem onSum_toSum {W : Type*} (f : (k : Fin n) → (C k).Domain → W) :
    onSum (.refl _) f (toSum (.refl _) C k z) = f k z := rfl

variable {g z} in
/-- The neighbourhoods of a point of a piece. -/
theorem eventually_nhds_toSum {p : (sumCurve (.refl (Fin n)) C).Domain → Prop} :
    (∀ᶠ z in 𝓝 (toSum (.refl _) C k z), p z) ↔ ∀ᶠ z in 𝓝 z, p (toSum (.refl _) C k z) := by
  have h := isOpenEmbedding_toSum.map_nhds_eq (f := toSum (.refl _) C k) z
  exact (iff_of_eq (congrArg (fun F : Filter _ => ∀ᶠ z in F, p z) h)).symm

end Sum

section Jet

variable {Y : Type u} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {v : Y → Fin 3 → ℝ} {α : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (y : Y) → TangentSpace (𝓡 3) y →L[ℝ] TangentSpace (𝓡 3) y}
  {E : TangentBundle (𝓡 3) Y → Y} (C : NormalGraph α J (leftMul he v) E) (σ : ℝ → Y → ℍ[ℝ])
  (z : C.curve.Domain)

/-- The deformed equations of several surfaces. -/
theorem surfaceOperator_graphs {n : ℕ} (G : Fin n → NormalGraph α J (leftMul he v) E)
    (g : (graphsCurve G).Domain → ℂ) {k : Fin n} {z : (G k).curve.Domain}
    (hz : z ∈ (G k).curve.interior) (δ : ℝ) (θ : ℝ → ℝ) :
    let ι := toSum (.refl _) (fun k => (G k).curve) k
    let X : (graphsCurve G).Domain → ℂ := onSum (.refl _) fun k => (G k).field
    surfaceOperator (graphsCurve G) X 0 g (ι z) - graphsTerm G δ θ (ι z) (fieldJet X g (ι z)) =
      surfaceOperator (G k).curve (G k).field 0 (g ∘ ι) z - deformedTerm α J (leftMul he v) E
        (G k).curve (G k).frame (G k).field (G k).function δ θ z
          (fieldJet (G k).field (g ∘ ι) z) := by
  intro ι X
  have h1 : surfaceOperator (graphsCurve G) X 0 g (ι z) =
      surfaceOperator (G k).curve (G k).field 0 (g ∘ ι) z :=
    surfaceOperator_toSum (C := fun k => (G k).curve) (X := fun k => (G k).field) g z hz
  have h2 : fieldJet X g (ι z) = fieldJet (G k).field (g ∘ ι) z :=
    fieldJet_toSum (C := fun k => (G k).curve) (X := fun k => (G k).field) g z
  have h3 : graphsTerm G δ θ (ι z) = deformedTerm α J (leftMul he v) E (G k).curve (G k).frame
      (G k).field (G k).function δ θ z := by
    rw [graphsTerm]
    exact onSum_toSum (C := fun k => (G k).curve) z fun k => deformedTerm α J (leftMul he v) E
      (G k).curve (G k).frame (G k).field (G k).function δ θ
  rw [h1, h2, h3]

/-- The conormal spinors are linear in the number. -/
theorem exists_linearMap_graphSpinor :
    ∃ L : ℂ →ₗ[ℝ] ℍ[ℝ], ∀ c, graphSpinor C z σ c = L c :=
  ⟨LinearMap.mulLeft ℝ (graphTangent C z)⁻¹ ∘ₗ LinearMap.mulLeft ℝ (imQ (v (C.map z).2)) ∘ₗ
    (discDeriv α J E C.curve C.frame σ C.function z).toLinearMap ∘ₗ LinearMap.mulLeft ℝ I,
    fun _ => rfl⟩

variable {σ z} in
/-- Functions of the time on the surface. -/
theorem hasMFDerivAt_comp_map (hz : z ∈ C.curve.interior) {β : ℝ × Y → ℝ} {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hβ : ∀ᶠ q in 𝓝 (C.map z), β q = φ q.1) :
    ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ (β ∘ C.map) z ∧
      HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) (β ∘ C.map) z (deriv φ (C.map z).1 •
        ((ContinuousLinearMap.fst ℝ ℝ Space).comp (curveDeriv (moved E C.curve
          (frameSection α J C.curve C.frame C.function ())) z))) := by
  have := C.t2Space
  have h1 := C.contMDiffOn_map.contMDiffAt (isOpen_punctured.mem_nhds hz)
  have h2 : β ∘ C.map =ᶠ[𝓝 z] fun z => φ (C.map z).1 := h1.continuousAt.eventually hβ
  refine ⟨(hφ.contMDiff.contMDiffAt.comp z h1.fst).congr_of_eventuallyEq h2,
    HasMFDerivAt.congr_of_eventuallyEq ?_ h2⟩
  have h3 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) (fun z => (C.map z).1) z
      ((ContinuousLinearMap.fst ℝ ℝ Space).comp (curveDeriv (moved E C.curve
        (frameSection α J C.curve C.frame C.function ())) z)) :=
    (h1.fst.mdifferentiableAt (by simp)).hasMFDerivAt
  have h4 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) φ (C.map z).1
      (deriv φ (C.map z).1 • ContinuousLinearMap.id ℝ ℝ) := by
    have h5 : deriv φ (C.map z).1 • ContinuousLinearMap.id ℝ ℝ =
        ContinuousLinearMap.toSpanSingleton ℝ (deriv φ (C.map z).1) := by
      ext
      simp
    rw [h5]
    exact (hφ.differentiable (by simp) (C.map z).1).hasDerivAt.hasFDerivAt.hasMFDerivAt
  exact h4.comp z h3

variable {z} in
/-- Functions on the surface that are cut off at certain times. -/
theorem norm_fieldJet_mul_le (hz : z ∈ C.curve.interior) {β : ℝ × Y → ℝ} (hβ : ∀ p, β p ∈ Icc 0 1)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφ1 : ∀ t, |deriv φ t| ≤ 1)
    (hβφ : ∀ᶠ q in 𝓝 (C.map z), β q = φ q.1) {M : ℝ} (hM : ∀ a, |(curveDeriv (moved E C.curve
      (frameSection α J C.curve C.frame C.function ())) z (C.field z * a)).1| ≤ M * ‖a‖)
    {g : C.curve.Domain → ℂ} (hg : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ g z) :
    let g' (z : C.curve.Domain) : ℂ := β (C.map z) * g z
    ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ g' z ∧
      ‖fieldJet C.field g' z‖ ≤ (1 + M) * ‖fieldJet C.field g z‖ ∧
      (β (C.map z) = 1 → fieldJet C.field g' z = fieldJet C.field g z) := by
  intro g'
  obtain ⟨h1, h2⟩ := hasMFDerivAt_comp_map C hz hφ hβφ
  have h4 := fieldJet_ofReal_mul (X := C.field) h2 (hg.mdifferentiableAt (by simp))
  set D : ℂ →L[ℝ] ℝ := deriv φ (C.map z).1 • ((ContinuousLinearMap.fst ℝ ℝ Space).comp
    (curveDeriv (moved E C.curve (frameSection α J C.curve C.frame C.function ())) z))
  have hM0 : 0 ≤ M := by simpa using (abs_nonneg _).trans (hM 1)
  have h5 (a : ℂ) (ha : ‖a‖ = 1) : ‖(D (C.field z * a) : ℂ)‖ ≤ M := by
    have h6 := (hM a).trans_eq (by rw [ha, mul_one])
    rw [norm_real, Real.norm_eq_abs]
    exact (abs_mul _ _).trans_le ((mul_le_mul (hφ1 _) h6 (abs_nonneg _) zero_le_one).trans_eq
      (one_mul M))
  have h6 := h5 1 norm_one
  have h7 := h5 I norm_I
  rw [mul_one] at h6
  rw [mul_comm] at h7
  refine ⟨(h1.smul hg).congr_of_eventuallyEq (.of_forall fun z => (real_smul (x := _)).symm),
    (congrArg norm h4).trans_le ((norm_add_le _ _).trans ?_), fun h1 => h4.trans ?_⟩
  · have h9 : ‖g z‖ ≤ ‖fieldJet C.field g z‖ := norm_fst_le (fieldJet C.field g z)
    rw [add_mul, norm_smul, Function.comp_apply, Real.norm_of_nonneg (hβ _).1]
    refine add_le_add (mul_le_mul_of_nonneg_right (hβ _).2 (norm_nonneg _)) ?_
    rw [Prod.norm_mk, norm_zero, Prod.norm_mk, norm_mul, norm_mul]
    exact max_le (by positivity) (max_le (by gcongr) (by gcongr))
  · have h8 : deriv φ (C.map z).1 = 0 := by
      refine IsLocalMax.deriv_eq_zero ?_
      have h8 : Continuous fun t : ℝ => (t, (C.map z).2) := by fun_prop
      filter_upwards [h8.continuousAt.eventually hβφ] with t ht
      rw [← ht, ← hβφ.self_of_nhds, h1]
      exact (hβ _).2
    have h9 (a : ℂ) : D a = 0 := by
      show deriv φ (C.map z).1 * _ = 0
      rw [h8, zero_mul]
    rw [h9, h9, Function.comp_apply, h1, one_smul]
    simp

end Jet

variable {Y : Type u} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : Y → Fin 3 → ℝ}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
  (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v) (hv1 : ∀ y, v y ⬝ᵥ v y = 1)
  {α : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (y : Y) → TangentSpace (𝓡 3) y →L[ℝ] TangentSpace (𝓡 3) y}
  {E : TangentBundle (𝓡 3) Y → Y} (C : NormalGraph α J (leftMul he v) E)
  {Ω : Set (ℝ × Y)} {σ P B : ℝ → Y → ℍ[ℝ]}
  (hσ : IsNormalSection he u (fun _ => v) Ω σ P B) {d : ℝ} {foot : ℝ × Y → ℝ × Y}
  {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]} (hd : IsRetraction e σ d foot R) {z : C.curve.Domain}
  (hz : z ∈ C.curve.interior) (hΩ : C.map z ∈ interior Ω)
  (h0 : ∀ᶠ z' in 𝓝 z, σ (C.map z').1 (C.map z').2 = 0)

include hu hu0 hv hv1 hσ hz hΩ h0 hd

/-- The deformed equation with further unknowns, against a conormal spinor. -/
theorem inner_value_eq {g : C.curve.Domain → ℂ}
    (hg : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ g C.curve.interior) {η : ℝ → Y → ℍ[ℝ]}
    (hη : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => η p.1 p.2)
    (hηs : IsTestField Ω (spread σ d foot η))
    (hηv : ∀ t y, imQ (v y) * η t y = η t y * imQ (direction he u y))
    (hηg : ∀ᶠ z' in 𝓝 z,
      η (C.map z').1 (C.map z').2 = discDeriv α J E C.curve C.frame σ C.function z' (g z'))
    {θ : ℝ → ℝ} {δ : ℝ} {m : ℕ} {s : Fin m → ℝ} {H : Fin m → ℝ → Y → ℍ[ℝ]} {x : ℍ[ℝ]} {c r : ℂ}
    (hx : x = graphSpinor C z σ c) (hr : surfaceOperator C.curve C.field 0 g z -
      deformedTerm α J (leftMul he v) E C.curve C.frame C.field C.function δ θ z
        (fieldJet C.field g z) + ∑ i, s i • graphUnknown C (H i) z = c + r) :
    ⟪x, curveOperator he u P B σ (normalField he u (fun _ => v) σ d foot η) (C.map z).1
        (C.map z).2 - θ (C.map z).1 • ((1 / 2 : ℝ) • (curveOperator he u P B σ (normalField he u
          (fun _ => v) σ d foot η) (C.map z).1 (C.map z).2 + curveOperator he u P B σ (normalField
            he u (fun _ => v) σ d foot fun t y => η t y * imQ (direction he u y)) (C.map z).1
              (C.map z).2 * imQ (direction he u (C.map z).2)) + δ • η (C.map z).1 (C.map z).2)⟫ +
      ∑ i, s i * ⟪comodeForm e (direction he u (C.map z).2) σ (C.map z).1 (C.map z).2 x,
        H i (C.map z).1 (C.map z).2⟫ = ‖x‖ ^ 2 + ⟪x, graphSpinor C z σ r⟫ := by
  obtain ⟨L, hL⟩ := exists_linearMap_graphSpinor C σ z
  obtain ⟨h1, -, h2⟩ := curveOperator_eq_graphSpinor hu hu0 hv hv1 C hσ hd hz hΩ h0 hg hη hηs hηv
    hηg
  have h3 (i : Fin m) := inner_comodeForm_graphSpinor hu hu0 hv hv1 C hσ hz hΩ h0 (H i) c
  have h4 : surfaceOperator C.curve C.field 0 g z - deformedTerm α J (leftMul he v) E C.curve
      C.frame C.field C.function δ θ z (fieldJet C.field g z) =
      graphOperator α J (leftMul he v) E C.curve C.frame C.field C.function g z -
        θ (C.map z).1 • graphPart α J (leftMul he v) E C.curve C.frame C.field C.function δ z
          (g z) := by
    rw [deformedTerm, graphOperator, add_apply, sub_sub]
    rfl
  have h5 : ‖x‖ ^ 2 + ⟪x, graphSpinor C z σ r⟫ = ⟪x, L (c + r)⟫ := by
    rw [map_add, inner_add_right, ← hL, ← hL, ← hx, real_inner_self_eq_norm_sq]
  rw [h5, ← hr, h4, inner_sub_right, inner_smul_right, hx, h2 c δ, h1, hL, hL, hL, map_add, map_sub,
    map_smul, map_sum, inner_add_right, inner_sub_right, inner_smul_right, inner_sum]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun i _ => ?_)
  rw [map_smul, inner_smul_right, ← hL, ← hL]
  exact congrArg (s i * ·) (h3 i)

/-- The sizes of the normal field and of the values of the equation. -/
theorem norm_values_le {g : C.curve.Domain → ℂ}
    (hg : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ g C.curve.interior) {η : ℝ → Y → ℍ[ℝ]}
    (hη : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => η p.1 p.2)
    (hηs : IsTestField Ω (spread σ d foot η))
    (hηv : ∀ t y, imQ (v y) * η t y = η t y * imQ (direction he u y))
    (hηg : ∀ᶠ z' in 𝓝 z,
      η (C.map z').1 (C.map z').2 = discDeriv α J E C.curve C.frame σ C.function z' (g z'))
    {M D : ℝ} (hM : 1 ≤ M)
    (h1 : ‖graphOperator α J (leftMul he v) E C.curve C.frame C.field C.function g z‖ ≤ M * D)
    (h2 : ‖g z‖ ≤ D)
    (h3 : ‖graphPart α J (leftMul he v) E C.curve C.frame C.field C.function 0 z‖ ≤ M)
    (h4 : ∀ c, ‖discDeriv α J E C.curve C.frame σ C.function z c‖ ≤ M * ‖c‖ ∧
      ‖graphSpinor C z σ c‖ ≤ M * ‖c‖) :
    ‖η (C.map z).1 (C.map z).2‖ ^ 2 + ‖curveOperator he u P B σ (normalField he u (fun _ => v) σ d
      foot η) (C.map z).1 (C.map z).2‖ ^ 2 + ‖curveOperator he u P B σ (normalField he u
        (fun _ => v) σ d foot fun t y => η t y * imQ (direction he u y)) (C.map z).1
          (C.map z).2‖ ^ 2 ≤
      27 * M ^ 4 * D ^ 2 := by
  obtain ⟨h5, h6, -⟩ := curveOperator_eq_graphSpinor hu hu0 hv hv1 C hσ hd hz hΩ h0 hg hη hηs hηv
    hηg
  have hD : 0 ≤ D := (norm_nonneg _).trans h2
  have h7 : ‖η (C.map z).1 (C.map z).2‖ ≤ M * D := by
    rw [hηg.self_of_nhds]
    exact (h4 _).1.trans (by gcongr)
  have h8 : ‖curveOperator he u P B σ (normalField he u (fun _ => v) σ d foot η) (C.map z).1
      (C.map z).2‖ ≤ M * (M * D) := by
    rw [h5]
    exact (h4 _).2.trans (by gcongr)
  have h9 : ‖graphSpinor C z σ (graphPart α J (leftMul he v) E C.curve C.frame C.field C.function 0
      z (g z))‖ ≤ M * (M * D) :=
    (h4 _).2.trans (by
      gcongr
      exact (ContinuousLinearMap.le_of_opNorm_le _ h3 _).trans (by gcongr))
  have h10 := h6.trans (add_le_add h8 (mul_le_mul_of_nonneg_left h9 zero_le_two))
  have h11 : M * D ≤ M * (M * D) := le_mul_of_one_le_left (by positivity) hM
  have h12 : ∀ {a : ℝ}, 0 ≤ a → a ≤ 3 * (M * (M * D)) → a ^ 2 ≤ 9 * M ^ 4 * D ^ 2 := fun h0 h =>
    (pow_le_pow_left₀ h0 h 2).trans_eq (by ring)
  have h13 : 0 ≤ M * (M * D) := by positivity
  linarith [h12 (norm_nonneg _) (h7.trans (by linarith)), h12 (norm_nonneg _) (h8.trans (by
    linarith)), h12 (norm_nonneg _) (h10.trans (by linarith))]

end SeibergWitten.VortexSurface
