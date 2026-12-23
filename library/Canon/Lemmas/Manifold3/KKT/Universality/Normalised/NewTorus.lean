/-
Forms carried to the result of a surgery and the coordinates of the new solid tori.
-/
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold3.KKT.Universality.Extension.Descent
import Canon.Lemmas.Manifold3.KKT.Universality.Framing.TubeFraming
import Canon.Lemmas.Manifold3.KKT.Universality.Normalised.ChangedForm
import Canon.Lemmas.Manifold3.KKT.Universality.Pieces.ExtendAcross
import Canon.Lemmas.Manifold3.KKT.Universality.Pieces.Transfer

/-!
# Forms carried to the result of a surgery

The maps off the cores carry forms on the manifold, and on its pairs of points, to the image of
the complement of the cores, whose complement is closed with dense complement.  At a point of a
new solid torus off the core the meridian of the old one turns against the new core: its angular
form is minus the angular form of the new core, which extends over the new torus.

## Main definitions and results

* `Manifold3.ParallelGluing.oldImage`, with `isOpen_oldImage`, `dense_oldImage`.
* `Manifold3.ParallelGluing.pushForm`, `pullback_pushForm`, `isSmoothFormOn_pushForm`,
  `extDeriv_pushForm`, and the same for pairs: `pushPairs`.
* `Manifold3.ParallelGluing.exists_old_vector`: tangent vectors in the two coordinates.
* `Manifold3.ParallelGluing.exists_coreAngleForm`: the angular form of a new core near it.

This file contains lemmas and auxiliary definitions only.
-/

open Set Function Filter Manifold
open scoped Manifold ContDiff Topology Real

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold3.ParallelGluing

/-- Three-space. -/
private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)
/-- The model of pairs of points. -/
private abbrev I₂ : ModelWithCorners ℝ (E₃ × E₃) (ModelProd E₃ E₃) := (𝓡 3).prod (𝓡 3)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E₃ M]
  [IsManifold (𝓡 3) ∞ M] {ι : Type*} {N : Type*} [TopologicalSpace N]
  [ChartedSpace E₃ N] [IsManifold (𝓡 3) ∞ N]
  {oM : Manifold.Orientation (𝓡 3) M} {κ : ι → ℝ × ℂ → M} {I : Set ι}
  {oN : Manifold.Orientation (𝓡 3) N} (G : ParallelGluing oM κ I oN)

/-- The image of the complement of the cores. -/
def oldImage : Set N := G.map '' (coresOn κ I)ᶜ

/-- Off the cores the map is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_map {x : M} (hx : x ∉ coresOn κ I) :
    IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ G.map x :=
  isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) BoundarylessManifold.isInteriorPoint
    (eventually_of_mem (G.isClosed_cores.isOpen_compl.mem_nhds hx) fun _ hz => G.contMDiffAt_map hz)
    (G.bijective_mfderiv_map hx)

/-- The new solid tori are local diffeomorphisms. -/
theorem isLocalDiffeomorphAt_tube {c : ι} (hc : c ∈ I) (q : ℝ × ℂ) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (G.tube c) q :=
  isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) BoundarylessManifold.isInteriorPoint
    (Eventually.of_forall fun p => G.contMDiff_tube c hc p) (G.bijective_mfderiv_tube hc q)

/-- The image of an open set of a new solid torus is open. -/
theorem isOpen_image_tube {c : ι} (hc : c ∈ I) {A : Set (ℝ × ℂ)} (hA : IsOpen A) :
    IsOpen (G.tube c '' A) := by
  refine isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨q, hq, rfl⟩
  rw [← Manifold.map_nhds_eq_of_bijective_mfderiv (((G.contMDiff_tube c hc) q).of_le (by simp))
    (G.bijective_mfderiv_tube hc q)]
  exact image_mem_map (hA.mem_nhds hq)

/-- The image of the complement of the cores is open. -/
theorem isOpen_oldImage : IsOpen G.oldImage :=
  G.isOpen_image_map G.isClosed_cores.isOpen_compl fun _ hx => hx

/-- A point of a new solid torus off the core is in the image of the complement of the cores. -/
theorem tube_mem_oldImage {c : ι} (hc : c ∈ I) (t : ℝ) {w : ℂ} (hw : w ≠ 0) :
    G.tube c (t, w) ∈ G.oldImage := by
  obtain ⟨u, θ, -, -, -, hnm, he⟩ := G.exists_old_eq hc t hw
  exact he ▸ mem_image_of_mem _ hnm

/-- The image of the complement of the cores is dense. -/
theorem dense_oldImage : Dense G.oldImage := fun y => by
  rcases G.cover y with hy | ⟨c, hc, t, rfl⟩
  · exact subset_closure hy
  · have h : (t, (0 : ℂ)) ∈ closure ((univ : Set ℝ) ×ˢ ({0}ᶜ : Set ℂ)) := by
      rw [closure_prod_eq, closure_univ]
      exact ⟨trivial, by rw [(dense_compl_singleton (0 : ℂ)).closure_eq]; trivial⟩
    refine closure_mono ?_ (image_closure_subset_closure_image
      (G.contMDiff_tube c hc).continuous (mem_image_of_mem _ h))
    rintro _ ⟨q, hq, rfl⟩
    exact G.tube_mem_oldImage hc q.1 hq.2

/-- The forms on the manifold carried to the result of the surgery. -/
def pushForm {k : ℕ} (α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin k]→L[ℝ] ℝ) :
    (y : N) → TangentSpace (𝓡 3) y [⋀^Fin k]→L[ℝ] ℝ :=
  descendForm (𝓡 3) (𝓡 3) G.map (coresOn κ I)ᶜ α

/-- Every form descends along the map. -/
theorem isDescending_map {k : ℕ} (α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin k]→L[ℝ] ℝ) :
    IsDescending (𝓡 3) (𝓡 3) G.map (coresOn κ I)ᶜ α := by
  intro x hx x' hx' e v w hvw
  obtain rfl := G.injOn_map hx hx' e
  rw [show v = w from funext fun j => (G.bijective_mfderiv_map hx).1 (hvw j)]

/-- The pull-back of the form carried over is the form. -/
theorem pullback_pushForm {k : ℕ} (α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin k]→L[ℝ] ℝ) {x : M}
    (hx : x ∉ coresOn κ I) : pullback (𝓡 3) (𝓡 3) G.map (G.pushForm α) x = α x :=
  pullback_descendForm (fun _ hz => G.isLocalDiffeomorphAt_map hz) (G.isDescending_map α) hx

/-- The values of the form carried over. -/
theorem pushForm_map {k : ℕ} (α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin k]→L[ℝ] ℝ) {x : M}
    (hx : x ∉ coresOn κ I) (v : Fin k → TangentSpace (𝓡 3) x) :
    G.pushForm α (G.map x) (fun i => mfderiv (𝓡 3) (𝓡 3) G.map x (v i)) = α x v :=
  (pullback_apply _ _ _ v).symm.trans (congrArg (fun A => A v) (G.pullback_pushForm α hx))

/-- The form carried over is smooth on the image of a set on which the form is. -/
theorem isSmoothFormOn_pushForm {k : ℕ} {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin k]→L[ℝ] ℝ}
    {U : Set M} (hU : IsOpen U) (hUc : U ⊆ (coresOn κ I)ᶜ) (hα : IsSmoothFormOn (𝓡 3) U α) :
    IsSmoothFormOn (𝓡 3) (G.map '' U) (G.pushForm α) := by
  refine (hα.descendForm hU (fun z hz => G.isLocalDiffeomorphAt_map (hUc hz))
    fun x hx x' hx' => G.isDescending_map α x (hUc hx) x' (hUc hx')).congr
      (G.isOpen_image_map hU hUc) fun y hy => ?_
  refine eqOn_image_of_pullback_eqOn (fun z hz => G.isLocalDiffeomorphAt_map (hUc hz))
    (fun z hz => ?_) hy
  rw [G.pullback_pushForm α (hUc hz), pullback_descendForm
    (fun z hz => G.isLocalDiffeomorphAt_map (hUc hz))
    (fun x hx x' hx' => G.isDescending_map α x (hUc hx) x' (hUc hx')) hz]

/-- The form carried over is closed where the form is. -/
theorem extDeriv_pushForm {k : ℕ} {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin k]→L[ℝ] ℝ}
    {U : Set M} (hU : IsOpen U) (hUc : U ⊆ (coresOn κ I)ᶜ) (hα : IsSmoothFormOn (𝓡 3) U α) {x : M}
    (hx : x ∈ U) (hd : extDeriv (𝓡 3) α x = 0) :
    extDeriv (𝓡 3) (G.pushForm α) (G.map x) = 0 := by
  refine eqOn_image_of_pullback_eqOn (η' := 0) (D := {x})
    (fun z hz => G.isLocalDiffeomorphAt_map (hUc ((show z = x from hz) ▸ hx))) (fun z hz => ?_)
    ⟨x, rfl, rfl⟩
  obtain rfl : z = x := hz
  rw [← (G.isSmoothFormOn_pushForm hU hUc hα).extDeriv_pullback hU
    (fun z hz => G.contMDiffAt_map (hUc hz)) (mapsTo_image _ _) hx,
    extDeriv_congr_of_eqOn hU (fun z hz => G.pullback_pushForm α (hUc hz)) hx, hd]
  exact ContinuousAlternatingMap.ext fun v => rfl

/-- **Tangent vectors in the two coordinates.**  Off the core of a new solid torus, a vector with
core component `v.1` comes from one whose meridian angle changes by `-v.1`. -/
theorem exists_old_vector {c : ι} (hc : c ∈ I) (t : ℝ) {w : ℂ} (hw : w ≠ 0) :
    ∃ (θ : ℝ) (z : ℂ), ‖z‖ = ‖w‖ ∧ z ≠ 0 ∧ G.map (κ c (θ, z)) = G.tube c (t, w) ∧
      κ c (θ, z) ∉ coresOn κ I ∧ ∀ v : ℝ × ℂ, ∃ u : ℝ × ℂ, (u.2 / z).im = -v.1 ∧
        u.1 = (v.2 / w).im ∧ tubeDeriv (G.tube c) (t, w) v =
          mfderiv (𝓡 3) (𝓡 3) G.map (κ c (θ, z)) (tubeDeriv (κ c) (θ, z) u) := by
  obtain ⟨ζ, θ, hwe, -, -, hnm, he⟩ := G.exists_old_eq hc t hw
  set z := Complex.exp (ζ - t * Complex.I) with hz
  refine ⟨θ, z, ?_, Complex.exp_ne_zero _, he.symm, hnm, fun v => ?_⟩
  · rw [hz, hwe, Complex.norm_exp, Complex.norm_exp]
    simp
  set a : ℂ := v.2 / w with ha
  refine ⟨(a.im, z * (a.re - v.1 * Complex.I)), ?_, rfl, ?_⟩
  · rw [mul_div_cancel_left₀ _ (Complex.exp_ne_zero _)]
    simp
  -- the same curve in the two coordinates
  set γ₁ : ℝ → ℝ × ℂ := fun ε => (θ + ε * a.im,
    Complex.exp (((ζ + ε * a.re : ℝ) : ℂ) - ((t + ε * v.1 : ℝ) : ℂ) * Complex.I))
  set γ₂ : ℝ → ℝ × ℂ := fun ε => (t + ε * v.1,
    Complex.exp (((ζ + ε * a.re : ℝ) : ℂ) + ((θ + ε * a.im : ℝ) : ℂ) * Complex.I))
  have hl : ∀ p q : ℝ, HasDerivAt (fun ε : ℝ => p + ε * q) q 0 := fun p q => by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const q).const_add p
  have hlc : ∀ p q : ℝ, HasDerivAt (fun ε : ℝ => ((p + ε * q : ℝ) : ℂ)) (q : ℂ) 0 := fun p q =>
    (hl p q).ofReal_comp
  have h₁ : HasDerivAt γ₁ (a.im, z * (a.re - v.1 * Complex.I)) 0 := by
    have := (((hlc ζ a.re).sub ((hlc t v.1).mul_const Complex.I)).cexp)
    refine (hl θ a.im).prodMk (this.congr_deriv ?_)
    simp [hz]
  have h₂ : HasDerivAt γ₂ v 0 := by
    have := (((hlc ζ a.re).add ((hlc θ a.im).mul_const Complex.I)).cexp)
    refine (hl t v.1).prodMk (this.congr_deriv ?_)
    simp
    rw [← hwe, ha, mul_div_cancel₀ _ hw]
  have hγ₁ : γ₁ 0 = (θ, z) := by simp [γ₁, hz]
  have hγ₂ : γ₂ 0 = (t, w) := by simp [γ₂, hwe]
  have hcurve : (fun ε => G.tube c (γ₂ ε)) = fun ε => G.map (κ c (γ₁ ε)) :=
    funext fun ε => (G.map_old c hc _ _ _).symm
  have d2 : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 3) (fun ε => G.tube c (γ₂ ε)) 0 _ :=
    (((G.contMDiff_tube c hc) (γ₂ 0)).mdifferentiableAt (by simp)).hasMFDerivAt.comp 0
      h₂.hasFDerivAt.hasMFDerivAt
  have d1 : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 3) (fun ε => G.map (κ c (γ₁ ε))) 0 _ :=
    ((G.contMDiffAt_map (x := κ c (γ₁ 0)) (by rw [hγ₁]; exact hnm)).mdifferentiableAt
      (by simp)).hasMFDerivAt.comp 0
        ((((G.contMDiff_old c hc) (γ₁ 0)).mdifferentiableAt (by simp)).hasMFDerivAt.comp 0
          h₁.hasFDerivAt.hasMFDerivAt)
  rw [hcurve] at d2
  have e := d2.mfderiv.symm.trans d1.mfderiv
  have e1 := congrArg (fun A : ℝ →L[ℝ] E₃ => A 1) e
  rw [hγ₁, hγ₂] at e1
  exact (congrArg (tubeDeriv (G.tube c) (t, w))
      (one_smul ℝ v)).symm.trans
    (e1.trans (congrArg (fun u : ℝ × ℂ => mfderiv (𝓡 3) (𝓡 3) G.map (κ c (θ, z))
      (tubeDeriv (κ c) (θ, z) u)) (one_smul ℝ (a.im, z * (a.re - v.1 * Complex.I)))))

/-- **The angular form of a new core near it**: a smooth closed one-form with value `-v.1/2π` on
the image of `v`. -/
theorem exists_coreAngleForm {c : ι} (hc : c ∈ I) (t₀ : ℝ) {r : ℝ} (hr : 0 < r) :
    ∃ (W : Set N) (ν : (y : N) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ), IsOpen W ∧
      G.tube c (t₀, 0) ∈ W ∧ IsSmoothFormOn (𝓡 3) W ν ∧ (∀ y ∈ W, extDeriv (𝓡 3) ν y = 0) ∧
      ∀ y ∈ W, ∃ (t : ℝ) (w : ℂ), ‖w‖ < r ∧ G.tube c (t, w) = y ∧
        ∀ v : ℝ × ℂ, ν y ![tubeDeriv (G.tube c) (t, w) v] = -v.1 / (2 * π) := by
  have hT := G.isLocalDiffeomorphAt_tube hc (t₀, 0)
  set g := hT.localInverse with hg
  set W := g.source ∩ g ⁻¹' (g.target ∩ {q : ℝ × ℂ | ‖q.2‖ < r}) with hW
  have hWo : IsOpen W := hT.localInverse_contMDiffOn.continuousOn.isOpen_inter_preimage g.open_source
    (g.open_target.inter (isOpen_lt continuous_snd.norm continuous_const))
  have hgat : ∀ y ∈ W, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ × ℂ) ∞ g y := fun y hy =>
    hT.localInverse_contMDiffOn.contMDiffAt (g.open_source.mem_nhds hy.1)
  set f : N → ℝ := fun y => -(g y).1 / (2 * π)
  have hf : ∀ y ∈ W, ContMDiffAt (𝓡 3) 𝓘(ℝ) ∞ f y := fun y hy =>
    ((contDiff_fst.neg.div_const (2 * π)).comp_contMDiffAt (hgat y hy) :)
  have hz := isSmoothFormOn_zeroForm hf
  have hcore : g (G.tube c (t₀, 0)) = (t₀, 0) :=
    hT.localInverse_left_inv hT.localInverse_mem_target
  refine ⟨W, extDeriv (𝓡 3) (zeroForm (𝓡 3) f), hWo, ⟨hT.localInverse_mem_source, ?_⟩,
    hz.extDeriv hWo, fun y hy => extDeriv_extDeriv_apply hWo hz hy, fun y hy => ?_⟩
  · rw [mem_preimage, hcore]
    exact ⟨hT.localInverse_mem_target, by simpa using hr⟩
  refine ⟨(g y).1, (g y).2, hy.2.2, hT.localInverse_right_inv hy.1, fun v => ?_⟩
  refine (extDeriv_zeroForm_apply (hf y hy) _).trans ?_
  have hid : (fun q : ℝ × ℂ => f (G.tube c q)) =ᶠ[𝓝 (g y)] fun q => -q.1 / (2 * π) :=
    eventually_of_mem (g.open_target.mem_nhds hy.2.1) fun q hq => by
      show -(g (G.tube c q)).1 / (2 * π) = _
      rw [hg, hT.localInverse_left_inv hq]
  have hy' : G.tube c (g y) = y := hT.localInverse_right_inv hy.1
  have h2 : mfderiv 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ) (fun q : ℝ × ℂ => f (G.tube c q)) (g y) =
      (mfderiv (𝓡 3) 𝓘(ℝ) f (G.tube c (g y))).comp
        (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (G.tube c) (g y)) :=
    mfderiv_comp (g y) (by rw [hy']; exact (hf y hy).mdifferentiableAt (by simp))
      ((G.contMDiff_tube c hc (g y)).mdifferentiableAt (by simp))
  rw [hid.mfderiv_eq, mfderiv_eq_fderiv, hy'] at h2
  have h3 : fderiv ℝ (fun q : ℝ × ℂ => -q.1 / (2 * π)) (g y) v = -v.1 / (2 * π) := by
    have h : HasFDerivAt (fun q : ℝ × ℂ => -q.1 / (2 * π))
        ((2 * π)⁻¹ • -ContinuousLinearMap.fst ℝ ℝ ℂ) (g y) := by
      simpa only [div_eq_mul_inv, Pi.neg_apply] using
        (hasFDerivAt_fst (𝕜 := ℝ) (p := g y)).neg.mul_const (2 * π)⁻¹
    rw [h.fderiv]
    simp [div_eq_mul_inv]
    ring
  exact (congrArg (fun A : ℝ × ℂ →L[ℝ] ℝ => A v) h2).symm.trans h3

end Manifold3.ParallelGluing

end
