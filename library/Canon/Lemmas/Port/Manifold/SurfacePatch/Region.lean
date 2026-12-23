import Canon.Lemmas.Port.Manifold.SurfacePatch.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Regions of a surface

A region of a surface is a compact connected piece with connected edge, at each point of which it
is a half plane, and on which every map to the circle has a real lift. Regular zero sets in the
plane are straightened to the real axis.
-/

noncomputable section

open scoped ContDiff Topology
open Set Filter Function Metric

namespace Port

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A region `Ω` of a surface `S` with edge `C`: compact and connected with connected edge, a half
plane at each edge point, a neighbourhood of its other points, and with all maps to the circle
lifting to the line. -/
structure IsRegion (S Ω C : Set V) : Prop where
  isCompact : IsCompact Ω
  subset : Ω ⊆ S
  isConnected : IsConnected Ω
  isConnected_boundary : IsConnected C
  boundary_subset : C ⊆ Ω
  exists_lift : ∀ f : C(Ω, Circle), ∃ g : C(Ω, ℝ), ∀ x, Circle.exp (g x) = f x
  mem_nhdsWithin : ∀ x ∈ Ω, x ∉ C → Ω ∈ 𝓝[S] x
  exists_patch : ∀ x ∈ C, ∃ φ : SurfacePatch S, φ 0 = x ∧
    ∀ z, (φ z ∈ Ω ↔ 0 ≤ z.im) ∧ (φ z ∈ C ↔ z.im = 0)

/-- Near a regular zero a function on the plane has the sign of the height in suitable
coordinates. -/
lemma exists_straighten {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f) {z₀ : ℂ} (h0 : f z₀ = 0)
    (hd : fderiv ℝ f z₀ ≠ 0) :
    ∃ χ : ℂ → ℂ, IsPlaneEmbedding χ ∧ χ 0 = z₀ ∧
      ∀ z, ∃ c > (0 : ℝ), f (χ z) = c * z.im := by
  set a := fderiv ℝ f z₀ 1 with ha
  set b := fderiv ℝ f z₀ Complex.I with hb
  set ℓ : ℂ →L[ℝ] ℝ := b • Complex.reCLM - a • Complex.imCLM
  set G : ℂ → ℂ := fun z => (ℓ (z - z₀) : ℂ) + (f z : ℂ) * Complex.I
  have hG : ContDiff ℝ ∞ G :=
    (Complex.ofRealCLM.contDiff.comp (ℓ.contDiff.comp (contDiff_id.sub contDiff_const))).add
      ((Complex.ofRealCLM.contDiff.comp hf).mul contDiff_const)
  set T : ℂ →L[ℝ] ℂ := Complex.ofRealCLM.comp ℓ +
    (Complex.I • Complex.ofRealCLM.comp (fderiv ℝ f z₀)) with hT
  have hGd : HasFDerivAt G T z₀ := by
    have h1 : HasFDerivAt (fun z => (ℓ (z - z₀) : ℂ)) (Complex.ofRealCLM.comp ℓ) z₀ :=
      (Complex.ofRealCLM.comp ℓ).hasFDerivAt.comp z₀ ((hasFDerivAt_id z₀).sub_const z₀)
    exact h1.add ((Complex.ofRealCLM.hasFDerivAt.comp z₀
      (hf.differentiable (by simp) z₀).hasFDerivAt).mul_const Complex.I)
  have hfv : ∀ v : ℂ, fderiv ℝ f z₀ v = v.re * a + v.im * b := fun v => by
    conv_lhs => rw [show v = v.re • (1 : ℂ) + v.im • Complex.I by simp [Complex.re_add_im]]
    rw [map_add, map_smul, map_smul]
    rfl
  have hab : a ^ 2 + b ^ 2 ≠ 0 := fun h => hd <| ContinuousLinearMap.ext fun v => by
    obtain ⟨ha0, hb0⟩ : a = 0 ∧ b = 0 :=
      ⟨by nlinarith [sq_nonneg a, sq_nonneg b], by nlinarith [sq_nonneg a, sq_nonneg b]⟩
    simp [hfv, ha0, hb0]
  have hinj : Injective (T : ℂ →ₗ[ℝ] ℂ) := (injective_iff_map_eq_zero _).2 fun v hv => by
    have h1 : b * v.re - a * v.im = 0 := by simpa [hT, ℓ] using congrArg Complex.re hv
    have h2 : fderiv ℝ f z₀ v = 0 := by simpa [hT, ℓ] using congrArg Complex.im hv
    rw [hfv] at h2
    apply Complex.ext
    · exact (mul_eq_zero.1 (show v.re * (a ^ 2 + b ^ 2) = 0 by
        linear_combination a * h2 + b * h1)).resolve_right hab
    · exact (mul_eq_zero.1 (show v.im * (a ^ 2 + b ^ 2) = 0 by
        linear_combination b * h2 - a * h1)).resolve_right hab
  set T' : ℂ ≃L[ℝ] ℂ := (LinearEquiv.ofBijective (T : ℂ →ₗ[ℝ] ℂ)
    ⟨hinj, LinearMap.injective_iff_surjective.1 hinj⟩).toContinuousLinearEquiv
  have hGd' : HasFDerivAt G (T' : ℂ →L[ℝ] ℂ) z₀ := hGd
  set e := hG.contDiffAt.toOpenPartialHomeomorph G hGd' (by simp)
  have hG0 : G z₀ = 0 := by simp [G, h0]
  have h0t : (0 : ℂ) ∈ e.target :=
    hG0 ▸ hG.contDiffAt.image_mem_toOpenPartialHomeomorph_target hGd' (by simp)
  set L := hG.contDiffAt.localInverse hGd' (by simp)
  have hLs : ContDiffAt ℝ ∞ L (0 : ℂ) := hG0 ▸ hG.contDiffAt.to_localInverse hGd' (by simp)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1
    (inter_mem ((hLs.of_le (m := 1) (by simp)).eventually (by simp))
      (e.open_target.mem_nhds h0t))
  have hGL : ∀ z ∈ ball (0 : ℂ) ε, G (L z) = z ∧ ContDiffAt ℝ ∞ L z := fun z hz => by
    refine ⟨e.right_inv (hball hz).2, ?_⟩
    have hmem := (hball hz).2
    have hLz : G (L z) = z := e.right_inv hmem
    have hinjz : Injective (fderiv ℝ G (L z)) := by
      have h1 : fderiv ℝ (G ∘ L) z = ContinuousLinearMap.id ℝ ℂ := by
        have hev : G ∘ L =ᶠ[𝓝 z] id := eventually_of_mem (e.open_target.mem_nhds hmem)
          fun y hy => e.right_inv hy
        rw [hev.fderiv_eq, fderiv_id]
      rw [fderiv_comp z (hG.differentiable (by simp) _)
        ((show ContDiffAt ℝ 1 L z from (hball hz).1).differentiableAt one_ne_zero)] at h1
      have : Surjective (fderiv ℝ G (L z)) := fun w =>
        ⟨fderiv ℝ L z w, by simpa using congrArg (fun A : ℂ →L[ℝ] ℂ => A w) h1⟩
      exact (LinearMap.injective_iff_surjective (f := (fderiv ℝ G (L z) : ℂ →ₗ[ℝ] ℂ))).2 this
    obtain ⟨L', hL', hev⟩ := exists_contDiffAt_leftInverse hG.contDiffAt hinjz
    rw [hLz] at hL'
    refine hL'.congr_of_eventuallyEq ?_
    filter_upwards [((show ContDiffAt ℝ 1 L z from (hball hz).1).continuousAt).eventually hev,
      e.open_target.mem_nhds hmem]
      with y hy hyt
    rwa [show G (L y) = y from e.right_inv hyt, eq_comm] at hy
  set ν := OpenPartialHomeomorph.univBall (0 : ℂ) ε with hν
  have hνmem : ∀ z, ν z ∈ ball (0 : ℂ) ε := fun z => by
    rw [← OpenPartialHomeomorph.univBall_target (0 : ℂ) hε]
    exact ν.map_source (by simp [hν])
  have hνs : ContDiff ℝ ∞ ν := OpenPartialHomeomorph.contDiff_univBall
  refine ⟨L ∘ ν, IsPlaneEmbedding.of_leftInverse
    (contDiff_iff_contDiffAt.2 fun z => (hGL _ (hνmem z)).2.comp z hνs.contDiffAt)
    (g := ν.symm ∘ G) (fun z => ?_) fun z => ?_, ?_, fun z => ?_⟩
  · refine DifferentiableAt.comp _ ?_ (hG.differentiable (by simp) _)
    show DifferentiableAt ℝ ν.symm (G (L (ν z)))
    rw [(hGL _ (hνmem z)).1]
    exact ((OpenPartialHomeomorph.contDiffOn_univBall_symm (n := ⊤)).contDiffAt
      (isOpen_ball.mem_nhds (hνmem z))).differentiableAt (by simp)
  · simp only [comp_apply, (hGL _ (hνmem z)).1]
    exact ν.left_inv (by simp [hν])
  · simp only [comp_apply, hν, OpenPartialHomeomorph.univBall_apply_zero]
    rw [← hG0]
    exact hG.contDiffAt.localInverse_apply_image hGd' (by simp)
  · refine ⟨ε * (√(1 + ‖z‖ ^ 2))⁻¹, by positivity, ?_⟩
    have h : (G (L (ν z))).im = (ν z).im := by rw [(hGL _ (hνmem z)).1]
    have hν' : ν z = (ε * (√(1 + ‖z‖ ^ 2))⁻¹ : ℝ) • z := by
      rw [hν, OpenPartialHomeomorph.univBall, dif_pos hε]
      change ε • ((√(1 + ‖z‖ ^ 2))⁻¹ • z) + 0 = _
      rw [add_zero, smul_smul]
    simpa [G, hν'] using h

namespace IsRegion

variable {S Ω C : Set V} (h : IsRegion S Ω C)
include h

/-- The edge is where the region is no neighbourhood in the surface. -/
lemma mem_boundary_iff {x : V} (hx : x ∈ Ω) : x ∈ C ↔ Ω ∉ 𝓝[S] x := by
  refine ⟨fun hC hmem => ?_, fun hn => by_contra fun hC => hn (h.mem_nhdsWithin x hx hC)⟩
  obtain ⟨φ, rfl, hφ⟩ := h.exists_patch x hC
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1
    ((tendsto_nhdsWithin_iff.2 ⟨φ.continuous.continuousAt, Eventually.of_forall φ.mem⟩) hmem)
  have := (hφ _).1.1 (hball (show (-(ε / 2 : ℝ) : ℂ) * Complex.I ∈ ball (0 : ℂ) ε by
    simpa [abs_of_pos hε] using half_lt_self hε))
  simp at this
  linarith

end IsRegion

end Port
