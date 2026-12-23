/-
Two descriptions of fields along a part of a holomorphic curve over a strip.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.CurveChart
import Canon.Lemmas.SeibergWitten.VortexSurface.StripLift

/-!
# Two descriptions of a lift

If the normal fields along a part of a holomorphic curve are given both by functions on a strip and
by functions in coordinates of this part, the values of the linearised equation agree, too.

## Main result

* `SeibergWitten.VortexSurface.IsStripLift.value_eq`: values of the linearised equation.
-/

open Complex Metric SeibergWitten.DiscSurface Set
open scoped ContDiff Manifold Quaternion Topology

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} {g : ℕ}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ} {Ω : Set (ℝ × Y)}
  {σ P B : ℝ → Y → ℍ[ℝ]} {d : ℝ} {foot : ℝ × Y → ℝ × Y}

/-- A test function with given value and derivative along `1` at a point. -/
private theorem exists_jet {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {O : Set ℂ}
    {z : ℂ} (hO : O ∈ 𝓝 z) (b c : E) : ∃ a : ℂ → E, IsPlaneTest O a ∧ a z = b ∧
      fderiv ℝ a z 1 = c ∧ fderiv ℝ a z I = 0 := by
  obtain ⟨r, hr, h1⟩ := nhds_basis_closedBall.mem_iff.1 hO
  let χ : ContDiffBump z := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  have h2 : HasFDerivAt (fun x => b + (x - z).re • c) (reCLM.smulRight c) z :=
    ((reCLM.hasFDerivAt.comp z ((hasFDerivAt_id z).sub_const z)).smul_const c).const_add b
  have h3 : (fun x => χ x • (b + (x - z).re • c)) =ᶠ[𝓝 z] fun x => b + (x - z).re • c := by
    filter_upwards [χ.eventuallyEq_one] with x hx
    rw [hx, Pi.one_apply, one_smul]
  have h4 := (h2.congr_of_eventuallyEq h3).fderiv
  exact ⟨fun x => χ x • (b + (x - z).re • c), ⟨χ.contDiff.smul (contDiff_const.add
    ((reCLM.contDiff.comp (contDiff_id.sub contDiff_const)).smul contDiff_const)),
      χ.hasCompactSupport.smul_right, (tsupport_smul_subset_left _ _).trans
        (χ.tsupport_eq.trans_subset h1)⟩, by simpa using h3.eq_of_nhds, by rw [h4]; simp,
          by rw [h4]; simp⟩

/-- **Values of the linearised equation** for two descriptions of the same normal fields: by the
component `j` of functions on a strip, and by functions in coordinates of the curve. -/
theorem IsStripLift.value_eq {K K' : ℝ} {W : Fin g → Set ℂ} {π : ℝ × Y → ℂ}
    {L L' : ℝ × Y → EuclideanSpace ℂ (Fin g) →L[ℝ] ℍ[ℝ]}
    {C : ℂ → EuclideanSpace ℂ (Fin g) →L[ℝ] EuclideanSpace ℂ (Fin g)}
    (h : IsStripLift he u v Ω σ P B d foot K W π L L' (fun _ => (-I) • .id ℝ _)
      (fun _ => .id ℝ _) C) {U : Set ℂ} {F : ℂ → ℝ × Y} {k k' : ℂ → ℂ →L[ℝ] ℍ[ℝ]}
    {α' γ : ℂ → ℂ →L[ℝ] ℂ}
    (hF : IsCurveChart he u v σ P B d foot K' U F k k' (fun _ => .mul ℝ ℂ (-I)) α' γ) {z : ℂ}
    (hz : z ∈ U) (hW : ∀ i, W i ∈ 𝓝 z) {j : Fin g} (hO : ∀ᶠ x in 𝓝 z,
      σ (F x).1 (F x).2 = 0 ∧ π (F x) = x ∧ ∀ b, L (F x) b = k x (b j)) (hα : α' z = .id ℝ ℂ)
    (b : EuclideanSpace ℂ (Fin g)) :
    L' (F z) b = k' z (b j) ∧ k' z (C z b j) = k' z (γ z (b j)) := by
  have key (b c : EuclideanSpace ℂ (Fin g)) :
      L' (F z) ((-I) • c + C z b) = k' z ((-I) * c j + γ z (b j)) := by
    obtain ⟨a, ha, ha0, ha1, ha2⟩ := exists_jet (Filter.iInter_mem.2 hW) b c
    have hai (i : Fin g) : IsPlaneTest (W i) fun z => a z i :=
      ⟨(contDiff_piLp 2).1 ha.contDiff i,
        ha.hasCompactSupport.comp_left (g := fun v : EuclideanSpace ℂ (Fin g) => v i) rfl,
        (closure_mono fun z (hz : a z i ≠ 0) (h : a z = 0) => hz (by simp [h])).trans
          (ha.tsupport_subset.trans (iInter_subset _ i))⟩
    obtain ⟨η, w, h1, h2, h3, h4, h5⟩ := h.exists_field a hai
    obtain ⟨h6, h7, h8⟩ := hO.self_of_nhds
    obtain ⟨-, h9, h10⟩ := h4 _ _ h6
    have h11 := hF.curveOperator_eq η h1 (h5 univ fun _ _ _ => mem_univ _) h3 (fun z => a z j) z hz
      (hai j).contDiff.contDiffAt (by
        filter_upwards [hO] with x hx
        rw [(h4 _ _ hx.1).1, Prod.mk.eta, hx.2.1, hx.2.2])
    have h12 : fderiv ℝ (fun z => a z j) z = _ :=
      (((EuclideanSpace.proj (𝕜 := ℂ) j).restrictScalars ℝ).hasFDerivAt.comp z
        (ha.contDiff.differentiable (by simp) z).hasFDerivAt).fderiv
    rw [← h10, h9, Prod.mk.eta, h7] at h11
    simpa [planeOperator, h12, ha0, ha1, ha2, hα] using h11
  have h1 (b : EuclideanSpace ℂ (Fin g)) : L' (F z) b = k' z (b j) := by
    simpa [smul_smul, ← mul_assoc] using key 0 (I • b)
  refine ⟨h1 b, ?_⟩
  rw [← h1]
  simpa using key b 0

end SeibergWitten.VortexSurface
