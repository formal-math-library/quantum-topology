/-
One of two strands is lifted where they leave a slot.
-/
import Canon.Lemmas.Skein.BigonWallMove
import Canon.Lemmas.Skein.TwoPunctures
import Canon.Lemmas.Skein.Wall.HeightTangle
import Canon.Other.Proofs.Lemmas.Skein.Bigon.Chords
import Canon.Other.Proofs.Lemmas.Skein.Splitting.Slot

/-!
# A lift near the far side of a slot

The two strands of the standard picture of an exchange of states leave the half-ball at the same
height.  A change of heights over the surface, near the far side of a slot, lifts one of them.

## Main definition

* `Links5.exitLift`: the lift, in the coordinates of the slot.

## Main result

* `Links5.exists_exitLift`: the change of heights.
-/

open Set Filter Function Skein.KRel
open Canon.Skein (IsPositiveHalfPlaneChart planeCoords)
open Canon.Skein.Bigon (lateRamp)
open Canon.Skein.Splitting (Slot)
open scoped Manifold ContDiff Topology

noncomputable section

namespace Links5

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] [T2Space F] {o : Canon.ManifoldOrientation (𝓡∂ 2) F}

/-- A smooth function with compact support on the half-plane is carried to the surface by a
chart. -/
theorem contMDiff_extend {w : EuclideanHalfSpace 2 → F} (hw : IsPositiveHalfPlaneChart o w)
    {B : EuclideanHalfSpace 2 → ℝ} (hB : ContMDiff (𝓡∂ 2) 𝓘(ℝ) ∞ B) (hc : HasCompactSupport B) :
    ContMDiff (𝓡∂ 2) 𝓘(ℝ) ∞ (extend w B 0) := by
  intro y
  by_cases hy : y ∈ range w
  · obtain ⟨p, rfl⟩ := hy
    have e : invFun w (w p) = p := leftInverse_invFun hw.1.injective p
    refine ContMDiffAt.congr_of_eventuallyEq (f := B ∘ invFun w) ((hB _).comp _
      (hw.contMDiffAt_invFun p)) ?_
    filter_upwards [hw.1.isOpen_range.mem_nhds ⟨p, rfl⟩] with z ⟨q, hq⟩
    rw [← hq, hw.1.injective.extend_apply, comp, leftInverse_invFun hw.1.injective q]
  · have hcl : IsClosed (w '' tsupport B) := (hc.isCompact.image hw.1.continuous).isClosed
    have h0 : extend w B 0 =ᶠ[𝓝 y] fun _ => 0 := by
      filter_upwards [hcl.isOpen_compl.mem_nhds fun ⟨p, _, h⟩ => hy ⟨p, h⟩] with z hz
      by_cases hzr : z ∈ range w
      · obtain ⟨q, rfl⟩ := hzr
        rw [hw.1.injective.extend_apply]
        exact image_eq_zero_of_notMem_tsupport fun h => hz ⟨q, h, rfl⟩
      · exact extend_apply' _ _ _ hzr
    exact contMDiffAt_const.congr_of_eventuallyEq h0

/-- The lift over the point with the coordinates `x` and `y`, in the coordinates of a slot. -/
def exitLift (x y : ℝ) : ℝ :=
  lateRamp x * Real.smoothTransition (2 - x) *
    (Real.smoothTransition (-4 * y) * Real.smoothTransition (y + 2)) / 6

theorem exitLift_mem (x y : ℝ) : exitLift x y ∈ Icc (0 : ℝ) (1 / 6) := by
  have h := fun x => Real.smoothTransition.nonneg x
  have h' := fun x => Real.smoothTransition.le_one x
  have k := mul_nonneg (mul_nonneg (h (8 * x - 6)) (h (2 - x)))
    (mul_nonneg (h (-4 * y)) (h (y + 2)))
  have k' := mul_le_one₀ (mul_le_one₀ (h' (8 * x - 6)) (h (2 - x)) (h' (2 - x)))
    (mul_nonneg (h (-4 * y)) (h (y + 2))) (mul_le_one₀ (h' (-4 * y)) (h (y + 2)) (h' (y + 2)))
  exact ⟨div_nonneg k (by norm_num), div_le_div_of_nonneg_right k' (by norm_num)⟩

theorem contDiff_exitLift : ContDiff ℝ ∞ fun p : ℝ × ℝ => exitLift p.1 p.2 := by
  have h : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  exact (((h.comp (by fun_prop)).mul (h.comp (by fun_prop))).mul
    ((h.comp (by fun_prop)).mul (h.comp (by fun_prop)))).div_const 6

/-- The lift is limited to a rectangle off the edge. -/
theorem exitLift_eq_zero {x y : ℝ} (h : x ≤ 3 / 4 ∨ 2 ≤ x ∨ 0 ≤ y ∨ y ≤ -2) : exitLift x y = 0 := by
  have h0 := fun {x : ℝ} (hx : x ≤ 0) => Real.smoothTransition.zero_of_nonpos hx
  rcases h with h | h | h | h
  · rw [exitLift, Canon.Skein.Bigon.lateRamp_of_le h]
    simp
  · rw [exitLift, h0 (x := 2 - x) (by linarith)]
    simp
  · rw [exitLift, h0 (x := -4 * y) (by linarith)]
    simp
  · rw [exitLift, h0 (x := y + 2) (by linarith)]
    simp

/-- The lift as a function on the half-plane. -/
def liftBump (k : ℝ) (p : EuclideanHalfSpace 2) : ℝ := k * exitLift (p.1 0) (p.1 1)

theorem contMDiff_liftBump (k : ℝ) : ContMDiff (𝓡∂ 2) 𝓘(ℝ) ∞ (liftBump k) := by
  have hi : ∀ i : Fin 2, ContMDiff (𝓡∂ 2) 𝓘(ℝ) ∞ fun p : EuclideanHalfSpace 2 => p.1 i := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).contMDiff.comp (𝓡∂ 2).contMDiff
  have h1 : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ × ℝ) ∞ fun p : EuclideanHalfSpace 2 => (p.1 0, p.1 1) :=
    (hi 0).prodMk_space (hi 1)
  have h2 : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ fun p : ℝ × ℝ => k * exitLift p.1 p.2 :=
    (contDiff_const.mul contDiff_exitLift).contMDiff
  have h3 := h2.comp h1
  exact h3

theorem hasCompactSupport_liftBump (k : ℝ) : HasCompactSupport (liftBump k) := by
  have : T2Space (EuclideanHalfSpace 2) := inferInstanceAs (T2Space (Subtype _))
  refine HasCompactSupport.intro Skein.TwoPunctures.isCompact_standardHalfDisc fun p hp => ?_
  rw [liftBump, exitLift_eq_zero, mul_zero]
  by_contra h
  push Not at h
  have h0 : 0 ≤ p.1 0 := p.2
  exact hp (Fin.forall_fin_two.2 ⟨abs_le.2 ⟨by linarith, by linarith [h.2.1]⟩,
    abs_le.2 ⟨by linarith [h.2.2.2], by linarith [h.2.2.1]⟩⟩)

/-- **The lift**, a change of heights over the surface. -/
theorem exists_exitLift (W : Slot o) : ∃ φ : F → ℝ → ℝ, IsFibreHeightChange (𝓡∂ 2) φ ∧
    (∀ x, 0 ≤ x → ∀ y z, heightMap φ (W.point (x, y, z)) = W.point (x, y, z + exitLift x y)) ∧
    ∀ y z, φ y z ∈ Icc z (z + W.size / 6) := by
  have hg := contMDiff_extend W.positive (contMDiff_liftBump W.size)
    (hasCompactSupport_liftBump W.size)
  refine ⟨fun y z => z + extend W.chart (liftBump W.size) 0 y,
    ⟨contMDiff_snd.add (hg.comp contMDiff_fst), fun y z => ?_, fun y hy z => ?_⟩,
    fun x hx y z => ?_, fun y z => ?_⟩
  · rw [deriv_add_const, deriv_id'']
    exact one_pos
  · show z + extend W.chart (liftBump W.size) 0 y = z
    by_cases h : y ∈ range W.chart
    · obtain ⟨p, rfl⟩ := h
      rw [W.positive.1.injective.extend_apply, liftBump, exitLift_eq_zero, mul_zero, add_zero]
      refine .inl (not_lt.1 fun h => ?_)
      exact (𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _ |>.1
        ((W.positive.2.1.mdifferentiableAt (by simp)).isInteriorPoint_of_surjective_mfderiv
          (W.positive.bijective_differential p).2
          ((Canon.Skein.isInteriorPoint_halfPlane _).2 (by linarith))) hy
    · rw [extend_apply' _ _ _ h]
      exact add_zero z
  · refine Prod.ext rfl ?_
    show W.height z + extend W.chart (liftBump W.size) 0 (W.chart (planeCoords x y)) =
      W.height (z + exitLift x y)
    rw [W.positive.1.injective.extend_apply, liftBump, Canon.Skein.planeCoords_zero hx,
      Canon.Skein.planeCoords_one hx]
    simp only [Slot.height]
    ring
  · have hs := W.size_pos
    show z + extend W.chart (liftBump W.size) 0 y ∈ _
    by_cases h : y ∈ range W.chart
    · obtain ⟨p, rfl⟩ := h
      rw [W.positive.1.injective.extend_apply, liftBump]
      obtain ⟨h0, h1⟩ := exitLift_mem (p.1 0) (p.1 1)
      exact ⟨by nlinarith, by nlinarith⟩
    · rw [extend_apply' _ _ _ h]
      exact ⟨(add_zero z).ge, by simp only [Pi.zero_apply]; linarith⟩

omit [IsManifold (𝓡∂ 2) ∞ F] [T2Space F] in
/-- A change of heights over the surface is an isotopy of tangles of bands. -/
theorem isotopicB_heightMap {X : Type*} {n m : ℕ} {c : Fin n → ℝ × ℝ → F × ℝ}
    {a : Fin m → ℝ × ℝ → F × ℝ} (h : Skein.IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary F) c a)
    {φ : F → ℝ → ℝ} (hφ : IsFibreHeightChange (𝓡∂ 2) φ) (σ : Fin m → Bool → X) :
    (Skein.StatedTangle.ofParam h σ).IsotopicB (Skein.StatedTangle.ofParam (h.heightMap hφ) σ) := by
  have hΦ := hφ.isInteriorDiffeotopy
  have e : (heightMap fun (x : F) (z : ℝ) => (1 - (1 : ℝ)) * z + 1 * φ x z) = heightMap φ := by
    funext p
    simp [heightMap]
  have hi := h.isotopicB_comp hΦ.1 hΦ.zero (fun u hu => h.comp_diffeotopy hΦ hu) σ
  have key : Skein.StatedTangle.ofParam (h.heightMap hφ) σ = Skein.StatedTangle.ofParam
      (h.comp_diffeotopy hΦ (u := 1) ⟨zero_le_one, le_rfl⟩) σ := Subtype.ext (by
    rw [Skein.StatedTangle.ofParam_val, Skein.StatedTangle.ofParam_val]
    simp only [e]
    rfl)
  rw [key]
  exact hi

end Links5
