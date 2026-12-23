import Canon.Bridge.Proofs.Virtual.SurfaceLinkGauss
import Canon.Lemmas.Links3.Proofs.Virtual.SurfaceLinks
import Canon.Lemmas.FurtherNotions.StableSurfaceLink.Disc
import Canon.Lemmas.TopManifold.DomainImage
import Canon.Other.Proofs.Lemmas.Knot.Virtual.FingerDiagram
import Canon.Published3.Virtual.SurfaceBigon

/-!
# The finger move is a second Reidemeister move

`Canon.SurfaceLink.FingerStrip.link` pushes a finger of one strand of a link in a thickened surface
across another strand, inside a strip of the surface.  If the projection of the link is regular,
this is the official second Reidemeister move `Published3.SurfaceLink.AddsBigon`, for links that
every component of the surface lies under.  The converse is in `Virtual.FingerMoveConverse`.

## Main results

* `Published3.Links.FingerMoves.addsBigon_official`: the finger move is the official move.
-/

noncomputable section

open Set Metric Real
open Canon (fingerBox SameParam isOpen_fingerBox)
open Canon.SurfaceLink.FingerStrip
open Diagram.PlaneDiagram (OnArc InArc)
open scoped Manifold ContDiff Topology

namespace Published3.Links.FingerMoves

variable {S : Canon.ClosedOrientedManifold 2} {L : Canon.SurfaceLink S} (F : L.FingerStrip)
  (above : Bool)

/-- The disc of the move consists of the points of the strip at which this function is at most
`25 / 9`. -/
def size (z : ℝ × ℝ) : ℝ := (z.1 - 1) ^ 2 + 4 * z.2 ^ 2

/-- The part of the finger in the disc. -/
theorem size_reach {r : ℝ → ℝ → Prop} (hr : r = (· ≤ ·) ∨ r = (· < ·)) (s y : ℝ) :
    r (size (reach s y, y)) (25 / 9) ↔ r |y| (2 / 3) := by
  have h1 := reach_mem s y
  have h2 := sq_abs y
  have h3 := abs_nonneg y
  have h4 : |y| < 1 / 2 → size (reach s y, y) < 25 / 9 := fun h => by
    simp only [size]
    nlinarith [h1.1, h1.2]
  have h5 : 1 / 2 ≤ |y| → size (reach s y, y) = 1 + 4 * |y| ^ 2 := fun h => by
    simp [size, reach_eq_zero s h]
  rcases lt_or_ge |y| (1 / 2) with h | h
  · rcases hr with rfl | rfl
    · exact iff_of_true (h4 h).le (by linarith)
    · exact iff_of_true (h4 h) (by linarith)
  · rcases hr with rfl | rfl <;> simp only [h5 h] <;> constructor <;> intro h' <;> nlinarith

/-- The part of the other strand in the disc. -/
theorem size_one {r : ℝ → ℝ → Prop} (hr : r = (· ≤ ·) ∨ r = (· < ·)) (y : ℝ) :
    r (size (1, y)) (25 / 9) ↔ r |y| (5 / 6) := by
  have h2 := sq_abs y
  have h3 := abs_nonneg y
  have h : size (1, y) = 4 * |y| ^ 2 := by simp [size]
  rcases hr with rfl | rfl <;> simp only [h] <;> constructor <;> intro h' <;> nlinarith

/-- The disc lies in the strip. -/
theorem mem_fingerBox {z : ℝ × ℝ} (h : size z < 4) : z ∈ fingerBox := by
  simp only [size] at h
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith [sq_nonneg (z.1 - 1), sq_nonneg z.2]

/-- A point of the moving projection is in the disc, or inside it, when it is on one of two arcs. -/
theorem mem_image_iff {r : ℝ → ℝ → Prop} (hr : r = (· ≤ ·) ∨ r = (· < ·)) (s : ℝ)
    (k : Fin L.numComponents) (t : ℝ) :
    (F.moveCurve above k (s, t)).1 ∈ F.toFun '' {z | r (size z) (25 / 9)} ↔
      (∃ y, r |y| (2 / 3) ∧ SameParam (k, t) (F.placeA y)) ∨
        ∃ y, r |y| (5 / 6) ∧ SameParam (k, t) (F.placeB y) := by
  have hlt {x c d : ℝ} (hc : c < d) (h : r x c) : x < d := by
    rcases hr with rfl | rfl
    exacts [h.trans_lt hc, h.trans hc]
  have hmem {w : ℝ × ℝ} (hw : w ∈ fingerBox) :
      F.toFun w ∈ F.toFun '' {z | r (size z) (25 / 9)} ↔ r (size w) (25 / 9) := by
    refine ⟨?_, fun h => ⟨w, h, rfl⟩⟩
    rintro ⟨z, hz, e⟩
    rwa [← F.injOn (mem_fingerBox (hlt (by norm_num) hz)) hw e]
  rcases F.shadow_moveCurve above k s t with ⟨y, hy, hA, -, e⟩ | ⟨y, hy, hB, -, e⟩ | ⟨hA, hB, e⟩
  · rw [e, hmem (mem_box (reach_mem s y) hy), size_reach hr]
    refine ⟨fun h => Or.inl ⟨y, h, hA⟩, ?_⟩
    rintro (⟨y', h, h'⟩ | ⟨y', h, h'⟩)
    · rwa [F.placeA_inj hy (hlt (by norm_num) h) (hA.symm.trans h')]
    · exact absurd (hA.symm.trans h') (F.not_sameParam hy (hlt (by norm_num) h))
  · rw [e, hmem (mem_box ⟨zero_le_one, one_le_two⟩ hy), size_one hr]
    refine ⟨fun h => Or.inr ⟨y, h, hB⟩, ?_⟩
    rintro (⟨y', h, h'⟩ | ⟨y', h, h'⟩)
    · exact absurd (h'.symm.trans hB) (F.not_sameParam (hlt (by norm_num) h) hy)
    · rwa [F.placeB_inj hy (hlt (by norm_num) h) (hB.symm.trans h')]
  · rw [e]
    refine iff_of_false ?_ ?_
    · rintro ⟨z, hz, e⟩
      exact F.ne_of_else hA hB (mem_fingerBox (hlt (by norm_num) hz)) e
    · rintro (⟨y, h, h'⟩ | ⟨y, h, h'⟩)
      exacts [hA y (hlt (by norm_num) h) h', hB y (hlt (by norm_num) h) h']

/-- The coordinates of the disc. -/
def place (v : EuclideanSpace ℝ (Fin 2)) : ℝ × ℝ := (1 + 5 / 3 * v 0, 5 / 6 * v 1)

/-- The size of a point of the disc. -/
theorem size_place (v : EuclideanSpace ℝ (Fin 2)) : size (place v) = 25 / 9 * ‖v‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs,
    sq_abs, size, place]
  ring

/-- A parametrisation of the disc by the plane. -/
theorem exists_param : ∃ h : EuclideanSpace ℝ (Fin 2) → ℝ × ℝ, ContDiff ℝ ∞ h ∧
    Function.Injective h ∧ (∀ z, Function.Injective (fderiv ℝ h z)) ∧ (∀ z, h z ∈ fingerBox) ∧
      h '' closedBall 0 1 = {z | size z ≤ 25 / 9} := by
  obtain ⟨h, hh, hi, hd, hr, hD⟩ :=
    FurtherNotions.StableSurfaceLink.exists_plane_to_ball (r := 6 / 5) (by norm_num)
  let q : ℝ × ℝ → EuclideanSpace ℝ (Fin 2) := fun w => !₂[3 / 5 * (w.1 - 1), 6 / 5 * w.2]
  have hp : ContDiff ℝ ∞ place := by
    unfold place
    fun_prop
  have hq : ContDiff ℝ ∞ q := by
    refine contDiff_euclidean.2 fun i => ?_
    fin_cases i
    · exact contDiff_const.mul (contDiff_fst.sub contDiff_const)
    · exact contDiff_const.mul contDiff_snd
  have hqp (v : EuclideanSpace ℝ (Fin 2)) : q (place v) = v := by
    ext i
    fin_cases i <;> simp [q, place] <;> ring
  have hpq (w : ℝ × ℝ) : place (q w) = w := by
    refine Prod.ext ?_ ?_ <;> simp [q, place] <;> ring
  refine ⟨place ∘ h, hp.comp hh, (Function.LeftInverse.injective hqp).comp hi, fun z => ?_,
    fun z => mem_fingerBox ?_, ?_⟩
  · have h1 : (fderiv ℝ q (place (h z))).comp (fderiv ℝ place (h z)) = .id ℝ _ := by
      rw [← fderiv_comp _ (hq.differentiable (by simp) _) (hp.differentiable (by simp) _),
        show q ∘ place = id from funext hqp, fderiv_id]
    rw [fderiv_comp _ (hp.differentiable (by simp) _) (hh.differentiable (by simp) _)]
    exact (Function.LeftInverse.injective (g := fderiv ℝ q (place (h z))) fun v =>
      DFunLike.congr_fun h1 v).comp (hd z)
  · have := mem_ball_zero_iff.1 (hr z)
    rw [Function.comp_apply, size_place]
    nlinarith [norm_nonneg (h z)]
  · rw [image_comp, hD]
    ext w
    constructor
    · rintro ⟨v, hv, rfl⟩
      have := mem_closedBall_zero_iff.1 hv
      change size (place v) ≤ _
      rw [size_place]
      nlinarith [norm_nonneg v]
    · intro hw
      refine ⟨q w, ?_, hpq w⟩
      change size w ≤ _ at hw
      rw [← hpq w, size_place] at hw
      rw [mem_closedBall_zero_iff]
      nlinarith [norm_nonneg (q w)]

/-- The disc of the move is a smooth disc. -/
theorem isSmoothDisc : Virtual.IsSmoothDisc (𝓡 2) (F.toFun '' {z | size z ≤ 25 / 9}) := by
  obtain ⟨h, hh, hi, hd, hr, hD⟩ := exists_param
  have hF (z) : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ F.toFun (h z) :=
    F.contMDiffOn.contMDiffAt (isOpen_fingerBox.mem_nhds (hr z))
  refine ⟨F.toFun ∘ h, fun z => (hF z).comp z hh.contMDiff.contMDiffAt,
    fun z w e => hi (F.injOn (hr z) (hr w) e), fun z => ?_, by rw [image_comp, hD]⟩
  rw [mfderiv_comp z ((hF z).mdifferentiableAt (by simp))
    (hh.contMDiff.mdifferentiableAt (by simp)), mfderiv_eq_fderiv]
  exact (F.deriv₂_injective (hr z)).comp (hd z)

/-- The points inside the disc of the move. -/
theorem interior_disc : interior (F.toFun '' {z | size z ≤ 25 / 9}) =
    F.toFun '' {z | size z < 25 / 9} := by
  obtain ⟨h, hh, hi, -, hr, hD⟩ := exists_param
  have ho : IsOpenMap (F.toFun ∘ h) :=
    TopManifold.isOpenMap_of_injective_of_euclidean_charts (fun x => ⟨.refl _, trivial⟩)
      (fun y => ⟨chartAt _ y, mem_chart_source _ y⟩)
      (F.contMDiffOn.continuousOn.comp_continuous hh.continuous hr)
      fun z w e => hi (F.injOn (hr z) (hr w) e)
  have hs : Continuous size := by
    unfold size
    fun_prop
  refine Subset.antisymm (fun x hx => ?_) (interior_maximal
    (image_mono fun z (hz : size z < _) => (hz.le : size z ≤ _)) ?_)
  · obtain ⟨z, hz, rfl⟩ := interior_subset hx
    change size z ≤ 25 / 9 at hz
    refine ⟨z, show size z < 25 / 9 from lt_of_le_of_ne hz fun hz' => ?_, rfl⟩
    have hbox {w : ℝ × ℝ} (hw : size w ≤ 25 / 9) : w ∈ fingerBox :=
      mem_fingerBox (hw.trans_lt (by norm_num))
    have hW := F.contMDiffOn.continuousOn.isOpen_inter_preimage isOpen_fingerBox
      (isOpen_interior (s := F.toFun '' {z | size z ≤ 25 / 9}))
    have hc : Continuous fun t : ℝ => ((1 + t * (z.1 - 1), t * z.2) : ℝ × ℝ) := by fun_prop
    have h1 : ∀ᶠ t : ℝ in 𝓝[>] 1, ((1 + t * (z.1 - 1), t * z.2) : ℝ × ℝ) ∈
        fingerBox ∩ F.toFun ⁻¹' interior (F.toFun '' {z | size z ≤ 25 / 9}) :=
      (hc.continuousAt.eventually_mem (hW.mem_nhds (by simpa using ⟨hbox hz, hx⟩))).filter_mono
        nhdsWithin_le_nhds
    obtain ⟨t, ⟨ht, ht'⟩, ht1⟩ := (h1.and self_mem_nhdsWithin).exists
    obtain ⟨w, hw, e⟩ := interior_subset ht'
    change size w ≤ 25 / 9 at hw
    rw [F.injOn (hbox hw) ht e] at hw
    have ht2 : size (1 + t * (z.1 - 1), t * z.2) = t ^ 2 * size z := by
      simp only [size]
      ring
    rw [ht2, hz'] at hw
    change 1 < t at ht1
    nlinarith
  · have e : F.toFun '' {z | size z < 25 / 9} = (F.toFun ∘ h) '' {v | size (h v) < 25 / 9} := by
      ext x
      constructor
      · rintro ⟨z, hz, rfl⟩
        obtain ⟨v, -, rfl⟩ := hD.symm.subset (show size z ≤ 25 / 9 from le_of_lt hz)
        exact ⟨v, hz, rfl⟩
      · rintro ⟨v, hv, rfl⟩
        exact ⟨h v, hv, rfl⟩
    rw [e]
    exact ho _ (isOpen_lt (hs.comp hh.continuous) continuous_const)

/-- The parameters of an arc, as a function of the height in the strip. -/
theorem mem_arc_iff {c r ρ : ℝ} (hr : r ≠ 0) (x : ℝ) :
    (x ∈ Icc (2 * π * (c - |r| * ρ)) (2 * π * (c + |r| * ρ)) ↔
      ∃ y, |y| ≤ ρ ∧ 2 * π * (c + r * y) = x) ∧
    (x ∈ Ioo (2 * π * (c - |r| * ρ)) (2 * π * (c + |r| * ρ)) ↔
      ∃ y, |y| < ρ ∧ 2 * π * (c + r * y) = x) := by
  have h0 : 0 < 2 * π := by positivity
  obtain ⟨y, rfl⟩ : ∃ y, 2 * π * (c + r * y) = x :=
    ⟨((2 * π)⁻¹ * x - c) / r, by field_simp; ring⟩
  have hy (y' : ℝ) : 2 * π * (c + r * y') = 2 * π * (c + r * y) ↔ y = y' :=
    ⟨fun h => (mul_left_cancel₀ hr (add_left_cancel (mul_left_cancel₀ h0.ne' h))).symm,
      fun h => h ▸ rfl⟩
  simp only [hy, exists_eq_right', mem_Icc, mem_Ioo, mul_le_mul_iff_of_pos_left h0,
    mul_lt_mul_iff_of_pos_left h0]
  have h1 := abs_pos.2 hr
  constructor
  · rw [← mul_le_mul_iff_of_pos_left (b := |y|) h1, ← abs_mul, abs_le]
    constructor <;> rintro ⟨h, h'⟩ <;> constructor <;> linarith
  · rw [← mul_lt_mul_iff_of_pos_left (b := |y|) h1, ← abs_mul, abs_lt]
    constructor <;> rintro ⟨h, h'⟩ <;> constructor <;> linarith

/-- The points of an arc, with period one and with period `2π`. -/
theorem arc_iff {n : ℕ} {i k : Fin n} {c r ρ : ℝ} (hr : r ≠ 0) (u : ℝ) :
    (OnArc i (2 * π * (c - |r| * ρ)) (2 * π * (c + |r| * ρ)) k u ↔
      ∃ y, |y| ≤ ρ ∧ SameParam (k, (2 * π)⁻¹ * u) (i, c + r * y)) ∧
    (InArc i (2 * π * (c - |r| * ρ)) (2 * π * (c + |r| * ρ)) k u ↔
      ∃ y, |y| < ρ ∧ SameParam (k, (2 * π)⁻¹ * u) (i, c + r * y)) := by
  have hu (m : ℤ) (y : ℝ) :
      2 * π * (c + r * y) = u + m * (2 * π) ↔ c + r * y = (2 * π)⁻¹ * u + m := by
    have : u + m * (2 * π) = 2 * π * ((2 * π)⁻¹ * u + m) := by field_simp
    rw [this]
    exact mul_right_inj' (by positivity)
  constructor
  · simp only [OnArc, SameParam, (mem_arc_iff hr _).1, hu]
    exact ⟨fun ⟨h, m, y, hy, e⟩ => ⟨y, hy, h, m, e⟩, fun ⟨y, hy, h, m, e⟩ => ⟨h, m, y, hy, e⟩⟩
  · simp only [InArc, SameParam, (mem_arc_iff hr _).2, hu]
    exact ⟨fun ⟨h, m, y, hy, e⟩ => ⟨y, hy, h, m, e⟩, fun ⟨y, hy, h, m, e⟩ => ⟨h, m, y, hy, e⟩⟩

/-- At the beginning the projection is that of the link. -/
theorem moveCurve_zero (k : Fin L.numComponents) (t : ℝ) :
    (F.moveCurve above k (0, t)).1 = L.shadow k t := by
  have h0 (y : ℝ) : reach 0 y = 0 := by
    simp [reach, smoothTransition.zero_of_nonpos]
  rcases F.shadow_moveCurve above k 0 t with ⟨y, hy, hA, -, e⟩ | ⟨y, hy, hB, -, e⟩ | ⟨hA, hB, e⟩
  · rw [e, h0, ← F.left y hy]
    exact (L.shadow_eq_of_sameParam hA).symm
  · rw [e, ← F.right y hy]
    exact (L.shadow_eq_of_sameParam hB).symm
  · rw [e]
    rfl

/-- The disc of the move. -/
def disc : Set S.carrier := F.toFun '' {z | size z ≤ 25 / 9}

/-- The point over which a point of the first arc runs. -/
theorem proj_compA (s : ℝ) {y : ℝ} (hy : |y| < 1) :
    (F.moveCurve above F.compA (s, (2 * π)⁻¹ * (2 * π * (F.paramA + F.rateA * y)))).1 =
      F.toFun (reach s y, y) := by
  have := F.moveCurve_A (above := above) (s := s) (m := 0) hy
  rw [Int.cast_zero, add_zero] at this
  rw [inv_mul_cancel_left₀ (by positivity), this]
  rfl

/-- The point over which a point of the second arc runs. -/
theorem proj_compB (s : ℝ) {y : ℝ} (hy : |y| < 1) :
    (F.moveCurve above F.compB (s, (2 * π)⁻¹ * (2 * π * (F.paramB + F.rateB * y)))).1 =
      F.toFun (1, y) := by
  have := F.moveCurve_B (above := above) (s := s) (m := 0) hy
  rw [Int.cast_zero, add_zero] at this
  rw [inv_mul_cancel_left₀ (by positivity), this]
  exact F.right y hy

/-- The moving projection meets the disc in two arcs. -/
theorem meetsInTwoArcs (s : ℝ) {p : Fin L.numComponents → ℝ → S.carrier}
    (hp : ∀ k u, p k u = (F.moveCurve above k (s, (2 * π)⁻¹ * u)).1) :
    (∀ k u, p k u ∈ disc F ↔
      OnArc F.compA (2 * π * (F.paramA - |F.rateA| * (2 / 3)))
          (2 * π * (F.paramA + |F.rateA| * (2 / 3))) k u ∨
        OnArc F.compB (2 * π * (F.paramB - |F.rateB| * (5 / 6)))
          (2 * π * (F.paramB + |F.rateB| * (5 / 6))) k u) ∧
    (∀ k u, p k u ∈ interior (disc F) ↔
      InArc F.compA (2 * π * (F.paramA - |F.rateA| * (2 / 3)))
          (2 * π * (F.paramA + |F.rateA| * (2 / 3))) k u ∨
        InArc F.compB (2 * π * (F.paramB - |F.rateB| * (5 / 6)))
          (2 * π * (F.paramB + |F.rateB| * (5 / 6))) k u) ∧
    InjOn (p F.compA) (Icc (2 * π * (F.paramA - |F.rateA| * (2 / 3)))
      (2 * π * (F.paramA + |F.rateA| * (2 / 3)))) ∧
    InjOn (p F.compB) (Icc (2 * π * (F.paramB - |F.rateB| * (5 / 6)))
      (2 * π * (F.paramB + |F.rateB| * (5 / 6)))) := by
  refine ⟨fun k u => ?_, fun k u => ?_, fun u hu v hv e => ?_, fun u hu v hv e => ?_⟩
  · rw [(arc_iff F.rateA_ne u).1, (arc_iff F.rateB_ne u).1, hp]
    exact mem_image_iff F above (Or.inl rfl) s k _
  · rw [(arc_iff F.rateA_ne u).2, (arc_iff F.rateB_ne u).2, hp, disc, interior_disc]
    exact mem_image_iff F above (Or.inr rfl) s k _
  · obtain ⟨y, hy, rfl⟩ := ((mem_arc_iff F.rateA_ne _).1).1 hu
    obtain ⟨z, hz, rfl⟩ := ((mem_arc_iff F.rateA_ne _).1).1 hv
    have hy' : |y| < 1 := hy.trans_lt (by norm_num)
    have hz' : |z| < 1 := hz.trans_lt (by norm_num)
    rw [hp, hp, proj_compA F above s hy', proj_compA F above s hz'] at e
    exact congrArg (fun w : ℝ × ℝ => 2 * π * (F.paramA + F.rateA * w.2))
      (F.injOn (mem_box (reach_mem s y) hy') (mem_box (reach_mem s z) hz') e)
  · obtain ⟨y, hy, rfl⟩ := ((mem_arc_iff F.rateB_ne _).1).1 hu
    obtain ⟨z, hz, rfl⟩ := ((mem_arc_iff F.rateB_ne _).1).1 hv
    have hy' : |y| < 1 := hy.trans_lt (by norm_num)
    have hz' : |z| < 1 := hz.trans_lt (by norm_num)
    rw [hp, hp, proj_compB F above s hy', proj_compB F above s hz'] at e
    exact congrArg (fun w : ℝ × ℝ => 2 * π * (F.paramB + F.rateB * w.2)) (F.injOn
      (mem_box ⟨zero_le_one, one_le_two⟩ hy') (mem_box ⟨zero_le_one, one_le_two⟩ hz') e)

/-- The upper points of a link in a thickened surface. -/
theorem isOver_official_iff {M : Canon.SurfaceLink S}
    (h : ∀ x, ∃ i t, M.shadow i t ∈ connectedComponent x) (k : Fin M.numComponents) (u : ℝ) :
    SurfaceLink.IsOver (Links.SurfaceLink.official M h) k u ↔ ∃ j t,
      M.shadow j t = M.shadow k ((2 * π)⁻¹ * u) ∧ M.height j t < M.height k ((2 * π)⁻¹ * u) := by
  constructor
  · rintro ⟨j, t, h1, h2⟩
    exact ⟨j, (2 * π)⁻¹ * t, h1, h2⟩
  · rintro ⟨j, t, h1, h2⟩
    refine ⟨j, 2 * π * t, ?_⟩
    change M.shadow j ((2 * π)⁻¹ * (2 * π * t)) = _ ∧ M.height j ((2 * π)⁻¹ * (2 * π * t)) < _
    rw [inv_mul_cancel_left₀ (by positivity)]
    exact ⟨h1, h2⟩

/-- A point outside of the disc does not move, and stays an upper point or another one. -/
theorem outside {k : Fin L.numComponents} {t : ℝ} (ht : L.shadow k t ∉ interior (disc F)) :
    (F.link above).shadow k t = L.shadow k t ∧
      ((∃ j u, (F.link above).shadow j u = (F.link above).shadow k t ∧
          (F.link above).height j u < (F.link above).height k t) ↔
        ∃ j u, L.shadow j u = L.shadow k t ∧ L.height j u < L.height k t) := by
  have height {M : Canon.SurfaceLink S} {p q : Fin M.numComponents × ℝ} (h : SameParam p q) :
      M.height p.1 p.2 = M.height q.1 q.2 := by
    obtain ⟨i, a⟩ := p
    obtain ⟨j, b⟩ := q
    obtain ⟨h1, m, h2⟩ := h
    dsimp only at h1 h2
    subst h1 h2
    have := (M.isFamily.periodic i).int_mul m a
    rw [mul_one] at this
    exact congrArg (fun x : Canon.ThickenedSurface S => (x.2 : ℝ)) this.symm
  rw [disc, interior_disc, ← moveCurve_zero F above, mem_image_iff F above (Or.inr rfl) 0,
    not_or, not_exists, not_exists] at ht
  obtain ⟨hA, hB⟩ := ht
  have off {s y : ℝ} (hy : reach s y = 1) : |y| < 1 / 2 := by
    by_contra! h
    simp [reach_eq_zero s h] at hy
  constructor
  · rcases F.shadow_moveCurve above k 1 t with ⟨y, hy, h, -, e⟩ | ⟨y, hy, h, -, e⟩ | ⟨_, _, e⟩
    · have hy' : 2 / 3 ≤ |y| := not_lt.1 fun h' => hA y ⟨h', h⟩
      refine e.trans ?_
      rw [reach_eq_zero 1 (by linarith), ← F.left y hy]
      exact (L.shadow_eq_of_sameParam h).symm
    · refine e.trans ?_
      rw [← F.right y hy]
      exact (L.shadow_eq_of_sameParam h).symm
    · exact congrArg Prod.fst e
  · constructor
    · rintro ⟨j, u, h1, h2⟩
      rcases F.meeting_cases above h1 with h | ⟨y, -, hy, ⟨-, h⟩ | ⟨-, h⟩⟩ | ⟨a, b, c, d, h⟩
      · exact absurd (height (M := F.link above) h) h2.ne
      · exact absurd ⟨(off hy).trans (by norm_num), h⟩ (hB y)
      · exact absurd ⟨(off hy).trans (by norm_num), h⟩ (hA y)
      · refine ⟨j, u, h, ?_⟩
        rwa [Canon.SurfaceLink.height, Canon.SurfaceLink.height, link_curve_of_off a b,
          link_curve_of_off c d] at h2
    · rintro ⟨j, u, h1, h2⟩
      rw [← moveCurve_zero F above, ← moveCurve_zero F above] at h1
      rcases F.meeting_cases above h1 with h | ⟨y, -, hy, ⟨-, h⟩ | ⟨-, h⟩⟩ | ⟨a, b, c, d, h⟩
      · exact absurd (height h) h2.ne
      · exact absurd ⟨(off hy).trans (by norm_num), h⟩ (hB y)
      · exact absurd ⟨(off hy).trans (by norm_num), h⟩ (hA y)
      · refine ⟨j, u, ?_⟩
        rw [Canon.SurfaceLink.height, Canon.SurfaceLink.height, Canon.SurfaceLink.shadow,
          Canon.SurfaceLink.shadow, link_curve_of_off a b, link_curve_of_off c d]
        exact ⟨h, h2⟩

/-- Every component of the surface still lies under the link. -/
theorem exists_mem_connectedComponent (h : ∀ x, ∃ i t, L.shadow i t ∈ connectedComponent x)
    (x : S.carrier) : ∃ i t, (F.link above).shadow i t ∈ connectedComponent x := by
  obtain ⟨i, t, hx⟩ := h x
  have hc : Continuous fun s => (F.moveCurve above i (s, t)).1 :=
    continuous_fst.comp ((F.contMDiff_moveCurve above i).continuous.comp (by fun_prop))
  refine ⟨i, t, ?_⟩
  rw [connectedComponent_eq hx, ← moveCurve_zero F above]
  exact (isPreconnected_range hc).subset_connectedComponent ⟨0, rfl⟩ ⟨1, rfl⟩

/-- The points at which the two arcs cross. -/
theorem crossings_eq (s : ℝ) {p : Fin L.numComponents → ℝ → S.carrier}
    (hp : ∀ k u, p k u = (F.moveCurve above k (s, (2 * π)⁻¹ * u)).1) :
    p F.compA '' Icc (2 * π * (F.paramA - |F.rateA| * (2 / 3)))
        (2 * π * (F.paramA + |F.rateA| * (2 / 3))) ∩
      p F.compB '' Icc (2 * π * (F.paramB - |F.rateB| * (5 / 6)))
        (2 * π * (F.paramB + |F.rateB| * (5 / 6))) =
      {x | ∃ y, reach s y = 1 ∧ F.toFun (1, y) = x} := by
  ext x
  constructor
  · rintro ⟨⟨u, hu, rfl⟩, v, hv, e⟩
    obtain ⟨y, hy, rfl⟩ := ((mem_arc_iff F.rateA_ne _).1).1 hu
    obtain ⟨z, hz, rfl⟩ := ((mem_arc_iff F.rateB_ne _).1).1 hv
    have hy' : |y| < 1 := hy.trans_lt (by norm_num)
    have hz' : |z| < 1 := hz.trans_lt (by norm_num)
    rw [hp, hp, proj_compA F above s hy', proj_compB F above s hz'] at e
    rw [hp, proj_compA F above s hy', ← e]
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (F.injOn (mem_box ⟨zero_le_one, one_le_two⟩ hz')
      (mem_box (reach_mem s y) hy') e)
    dsimp only at h1 h2
    exact ⟨z, h2 ▸ h1.symm, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    have hy' : |y| < 1 / 2 := by
      by_contra! h
      simp [reach_eq_zero s h] at hy
    refine ⟨⟨_, ((mem_arc_iff F.rateA_ne _).1).2 ⟨y, by linarith, rfl⟩, ?_⟩,
      _, ((mem_arc_iff F.rateB_ne _).1).2 ⟨y, by linarith, rfl⟩, ?_⟩
    · rw [hp, proj_compA F above s (by linarith), hy]
    · rw [hp, proj_compB F above s (by linarith)]

/-- At the end there are two crossings. -/
theorem ncard_edges : {x | ∃ y, reach 1 y = 1 ∧ F.toFun (1, y) = x}.ncard = 2 := by
  have hi : Function.Injective fun k : Bool => F.toFun (1, edge k) := fun k k' e =>
    edge_injective (congrArg Prod.snd (F.injOn (mem_box ⟨zero_le_one, one_le_two⟩
      (abs_edge_lt_one k)) (mem_box ⟨zero_le_one, one_le_two⟩ (abs_edge_lt_one k')) e))
  have h : {x | ∃ y, reach 1 y = 1 ∧ F.toFun (1, y) = x} =
      (fun k => F.toFun (1, edge k)) '' univ := by
    ext x
    simp only [reach_one_eq_one_iff, image_univ]
    constructor
    · rintro ⟨_, ⟨k, rfl⟩, e⟩
      exact ⟨k, e⟩
    · rintro ⟨k, e⟩
      exact ⟨_, ⟨k, rfl⟩, e⟩
  rw [h, ncard_image_of_injective _ hi, ncard_univ, Nat.card_eq_fintype_card, Fintype.card_bool]

/-- **The finger move is the second Reidemeister move**, for a link with a regular projection that
every component of the surface lies under. -/
theorem addsBigon_official (hL : L.IsGeneric)
    (h : ∀ x, ∃ i t, L.shadow i t ∈ connectedComponent x) :
    SurfaceLink.AddsBigon (Links.SurfaceLink.official L h) (Links.SurfaceLink.official
      (F.link above) (exists_mem_connectedComponent F above h)) := by
  set h' := exists_mem_connectedComponent F above h
  have eP (k u) : (Links.SurfaceLink.official L h).proj k u =
      (F.moveCurve above k (0, (2 * π)⁻¹ * u)).1 := (moveCurve_zero F above k _).symm
  have eQ (k u) : (Links.SurfaceLink.official (F.link above) h').proj k u =
      (F.moveCurve above k (1, (2 * π)⁻¹ * u)).1 := rfl
  have hP := meetsInTwoArcs F above 0 eP
  have hQ := meetsInTwoArcs F above 1 eQ
  have cP := crossings_eq F above 0 eP
  have cQ := crossings_eq F above 1 eQ
  have hrP : (Links.SurfaceLink.official L h).IsRegular :=
    (Links.SurfaceLink.isModelledBy_official h).isRegular_iff.2 hL
  have hrQ : (Links.SurfaceLink.official (F.link above) h').IsRegular :=
    (Links.SurfaceLink.isModelledBy_official h').isRegular_iff.2 (F.isGeneric_link above hL)
  have hout (k u) (hu : (Links.SurfaceLink.official L h).proj k u ∉ interior (disc F)) :
      (Links.SurfaceLink.official (F.link above) h').proj k u =
          (Links.SurfaceLink.official L h).proj k u ∧
        (SurfaceLink.IsOver (Links.SurfaceLink.official (F.link above) h') k u ↔
          SurfaceLink.IsOver (Links.SurfaceLink.official L h) k u) := by
    obtain ⟨h1, h2⟩ := outside F above hu
    exact ⟨h1, (isOver_official_iff h' k u).trans (h2.trans (isOver_official_iff h k u).symm)⟩
  have hover (k : Bool) : SurfaceLink.IsOver (Links.SurfaceLink.official (F.link above) h')
      (F.newPlace above (k, true)).1 (2 * π * (F.newPlace above (k, true)).2) := by
    refine (isOver_official_iff h' _ _).2 ⟨(F.newPlace above (k, false)).1,
      (F.newPlace above (k, false)).2, ?_⟩
    rw [inv_mul_cancel_left₀ (by positivity)]
    obtain ⟨h1, h2, -⟩ := F.link_newPlace above k
    exact ⟨(h1 false).trans (h1 true).symm, h2⟩
  have e0 : {x | ∃ y, reach 0 y = 1 ∧ F.toFun (1, y) = x} = ∅ := by
    refine eq_empty_of_forall_notMem fun x ⟨y, hy, _⟩ => ?_
    simp [reach, smoothTransition.zero_of_nonpos] at hy
  cases above
  · refine ⟨Links.SurfaceLink.closedLink (F.link false).isFamily, _,
      (Links.SurfaceLink.official (F.link false) h').meets, disc F, F.compB, F.compA, _, _, _, _,
      rfl, hrP, hrQ, isSmoothDisc F, ⟨fun k u => (hP.1 k u).trans or_comm,
        fun k u => (hP.2.1 k u).trans or_comm, hP.2.2.2, hP.2.2.1⟩,
      ⟨fun k u => (hQ.1 k u).trans or_comm, fun k u => (hQ.2.1 k u).trans or_comm, hQ.2.2.2,
        hQ.2.2.1⟩, hout, (inter_comm _ _).trans (cP.trans e0),
      (congrArg ncard ((inter_comm _ _).trans cQ)).trans (ncard_edges F), fun s hs hx => ?_⟩
    obtain ⟨y, hy, rfl⟩ := ((mem_arc_iff F.rateB_ne _).1).1 hs
    obtain ⟨z, hz, e⟩ := ((inter_comm _ _).trans cQ).subset hx
    obtain ⟨k, rfl⟩ := reach_one_eq_one_iff.1 hz
    have hy' : |y| < 1 := hy.trans_lt (by norm_num)
    have e' := e.trans (proj_compB F false 1 hy')
    obtain rfl : edge k = y := congrArg Prod.snd (F.injOn (mem_box ⟨zero_le_one, one_le_two⟩
      (abs_edge_lt_one k)) (mem_box ⟨zero_le_one, one_le_two⟩ hy') e')
    exact hover k
  · refine ⟨Links.SurfaceLink.closedLink (F.link true).isFamily, _,
      (Links.SurfaceLink.official (F.link true) h').meets, disc F, F.compA, F.compB, _, _, _, _,
      rfl, hrP, hrQ, isSmoothDisc F, hP, hQ, hout, cP.trans e0, (congrArg ncard cQ).trans
        (ncard_edges F), fun s hs hx => ?_⟩
    obtain ⟨y, hy, rfl⟩ := ((mem_arc_iff F.rateA_ne _).1).1 hs
    obtain ⟨z, hz, e⟩ := cQ.subset hx
    obtain ⟨k, rfl⟩ := reach_one_eq_one_iff.1 hz
    have hy' : |y| < 1 := hy.trans_lt (by norm_num)
    have e' := e.trans (proj_compA F true 1 hy')
    obtain rfl : edge k = y := congrArg Prod.snd (F.injOn (mem_box ⟨zero_le_one, one_le_two⟩
      (abs_edge_lt_one k)) (mem_box (reach_mem 1 y) hy') e')
    exact hover k

end Published3.Links.FingerMoves
