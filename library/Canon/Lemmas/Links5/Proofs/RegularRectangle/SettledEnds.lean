/-
Families over rectangles at the four ends.
-/
import Canon.Lemmas.FloerAnalysis.TRI.RectangleChartFamily
import Canon.Lemmas.FloerAnalysis.TRI.RectangleCornerPaths
import Canon.Lemmas.Links5.Proofs.PuncturedStrip.MovedCoordinate
import Canon.Lemmas.Published5.RegularRectangle.Frames

/-!
# Families over rectangles at the four ends

Near each of its four vertices a family over rectangles is a path of almost complex structures read
at an abscissa that a translation of the half plane moves.  In the coordinates of the strip at the
vertex this abscissa tends to the first coordinate with all derivatives.

## Main definitions

* `Links5.SettlesAt`: families that are a path of structures late at an end.

## Main results

* `Links5.settlesAt_of_moved`: **families over rectangles settle at the four ends.**
-/

open Set Filter Complex HeegaardFloer FloerAnalysis
open FloerAnalysis.Orientation (EndLimit)
open FarFloer.ContactIndependence (cornerPoint halfPlanePoint)
open FarFloer.Signs (cornerPoint_mem endLimit_log_one_add endLimit_halfPlanePoint)
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace Links5

/-- Late at the end `σ` of the coordinates `e` the family is a path of almost complex structures,
read at an abscissa that tends to the first coordinate and is this coordinate on the edges. -/
def SettlesAt {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
    [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] (K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X)
    (e : ℝ × ℝ → ℝ × ℝ) (σ : ℤˣ) : Prop :=
  ∃ (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) (a : ℝ × ℝ → ℝ) (T : ℝ),
    IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J ∧ EndLimit a id σ ∧
      ∀ q ∈ strip, T ≤ ((σ : ℤ) : ℝ) * q.2 → a q ∈ Icc (0 : ℝ) 1 ∧
        (q.1 = 0 ∨ q.1 = 1 → a q = q.1) ∧ K (stripPoint (e q)) = J (a q)

/-- The rectangle is carried into the disc without the vertices. -/
theorem mk_stripPoint_mem_rectangleDomain {h : ℝ} (hh : 0 < h) {p : ℝ × ℝ}
    (hp : p ∈ Published5.rectangleStrip h) : (h, stripPoint p) ∈ rectangleDomain := by
  have := discChart_mem_rectangleDomain hh hp.1 fun h0 => ⟨fun h1 => hp.2 (Or.inl (Prod.ext h0 h1)),
    fun h1 => hp.2 (Or.inr (Prod.ext h0 h1))⟩
  rwa [discChart, one_mul, ← Orientation.stripPoint_eq_stripMap] at this

/-- Late at a vertex on the edge its coordinates are those of points of the rectangle. -/
theorem exists_vertexPoint_mem {h c : ℝ} (hh : 0 < h) (hc : c ∈ ({0, h} : Set ℝ)) :
    ∃ N : ℝ, ∀ q ∈ Orientation.endRegion (-1) N,
      q.2 < 0 ∧ Published5.vertexPoint c q ∈ Published5.rectangleStrip h := by
  obtain ⟨N, -, hN⟩ := Published5.exists_vertexPoint_mem hh
  refine ⟨N, fun q hq => ⟨(hN q hq).1, ?_⟩⟩
  rcases hc with rfl | rfl
  exacts [(hN q hq).2.1, (hN q hq).2.2]

/-- The abscissa at the upper end of the strip, moved by a translation of the half plane at the
opposite end. -/
theorem endLimit_deepAbscissa (τ : ℝ) :
    EndLimit (fun q => deepAbscissa τ q.1 (Real.exp (-(π * q.2)))) id 1 := by
  have h := ((endLimit_log_one_add (endLimit_halfPlanePoint.comp_contDiff
    (Complex.conjCLE.contDiff) |>.congr_limit (m := fun _ => 0) fun s _ => by simp)
      ((τ - 1) / 2 : ℝ)).comp_contDiff (ContinuousLinearMap.fst ℝ ℝ ℝ).contDiff)
  refine (((EndLimit.of_fst contDiffOn_id 1).add h).congr (T₀ := 0) fun q _ _ => ?_).congr_limit
    fun s _ => by simp
  have e : (2 : ℂ) + ((τ - 1) * Real.exp (-(π * q.2)) : ℝ) * cexp (-(π * I * q.1)) =
      ((2 : ℝ) : ℂ) * (1 + ((τ - 1) / 2 : ℝ) * conjCLE (halfPlanePoint q)) := by
    rw [FarFloer.ContactIndependence.halfPlanePoint_re_im, conjCLE_apply, map_mul]
    simp only [conj_ofReal, ← exp_conj, map_mul, conj_I]
    push_cast
    ring_nf
  rw [deepAbscissa, e, arg_real_mul _ two_pos]
  exact congrArg (q.1 + ·) (FarFloer.Signs.fst_equivRealProd_log _).symm

/-- On the edges the translation keeps the abscissa. -/
theorem deepAbscissa_edge {τ s ε : ℝ} (hs : s = 0 ∨ s = 1) (hε : |τ - 1| * |ε| ≤ 1) :
    deepAbscissa τ s ε = s := by
  have h := norm_deepAbscissa_arg_le hε s
  have him : cexp (-(π * I * s)) = ((cexp (-(π * I * s))).re : ℂ) := by
    refine ext rfl ?_
    rw [show -(π * I * s) = ((-(π * s) : ℝ) : ℂ) * I by push_cast; ring, exp_ofReal_mul_I_im,
      ofReal_im]
    rcases hs with rfl | rfl <;> simp
  rw [him, ← ofReal_mul, norm_real, Real.norm_eq_abs] at h
  rw [deepAbscissa, him, ← ofReal_mul, ← ofReal_ofNat, ← ofReal_add, arg_ofReal_of_nonneg, zero_div,
    add_zero]
  linarith [(abs_le.1 h).1]

/-- The moved coordinate has the limit of the coordinate of the strip. -/
theorem endLimit_fst_movedCoordinate (δ : ℝ) :
    EndLimit (fun q => (movedCoordinate δ q).1) id (-1) :=
  (((EndLimit.of_fst contDiffOn_id (-1)).add ((endLimit_movedCoordinate_sub δ).comp_contDiff
    (ContinuousLinearMap.fst ℝ ℝ ℝ).contDiff)).congr (T₀ := 0) fun q _ _ => by simp).congr_limit
      fun s _ => by simp

/-- The coordinate of a point of the strip that a translation moves. -/
theorem vertexCoordinate_stripPoint {δ : ℝ} {q : ℝ × ℝ} (hq : q ∈ strip)
    (h : ‖δ * (halfPlanePoint q)⁻¹‖ ≤ 1 / 2) :
    vertexCoordinate δ (stripPoint q) = (movedCoordinate δ q).1 := by
  have e : ∀ p : ℝ × ℝ, cexp (π * I * (p.1 + p.2 * I)) = halfPlanePoint p := fun p => by
    rw [FarFloer.ContactIndependence.halfPlanePoint]
    ring_nf
  have hm := movedCoordinate_mem_strip hq h
  rw [vertexCoordinate, Orientation.stripPoint_eq_stripMap, halfPlanePoint_stripMap
    (exp_pi_I_mul_add_I_ne_zero (by simpa using hq.1.1) (by simpa using hq.1.2)), e,
    ← halfPlanePoint_movedCoordinate (FarFloer.Signs.re_im_log_one_add h).1, ← e,
    arg_exp_pi_I_mul (by simpa using neg_one_lt_zero.trans_le hm.1.1) (by simpa using hm.1.2),
    mul_div_cancel_left₀ _ Real.pi_ne_zero]
  simp

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {V : Set (SymmetricProductSpace S d)}
  {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}
  {P : Fin 4 → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)} {σ : Fin 4 → ℝ → ℝ}
  {J : ℝ × ℂ → ∀ q : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) q →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) q}
  {h : ℝ} (hJ : IsMovedRectangleFamily V g P σ J)
  (hP : ∀ k, IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) (P k)) (hh : 0 < h)
include hJ hP hh

/-- **Families over rectangles settle at the four ends.** -/
theorem settlesAt_of_moved :
    SettlesAt (fun z => J (h, z)) id (-1) ∧ SettlesAt (fun z => J (h, z)) id 1 ∧
      ∀ c ∈ ({0, h} : Set ℝ), SettlesAt (fun z => J (h, z)) (Published5.vertexPoint c) (-1) := by
  obtain ⟨ε, hε, hcor⟩ := hJ.corners h h hh
  replace hcor := hcor h (left_mem_Icc.2 le_rfl)
  obtain ⟨M, hM⟩ := exists_trianglePoint_near_ends hε
  have hmem : ∀ q ∈ strip, h < |q.2| → (h, stripPoint q) ∈ rectangleDomain := fun q hq hlt =>
    mk_stripPoint_mem_rectangleDomain hh ⟨hq, fun e => by
      rcases e with rfl | rfl
      · simp at hlt
        linarith
      · simp [abs_of_pos hh] at hlt⟩
  refine ⟨?_, ?_, fun c hc => ?_⟩
  · obtain ⟨T, hT0, hT⟩ := exists_norm_mul_inv_halfPlanePoint_le (σ 0 h)
    refine ⟨P 0, fun q => (movedCoordinate (σ 0 h) q).1, max T (max |M| h + 1), hP 0,
      endLimit_fst_movedCoordinate _, fun q hq hqT => ?_⟩
    simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_mul, one_mul] at hqT
    have hb := hT q (by linarith [(le_max_left _ _).trans hqT])
    have h2 := (le_max_right _ _).trans hqT
    refine ⟨(movedCoordinate_mem_strip hq hb).1, (fst_movedCoordinate_edge · hb),
      (hcor 0 _ (hmem q hq ?_) ?_).trans
      (congrArg (P 0) (vertexCoordinate_stripPoint hq hb))⟩
    · linarith [neg_le_abs q.2, le_max_right |M| h]
    · have := (hM q hq.1).1 (by linarith [le_abs_self M, le_max_left |M| h])
      rw [trianglePoint, ← Orientation.stripPoint_eq_stripMap] at this
      simpa [rectangleCorner] using this
  · obtain ⟨T, hT⟩ : ∃ T : ℝ, ∀ t ≥ T, |2 * σ 3 h| * Real.exp (-(π * t)) ≤ 1 := by
      obtain ⟨T, -, hT⟩ := exists_norm_mul_inv_halfPlanePoint_le (2 * σ 3 h)
      refine ⟨T, fun t ht => ?_⟩
      have := hT (0, -t) (neg_le_neg ht)
      rw [norm_mul, norm_inv, FarFloer.ContactIndependence.norm_halfPlanePoint, ← Real.exp_neg,
        norm_real, Real.norm_eq_abs] at this
      simp only [mul_neg, neg_neg] at this
      linarith
    refine ⟨P 3, fun q => deepAbscissa (1 - 2 * σ 3 h) q.1 (Real.exp (-(π * q.2))),
      max T (max |M| h + 1), hP 3, endLimit_deepAbscissa _, fun q hq hqT => ?_⟩
    simp only [Units.val_one, Int.cast_one, one_mul] at hqT
    have hb := hT q.2 ((le_max_left _ _).trans hqT)
    have h2 := (le_max_right _ _).trans hqT
    have hb' : |1 - 2 * σ 3 h - 1| * Real.exp (-(π * q.2)) ≤ 1 := by
      rwa [sub_sub_cancel_left, abs_neg]
    refine ⟨deepAbscissa_mem hq.1 (Real.exp_pos _).le hb', (deepAbscissa_edge · (by
      rwa [abs_of_pos (Real.exp_pos _)])), (hcor 3 _ (hmem q hq ?_) ?_).trans (congrArg (P 3) ?_)⟩
    · linarith [le_abs_self q.2, le_max_right |M| h]
    · have := (hM q hq.1).2 (by linarith [le_abs_self M, le_max_left |M| h])
      rw [trianglePoint, ← Orientation.stripPoint_eq_stripMap] at this
      simpa [rectangleCorner] using this
    · have := (movedCoordinate_trianglePoint_ends (τ := σ 3 h) hq.1).2 hb
      rw [trianglePoint, ← Orientation.stripPoint_eq_stripMap] at this
      exact this
  · obtain ⟨k, hk, hkc⟩ : ∃ k : Fin 4, rectangleCorner h k = (heightPoint c : ℂ) ∧
        ∀ z, movedAbscissa σ h k z = vertexCoordinate (σ k h) (I * stripShift (-c) z) := by
      rcases hc with rfl | rfl
      · exact ⟨1, coe_heightPoint_zero.symm, fun z => by simp [movedAbscissa, stripShift_zero]⟩
      · exact ⟨2, rfl, fun z => rfl⟩
    obtain ⟨T, hT0, hT⟩ := exists_norm_mul_inv_halfPlanePoint_le (σ k h)
    obtain ⟨N, hN⟩ := exists_vertexPoint_mem hh hc
    obtain ⟨η, hη, hcont⟩ := Metric.continuousWithinAt_iff.1 (contDiffOn_trianglePoint.continuousOn
      ((0 : ℝ), c) ⟨⟨le_rfl, zero_le_one⟩, mem_univ _⟩) ε hε
    obtain ⟨R, hR⟩ := FarFloer.ContactIndependence.exists_forall_norm_cornerPoint_lt hη
    refine ⟨P k, fun q => (movedCoordinate (σ k h) q).1, max T (max R (N + 1)), hP k,
      endLimit_fst_movedCoordinate _, fun q hq hqT => ?_⟩
    simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_mul, one_mul,
      max_le_iff] at hqT
    have hb := hT q (by linarith)
    have hm := movedCoordinate_mem_strip hq hb
    obtain ⟨h0, hv⟩ := hN q ⟨hq, show N < _ by simp; linarith⟩
    have hchart : vertexChart c (σ k h) (equivRealProdCLM.symm (movedCoordinate (σ k h) q)) =
        stripPoint (Published5.vertexPoint c q) := by
      rw [vertexChart_movedCoordinate c hq h0 hb, Orientation.stripPoint_eq_stripMap]
      simp [equivRealProdCLM_symm_apply, puncturePoint, Published5.vertexPoint, Punctured.moveTime]
    refine ⟨hm.1, (fst_movedCoordinate_edge · hb),
      (hcor k _ (mk_stripPoint_mem_rectangleDomain hh hv) ?_).trans
      (congrArg (P k) ?_)⟩
    · have := hcont hv.1 (by
        rw [dist_eq_norm]
        simpa [Published5.vertexPoint] using hR q (by linarith))
      rw [dist_eq_norm, trianglePoint, ← Orientation.stripPoint_eq_stripMap] at this
      simpa [hk, heightPoint, trianglePoint] using this
    · rw [hkc, ← hchart, vertexCoordinate_vertexChart _ _ (by
        simpa [equivRealProdCLM_symm_apply] using hm.1)]
      simp [equivRealProdCLM_symm_apply]

end Links5

end
