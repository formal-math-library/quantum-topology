/-
Convergence of holomorphic rectangles of families with moved coordinates.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.Rotation.RotatedSections
import Canon.Lemmas.FloerAnalysis.TRI.RectangleMovedEnds
import Canon.Lemmas.FloerAnalysis.TRI.RectangleSetting
import Canon.Lemmas.Links5.Proofs.PuncturedStrip.MovedCoordinate

/-!
# Rectangles of families with moved coordinates converge

Near a vertex such a family is a path in a coordinate moved by a translation of the half plane.
There holomorphic rectangles converge exponentially with all derivatives.  The translation decays
with all derivatives in the coordinate of the strip, so they do so in the coordinates that are not
moved.

## Main results

* `Links5.convergesExponentially_of_endTranslate`: from the moved coordinate to the other.
* `Links5.convergesExponentially_of_chart`: convergence in a chart where the family is a path.
* `Links5.rectangle_moved_converges`: convergence at the four vertices.
-/

open Complex Set HeegaardFloer Metric
open FloerAnalysis hiding triangleStrip
open FloerAnalysis.Transverse (endMap_apply)
open FarFloer.Signs (re_im_log_one_add)
open FloerTheory.RectangleSigns
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace Links5

/-- The change of variable at an end is the moved coordinate. -/
theorem endTranslate_eq_movedCoordinate {δ : ℝ} {q : ℝ × ℝ}
    (h : ‖δ * (FarFloer.ContactIndependence.halfPlanePoint q)⁻¹‖ ≤ 1 / 2) :
    endTranslate δ (q.1 + q.2 * I) = (movedCoordinate δ q).1 + (movedCoordinate δ q).2 * I := by
  have h0 := (re_im_log_one_add h).1
  have he : (FarFloer.ContactIndependence.halfPlanePoint q)⁻¹ =
      cexp (-(π * I * (q.1 + q.2 * I))) := by
    rw [FarFloer.ContactIndependence.halfPlanePoint, ← Complex.exp_neg]
    ring_nf
  have hlog : log (2 + ((2 * δ + 1 - 1 : ℝ) : ℂ) * cexp (-(π * I * (q.1 + q.2 * I)))) =
      (Real.log 2 : ℝ) + log (1 + δ * (FarFloer.ContactIndependence.halfPlanePoint q)⁻¹) := by
    rw [← log_ofReal_mul two_pos h0, he]
    congr 1
    push_cast
    ring
  have hm : ((movedCoordinate δ q).1 : ℂ) + (movedCoordinate δ q).2 * I =
      equivRealProdCLM.symm (movedCoordinate δ q) := (equivRealProdCLM_symm_apply _).symm
  rw [hm, movedCoordinate, map_add, ContinuousLinearEquiv.symm_apply_apply,
    equivRealProdCLM_symm_apply, endTranslate, cornerShift, hlog]
  have hI : (π : ℂ) * I ≠ 0 := mul_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero) I_ne_zero
  push_cast
  field_simp
  linear_combination (Real.log 2 : ℂ) * I_sq

section End

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]

/-- A map that converges exponentially at the lower end in the moved coordinate does so in the
coordinate that is not moved. -/
theorem convergesExponentially_of_endTranslate {f g : ℝ × ℝ → X} {z : X} {δ T : ℝ}
    (h : ConvergesExponentially 𝓘(ℝ, E) (fun p => f (p.1, -p.2)) z)
    (hg : ∀ w : ℂ, w.re ∈ Icc (0 : ℝ) 1 → w.im ≤ -T →
      g (w.re, w.im) = f ((endTranslate δ w).re, (endTranslate δ w).im)) :
    ConvergesExponentially 𝓘(ℝ, E) (fun p => g (p.1, -p.2)) z := by
  obtain ⟨R, -, hR⟩ := exists_norm_mul_inv_halfPlanePoint_le δ
  have hdeep : ∀ {q : ℝ × ℝ}, max R T ≤ (((-1 : ℤˣ) : ℤ) : ℝ) * q.2 → q.2 ≤ -R ∧ q.2 ≤ -T := by
    intro q hq
    simp only [max_le_iff, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one] at hq
    constructor <;> linarith [hq.1, hq.2]
  have := convergesExponentially_comp_near (f := f) (g := g) (η := 1) (σ := -1) (T := max R T)
    (Φ := movedCoordinate δ) (v := 0) (by simpa [endMap_apply] using h)
    (endLimit_movedCoordinate_sub δ) (fun s hs => by simpa using hs)
    (fun q hq ht => ⟨by simp, movedCoordinate_mem_strip hq (hR q (hdeep ht).1)⟩)
    fun q hq ht => by
      simpa [endTranslate_eq_movedCoordinate (hR q (hdeep ht).1)] using
        hg (q.1 + q.2 * I) (by simpa using hq.1) (by simpa using (hdeep ht).2)
  simpa [endMap_apply] using this

end End

/-- The moved chart at an outer vertex is the chart of a middle vertex turned by a right angle. -/
theorem discChart_endTranslate_neg (r : ℂ) {s : ℝ} {w : ℂ} (hw : IsEndDeep (-s) w) :
    discChart r (endTranslate (-s) w) = r * (I * vertexChart 0 s w) := by
  rw [vertexChart, stripShift_zero, discChart, stripMap, cexp_endTranslate hw, ofReal_neg,
    ← sub_eq_add_neg]
  ring

/-- Deep at an outer vertex the moved chart stays in the rectangle and has the moved abscissa. -/
theorem exists_outer_time {h : ℝ} (hh : 0 < h) (s : ℝ) :
    ∃ T : ℝ, (∀ w : ℂ, w.im < -T → IsEndDeep (-s) w ∧ w.im < -(h + 1)) ∧
      ∀ r : ℂ, r = 1 ∨ r = -1 → ∀ w : ℂ, w.re ∈ Icc (0 : ℝ) 1 → w.im < -T →
        (h, discChart r (endTranslate (-s) w)) ∈ rectangleDomain ∧
          vertexCoordinate s (r * discChart r (endTranslate (-s) w)) = w.re := by
  obtain ⟨T, hT, hdeep⟩ := exists_endTranslate_time s
  have key : ∀ w : ℂ, w.im < -(T + h + 1) → IsEndDeep (-s) w ∧ w.im < -(h + 1) := fun w hw =>
    ⟨(hdeep w (by linarith)).2, by linarith⟩
  refine ⟨T + h + 1, key, fun r hr w hre him => ?_⟩
  obtain ⟨hd, hl⟩ := key w him
  obtain ⟨h3, h4⟩ := endTranslate_mem hre hd
  refine ⟨?_, ?_⟩
  · rcases hr with rfl | rfl
    · have := discChart_mem_rectangleDomain hh
        (p := ((endTranslate (-s) w).re, (endTranslate (-s) w).im)) ⟨h3, mem_univ _⟩
        fun _ => ⟨by intro e; linarith, by intro e; linarith⟩
      simpa [re_add_im] using this
    · have := discChart_mem_rectangleDomain hh
        (p := (1 - (endTranslate (-s) w).re, -(endTranslate (-s) w).im))
        ⟨⟨by linarith [h3.2], by linarith [h3.1]⟩, mem_univ _⟩
        fun _ => ⟨by intro e; linarith, by intro e; linarith⟩
      rw [discChart_neg_one]
      convert this using 3
      exact Complex.ext (by simp) (by simp)
  · have hr2 : r * r = 1 := by rcases hr with rfl | rfl <;> norm_num
    have := vertexCoordinate_vertexChart 0 s hre
    rw [neg_zero, stripShift_zero] at this
    rw [discChart_endTranslate_neg r hd, ← mul_assoc, hr2, one_mul, this]

section Diagram

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D)
  {P : Fin 4 → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {σ : Fin 4 → ℝ → ℝ} {J : RectangleFields D.Surface D.d} {h : ℝ}

/-- **A vertex in a chart.**  In a chart `κ` of the disc at a vertex in which the family is a path,
a holomorphic rectangle converges exponentially with all derivatives. -/
theorem convergesExponentially_of_chart (hh : 0 < h)
    (hJ : IsMovedRectangleFamily Δ.nearDiagonal Δ.metric P σ J) {a b : Fin N} (hab : a ≠ b)
    {m : Fin 4} {κ : ℂ → ℂ}
    {L : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hL : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric L) {τ : ℝ}
    {f : ℂ → SymmetricProductSpace D.Surface D.d} (hf : ContinuousOn f (closedBall 0 1))
    (hw : f (rectangleCorner h m) ∈ torus (range ∘ D.curve a) ∩ torus (range ∘ D.curve b))
    (hsol : IsStripSolution (torus (range ∘ D.curve b)) (torus (range ∘ D.curve a))
      (fun p => J (h, κ (p.1 + p.2 * I))) (endDomain τ) fun p => f (κ (p.1 + p.2 * I)))
    (hκ : ∀ w : ℂ, w.re ∈ Icc (0 : ℝ) 1 → w.im < -τ →
      (h, κ w) ∈ rectangleDomain ∧ P m (movedAbscissa σ h m (κ w)) = L w.re)
    (hlim : ∀ ε > 0, ∃ R : ℝ, ∀ w : ℂ, w.re ∈ Icc (0 : ℝ) 1 → w.im < -R →
      dist (κ w) (rectangleCorner h m) < ε) :
    ConvergesExponentially 𝓘(ℝ, Fin D.d → ℂ) (fun p => f (κ (p.1 + (-p.2 : ℝ) * I)))
      (f (rectangleCorner h m)) := by
  obtain ⟨ε, hε, hcor⟩ := hJ.corners h h hh
  obtain ⟨R, hR⟩ := hlim ε hε
  obtain ⟨G, form, k, hGa, hGb, hself, hfa, hfb, hk, htame⟩ :=
    TorusChart.exists_straightening_generator (Δ.pairData a b hab).toNearlySymmetricData hL
      ⟨_, hw⟩
  have := hsol.convergesExponentially_end (τ := -1) (by norm_num) (R₀ := max R τ + 1)
    (fun p hp => show (-1) * p.2 < -τ by
      linarith [show max R τ + 1 ≤ p.2 from hp.2, le_max_right R τ]) hL.1
    (fun p hp => ?_) (fun U hU => ?_) hGb hGa ?_ (fun a b => ?_) hfb hfa hk htame
  · simpa [neg_one_mul] using this
  · have h2 : max R τ + 1 < p.2 := hp.2
    have hre : ((p.1 : ℂ) + ((-1) * p.2 : ℝ) * I).re = p.1 := by simp
    have him : ((p.1 : ℂ) + ((-1) * p.2 : ℝ) * I).im = -p.2 := by simp
    have hmem : ((p.1 : ℂ) + ((-1) * p.2 : ℝ) * I).re ∈ Icc (0 : ℝ) 1 := by
      rw [hre]
      exact Ioo_subset_Icc_self hp.1
    obtain ⟨hdom, hL'⟩ := hκ _ hmem (by rw [him]; linarith [le_max_right R τ])
    rw [hcor h ⟨le_rfl, le_rfl⟩ m _ hdom (by
      rw [← dist_eq_norm]
      exact hR _ hmem (by rw [him]; linarith [le_max_left R τ])), hL', hre]
  · obtain ⟨η, hη, hsub⟩ := Metric.mem_nhdsWithin_iff.1
      (hf _ (mem_closedBall_zero_iff.2 (norm_rectangleCorner_le h m)) hU)
    obtain ⟨R', hR'⟩ := hlim η hη
    refine ⟨max R' τ + 1, fun p hp => hsub ?_⟩
    have h2 : max R' τ + 1 ≤ p.2 := hp.2
    have hre : ((p.1 : ℂ) + ((-1) * p.2 : ℝ) * I).re ∈ Icc (0 : ℝ) 1 := by simpa using hp.1
    have him : ((p.1 : ℂ) + ((-1) * p.2 : ℝ) * I).im = -p.2 := by simp
    exact ⟨hR' _ hre (by rw [him]; linarith [le_max_left R' τ]),
      (hκ _ hre (by rw [him]; linarith [le_max_right R' τ])).1.2.1⟩
  · rw [Submodule.disjoint_def]
    intro a hre him
    funext m
    exact Complex.ext (TorusChart.coordRe_eq_zero_iff.1 hre m)
      (TorusChart.coordIm_eq_zero_iff.1 him m)
  · have h := hself (a + b)
    simp only [map_add, add_apply, hself a, hself b] at h
    linarith

/-- **The holomorphic rectangles of a family with moved coordinates converge** exponentially at the
four vertices with all derivatives, also in the coordinates that are not moved. -/
theorem rectangle_moved_converges {i j l o : Fin N} (hij : i ≠ j) (hjl : j ≠ l) (hlo : l ≠ o)
    (hio : i ≠ o) {x y z v : SymmetricProductSpace D.Surface D.d}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)} (hh : 0 < h)
    (hP : ∀ m, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (P m))
    (hJ : IsMovedRectangleFamily Δ.nearDiagonal Δ.metric P σ J)
    (hu : BoundaryIn (rectangleBoundary 0 (Real.tanh (π * h)) (torus (range ∘ D.curve i))
      (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l)) (torus (range ∘ D.curve o))
      x y z v) u)
    (hf : IsHolomorphicRectangle (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) (torus (range ∘ D.curve o)) h (fun w => J (h, w))
      (diskExtension u)) :
    ConvergesExponentially 𝓘(ℝ, Fin D.d → ℂ)
        (fun p => cornerForm 1 (diskExtension u) (p.1, -p.2)) x ∧
      ConvergesExponentially 𝓘(ℝ, Fin D.d → ℂ)
        (fun p => vertexForm 0 0 (diskExtension u) (p.1, -p.2)) y ∧
      ConvergesExponentially 𝓘(ℝ, Fin D.d → ℂ)
        (fun p => vertexForm h 0 (diskExtension u) (p.1, -p.2)) z ∧
      ConvergesExponentially 𝓘(ℝ, Fin D.d → ℂ) (cornerForm 1 (diskExtension u)) v := by
  set f := diskExtension u with hfdef
  have hfc : ContinuousOn f (closedBall 0 1) := StripDisc.continuousOn_diskExtension
  have hcoe : ∀ m, (rectangleVertex h m : ℂ) = rectangleCorner h m := fun m => by
    fin_cases m <;> simp [rectangleVertex, endVertex, rectangleCorner, coe_heightPoint_zero]
  have hval : ∀ m, f (rectangleCorner h m) = ![x, y, z, v] m := fun m => by
    rw [← hcoe, hfdef, StripDisc.diskExtension_apply (rectangleVertex h m).2]
    exact apply_rectangleVertex hu m
  have hn : ‖(heightPoint h : ℂ)‖ = 1 ∧ (heightPoint h : ℂ).re ≤ 0 ∧
      (heightPoint h : ℂ).im = Real.tanh (π * h) :=
    ⟨norm_stripMap_of_re_eq_zero (by simp), (re_stripMap_neg_of_re_eq_zero (by simp)).le,
      im_stripMap_mul_I h⟩
  have hu' : ∀ m, f (rectangleCorner h m) ∈ rectangleBoundary 0 (Real.tanh (π * h))
      (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l))
      (torus (range ∘ D.curve o)) x y z v (rectangleVertex h m) := fun m => by
    rw [← hcoe, hfdef, StripDisc.diskExtension_apply (rectangleVertex h m).2]
    refine hu _ ?_
    rw [hcoe]
    fin_cases m <;> simp [rectangleCorner, hn.1]
  have htanh : 0 ≤ Real.tanh (π * h) := by
    simpa using strictMono_tanh.monotone (mul_pos Real.pi_pos hh).le
  -- the outer vertices
  have houter : ∀ {r : ℂ} (_ : r = 1 ∨ r = -1) {a b : Fin N} (_ : a ≠ b) (m : Fin 4)
      (_ : rectangleCorner h m = r * -I)
      (_ : f (rectangleCorner h m) ∈ torus (range ∘ D.curve a) ∩ torus (range ∘ D.curve b))
      {L : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
      (_ : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric L)
      (_ : ∀ w, P m (movedAbscissa σ h m w) = L (vertexCoordinate (σ m h) (r * w)))
      (_ : ∀ τ : ℝ, (∀ w : ℂ, w.im < -τ → IsEndDeep (-σ m h) w ∧ w.im < -(h + 1)) →
        IsStripSolution (torus (range ∘ D.curve b)) (torus (range ∘ D.curve a))
          (fun p => J (h, discChart r (endTranslate (-σ m h) (p.1 + p.2 * I)))) (endDomain τ)
          (endForm r (σ m h) f)),
      ConvergesExponentially 𝓘(ℝ, Fin D.d → ℂ) (fun p => cornerForm r f (p.1, -p.2))
        (f (rectangleCorner h m)) := by
    intro r hr a b hab m hm hmem L hL habs hsol
    obtain ⟨T, hT, hin⟩ := exists_outer_time hh (σ m h)
    have hr1 : ‖r‖ = 1 := by rcases hr with rfl | rfl <;> simp
    have hconv := convergesExponentially_of_chart Δ hh hJ hab hL hfc hmem
      (κ := fun w => discChart r (endTranslate (-σ m h) w)) (hsol T hT) (fun w hre him => by
        obtain ⟨h1, h2⟩ := hin r hr w hre him
        exact ⟨h1, by rw [habs, h2]⟩) fun ε hε => ?_
    · refine convergesExponentially_of_endTranslate (f := endForm r (σ m h) f) (δ := σ m h)
        (T := T + 2) hconv fun w hre him => ?_
      have hd : IsEndDeep (σ m h) w := by
        have := (hT w (by linarith)).1
        rwa [IsEndDeep, show 2 * -σ m h + 1 - 1 = -(2 * σ m h + 1 - 1) by ring, abs_neg] at this
      have := discChart_endTranslate r hd (hT _ (by linarith [(endTranslate_mem hre hd).2])).1
      simp only [cornerForm, endForm, re_add_im, this]
    · obtain ⟨R, hR⟩ := exists_dist_vertexChart_lt |σ m h| hε
      refine ⟨max R T, fun w hre him => ?_⟩
      have := hR 0 (σ m h) (by simp) le_rfl w hre (by linarith [le_max_left R T])
      rw [coe_heightPoint_zero, dist_eq_norm] at this
      rwa [discChart_endTranslate_neg r (hT w (by linarith [le_max_right R T])).1, hm,
        dist_eq_norm, ← mul_sub, norm_mul, hr1, one_mul, sub_neg_eq_add, ← mul_add_one, norm_mul,
        norm_I, one_mul, ← sub_neg_eq_add]
  -- the middle vertices
  have hmid : ∀ {c : ℝ} (_ : c = 0 ∨ c = h) {a b : Fin N} (_ : a ≠ b) (m : Fin 4)
      (_ : rectangleCorner h m = heightPoint c)
      (_ : f (rectangleCorner h m) ∈ torus (range ∘ D.curve a) ∩ torus (range ∘ D.curve b))
      (_ : ∀ w, movedAbscissa σ h m w = vertexCoordinate (σ m h) (I * stripShift (-c) w))
      (_ : ∀ τ : ℝ, |σ m h| + 2 / (1 - Real.exp (-(π * h))) ≤ Real.exp (π * τ) →
        IsStripSolution (torus (range ∘ D.curve b)) (torus (range ∘ D.curve a))
          (fun p => J (h, vertexChart c (σ m h) (p.1 + p.2 * I))) (endDomain τ)
          (vertexForm c (σ m h) f)),
      ConvergesExponentially 𝓘(ℝ, Fin D.d → ℂ) (fun p => vertexForm c 0 f (p.1, -p.2))
        (f (rectangleCorner h m)) := by
    intro c hc a b hab m hm hmem habs hsol
    obtain ⟨τ, -, hτ⟩ := exists_vertexTime hh |σ m h|
    have hτ' := hτ h le_rfl (σ m h) le_rfl
    have hconv := convergesExponentially_of_chart Δ hh hJ hab (hP m) hfc hmem
      (κ := vertexChart c (σ m h)) (hsol τ hτ') (fun w hre him => ⟨?_, ?_⟩) fun ε hε => ?_
    · obtain ⟨T, -, hT⟩ := exists_endTranslate_time (σ m h)
      refine convergesExponentially_of_endTranslate (f := vertexForm c (σ m h) f) (δ := σ m h)
        (T := T) hconv fun w hre him => ?_
      simp only [vertexForm, re_add_im, vertexChart, cexp_endTranslate (hT w him).1,
        add_sub_cancel_right, ofReal_zero, sub_zero]
    · simpa only [re_add_im] using vertexChart_mem_rectangleDomain hh hc hτ' (p := (w.re, w.im))
        ⟨hre, mem_univ _⟩ him
    · rw [habs, vertexCoordinate_vertexChart c _ hre]
    · obtain ⟨R, hR⟩ := exists_dist_vertexChart_lt (max |c| |σ m h|) hε
      exact ⟨R, fun w hre him => hm ▸ hR c _ (le_max_left _ _) (le_max_right _ _) w hre him⟩
  have hx := houter (Or.inl rfl) hij 0 (by simp [rectangleCorner]) ?_ (hP 0)
    (fun w => by simp [movedAbscissa]) fun τ hτ => hf.isStripSolution_endForm_bottom fun w hw =>
      ⟨(hτ w hw).1, by linarith [(hτ w hw).2]⟩
  have hy := hmid (Or.inl rfl) hjl 1 (by simp [rectangleCorner, coe_heightPoint_zero]) ?_
    (fun w => by simp [movedAbscissa, stripShift_zero]) fun τ hτ =>
      hf.isStripSolution_vertex_first hh hτ
  have hz := hmid (Or.inr rfl) hlo 2 (by simp [rectangleCorner]) ?_
    (fun w => by simp [movedAbscissa]) fun τ hτ => hf.isStripSolution_vertex_second hh hτ
  have hv := houter (Or.inr rfl) hio.symm 3 (by simp [rectangleCorner]) ?_
    (L := fun s => P 3 (1 - s)) ?_ (fun w => by simp [movedAbscissa]) fun τ hτ =>
      hf.isStripSolution_endForm_top hτ
  · rw [hval] at hx hy hz hv
    refine ⟨hx, hy, hz, ?_⟩
    have := convergesExponentially_comp_near (f := cornerForm (-1) f) (g := cornerForm 1 f)
      (η := -1) (σ := 1) (T := 0) (v := ((1 : ℝ), (0 : ℝ))) (Φ := fun p => (1 - p.1, -p.2))
      (by simpa [endMap_apply] using hv) (FloerAnalysis.Orientation.EndLimit.const 0 1)
      (fun s hs => by constructor <;> simp <;> linarith [hs.1, hs.2])
      (fun p hp _ => ⟨by ext <;> simp [sub_eq_neg_add],
        ⟨by linarith [hp.1.2], by linarith [hp.1.1]⟩, trivial⟩)
      fun p _ _ => by
        simp only [cornerForm, discChart_neg_one]
        congr 2
        push_cast
        ring
    simpa [endMap_apply] using this
  · exact ⟨(hu' 3).2.2.2.2.2.2.2 (by simp [hcoe, rectangleCorner])
      (by simpa [hcoe, rectangleCorner] using (Real.tanh_lt_one (π * h)).le),
      (hu' 3).2.2.2.2.1 (by simp [hcoe, rectangleCorner])⟩
  · exact isNearlySymmetricPathFor_turnedPaths hP 2
  · exact ⟨(hu' 2).2.2.2.2.2.2.1 (by simp [hcoe, rectangleCorner, hn])
      (by simp [hcoe, rectangleCorner, hn, htanh]) (by simp [hcoe, rectangleCorner, hn]),
      (hu' 2).2.2.2.2.2.2.2 (by simp [hcoe, rectangleCorner, hn])
      (by simp [hcoe, rectangleCorner, hn])⟩
  · exact ⟨(hu' 1).2.2.2.2.2.1 (by simp [hcoe, rectangleCorner]) (by simp [hcoe, rectangleCorner]),
      (hu' 1).2.2.2.2.2.2.1 (by simp [hcoe, rectangleCorner]) (by simp [hcoe, rectangleCorner])
      (by simp [hcoe, rectangleCorner, htanh])⟩
  · exact ⟨(hu' 0).2.2.2.2.1 (by simp [hcoe, rectangleCorner]),
      (hu' 0).2.2.2.2.2.1 (by simp [hcoe, rectangleCorner]) (by simp [hcoe, rectangleCorner])⟩

end Diagram

end Links5

end
