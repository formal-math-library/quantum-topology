/-
A closed curve of the half-plane with one crossing, with either strand on top.
-/
import Canon.Lemmas.Export.Skein.BracketWitness.HalfPlane
import Canon.Lemmas.Knot.StandardCurves
import Canon.Lemmas.Skein.HalfPlaneEmptyLink
import Canon.Lemmas.Skein.Kink.Mirror
import Canon.Lemmas.Skein.MarkedClosed
import Canon.Lemmas.Skein.MarkedRetraction
import Canon.Lemmas.MixedLemmas.Skein.LinkDiagram

/-!
# One curve with a crossing, two links

The kink of the thickened half-plane and its mirror image are framed knots with framing parallel to
the half-plane and with the same projection, a closed curve with one crossing.  So a curve with a
crossing does not determine the link over it.

## Main results

* `MixedLemmas.Skein.exists_isDrawnBy`: flat annuli with a regular projection have a diagram.
* `MixedLemmas.Skein.exists_isDrawnBy_kink`: the diagrams of the two kinks have the same curve.
-/

open scoped Manifold ContDiff Topology
open Set _root_.Skein _root_.Skein.Fibred _root_.Skein.Kink
open _root_.Skein.HalfPlaneBand hiding halfPlaneOrientation

noncomputable section

namespace MixedLemmas.Skein

/-- A link made of flat annuli whose centre lines have a regular projection has a diagram, whose
curves are the projected centre lines. -/
theorem exists_isDrawnBy {F : Type*} [TopologicalSpace F] [T2Space F]
    [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F]
    {o : Manifold.Orientation (𝓡∂ 2) F} {n : ℕ} {c : Fin n → ℝ × ℝ → F × ℝ}
    (hc : IsBandFamily ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) c) (hf : ∀ i, IsFlatBand (𝓡∂ 2) (c i))
    (hr : IsRegularOver (thickenedOrientation o) Prod.fst (fun i t => c i (t, 0)) univ)
    {L : MarkedLink (𝓡∂ 2) (∅ : Set F)} (hL : L.1 = bandSet c) :
    ∃ D : SurfaceDiagram (∅ : Set F),
      D.carrier = {y | ∃ i t, (c i (t, 0)).1 = y} ∧ IsDrawnBy o L D := by
  have hp := isSmoothlyFibred_of_isSectioned (isFibred_fst (I := 𝓡∂ 2) (by simp) o) isSectioned_fst
  have hcs := isCoreSystem_of_isBandFamily hc
  obtain ⟨D, hD⟩ := exists_isShadowDiagram hp hcs hr
  refine ⟨D, hD.1, isDrawnBy_iff_isLinkDiagramOver.2 ⟨n, c, hc, hf, hL, ?_, hcs, ?_, hD.1,
    fun e ψ h => hD.2 e ψ (isVerticalChart_iff.1 h)⟩⟩
  · simpa only [Export.IsVerticallyFibred, IsSmoothlyFibred, IsFibred, isVerticalChart_iff] using hp
  · simpa only [Export.HasRegularShadows, IsRegularOver, isVerticalChart_iff, mem_univ,
      true_implies, implies_true] using hr

/-- The coordinate ball of the thickened half-plane is a fibre chart over the logarithmic chart of
the half-plane. -/
theorem isFibreChart_halfPlaneBall :
    IsFibreChart (thickenedOrientation HalfPlaneBand.halfPlaneOrientation) Prod.fst
      Export.BracketWitness.logChart halfPlaneBall where
  target_eq := Export.BracketWitness.logChart_target
  contMDiff := isOrientedBall_halfPlaneBall.1
  preserves := isOrientedBall_halfPlaneBall.2.1
  injective := injective_halfPlaneBall
  isInteriorPoint p := by
    rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint]
    exact halfPlaneBall_notMem_boundary p
  proj q := by
    refine Subtype.ext ?_
    rw [Export.BracketWitness.logChart_symm_apply]
    simp [halfPlaneBall, halfPlaneChart, pt_val, (Real.exp_pos _).le]
  mem_range x _ hx := by
    have h0 : 0 < x.1.1 0 := hx
    refine ⟨!₂[Real.log (x.1.1 0), x.1.1 1, x.2], Prod.ext (Subtype.ext ?_) rfl⟩
    ext i
    fin_cases i <;> simp [halfPlaneBall, halfPlaneChart, pt_val, Real.exp_log h0, h0.le]

/-! ### The kink seen from above -/

/-- The band of the kink in polar coordinates. -/
theorem cover_kinkBand (q : ℝ × ℝ) :
    cover (kinkBand q) 0 = Real.exp (Real.pi / 96 * (zig (glide q) - q.2 / 2)) *
        Real.cos (Real.pi / 96 * glide q) ∧
      cover (kinkBand q) 1 = Real.exp (Real.pi / 96 * (zig (glide q) - q.2 / 2)) *
        Real.sin (Real.pi / 96 * glide q) := by
  have h0 : kinkBand q 0 - kinkBand q 1 = zig (glide q) - q.2 / 2 := by
    rw [kinkBand_apply_zero, kinkBand_apply_one]
    ring
  have h1 : kinkBand q 0 + kinkBand q 1 = glide q := by
    rw [kinkBand_apply_zero, kinkBand_apply_one]
    ring
  rw [cover_apply_zero, cover_apply_one, h0, h1]
  exact ⟨rfl, rfl⟩

/-- A band over that of the kink is flat. -/
theorem isFlatBand_of_kink {b : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hb : ∀ q, b q 0 = cover (kinkBand q) 0 ∧ b q 1 = cover (kinkBand q) 1) :
    IsFlatBand (𝓡∂ 2) fun q => halfPlaneBall (b q) := by
  intro p hp
  -- the differentials of the angle and of the logarithm of the radius
  have hG := (contDiff_glide.differentiable (by simp) p).hasFDerivAt
  set G := fderiv ℝ glide p
  have hG1 : G (1, 0) = 384 + deriv Real.squareWave (4 * p.1) * p.2 :=
    (hG.comp_hasDerivAt (f := fun t => (t, p.2)) p.1
      ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))).unique (hasDerivAt_glide_fst p.1 p.2)
  obtain ⟨U, hU, hUw⟩ : ∃ U : ℝ × ℝ →L[ℝ] ℝ,
      HasFDerivAt (fun q => zig (glide q) - q.2 / 2) U p ∧
        ∀ w, U w = sgn (glide p) * G w - w.2 / 2 := by
    refine ⟨_, ((hasDerivAt_zig (glide p)).comp_hasFDerivAt p hG).sub
      (hasFDerivAt_snd.mul_const (2⁻¹ : ℝ)), fun w => ?_⟩
    simp [div_eq_inv_mul]
  have hE := (hU.const_mul (Real.pi / 96)).exp
  have hV := hG.const_mul (Real.pi / 96)
  have key := injective_mfderivWithin_pt (T := bandRect) hp
    (HalfPlaneBand.uniqueMDiffOn_bandRect p hp) (hE.mul hV.cos).exp.hasFDerivWithinAt
    (hE.mul hV.sin).hasFDerivWithinAt (fun q _ => (Real.exp_pos _).le) fun w h2 h3 => ?_
  · have e : (fun q => (halfPlaneBall (b q)).1) = _ := funext fun q =>
      (congrArg₂ (fun x y => pt (Real.exp x) y) ((hb q).1.trans (cover_kinkBand q).1)
        ((hb q).2.trans (cover_kinkBand q).2) :)
    exact e ▸ key
  · simp only [smul_apply, add_apply, smul_eq_mul] at h2 h3
    have h2 := (mul_eq_zero.1 h2).resolve_left (Real.exp_pos _).ne'
    have hc := Real.cos_sq_add_sin_sq (Real.pi / 96 * glide p)
    have hr := mul_pos (Real.exp_pos (Real.pi / 96 * (zig (glide p) - p.2 / 2)))
      (div_pos Real.pi_pos (by norm_num : (0 : ℝ) < 96))
    set E := Real.exp (Real.pi / 96 * (zig (glide p) - p.2 / 2))
    set C := Real.cos (Real.pi / 96 * glide p)
    set S := Real.sin (Real.pi / 96 * glide p)
    have h4 : G w = 0 := (mul_eq_zero.1 (by
      linear_combination C * h3 - S * h2 - E * (Real.pi / 96) * G w * hc :
        E * (Real.pi / 96) * G w = 0)).resolve_left hr.ne'
    have h5 : U w = 0 := (mul_eq_zero.1 (by
      linear_combination C * h2 + S * h3 - E * (Real.pi / 96) * U w * hc :
        E * (Real.pi / 96) * U w = 0)).resolve_left hr.ne'
    have h6 : w.2 = 0 := by
      rw [hUw, h4] at h5
      linarith
    rw [clm_apply_eq, h6, hG1, zero_mul, add_zero] at h4
    exact Prod.ext ((mul_eq_zero.1 h4).resolve_right (glide_deriv_pos _ (abs_le.2 hp.2)).ne') h6

/-- The centre lines of bands over that of the kink have a regular projection. -/
theorem isRegularOver_of_kink {b : Fin 1 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hb : ∀ i q, b i q 0 = cover (kinkBand q) 0 ∧ b i q 1 = cover (kinkBand q) 1)
    (hc : IsCoreSystem ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) fun i t => halfPlaneBall (b i (t, 0))) :
    IsRegularOver (thickenedOrientation HalfPlaneBand.halfPlaneOrientation) Prod.fst
      (fun i t => halfPlaneBall (b i (t, 0))) univ := by
  have hglide : ∀ t : ℝ, glide (t, 0) = 384 * t := fun t => by simp [glide]
  have hψ := isFibreChart_halfPlaneBall
  -- two points with the same projection
  have heq : ∀ {i j s s'}, (halfPlaneBall (b i (s, 0))).1 = (halfPlaneBall (b j (s', 0))).1 →
      ∃ k : ℤ, 384 * s = 384 * s' + 192 * k ∧ zig (384 * s) = zig (384 * s') := by
    intro i j s s' h
    have h0 : (!₂[b i (s, 0) 0, b i (s, 0) 1] : EuclideanSpace ℝ (Fin 2)) =
        !₂[b j (s', 0) 0, b j (s', 0) 1] := injective_halfPlaneChart h
    have h1 : cover !₂[kinkBand (s, 0) 0, kinkBand (s, 0) 1, 0] =
        cover !₂[kinkBand (s', 0) 0, kinkBand (s', 0) 1, 0] := by
      have h2 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 0) h0
      have h3 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 1) h0
      ext l
      fin_cases l
      · simpa [hb, cover] using h2
      · simpa [hb, cover] using h3
      · simp [cover]
    obtain ⟨k, h2, h3, -⟩ := (mem_lattice_iff _).1 ((cover_eq_iff _ _).1 h1)
    simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, kinkBand_apply_zero,
      kinkBand_apply_one, hglide] at h2 h3
    exact ⟨k, by linarith, by linarith⟩
  have hsame : ∀ {s s' : ℝ} {k : ℤ}, 384 * s = 384 * s' + 192 * k → Even k →
      ∃ m : ℤ, s' = s + m := by
    rintro s s' k h ⟨m, rfl⟩
    refine ⟨-m, ?_⟩
    push_cast at h ⊢
    linarith
  -- the velocity
  have hd : ∀ i t, HasDerivAt
      (fun t => Export.BracketWitness.logChart (halfPlaneBall (b i (t, 0))).1)
      ((Real.exp (Real.pi / 96 * zig (384 * t)) * (4 * Real.pi)) •
        !₂[sgn (384 * t) * Real.cos (Real.pi / 96 * (384 * t)) -
            Real.sin (Real.pi / 96 * (384 * t)),
          sgn (384 * t) * Real.sin (Real.pi / 96 * (384 * t)) +
            Real.cos (Real.pi / 96 * (384 * t))]) t := by
    intro i t
    have e : (fun t => Export.BracketWitness.logChart (halfPlaneBall (b i (t, 0))).1) =
        fun t => Reidemeister.shadowL (b i (t, 0)) := funext fun t => hψ.chart_proj _
    have h1 : HasDerivAt (fun t : ℝ => 384 * t) 384 t := by
      simpa using (hasDerivAt_id t).const_mul (384 : ℝ)
    have hE := (((hasDerivAt_zig (384 * t)).comp t h1).const_mul (Real.pi / 96)).exp
    have hθ := h1.const_mul (Real.pi / 96)
    rw [e, Knot.hasDerivAt_euclidean_iff]
    intro l
    fin_cases l
    · refine ((hE.mul hθ.cos).congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun s => ?_)
      · simp only [Function.comp_apply, PiLp.smul_apply, smul_eq_mul, Fin.zero_eta,
          Matrix.cons_val_zero]
        ring
      · simpa [hglide] using (hb i (s, 0)).1.trans (cover_kinkBand (s, 0)).1
    · refine ((hE.mul hθ.sin).congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun s => ?_)
      · simp only [Function.comp_apply, PiLp.smul_apply, smul_eq_mul, Fin.mk_one,
          Matrix.cons_val_one, Matrix.cons_val_zero]
        ring
      · simpa [hglide] using (hb i (s, 0)).2.trans (cover_kinkBand (s, 0)).2
  refine isRegularOver_of_exists_isFibreChart hc (fun i s _ => ⟨_, _, hψ, hψ.proj_mem_source _, ?_⟩)
    (fun i j s s' _ h hne => ⟨_, _, hψ, hψ.proj_mem_source _, ?_⟩)
    fun i j l s s' s'' _ h h' => ?_
  · rw [(hd i s).deriv]
    intro h0
    have h1 := (smul_eq_zero.1 h0).resolve_left (by positivity)
    have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h1
    have h3 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.zero_apply] at h2 h3
    have h4 := Real.cos_sq_add_sin_sq (Real.pi / 96 * (384 * s))
    have : (0 : ℝ) = 1 := by
      linear_combination h4 - Real.cos (Real.pi / 96 * (384 * s)) * h3 +
        Real.sin (Real.pi / 96 * (384 * s)) * h2
    exact zero_ne_one this
  · rw [(hd i s).deriv, (hd j s').deriv]
    obtain ⟨k, hk, hz⟩ := heq h
    have hodd : Odd k := Int.not_even_iff_odd.1 fun h1 => hne ⟨Subsingleton.elim _ _, hsame hk h1⟩
    have h0 : zig (384 * s') = 0 := by
      have h1 := zig_add_int (384 * s') k
      rw [← hk, hz, hodd.neg_one_zpow] at h1
      linarith
    obtain ⟨m, -, -, hm⟩ := exists_int_of_abs_zig_lt (v := 384 * s') (by rw [h0]; norm_num)
    have hσ : sgn (384 * s) = -sgn (384 * s') := by
      rw [hk, sgn_add_int, hodd.neg_one_zpow, neg_one_mul]
    have hσ0 : sgn (384 * s') ≠ 0 := by
      rw [hm]
      exact zpow_ne_zero _ (by norm_num)
    have hθ : Real.pi / 96 * (384 * s) = Real.pi / 96 * (384 * s') + k * (2 * Real.pi) := by
      rw [hk]
      ring
    rw [hz, hσ, hθ, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]
    have hr : 0 < Real.exp (Real.pi / 96 * zig (384 * s')) * (4 * Real.pi) := by positivity
    have hc := Real.cos_sq_add_sin_sq (Real.pi / 96 * (384 * s'))
    set r := Real.exp (Real.pi / 96 * zig (384 * s')) * (4 * Real.pi)
    set σ := sgn (384 * s')
    set C := Real.cos (Real.pi / 96 * (384 * s'))
    set S := Real.sin (Real.pi / 96 * (384 * s'))
    refine LinearIndependent.pair_iff.2 fun x y h1 => ?_
    have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h1
    have h3 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h1
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, PiLp.zero_apply] at h2 h3
    have h4 : r * σ * (y - x) = 0 := by
      linear_combination C * h2 + S * h3 - r * σ * (y - x) * hc
    have h5 : r * (x + y) = 0 := by
      linear_combination C * h3 - S * h2 - r * (x + y) * hc
    have h6 := (mul_eq_zero.1 h4).resolve_left (mul_ne_zero hr.ne' hσ0)
    have h7 := (mul_eq_zero.1 h5).resolve_left hr.ne'
    constructor <;> linarith
  · obtain ⟨k, hk, -⟩ := heq h
    obtain ⟨k', hk', -⟩ := heq h'
    rcases Int.even_or_odd k with h1 | h1
    · exact Or.inl ⟨Subsingleton.elim _ _, hsame hk h1⟩
    rcases Int.even_or_odd k' with h2 | h2
    · exact Or.inr (Or.inl ⟨Subsingleton.elim _ _, hsame hk' h2⟩)
    · exact Or.inr (Or.inr ⟨Subsingleton.elim _ _, hsame (k := k + k')
        (by push_cast; linarith) (h1.add_odd h2)⟩)

/-- **One curve, two links.**  On the half-plane there are two diagrams with the same closed curve,
which has one crossing, and links that they represent with different skein classes: the kink with
either strand on top. -/
theorem exists_isDrawnBy_kink :
    ∃ (D D' : SurfaceDiagram (∅ : Set (EuclideanHalfSpace 2)))
      (L L' : MarkedLink (𝓡∂ 2) (∅ : Set (EuclideanHalfSpace 2))) (A : ℚˣ),
        D.carrier = D'.carrier ∧ IsDrawnBy HalfPlaneBand.halfPlaneOrientation L D ∧
        IsDrawnBy HalfPlaneBand.halfPlaneOrientation L' D' ∧
        MarkedSkeinModule.mk HalfPlaneBand.halfPlaneOrientation ℚ A L ≠
          MarkedSkeinModule.mk HalfPlaneBand.halfPlaneOrientation ℚ A L' := by
  have hT : T2Space (EuclideanHalfSpace 2) := t2Space_euclideanHalfSpace 2
  have hj := isOrientedBall_halfPlaneBall
  have hdraw : ∀ (b : Fin 1 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)),
      (∀ i q, b i q 0 = cover (kinkBand q) 0 ∧ b i q 1 = cover (kinkBand q) 1) →
      IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) b →
      ∀ L : MarkedLink (𝓡∂ 2) (∅ : Set (EuclideanHalfSpace 2)), L.1 = halfPlaneBall '' bandSet b →
        ∃ D : SurfaceDiagram (∅ : Set (EuclideanHalfSpace 2)),
          D.carrier = {y | ∃ t : ℝ, halfPlaneChart !₂[cover (kinkBand (t, 0)) 0,
            cover (kinkBand (t, 0)) 1] = y} ∧ IsDrawnBy HalfPlaneBand.halfPlaneOrientation L D := by
    intro b hb hbf L hL
    have hc := hbf.comp_of_preserves hj.1 injective_halfPlaneBall hj.2.1
    obtain ⟨D, hD, hLD⟩ := exists_isDrawnBy hc (fun i => isFlatBand_of_kink (hb i))
      (isRegularOver_of_kink hb (isCoreSystem_of_isBandFamily hc))
      (hL.trans (bandSet_comp halfPlaneBall b).symm)
    refine ⟨D, hD.trans ?_, hLD⟩
    ext y
    refine ⟨fun ⟨i, t, h⟩ => ⟨t, ?_⟩, fun ⟨t, h⟩ => ⟨0, t, ?_⟩⟩ <;> rw [← h, halfPlaneBall] <;>
      simp only [hb]
  obtain ⟨D, hD, hLD⟩ := hdraw kinkBands (fun _ _ => ⟨rfl, rfl⟩) isBandFamily_kinkBands
    ⟨_, isMarkedLink_image_halfPlaneBall ∅ kink⟩ (congrArg (halfPlaneBall '' ·) coe_kink_eq_bandSet)
  obtain ⟨D', hD', hLD'⟩ := hdraw kinkMirrorBands
    (fun i q => ⟨by simp [kinkMirrorBands, kinkBands, Curl.reflect],
      by simp [kinkMirrorBands, kinkBands, Curl.reflect]⟩) isBandFamily_kinkMirrorBands
    ⟨_, isMarkedLink_image_halfPlaneBall ∅ kinkMirror⟩
    (congrArg (halfPlaneBall '' ·) coe_kinkMirror_eq_bandSet)
  let A : ℚˣ := Units.mk0 2 two_ne_zero
  refine ⟨D, D', _, _, A, hD.trans hD'.symm, hLD, hLD', fun h => ?_⟩
  -- the two brackets differ
  have hK : ∀ K : FramedLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)),
      SkeinModule.mk (Manifold.Orientation.euclidean 3) ℚ A K =
        K.bracket A • SkeinModule.mk (Manifold.Orientation.euclidean 3) ℚ A ∅ :=
    fun K => (SkeinModule.bracketEquiv A).injective (by
      rw [map_smul, SkeinModule.bracketEquiv_mk, SkeinModule.bracketEquiv_mk,
        FramedLink.bracket_empty, smul_eq_mul, mul_one])
  have h := (mk_image_halfPlaneBall ℚ A (hK kink) ⟨_, isMarkedLink_image_halfPlaneBall ∅ kink⟩
    rfl).symm.trans (h.trans (mk_image_halfPlaneBall ℚ A (hK kinkMirror) _ rfl))
  rw [bracket_kink, bracket_kinkMirror] at h
  obtain ⟨β, hβ⟩ := exists_functional_mk_empty ℚ A
  obtain ⟨ρ, hρ, -⟩ :=
    MarkedSkeinModule.exists_retraction HalfPlaneBand.halfPlaneOrientation ℚ A ∅
  have h1 : β (ρ 1) = 1 := by
    rw [MarkedSkeinModule.one_eq_mk, hρ (MarkedLink.empty (𝓡∂ 2) ∅) ∅ rfl]
    exact hβ
  have h2 := congrArg (fun x => β (ρ x)) h
  simp only [map_smul, h1, smul_eq_mul, mul_one] at h2
  norm_num [A] at h2

end MixedLemmas.Skein
