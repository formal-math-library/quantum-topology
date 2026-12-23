import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.SphereBalls
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Cut.Children
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Cut.ConnectedCut
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.CutEuler.CollarExistence
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Start.SurfaceSheet

/-!
# The first piece

For small widths the exterior of a knot cut along the sheet of a Seifert surface is one piece with
connected edge and with one suture, a longitude of the tube at one angle and radius, which is the
one suture to be filled.

## Main results

* `Canon.Sutured.IsSurfaceExterior.eventually_exists_firstPiece`
-/

noncomputable section

open Set Metric Function Filter Topology
open scoped Manifold ContDiff

namespace Canon.Sutured

/-- Where both equations of the rounded cut hold on the unit circle, the width and the value are
given by the height. -/
private theorem normSq_sub_one_eq {u : ℂ} (hu : ‖u‖ = 1) {h ε : ℝ} (hε : 0 < ε)
    (hH : Complex.normSq (u - 1) * h = ε) (hS : Complex.normSq (u - 1) * 2 = h * u.im) :
    0 < h ∧ ε * (16 + h ^ 2) = 4 * h ^ 3 ∧ u.re * (16 + h ^ 2) = 16 - h ^ 2 ∧
      u.im * (16 + h ^ 2) = 8 * h := by
  set G := Complex.normSq (u - 1) with hG
  have hn : u.re * u.re + u.im * u.im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hu, one_pow]
  have hGre : G = 2 - 2 * u.re := by
    rw [hG, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im]
    linear_combination hn
  have hGpos : 0 < G := (Complex.normSq_nonneg _).lt_of_ne' fun h0 => by
    rw [← hG] at h0
    rw [h0, zero_mul] at hH
    exact hε.ne hH
  have hh : 0 < h := by nlinarith
  have hquad : G * (G * (16 + h ^ 2)) = G * (4 * h ^ 2) := by
    linear_combination (4 * G * 2 + 4 * (h * u.im)) * hS + 4 * h ^ 2 * hn +
      (h ^ 2 * (G + 2 * u.re - 2) - 4 * h ^ 2 * u.re) * hGre
  have hG' := mul_left_cancel₀ hGpos.ne' hquad
  have hGv : G * (16 + h ^ 2) = 4 * h ^ 2 := hG'
  refine ⟨hh, by rw [← hH]; linear_combination h * hGv, ?_, ?_⟩
  · linear_combination -(1 / 2) * hGv + (1 / 2) * (16 + h ^ 2) * hGre
  · exact mul_left_cancel₀ hh.ne' (by linear_combination 2 * hGv - (16 + h ^ 2) * hS)

/-- The exterior of a knot cut along the sheet of a Seifert surface is, for each small width, a
piece with connected edge and one suture, a parallel of the knot. -/
theorem IsSurfaceExterior.eventually_exists_firstPiece {K : Knot} {F : SeifertSurface K.1}
    {τ : Circle × ℂ → EuclideanSpace ℝ (Fin 3)} {E : Piece SphereThree} {φ : SphereThree → ℂ}
    (hX : IsSurfaceExterior F τ E φ) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ P₀ : Piece SphereThree,
      E.IsAdmissibleWidth φ ε ∧ P₀.height = E.cutHeight φ ε ∧
      (∀ x ∈ P₀.edge, (0 < P₀.sign x ↔ 0 < E.cutSign φ x) ∧
        (P₀.sign x = 0 ↔ E.cutSign φ x = 0)) ∧
      P₀.filled = P₀.sutures ∧
      (∃ w₀ : ℂ, 1 < ‖w₀‖ ∧ ‖w₀‖ < 2 ∧
        P₀.sutures = range fun z => toSphereThree (τ (z, w₀))) ∧
      IsConnected P₀.edge ∧ Chartwise.SpheresBoundBalls {x | 0 < P₀.height x} := by
  set f : Circle × ℂ → SphereThree := toSphereThree ∘ τ
  have hφ := hX.isSheet
  have hm := hX.meetsEdge
  have hE := hX.isConnected_edge
  have hM := hX.isPreconnected_compl_sheet
  have hside := hX.side_eq
  have hheight : ∀ z, ∀ w : ℂ, 1 / 2 < ‖w‖ → ‖w‖ < 2 → E.height (f (z, w)) = ‖w‖ ^ 2 - 1 :=
    fun z w _ => hX.height_tube z w
  have hangle : ∀ z, ∀ w : ℂ, 1 / 2 < ‖w‖ → ‖w‖ < 2 → φ (f (z, w)) = w / (‖w‖ : ℂ) :=
    hX.angle_tube
  have hsign : E.sign = fun _ => 2 := funext hX.sign_eq
  have hlow : ∀ x ∈ E.side, E.height x < 1 → ∃ z w, ‖w‖ < 2 ∧ f (z, w) = x := fun x _ hx => by
    obtain ⟨⟨z, w⟩, ⟨-, hw⟩, rfl⟩ :=
      not_not.1 fun h => hx.not_ge (hX.one_le_height x h)
    exact ⟨z, w, mem_ball_zero_iff.1 hw, rfl⟩
  have hMc : IsConnected ({x | 0 < E.height x} \ E.sheet φ) := by
    set w : ℂ := ⟨0, 3 / 2⟩
    have hw : ‖w‖ = 3 / 2 := by
      rw [show w = (3 / 2 : ℝ) * Complex.I by apply Complex.ext <;> simp [w]]
      simp
    refine ⟨⟨f (1, w), show 0 < E.height (f (1, w)) from ?_, fun hs => ?_⟩, hM⟩
    · rw [hheight 1 w (by linarith) (by linarith), hw]
      norm_num
    · have h1 : φ (f (1, w)) = 1 := hs.2
      rw [show φ (f (1, w)) = _ from hangle 1 w (by linarith) (by linarith), hw] at h1
      have h2 := congrArg Complex.re h1
      rw [Complex.div_ofReal_re, show w.re = 0 from rfl, zero_div] at h2
      exact zero_ne_one h2
  filter_upwards [hφ.eventually_isConnected_cut hMc,
    Ioo_mem_nhdsGT (show (0 : ℝ) < 4 / 17 by norm_num)] with ε hcon hε
  obtain ⟨hadm, hcon⟩ := hcon
  obtain ⟨x₀, hx₀⟩ := hcon.nonempty
  obtain ⟨Q, hQ, hQs⟩ := hφ.exists_isChildOfWidth hadm hx₀
  have hQside : Q.side = {x | 0 ≤ E.cutHeight φ ε x} := by
    rw [hQs]
    exact (connectedComponentIn_subset _ _).antisymm
      (hcon.isPreconnected.subset_connectedComponentIn hx₀ subset_rfl)
  have hQedge : Q.edge = {x | E.cutHeight φ ε x = 0} := by
    rw [hQ.edge_eq, hQside]
    exact inter_eq_right.2 fun x (hx : E.cutHeight φ ε x = 0) => hx.ge
  obtain ⟨U, hU, hQU, he⟩ := hQ.2.2.1
  let P₀ : Piece SphereThree := {
    height := E.cutHeight φ ε
    sign := Q.sign
    filled := {x | E.cutHeight φ ε x = 0 ∧ Q.sign x = 0}
    isCompactSide := (hadm.2 ε ⟨hadm.1, le_rfl⟩).1
    contMDiff_sign := Q.contMDiff_sign
    transverse := fun y hy hys => by
      have hyQ : y ∈ Q.edge := hQedge.ge hy
      have hev : (fun z => (E.cutHeight φ ε z, Q.sign z)) =ᶠ[𝓝 y]
          fun z => (Q.height z, Q.sign z) := by
        filter_upwards [hU.mem_nhds (hQU (show 0 ≤ Q.height y from hyQ.ge))] with z hz
        rw [he hz]
      rw [hev.mfderiv_eq]
      exact Q.transverse y hyQ hys
    isConnected := hcon
    filled_subset := subset_rfl
    filled_components := fun _ _ => connectedComponentIn_subset _ _ }
  have hiff : ∀ x ∈ P₀.edge, (0 < P₀.sign x ↔ 0 < E.cutSign φ x) ∧
      (P₀.sign x = 0 ↔ E.cutSign φ x = 0) := fun x hx => hQ.2.2.2.1 x (hQedge.ge hx)
  -- the radius and the angle of the suture
  obtain ⟨h₀, hh₀, hψ⟩ : ∃ h₀ ∈ Icc (0 : ℝ) 1, 4 * h₀ ^ 3 / (16 + h₀ ^ 2) = ε :=
    intermediate_value_Icc (f := fun h : ℝ => 4 * h ^ 3 / (16 + h ^ 2)) zero_le_one
      ((by fun_prop : Continuous fun h : ℝ => 4 * h ^ 3).div (by fun_prop)
        fun h => (by positivity : (16 : ℝ) + h ^ 2 ≠ 0)).continuousOn
      ⟨by simpa using hε.1.le, by norm_num; linarith [hε.2]⟩
  have hpos : 0 < h₀ := hh₀.1.lt_of_ne' fun h => by
    rw [h] at hψ
    exact hε.1.ne (by simpa using hψ)
  have hh₁ : h₀ < 1 := hh₀.2.lt_of_ne fun h => by
    rw [h] at hψ
    norm_num at hψ
    linarith [hε.2]
  rw [div_eq_iff (by positivity)] at hψ
  set u₀ : ℂ := ⟨(16 - h₀ ^ 2) / (16 + h₀ ^ 2), 8 * h₀ / (16 + h₀ ^ 2)⟩
  have hu₀ : ‖u₀‖ = 1 := by
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 ?_
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [u₀]
    field_simp
    ring
  set ρ := Real.sqrt (1 + h₀)
  have hρ2 : ρ ^ 2 = 1 + h₀ := Real.sq_sqrt (by linarith)
  have hρ1 : 1 < ρ := by nlinarith [Real.sqrt_nonneg (1 + h₀)]
  have hρ₂ : ρ < 2 := by nlinarith [Real.sqrt_nonneg (1 + h₀)]
  have hw₀ : ‖(ρ : ℂ) * u₀‖ = ρ := by
    rw [norm_mul, hu₀, mul_one, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have hsut : P₀.sutures = range fun z => f (z, (ρ : ℂ) * u₀) := by
    have hcs : ∀ x, E.cutSign φ x = Piece.cutGauge φ x * 2 - E.height x * (φ x).im := fun x => by
      simp [Piece.cutSign, hsign]
    refine Set.ext fun x => ⟨fun hx => ?_, ?_⟩
    · obtain ⟨hxH, hxS⟩ : E.cutHeight φ ε x = 0 ∧ E.cutSign φ x = 0 :=
        ⟨hx.1, (hiff x hx.1).2.1 hx.2⟩
      have hxE := E.cutHeight_nonneg_subset hε.1 hxH.ge
      obtain ⟨hh, heq, hre, him⟩ := normSq_sub_one_eq (hφ.norm_eq_one x hxE.1.le) hε.1
        (sub_eq_zero.1 hxH) (sub_eq_zero.1 ((hcs x).symm.trans hxS))
      have hhx : E.height x = h₀ := by
        rcases lt_trichotomy (E.height x) h₀ with h | h | h
        · nlinarith [mul_pos hh hpos, mul_pos (mul_pos hh hpos) (sub_pos.2 h),
            mul_pos (sub_pos.2 h) (add_pos (mul_pos hh hh) (mul_pos hpos hpos))]
        · exact h
        · nlinarith [mul_pos hh hpos, mul_pos (mul_pos hh hpos) (sub_pos.2 h),
            mul_pos (sub_pos.2 h) (add_pos (mul_pos hh hh) (mul_pos hpos hpos))]
      obtain ⟨z, w, hw, rfl⟩ := hlow x (le_of_lt (show 0 < E.height x from hxE.1)) (hhx ▸ hh₁)
      have hw1 : 1 ≤ ‖w‖ := not_lt.1 fun h =>
        (hside.le (le_of_lt (show 0 < E.height (f (z, w)) from hxE.1) : f (z, w) ∈ E.side))
        ⟨_, ⟨mem_univ z, mem_ball_zero_iff.2 h⟩, rfl⟩
      rw [hangle z w (by linarith) hw] at hre him
      rw [hheight z w (by linarith) hw] at hhx hre him
      rw [hhx] at hre him
      have hn : ‖w‖ = ρ := by nlinarith
      refine ⟨z, congrArg (fun v => f (z, v)) ?_⟩
      have hu : w / (‖w‖ : ℂ) = u₀ := Complex.ext (eq_div_of_mul_eq (by positivity) hre)
        (eq_div_of_mul_eq (by positivity) him)
      rw [← hu, hn, mul_div_cancel₀ _ (by exact_mod_cast (zero_lt_one.trans hρ1).ne')]
    · rintro ⟨z, rfl⟩
      have hh : E.height (f (z, (ρ : ℂ) * u₀)) = h₀ := by
        rw [hheight z _ (by linarith) (by linarith), hw₀, hρ2, add_sub_cancel_left]
      have hu : φ (f (z, (ρ : ℂ) * u₀)) = u₀ := by
        rw [hangle z _ (by linarith) (by linarith), hw₀,
          mul_div_cancel_left₀ _ (by exact_mod_cast (zero_lt_one.trans hρ1).ne')]
      have hG : Piece.cutGauge φ (f (z, (ρ : ℂ) * u₀)) = 4 * h₀ ^ 2 / (16 + h₀ ^ 2) := by
        rw [Piece.cutGauge, hu, Complex.normSq_apply]
        simp only [u₀, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im]
        field_simp
        ring
      have hH : E.cutHeight φ ε (f (z, (ρ : ℂ) * u₀)) = 0 := by
        rw [Piece.cutHeight, hh, hG, sub_eq_zero, div_mul_eq_mul_div, div_eq_iff (by positivity)]
        linear_combination hψ
      refine ⟨hH, ((hiff _ hH).2).2 ?_⟩
      rw [hcs, hh, hG, hu]
      simp only [u₀]
      field_simp
      ring
  refine ⟨P₀, hadm, rfl, hiff, rfl,
    ⟨(ρ : ℂ) * u₀, hw₀.symm ▸ hρ1, hw₀.symm ▸ hρ₂, hsut⟩, ?_,
    Chartwise.spheresBoundBalls_sphereThree ?_⟩
  · show IsConnected {x | E.cutHeight φ ε x = 0}
    have : SimplyConnectedSpace SphereThree := simplyConnectedSpace_sphere (by simp)
    rw [← hQedge]
    exact hQ.isConnected_edge hφ hm hE
  · rw [show {x | 0 < P₀.height x}ᶜ = {x | E.cutHeight φ ε x ≤ 0} from
      Set.ext fun x => not_lt (a := (0 : ℝ))]
    have : SimplyConnectedSpace SphereThree := simplyConnectedSpace_sphere (by simp)
    exact hadm.isConnected_nonpos hφ hm hE

end Canon.Sutured

end
