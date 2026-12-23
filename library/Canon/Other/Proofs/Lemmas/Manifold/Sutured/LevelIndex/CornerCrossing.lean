import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.Sides
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.LevelIndex.CornerArcs
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.LevelIndex.CornerPush

/-!
# A curve of the level crosses the sutures of the cornered cut an even number of times

The edge of either pattern has two colours: on the edge of the piece the sign of the suture
function, on a copy of the sheet that of the imaginary part, turned for the collar. A curve of the
level changes colour exactly at the sutures of the pattern, each of which it crosses.

Original definition: the cut with corners in the level argument for the genus bound in zero surgery.

## Main results

* `Canon.Sutured.CutCollar.Bounds.IsThin.even_crossing`
-/

noncomputable section

open Set Metric Function Topology Filter Canon.Sutured.Piece
open scoped Manifold ContDiff Real

namespace Canon

/-- A two-valued function given by the sign of an injective continuous function changes at its
zero. -/
theorem exists_flip_of_injOn {k : ℝ → ℝ} {p : ℝ → Bool} {t δ : ℝ} (hδ : 0 < δ)
    (hk : ContinuousOn k (Ioo (t - δ) (t + δ))) (hi : InjOn k (Ioo (t - δ) (t + δ)))
    (h0 : k t = 0) {b : Bool} (hp : ∀ u ∈ Ioo (t - δ) (t + δ), 0 < k u → p u = b)
    (hn : ∀ u ∈ Ioo (t - δ) (t + δ), k u < 0 → p u = !b) :
    ∃ b' : Bool, (∀ᶠ u in 𝓝[<] t, p u = b') ∧ ∀ᶠ u in 𝓝[>] t, p u = !b' := by
  have hm : t ∈ Ioo (t - δ) (t + δ) := ⟨by linarith, by linarith⟩
  have hl : ∀ᶠ u in 𝓝[<] t, u ∈ Ioo (t - δ) (t + δ) ∧ u < t :=
    Eventually.and (nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds hm)) self_mem_nhdsWithin
  have hr : ∀ᶠ u in 𝓝[>] t, u ∈ Ioo (t - δ) (t + δ) ∧ t < u :=
    Eventually.and (nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds hm)) self_mem_nhdsWithin
  rcases hk.strictMonoOn_of_injOn_Ioo (by linarith) hi with hmono | hmono
  · exact ⟨!b, hl.mono fun u hu => hn u hu.1 (h0 ▸ hmono hu.1 hm hu.2),
      hr.mono fun u hu => by rw [Bool.not_not]; exact hp u hu.1 (h0 ▸ hmono hm hu.1 hu.2)⟩
  · exact ⟨b, hl.mono fun u hu => hp u hu.1 (h0 ▸ hmono hu.1 hm hu.2),
      hr.mono fun u hu => hn u hu.1 (h0 ▸ hmono hm hu.1 hu.2)⟩

namespace Sutured.CutCollar.Bounds.IsThin

variable {N : Type} [TopologicalSpace N] [T2Space N] [SigmaCompactSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
  {P : Piece N} {φ : N → ℂ} {z : N → ℝ} {r : ℝ} {C : CutCollar P φ} {B : C.Bounds} {c ε : ℝ}
  (hB : B.IsThin c ε) (hφ : P.IsSheet φ) (hz : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ z)
  (hC : KeepsLevel C z r) (hpos : P.IsLevelPosition φ z r)
include hB hφ

omit [T2Space N] [SigmaCompactSpace N] [IsManifold (𝓡 3) ∞ N] in
/-- On a seam suture and imaginary part say whether the seam is a suture of a pattern. -/
theorem switch_seam_iff (b : Bool) {y : N} (hy : y ∈ seam P.pattern (P.cornerCut φ c ε))
    (hys : y ∉ P.sutures) :
    (y ∈ (P.cornerCut φ c ε b).sutures ↔
        0 < (bif b then -1 else 1) * (P.sign y * (φ y).im)) ∧
      P.sign y ≠ 0 ∧ (φ y).im ≠ 0 := by
  obtain ⟨l, s, hs, rfl⟩ := (hB.mem_seam_iff hφ).1 hy
  have h0 : P.sign l.1 ≠ 0 := fun h =>
    hys ⟨(C.window (l, s)).2, (C.sign_window_eq_zero_iff l s).2 h⟩
  refine ⟨?_, fun h => hys ⟨(C.window (l, s)).2, h⟩, ?_⟩
  · rw [hB.window_mem_sutures_iff hφ b l hs, C.switch_window_pos_iff, le_iff_lt_or_eq,
      or_iff_left]
    cases b <;> simp [hB.seam_param_ne hs, h0, eq_comm]
  · rw [C.im_window]
    exact mul_ne_zero C.width_pos.ne' (hB.seam_param_ne hs)

include hz hC hpos

omit [SigmaCompactSpace N] in
/-- The colour of the edge of a pattern: the sign on the edge of the piece, the turned side on a
copy of the sheet. -/
private theorem exists_colour (htr : ∀ y, 0 ≤ P.height y → P.cutHeight φ ε y = 0 → z y = r →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun p => (P.cutHeight φ ε p, z p)) y)) (b : Bool) :
    ∃ p : N → Bool, ∀ y ∈ (P.cornerCut φ c ε b).edge ∩ z ⁻¹' {r},
      (y ∉ (P.cornerCut φ c ε b).sutures →
        ∀ᶠ v in 𝓝[(P.cornerCut φ c ε b).edge ∩ z ⁻¹' {r}] y, p v = p y) ∧
      (y ∈ (P.cornerCut φ c ε b).sutures → ∃ (k : N → ℝ) (O : Set N) (e : Bool), IsOpen O ∧ y ∈ O ∧
        ContinuousOn k O ∧ k y = 0 ∧
        InjOn k ((P.cornerCut φ c ε b).edge ∩ z ⁻¹' {r} ∩ O) ∧
        ∀ v ∈ (P.cornerCut φ c ε b).edge ∩ z ⁻¹' {r} ∩ O,
          (0 < k v → p v = e) ∧ (k v < 0 → p v = !e)) := by
  classical
  set q := P.cornerCut φ c ε
  set β : ℝ := bif b then -1 else 1
  have hββ : β * β = 1 := by cases b <;> simp [β]
  let p : N → Bool := fun y =>
    if y ∈ P.edge then decide (0 < P.sign y) else decide (β * (φ y).im < 0)
  have hsg := P.continuous_sign
  have him : Continuous fun y => β * (φ y).im :=
    continuous_const.mul (Complex.continuous_im.comp hφ.contMDiff.continuous)
  have hsign : ∀ {f : N → ℝ}, Continuous f → ∀ {y}, f y ≠ 0 →
      ∀ᶠ v in 𝓝 y, f v ≠ 0 ∧ (0 < f v ↔ 0 < f y) ∧ (f v < 0 ↔ f y < 0) := fun {f} hf {y} hy => by
    rcases hy.lt_or_gt with h | h
    · filter_upwards [(isOpen_Iio.preimage hf).mem_nhds h] with v (hv : f v < 0)
      exact ⟨hv.ne, iff_of_false hv.not_gt h.not_gt, iff_of_true hv h⟩
    · filter_upwards [(isOpen_Ioi.preimage hf).mem_nhds h] with v (hv : 0 < f v)
      exact ⟨hv.ne', iff_of_true hv h, iff_of_false hv.not_gt h.not_gt⟩
  have hoff : ∀ y ∈ (q b).edge, y ∉ Sutured.sheet q →
      ∀ᶠ v in 𝓝 y, v ∈ (q b).edge → v ∈ P.edge := fun y _ hy => by
    filter_upwards [(((isClosed_cornerCut_side hφ (c := c) (ε := ε) false).inter
      (isClosed_cornerCut_side hφ true)).isOpen_compl.mem_nhds hy)] with v hv hve
    exact ((mem_cornerCut_edge_iff.1 hve).resolve_right hv).1
  refine ⟨p, fun y ⟨hye, hyL⟩ => ⟨fun hys => ?_, fun hys => ?_⟩⟩
  · by_cases hs : y ∈ Sutured.sheet q
    · by_cases he : y ∈ P.edge
      · have hyP : y ∉ P.sutures :=
          hB.seam_notMem_sutures hφ hC hpos ⟨⟨he, hs⟩, hyL⟩
        obtain ⟨hiff, h1, h2⟩ := hB.switch_seam_iff hφ b ⟨he, hs⟩ hyP
        have hne : β * (φ y).im ≠ 0 := mul_ne_zero (fun h => by simp [h] at hββ) h2
        have hlt : β * (P.sign y * (φ y).im) < 0 :=
          lt_of_le_of_ne (not_lt.1 fun h => hys (hiff.2 h))
            (by rw [show β * (P.sign y * (φ y).im) = P.sign y * (β * (φ y).im) by ring]
                exact mul_ne_zero h1 hne)
        filter_upwards [nhdsWithin_le_nhds (hsign hsg h1),
          nhdsWithin_le_nhds (hsign him hne)] with v hv hv'
        show p v = p y
        have : (0 < P.sign y) ↔ β * (φ y).im < 0 := by
          constructor <;> intro h <;> nlinarith
        simp only [p, if_pos he]
        split_ifs with hve
        · exact decide_eq_decide.2 hv.2.1
        · exact decide_eq_decide.2 (hv'.2.2.trans this.symm)
      · have hne : β * (φ y).im ≠ 0 := mul_ne_zero (fun h => by simp [h] at hββ)
          (hB.im_ne_zero_of_copy hφ hs.1.1 (cornerCut_inter_side.subset hs).2)
        filter_upwards [nhdsWithin_le_nhds (hsign him hne), nhdsWithin_le_nhds
          ((isOpen_ne_fun P.continuous_height continuous_const).mem_nhds
            (he : P.height y ≠ 0))] with v hv hv0
        simp only [p, if_neg he, if_neg (show v ∉ P.edge from hv0)]
        exact decide_eq_decide.2 hv.2.2
    · have h := (mem_cornerCut_edge_iff.1 hye).resolve_right hs
      have h1 : P.sign y ≠ 0 := fun h0 => hys (Or.inl ⟨⟨h.1, h0⟩, h.2⟩)
      filter_upwards [nhdsWithin_le_nhds (hsign hsg h1), nhdsWithin_le_nhds (hoff y hye hs),
        self_mem_nhdsWithin] with v hv hvE hvX
      simp only [p, if_pos h.1, if_pos (hvE hvX.1)]
      exact decide_eq_decide.2 hv.2.1
  · by_cases hs : y ∈ Sutured.sheet q
    · have he : y ∈ P.edge := by
        rcases cornerCut_sutures_cases hys with h | h
        exacts [h.1.1, h.1]
      have hyP : y ∉ P.sutures := hB.seam_notMem_sutures hφ hC hpos ⟨⟨he, hs⟩, hyL⟩
      obtain ⟨hiff, h1, h2⟩ := hB.switch_seam_iff hφ b ⟨he, hs⟩ hyP
      have hne : β * (φ y).im ≠ 0 := mul_ne_zero (fun h => by simp [h] at hββ) h2
      have hgt : 0 < P.sign y * (β * (φ y).im) := by
        rw [show P.sign y * (β * (φ y).im) = β * (P.sign y * (φ y).im) by ring]
        exact hiff.1 hys
      obtain ⟨Ψ, hΨ, hΨ0, hΨU, hΨp⟩ := hB.exists_levelChart hφ hz hC hpos htr hs hyL
        ((hsign hsg h1).and (hsign him hne))
      let e := hΨ.toOpenPartialHomeomorph Ψ
      have he' : ∀ w, e.symm (Ψ w) = w := fun w => hΨ.toOpenPartialHomeomorph_left_inv
      have hcoord : ContinuousOn (fun v => β * (e.symm v).2.1 - (e.symm v).2.2) (range Ψ) :=
        ((continuous_const.mul continuous_snd.fst).sub continuous_snd.snd).comp_continuousOn
          (by simpa [e] using e.continuousOn_symm)
      refine ⟨_, range Ψ, decide (0 < P.sign y), hΨ.isOpen_range, hΨ0 ▸ mem_range_self 0,
        hcoord, ?_, ?_, ?_⟩
      · rw [← hΨ0, he']
        simp
      · rintro _ ⟨⟨hve, hvL⟩, ⟨a, u, v⟩, rfl⟩ _ ⟨⟨hve', hvL'⟩, ⟨a', u', v'⟩, rfl⟩ h
        simp only [he'] at h
        obtain ⟨hL, hE, hS⟩ := hΨp a u v
        obtain ⟨hL', hE', hS'⟩ := hΨp a' u' v'
        obtain rfl := hL.1 hvL
        obtain rfl := hL'.1 hvL'
        have key : ∀ {u v}, Ψ (0, u, v) ∈ (q b).edge →
            (v = 0 ∧ 0 ≤ β * u) ∨ (u = 0 ∧ 0 ≤ v) := fun {u v} hm => by
          obtain ⟨-, hE, hS⟩ := hΨp 0 u v
          rcases mem_cornerCut_edge_iff.1 hm with hm | hm
          · refine Or.inl ⟨(hE.1 hm.1).2, ?_⟩
            have := ((hS b).1 hm.2).2
            cases b <;> simpa [β] using this
          · exact Or.inr ⟨le_antisymm ((hS true).1 hm.2).2 ((hS false).1 hm.1).2,
              ((hS false).1 hm.1).1 he⟩
        have hu : ∀ {u u' : ℝ}, β * u = β * u' → u = u' := fun h' =>
          mul_left_cancel₀ (fun h0 => by simp [h0] at hββ) h'
        rcases key hve with ⟨rfl, hk⟩ | ⟨rfl, hk⟩ <;> rcases key hve' with ⟨rfl, hk'⟩ | ⟨rfl, hk'⟩
        · rw [hu (u := u) (u' := u') (by linarith)]
        · obtain rfl : v' = 0 := by linarith [mul_zero β]
          rw [hu (u := u) (u' := (0 : ℝ)) (by linarith)]
        · obtain rfl : v = 0 := by linarith [mul_zero β]
          rw [hu (u := u') (u' := (0 : ℝ)) (by linarith)]
        · rw [show v = v' by linarith]
      · rintro _ ⟨⟨hve, -⟩, ⟨a, u, v⟩, rfl⟩
        obtain ⟨⟨-, hs1, -⟩, -, -, hs2⟩ := hΨU (mem_range_self (a, u, v))
        obtain ⟨-, hE, hS⟩ := hΨp a u v
        simp only [he']
        have hx : (v = 0 ∧ 0 ≤ β * u) ∨ (u = 0 ∧ 0 ≤ v) := by
          rcases mem_cornerCut_edge_iff.1 hve with hm | hm
          · refine Or.inl ⟨(hE.1 hm.1).2, ?_⟩
            have := ((hS b).1 hm.2).2
            cases b <;> simpa [β] using this
          · exact Or.inr ⟨le_antisymm ((hS true).1 hm.2).2 ((hS false).1 hm.1).2,
              ((hS false).1 hm.1).1 he⟩
        constructor
        · intro hk
          rcases hx with ⟨rfl, -⟩ | ⟨rfl, hv⟩
          · simp only [p, if_pos (hE.2 ⟨he, rfl⟩)]
            exact decide_eq_decide.2 hs1
          · linarith [mul_zero β]
        · intro hk
          rcases hx with ⟨rfl, hu'⟩ | ⟨rfl, hv⟩
          · linarith
          · have hn : Ψ (a, 0, v) ∉ P.edge := fun h => by
              have := (hE.1 h).2
              linarith [mul_zero β]
            simp only [p, if_neg hn]
            rw [← decide_not, decide_eq_decide, hs2]
            exact ⟨fun h h' => by nlinarith, fun h => by nlinarith [not_lt.1 h]⟩
    · have h := (mem_cornerCut_edge_iff.1 hye).resolve_right hs
      have hyP : y ∈ P.sutures :=
        ((cornerCut_sutures_cases hys).resolve_right fun hm => hs hm.2).1
      obtain ⟨e, hpe, he⟩ := exists_submersionChart
        (P.isCompactSide.contMDiff.prodMk_space (P.contMDiff_sign.prodMk_space hz))
        (hpos.sutures_transverse y hyP.1 hyP.2 hyL) (k := 0) (by simp)
      obtain ⟨O, hO', hOo, hyO⟩ := eventually_nhds_iff.1 (hoff y hye hs)
      refine ⟨P.sign, e.source ∩ O, true, e.open_source.inter hOo, ⟨hpe, hyO⟩,
        hsg.continuousOn, hyP.2, ?_, ?_⟩
      · rintro v ⟨⟨hve, hvL⟩, hv, hvO⟩ v' ⟨⟨hve', hvL'⟩, hv', hvO'⟩ h
        refine e.injOn hv hv' (Prod.ext ?_ (Subsingleton.elim _ _))
        rw [he v hv, he v' hv', show P.height v = 0 from hO' v hvO hve,
          show P.height v' = 0 from hO' v' hvO' hve', show z v = r from hvL,
          show z v' = r from hvL']
        exact congrArg (fun s => ((0 : ℝ), s, r)) h
      · rintro v ⟨⟨hve, -⟩, -, hvO⟩
        simp only [p, if_pos (hO' v hvO hve)]
        exact ⟨fun hk => decide_eq_true hk, fun hk => by simp [hk.not_gt]⟩

omit [SigmaCompactSpace N] in
/-- Each curve of the level crosses the sutures of its pattern an even number of times. -/
theorem even_crossing (htr : ∀ y, 0 ≤ P.height y → P.cutHeight φ ε y = 0 → z y = r →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun p => (P.cutHeight φ ε p, z p)) y))
    (b : Bool) {K : Set N} (hK : K ∈ (P.cornerCut φ c ε b).curves (z ⁻¹' {r})) :
    Even (K ∩ (P.cornerCut φ c ε b).sutures).ncard := by
  set q := P.cornerCut φ c ε
  set X := (q b).edge ∩ z ⁻¹' {r}
  obtain ⟨x₀, hx₀, rfl⟩ := hK
  obtain ⟨γ, hγi, hγ⟩ := (hB.isBorderedRegion_side hφ hz hC hpos htr b).exists_circle hx₀
  obtain ⟨p, hp⟩ := exists_colour hB hφ hz hC hpos htr b
  let g : ℝ → N := fun t => γ (Circle.exp (2 * π * t))
  have hg : Continuous g := γ.continuous.comp (Circle.exp.continuous.comp (by fun_prop))
  have hgX : ∀ t, g t ∈ X := fun t =>
    connectedComponentIn_subset _ _ (hγ.subset (mem_range_self _))
  have hinj : ∀ s t, g s = g t → ∃ m : ℤ, s = t + m := fun s t h => by
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (hγi h)
    exact ⟨m, by nlinarith [Real.pi_pos]⟩
  have hper : Periodic g 1 := fun t => congrArg γ (Circle.exp_eq_exp.2 ⟨1, by push_cast; ring⟩)
  have hloc : ∀ {s t : ℝ}, |s - t| < 1 → g s = g t → s = t := fun {s t} hd h => by
    obtain ⟨m, hm⟩ := hinj s t h
    have : |m| < 1 := by
      rw [hm, add_sub_cancel_left] at hd
      exact_mod_cast hd
    rw [hm, show m = 0 by have := abs_lt.1 this; omega]
    simp
  set S : Set ℝ := g ⁻¹' (q b).sutures
  have hfinK : (X ∩ (q b).sutures).Finite :=
    ((finite_sutures_inter_level hpos.level hz hpos.sutures_transverse).union
      (hB.finite_seam hφ hz hC hpos)).subset fun y hy =>
        (cornerCut_sutures_cases hy.2).imp (fun h => ⟨h.1, hy.1.2⟩) fun h => ⟨h, hy.1.2⟩
  have hfin : ∀ a, (S ∩ Ico a (a + 1)).Finite := fun a => by
    refine Finite.of_finite_image (f := g) (hfinK.subset
      (by rintro _ ⟨t, ht, rfl⟩; exact ⟨hgX t, ht.1⟩)) fun s hs t ht h => hloc ?_ h
    rw [abs_lt]
    constructor <;> linarith [hs.2.1, hs.2.2, ht.2.1, ht.2.2]
  obtain ⟨a, haI, ha⟩ := (Ioo_infinite (show (0 : ℝ) < 1 by norm_num)).exists_notMem_finite (hfin 0)
  have haS : a ∉ S := fun h => ha ⟨h, haI.1.le, by linarith [haI.2]⟩
  have haS' : a + 1 ∉ S := fun h => haS (by
    show g a ∈ (q b).sutures
    rw [← hper a]
    exact h)
  have hco : S ∩ Icc a (a + 1) = S ∩ Ico a (a + 1) := by
    ext t
    refine ⟨fun ⟨ht, h1, h2⟩ => ⟨ht, h1, h2.lt_of_ne fun h => haS' (h ▸ ht)⟩,
      fun ⟨ht, h⟩ => ⟨ht, Ico_subset_Icc_self h⟩⟩
  have hev := even_ncard_of_flips (S := S) (p := fun t => p (g t))
    (fun t => by simp [hper t]) haS haS' (hco ▸ hfin a) (fun t ht => ?_) fun t ht => ?_
  · rw [hco] at hev
    have himg : g '' (S ∩ Ico a (a + 1)) = connectedComponentIn X x₀ ∩ (q b).sutures := by
      rw [← hγ]
      refine Subset.antisymm (by rintro _ ⟨t, ht, rfl⟩; exact ⟨mem_range_self _, ht.1⟩) ?_
      rintro _ ⟨⟨θ, rfl⟩, hθ⟩
      obtain ⟨t, ht, hgt⟩ := hper.exists_mem_Ico one_pos (Complex.arg θ / (2 * π)) a
      have hgθ : g t = γ θ := by
        rw [← hgt]
        show γ (Circle.exp _) = _
        rw [mul_div_cancel₀ _ (by positivity), Circle.exp_arg]
      exact ⟨t, ⟨by show g t ∈ (q b).sutures; rw [hgθ]; exact hθ, ht⟩, hgθ⟩
    rw [← himg, InjOn.ncard_image fun s hs t ht h => hloc ?_ h]
    · exact hev
    rw [abs_lt]
    constructor <;> linarith [hs.2.1, hs.2.2, ht.2.1, ht.2.2]
  · exact ((tendsto_nhdsWithin_iff.2 ⟨hg.tendsto t, Eventually.of_forall hgX⟩).eventually
      ((hp _ (hgX t)).1 ht))
  · obtain ⟨k, O, e, hO, htO, hk, hk0, hki, hkp⟩ := (hp _ (hgX t)).2 ht
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 (hg.continuousAt.preimage_mem_nhds
      (hO.mem_nhds htO))
    have hmem : ∀ u ∈ Ioo (t - min δ (1 / 2)) (t + min δ (1 / 2)), g u ∈ O := fun u hu => by
      refine hball ?_
      rw [Real.ball_eq_Ioo]
      constructor <;> linarith [hu.1, hu.2, min_le_left δ (1 / 2)]
    refine exists_flip_of_injOn (k := k ∘ g) (lt_min hδ one_half_pos)
      (hk.comp hg.continuousOn hmem) (fun u hu v hv h => hloc ?_
        (hki ⟨hgX u, hmem u hu⟩ ⟨hgX v, hmem v hv⟩ h)) hk0
      (fun u hu => (hkp _ ⟨hgX u, hmem u hu⟩).1) fun u hu => (hkp _ ⟨hgX u, hmem u hu⟩).2
    rw [abs_lt]
    constructor <;> linarith [hu.1, hu.2, hv.1, hv.2, min_le_right δ (1 / 2)]

end Sutured.CutCollar.Bounds.IsThin

end Canon

end
