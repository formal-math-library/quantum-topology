import Canon.Other.Proofs.Lemmas.Knot.CurveFamily.FamilyShift
import Canon.Other.Proofs.Lemmas.Knot.Framing.HomotopyStatic
import Canon.Other.Proofs.Lemmas.Knot.Framing.ParallelWidth
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Slide.BandFollow
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Slide.CrossingBand
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Slide.SiteShear

/-!
# A slide follows a move of its site

An ambient isotopy that translates the box of a crossing site carries the band at the site to the
band at the new site. The framings of the moved components are deformed to the new framings
without moving them in the box; the moved copy of the lower component then runs through copies
along the deformed field to the new copy, and the banded link follows.

## Main results

* `Canon.SpatialFramedLink.IsSiteMove.isSlideAt`
* `Canon.SpatialFramedLink.IsSiteMove.isOrientedSlideAt`
-/

noncomputable section

open scoped ContDiff Topology
open Filter Set Function

namespace Canon

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- Translating the point translates the band at a crossing. -/
private lemma BandAxes.crossingBand_translate (p p' : ℝ × ℝ) (ε κ : ℝ) (q : E) :
    BandAxes.crossingBand (p'.1 - ε, p'.2 - ε) κ q =
      BandAxes.crossingBand (p.1 - ε, p.2 - ε) κ q + !₂[p'.1 - p.1, p'.2 - p.2, 0] := by
  ext l
  fin_cases l <;> simp [BandAxes.crossingBand_apply] <;> ring

namespace SpatialFramedLink

variable {L M B : SpatialFramedLink} {e : Fin L.numComponents ≃ Fin M.numComponents}
  {i j : Fin L.numComponents} {p p' : ℝ × ℝ} {r r' : ℝ}

/-- For small offsets and bands, a link banded at a site is carried to one banded at the moved
site, with its components, and with the direction of the banded component if that follows the
upper branch. -/
theorem IsSiteMove.eventually_exists_follow (h : L.IsSiteMove M e p p')
    (hs : L.CrossingSite i j p r) (hs' : M.CrossingSite (e i) (e j) p' r') :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ᶠ κ in 𝓝[>] (0 : ℝ), ∀ (B' : SpatialFramedLink)
      (e' : Fin L.numComponents ≃ Fin B'.numComponents),
      L.IsBandedAlong B' e' i j ε (BandAxes.crossingBand (p.1 - ε, p.2 - ε) κ) →
      ∃ (B'' : SpatialFramedLink) (e'' : Fin M.numComponents ≃ Fin B''.numComponents),
        M.IsBandedAlong B'' e'' (e i) (e j) ε (BandAxes.crossingBand (p'.1 - ε, p'.2 - ε) κ) ∧
        B'.IsIsotopicVia B'' (e'.symm.trans (e.trans e'')) ∧
        (KeepsFraming (BandAxes.crossingBand (p.1 - ε, p.2 - ε) κ '' bandCube)
            (L.curve i) (deriv (L.curve i)) (B'.curve (e' i)) (deriv (B'.curve (e' i))) →
          KeepsFraming (BandAxes.crossingBand (p'.1 - ε, p'.2 - ε) κ '' bandCube)
            (M.curve (e i)) (deriv (M.curve (e i)))
            (B''.curve (e'' (e i))) (deriv (B''.curve (e'' (e i))))) := by
  obtain ⟨ψ, r₀, hr₀, hcurve, hhom, hbox⟩ := h
  set δ : E := !₂[p'.1 - p.1, p'.2 - p.2, 0] with hδ
  set ρ := min (min r₀ 1) (min r r')
  have hρ : 0 < ρ := lt_min (lt_min hr₀ one_pos) (lt_min hs.pos hs'.pos)
  have hρ₀ : ρ ≤ r₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hρ1 : ρ ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have hρr : ρ ≤ r := (min_le_right _ _).trans (min_le_left _ _)
  have hρr' : ρ ≤ r' := (min_le_right _ _).trans (min_le_right _ _)
  have hco : ∀ l : Fin 3, Continuous fun q : E => q l := fun l =>
    (EuclideanSpace.proj (𝕜 := ℝ) l).continuous
  -- in the box the isotopy is the translation, also to first order
  have hfix : ∀ x : E, ‖(x 0, x 1) - p‖ < ρ → |x 2| ≤ 2 →
      ψ.toFun 1 x = x + δ ∧ fderiv ℝ (ψ.toFun 1) x = .id ℝ E := fun x hx hz => by
    refine ⟨hbox x (hx.le.trans hρ₀) hz, ?_⟩
    set y : ℝ → E := fun c => !₂[x 0, x 1, c * x 2]
    have hy : Continuous y :=
      (contDiff_euclidean.2 (fun l => by fin_cases l <;> simp [y] <;> fun_prop) :
        ContDiff ℝ ∞ y).continuous
    have h : EqOn (fun c => fderiv ℝ (ψ.toFun 1) (y c)) (fun _ => .id ℝ E) (Ico 0 1) := by
      intro c hc
      have hf : ψ.toFun 1 =ᶠ[𝓝 (y c)] fun q => q + δ := by
        filter_upwards [(isOpen_lt ((((hco 0).prodMk (hco 1)).sub continuous_const).norm)
          continuous_const).mem_nhds (show ‖(y c 0, y c 1) - p‖ < ρ by simpa [y] using hx),
          (isOpen_lt (hco 2).abs continuous_const).mem_nhds (show |y c 2| < 2 by
            simp only [y, Matrix.cons_val, abs_mul, abs_of_nonneg hc.1]
            nlinarith [mul_le_mul_of_nonneg_left hz hc.1, hc.2])] with q hq hq2
        exact hbox q (hq.le.trans hρ₀) (le_of_lt hq2)
      exact (by rw [hf.fderiv_eq, fderiv_add_const, fderiv_fun_id] :
        fderiv ℝ (ψ.toFun 1) (y c) = .id ℝ E)
    have h1 := h.closure (((ψ.smooth_at 1).continuous_fderiv (by simp)).comp hy) continuous_const
      (show (1 : ℝ) ∈ closure (Ico 0 1) by rw [closure_Ico zero_ne_one]; simp)
    change fderiv ℝ (ψ.toFun 1) (y 1) = _ at h1
    rwa [show y 1 = x by ext l; fin_cases l <;> simp [y]] at h1
  set a : Fin L.numComponents → ℝ → E := fun k t =>
    fderiv ℝ (ψ.toFun 1) (L.curve k t) (L.framing k t) with hadef
  -- the parameters of the two sites differ by whole numbers
  have hup : ∀ s, |s| < ρ → M.curve (e i) (hs.upper + s) = !₂[p'.1 + s, p'.2 + s, 1] ∧
      a i (hs.upper + s) = !₂[1, -1, 0] := fun s hsr => by
    obtain ⟨e1, e2⟩ := hs.upper_eq s (hsr.le.trans hρr)
    obtain ⟨f1, f2⟩ := hfix (L.curve i (hs.upper + s))
      (by rw [e1]; simpa [Prod.norm_def] using hsr) (by rw [e1]; simp)
    refine ⟨?_, by simp only [hadef]; rw [f2, e2]; rfl⟩
    rw [← hcurve, f1, e1]
    ext l; fin_cases l <;> simp [hδ] <;> ring
  have hlo : ∀ s, |s| < ρ → M.curve (e j) (hs.lower + s) = !₂[p'.1 - s, p'.2 + s, -1] ∧
      a j (hs.lower + s) = !₂[-1, -1, 0] := fun s hsr => by
    obtain ⟨e1, e2⟩ := hs.lower_eq s (hsr.le.trans hρr)
    obtain ⟨f1, f2⟩ := hfix (L.curve j (hs.lower + s))
      (by rw [e1]; simpa [Prod.norm_def] using hsr) (by rw [e1]; simp)
    refine ⟨?_, by simp only [hadef]; rw [f2, e2]; rfl⟩
    rw [← hcurve, f1, e1]
    ext l; fin_cases l <;> simp [hδ]; ring
  have hne : e i ≠ e j := e.injective.ne hs.ne
  obtain ⟨mu, hmu⟩ : ∃ m : ℤ, hs.upper = hs'.upper + m := by
    have h0 := (hup 0 (by simpa using hρ)).1
    simp only [add_zero] at h0
    obtain ⟨s, hsr, m, ⟨-, ht⟩ | ⟨h', -⟩⟩ := hs'.clear (e i) hs.upper
      (by simp [Link.shadow, h0, hs'.pos.le]) (by rw [h0]; simp)
    · rw [ht, M.toLink.curve_add_int, (hs'.upper_eq s hsr).1] at h0
      have := congrArg (fun x : E => x 0) h0
      simp at this
      exact ⟨m, by rw [ht, this, add_zero]⟩
    · exact absurd h' hne
  obtain ⟨ml, hml⟩ : ∃ m : ℤ, hs.lower = hs'.lower + m := by
    have h0 := (hlo 0 (by simpa using hρ)).1
    simp only [add_zero, sub_zero] at h0
    obtain ⟨s, hsr, m, ⟨h', -⟩ | ⟨-, ht⟩⟩ := hs'.clear (e j) hs.lower
      (by simp [Link.shadow, h0, hs'.pos.le]) (by rw [h0]; simp)
    · exact absurd h'.symm hne
    · rw [ht, M.toLink.curve_add_int, (hs'.lower_eq s hsr).1] at h0
      have := congrArg (fun x : E => x 0) h0
      simp at this
      exact ⟨m, by rw [ht, this, add_zero]⟩
  -- deformations of the framings that stand still at the site
  have hW : ∀ k, ∃ W : ℝ → ℝ → E, ContDiff ℝ ∞ (uncurry W) ∧
      (∀ u, IsFraming (M.curve (e k)) (W u)) ∧ W 0 = a k ∧ W 1 = M.framing (e k) ∧
      (k = i → ∀ u s, |s| < ρ → W u (hs.upper + s) = a k (hs.upper + s)) ∧
      (k = j → ∀ u s, |s| < ρ → W u (hs.lower + s) = a k (hs.lower + s)) := fun k => by
    rcases eq_or_ne k i with rfl | hki
    · obtain ⟨W, h1, h2, h3, h4, h5⟩ := (hhom k).exists_static (M.smooth _) (M.periodic _)
        (M.deriv_ne_zero _) (c := hs.upper) (r := ρ) fun s hsr => by
          rw [show hs.upper + s = hs'.upper + s + mu by rw [hmu]; ring]
          have := ((M.isFraming (e k)).periodic.int_mul mu) (hs'.upper + s)
          rw [mul_one] at this
          rw [this, (hs'.upper_eq s (hsr.le.trans hρr')).2, ← (hup s hsr).2,
            show hs.upper + s = hs'.upper + s + mu by rw [hmu]; ring]
      exact ⟨W, h1, h2, h3, h4, fun _ => h5, fun hkj => absurd hkj hs.ne⟩
    rcases eq_or_ne k j with rfl | hkj
    · obtain ⟨W, h1, h2, h3, h4, h5⟩ := (hhom k).exists_static (M.smooth _) (M.periodic _)
        (M.deriv_ne_zero _) (c := hs.lower) (r := ρ) fun s hsr => by
          rw [show hs.lower + s = hs'.lower + s + ml by rw [hml]; ring]
          have := ((M.isFraming (e k)).periodic.int_mul ml) (hs'.lower + s)
          rw [mul_one] at this
          rw [this, (hs'.lower_eq s (hsr.le.trans hρr')).2, ← (hlo s hsr).2,
            show hs.lower + s = hs'.lower + s + ml by rw [hml]; ring]
      exact ⟨W, h1, h2, h3, h4, fun hki' => absurd hki' hki, fun _ => h5⟩
    obtain ⟨W, h1, h2, h3, h4⟩ := hhom k
    exact ⟨W, h1, h2, h3, h4, fun h' => absurd h' hki, fun h' => absurd h' hkj⟩
  choose W hWs hWf hW0 hW1 hWi hWj using hW
  set γ := M.curve (e j) with hγ
  set P : ℝ → ℝ → E := fun ε t => ψ.toFun 1 (L.pushOff j ε t) with hPdef
  set Pd : ℝ → ℝ → E := fun ε t => fderiv ℝ (ψ.toFun 1) (L.pushOff j ε t) (L.framing j t)
    with hPddef
  set G : ℝ → ℝ → ℝ → E := fun ε v t =>
    γ t + ε • W j v t + (1 - v) • (P ε t - γ t - ε • a j t) with hGdef
  set D : ℝ → ℝ → ℝ → E := fun ε v t => W j v t + (1 - v) • (Pd ε t - a j t) with hDdef
  have has : ContDiff ℝ ∞ (a j) := hW0 j ▸ (hWf j 0).smooth
  have hPs : ContDiff ℝ ∞ (uncurry P) := (ψ.smooth_at 1).comp (L.contDiff_uncurry_pushOff j)
  have hPds : ContDiff ℝ ∞ (uncurry Pd) := (((ψ.smooth_at 1).fderiv_right (by norm_num)).comp
    (L.contDiff_uncurry_pushOff j)).clm_apply ((L.isFraming j).smooth.comp contDiff_snd)
  have hGs : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => G q.1 q.2.1 q.2.2 := by
    have h3 : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => q.2.2 := contDiff_snd.comp contDiff_snd
    exact (((M.smooth _).comp h3).add (contDiff_fst.smul ((hWs j).comp contDiff_snd))).add
      ((contDiff_const.sub (contDiff_fst.comp contDiff_snd)).smul
        (((hPs.comp (contDiff_fst.prodMk h3)).sub ((M.smooth _).comp h3)).sub
          (contDiff_fst.smul (has.comp h3))))
  have hDs : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => D q.1 q.2.1 q.2.2 := by
    have h3 : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => q.2.2 := contDiff_snd.comp contDiff_snd
    exact ((hWs j).comp contDiff_snd).add
      ((contDiff_const.sub (contDiff_fst.comp contDiff_snd)).smul
        ((hPds.comp (contDiff_fst.prodMk h3)).sub (has.comp h3)))
  have hGd : ∀ ε v t, HasDerivAt (fun x => G x v t) (D ε v t) ε := fun ε v t => by
    have h1 := ((hasDerivAt_id' ε).smul_const (L.framing j t)).const_add (L.curve j t)
    rw [one_smul] at h1
    have h2 : HasDerivAt (fun x => P x t) (Pd ε t) ε :=
      (((ψ.smooth_at 1).differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt_of_eq ε h1 rfl
    have h3 := (((hasDerivAt_id' ε).smul_const (W j v t)).const_add (γ t)).fun_add
      (((h2.sub_const (γ t)).fun_sub ((hasDerivAt_id' ε).smul_const (a j t))).const_smul (1 - v))
    simpa [hDdef] using h3
  have hG0 : ∀ v t, G 0 v t = γ t := fun v t => by
    simp [hGdef, hPdef, pushOff, hγ, hcurve]
  have hD0 : ∀ v t, D 0 v t = W j v t := fun v t => by
    simp [hDdef, hPddef, pushOff, hadef]
  have hap : Periodic (a j) 1 := hW0 j ▸ (hWf j 0).periodic
  have hPp : ∀ ε, Periodic (P ε) 1 ∧ Periodic (Pd ε) 1 := fun ε => by
    constructor <;> intro t <;>
      simp [hPdef, hPddef, L.periodic_pushOff j ε t, (L.isFraming j).periodic t]
  have hGp : ∀ ε v, Periodic (G ε v) 1 := fun ε v t => by
    simp [hGdef, hγ, M.periodic (e j) t, (hWf j v).periodic t, hap t, (hPp ε).1 t]
  have hDp : ∀ ε v, Periodic (D ε v) 1 := fun ε v t => by
    simp [hDdef, (hWf j v).periodic t, hap t, (hPp ε).2 t]
  have hind : ∀ v ∈ Icc (0 : ℝ) 1, ∀ t, LinearIndependent ℝ ![deriv γ t, D 0 v t] :=
    fun v _ t => by
      rw [hD0]
      exact (LinearIndependent.pair_iff' (M.deriv_ne_zero _ t)).2
        fun c hc => (hWf j v).ne_smul_deriv t c hc.symm
  -- the open box, a little higher than the site's, and the parameters near the site
  obtain ⟨η₀, hη₀, hmargin⟩ := hs'.exists_margin
  set O : Set E := {q | ‖(q 0, q 1) - p'‖ < ρ / 4 ∧ |q 2| < 2 + η₀} with hOdef
  have hOo : IsOpen O := (isOpen_lt ((((hco 0).prodMk (hco 1)).sub continuous_const).norm)
    continuous_const).inter (isOpen_lt (hco 2).abs continuous_const)
  set N : Set ℝ := {t | ∃ s, |s| < ρ / 2 ∧ ∃ m : ℤ, t = hs.lower + s + m} with hN
  have hN' : ∀ t, (‖(γ t 0, γ t 1) - p'‖ ≤ ρ / 4 ∧ |γ t 2| ≤ 2 + η₀) → t ∈ N := fun t ht => by
    obtain ⟨s, hsr, m, ⟨h', -⟩ | ⟨-, rfl⟩⟩ := hs'.clear (e j) t (ht.1.trans (by linarith))
      (hmargin (e j) t (ht.1.trans (by linarith)) ht.2)
    · exact absurd h'.symm hne
    refine ⟨s, ?_, m - ml, by rw [hml]; push_cast; ring⟩
    have h1 := ht.1
    rw [hγ, M.toLink.curve_add_int, (hs'.lower_eq s hsr).1] at h1
    simp [Prod.norm_def] at h1
    linarith
  have hNo : IsOpen N := by
    rw [show N = ⋃ m : ℤ, (fun t : ℝ => |t - hs.lower - m|) ⁻¹' Iio (ρ / 2) from
      Set.ext fun t => ⟨fun ⟨s, hsr, m, ht⟩ => mem_iUnion.2 ⟨m, by
        simp [ht, show hs.lower + s + m - hs.lower - m = s by ring, hsr]⟩, fun ht => by
        obtain ⟨m, hm⟩ := mem_iUnion.1 ht
        exact ⟨t - hs.lower - m, hm, m, by ring⟩⟩]
    exact isOpen_iUnion fun m => isOpen_Iio.preimage (by fun_prop)
  have hNp : ∀ t, t + 1 ∈ N ↔ t ∈ N := fun t =>
    ⟨fun ⟨s, hsr, m, ht⟩ => ⟨s, hsr, m - 1, by push_cast; linarith⟩,
      fun ⟨s, hsr, m, ht⟩ => ⟨s, hsr, m + 1, by push_cast; linarith⟩⟩
  -- near the site nothing is deformed
  have hsite : ∀ ε, |ε| < ρ / 4 → ∀ t ∈ N, (∀ v, W j v t = a j t) ∧
      P ε t = γ t + ε • a j t ∧ Pd ε t = a j t := fun ε hε t ⟨s, hsr, m, ht⟩ => by
    subst ht
    have hper : ∀ {f : ℝ → E}, Periodic f 1 → f (hs.lower + s + m) = f (hs.lower + s) :=
      fun hf => by have := hf.int_mul m (hs.lower + s); rwa [mul_one] at this
    obtain ⟨e1, e2⟩ := hs.lower_eq s (by linarith)
    obtain ⟨g1, g2⟩ := hlo s (by linarith)
    obtain ⟨f1, f2⟩ := hfix (L.pushOff j ε (hs.lower + s)) (by
        simp [pushOff, e1, e2, Prod.norm_def]
        constructor <;> rw [abs_lt] <;>
          constructor <;> linarith [(abs_lt.1 hε).1, (abs_lt.1 hε).2, (abs_lt.1 hsr).1,
            (abs_lt.1 hsr).2])
      (by simp [pushOff, e1, e2])
    refine ⟨fun v => ?_, ?_, ?_⟩
    · rw [hper (hWf j v).periodic, hper hap, hWj j rfl v s (by linarith)]
    · rw [hper (hPp ε).1, hper hap, show γ (hs.lower + s + m) = γ (hs.lower + s) from
        hper (M.periodic (e j)), g2, g1]
      simp only [hPdef]
      rw [f1]
      simp only [pushOff, e1, e2, hδ]
      ext l; fin_cases l <;> simp <;> ring
    · rw [hper (hPp ε).2, hper hap, g2]
      simp only [hPddef]
      rw [f2, e2]
      rfl
  -- what holds for all small shifts
  have hev : ∀ᶠ ε in 𝓝 (0 : ℝ), |ε| < ρ / 16 ∧
      (∀ v ∈ Icc (0 : ℝ) 1, ∀ t, LinearIndependent ℝ ![deriv (G ε v) t, D ε v t]) ∧
      (∀ k, k ≠ j → ∀ v ∈ Icc (0 : ℝ) 1, ∀ t, G ε v t ∉ range (M.curve (e k))) ∧
      ∀ v ∈ Icc (0 : ℝ) 1, ∀ t, G ε v t ∈ O → t ∈ N := by
    refine ((continuous_abs.tendsto' (0 : ℝ) 0 abs_zero).eventually
      (gt_mem_nhds (by positivity))).and
      ((CurveShift.eventually_linearIndependent hGs hGd hG0 hGp hind).and ((eventually_all.2
        fun k => ?_).and (CurveShift.eventually_forall (fun ε v t => ?_) fun v _ t => ?_)))
    · by_cases hk : k = j
      · exact Eventually.of_forall fun ε h' => absurd hk h'
      refine (CurveShift.eventually_forall (P := fun ε v t => G ε v t ∉ range (M.curve (e k)))
        (fun ε v t => by simp only [hGp ε v t]) fun v _ t => ?_).mono fun ε h _ => h
      refine hGs.continuous.continuousAt.eventually
        ((M.toLink.isCompact_range_curve (e k)).isClosed.isOpen_compl.mem_nhds ?_)
      rintro ⟨x, hx⟩
      simp only [hG0] at hx
      exact hk (e.injective (M.eq_imp (e k) (e j) x t hx).1)
    · simp only [hGp ε v t, hNp]
    · by_cases ht : ‖(γ t 0, γ t 1) - p'‖ ≤ ρ / 4 ∧ |γ t 2| ≤ 2 + η₀
      · filter_upwards [(continuous_snd.comp continuous_snd).continuousAt.preimage_mem_nhds
          (hNo.mem_nhds (hN' t ht))] with q hq _ using hq
      · filter_upwards [hGs.continuous.continuousAt.preimage_mem_nhds
          (((isClosed_le ((((hco 0).prodMk (hco 1)).sub continuous_const).norm)
            continuous_const).inter (isClosed_le (hco 2).abs
              continuous_const)).isOpen_compl.mem_nhds (show G 0 v t ∉ _ by rw [hG0]; exact ht))]
          with q hq hqO
        exact absurd ⟨hqO.1.le, hqO.2.le⟩ hq
  obtain ⟨η, hη, hsmall⟩ := Metric.eventually_nhds_iff.1 hev
  obtain ⟨η', hη', hinj⟩ := Metric.eventually_nhds_iff.1 (CurveShift.eventually_injective hGs hGd
    hG0 hGp hind fun s t hst => (M.eq_imp _ _ s t hst).2)
  filter_upwards [eventually_mem_set.2 (Ioo_mem_nhdsGT (lt_min hη hη'))] with ε ⟨hε0, hεη⟩
  rw [lt_min_iff] at hεη
  have hle : ∀ s ∈ Icc 0 ε, dist s 0 < η ∧ dist s 0 < η' := fun s hs => by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
    exact ⟨hs.2.trans_lt hεη.1, hs.2.trans_lt hεη.2⟩
  have hinj' : ∀ s ∈ Icc 0 ε, ∀ x ∈ Icc 0 ε, ∀ v ∈ Icc (0 : ℝ) 1, ∀ t u,
      G s v t = G x v u → s = x ∧ ∃ m : ℤ, u = t + m := fun s hs x hx => by
    refine hinj (y := (s, x)) ?_
    rw [show (0 : ℝ × ℝ) = (0, 0) from rfl, Prod.dist_eq]
    exact max_lt (hle s hs).2 (hle x hx).2
  obtain ⟨hεa, hεind, hεne, hεN⟩ := hsmall (hle ε ⟨hε0.le, le_rfl⟩).1
  have hεa' : ε < ρ / 16 := (le_abs_self ε).trans_lt hεa
  have hp1 : ∀ s, M.pushOff (e j) s = G s 1 := fun s => funext fun t => by
    simp [hGdef, hγ, pushOff, hW1]
  filter_upwards [eventually_mem_set.2 (Ioo_mem_nhdsGT (show (0 : ℝ) < ρ / 64 by linarith))]
    with κ ⟨hκ0, hκρ⟩ B' e' hband
  set φ := BandAxes.crossingBand (p.1 - ε, p.2 - ε) κ with hφdef
  set φ' := BandAxes.crossingBand (p'.1 - ε, p'.2 - ε) κ with hφ'def
  have hφφ : ∀ q, φ' q = φ q + δ := fun q => BandAxes.crossingBand_translate p p' ε κ q
  have hin : ∀ q ∈ bandCube, ‖(φ q 0, φ q 1) - p‖ < ρ / 4 ∧ |φ q 2| ≤ 2 := fun q hq => by
    obtain ⟨h1, h2⟩ := BandAxes.crossingBand_near (p.1 - ε, p.2 - ε) hκ0.le hq
    refine ⟨?_, h2⟩
    obtain ⟨a0, a1⟩ := norm_prod_le_iff.1 h1
    simp only [Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs, abs_le] at a0 a1
    simp only [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs, sup_lt_iff, abs_lt]
    exact ⟨⟨by linarith [a0.1], by linarith [a0.2]⟩, by linarith [a1.1], by linarith [a1.2]⟩
  have hφ : ∀ q ∈ bandCube, ψ.toFun 1 (φ q) = φ' q ∧
      fderiv ℝ (ψ.toFun 1) (φ q) = .id ℝ E := fun q hq => by
    obtain ⟨h1, h2⟩ := hfix (φ q) ((hin q hq).1.trans (by linarith)) (hin q hq).2
    exact ⟨by rw [h1, hφφ], h2⟩
  have hcube : φ' '' bandCube ⊆ O := by
    rintro _ ⟨q, hq, rfl⟩
    obtain ⟨h1, h2⟩ := hin q hq
    rw [hφφ]
    refine ⟨(le_of_eq ?_).trans_lt h1, ?_⟩
    · congr 1
      ext <;> simp [hδ] <;> ring
    · simp [hδ]
      linarith
  set σ := Real.smoothTransition
  have hσI : ∀ u, σ u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  have hσ : ContDiff ℝ ∞ fun q : ℝ × ℝ => σ q.1 :=
    Real.smoothTransition.contDiff.comp contDiff_fst
  set C : ℝ → ℝ → E := fun u => G ε (σ u)
  set V : ℝ → ℝ → E := fun u => D ε (σ u)
  have hCs : ContDiff ℝ ∞ (uncurry C) := hGs.comp (contDiff_const.prodMk (hσ.prodMk contDiff_snd))
  have hVs : ContDiff ℝ ∞ (uncurry V) := hDs.comp (contDiff_const.prodMk (hσ.prodMk contDiff_snd))
  have hstill : ∀ v, ∀ t ∈ N, G ε v t = γ t + ε • a j t ∧ D ε v t = a j t := fun v t ht => by
    obtain ⟨h1, h2, h3⟩ := hsite ε (hεa.trans_le (by linarith)) t ht
    simp only [hGdef, hDdef, h1 v, h2, h3]
    constructor <;> module
  exact hband.exists_follow (e := e) ψ hcurve hOo hcube
    (BandAxes.isBandChart_crossingBand hκ0) (fun q hq => (hφ q hq).1)
    (fun q hq => by
      rw [(hφ q hq).2, show φ' = fun q => φ q + δ from funext hφφ, fderiv_add_const]
      rfl)
    (W := fun k u => W k (σ u))
    (fun k => (hWs k).comp (hσ.prodMk contDiff_snd)) (fun k u => hWf k _)
    (fun k t => by simp only [σ, Real.smoothTransition.zero, hW0, hadef])
    (fun k => by simp only [σ, Real.smoothTransition.one, hW1])
    (fun u t ht => by
      obtain ⟨s, hsr, m, ⟨-, rfl⟩ | ⟨h', -⟩⟩ := hs'.clear (e i) t
        (ht.1.le.trans (by linarith))
        (hmargin (e i) t (ht.1.le.trans (by linarith)) ht.2.le)
      · have h1 := ht.1
        rw [M.toLink.curve_add_int, (hs'.upper_eq s hsr).1] at h1
        simp [Prod.norm_def] at h1
        have hst : ∀ v, W i v (hs'.upper + s + m) = a i (hs.upper + s) := fun v => by
          rw [show hs'.upper + s + m = hs.upper + s + ((m - mu : ℤ) : ℝ) by
            rw [hmu]; push_cast; ring]
          have := (hWf i v).periodic.int_mul (m - mu) (hs.upper + s)
          rw [mul_one] at this
          rw [this, hWi i rfl v s (by linarith)]
        show W i _ _ = W i _ _
        rw [hst, hst]
      · exact absurd h' hne)
    hCs hVs (fun u => hGp ε _) (fun u t => (hεind _ (hσI u) t).ne_zero 0)
    (fun u s t hst => (hinj' ε ⟨hε0.le, le_rfl⟩ ε ⟨hε0.le, le_rfl⟩ _ (hσI u) s t hst).2)
    (fun u k s t hst => by
      obtain ⟨k, rfl⟩ := e.surjective k
      rcases eq_or_ne k j with rfl | hk
      · refine hε0.ne' (hinj' ε ⟨hε0.le, le_rfl⟩ 0 ⟨le_rfl, hε0.le⟩ (σ u) (hσI u) s t ?_).1
        rw [hG0]
        exact hst
      · exact hεne k hk _ (hσI u) s ⟨t, hst.symm⟩)
    (fun u => ⟨hVs.comp (contDiff_const.prodMk contDiff_id), hDp ε _, fun t c hc =>
      (LinearIndependent.pair_iff' ((hεind _ (hσI u) t).ne_zero 0)).1 (hεind _ (hσI u) t) c
        hc.symm⟩)
    (fun t => by simp [C, σ, hGdef, hPdef, hW0])
    (fun t => by simp [V, σ, hDdef, hPddef, hW0])
    (by funext t; simp [C, σ, hGdef, hγ, pushOff, hW1])
    (by funext t; simp [V, σ, hDdef, hW1])
    (fun u t ht => by
      have htN : t ∈ N := hεN _ (hσI 0) t ht
      exact ⟨(hstill _ t htN).1.trans (hstill _ t htN).1.symm,
        (hstill _ t htN).2.trans (hstill _ t htN).2.symm⟩)
    (fun u t ht => by
      have htN : t ∈ N := hεN _ (hσI u) t ht
      have : C 0 t = C u t := (hstill _ t htN).1.trans (hstill _ t htN).1.symm
      rwa [this])
    ⟨hε0, fun s hs t => by
        obtain ⟨-, h2, -⟩ := hsmall (hle s hs).1
        simpa [hp1, hDdef, hW1] using h2 1 (right_mem_Icc.2 zero_le_one) t,
      fun s hs x hx t u hst => hinj' s hs x hx 1 (right_mem_Icc.2 zero_le_one) t u
        (by simpa only [hp1] using hst),
      fun k hk s hs t u hst => by
        obtain ⟨k, rfl⟩ := e.surjective k
        obtain ⟨-, -, h3, -⟩ := hsmall (hle s hs).1
        exact h3 k (fun h' => hk (congrArg e h')) 1 (right_mem_Icc.2 zero_le_one) t
          ⟨u, by rw [← hst, hp1]⟩⟩
    (fun s hs t q hq hq2 hst => by
      obtain ⟨hsa, -, -, hsN⟩ := hsmall (hle s ⟨hs.1, hs.2.le⟩).1
      have hO : G s 1 t ∈ O := by
        have := hcube ⟨q, hq, hst⟩
        rwa [hp1] at this
      have htN : t ∈ N := hsN 1 (right_mem_Icc.2 zero_le_one) t hO
      obtain ⟨h1, h2, -⟩ := hsite s (hsa.trans_le (by linarith)) t htN
      obtain ⟨-, -, -, -, -, -, -, -, -, hann, -⟩ := hband
      refine hann s hs t q hq hq2 (ψ.injective_at 1 ?_)
      rw [(hφ q hq).1, hst, hp1]
      simp only [hGdef, h1 1]
      rw [show ψ.toFun 1 (L.pushOff j s t) = P s t from rfl, h2]
      module)

/-- **A slide at a site is a slide at the moved site.** -/
theorem IsSiteMove.isSlideAt (h : L.IsSiteMove M e p p') (hs : L.CrossingSite i j p r)
    (hs' : M.CrossingSite (e i) (e j) p' r') (hB : L.IsSlideAt i j p B) :
    M.IsSlideAt (e i) (e j) p' B := by
  filter_upwards [h.eventually_exists_follow hs hs', hB] with ε hε hBε
  filter_upwards [hε, hBε] with κ hκ ⟨B', e', hBB', hband⟩
  obtain ⟨B'', e'', hb, hiso, -⟩ := hκ B' e' hband
  exact ⟨B'', e'', hBB'.trans (IsIsotopic.isIsotopicUnoriented ⟨_, hiso⟩), hb⟩

/-- **A slide at a site that keeps components and directions is one at the moved site.** -/
theorem IsSiteMove.isOrientedSlideAt (h : L.IsSiteMove M e p p') (hs : L.CrossingSite i j p r)
    (hs' : M.CrossingSite (e i) (e j) p' r') {σ : Fin L.numComponents ≃ Fin B.numComponents}
    (hB : L.IsOrientedSlideAt i j p B σ) :
    M.IsOrientedSlideAt (e i) (e j) p' B (e.symm.trans σ) := by
  filter_upwards [h.eventually_exists_follow hs hs', hB] with ε hε hBε
  filter_upwards [hε, hBε] with κ hκ ⟨B', e', hband, hdir, hBB'⟩
  obtain ⟨B'', e'', hb, hiso, hdir'⟩ := hκ B' e' hband
  refine ⟨B'', e'', hb, hdir' hdir, ?_⟩
  rw [show (e.symm.trans σ).symm.trans e'' = (σ.symm.trans e').trans (e'.symm.trans (e.trans e''))
    from Equiv.ext fun k => by simp]
  exact hBB'.trans hiso

end SpatialFramedLink

end Canon

end
