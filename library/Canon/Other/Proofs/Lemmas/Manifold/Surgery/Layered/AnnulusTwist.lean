import Canon.Other.Proofs.Lemmas.Manifold.Surface.CurveMap
import Canon.Other.Proofs.Lemmas.Manifold.Surface.DehnTwist.BandClass
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.BandNormalForm
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.FibredBands
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.OnePoint
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.CutGraph
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.FrameField
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.Spin
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Twists along disc curves move crossing curves below

A curve which crosses once the core of a band, the core bounding a disc below, is moved below to
its images under all twists along the band: the curve becomes a fibre of another band about the
same core, and the two bands give the same twists up to isotopy and sign.

## Main results

* `LayerCollar.isMovedBelow_twist_of_meetsOnce`.
-/

noncomputable section

open Set Function Filter Real
open scoped Manifold ContDiff Topology

namespace Canon.LayerCollar

variable {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] [T2Space F] (c : LayerCollar F)

omit [IsManifold (𝓡 2) ∞ F] [T2Space F] in
/-- Bounding a disc below depends only on the points of the curve. -/
theorem BoundsDiscBelow.of_range_eq {c : LayerCollar F} {x y : SimpleClosedCurve (𝓡 2) F}
    (h : c.BoundsDiscBelow x) (hr : x.range = y.range) : c.BoundsDiscBelow y := by
  obtain ⟨d, h1, h2, h3, h4, h5⟩ := h
  exact ⟨d, h1, h2, h3, by rw [h4, hr], h5⟩

/-- A crossing curve may be taken as the fibre of a band about the disc curve, along whose twists
it is moved below. -/
private theorem exists_band (o : ManifoldOrientation (𝓡 2) F) {x p : SimpleClosedCurve (𝓡 2) F}
    (hd : c.BoundsDiscBelow x) (ht : x.MeetsOnce p) :
    ∃ b : ℝ × ℝ → F, IsAnnularBand (𝓡 2) b ∧ range (fun t => b (t, 0)) = x.range ∧
      ∀ (n : ℤ) (q : SimpleClosedCurve (𝓡 2) F),
        q.range = Band.twist b n '' p.range → c.IsMovedBelow p q := by
  obtain ⟨P, hP⟩ := ncard_eq_one.1 ht.2
  obtain ⟨⟨t₀, ht₀⟩, s₀, hs₀⟩ : P ∈ x.range ∩ p.range := by rw [hP]; exact mem_singleton P
  obtain ⟨x', hx', hrx, hvx⟩ := x.exists_shift t₀
  obtain ⟨p', hp', hrp, hvp⟩ := p.exists_shift s₀
  have h0 : p' 0 = x' 0 := by rw [hx', hp', zero_add, zero_add, ht₀, hs₀]
  have htr : p'.IsTransverse x' := fun s t h => by
    have := ht.1 (t + t₀) (s + s₀) (by rw [← hx', ← hp', h])
    rw [hvx, hvp, pair_comm]
    exact this
  have h1 : ∀ s t, p' s = x' t → ∃ m : ℤ, s = m := fun s t h => by
    have hmem : p' s ∈ x.range ∩ p.range := ⟨hrx ▸ ⟨t, h.symm⟩, hrp ▸ ⟨s, rfl⟩⟩
    rw [hP, mem_singleton_iff] at hmem
    obtain ⟨m, hm⟩ := p.injective_mod s₀ (s + s₀) (by rw [hs₀, ← hp', hmem])
    exact ⟨m, by linarith⟩
  obtain ⟨e, w, -, hfb, hcore, -⟩ := exists_isFibredBand o h0 htr h1 isOpen_univ (subset_univ _)
  have hw := hfb.band.pos
  obtain ⟨hb, -⟩ := hfb.band.isBand_squeezeLine
  -- the crossing curve in the squeezed height
  set S : ℝ → ℝ := turnStaircase 1 fun t => smoothTransition ((t - 1 / 4) * 2) with hS
  have hS1 : ∀ t, S (t + 1) = S t + 1 := fun t => by
    simpa [hS] using turnStaircase_add_one 1 (fun t => smoothTransition ((t - 1 / 4) * 2)) t
  have hSs : ContDiff ℝ ∞ S := contDiff_turnStaircase (κ := 1 / 4) (by norm_num) (by norm_num)
    (smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).mul contDiff_const))
    (fun t ht => smoothTransition.zero_of_nonpos (by linarith))
    fun t ht => by rw [smoothTransition.one_of_one_le (by linarith)]; simp
  have hSm : Monotone S := fun a b hab => by
    rcases (Int.floor_le_floor hab).eq_or_lt with h | h
    · simp only [hS, turnStaircase, h]
      gcongr
      refine smoothTransition.monotone ?_
      simp only [Int.fract, h]
      linarith
    · have h' : (⌊a⌋ : ℝ) + 1 ≤ ⌊b⌋ := by exact_mod_cast h
      simp only [hS, turnStaircase, Int.cast_one, one_mul]
      linarith [smoothTransition.le_one ((Int.fract a - 1 / 4) * 2),
        smoothTransition.nonneg ((Int.fract b - 1 / 4) * 2)]
  have hS0 : ∀ t ∈ Icc (-(1 / 4) : ℝ) (1 / 4), S t = 0 := fun t ht => by
    rcases le_or_gt 0 t with h | h
    · have hfl : ⌊t⌋ = 0 := Int.floor_eq_zero_iff.2 ⟨h, by linarith [ht.2]⟩
      simp only [hS, turnStaircase, Int.fract, hfl]
      rw [smoothTransition.zero_of_nonpos (by push_cast; linarith [ht.2])]
      simp
    · have hfl : ⌊t⌋ = -1 := Int.floor_eq_iff.2
        ⟨by push_cast; linarith [ht.1], by push_cast; linarith⟩
      simp only [hS, turnStaircase, Int.fract, hfl]
      rw [smoothTransition.one_of_one_le (by push_cast; linarith [ht.1])]
      simp
  set g : ℝ → ℝ := fun t => squeezeLine w (4 * (t - S t)) + S t with hg
  have hLd : ∀ s, HasDerivAt (squeezeLine w) (w * (2 / π) * (1 / (1 + s ^ 2))) s := fun s =>
    (hasDerivAt_arctan s).const_mul _
  have hgd : ∀ t, 0 < deriv g t := fun t => by
    have hSd := (hSs.differentiable (by simp) t).hasDerivAt
    have hd : HasDerivAt g (w * (2 / π) * (1 / (1 + (4 * (t - S t)) ^ 2)) *
        (4 * (1 - deriv S t)) + deriv S t) t :=
      ((hLd _).comp t (((hasDerivAt_id t).sub hSd).const_mul 4)).add hSd
    rw [hd.deriv]
    set k := w * (2 / π) * (1 / (1 + (4 * (t - S t)) ^ 2)) with hk
    have hk0 : 0 < k := by rw [hk]; positivity
    have hk1 : k < 1 / 4 := by
      have h2 : 2 / π < 1 := (div_lt_one pi_pos).2 (by linarith [pi_gt_three])
      have h3 : 1 / (1 + (4 * (t - S t)) ^ 2) ≤ 1 := by
        rw [div_le_one (by positivity)]
        nlinarith
      have : k ≤ w * (2 / π) * 1 := mul_le_mul_of_nonneg_left h3 (by positivity)
      nlinarith [hfb.width_lt, hfb.band.pos]
    have : 0 ≤ deriv S t := hSm.deriv_nonneg
    nlinarith
  have hu : SimpleClosedCurve.IsParameterChange g :=
    ⟨((contDiff_squeezeLine w).comp (contDiff_const.mul (contDiff_id.sub hSs))).add hSs,
      fun t => (hgd t).ne', ⟨1, .inl rfl, fun t => by
        simp only [hg, hS1]; push_cast; ring_nf⟩⟩
  set r := p'.reparam g hu
  have hrr : r.range = p.range := (p'.range_reparam hu).trans hrp
  have hr : ∀ t, r t = p' (g t) := fun _ => rfl
  have hgm : StrictMono g := strictMono_of_deriv_pos hgd
  have hg1 : g (1 / 4) = squeezeLine w 1 := by
    simp only [hg, hS0 (1 / 4) ⟨by norm_num, le_rfl⟩]
    norm_num
  have hg3 : g (3 / 4) = 1 - squeezeLine w 1 := by
    rw [show (3 / 4 : ℝ) = -(1 / 4) + 1 by norm_num]
    simp only [hg, hS1, hS0 (-(1 / 4)) ⟨le_rfl, by norm_num⟩]
    rw [show (4 : ℝ) * (-(1 / 4) + 1 - (0 + 1)) = -1 by norm_num, squeezeLine_neg]
    ring
  refine ⟨_, hb, ?_, fun n q hq => ?_⟩
  · simp only [squeezeLine_zero, hcore, ← hrx]
    rfl
  set b : SignedBand F := ⟨_, hb, 1⟩ with hbdef
  have hbc : b.core.range = x.range := by
    rw [← hrx]
    exact congrArg range (funext fun t => by
      show e (t, squeezeLine w 0) = _
      rw [squeezeLine_zero, hcore])
  have key : c.IsMovedBelow r q := by
    refine c.isMovedBelow_twist b (hd.of_range_eq hbc.symm) n (fun s hs => ?_) (fun t ht' => ?_)
      (by rw [hq, hrr])
    · show p' (g (s / 4)) = e (0, squeezeLine w s)
      have := hS0 (s / 4) ⟨by linarith [hs.1], by linarith [hs.2]⟩
      simp only [hg, this, sub_zero, add_zero, mul_div_cancel₀ s (four_ne_zero (α := ℝ))]
      exact (hfb.fibre _ (abs_squeezeLine_lt hw s)).symm
    · rintro ⟨⟨u, s⟩, ⟨-, hs⟩, he⟩
      have hgt : g t ∈ Ioo (squeezeLine w 1) (1 - squeezeLine w 1) :=
        ⟨hg1 ▸ hgm ht'.1, hg3 ▸ hgm ht'.2⟩
      rw [hr] at he
      have hL1 : squeezeLine w s ∈ Icc (-squeezeLine w 1) (squeezeLine w 1) := by
        rw [← squeezeLine_neg]
        exact ⟨(strictMono_squeezeLine hw).monotone hs.1, (strictMono_squeezeLine hw).monotone hs.2⟩
      have hmem : ((u, squeezeLine w s) : ℝ × ℝ) ∈ strip w := abs_squeezeLine_lt hw s
      have hpos : 0 < squeezeLine w 1 :=
        squeezeLine_zero w ▸ strictMono_squeezeLine hw one_pos
      rcases lt_or_ge (g t) w with h | h
      · have ha : |g t| < w := abs_lt.2 ⟨by linarith [hgt.1], h⟩
        rw [← hfb.fibre _ ha] at he
        have := (hfb.band.injective_mod _ hmem (0, g t) ha he).1
        linarith [hgt.1, hL1.2, show squeezeLine w s = g t from this]
      rcases le_or_gt (g t) (1 - w) with h' | h'
      · exact hfb.avoid _ ⟨h, h'⟩ ⟨_, hmem, he⟩
      · have ha : |g t - 1| < w := abs_lt.2 ⟨by linarith, by linarith [hgt.2]⟩
        rw [← p'.periodic.sub_eq (g t), ← hfb.fibre _ ha] at he
        have := (hfb.band.injective_mod _ hmem (0, g t - 1) ha he).1
        linarith [hgt.2, hL1.1, show squeezeLine w s = g t - 1 from this]
  exact (IsMovedBelow.of_isotopy (h := id)
    (IsIsotopicToIdIn.id (U := univ)).isCompactlyIsotopicToId (by rw [image_id, hrr])).trans key

omit [IsManifold (𝓡 2) ∞ F] [T2Space F] in
/-- Reversing the parameters of a band changes at most the sign of its twists. -/
private theorem exists_twist_signs {e : ℝ × ℝ → F} (he : IsAnnularBand (𝓡 2) e) {σ τ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) (hτ : τ = 1 ∨ τ = -1)
    (he' : IsAnnularBand (𝓡 2) fun q => e (σ * q.1, τ * q.2)) (n : ℤ) :
    ∃ m : ℤ, Band.twist (fun q => e (σ * q.1, τ * q.2)) n = Band.twist e m := by
  obtain ⟨i, hi, hii⟩ : ∃ i : ℤ, (i : ℝ) = σ ∧ (i = 1 ∨ i = -1) := by
    rcases hσ with rfl | rfl
    exacts [⟨1, by simp, .inl rfl⟩, ⟨-1, by simp, .inr rfl⟩]
  obtain ⟨j, hj, hjj⟩ : ∃ j : ℤ, (j : ℝ) = τ ∧ (j = 1 ∨ j = -1) := by
    rcases hτ with rfl | rfl
    exacts [⟨1, by simp, .inl rfl⟩, ⟨-1, by simp, .inr rfl⟩]
  refine ⟨i * j * n, funext fun x => ?_⟩
  have hττ : τ * τ = 1 := by rcases hτ with rfl | rfl <;> norm_num
  have hσσ : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hr : ∀ y, y ∈ range (fun q : ℝ × ℝ => e (σ * q.1, τ * q.2)) ↔ y ∈ range e :=
    fun y => ⟨fun ⟨q, h⟩ => ⟨_, h⟩, fun ⟨q, h⟩ => ⟨(σ * q.1, τ * q.2), by
      simpa [← mul_assoc, hσσ, hττ] using h⟩⟩
  by_cases hx : x ∈ range e
  · obtain ⟨q, rfl⟩ := (hr x).2 hx
    rw [Band.twist_apply he' n q, Band.twist_apply he]
    simp only [Band.shear]
    rcases hjj with rfl | rfl
    · obtain rfl : τ = 1 := by simpa using hj.symm
      simp only [one_mul, mul_one, Int.cast_mul, hi]
      ring_nf
    · obtain rfl : τ = -1 := by simpa using hj.symm
      simp only [neg_one_mul, Band.step_neg]
      rw [show σ * (q.1 + n * Band.step q.2) =
          σ * q.1 + ((i * -1 * n : ℤ) : ℝ) * (1 - Band.step q.2) + ((i * n : ℤ) : ℝ) by
        push_cast; rw [hi]; ring]
      exact he.apply_add_int _ _ _
  · rw [Band.twist_of_notMem (mt (hr x).1 hx), Band.twist_of_notMem hx]

omit [IsManifold (𝓡 2) ∞ F] in
/-- The twists along a band move curves below as those along the band squeezed into a strip. -/
private theorem isMovedBelow_squeeze {e e' : ℝ × ℝ → F} (he : IsAnnularBand (𝓡 2) e) {ε : ℝ}
    (hε : 0 < ε) (he' : IsAnnularBand (𝓡 2) e') (hee : ∀ z, e' z = e (z.1, squeezeLine ε z.2))
    (n : ℤ) (p : SimpleClosedCurve (𝓡 2) F) :
    c.IsMovedBelow (p.mapDiffeomorph (bandTwist he n)) (p.mapDiffeomorph (bandTwist he' n)) := by
  set L : ℝ → ℝ → ℝ := fun u s =>
    (1 - smoothTransition u) * s + smoothTransition u * squeezeLine ε s with hLdef
  have hLd : ∀ u s, 0 < deriv (L u) s := fun u s => by
    have hd : HasDerivAt (L u) ((1 - smoothTransition u) * 1 +
        smoothTransition u * (ε * (2 / π) * (1 / (1 + s ^ 2)))) s :=
      ((hasDerivAt_id s).const_mul _).add (((hasDerivAt_arctan s).const_mul _).const_mul _)
    rw [hd.deriv]
    rcases (smoothTransition.nonneg u).eq_or_lt with h | h
    · simp [← h]
    · have : 0 ≤ 1 - smoothTransition u := sub_nonneg.2 (smoothTransition.le_one u)
      positivity
  have hLs : ContDiff ℝ ∞ fun z : ℝ × ℝ => L z.1 z.2 :=
    ((contDiff_const.sub (smoothTransition.contDiff.comp contDiff_fst)).mul contDiff_snd).add
      ((smoothTransition.contDiff.comp contDiff_fst).mul
        ((contDiff_squeezeLine ε).comp contDiff_snd))
  set f : ℝ → ℝ × ℝ → F := fun u q => e (q.1, L u q.2) with hf
  have hfb : ∀ u, IsAnnularBand (𝓡 2) (f u) := fun u =>
    Band.isAnnularBand_comp_prod he (u := id) contDiff_id (fun _ => rfl)
      (fun _ => by simp) (hLs.comp (contDiff_const.prodMk contDiff_id)) (hLd u)
  have hfs : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, ℝ × ℝ)) (𝓡 2) ∞ fun z : ℝ × (ℝ × ℝ) => f z.1 z.2 :=
    he.contMDiff.comp
      (((contDiff_fst.comp contDiff_snd).prodMk (hLs.comp
        (contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd)))).contMDiff.comp
          (contMDiff_fst.prodMk_space contMDiff_snd))
  refine .of_family (p := p) (fun u => bandTwist (hfb u) n)
    (Band.contMDiff_twist_family (e := f) hfs hfb n) ?_ ?_
  · rw [SimpleClosedCurve.range_mapDiffeomorph]
    show Band.twist (f 0) n '' _ = Band.twist e n '' _
    rw [show f 0 = e from funext fun z => by simp [hf, hLdef]]
  · rw [SimpleClosedCurve.range_mapDiffeomorph]
    show Band.twist (f 1) n '' _ = Band.twist e' n '' _
    rw [show f 1 = e' from funext fun z => by simp [hf, hLdef, hee]]

/-- A curve crossing once the core of a band, the core bounding a disc below, is moved below to
its images under the twists along the band. -/
theorem isMovedBelow_twist_of_meetsOnce (o : ManifoldOrientation (𝓡 2) F) (b : SignedBand F)
    (hd : c.BoundsDiscBelow b.core) {p q : SimpleClosedCurve (𝓡 2) F} (ht : b.core.MeetsOnce p)
    (n : ℤ) (hq : q.range = Band.twist b.band n '' p.range) : c.IsMovedBelow p q := by
  obtain ⟨e, he, hcore, hmove⟩ := c.exists_band o hd ht
  obtain ⟨σ, τ, hσ, hτ, g, hg, ε, hε, hgε⟩ := b.isAnnularBand.exists_isIsotopicToIdIn_linear he
    (show b.core.range = _ from hcore.symm) isOpen_univ (fun _ => mem_univ _)
  obtain ⟨Φ, hΦ, -, hΦ0, rfl, -⟩ := hg
  have hmem : ∀ s, |squeezeLine ε s| < ε := abs_squeezeLine_lt hε
  -- the two bands squeezed into the strip correspond up to signs
  obtain ⟨hb', -⟩ := (b.isAnnularBand.isBandOn hε).isBand_squeezeLine
  obtain ⟨he', -⟩ := (he.isBandOn hε).isBand_squeezeLine
  set e' : ℝ × ℝ → F := fun z => e (z.1, squeezeLine ε z.2) with he'def
  set b' : ℝ × ℝ → F := fun z => b.band (z.1, squeezeLine ε z.2) with hb'def
  have hcomp : (fun z : ℝ × ℝ => e' (σ * z.1, τ * z.2)) = Φ 1 ∘ b' := funext fun z => by
    simp only [comp_apply, he'def, hb'def]
    rw [hgε (z.1, squeezeLine ε z.2) (hmem _)]
    rcases hτ with rfl | rfl <;> simp [squeezeLine_neg]
  have hΦb : IsAnnularBand (𝓡 2) (Φ 1 ∘ b') := hb'.diffeomorph_comp (Φ 1)
  obtain ⟨m, hm⟩ := exists_twist_signs he' hσ hτ (hcomp ▸ hΦb) n
  rw [hcomp] at hm
  -- the images of the twists, read one after the other
  have h₁ : c.IsMovedBelow q (p.mapDiffeomorph (bandTwist hb' n)) := by
    refine (IsMovedBelow.of_isotopy (h := id)
      (IsIsotopicToIdIn.id (U := univ)).isCompactlyIsotopicToId ?_).trans
        (c.isMovedBelow_squeeze b.isAnnularBand hε hb' (fun _ => rfl) n p)
    rw [image_id, SimpleClosedCurve.range_mapDiffeomorph, hq]
    rfl
  have h₂ : c.IsMovedBelow (p.mapDiffeomorph (bandTwist hb' n))
      (p.mapDiffeomorph ((Φ 1).trans (bandTwist he' m))) := by
    refine .of_family (p := p.mapDiffeomorph (bandTwist hb' n)) Φ hΦ (by simp [hΦ0]) ?_
    rw [SimpleClosedCurve.range_mapDiffeomorph, SimpleClosedCurve.range_mapDiffeomorph,
      image_image]
    refine image_congr fun x _ => ?_
    show Φ 1 (Band.twist b' n x) = Band.twist e' m (Φ 1 x)
    rw [← hm]
    exact Band.comp_twist (Φ 1).bijective hb' hΦb n x
  have h₃ : c.IsMovedBelow (p.mapDiffeomorph ((Φ 1).trans (bandTwist he' m)))
      (p.mapDiffeomorph (bandTwist he' m)) :=
    IsMovedBelow.symm <| .of_family (p := p) (fun u => (Φ u).trans (bandTwist he' m))
      ((bandTwist he' m).contMDiff.comp hΦ)
      (by rw [SimpleClosedCurve.range_mapDiffeomorph]
          exact image_congr fun x _ => congrArg (bandTwist he' m) (hΦ0 x))
      (SimpleClosedCurve.range_mapDiffeomorph _ _).symm
  have h₄ := c.isMovedBelow_squeeze he hε he' (fun _ => rfl) m p
  have h₅ := hmove m (p.mapDiffeomorph (bandTwist he m))
    (SimpleClosedCurve.range_mapDiffeomorph _ _)
  exact h₅.trans (h₄.trans (h₃.symm.trans (h₂.symm.trans h₁.symm)))

end Canon.LayerCollar

end
