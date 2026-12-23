/-
Rectangles which continue one another across a seam in a bicollar.
-/
import Canon.Lemmas.Skein.EndGluing.Directions
import Canon.Lemmas.Skein.Relative.BandSystem
import Canon.Lemmas.Skein.Relative.EndNormal.TransitionGerm
import Canon.Lemmas.Skein.Relative.EndNormal.Update
import Canon.Lemmas.Skein.Relative.PieceGluing
import Canon.Lemmas.Skein.RibbonSurgery.RectExtension

/-!
# Rectangles meeting along a seam

Let `B : ℝ × N → W` be smooth, let `γ i` be intervals of `N`, and let finitely many rectangles
have two sorts of ends: free ends on framed points of the boundary of `W`, and seam ends, two at
every `γ i`, which are, read inwards, the product of `γ i` with the heights on the two sides of
zero.  On the side of the negative heights the ends run through `γ i` along its direction, on the
other side against it, so the two rectangles are coherently directed.  Then the rectangles are
swept out by a relative framed link with the free ends as its framed points: the rectangles and
closed bands are glued from them by `Skein.RibbonSurgery.IsPieceSystem.exists_isPieceGluing`.

## Main definitions

* `Skein.seamSide b`: the sign of a side of the seam.
* `Skein.seamStrip B γ κ`: the strip across the seam over an interval.
* `Skein.RunsAlong dc c dr r`: bands running along other bands.
* `Skein.IsSeamSystem I B γ κ ρ r E`: the rectangles `r` meet along the seam in the ends `E`.

## Main results

* `Skein.IsSeamSystem.exists_relLinkParam`: the relative framed link, running along the pieces.
-/

open Set Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace Skein

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I : ModelWithCorners ℝ E' H'} {W : Type*}
  [TopologicalSpace W] [ChartedSpace H' W]
  {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] {HN : Type*} [TopologicalSpace HN]
  {J : ModelWithCorners ℝ EN HN} {N : Type*} [TopologicalSpace N] [ChartedSpace HN N]

/-- The sign of a side of a seam: negative heights for `false`, positive ones for `true`. -/
def seamSide (b : Bool) : ℝ := if b then 1 else -1

/-- The sign of the other side. -/
theorem seamSide_not (b : Bool) : seamSide (!b) = -seamSide b := by
  cases b <;> norm_num [seamSide]

/-- The sign of a side is a sign. -/
theorem abs_seamSide (b : Bool) : |seamSide b| = 1 := by
  cases b <;> norm_num [seamSide]

variable (I J) in
/-- The rectangles `r p` *meet along the seam* of the bicollar `B` in the ends `E (i, b)`: read
from the end `E (i, b)` the rectangle is, up to the depth `ρ`, the product of `γ i` with the
heights of the side `b`; two points of the rectangles coincide only in the two ends at one `γ i`;
and the boundary points of the rectangles are those of the other ends. -/
structure IsSeamSystem {P : Type} {l : ℕ} (B : ℝ × N → W) (γ : Fin l → ℝ → N) (κ ρ : ℝ)
    (r : P → ℝ × ℝ → W) (E : Fin l × Bool → P × Bool) : Prop where
  /-- The bicollar is smooth. -/
  contMDiff : ContMDiff (𝓘(ℝ, ℝ).prod J) I ∞ B
  /-- The intervals are smooth. -/
  contMDiffOn_gamma : ∀ i, ContMDiffOn 𝓘(ℝ, ℝ) J ∞ (γ i) (Icc (-1) 1)
  /-- The seam is embedded. -/
  injective_zero : ∀ y y', B (0, y) = B (0, y') → y = y'
  /-- The intervals are embedded. -/
  injOn_gamma : ∀ i, InjOn (γ i) (Icc (-1) 1)
  /-- The depth is positive. -/
  pos : 0 < ρ
  /-- The depth is small. -/
  lt_one : ρ < 1
  /-- An end lies at one interval only, on one side. -/
  injective_end : Injective E
  /-- The rectangles are smooth. -/
  contMDiffOn : ∀ p, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ (r p) bandRect
  /-- The rectangles are immersed. -/
  immersion : ∀ p, ∀ q ∈ bandRect, Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) I (r p) bandRect q)
  /-- Near a seam end a rectangle is the product on its side. -/
  germ : ∀ ib, ∀ s ∈ Icc (0 : ℝ) ρ, ∀ t ∈ Icc (-1 : ℝ) 1,
    endGerm (r (E ib).1) (E ib).2 (s, t) =
      B (seamSide ib.2 * κ * s, γ ib.1 (-seamSide ib.2 * t))
  /-- Two rectangles meet only in the two ends at one interval. -/
  inj : ∀ p p', ∀ q ∈ bandRect, ∀ q' ∈ bandRect, r p q = r p' q' → (p = p' ∧ q = q') ∨
    ∃ i b β β', E (i, b) = (p, β) ∧ E (i, !b) = (p', β') ∧
      q.1 = (if β then 1 else 0) ∧ q'.1 = (if β' then 1 else 0)
  /-- The boundary points are the points of the other ends. -/
  mem_boundary_iff : ∀ p, ∀ q ∈ bandRect, (r p q ∈ I.boundary W ↔
    ∃ β : Bool, q.1 = (if β then 1 else 0) ∧ (p, β) ∉ range E)

/-- The strip across the seam over the interval `γ`, of the heights `κ x`. -/
def seamStrip (B : ℝ × N → W) (γ : ℝ → N) (κ : ℝ) (q : ℝ × ℝ) : W := B (κ * q.1, γ q.2)

/-- The bands `c` *run along* the bands `r`: near every point of its middle line a band of `c` is
a band of `r` run through at a constant speed, with the transversals kept or reversed, and the
middle lines of `r` lie in those of `c`. -/
def RunsAlong {ι ι' : Type*} (dc : ι → Set ℝ) (c : ι → ℝ × ℝ → W) (dr : ι' → Set ℝ)
    (r : ι' → ℝ × ℝ → W) : Prop :=
  (∀ x, ∀ s ∈ dc x, ∃ (y : ι') (σ v g : ℝ), v ≠ 0 ∧ |g| = 1 ∧
    ∀ᶠ q in 𝓝 ((s, 0) : ℝ × ℝ), q.1 ∈ dc x →
      σ + v * (q.1 - s) ∈ dr y ∧ c x q = r y (σ + v * (q.1 - s), g * q.2)) ∧
  ∀ y, ∀ σ ∈ dr y, ∃ x, ∃ s ∈ dc x, c x (s, 0) = r y (σ, 0)

/-- **The link of rectangles meeting along a seam.**  Rectangles which meet along a seam and have
their other ends on the framed points `ξ`, each framed point being met, are swept out by a
relative framed link with the framed points `ξ`, which runs along them and along the strips across
the seam, and each of whose ends runs through one rectangle from its free end at a constant
speed. -/
theorem IsSeamSystem.exists_relLinkParam [T2Space W] [IsManifold I ∞ W] {P : Type} [Finite P]
    {l k : ℕ} {B : ℝ × N → W} {γ : Fin l → ℝ → N} {κ ρ : ℝ} {r : P → ℝ × ℝ → W}
    {E : Fin l × Bool → P × Bool} (h : IsSeamSystem I J B γ κ ρ r E) {ξ : Fin k → ℝ → W}
    (hfree : ∀ e, e ∉ range E → ∃ i, ∀ t ∈ Icc (-1 : ℝ) 1, endGerm (r e.1) e.2 (0, t) = ξ i t)
    (hall : ∀ i, ∃ e, e ∉ range E ∧ endGerm (r e.1) e.2 (0, 0) = ξ i 0) :
    ∃ (n m : ℕ) (c : Fin n → ℝ × ℝ → W) (a : Fin m → ℝ × ℝ → W),
      IsRelLinkParam I univ ξ c a ∧ (bandSet c ∪ arcSet a = ⋃ p, r p '' bandRect) ∧
      RunsAlong (KRel.coreDom (n := n) (m := m)) (Sum.elim c a)
        (Sum.elim (fun _ => Icc 0 1) fun _ => Ioo (-ρ) ρ)
        (Sum.elim r fun i => seamStrip B (γ i) κ) ∧
      ∀ j ζ, ∃ e, ∃ ν : ℝ, e ∉ range E ∧ 0 < ν ∧ ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (-1 : ℝ) 1,
        endGerm (a j) ζ (ν * s, t) = endGerm (r e.1) e.2 (s, t) := by
  classical
  -- the mating
  obtain ⟨mate, hmate_some, hmate_none⟩ : ∃ mate : P × Bool → Option (P × Bool),
      (∀ i b, mate (E (i, b)) = some (E (i, !b))) ∧ ∀ e, e ∉ range E → mate e = none :=
    ⟨fun e => if he : ∃ ib, E ib = e then some (E (he.choose.1, !he.choose.2)) else none,
      fun i b => by
        have he : ∃ ib, E ib = E (i, b) := ⟨(i, b), rfl⟩
        simp only [dif_pos he, h.injective_end he.choose_spec],
      fun e he => by simp only [dif_neg fun hx : ∃ ib, E ib = e => he hx]⟩
  have hmated : ∀ e e', mate e = some e' → ∃ i b, E (i, b) = e ∧ E (i, !b) = e' := by
    intro e e' hee'
    by_cases he : e ∈ range E
    · obtain ⟨⟨i, b⟩, rfl⟩ := he
      rw [hmate_some] at hee'
      exact ⟨i, b, rfl, Option.some_injective _ hee'⟩
    · simp [hmate_none e he] at hee'
  have hnone : ∀ e, mate e = none ↔ e ∉ range E := by
    refine fun e => ⟨?_, hmate_none e⟩
    rintro he ⟨⟨i, b⟩, rfl⟩
    simp [hmate_some] at he
  have hne : ∀ e, mate e ≠ some e := by
    intro e he
    obtain ⟨i, b, hb, hb'⟩ := hmated e e he
    simpa using (Prod.ext_iff.1 (h.injective_end (hb.trans hb'.symm))).2
  have hsymm : ∀ e e', mate e = some e' → mate e' = some e := by
    intro e e' hee'
    obtain ⟨i, b, rfl, rfl⟩ := hmated e e' hee'
    rw [hmate_some, Bool.not_not]
  -- the transverse signs
  obtain ⟨f, hf, hfmate⟩ := EndGluing.exists_signs mate hsymm hne
  have hfm : ∀ p, ∀ t ∈ Icc (-1 : ℝ) 1, f p * t ∈ Icc (-1 : ℝ) 1 := fun p t ht => by
    rw [mem_Icc, ← abs_le, abs_mul, hf, one_mul]
    exact abs_le.2 ht
  obtain ⟨σ, hσ⟩ : ∃ σ : P × Bool → ℝ, ∀ e, σ e = seamSide e.2 * f e.1 := ⟨_, fun _ => rfl⟩
  have hσm : ∀ e, ∀ t ∈ Icc (-1 : ℝ) 1, σ e * t ∈ Icc (-1 : ℝ) 1 := fun e t ht => by
    rw [mem_Icc, ← abs_le, abs_mul, hσ, abs_mul, abs_seamSide, hf, one_mul, one_mul]
    exact abs_le.2 ht
  have hσmate : ∀ e e', mate e = some e' → σ e' = -σ e := by
    rintro ⟨p, β⟩ ⟨q, β'⟩ hee'
    rw [hσ, hσ, hfmate p β q β' hee']
    cases β <;> cases β' <;> norm_num [seamSide]
  -- the seam strips, which continue the rectangles beyond their seam ends
  obtain ⟨str, hstr⟩ : ∃ str : P × Bool → ℝ × ℝ → W, ∀ i b q, str (E (i, b)) q =
      B (seamSide b * κ * q.1, γ i (-seamSide b * (σ (E (i, b)) * q.2))) :=
    ⟨fun e q => if he : ∃ ib, E ib = e then
        B (seamSide he.choose.2 * κ * q.1, γ he.choose.1 (-seamSide he.choose.2 * (σ e * q.2)))
      else r e.1 q, fun i b q => by
        have he : ∃ ib, E ib = E (i, b) := ⟨(i, b), rfl⟩
        simp only [dif_pos he, h.injective_end he.choose_spec]⟩
  have hsidem : ∀ b, ∀ t ∈ Icc (-1 : ℝ) 1, -seamSide b * t ∈ Icc (-1 : ℝ) 1 := fun b t ht => by
    rw [mem_Icc, ← abs_le, abs_mul, abs_neg, abs_seamSide, one_mul]
    exact abs_le.2 ht
  have hstr_smooth : ∀ i b, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ (str (E (i, b))) (univ ×ˢ Icc (-1) 1) := by
    intro i b
    have h1 : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) ∞ fun q : ℝ × ℝ => seamSide b * κ * q.1 :=
      (contDiff_const.mul contDiff_fst).contMDiff
    have h2 : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) J ∞
        (fun q : ℝ × ℝ => γ i (-seamSide b * (σ (E (i, b)) * q.2))) (univ ×ˢ Icc (-1) 1) :=
      (h.contMDiffOn_gamma i).comp
        (contDiff_const.mul (contDiff_const.mul contDiff_snd)).contMDiff.contMDiffOn
        fun q hq => hsidem b _ (hσm _ _ hq.2)
    exact (h.contMDiff.comp_contMDiffOn (h1.contMDiffOn.prodMk h2)).congr fun q _ => hstr i b q
  -- the pieces
  obtain ⟨R, hR⟩ : ∃ R : P → ℝ × ℝ → W, ∀ p x t, R p (x, t) =
      if x < 0 then str (p, false) (x, t) else if 1 < x then str (p, true) (1 - x, t)
      else r p (x, f p * t) :=
    ⟨fun p q => if q.1 < 0 then str (p, false) q else if 1 < q.1 then str (p, true) (1 - q.1, q.2)
      else r p (q.1, f p * q.2), fun _ _ _ => rfl⟩
  have hRin : ∀ p, ∀ x ∈ Icc (0 : ℝ) 1, ∀ t, R p (x, t) = r p (x, f p * t) := fun p x hx t => by
    rw [hR, if_neg (not_lt.2 hx.1), if_neg (not_lt.2 hx.2)]
  have hflip : ∀ p, MapsTo (fun q : ℝ × ℝ => (q.1, f p * q.2)) bandRect bandRect :=
    fun p q hq => ⟨hq.1, hfm p q.2 hq.2⟩
  have hflipd : ∀ p, ContDiff ℝ ∞ fun q : ℝ × ℝ => (q.1, f p * q.2) := fun p =>
    contDiff_fst.prodMk (contDiff_const.mul contDiff_snd)
  have hrflip : ∀ p, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ (fun q => r p (q.1, f p * q.2)) bandRect :=
    fun p => (h.contMDiffOn p).comp (hflipd p).contMDiff.contMDiffOn (hflip p)
  have hchart : ∀ e, ∀ x ∈ Icc (0 : ℝ) 1, ∀ t,
      RibbonSurgery.endChart R (fun _ => 1) e (x, t) = endGerm (r e.1) e.2 (x, σ e * t) := by
    rintro ⟨p, β⟩ x hx t
    cases β <;> simp only [RibbonSurgery.endChart, Bool.false_eq_true, if_false, if_true, hσ,
      seamSide, endGerm]
    · rw [hRin p x hx]
      ring_nf
    · rw [hRin p (1 - x) ⟨by linarith [hx.2], by linarith [hx.1]⟩]
      ring_nf
  have hjoined : ∀ i b, ∀ x ∈ Ioo (-ρ) ρ, ∀ t ∈ Icc (-1 : ℝ) 1,
      RibbonSurgery.endChart R (fun _ => 1) (E (i, b)) (x, t) = str (E (i, b)) (x, t) := by
    intro i b x hx t ht
    rcases le_or_gt 0 x with h0 | h0
    · rw [hchart _ x ⟨h0, by linarith [hx.2, h.lt_one]⟩, h.germ (i, b) x ⟨h0, hx.2.le⟩ _
        (hσm _ t ht), hstr]
    · have he : E (i, b) = ((E (i, b)).1, (E (i, b)).2) := rfl
      rw [RibbonSurgery.endChart]
      cases hβ : (E (i, b)).2 <;> rw [hβ] at he
      · simp only [Bool.false_eq_true, if_false]
        rw [hR, if_pos h0, ← he]
      · simp only [if_true]
        rw [hR, if_neg (by linarith), if_pos (by linarith), ← he, sub_sub_cancel]
  have hend01 : ∀ (p : P) (β : Bool), RibbonSurgery.endPos (fun _ : P => (1 : ℝ)) (p, β) =
      if β then 1 else 0 := fun p β => by cases β <;> rfl
  -- the system of pieces
  have hsys : RibbonSurgery.IsPieceSystem I R (fun _ => 1) mate ρ := by
    refine ⟨h.pos, fun _ => h.lt_one, fun e e' hee' he => hne e (he ▸ hee'), hsymm,
      fun p => (hrflip p).congr fun q hq => hRin p q.1 hq.1 q.2, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro e e' hee'
      obtain ⟨i, b, rfl, -⟩ := hmated e e' hee'
      exact ((hstr_smooth i b).mono fun q hq => ⟨mem_univ _, hq.2⟩).congr
        fun q hq => hjoined i b q.1 hq.1 q.2 hq.2
    · intro e e' hee' x t hx ht
      obtain ⟨i, b, rfl, rfl⟩ := hmated e e' hee'
      rw [abs_lt] at hx
      rw [hjoined i _ x hx t (abs_le.1 ht), hjoined i b (-x) ⟨by linarith, by linarith⟩ t
        (abs_le.1 ht), hstr, hstr, seamSide_not, hσmate _ _ (hmate_some i b)]
      ring_nf
    · intro p q hq
      have heq : ∀ y ∈ bandRect, R p y = r p (y.1, f p * y.2) := fun y hy => hRin p y.1 hy.1 y.2
      change Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) I (R p) bandRect q)
      rw [mfderivWithin_congr (f := (r p) ∘ fun y : ℝ × ℝ => (y.1, f p * y.2)) heq (heq q hq)]
      refine KRel.injective_mfderivWithin_comp_of_within (h.contMDiffOn p) uniqueDiffOn_bandRect
        (hflip p) hq ((hflipd p).differentiable (by simp) q).differentiableWithinAt ?_
        (h.immersion p _ (hflip p hq))
      have hd : HasFDerivAt (fun y : ℝ × ℝ => (y.1, f p * y.2))
          ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (f p • ContinuousLinearMap.snd ℝ ℝ ℝ)) q :=
        hasFDerivAt_fst.prodMk (hasFDerivAt_snd.const_mul _)
      rw [hd.hasFDerivWithinAt.fderivWithin (uniqueDiffOn_bandRect q hq)]
      intro v w hvw
      have h1 := congrArg Prod.fst hvw
      have h2 := congrArg Prod.snd hvw
      simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd', smul_apply, smul_eq_mul] at h1 h2
      exact Prod.ext h1 (mul_left_cancel₀ (fun h0 => by simpa [h0] using hf p) h2)
    · intro p q x y t t' hx hy ht ht' hxy
      rw [hRin p x hx, hRin q y hy] at hxy
      have hff : ∀ p, f p * f p = 1 := fun p => by rw [← abs_mul_abs_self, hf, one_mul]
      rcases h.inj p q _ ⟨hx, hfm p t ht⟩ _ ⟨hy, hfm q t' ht'⟩ hxy with
        ⟨rfl, he⟩ | ⟨i, b, β, β', hb, hb', h1, h2⟩
      · obtain ⟨rfl, he2⟩ := Prod.mk.inj he
        exact ⟨mul_left_cancel₀ (fun h0 => by simpa [h0] using hf p) he2, Or.inl ⟨rfl, rfl⟩⟩
      · have hm : mate (p, β) = some (q, β') := by rw [← hb, hmate_some, hb']
        change x = _ at h1
        change y = _ at h2
        refine ⟨?_, Or.inr ⟨β, β', hm, by rw [hend01, h1], by rw [hend01, h2]⟩⟩
        -- the two ends run through the interval at the same place
        have key : ∀ (ib : Fin l × Bool) (p : P) (β : Bool), E ib = (p, β) → ∀ t ∈ Icc (-1 : ℝ) 1,
            r p (if β then 1 else 0, f p * t) = B (0, γ ib.1 (-seamSide ib.2 * (σ (p, β) * t))) := by
          intro ib p β hib t ht
          have := h.germ ib 0 ⟨le_rfl, h.pos.le⟩ _ (hσm (p, β) t ht)
          rw [hib, mul_zero] at this
          rw [← this, hσ]
          cases β <;> simp [endGerm, seamSide]
        rw [h1, h2, key _ p β hb t ht, key _ q β' hb' t' ht'] at hxy
        have h3 := h.injOn_gamma i (hsidem b _ (hσm _ t ht)) (hsidem (!b) _ (hσm _ t' ht'))
          (h.injective_zero _ _ hxy)
        simp only [seamSide_not, hσmate _ _ hm, hσ] at h3
        have hss : seamSide b * seamSide b = 1 := by rw [← abs_mul_abs_self, abs_seamSide, one_mul]
        have hss' : seamSide β * seamSide β = 1 := by rw [← abs_mul_abs_self, abs_seamSide, one_mul]
        linear_combination (-(seamSide b * seamSide β * f p)) * h3 +
          (-(t * seamSide β * seamSide β * f p * f p) + t' * seamSide β * seamSide β * f p * f p) *
            hss + (-(t * f p * f p) + t' * f p * f p) * hss' + (t' - t) * hff p
    · intro p x hx t ht
      rw [hRin p x hx, h.mem_boundary_iff p _ ⟨hx, hfm p t ht⟩]
      simp only [hnone, hend01, and_comm]
    · intro p x hx t ht hint
      rw [hRin p x hx] at hint
      have hint' : I.IsInteriorPoint (r p (x, f p * t)) :=
        (I.isInteriorPoint_iff_not_isBoundaryPoint _).2 hint
      by_cases hx01 : x ∈ Ioo (0 : ℝ) 1
      · obtain ⟨O, hO, R', hR', heq⟩ :=
          RibbonSurgery.exists_extension_of_contMDiffOn_rect (hrflip p) hx01 ht hint'
        refine ⟨O ∩ Prod.fst ⁻¹' Ioo 0 1, Filter.inter_mem hO
          ((isOpen_Ioo.preimage continuous_fst).mem_nhds hx01), R',
          hR'.mono inter_subset_left, fun y hy hy2 => ?_⟩
        rw [hRin p y.1 ⟨hy.2.1.le, hy.2.2.le⟩, heq y hy.1 hy2]
      · obtain ⟨β, hxβ⟩ : ∃ β : Bool, x = if β then 1 else 0 := by
          rcases hx.1.eq_or_lt with h0 | h0
          · exact ⟨false, h0.symm⟩
          · exact ⟨true, le_antisymm hx.2 (not_lt.1 fun h1 => hx01 ⟨h0, h1⟩)⟩
        obtain ⟨⟨i, b⟩, hib⟩ : (p, β) ∈ range E := by
          by_contra hn
          exact hint ((h.mem_boundary_iff p _ ⟨hx, hfm p t ht⟩).2 ⟨β, hxβ, hn⟩)
        -- across the end the piece is the seam strip
        have hc : RibbonSurgery.endChart R (fun _ => 1) (p, β) =
            R p ∘ fun y : ℝ × ℝ => (x + seamSide (!β) * y.1, y.2) := by
          funext y
          cases β <;> simp [RibbonSurgery.endChart, seamSide, hxβ, sub_eq_add_neg]
        have hsm : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ (R p)
            (Icc (x - ρ / 2) (x + ρ / 2) ×ˢ Icc (-1) 1) := by
          have hρ := h.pos
          have h1 : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ (RibbonSurgery.endChart R (fun _ => 1) (p, β))
              (Ioo (-ρ) ρ ×ˢ Icc (-1) 1) := by
            rw [← hib]
            exact ((hstr_smooth i b).mono fun y hy => ⟨mem_univ _, hy.2⟩).congr
              fun y hy => hjoined i b y.1 hy.1 y.2 hy.2
          have hmaps : MapsTo (fun y : ℝ × ℝ => (seamSide (!β) * (y.1 - x), y.2))
              (Icc (x - ρ / 2) (x + ρ / 2) ×ˢ Icc (-1) 1) (Ioo (-ρ) ρ ×ˢ Icc (-1) 1) := by
            intro y hy
            refine ⟨abs_lt.1 ?_, hy.2⟩
            rw [abs_mul, abs_seamSide, one_mul, abs_lt]
            exact ⟨by linarith [hy.1.1], by linarith [hy.1.2]⟩
          refine (h1.comp ((contDiff_const.mul (contDiff_fst.sub contDiff_const)).prodMk
            contDiff_snd).contMDiff.contMDiffOn hmaps).congr fun y _ => ?_
          have hss : seamSide (!β) * seamSide (!β) = 1 := by
            rw [← abs_mul_abs_self, abs_seamSide, one_mul]
          rw [comp_apply, hc, comp_apply, ← mul_assoc, hss, one_mul, add_sub_cancel]
        have hρ := h.pos
        exact RibbonSurgery.exists_extension_of_contMDiffOn_rect hsm
          (x := x) ⟨by linarith, by linarith⟩ ht (by rwa [hRin p x hx])
  obtain ⟨n, m, c, a, K, s₀, w, g, hg⟩ := hsys.exists_isPieceGluing hf hfmate
  -- the ends of the rectangles
  have hff : ∀ p, f p * f p = 1 := fun p => by rw [← abs_mul_abs_self, hf, one_mul]
  have hends : ∀ (j : Fin m) (ζ : Bool), ∃ i, ∀ t ∈ Icc (-1 : ℝ) 1,
      a j (if ζ then 1 else 0, t) = ξ i (seamSide ζ * t) := by
    intro j ζ
    obtain ⟨p, β, hm, -, hgη, heq⟩ := hg.exists_end hsys hf j ζ
    obtain ⟨i, hi⟩ := hfree (p, β) ((hnone _).1 hm)
    refine ⟨i, fun t ht => ?_⟩
    have h1 := heq 0 ⟨le_rfl, zero_le_one⟩ t ht
    have hgt : g p * t ∈ Icc (-1 : ℝ) 1 := hg.g_mul_mem p ht
    rw [hchart _ 0 ⟨le_rfl, zero_le_one⟩, hi _ (hσm _ _ hgt)] at h1
    have hcoef : σ (p, β) * (g p * t) = seamSide ζ * t := by
      rw [hσ]
      cases β <;> cases ζ <;> simp only [seamSide, Bool.false_eq_true, if_false, if_true] <;>
        simp only [reduceIte, reduceCtorEq] at hgη <;>
        first | linear_combination t * hgη | linear_combination (-t) * hgη
    rw [hcoef] at h1
    cases ζ <;> simpa using h1
  refine ⟨n, m, c, a, hg.isBandSystem.isRelLinkParam_univ (fun j => ?_) (fun i => ?_), ?_,
    ⟨fun x' s hs => ?_, ?_⟩, fun j ζ => ?_⟩
  · obtain ⟨i, hi⟩ := hends j false
    obtain ⟨i', hi'⟩ := hends j true
    refine ⟨i, i', fun t ht => ⟨?_, ?_⟩⟩
    · simpa [seamSide] using hi t ht
    · simpa [seamSide] using hi' t ht
  · obtain ⟨⟨p, β⟩, hp, he⟩ := hall i
    obtain ⟨j, hj, hcase⟩ := hg.free_end hsys ((hnone _).2 hp)
    refine ⟨j, ?_⟩
    have hpos : RibbonSurgery.endPos (fun _ : P => (1 : ℝ)) (p, β) ∈ Icc (0 : ℝ) 1 := by
      rw [hend01]
      cases β <;> norm_num
    have h1 := hg.apply_eq (p := p) (Or.inl hpos.1) (Or.inl hpos.2) (t := 0) (by norm_num)
    rw [mul_zero, hj, hRin p _ hpos, hend01, mul_zero] at h1
    have h2 : r p (if β then 1 else 0, 0) = ξ i 0 := by
      rw [← he]
      cases β <;> simp [endGerm]
    rw [h2] at h1
    rw [hend01] at hcase
    rcases hcase with ⟨h3, -⟩ | ⟨h3, -⟩
    · exact Or.inl (by rw [h1, h3]; rfl)
    · exact Or.inr (by rw [h1, h3]; rfl)
  · rw [← bandSystemSet_eq_bandSet_union_arcSet, hg.bandSystemSet_eq]
    refine iUnion_congr fun p => ?_
    ext z
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨_, hflip p hq, (hRin p q.1 hq.1 q.2).symm⟩
    · rintro ⟨q, hq, rfl⟩
      refine ⟨_, hflip p hq, ?_⟩
      rw [hRin p q.1 hq.1, ← mul_assoc, hff, one_mul]
  · -- near a point of a middle line a band is a piece or a strip
    obtain ⟨p, x, hx, -, hev⟩ := hg.exists_eventually_eq hsys x' hs
    have hgw : ∀ p, |g p * f p| = 1 := fun p => by rw [abs_mul, hg.abs_g, hf, one_mul]
    by_cases hend : ∃ β, x = (if β then 1 else 0) ∧ (p, β) ∈ range E
    · obtain ⟨β, rfl, ⟨i, b⟩, hib⟩ := hend
      have hε : seamSide (!β) * seamSide (!β) = 1 := by
        rw [← abs_mul_abs_self, abs_seamSide, one_mul]
      refine ⟨Sum.inr i, 0, seamSide b * seamSide (!β) / w p,
        -seamSide b * σ (p, β) * g p, div_ne_zero ?_ (hg.w_ne p), ?_, ?_⟩
      · exact fun h0 => by simpa [abs_seamSide] using congrArg abs h0
      · rw [abs_mul, abs_mul, abs_neg, abs_seamSide, hg.abs_g, hσ, abs_mul, abs_seamSide, hf]
        norm_num
      have hc0 : Filter.Tendsto (fun q : ℝ × ℝ => seamSide (!β) * ((q.1 - s) / w p))
          (𝓝 ((s, 0) : ℝ × ℝ)) (𝓝 0) := by
        have h1 : Continuous fun q : ℝ × ℝ => seamSide (!β) * ((q.1 - s) / w p) := by fun_prop
        simpa using h1.tendsto (s, 0)
      filter_upwards [hev, hc0.eventually (Ioo_mem_nhds (neg_lt_zero.2 h.pos) h.pos),
        continuous_snd.continuousAt.eventually (Icc_mem_nhds
          (show (-1 : ℝ) < ((s, 0) : ℝ × ℝ).2 by norm_num)
          (show ((s, 0) : ℝ × ℝ).2 < (1 : ℝ) by norm_num))] with q hq hqρ hq2 hdom
      obtain ⟨-, hval⟩ := hq hdom
      have hmem : 0 + seamSide b * seamSide (!β) / w p * (q.1 - s) ∈ Ioo (-ρ) ρ := by
        have e : 0 + seamSide b * seamSide (!β) / w p * (q.1 - s) =
            seamSide b * (seamSide (!β) * ((q.1 - s) / w p)) := by ring
        rw [e, mem_Ioo, ← abs_lt, abs_mul, abs_seamSide, one_mul, abs_lt]
        exact hqρ
      refine ⟨hmem, hval.trans ?_⟩
      have hc : RibbonSurgery.endChart R (fun _ => 1) (p, β)
          (seamSide (!β) * ((q.1 - s) / w p), g p * q.2) =
            R p ((if β then 1 else 0) + (q.1 - s) / w p, g p * q.2) := by
        cases β <;> simp [RibbonSurgery.endChart, seamSide, sub_eq_add_neg]
      rw [← hc, ← hib, hjoined i b _ hqρ _ (hg.g_mul_mem p hq2), hstr, hib]
      simp only [Sum.elim_inr, seamStrip]
      ring_nf
    · refine ⟨Sum.inl p, x, (w p)⁻¹, f p * g p, inv_ne_zero (hg.w_ne p), ?_, ?_⟩
      · rw [mul_comm, hgw]
      push Not at hend
      have hc0 : Filter.Tendsto (fun q : ℝ × ℝ => x + (q.1 - s) / w p)
          (𝓝 ((s, 0) : ℝ × ℝ)) (𝓝 x) := by
        have h1 : Continuous fun q : ℝ × ℝ => x + (q.1 - s) / w p := by fun_prop
        simpa using h1.tendsto (s, 0)
      have hin : ∀ᶠ y in 𝓝 x, (0 ≤ y ∨ (mate (p, false) ≠ none ∧ -ρ < y)) →
          (y ≤ 1 ∨ (mate (p, true) ≠ none ∧ y < 1 + ρ)) → y ∈ Icc (0 : ℝ) 1 := by
        have e0 : ∀ᶠ y in 𝓝 x, (0 ≤ y ∨ (mate (p, false) ≠ none ∧ -ρ < y)) → 0 ≤ y := by
          rcases hx.1.eq_or_lt with h0 | h0
          · refine .of_forall fun y hy => hy.resolve_right fun hm => ?_
            exact hm.1 (hmate_none _ (hend false (by simp [← h0])))
          · filter_upwards [Ioi_mem_nhds h0] with y hy _ using hy.le
        have e1 : ∀ᶠ y in 𝓝 x, (y ≤ 1 ∨ (mate (p, true) ≠ none ∧ y < 1 + ρ)) → y ≤ 1 := by
          rcases hx.2.eq_or_lt with h0 | h0
          · refine .of_forall fun y hy => hy.resolve_right fun hm => ?_
            exact hm.1 (hmate_none _ (hend true (by simp [h0])))
          · filter_upwards [Iio_mem_nhds h0] with y hy _ using hy.le
        filter_upwards [e0, e1] with y h0 h1 ha hb using ⟨h0 ha, h1 hb⟩
      filter_upwards [hev, hc0.eventually hin] with q hq hq' hdom
      obtain ⟨hwin, hval⟩ := hq hdom
      have he : x + (w p)⁻¹ * (q.1 - s) = x + (q.1 - s) / w p := by ring
      rw [he]
      refine ⟨hq' hwin.1 hwin.2, hval.trans ?_⟩
      rw [hRin p _ (hq' hwin.1 hwin.2), Sum.elim_inl, mul_assoc]
  · -- the middle lines of the pieces and strips lie in those of the bands
    have hpiece : ∀ p, ∀ x ∈ Icc (0 : ℝ) 1, ∃ x', ∃ s ∈ KRel.coreDom (n := n) (m := m) x',
        Sum.elim c a x' (s, 0) = r p (x, 0) := fun p x hx => by
      obtain ⟨h1, h2⟩ := hg.window p x (Or.inl hx.1) (Or.inl hx.2)
      refine ⟨K p, _, h1, ?_⟩
      rw [h2 0 (by norm_num), hRin p x hx, mul_zero, mul_zero]
    rintro (p | i) x hx
    · exact hpiece p x hx
    · obtain ⟨b, hb⟩ : ∃ b, seamSide b * |x| = x := by
        rcases le_total 0 x with h0 | h0
        · exact ⟨true, by simp [seamSide, abs_of_nonneg h0]⟩
        · exact ⟨false, by simp [seamSide, abs_of_nonpos h0]⟩
      have hxI : |x| ∈ Icc (0 : ℝ) ρ := ⟨abs_nonneg x, (abs_lt.2 hx).le⟩
      have key := h.germ (i, b) |x| hxI 0 (by norm_num)
      rw [show seamSide (i, b).2 * κ * |x| = κ * (seamSide b * |x|) by ring, hb, mul_zero] at key
      obtain ⟨y, hy, hyr⟩ : ∃ y ∈ Icc (0 : ℝ) 1,
          endGerm (r (E (i, b)).1) (E (i, b)).2 (|x|, 0) = r (E (i, b)).1 (y, 0) := by
        have := h.lt_one
        cases (E (i, b)).2
        · exact ⟨|x|, ⟨hxI.1, by linarith [hxI.2]⟩, by simp [endGerm]⟩
        · exact ⟨1 - |x|, ⟨by linarith [hxI.2], by linarith [hxI.1]⟩, by simp [endGerm]⟩
      obtain ⟨x', s, hs, he⟩ := hpiece (E (i, b)).1 y hy
      exact ⟨x', s, hs, he.trans (hyr.symm.trans key)⟩
  · -- an end runs through the rectangle of its free end
    obtain ⟨p, β, hm, -, hgη, heq⟩ := hg.exists_end hsys hf j ζ
    refine ⟨(p, β), |w p|, (hnone _).1 hm, abs_pos.2 (hg.w_ne p), fun s hs t ht => ?_⟩
    have ht' : seamSide ζ * t ∈ Icc (-1 : ℝ) 1 := by
      rw [mem_Icc, ← abs_le, abs_mul, abs_seamSide, one_mul]
      exact abs_le.2 ht
    have h1 := heq s hs _ ht'
    rw [hchart _ s hs] at h1
    have hcoef : σ (p, β) * (g p * (seamSide ζ * t)) = t := by
      rw [hσ]
      cases β <;> cases ζ <;> simp only [seamSide, Bool.false_eq_true, if_false, if_true] <;>
        simp only [reduceIte, reduceCtorEq] at hgη <;>
        first | linear_combination t * hgη | linear_combination (-t) * hgη
    rw [hcoef] at h1
    refine Eq.trans ?_ h1
    cases ζ <;> simp [endGerm, seamSide]

end Skein
