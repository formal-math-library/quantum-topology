/-
The class of a germ of a relative framed link.
-/
import Canon.Lemmas.Supplements.TurnedArcs.Basic
import Canon.Lemmas.Skein.Relative.ArcRead

/-!
# The class of a germ of a relative framed link

A germ of a relative framed link, with bands which may meet each other away from their centre lines,
has a class in the skein module: thin bands about the centre lines parametrise a relative framed
link, and its class does not depend on their widths.  The class is constant along a family of germs.

## Main results

* `Supplements.TurnedArcs.IsGermClass.eq`: the class is unique.
* `Supplements.TurnedArcs.isGermClass_narrow_iff`: narrower bands have the same class.
* `Supplements.TurnedArcs.IsGermClass.of_family`: the class is constant along a family of germs.
-/

open scoped Manifold ContDiff
open Set Skein KRel

noncomputable section

namespace Supplements.TurnedArcs

section Widths

variable {W : Type*} {n m : ℕ} {c c' : ℝ} {w w' : Fin m → ℝ → ℝ}

/-- The full widths. -/
theorem isWidth_one : IsWidth (m := m) 1 fun _ _ => 1 :=
  ⟨one_pos, le_rfl, fun _ => contDiff_const, fun _ _ _ => one_pos, fun _ _ _ => le_rfl,
    fun _ => ⟨rfl, rfl⟩⟩

/-- Products of widths are widths. -/
theorem IsWidth.mul (h : IsWidth c w) (h' : IsWidth c' w') :
    IsWidth (c * c') fun j s => w j s * w' j s :=
  ⟨mul_pos h.pos h'.pos, mul_le_one₀ h.le_one h'.pos.le h'.le_one,
    fun j => (h.contDiff j).mul (h'.contDiff j),
    fun j s hs => mul_pos (h.width_pos j s hs) (h'.width_pos j s hs),
    fun j s hs => mul_le_one₀ (h.width_le_one j s hs) (h'.width_pos j s hs).le
      (h'.width_le_one j s hs),
    fun j => by
      rw [(h.width_ends j).1, (h.width_ends j).2, (h'.width_ends j).1, (h'.width_ends j).2]
      exact ⟨one_mul 1, one_mul 1⟩⟩

/-- Closed bands made narrower twice. -/
theorem thinBand_thin (b : Fin n → ℝ × ℝ → W) :
    thinBand c' (thinBand c b) = thinBand (c * c') b := by
  funext i p
  obtain ⟨s, t⟩ := p
  simp only [thinBand_apply, mul_assoc]

/-- Rectangles made narrower twice. -/
theorem narrowArc_narrow (a : Fin m → ℝ × ℝ → W) :
    narrowArc w' (narrowArc w a) = narrowArc (fun j s => w j s * w' j s) a := by
  funext j p
  obtain ⟨s, t⟩ := p
  simp only [narrowArc_apply, mul_assoc]

/-- The order in which the widths are applied does not matter for the rectangles. -/
theorem narrowArc_comm (a : Fin m → ℝ × ℝ → W) :
    narrowArc w' (narrowArc w a) = narrowArc w (narrowArc w' a) := by
  rw [narrowArc_narrow, narrowArc_narrow]
  simp only [mul_comm]

/-- The order in which the widths are applied does not matter for the closed bands. -/
theorem thinBand_comm (b : Fin n → ℝ × ℝ → W) :
    thinBand c' (thinBand c b) = thinBand c (thinBand c' b) := by
  rw [thinBand_thin, thinBand_thin, mul_comm]

end Widths

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [T2Space W] [IsManifold I ∞ W] {o : Manifold.Orientation I W} {N : Set W} {k n m : ℕ}
  {ξ : Fin k → ℝ → W} {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W} {c : ℝ}
  {w : Fin m → ℝ → ℝ} {R : Type*} [CommRing R] {A : Rˣ} {x y : Directed.RelSkeinModule o N ξ R A}

/-- Narrower bands parametrise a relative framed link. -/
theorem IsWidth.isRelLinkParam (hw : IsWidth c w) (h : IsRelLinkParam I N ξ b a) :
    IsRelLinkParam I N ξ (thinBand c b) (narrowArc w a) :=
  h.narrow hw.pos hw.le_one hw.contDiff hw.width_pos hw.width_le_one hw.width_ends

/-- Narrower bands have the same class. -/
theorem IsWidth.mk_eq (hw : IsWidth c w) (h : IsRelLinkParam I N ξ b a) :
    Directed.RelSkeinModule.mk o N ξ R A (bandSet b ∪ arcSet a) =
      Directed.RelSkeinModule.mk o N ξ R A (bandSet (thinBand c b) ∪ arcSet (narrowArc w a)) :=
  Directed.RelSkeinModule.mk_eq_mk_of_relBandIsotopic o N ξ R A
    (h.relBandIsotopic_narrow hw.pos hw.le_one hw.contDiff hw.width_pos hw.width_le_one
      hw.width_ends)

/-- **The class of a germ is unique.** -/
theorem IsGermClass.eq (hx : IsGermClass o N ξ R A b a x) (hy : IsGermClass o N ξ R A b a y) :
    x = y := by
  obtain ⟨c, w, hw, h, rfl⟩ := hx
  obtain ⟨c', w', hw', h', rfl⟩ := hy
  rw [hw'.mk_eq h, hw.mk_eq h', thinBand_comm, narrowArc_comm]

/-- The class of the germ of a relative framed link is the class of the link. -/
theorem isGermClass_mk (h : IsRelLinkParam I N ξ b a) :
    IsGermClass o N ξ R A b a (Directed.RelSkeinModule.mk o N ξ R A (bandSet b ∪ arcSet a)) :=
  ⟨1, fun _ _ => 1, isWidth_one, isWidth_one.isRelLinkParam h, isWidth_one.mk_eq h⟩

/-- **Narrower bands have the same germ class.** -/
theorem isGermClass_narrow_iff (hw : IsWidth c w) :
    IsGermClass o N ξ R A (thinBand c b) (narrowArc w a) x ↔ IsGermClass o N ξ R A b a x := by
  constructor
  · rintro ⟨c', w', hw', h, rfl⟩
    refine ⟨c * c', _, hw.mul hw', ?_, ?_⟩
    · rwa [thinBand_thin, narrowArc_narrow] at h
    · rw [thinBand_thin, narrowArc_narrow]
  · rintro ⟨c', w', hw', h, rfl⟩
    refine ⟨c', w', hw', ?_, ?_⟩
    · rw [thinBand_comm, narrowArc_comm]
      exact hw.isRelLinkParam h
    · rw [thinBand_comm, narrowArc_comm]
      exact hw.mk_eq h

/-- The germ class depends on the rectangles only on the parameter rectangle. -/
theorem IsGermClass.congr (hx : IsGermClass o N ξ R A b a x) {a' : Fin m → ℝ × ℝ → W}
    (h : ∀ j, ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, a' j p = a j p) :
    IsGermClass o N ξ R A b a' x := by
  obtain ⟨c, w, hw, hp, rfl⟩ := hx
  have hn : ∀ j, ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, narrowArc w a' j p = narrowArc w a j p := by
    rintro j ⟨s, t⟩ ⟨hs, ht⟩
    refine h j _ ⟨hs, abs_le.1 ?_⟩
    rw [abs_mul, abs_of_pos (hw.width_pos j s hs)]
    exact (mul_le_of_le_one_right (hw.width_pos j s hs).le (abs_le.2 ht)).trans
      (hw.width_le_one j s hs)
  refine ⟨c, w, hw, ArcUnit.isRelLinkParam_congr hp hn, ?_⟩
  have e : arcSet (narrowArc w a') = arcSet (narrowArc w a) := by
    ext y
    constructor
    · rintro ⟨j, s, t, hs0, hs1, ht, rfl⟩
      exact ⟨j, s, t, hs0, hs1, ht, (hn j (s, t) ⟨⟨hs0, hs1⟩, abs_le.1 ht⟩).symm⟩
    · rintro ⟨j, s, t, hs0, hs1, ht, rfl⟩
      exact ⟨j, s, t, hs0, hs1, ht, hn j (s, t) ⟨⟨hs0, hs1⟩, abs_le.1 ht⟩⟩
  rw [e]

/-- A taper as a system of widths. -/
theorem isWidth_of_isTaper {c : ℝ} {w : ℝ → ℝ} (h : IsTaper c w) :
    IsWidth (m := m) c fun _ => w :=
  ⟨h.pos, h.le_one, fun _ => h.contDiff, fun _ => h.width_pos, fun _ => h.width_le_one,
    fun _ => ⟨h.width_zero, h.width_one⟩⟩

/-- **The class is constant along a family of germs**, with collars of one size. -/
theorem IsGermClass.of_family {b : ℝ → Fin n → ℝ × ℝ → W} {a : ℝ → Fin m → ℝ × ℝ → W} {δ : ℝ}
    (hb : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ fun q : ℝ × ℝ × ℝ => b q.1 i q.2)
    (ha : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ (fun q : ℝ × ℝ × ℝ => a q.1 j q.2)
      (univ ×ˢ (Icc 0 1 ×ˢ Icc (-1) 1)))
    (hδ : 0 < δ) (hg : ∀ u ∈ Icc (0 : ℝ) 1, IsRelLinkParamOn I N ξ δ 0 (b u) (a u))
    (hx : IsGermClass o N ξ R A (b 0) (a 0) x) : IsGermClass o N ξ R A (b 1) (a 1) x := by
  obtain ⟨c, w, ht, hfam⟩ := exists_isTaper_isRelFamily_narrow hb ha hδ hg
  have hw := isWidth_of_isTaper (m := m) ht
  have h0 : IsGermClass o N ξ R A (b 0) (a 0) _ :=
    (isGermClass_narrow_iff hw).1 (isGermClass_mk (hfam.2.2 0 ⟨le_rfl, zero_le_one⟩))
  have h1 : IsGermClass o N ξ R A (b 1) (a 1) _ :=
    (isGermClass_narrow_iff hw).1 (isGermClass_mk (hfam.2.2 1 ⟨zero_le_one, le_rfl⟩))
  rw [hx.eq h0, Directed.RelSkeinModule.mk_eq_mk_of_relBandIsotopic o N ξ R A hfam.relBandIsotopic]
  exact h1

end Supplements.TurnedArcs
