/-
The smoothings of a self-crossing in straight coordinates are those of a skein triple.
-/
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Bridge.Proofs.Skein.Triple
import Canon.Other.Proofs.Lemmas.Knot.PretzelTwoThree.SelfCrossingRelation

/-!
# The smoothings of a self-crossing in straight coordinates

For a knot in straight coordinates that crosses itself in a small box, the proofs write down the
curves of its smoothings: the turn back, and the shortcut together with the loop that is cut off.
Framed by the straight field, the knot and these curves are, up to isotopy, a skein triple of framed
links in the official sense: the turn back is the `0`-smoothing, the shortcut and the loop are the
`∞`-smoothing.

## Main results

* `Published3.Links.SelfCrossing.exists_isSkeinTriple`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Published3.Links.SelfCrossing

open Canon Canon.PretzelTwoThree
open Skein.OtherBridge (linkClass linkClass_eq_of_isIsotopic)

variable {n : ℤ} {M : ℝ → ℝ × ℝ × ℝ} {x : ℝ × ℝ × ℝ} {κ δ s ρ t₀ t₁ : ℝ} {K J : ℤ}

/-- Links in straight coordinates that are the crossing and its smoothings in a window, and agree
outside it, form a Kauffman triple. -/
theorem isKauffmanTriple (h : IsWindow x κ s δ)
    {L LA LB : FramedLink (𝓡 3) (modelKnot n).sphereComplement} {X XA XB Y : Set (ℝ × ℝ × ℝ)}
    (hL : tangentMap (𝓡 3) (𝓡 3) Subtype.val '' L.support = straightFrames n δ X)
    (hLA : tangentMap (𝓡 3) (𝓡 3) Subtype.val '' LA.support = straightFrames n δ XA)
    (hLB : tangentMap (𝓡 3) (𝓡 3) Subtype.val '' LB.support = straightFrames n δ XB)
    (hX : periodShifts X = Y ∪
      periodShifts (windowPoint x κ s δ '' (Canon.Skein.crossingModel ∩ Canon.Skein.modelBox)))
    (hXA : periodShifts XA = Y ∪
      periodShifts (windowPoint x κ s δ '' (Canon.Skein.smoothingModelA ∩ Canon.Skein.modelBox)))
    (hXB : periodShifts XB = Y ∪
      periodShifts (windowPoint x κ s δ '' (Canon.Skein.smoothingModelB ∩ Canon.Skein.modelBox)))
    (hY : Disjoint Y (periodShifts (windowPoint x κ s δ '' Canon.Skein.modelBox)))
    (hYt : ∀ y ∈ Y, y.2.2 ∈ Icc (3 / 20 : ℝ) (9 / 20)) :
    Canon.Skein.IsKauffmanTriple (modelKnot n).complementOrientation L LA LB := by
  have hinj := (injective_tangentMap (I := 𝓡 3) (J := 𝓡 3)
    (f := (Subtype.val : (modelKnot n).sphereComplement → SphereThree)) Subtype.val_injective
    (Knot.injective_mfderiv_val _))
  have hid : ∀ q ∈ Canon.Skein.modelBox, Canon.Skein.boxMap 1 1 q = q := fun q hq => by
    rw [Canon.Skein.boxMap_of_mem hq]
    ext i; fin_cases i <;> simp
  set F : Set (TangentBundle (𝓡 3) (modelKnot n).sphereComplement) :=
    tangentMap (𝓡 3) (𝓡 3) Subtype.val ⁻¹' straightFrames n δ Y
  have hF : Disjoint (Bundle.TotalSpace.proj '' F) (h.chart n '' Canon.Skein.modelBox) := by
    refine disjoint_left.2 ?_
    rintro _ ⟨v, ⟨y, hy, hyv⟩, rfl⟩ ⟨q, hq, e⟩
    have e' : toSphereThree (straightPoint n (windowPoint x κ s δ q)) = v.proj.1 := by
      rw [← e]
      show _ = toSphereThree (straightPoint n (windowPoint x κ s δ (Canon.Skein.boxMap 1 1 q)))
      rw [hid q hq]
    have e2 : toSphereThree (straightPoint n y) = v.proj.1 := congrArg Bundle.TotalSpace.proj hyv
    obtain ⟨hθ, k, l, hk, hl⟩ := eq_of_straightPoint_eq (hYt y hy)
      (by have := (h.bounds q).2.2; rwa [hid q hq] at this)
      (toSphereThree_injective (e2.trans e'.symm))
    refine disjoint_left.1 hY hy ⟨-k, -l, q, hq, ?_⟩
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [hk, hl, hθ]
  have key : ∀ {N : FramedLink (𝓡 3) (modelKnot n).sphereComplement} {Z : Set (ℝ × ℝ × ℝ)}
      {S : Set (EuclideanSpace ℝ (Fin 3))},
      tangentMap (𝓡 3) (𝓡 3) Subtype.val '' N.support = straightFrames n δ Z →
      periodShifts Z = Y ∪ periodShifts (windowPoint x κ s δ '' (S ∩ Canon.Skein.modelBox)) →
      Canon.Skein.AgreesWith (h.chart n) F S N := by
    intro N Z S hs hZ
    refine ⟨hF, ?_⟩
    rw [← hinj.preimage_image N.support, hs, ← straightFrames_periodShifts, hZ, straightFrames,
      image_union, preimage_union]
    congr 1
    rw [← straightFrames, straightFrames_periodShifts, ← h.localPiece_chart, hinj.preimage_image]
  exact ⟨h.chart n, F, h.isPositiveEmbedding_chart, key hL hX, key hLA hXA, key hLB hXB⟩

/-- A curve framed by a multiple of the field is isotopic to the straight band. -/
theorem isIsotopic_of_isSpaceBand {c : ℝ → ℝ × ℝ × ℝ} (hc : IsStraightKnot c) (ha : AvoidsSides c)
    (hδ : δ ≠ 0) {ν ν' : FramedLink (𝓡 3) (modelKnot n).sphereComplement}
    (hν : (modelKnot n).IsSpaceBand ν (fun t => straightPoint n (c t))
      fun t => δ • straightField n (c t))
    (hν' : IsStraightBand n ν' c) : ν.IsIsotopic ν' := by
  have hE (L : FramedLink (𝓡 3) (modelKnot n).sphereComplement) :
      Disjoint (FramedLink.emptyLink (𝓡 3) (modelKnot n).sphereComplement).image L.image := by
    simp [FramedLink.image, FramedLink.support, FramedLink.emptyLink]
  have hU (L : FramedLink (𝓡 3) (modelKnot n).sphereComplement) :
      ((FramedLink.emptyLink _ _).union L (hE L)).support = L.support := by
    rw [FramedLink.support_union]
    simp [FramedLink.support, FramedLink.emptyLink]
  exact .trans _ _ _ (FramedLink.isIsotopic_of_support_eq (hU ν).symm)
    (.trans _ _ _ (isIsotopic_union_scaledField hc ha hδ hν hν' (hE ν) (hE ν'))
      (FramedLink.isIsotopic_of_support_eq (hU ν')))

/-- The shortcut and the loop that is cut off have disjoint bands. -/
theorem disjoint_image (h : IsSelfCrossing M x δ s ρ t₀ t₁ K J)
    {ν ν' : FramedLink (𝓡 3) (modelKnot n).sphereComplement} (hν : IsStraightBand n ν h.loopKnot)
    (hν' : IsStraightBand n ν' h.shortKnot) : Disjoint ν.image ν'.image := by
  refine (disjoint_image_iff Subtype.val_injective).1 ?_
  rw [Knot.IsSpaceBand.image_val hν, Knot.IsSpaceBand.image_val hν']
  refine disjoint_left.2 ?_
  rintro _ ⟨p, rfl⟩ ⟨q, e⟩
  obtain ⟨hθ, k, l, hk, hl⟩ := eq_of_straightPoint_eq (h.isStraightKnot_loopKnot.1.time_mem p)
    (h.isStraightKnot_shortKnot.1.time_mem q) (toSphereThree_injective e.symm)
  exact h.loopKnot_ne_shortKnot p q k l (Prod.ext hk (Prod.ext hl (by simp [hθ])))

/-- **The smoothings of a self-crossing.**  The band along a knot that crosses itself, the band
along its turn back, and the bands along the loop that is cut off and along the shortcut are, up to
isotopy, a skein triple. -/
theorem exists_isSkeinTriple (h : IsSelfCrossing M x δ s ρ t₀ t₁ K J)
    {ν νA νB νB' : FramedLink (𝓡 3) (modelKnot n).sphereComplement} (hν : IsStraightBand n ν M)
    (hA : IsStraightBand n νA (unitRepeat ((K : ℝ), (J : ℝ), 0) fun t =>
      turnBack M x s t₀ t₁ (t₀ - ρ + t)))
    (hB : IsStraightBand n νB (unitRepeat 0 fun t =>
      cutLoop M x s t₀ t₁ (t₀ + ρ + (t₁ - t₀) * t)))
    (hB' : IsStraightBand n νB' (unitRepeat ((K : ℝ), (J : ℝ), 0) fun t =>
      shortcut M x s t₀ t₁ (t₀ - ρ + (1 - (t₁ - t₀)) * t))) :
    ∃ (hd : Disjoint νB.image νB'.image)
      (P P₀ P₁ : _root_.Skein.FramedLink (𝓡 3) (modelKnot n).sphereComplement),
      linkClass ν = Quotient.mk (_root_.Skein.FramedLink.isotopySetoid _ _) P ∧
      linkClass νA = Quotient.mk (_root_.Skein.FramedLink.isotopySetoid _ _) P₀ ∧
      linkClass (νB.union νB' hd) = Quotient.mk (_root_.Skein.FramedLink.isotopySetoid _ _) P₁ ∧
      _root_.Skein.IsSkeinTriple
        (Manifold.Orientation.ofOther (modelKnot n).complementOrientation) P P₀ P₁ := by
  replace hA : IsStraightBand n νA h.backKnot := by
    simpa only [IsSelfCrossing.backKnot, one_mul] using hA
  replace hB : IsStraightBand n νB h.loopKnot := by
    simpa only [IsSelfCrossing.loopKnot, Int.cast_zero, Prod.mk_zero_zero] using hB
  replace hB' : IsStraightBand n νB' h.shortKnot := hB'
  have hd := disjoint_image h hB hB'
  have hδ : δ ≠ 0 := right_ne_zero_of_mul h.window.positive.ne
  obtain ⟨hkA, haA⟩ := h.isStraightKnot_backKnot
  obtain ⟨hkB, haB⟩ := h.isStraightKnot_loopKnot
  obtain ⟨hkB', haB'⟩ := h.isStraightKnot_shortKnot
  obtain ⟨μ, hμ, iμ, sμ⟩ := exists_scaledBand h.knot h.avoids hδ hν
  obtain ⟨μA, hμA, iμA, sμA⟩ := exists_scaledBand hkA haA hδ hA
  obtain ⟨μB, hμB, iμB, sμB⟩ := exists_scaledBand hkB haB hδ hB
  obtain ⟨μB', hμB', iμB', sμB'⟩ := exists_scaledBand hkB' haB' hδ hB'
  have hd' : Disjoint μB.image μB'.image := by rwa [iμB, iμB']
  have hsupp : tangentMap (𝓡 3) (𝓡 3) Subtype.val '' (μB.union μB' hd').support =
      straightFrames n δ (range h.loopKnot ∪ range h.shortKnot) := by
    rw [FramedLink.support_union, image_union, sμB, sμB', straightFrames, straightFrames,
      straightFrames, image_union]
  have hY : Disjoint (periodShifts (M '' farTimes s ρ t₀ t₁))
      (periodShifts (windowPoint x (-1) s δ '' Canon.Skein.modelBox)) := by
    refine disjoint_left.2 ?_
    rintro y ⟨k, l, τ, hτ, e⟩ ⟨k', l', q, hq, e'⟩
    refine h.not_mem_box hτ (k' - k) (l' - l) ?_
    have e1 := congrArg (fun v : ℝ × ℝ × ℝ => v.1) e'
    have e2 := congrArg (fun v : ℝ × ℝ × ℝ => v.2.1) e'
    simp only [windowPoint, Prod.fst_add, Prod.snd_add] at e1 e2
    rw [e]
    simp only [Prod.fst_add, Prod.snd_add, Int.cast_sub]
    constructor
    · rw [show y.1 + (k : ℝ) + ((k' : ℝ) - k) - x.1 = -(s * q 0) by linarith, abs_neg, abs_mul,
        abs_of_pos h.pos]
      exact mul_lt_of_lt_one_right h.pos (hq 0)
    · rw [show y.2.1 + (l : ℝ) + ((l' : ℝ) - l) - x.2.1 = s * q 1 by linarith, abs_mul,
        abs_of_pos h.pos]
      exact mul_lt_of_lt_one_right h.pos (hq 1)
  have hK := isKauffmanTriple h.window sμ sμA hsupp h.periodShifts_range_knot
    h.periodShifts_range_backKnot h.periodShifts_range_shortKnot_union hY
    fun y ⟨k, l, τ, _, e⟩ => by
      have := congrArg (fun v : ℝ × ℝ × ℝ => v.2.2) e
      simp only [Prod.snd_add, add_zero] at this
      rw [← this]
      exact h.knot.time_mem τ
  have hi (L : FramedLink (𝓡 3) (modelKnot n).sphereComplement) :
      Skein.OtherBridge.IsInterior L := fun _ _ => BoundarylessManifold.isInteriorPoint
  obtain ⟨P, P₀, P₁, e, e0, e1, hP⟩ := Skein.OtherBridge.exists_isSkeinTriple_of_isKauffmanTriple
    (Manifold.Orientation.ofOther (modelKnot n).complementOrientation) (hi μ) (hi μA) (hi _) hK
  refine ⟨hd, P, P₀, P₁, ?_, ?_, ?_, hP⟩
  · rw [← e]
    exact (linkClass_eq_of_isIsotopic (isIsotopic_of_isSpaceBand h.knot h.avoids hδ hμ hν)).symm
  · rw [← e0]
    exact (linkClass_eq_of_isIsotopic (isIsotopic_of_isSpaceBand hkA haA hδ hμA hA)).symm
  · rw [← e1]
    have h1 : Disjoint μB.image νB'.image := by rwa [iμB]
    have h2 {L L' : FramedLink (𝓡 3) (modelKnot n).sphereComplement}
        (hL : Disjoint L.image L'.image) : (L.union L' hL).IsIsotopic (L'.union L hL.symm) :=
      FramedLink.isIsotopic_of_support_eq (by
        rw [FramedLink.support_union, FramedLink.support_union, union_comm])
    exact (linkClass_eq_of_isIsotopic (.trans _ _ _
      (isIsotopic_union_scaledField hkB' haB' hδ hμB' hB' hd' h1) (.trans _ _ _ (h2 h1)
        (.trans _ _ _ (isIsotopic_union_scaledField hkB haB hδ hμB hB h1.symm hd.symm)
          (h2 hd.symm))))).symm

end Published3.Links.SelfCrossing
