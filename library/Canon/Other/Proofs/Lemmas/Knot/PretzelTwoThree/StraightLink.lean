import Canon.Other.Proofs.Lemmas.Knot.PretzelTwoThree.CurledLoop
import Canon.Other.Proofs.Lemmas.Knot.PretzelTwoThree.StraightChart
import Canon.Other.Proofs.Lemmas.Skein.FramedLinkSupport

/-!
# Links given by sets of straight coordinates

A link of the complement of the model knot whose framed points are those of a set of straight
coordinates, framed along the time, is determined up to isotopy by the set; so the set has a class
in the skein module. A knot of such a link may be moved through any family that misses the others.

## Main definitions

* `Canon.PretzelTwoThree.IsStraightLink`, `Canon.PretzelTwoThree.IsStraightSet`
* `Canon.PretzelTwoThree.straightClass`

## Main results

* `Canon.PretzelTwoThree.straightClass_union_eq_of_family`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.PretzelTwoThree

/-- The framed points of the link are those of the coordinates `X`, framed along the time. -/
def IsStraightLink (n : ℤ) (L : FramedLink (𝓡 3) (modelKnot n).sphereComplement)
    (X : Set (ℝ × ℝ × ℝ)) : Prop :=
  tangentMap (𝓡 3) (𝓡 3) Subtype.val '' L.support = straightFrames n 1 X

/-- Coordinates between the top and the bottom whose framed points form a link. -/
def IsStraightSet (n : ℤ) (X : Set (ℝ × ℝ × ℝ)) : Prop :=
  (∀ x ∈ X, x.2.2 ∈ Icc (3 / 20 : ℝ) (9 / 20)) ∧ ∃ L, IsStraightLink n L X

open Classical in
/-- The class of the link with the coordinates `X`, zero if there is none. -/
def straightClass (n : ℤ) (R : Type*) [CommRing R] (A : Rˣ) (X : Set (ℝ × ℝ × ℝ)) :
    SkeinModule (modelKnot n).complementOrientation R A :=
  if h : ∃ L, IsStraightLink n L X then SkeinModule.mk _ R A h.choose else 0

variable {n : ℤ} {X Y : Set (ℝ × ℝ × ℝ)}
  {L L' : FramedLink (𝓡 3) (modelKnot n).sphereComplement}

lemma IsStraightLink.isIsotopic (h : IsStraightLink n L X) (h' : IsStraightLink n L' X) :
    L.IsIsotopic L' :=
  FramedLink.isIsotopic_of_support_eq <| (injective_tangentMap (I := 𝓡 3) (J := 𝓡 3)
    (f := (Subtype.val : (modelKnot n).sphereComplement → SphereThree)) Subtype.val_injective
    (Knot.injective_mfderiv_val _)).image_injective (h.trans h'.symm)

theorem straightClass_eq (h : IsStraightLink n L X) {R : Type*} [CommRing R] (A : Rˣ) :
    straightClass n R A X = SkeinModule.mk (modelKnot n).complementOrientation R A L := by
  classical
  have he : ∃ L, IsStraightLink n L X := ⟨L, h⟩
  rw [straightClass, dif_pos he]
  exact SkeinModule.mk_eq_mk_of_isIsotopic (he.choose_spec.isIsotopic h)

/-- The class only sees the coordinates up to periods. -/
theorem straightClass_congr (h : periodShifts X = periodShifts Y) {R : Type*} [CommRing R]
    (A : Rˣ) : straightClass n R A X = straightClass n R A Y := by
  have e : straightFrames n 1 X = straightFrames n 1 Y := by
    rw [← straightFrames_periodShifts (n := n) (δ := 1) X, h, straightFrames_periodShifts]
  by_cases hX : ∃ L, IsStraightLink n L X
  · obtain ⟨L, hL⟩ := hX
    rw [straightClass_eq hL, straightClass_eq (show IsStraightLink n L Y from hL.trans e)]
  · have hY : ¬∃ L, IsStraightLink n L Y := fun ⟨L, hL⟩ => hX ⟨L, hL.trans e.symm⟩
    simp [straightClass, dif_neg hX, dif_neg hY]

lemma IsStraightBand.isStraightLink {c : ℝ → ℝ × ℝ × ℝ} (h : IsStraightBand n L c) :
    IsStraightLink n L (range c) := by
  rw [IsStraightLink, Knot.IsSpaceBand.image_support h, straightFrames, ← range_comp]
  exact congrArg range (funext fun t => by simp only [comp_apply, one_smul])

lemma IsStraightLink.union (h : IsStraightLink n L X) (h' : IsStraightLink n L' Y)
    (hd : Disjoint L.image L'.image) : IsStraightLink n (L.union L' hd) (X ∪ Y) := by
  rw [IsStraightLink, FramedLink.support_union, image_union, h, h', straightFrames,
    straightFrames, straightFrames, image_union]

lemma isStraightLink_emptyLink :
    IsStraightLink n (FramedLink.emptyLink (𝓡 3) (modelKnot n).sphereComplement) ∅ := by
  simp [IsStraightLink, straightFrames, FramedLink.support, FramedLink.emptyLink]

lemma isStraightSet_empty : IsStraightSet n ∅ := ⟨by simp, _, isStraightLink_emptyLink⟩

lemma IsStraightLink.image_val (h : IsStraightLink n L X) :
    Subtype.val '' L.image = (fun y => toSphereThree (straightPoint n y)) '' X := by
  have e := congrArg (Bundle.TotalSpace.proj '' ·) (id h : _ = _)
  simp only [straightFrames, image_image] at e
  simp only [FramedLink.image, image_image]
  exact e

/-- A point with other coordinates is off the link. -/
lemma IsStraightLink.ne (h : IsStraightLink n L X)
    (hX : ∀ x ∈ X, x.2.2 ∈ Icc (3 / 20 : ℝ) (9 / 20)) {y : ℝ × ℝ × ℝ}
    (hy : y.2.2 ∈ Icc (3 / 20 : ℝ) (9 / 20)) (hy' : y ∉ periodShifts X)
    {p : (modelKnot n).sphereComplement} (hp : p ∈ L.image) :
    toSphereThree (straightPoint n y) ≠ p.1 := fun e => by
  obtain ⟨x, hx, hxp⟩ := h.image_val.le (mem_image_of_mem _ hp)
  obtain ⟨ht, k, l, hk, hl⟩ :=
    eq_of_straightPoint_eq (hX x hx) hy (toSphereThree_injective (hxp.trans e.symm))
  exact hy' ⟨k, l, by
    rwa [show y + ((k : ℝ), (l : ℝ), (0 : ℝ)) = x from
      Prod.ext hk.symm (Prod.ext hl.symm (by simpa using ht.symm))]⟩

lemma IsStraightSet.union (h : IsStraightSet n X) (h' : IsStraightSet n Y)
    (hd : Disjoint (periodShifts X) Y) : IsStraightSet n (X ∪ Y) := by
  obtain ⟨hX, L, hL⟩ := h
  obtain ⟨hY, L', hL'⟩ := h'
  refine ⟨fun x hx => hx.elim (hX x) (hY x), _, hL.union hL' (disjoint_left.2 fun p hp hp' => ?_)⟩
  obtain ⟨y, hy, hyp⟩ := hL'.image_val.le (mem_image_of_mem _ hp')
  exact hL.ne hX (hY y hy) (disjoint_right.1 hd hy) hp hyp

lemma IsStraightKnot.isStraightSet {c : ℝ → ℝ × ℝ × ℝ} (h : IsStraightKnot c)
    (ha : AvoidsSides c) : IsStraightSet n (range c) := by
  obtain ⟨ν, hν⟩ := exists_isStraightBand (n := n) h ha
  exact ⟨forall_mem_range.2 h.time_mem, ν, hν.isStraightLink⟩

/-- A family of knots that misses the rest of a straight link keeps its class. -/
theorem straightClass_union_eq_of_family (hX : IsStraightSet n X) (c : ℝ × ℝ → ℝ × ℝ × ℝ)
    (hc : ContDiff ℝ ∞ c) (hknot : ∀ s ∈ Icc (0 : ℝ) 1, IsStraightKnot fun t => c (s, t))
    (havoid : ∀ s ∈ Icc (0 : ℝ) 1, AvoidsSides fun t => c (s, t))
    (hd : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t, c (s, t) ∉ periodShifts X) {R : Type*} [CommRing R]
    (A : Rˣ) :
    straightClass n R A (X ∪ range fun t => c (0, t)) =
      straightClass n R A (X ∪ range fun t => c (1, t)) := by
  obtain ⟨hXt, L, hL⟩ := hX
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  obtain ⟨μ, hμ⟩ := exists_isStraightBand (n := n) (hknot 0 h0) (havoid 0 h0)
  obtain ⟨μ', hμ'⟩ := exists_isStraightBand (n := n) (hknot 1 h1) (havoid 1 h1)
  have miss : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t, ∀ p ∈ L.image,
      toSphereThree (straightPoint n (c (s, t))) ≠ p.1 := fun s hs t p hp =>
    hL.ne hXt ((hknot s hs).time_mem t) (hd s hs t) hp
  have hd₀ : Disjoint L.image μ.image := Knot.IsSpaceBand.disjoint hμ (miss 0 h0)
  have hd₁ : Disjoint L.image μ'.image := Knot.IsSpaceBand.disjoint hμ' (miss 1 h1)
  rw [straightClass_eq (hL.union hμ.isStraightLink hd₀),
    straightClass_eq (hL.union hμ'.isStraightLink hd₁)]
  exact SkeinModule.mk_eq_mk_of_isIsotopic <| (modelKnot n).isIsotopic_union_of_family
    (fun x => straightPoint n (c x)) (fun x => straightField n (c x))
    (contDiff_straightPoint.comp hc)
    (((contDiff_straightPoint.fderiv_right le_rfl).clm_apply contDiff_const).comp hc)
    (fun u hu => (hknot u hu).isSpaceKnot)
    (fun u hu t => straightPoint_notMem (havoid u hu) ((hknot u hu).time_mem t))
    miss hμ hμ' hd₀ hd₁

end Canon.PretzelTwoThree

end
