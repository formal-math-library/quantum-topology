/-
The free loop relation is not a consequence of the Kauffman skein relations in a manifold in two
pieces.
-/
import Canon.Skein.Kauffman
import Canon.Lemmas.Skein.Kauffman.Basic
import Canon.Lemmas.Skein.DisjointSum
import Canon.Lemmas.Skein.EmptyClass
import Canon.Lemmas.Skein.BallExistence
import Canon.Lemmas.Skein.PictureNonempty
import Canon.Lemmas.Skein.RelativeKauffman.SplitRegion

/-!
# A disjoint union of two copies of `ℝ³`

In the Kauffman skein module of a disjoint union `M₁ ⊕ M₂` a coordinate ball lies in one summand,
so the links of a skein or framing relation have the same part in the other summand, and the
property of meeting at most one summand is the same for all of them.  At `a = x = 1` the
functional which is `1` on such links and `0` on the others tells a knot in the first copy of
`ℝ³` from its union with a trivial knot in the second copy, although the constant of the free
loop relation is `1` there.

## Main results

* `Skein.SplitUnion.exists_linearMap`: the functional.
* `Skein.SplitUnion.exists_isTrivialUnion_toReduced_ne`: the two links and their classes.
-/

open scoped Manifold ContDiff

open Set

namespace Skein

namespace SplitUnion

variable {M₁ : Type*} {M₂ : Type*}

/-- The subset `S` of `M₁ ⊕ M₂` meets at most one of the two summands. -/
def OneSummand (S : Set (M₁ ⊕ M₂)) : Prop :=
  S ⊆ range Sum.inl ∨ S ⊆ range Sum.inr

/-- Two subsets which agree outside a set in one summand that both of them meet lie in one
summand together. -/
theorem oneSummand_iff_of_diff_eq {B X Y : Set (M₁ ⊕ M₂)} (hB : OneSummand B)
    (hX : (X ∩ B).Nonempty) (hY : (Y ∩ B).Nonempty) (h : X \ B = Y \ B) :
    OneSummand X ↔ OneSummand Y := by
  have key : ∀ {X Y : Set (M₁ ⊕ M₂)}, (X ∩ B).Nonempty → X \ B = Y \ B → OneSummand X →
      OneSummand Y := by
    intro X Y hX h hXs
    obtain ⟨r, hrX, hrB⟩ := hX
    have hY : Y ⊆ B ∪ X := fun p hp => by
      by_cases hpB : p ∈ B
      · exact Or.inl hpB
      · have : p ∈ Y \ B := ⟨hp, hpB⟩
        rw [← h] at this
        exact Or.inr this.1
    have hdisj : Disjoint (range Sum.inl : Set (M₁ ⊕ M₂)) (range Sum.inr) :=
      isCompl_range_inl_range_inr.disjoint
    rcases hB with hB | hB <;> rcases hXs with hXs | hXs
    · exact Or.inl (hY.trans (union_subset hB hXs))
    · exact (Set.disjoint_left.1 hdisj (hB hrB) (hXs hrX)).elim
    · exact (Set.disjoint_left.1 hdisj (hXs hrX) (hB hrB)).elim
    · exact Or.inr (hY.trans (union_subset hB hXs))
  exact ⟨key hX h, key hY h.symm⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M₁] [ChartedSpace H M₁]
  [TopologicalSpace M₂] [ChartedSpace H M₂] [IsManifold I ∞ M₁] [IsManifold I ∞ M₂]
  {o₁ : Manifold.Orientation I M₁} {o₂ : Manifold.Orientation I M₂}

/-- The image of an oriented coordinate ball lies in one summand. -/
theorem oneSummand_image_standardBall {φ : EuclideanSpace ℝ (Fin 3) → M₁ ⊕ M₂}
    (hφ : IsOrientedBall (o₁.sum o₂) φ) : OneSummand (φ '' standardBall) := by
  rcases hφ.sum_cases with ⟨φ₁, -, rfl⟩ | ⟨φ₂, -, rfl⟩
  · exact Or.inl (by rw [image_comp]; exact image_subset_range _ _)
  · exact Or.inr (by rw [image_comp]; exact image_subset_range _ _)

/-- The four links of a Kauffman quadruple of a disjoint union lie in one summand together. -/
theorem oneSummand_iff_of_isKauffmanQuadruple {Lp Lm L0 Li : FramedLink I (M₁ ⊕ M₂)}
    (h : IsKauffmanQuadruple (o₁.sum o₂) Lp Lm L0 Li) :
    (OneSummand (Lp : Set (M₁ ⊕ M₂)) ↔ OneSummand (Lm : Set (M₁ ⊕ M₂))) ∧
      (OneSummand (Lp : Set (M₁ ⊕ M₂)) ↔ OneSummand (L0 : Set (M₁ ⊕ M₂))) ∧
      (OneSummand (Lp : Set (M₁ ⊕ M₂)) ↔ OneSummand (Li : Set (M₁ ⊕ M₂))) := by
  obtain ⟨φ, hφ, -, -, ep, em, e0, ei, dm, d0, di⟩ := h
  have hB := oneSummand_image_standardBall hφ
  have hne : ∀ {X : Set (M₁ ⊕ M₂)} {P : Set (EuclideanSpace ℝ (Fin 3))},
      X ∩ φ '' standardBall = φ '' P → P.Nonempty → (X ∩ φ '' standardBall).Nonempty :=
    fun h hP => h ▸ hP.image φ
  have hp := hne ep crossingTangle_inter_standardBall_nonempty
  exact ⟨oneSummand_iff_of_diff_eq hB hp
      (hne em SplitRegion.oppositeCrossingTangle_inter_standardBall_nonempty) dm,
    oneSummand_iff_of_diff_eq hB hp (hne e0 zeroSmoothing_inter_standardBall_nonempty) d0,
    oneSummand_iff_of_diff_eq hB hp (hne ei inftySmoothing_inter_standardBall_nonempty) di⟩

/-- The two links of a twist of the framing in a disjoint union lie in one summand together. -/
theorem oneSummand_iff_of_isFramingTwist {L L' : FramedLink I (M₁ ⊕ M₂)}
    (h : IsFramingTwist (o₁.sum o₂) L L') :
    OneSummand (L : Set (M₁ ⊕ M₂)) ↔ OneSummand (L' : Set (M₁ ⊕ M₂)) := by
  obtain ⟨φ, hφ, -, e, e', d⟩ := h
  refine oneSummand_iff_of_diff_eq (oneSummand_image_standardBall hφ) ?_ ?_ d
  · rw [e]
    exact (strip_inter_standardBall_nonempty flatStrip_zero).image φ
  · rw [e']
    exact (strip_inter_standardBall_nonempty SplitRegion.twistedStrip_zero).image φ

/-- A trivial framed knot of a disjoint union lies in one summand. -/
theorem oneSummand_of_isTrivialKnot {T : FramedLink I (M₁ ⊕ M₂)}
    (h : IsTrivialKnot (o₁.sum o₂) T) : OneSummand (T : Set (M₁ ⊕ M₂)) := by
  obtain ⟨φ, hφ, hT⟩ := isTrivialKnot_iff.1 h
  have hsub : (T : Set (M₁ ⊕ M₂)) ⊆ φ '' standardBall :=
    hT ▸ image_mono standardAnnulus_subset_standardBall
  exact (oneSummand_image_standardBall hφ).imp hsub.trans hsub.trans

/-- Isotopic framed links of a disjoint union lie in one summand together. -/
theorem oneSummand_iff_of_isotopic [T2Space M₁] [T2Space M₂] {L L' : FramedLink I (M₁ ⊕ M₂)}
    (h : L.IsotopicB L') :
    OneSummand (L : Set (M₁ ⊕ M₂)) ↔ OneSummand (L' : Set (M₁ ⊕ M₂)) := by
  have key : ∀ K : FramedLink I (M₁ ⊕ M₂), OneSummand (K : Set (M₁ ⊕ M₂)) ↔
      (K.inlPart : Set M₁) = ∅ ∨ (K.inrPart : Set M₂) = ∅ := fun K => by
    simp only [OneSummand, FramedLink.coe_inlPart, FramedLink.coe_inrPart, preimage_eq_empty_iff,
      ← subset_compl_iff_disjoint_right, compl_range_inl, compl_range_inr]
    exact or_comm
  rw [key, key, FramedLink.IsotopicB.coe_eq_empty_iff h.inlPart,
    FramedLink.IsotopicB.coe_eq_empty_iff h.inrPart]

variable (R : Type*) [CommRing R]

/-- For `a = x = 1` there is a linear functional on the Kauffman skein module of a disjoint union
which is `1` on the links in one summand and `0` on the others. -/
theorem exists_linearMap [T2Space M₁] [T2Space M₂] :
    ∃ Φ : KauffmanSkeinModule (o₁.sum o₂) R 1 1 →ₗ[R] R, ∀ L : FramedLink I (M₁ ⊕ M₂),
      (OneSummand (L : Set (M₁ ⊕ M₂)) →
          Φ (kauffmanSkeinModule.toReduced (o₁.sum o₂) R 1 1 L) = 1) ∧
        (¬OneSummand (L : Set (M₁ ⊕ M₂)) →
          Φ (kauffmanSkeinModule.toReduced (o₁.sum o₂) R 1 1 L) = 0) := by
  classical
  obtain ⟨Ψ, hΨ, -⟩ := KauffmanLinkModule.existsUnique_linearMap (o₁.sum o₂) R 1 1
    (fun L : FramedLink I (M₁ ⊕ M₂) => if OneSummand (L : Set (M₁ ⊕ M₂)) then (1 : R) else 0)
    (fun L L' h => if_congr (oneSummand_iff_of_isotopic h) rfl rfl)
    (fun Lp Lm L0 Li h => by
      obtain ⟨hm, h0, hi⟩ := oneSummand_iff_of_isKauffmanQuadruple h
      simp only [← hm, ← h0, ← hi, Units.val_one, one_smul])
    (fun L L' h => by
      simp only [← oneSummand_iff_of_isFramingTwist h, Units.val_one, one_smul])
  have hker : KauffmanLinkModule.emptyLinkRelations (o₁.sum o₂) R 1 1 ≤ LinearMap.ker Ψ := by
    refine Submodule.span_le.2 ?_
    rintro r ⟨T, hT, rfl⟩
    have he : OneSummand ((∅ : FramedLink I (M₁ ⊕ M₂)) : Set (M₁ ⊕ M₂)) :=
      Or.inl (by rw [FramedLink.coe_empty]; exact empty_subset _)
    rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, map_smul, map_smul, hΨ, hΨ, if_pos he,
      if_pos (oneSummand_of_isTrivialKnot hT)]
    simp
  refine ⟨(KauffmanLinkModule.emptyLinkRelations (o₁.sum o₂) R 1 1).liftQ Ψ hker, fun L => ?_⟩
  exact ⟨fun h => (hΨ L).trans (if_pos h), fun h => (hΨ L).trans (if_neg h)⟩

/-- **A trivial component in the other piece.**  In the disjoint union of two copies of `ℝ³` the
standard flat annulus of the first copy and its union with the standard flat annulus of the
second are framed links, the second the union of the first with a trivial framed knot, with
different classes in the Kauffman skein module at `a = x = 1` over a nontrivial ring. -/
theorem exists_isTrivialUnion_toReduced_ne [Nontrivial R] :
    ∃ L L' : FramedLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        (EuclideanSpace ℝ (Fin 3) ⊕ EuclideanSpace ℝ (Fin 3)),
      (L : Set (EuclideanSpace ℝ (Fin 3) ⊕ EuclideanSpace ℝ (Fin 3))) =
          Sum.inl '' standardAnnulus ∧
        (L' : Set (EuclideanSpace ℝ (Fin 3) ⊕ EuclideanSpace ℝ (Fin 3))) =
          Sum.inl '' standardAnnulus ∪ Sum.inr '' standardAnnulus ∧
        IsTrivialUnion
          ((Manifold.Orientation.euclidean 3).sum (Manifold.Orientation.euclidean 3)) L L' ∧
        kauffmanSkeinModule.toReduced
            ((Manifold.Orientation.euclidean 3).sum (Manifold.Orientation.euclidean 3)) R 1 1 L' ≠
          kauffmanSkeinModule.toReduced
            ((Manifold.Orientation.euclidean 3).sum (Manifold.Orientation.euclidean 3)) R 1 1 L := by
  set o := Manifold.Orientation.euclidean 3 with ho
  obtain ⟨T, hT, -⟩ := exists_isTrivialUnion_empty (isOrientedBall_id)
  rw [image_id] at hT
  have hunion := fun K : FramedLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) =>
    FramedLink.exists_coe_eq_image_union_image
      (o := o) (o' := o.sum o) (o₂ := o) ContMDiff.inl Sum.inl_injective
      (Manifold.Orientation.preserves_inl o o) ContMDiff.inr Sum.inr_injective
      (Manifold.Orientation.preserves_inr o o) isCompl_range_inl_range_inr.disjoint T K
  obtain ⟨L, hL⟩ := hunion ∅
  obtain ⟨L', hL'⟩ := hunion T
  rw [FramedLink.coe_empty, image_empty, union_empty, hT] at hL
  rw [hT] at hL'
  have hball : IsOrientedBall (o.sum o)
      (Sum.inr : EuclideanSpace ℝ (Fin 3) →
        EuclideanSpace ℝ (Fin 3) ⊕ EuclideanSpace ℝ (Fin 3)) :=
    ⟨ContMDiff.inr, Manifold.Orientation.preserves_inr o o, Sum.inr_injective.injOn⟩
  refine ⟨L, L', hL, hL', ⟨Sum.inr, hball, ?_, by rw [hL', hL]⟩, fun heq => ?_⟩
  · rw [hL]
    exact isCompl_range_inl_range_inr.disjoint.symm.mono (image_subset_range _ _)
      (image_subset_range _ _)
  obtain ⟨Φ, hΦ⟩ := exists_linearMap (o₁ := o) (o₂ := o) R
  have h1 := (hΦ L).1 (Or.inl (hL ▸ image_subset_range _ _))
  obtain ⟨p, hp⟩ := standardAnnulus_nonempty
  have h0 := (hΦ L').2 (by
    rw [hL']
    rintro (h | h)
    · obtain ⟨q, hq⟩ := h (Or.inr ⟨p, hp, rfl⟩)
      exact Sum.inl_ne_inr hq
    · obtain ⟨q, hq⟩ := h (Or.inl ⟨p, hp, rfl⟩)
      exact Sum.inr_ne_inl hq)
  rw [heq, h1] at h0
  exact one_ne_zero h0

end SplitUnion

end Skein
