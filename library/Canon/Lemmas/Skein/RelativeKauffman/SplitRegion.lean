/-
The relative Kauffman skein module of the complement of a plane: a trivial component beyond the
plane is not removed.
-/
import Canon.Lemmas.Skein.RelativeKauffman.Basic
import Canon.Lemmas.Skein.RelativeKauffman.Cylinder.Defs
import Canon.Lemmas.Skein.PictureNonempty
import Canon.Lemmas.Skein.OrientedBall
import Canon.Lemmas.Skein.RelativeClosed
import Canon.Lemmas.Skein.Stack
import Canon.Lemmas.Manifold.Orientation.EuclideanBasis

/-!
# A region in two pieces

In the relative Kauffman skein module only the empty link is tied to the trivial framed knot.
In the complement of the plane `x = 4` of `ℝ³`, a region in two pieces, a trivial framed knot in
one piece and its union with a trivial framed knot in the other piece have different classes for
`a = x = 1`, although the factor of a trivial component is `1` there: the relation removing a
trivial component does not hold in the relative Kauffman skein module of this region.

The two classes are told apart by the linear functional which is `1` on the links lying on one
side of the plane and `0` on the others.  A connected subset of the region lies on one side; so
the links of an isotopy, and the links of a relation, which differ in a coordinate ball only,
lie on one side together.

## Main results

* `Skein.SplitRegion.oneSided_of_isPreconnected`: connected subsets of the region lie on one
  side of the plane.
* `Skein.SplitRegion.exists_linearMap`: the functional.
* `Skein.SplitRegion.exists_isRelTrivialUnion_mk_ne`: the two links and their classes.
-/

open scoped Manifold ContDiff

open Set

namespace Skein

namespace SplitRegion

open RelKauffmanCylinder (E3)

/-- The complement of the plane `x = 4` in `ℝ³`: two open half-spaces. -/
abbrev region : Set E3 := {p | p 0 ≠ 4}

/-- The subset `S` of `ℝ³` lies on one side of the plane `x = 4`. -/
def OneSided (S : Set E3) : Prop := (∀ p ∈ S, p 0 < 4) ∨ ∀ p ∈ S, 4 < p 0

/-- The first coordinate is continuous. -/
theorem continuous_coord : Continuous fun p : E3 => p 0 := by
  fun_prop

/-- The region is its own interior. -/
theorem interior_region : interior region = region :=
  (isOpen_ne_fun continuous_coord continuous_const).interior_eq

/-- A subset of a set on one side of the plane lies on one side. -/
theorem OneSided.mono {S T : Set E3} (h : OneSided T) (hST : S ⊆ T) : OneSided S :=
  h.imp (fun h p hp => h p (hST hp)) fun h p hp => h p (hST hp)

/-- A preconnected subset of the region lies on one side of the plane. -/
theorem oneSided_of_isPreconnected {S : Set E3} (hS : IsPreconnected S) (hN : S ⊆ region) :
    OneSided S := by
  by_contra h
  simp only [OneSided, not_or, not_forall, not_lt] at h
  obtain ⟨⟨p, hp, hp4⟩, q, hq, hq4⟩ := h
  have hmem : (4 : ℝ) ∈ Icc (q 0) (p 0) := ⟨hq4, hp4⟩
  obtain ⟨r, hr, hr4⟩ := hS.intermediate_value hq hp continuous_coord.continuousOn hmem
  exact hN hr hr4

/-- A coordinate ball in the region lies on one side of the plane. -/
theorem oneSided_image_standardBall {φ : E3 → E3}
    (hφ : IsOrientedBall (Manifold.Orientation.euclidean 3) φ)
    (hN : φ '' standardBall ⊆ interior region) : OneSided (φ '' standardBall) := by
  have hconv : Convex ℝ standardBall := by
    intro p hp q hq a c ha hc hac k
    have h1 := hp k
    have h2 := hq k
    rw [abs_le] at h1 h2 ⊢
    have e : (a • p + c • q) k = a * p k + c * q k := by simp
    rw [e]
    constructor <;> nlinarith
  exact oneSided_of_isPreconnected
    (hconv.isPreconnected.image _ hφ.1.continuous.continuousOn) (hN.trans interior_subset)

/-- Two subsets which agree outside a set on one side of the plane that both of them meet lie on
one side of the plane together. -/
theorem oneSided_iff_of_diff_eq {B X Y : Set E3} (hB : OneSided B) (hX : (X ∩ B).Nonempty)
    (hY : (Y ∩ B).Nonempty) (h : X \ B = Y \ B) : OneSided X ↔ OneSided Y := by
  have key : ∀ {X Y : Set E3}, (X ∩ B).Nonempty → X \ B = Y \ B → OneSided X → OneSided Y := by
    intro X Y hX h hXs
    obtain ⟨r, hrX, hrB⟩ := hX
    have hY : ∀ p ∈ Y, p ∈ B ∨ p ∈ X := fun p hp => by
      by_cases hpB : p ∈ B
      · exact Or.inl hpB
      · have : p ∈ Y \ B := ⟨hp, hpB⟩
        rw [← h] at this
        exact Or.inr this.1
    rcases hB with hB | hB <;> rcases hXs with hXs | hXs
    · exact Or.inl fun p hp => (hY p hp).elim (hB p) (hXs p)
    · exact absurd (hB r hrB) (not_lt.2 (hXs r hrX).le)
    · exact absurd (hB r hrB) (not_lt.2 (hXs r hrX).le)
    · exact Or.inr fun p hp => (hY p hp).elim (hB p) (hXs p)
  exact ⟨key hX h, key hY h.symm⟩

/-- Relative links of the region without framed points which are joined by an isotopy of bands
lie on one side of the plane together: each band sweeps out a connected set during the isotopy. -/
theorem oneSided_iff_of_relBandIsotopic {ξ : Fin 0 → ℝ → E3} {L L' : Set E3}
    (h : Directed.RelBandIsotopic 𝓘(ℝ, E3) region ξ L L') : OneSided L ↔ OneSided L' := by
  obtain ⟨n, m, b, a, hb, -, hparam, rfl, rfl⟩ := h
  have harc : ∀ u ∈ Icc (0 : ℝ) 1, arcSet (a u) = ∅ := by
    intro u hu
    ext p
    simp only [arcSet, mem_ofPred_eq, mem_empty_iff_false, iff_false]
    rintro ⟨j, -⟩
    obtain ⟨i, -⟩ := (hparam u hu).2.2.2.2.2.2.2.1 j
    exact i.elim0
  rw [harc 0 ⟨le_refl 0, zero_le_one⟩, harc 1 ⟨zero_le_one, le_refl 1⟩, union_empty, union_empty]
  have htrack : ∀ i, OneSided ((fun q : ℝ × ℝ × ℝ => b q.1 i q.2) ''
      (Icc (0 : ℝ) 1 ×ˢ ((univ : Set ℝ) ×ˢ Icc (-1 : ℝ) 1))) := by
    intro i
    refine oneSided_of_isPreconnected (IsPreconnected.image ?_ _ (hb i).continuous.continuousOn) ?_
    · exact ((convex_Icc (0 : ℝ) 1).prod (convex_univ.prod (convex_Icc (-1 : ℝ) 1))).isPreconnected
    · rintro _ ⟨⟨u, s, t⟩, ⟨hu, -, ht⟩, rfl⟩
      exact interior_subset ((hparam u hu).2.1 i s t (abs_le.2 ht))
  have hmem : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i s t, |t| ≤ 1 → b u i (s, t) ∈
      (fun q : ℝ × ℝ × ℝ => b q.1 i q.2) ''
        (Icc (0 : ℝ) 1 ×ˢ ((univ : Set ℝ) ×ˢ Icc (-1 : ℝ) 1)) :=
    fun u hu i s t ht => ⟨(u, s, t), ⟨hu, mem_univ s, abs_le.1 ht⟩, rfl⟩
  have key : ∀ u ∈ Icc (0 : ℝ) 1, OneSided (bandSet (b u)) ↔
      ((∀ i, ∀ p ∈ (fun q : ℝ × ℝ × ℝ => b q.1 i q.2) ''
        (Icc (0 : ℝ) 1 ×ˢ ((univ : Set ℝ) ×ˢ Icc (-1 : ℝ) 1)), p 0 < 4) ∨
      ∀ i, ∀ p ∈ (fun q : ℝ × ℝ × ℝ => b q.1 i q.2) ''
        (Icc (0 : ℝ) 1 ×ˢ ((univ : Set ℝ) ×ˢ Icc (-1 : ℝ) 1)), 4 < p 0) := by
    intro u hu
    have h0 : ∀ i, b u i (0, 0) ∈ bandSet (b u) := fun i => ⟨i, 0, 0, by simp, rfl⟩
    constructor
    · rintro (hl | hr)
      · refine Or.inl fun i => (htrack i).resolve_right fun hr => ?_
        exact absurd (hl _ (h0 i)) (not_lt.2 (hr _ (hmem u hu i 0 0 (by simp))).le)
      · refine Or.inr fun i => (htrack i).resolve_left fun hl => ?_
        exact absurd (hl _ (hmem u hu i 0 0 (by simp))) (not_lt.2 (hr _ (h0 i)).le)
    · rintro (hl | hr)
      · refine Or.inl ?_
        rintro _ ⟨i, s, t, ht, rfl⟩
        exact hl i _ (hmem u hu i s t ht)
      · refine Or.inr ?_
        rintro _ ⟨i, s, t, ht, rfl⟩
        exact hr i _ (hmem u hu i s t ht)
  rw [key 0 ⟨le_refl 0, zero_le_one⟩, key 1 ⟨zero_le_one, le_refl 1⟩]

/-- The part of a subset in a ball which is the image of a picture that is not empty is not
empty. -/
theorem inter_image_nonempty {X : Set E3} {φ : E3 → E3} {P : Set E3}
    (h : X ∩ φ '' standardBall = φ '' P) (hP : P.Nonempty) : (X ∩ φ '' standardBall).Nonempty := by
  rw [h]
  exact hP.image φ

/-- The standard crossing with the other strand on top meets the standard ball. -/
theorem oppositeCrossingTangle_inter_standardBall_nonempty :
    (oppositeCrossingTangle ∩ standardBall).Nonempty := by
  refine ⟨!₂[3, 0, 0], Or.inl ⟨by simp, ?_⟩, fun k => ?_⟩
  · have h : hill 3 = 0 := by
      unfold hill
      exact Real.smoothTransition.zero_of_nonpos (by norm_num)
    simp [h]
  · fin_cases k <;> simp

/-- The twisted strip passes through the origin. -/
theorem twistedStrip_zero : twistedStrip (0, 0) = 0 := by
  ext k
  fin_cases k <;> simp [twistedStrip]

/-- The four links of a Kauffman quadruple in the region lie on one side of the plane
together. -/
theorem oneSided_iff_of_isRelKauffmanQuadruple {ξ : Fin 0 → ℝ → E3} {Lp Lm L0 Li : Set E3}
    (h : Directed.IsRelKauffmanQuadruple (Manifold.Orientation.euclidean 3) region ξ Lp Lm L0 Li) :
    (OneSided Lp ↔ OneSided Lm) ∧ (OneSided Lp ↔ OneSided L0) ∧ (OneSided Lp ↔ OneSided Li) := by
  obtain ⟨-, -, φ, hφ, hφN, -, -, ep, em, e0, ei, dm, d0, di⟩ := h
  have hB := oneSided_image_standardBall hφ hφN
  have hp := inter_image_nonempty ep crossingTangle_inter_standardBall_nonempty
  exact ⟨oneSided_iff_of_diff_eq hB hp
      (inter_image_nonempty em oppositeCrossingTangle_inter_standardBall_nonempty) dm,
    oneSided_iff_of_diff_eq hB hp
      (inter_image_nonempty e0 zeroSmoothing_inter_standardBall_nonempty) d0,
    oneSided_iff_of_diff_eq hB hp
      (inter_image_nonempty ei inftySmoothing_inter_standardBall_nonempty) di⟩

/-- The two links of a twist of the framing in the region lie on one side of the plane
together. -/
theorem oneSided_iff_of_isRelFramingTwist {ξ : Fin 0 → ℝ → E3} {L L' : Set E3}
    (h : Directed.IsRelFramingTwist (Manifold.Orientation.euclidean 3) region ξ L L') :
    OneSided L ↔ OneSided L' := by
  obtain ⟨-, φ, hφ, hφN, -, e, e', d⟩ := h
  exact oneSided_iff_of_diff_eq (oneSided_image_standardBall hφ hφN)
    (inter_image_nonempty e (strip_inter_standardBall_nonempty flatStrip_zero))
    (inter_image_nonempty e' (strip_inter_standardBall_nonempty twistedStrip_zero)) d

/-- A trivial framed knot in the region lies on one side of the plane. -/
theorem oneSided_of_isRelTrivialUnion_empty {ξ : Fin 0 → ℝ → E3} {T : Set E3}
    (h : Directed.IsRelTrivialUnion (Manifold.Orientation.euclidean 3) region ξ ∅ T) :
    OneSided T := by
  obtain ⟨-, -, φ, hφ, hφN, -, e⟩ := h
  rw [e, empty_union]
  exact (oneSided_image_standardBall hφ hφN).mono (image_mono standardAnnulus_subset_standardBall)

variable (R : Type*) [CommRing R]

/-- For `a = x = 1` there is a linear functional on the relative Kauffman skein module of the
region without framed points which is `1` on the links on one side of the plane and `0` on the
others. -/
theorem exists_linearMap (ξ : Fin 0 → ℝ → E3) :
    ∃ Φ : Directed.RelKauffmanSkeinModule (Manifold.Orientation.euclidean 3) region ξ R 1 1 →ₗ[R] R,
      ∀ L : Directed.RelLink 𝓘(ℝ, E3) region ξ,
        (OneSided L.1 → Φ (Directed.RelKauffmanSkeinModule.mk _ region ξ R 1 1 L) = 1) ∧
        (¬ OneSided L.1 → Φ (Directed.RelKauffmanSkeinModule.mk _ region ξ R 1 1 L) = 0) := by
  classical
  obtain ⟨Φ, hΦ, -⟩ := Directed.RelKauffmanSkeinModule.existsUnique_linearMap
    (Manifold.Orientation.euclidean 3) region ξ R 1 1
    (fun L : Directed.RelLink 𝓘(ℝ, E3) region ξ => if OneSided L.1 then (1 : R) else 0)
    (fun L L' h => if_congr (oneSided_iff_of_relBandIsotopic h) rfl rfl)
    (fun Lp Lm L0 Li h => by
      obtain ⟨hm, h0, hi⟩ := oneSided_iff_of_isRelKauffmanQuadruple h
      simp only [← hm, ← h0, ← hi, Units.val_one, one_smul])
    (fun L L' h => by
      simp only [← oneSided_iff_of_isRelFramingTwist h, Units.val_one, one_smul])
    (fun L T hL h => by
      have hT : OneSided T.1 := oneSided_of_isRelTrivialUnion_empty (hL ▸ h)
      have hE : OneSided L.1 := by
        rw [hL]
        exact Or.inl fun p hp => absurd hp (notMem_empty p)
      simp [hT, hE])
  exact ⟨Φ, fun L => ⟨fun h => by rw [hΦ, if_pos h], fun h => by rw [hΦ, if_neg h]⟩⟩

/-- A point of the standard ball lies on the left of the plane. -/
theorem lt_four_of_mem_standardBall {p : E3} (hp : p ∈ standardBall) : p 0 < 4 :=
  lt_of_le_of_lt ((le_abs_self _).trans (hp 0)) (by norm_num)

/-- A point of the standard ball moved by `8` along the first axis lies on the right of the
plane. -/
theorem four_lt_add_of_mem_standardBall {p : E3} (hp : p ∈ standardBall) :
    4 < (EuclideanSpace.single (0 : Fin 3) (8 : ℝ) + p) 0 := by
  have h := (abs_le.1 (hp 0)).1
  have e : (EuclideanSpace.single (0 : Fin 3) (8 : ℝ) + p) 0 = 8 + p 0 := by simp
  rw [e]
  linarith

/-- The translation by `8` along the first axis is an oriented coordinate ball. -/
theorem isOrientedBall_add :
    IsOrientedBall (Manifold.Orientation.euclidean 3)
      (fun p : E3 => EuclideanSpace.single (0 : Fin 3) (8 : ℝ) + p) :=
  ⟨contMDiff_const.add contMDiff_id, Manifold.Orientation.euclidean_preserves_add_left _,
    (add_right_injective _).injOn⟩

/-- **A trivial component beyond the plane.**  In the complement of the plane `x = 4` of `ℝ³`,
without framed points, the standard flat annulus `T` and its union `T'` with its translate by
`8` along the first axis are relative framed links, `T'` is the union of `T` with a trivial
framed knot, and for `a = x = 1`, where a trivial component has the factor `1`, the classes of
`T'` and of `T` in the relative Kauffman skein module over a nontrivial ring are different. -/
theorem exists_isRelTrivialUnion_mk_ne [Nontrivial R] (ξ : Fin 0 → ℝ → E3) :
    ∃ L L' : Directed.RelLink 𝓘(ℝ, E3) {p : E3 | p 0 ≠ 4} ξ,
      L.1 = standardAnnulus ∧
      L'.1 = standardAnnulus ∪
        (fun p : E3 => EuclideanSpace.single (0 : Fin 3) (8 : ℝ) + p) '' standardAnnulus ∧
      Directed.IsRelTrivialUnion (Manifold.Orientation.euclidean 3) {p : E3 | p 0 ≠ 4} ξ L.1 L'.1 ∧
        Directed.RelKauffmanSkeinModule.mk (Manifold.Orientation.euclidean 3)
          {p : E3 | p 0 ≠ 4} ξ R 1 1
            L' ≠
          Directed.RelKauffmanSkeinModule.mk (Manifold.Orientation.euclidean 3)
            {p : E3 | p 0 ≠ 4} ξ R 1 1
            L := by
  have hb₀ := isBandFamily_tiltedBand 0
  have hb₁ := SkeinModule.isBandFamily_comp_tiltedBand isOrientedBall_add 0
  have hset₁ : bandSet (fun _ : Fin 1 => fun p =>
      EuclideanSpace.single (0 : Fin 3) (8 : ℝ) + tiltedBand 0 p) =
      (fun p : E3 => EuclideanSpace.single (0 : Fin 3) (8 : ℝ) + p) '' standardAnnulus := by
    rw [bandSet_comp (fun p : E3 => EuclideanSpace.single (0 : Fin 3) (8 : ℝ) + p)
      fun _ : Fin 1 => tiltedBand 0, bandSet_tiltedBand_zero]
  have hball : (fun p : E3 => EuclideanSpace.single (0 : Fin 3) (8 : ℝ) + p) '' standardBall ⊆
      interior region := by
    rw [interior_region]
    rintro _ ⟨p, hp, rfl⟩
    exact (four_lt_add_of_mem_standardBall hp).ne'
  have hdisj : Disjoint ((fun p : E3 => EuclideanSpace.single (0 : Fin 3) (8 : ℝ) + p) ''
      standardBall) standardAnnulus := by
    rw [disjoint_left]
    rintro _ ⟨p, hp, rfl⟩ hq
    exact absurd (lt_four_of_mem_standardBall (standardAnnulus_subset_standardBall hq))
      (not_lt.2 (four_lt_add_of_mem_standardBall hp).le)
  have hparam₀ : IsRelLinkParam 𝓘(ℝ, E3) region ξ (fun _ : Fin 1 => tiltedBand 0)
      (fun j : Fin 0 => j.elim0) :=
    ⟨hb₀, fun _ s t ht => by
        rw [interior_region]
        exact (lt_four_of_mem_standardBall (tiltedBand_mem_standardBall 0 ht)).ne,
      fun j => j.elim0, fun j => j.elim0, fun j => j.elim0, fun _ j => j.elim0,
      fun j => j.elim0, fun j => j.elim0, fun i => i.elim0⟩
  have hparam₁ : IsRelLinkParam 𝓘(ℝ, E3) region ξ
      (Fin.append (fun _ : Fin 1 => fun p =>
        EuclideanSpace.single (0 : Fin 3) (8 : ℝ) + tiltedBand 0 p) fun _ : Fin 1 => tiltedBand 0)
      (fun j : Fin 0 => j.elim0) := by
    refine ⟨hb₁.append hb₀ ?_, fun i s t ht => ?_, fun j => j.elim0, fun j => j.elim0,
      fun j => j.elim0, fun _ j => j.elim0, fun j => j.elim0, fun j => j.elim0, fun i => i.elim0⟩
    · rw [hset₁, bandSet_tiltedBand_zero]
      exact hdisj.mono_left (image_mono standardAnnulus_subset_standardBall)
    · induction i using Fin.addCases with
      | left i =>
        rw [Fin.append_left]
        exact hball ⟨_, tiltedBand_mem_standardBall 0 ht, rfl⟩
      | right i =>
        rw [Fin.append_right, interior_region]
        exact (lt_four_of_mem_standardBall (tiltedBand_mem_standardBall 0 ht)).ne
  have hL : Directed.IsRelLink 𝓘(ℝ, E3) region ξ standardAnnulus :=
    ⟨1, 0, _, _, hparam₀, by rw [arcSet_elim0, union_empty, bandSet_tiltedBand_zero]⟩
  have hL' : Directed.IsRelLink 𝓘(ℝ, E3) region ξ (standardAnnulus ∪
      (fun p : E3 => EuclideanSpace.single (0 : Fin 3) (8 : ℝ) + p) '' standardAnnulus) :=
    ⟨1 + 1, 0, _, _, hparam₁, by
      rw [arcSet_elim0, union_empty, bandSet_append, hset₁, bandSet_tiltedBand_zero, union_comm]⟩
  refine ⟨⟨_, hL⟩, ⟨_, hL'⟩, rfl, rfl, ⟨hL, hL', _, isOrientedBall_add, hball, hdisj, rfl⟩,
    fun heq => ?_⟩
  obtain ⟨Φ, hΦ⟩ := exists_linearMap R ξ
  have h1 : Φ (Directed.RelKauffmanSkeinModule.mk _ region ξ R 1 1 ⟨_, hL⟩) = 1 :=
    (hΦ ⟨_, hL⟩).1 (Or.inl fun p hp =>
      lt_four_of_mem_standardBall (standardAnnulus_subset_standardBall hp))
  have hmem : (!₂[1, 0, 0] : E3) ∈ standardAnnulus := by
    refine ⟨by simp, ?_, ?_⟩ <;> norm_num
  have h0 : Φ (Directed.RelKauffmanSkeinModule.mk _ region ξ R 1 1 ⟨_, hL'⟩) = 0 := by
    refine (hΦ ⟨_, hL'⟩).2 ?_
    rintro (h | h)
    · exact absurd (h _ (Or.inr ⟨_, hmem, rfl⟩)) (not_lt.2
        (four_lt_add_of_mem_standardBall (standardAnnulus_subset_standardBall hmem)).le)
    · exact absurd (h _ (Or.inl hmem)) (not_lt.2
        (lt_four_of_mem_standardBall (standardAnnulus_subset_standardBall hmem)).le)
  rw [heq, h1] at h0
  exact one_ne_zero h0

end SplitRegion

end Skein
