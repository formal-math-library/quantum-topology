/-
Links of a marked surface with at most one end over each marked point; arcs parallel to the
boundary end in one connected piece of the boundary wall.
-/
import Canon.Lemmas.Skein.BoundaryParallel
import Canon.Lemmas.Skein.Embedding
import Canon.Lemmas.Skein.HalfPlaneBand

/-!
# The ends of the links of a marked surface

In the skein module of a marked surface the skein relations do not move the ends of a link.
Hence, when `A + A⁻¹ = 1`, the links with at most one end over each marked point carry a linear
functional: it is `1` on their classes and `0` on the classes of all other links.

An arc of a link that a disc joins to the boundary wall `∂F × ℝ` of the thickened surface has
its two ends in one connected piece of the wall.  If every component of the boundary of the
surface carries at most one marked point, such a link has two ends over one marked point, and
the functional vanishes on the submodule spanned by these links.  The half-plane slit along a
segment of its boundary line (`Canon.Lemmas.Skein.SlitHalfPlane`) is such a
surface; the last section transfers rectangles of a surface to an open subset of it.

## Main statements

* `Skein.MarkedLink.IsotopicB.subsingleton_over_iff`: an isotopy keeps the number of ends over a
  marked point at most one.
* `Skein.MarkedLink.IsSkeinTriple.inter_fst_preimage_eq`,
  `Skein.MarkedLink.IsTrivialUnion.inter_fst_preimage_eq`: the skein relations keep the points
  of a link over a boundary point of the surface.
* `Skein.MarkedLink.IsSkeinTriple.inter_boundary_eq`,
  `Skein.MarkedLink.IsTrivialUnion.inter_boundary_eq`: the skein relations keep the points of a
  link on the boundary of the thickened surface.
* `Skein.exists_functional_simpleEnds`: the functional of the links with at most one end over
  each marked point.
* `Skein.MarkedLink.HasBoundaryParallelArc.exists_square`,
  `Skein.MarkedLink.HasBoundaryParallelArc.exists_isPreconnected`: the disc of an arc parallel to
  the boundary, with its corners on the two ends of the arc; the two ends lie in a connected
  subset of the boundary wall.
* `Skein.contMDiffOn_opens_of_eqOn`, `Skein.injective_mfderivWithin_opens_of_eqOn`,
  `Skein.injective_mfderivWithin_prodMk_const`: smoothness and injectivity of the differential
  for a map into an open subset, or into a thickened surface at constant height.
-/

open scoped Manifold ContDiff
open Set

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F] {B : Set F}

/-! ### Ends over a marked point -/

/-- A point of the thickened surface over a boundary point of the surface is a boundary point
of the thickened surface. -/
theorem mem_boundary_of_fst_mem {q : F × ℝ} (h : q.1 ∈ I.boundary F) :
    q ∈ (I.prod 𝓘(ℝ, ℝ)).boundary (F × ℝ) := by
  rw [ModelWithCorners.boundary_of_boundaryless_right]
  exact ⟨h, mem_univ _⟩

/-- Along a deformation through links of a marked surface with finitely many marked points, if
at one time the link has at most one point over the marked boundary point `b`, then so it has at
every time. -/
theorem subsingleton_over_of_deformation [T1Space F] (hB : B.Finite) {b : F} (hb : b ∈ B)
    (hbd : b ∈ I.boundary F) {n m : ℕ} {c : ℝ → Fin n → ℝ × ℝ → F × ℝ}
    {a : ℝ → Fin m → ℝ × ℝ → F × ℝ} (hsm : IsSmoothBandDeformation (I.prod 𝓘(ℝ, ℝ)) c a)
    (hP : ∀ u ∈ Icc (0 : ℝ) 1, IsMarkedLinkParam I B (c u) (a u)) {u₀ u₁ : ℝ}
    (hu₀ : u₀ ∈ Icc (0 : ℝ) 1) (hu₁ : u₁ ∈ Icc (0 : ℝ) 1)
    (h : (bandSystemSet (c u₀) (a u₀) ∩ Prod.fst ⁻¹' {b}).Subsingleton) :
    (bandSystemSet (c u₁) (a u₁) ∩ Prod.fst ⁻¹' {b}).Subsingleton := by
  have hcont : ∀ j, ContinuousOn (fun x : ℝ × ℝ × ℝ => (a x.1 j x.2).1) (univ ×ˢ bandRect) :=
    fun j => continuous_fst.comp_continuousOn (hsm.2 j).continuousOn
  -- a point of the link over `b` lies on an end of a rectangle
  have key : ∀ q ∈ bandSystemSet (c u₁) (a u₁), q.1 = b →
      ∃ j, ∃ p ∈ bandRect, p.1 ∈ ({0, 1} : Set ℝ) ∧ a u₁ j p = q := by
    intro q hq hqb
    have hbq : q ∈ (I.prod 𝓘(ℝ, ℝ)).boundary (F × ℝ) := mem_boundary_of_fst_mem (hqb ▸ hbd)
    rcases hq with hq | hq
    · exact absurd hbq (((I.prod 𝓘(ℝ, ℝ)).isInteriorPoint_iff_not_isBoundaryPoint q).1
        (HalfPlaneBand.bandSet_subset_interior (hP u₁ hu₁).1.1 hq))
    · obtain ⟨j, p, hp, rfl⟩ := mem_iUnion.1 hq
      exact ⟨j, p, hp, ((hP u₁ hu₁).1.2.2.2.2.1 j p hp).1 hbq, rfl⟩
  rintro q ⟨hq, hqb⟩ q' ⟨hq', hqb'⟩
  obtain ⟨j, p, hp, hpt, rfl⟩ := key q hq hqb
  obtain ⟨j', p', hp', hpt', rfl⟩ := key q' hq' hqb'
  have hqb : (a u₁ j p).1 = b := hqb
  have hqb' : (a u₁ j' p').1 = b := hqb'
  obtain ⟨p₀, hp₀, hp₀t, hp₀b⟩ := HalfPlaneBand.exists_end_over_of_deformation hB (hcont j)
    (fun u hu => (hP u hu).2.2.1 j p.1 hpt) hb hu₁ ⟨p, hp, rfl, hqb⟩ hu₀
  obtain ⟨p₀', hp₀', hp₀t', hp₀b'⟩ := HalfPlaneBand.exists_end_over_of_deformation hB (hcont j')
    (fun u hu => (hP u hu).2.2.1 j' p'.1 hpt') hb hu₁ ⟨p', hp', rfl, hqb'⟩ hu₀
  have e := h ⟨HalfPlaneBand.arc_mem_bandSystemSet _ _ j hp₀, hp₀b⟩
    ⟨HalfPlaneBand.arc_mem_bandSystemSet _ _ j' hp₀', hp₀b'⟩
  obtain ⟨rfl, e'⟩ := (hP u₀ hu₀).1.2.2.2.1 j j' p₀ hp₀ p₀' hp₀' e
  have ht : p'.1 = p.1 := by rw [← hp₀t, ← hp₀t', e']
  have hpp := ((hP u₁ hu₁).2.2.1 j p.1 hpt).unique ⟨hp, rfl, hqb ▸ hb⟩ ⟨hp', ht, hqb' ▸ hb⟩
  rw [hpp]

/-- Isotopic links of a marked surface with finitely many marked points have at most one point
over the marked boundary point `b` at the same time. -/
theorem MarkedLink.IsotopicB.subsingleton_over_iff [T1Space F] (hB : B.Finite) {b : F}
    (hb : b ∈ B) (hbd : b ∈ I.boundary F) {L L' : MarkedLink I B} (h : L.IsotopicB L') :
    (L.1 ∩ Prod.fst ⁻¹' {b}).Subsingleton ↔ (L'.1 ∩ Prod.fst ⁻¹' {b}).Subsingleton := by
  obtain ⟨n, m, c, a, hsm, hP, h0, h1⟩ := h
  rw [h0, h1]
  have z0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have z1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  exact ⟨subsingleton_over_of_deformation hB hb hbd hsm hP z0 z1,
    subsingleton_over_of_deformation hB hb hbd hsm hP z1 z0⟩

/-! ### The skein relations keep the ends -/

section Relations

variable [FiniteDimensional ℝ E] [IsManifold I ∞ F] {o : Manifold.Orientation I F}

omit [FiniteDimensional ℝ E] in
/-- An oriented coordinate ball of the thickened surface does not meet its boundary. -/
theorem IsOrientedBall.disjoint_boundary
    {o' : Manifold.Orientation (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)} {φ : EuclideanSpace ℝ (Fin 3) → F × ℝ}
    (hφ : IsOrientedBall o' φ) :
    Disjoint (range φ) ((I.prod 𝓘(ℝ, ℝ)).boundary (F × ℝ)) := by
  rw [disjoint_left]
  rintro _ ⟨p, rfl⟩ hp
  exact ((I.prod 𝓘(ℝ, ℝ)).isInteriorPoint_iff_not_isBoundaryPoint (φ p)).1
    (isInteriorPoint_of_preserves hφ.1 hφ.2.1 BoundarylessManifold.isInteriorPoint) hp

omit [FiniteDimensional ℝ E] in
/-- An oriented coordinate ball of the thickened surface has no point over a boundary point of
the surface. -/
theorem IsOrientedBall.disjoint_fst_preimage
    {o' : Manifold.Orientation (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)} {φ : EuclideanSpace ℝ (Fin 3) → F × ℝ}
    (hφ : IsOrientedBall o' φ) {b : F} (hbd : b ∈ I.boundary F) :
    Disjoint (range φ) (Prod.fst ⁻¹' {b}) :=
  hφ.disjoint_boundary.mono_right fun q hq =>
    mem_boundary_of_fst_mem (show q.1 ∈ I.boundary F from (show q.1 = b from hq) ▸ hbd)

omit [TopologicalSpace F] [ChartedSpace H F] in
/-- Two sets which agree outside `K` have the same intersection with every set disjoint from `K`. -/
private theorem inter_eq_of_sdiff_eq {X Y K D : Set (F × ℝ)} (h : X \ K = Y \ K)
    (hK : Disjoint K D) : X ∩ D = Y ∩ D := by
  have key : ∀ X : Set (F × ℝ), X ∩ D = (X \ K) ∩ D := fun X => by
    ext x
    exact ⟨fun hx => ⟨⟨hx.1, fun hk => disjoint_left.1 hK hk hx.2⟩, hx.2⟩,
      fun hx => ⟨hx.1.1, hx.2⟩⟩
  rw [key X, key Y, h]

/-- The three links of a skein triple have the same points over a boundary point of the
surface. -/
theorem MarkedLink.IsSkeinTriple.inter_fst_preimage_eq {Lp L0 Li : MarkedLink I B}
    (h : MarkedLink.IsSkeinTriple o Lp L0 Li) {b : F} (hbd : b ∈ I.boundary F) :
    L0.1 ∩ Prod.fst ⁻¹' {b} = Lp.1 ∩ Prod.fst ⁻¹' {b} ∧
      Li.1 ∩ Prod.fst ⁻¹' {b} = Lp.1 ∩ Prod.fst ⁻¹' {b} := by
  obtain ⟨φ, hφ, -, -, -, -, h0, hi⟩ := h
  have hd : Disjoint (φ '' standardBall) (Prod.fst ⁻¹' {b}) :=
    (hφ.disjoint_fst_preimage hbd).mono_left (image_subset_range _ _)
  exact ⟨(inter_eq_of_sdiff_eq h0 hd).symm, (inter_eq_of_sdiff_eq hi hd).symm⟩

/-- A link and its union with a trivial framed knot have the same points over a boundary point
of the surface. -/
theorem MarkedLink.IsTrivialUnion.inter_fst_preimage_eq {L L' : MarkedLink I B}
    (h : MarkedLink.IsTrivialUnion o L L') {b : F} (hbd : b ∈ I.boundary F) :
    L'.1 ∩ Prod.fst ⁻¹' {b} = L.1 ∩ Prod.fst ⁻¹' {b} := by
  obtain ⟨φ, hφ, -, h'⟩ := h
  have hd : Disjoint (φ '' standardAnnulus) (Prod.fst ⁻¹' {b}) :=
    (hφ.disjoint_fst_preimage hbd).mono_left (image_subset_range _ _)
  rw [h', union_inter_distrib_right, hd.inter_eq, union_empty]

/-- The three links of a skein triple have the same points on the boundary of the thickened
surface. -/
theorem MarkedLink.IsSkeinTriple.inter_boundary_eq {Lp L0 Li : MarkedLink I B}
    (h : MarkedLink.IsSkeinTriple o Lp L0 Li) :
    L0.1 ∩ (I.prod 𝓘(ℝ, ℝ)).boundary (F × ℝ) = Lp.1 ∩ (I.prod 𝓘(ℝ, ℝ)).boundary (F × ℝ) ∧
      Li.1 ∩ (I.prod 𝓘(ℝ, ℝ)).boundary (F × ℝ) =
        Lp.1 ∩ (I.prod 𝓘(ℝ, ℝ)).boundary (F × ℝ) := by
  obtain ⟨φ, hφ, -, -, -, -, h0, hi⟩ := h
  have hd := hφ.disjoint_boundary.mono_left (image_subset_range φ standardBall)
  exact ⟨(inter_eq_of_sdiff_eq h0 hd).symm, (inter_eq_of_sdiff_eq hi hd).symm⟩

/-- A link and its union with a trivial framed knot have the same points on the boundary of the
thickened surface. -/
theorem MarkedLink.IsTrivialUnion.inter_boundary_eq {L L' : MarkedLink I B}
    (h : MarkedLink.IsTrivialUnion o L L') :
    L'.1 ∩ (I.prod 𝓘(ℝ, ℝ)).boundary (F × ℝ) = L.1 ∩ (I.prod 𝓘(ℝ, ℝ)).boundary (F × ℝ) := by
  obtain ⟨φ, hφ, -, h'⟩ := h
  have hd := hφ.disjoint_boundary.mono_left (image_subset_range φ standardAnnulus)
  rw [h', union_inter_distrib_right, hd.inter_eq, union_empty]

open Classical in
/-- When `A + A⁻¹ = 1`, the skein module of a marked surface with finitely many marked points,
all on the boundary, has a linear functional which is `1` on the class of a link with at most
one end over each marked point and `0` on the class of every other link.  The skein relations
do not move the ends of a link. -/
theorem exists_functional_simpleEnds [T1Space F] (hB : B.Finite) (hbd : B ⊆ I.boundary F)
    (o : Manifold.Orientation I F) {R : Type*} [CommRing R] {A : Rˣ}
    (hA : (A : R) + ((A⁻¹ : Rˣ) : R) = 1) :
    ∃ ε : MarkedSkeinModule o B R A →ₗ[R] R, ∀ L : MarkedLink I B,
      ε (MarkedSkeinModule.mk o R A L) =
        if ∀ b ∈ B, (L.1 ∩ Prod.fst ⁻¹' {b}).Subsingleton then 1 else 0 := by
  let P : MarkedLink I B → Prop := fun L => ∀ b ∈ B, (L.1 ∩ Prod.fst ⁻¹' {b}).Subsingleton
  have hiso : ∀ L L' : MarkedLink I B, L.IsotopicB L' → P L = P L' := fun L L' h =>
    propext (forall₂_congr fun b hb => h.subsingleton_over_iff hB hb (hbd hb))
  let w : MarkedLinkClass I B → R := Quot.lift (fun L => if P L then (1 : R) else 0)
    fun L L' h => by rw [hiso L L' h]
  have hwmk : ∀ L : MarkedLink I B, w (MarkedLinkClass.mk L) = if P L then (1 : R) else 0 :=
    fun _ => rfl
  have hinv : (A : R) * ((A⁻¹ : Rˣ) : R) = 1 := by simp
  have hw : ∀ x ∈ markedSkeinRelators o B R A, Finsupp.linearCombination R w x = 0 := by
    rintro x (⟨Lp, L0, Li, h, rfl⟩ | ⟨L, L', h, rfl⟩)
    · have h0 : P L0 = P Lp := propext (forall₂_congr fun b hb => by
        rw [(h.inter_fst_preimage_eq (hbd hb)).1])
      have hi : P Li = P Lp := propext (forall₂_congr fun b hb => by
        rw [(h.inter_fst_preimage_eq (hbd hb)).2])
      rw [RelatorFunctional.linearCombination_triple, hwmk, hwmk, hwmk, h0, hi]
      split_ifs
      · linear_combination -hA
      · ring
    · have h' : P L' = P L := propext (forall₂_congr fun b hb => by
        rw [h.inter_fst_preimage_eq (hbd hb)])
      simp only [map_add, map_smul, Finsupp.linearCombination_single, smul_eq_mul, one_mul]
      rw [hwmk, hwmk, h']
      split_ifs
      · linear_combination ((A : R) + ((A⁻¹ : Rˣ) : R) + 1) * hA - 2 * hinv
      · ring
  refine ⟨RelatorFunctional.lift _ w hw, fun L => ?_⟩
  exact (RelatorFunctional.lift_mk_single hw (MarkedLinkClass.mk L) 1).trans (one_mul _)

end Relations

/-! ### The ends of an arc parallel to the boundary -/

/-- A link with an arc parallel to the boundary has a disc between that arc and the boundary
wall whose two bottom corners lie on the two ends of the arc.  That is, there are a continuous
map `g` of the closed unit square into the thickened surface, which sends the bottom side into
the link and the three other sides into the boundary wall and meets the link only in the image
of the bottom side, two distinct points `q` and `q'` of the link over marked points, and two
connected sets of points of the link on the wall, the two ends of a rectangle, one containing
`g (0, 0)` and `q`, the other containing `g (1, 0)` and `q'`. -/
theorem MarkedLink.HasBoundaryParallelArc.exists_square {L : MarkedLink I B}
    (h : L.HasBoundaryParallelArc) :
    ∃ g : ℝ × ℝ → F × ℝ, ContinuousOn g (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, g (t, 0) ∈ L.1) ∧
      (∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, p.1 = 0 ∨ p.1 = 1 ∨ p.2 = 1 →
        g p ∈ (I.prod 𝓘(ℝ, ℝ)).boundary (F × ℝ)) ∧
      g '' (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ∩ L.1 ⊆ g '' (Icc (0 : ℝ) 1 ×ˢ {0}) ∧
      ∃ q ∈ L.1, ∃ q' ∈ L.1, q ≠ q' ∧ q.1 ∈ B ∧ q'.1 ∈ B ∧
        (∃ S ⊆ L.1 ∩ (I.prod 𝓘(ℝ, ℝ)).boundary (F × ℝ),
          IsPreconnected S ∧ g (0, 0) ∈ S ∧ q ∈ S) ∧
        ∃ S ⊆ L.1 ∩ (I.prod 𝓘(ℝ, ℝ)).boundary (F × ℝ),
          IsPreconnected S ∧ g (1, 0) ∈ S ∧ q' ∈ S := by
  obtain ⟨n, m, c, a, hP, hL, j, e, h, he, hcont, -, hedge, hwall, hinter⟩ := h
  have he' : e ∈ Icc (-1 : ℝ) 1 := abs_le.1 he.le
  have z0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have z1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hmem : ∀ p ∈ bandRect, a j p ∈ L.1 := fun p hp => by
    rw [hL]
    exact HalfPlaneBand.arc_mem_bandSystemSet c a j hp
  -- the two ends of the rectangle
  have hend : ∀ t ∈ ({0, 1} : Set ℝ), ({t} : Set ℝ) ×ˢ Icc (-1 : ℝ) 1 ⊆ bandRect := by
    rintro t ht ⟨t', s⟩ ⟨rfl : t' = t, hs⟩
    rcases ht with rfl | rfl
    · exact ⟨z0, hs⟩
    · exact ⟨z1, hs⟩
  have hcj : ContinuousOn (a j) bandRect := (hP.1.2.1 j).continuousOn
  have hEpre : ∀ t ∈ ({0, 1} : Set ℝ), IsPreconnected (a j '' ({t} ×ˢ Icc (-1 : ℝ) 1)) :=
    fun t ht => (isPreconnected_singleton.prod isPreconnected_Icc).image _ (hcj.mono (hend t ht))
  have hEbd : ∀ t ∈ ({0, 1} : Set ℝ), a j '' ({t} ×ˢ Icc (-1 : ℝ) 1) ⊆
      L.1 ∩ (I.prod 𝓘(ℝ, ℝ)).boundary (F × ℝ) := by
    rintro t ht _ ⟨p, hp, rfl⟩
    exact ⟨hmem p (hend t ht hp), (hP.1.2.2.2.2.1 j p (hend t ht hp)).2 (by
      rcases ht with rfl | rfl
      · exact Or.inl hp.1
      · exact Or.inr hp.1)⟩
  -- the marked points of the two ends
  obtain ⟨p₀, ⟨hp₀, hp₀t, hp₀B⟩, -⟩ := hP.2.2.1 j 0 (Or.inl rfl)
  obtain ⟨p₁, ⟨hp₁, hp₁t, hp₁B⟩, -⟩ := hP.2.2.1 j 1 (Or.inr rfl)
  refine ⟨h, hcont, fun t ht => ?_, hwall, ?_, a j p₀, hmem p₀ hp₀, a j p₁, hmem p₁ hp₁, ?_,
    hp₀B, hp₁B,
    ⟨_, hEbd 0 (Or.inl rfl), hEpre 0 (Or.inl rfl), ⟨(0, e), ⟨rfl, he'⟩, (hedge 0 z0).symm⟩,
      ⟨p₀, ⟨hp₀t, hp₀.2⟩, rfl⟩⟩,
    ⟨_, hEbd 1 (Or.inr rfl), hEpre 1 (Or.inr rfl), ⟨(1, e), ⟨rfl, he'⟩, (hedge 1 z1).symm⟩,
      ⟨p₁, ⟨hp₁t, hp₁.2⟩, rfl⟩⟩⟩
  · rw [hedge t ht]
    exact hmem _ ⟨ht, he'⟩
  · rw [hinter]
    rintro _ ⟨⟨t, s⟩, ⟨ht, rfl : s = e⟩, rfl⟩
    exact ⟨(t, 0), ⟨ht, rfl⟩, hedge t ht⟩
  · intro e'
    have := (hP.1.2.2.2.1 j j p₀ hp₀ p₁ hp₁ e').2
    rw [this, hp₁t] at hp₀t
    exact one_ne_zero hp₀t

/-- A link with an arc parallel to the boundary has two distinct points over marked points, the
marked points of the two ends of that arc, which lie in one connected subset of the boundary
wall of the thickened surface: the two ends of the rectangle together with the three sides of
the disc that lie in the wall. -/
theorem MarkedLink.HasBoundaryParallelArc.exists_isPreconnected {L : MarkedLink I B}
    (h : L.HasBoundaryParallelArc) :
    ∃ q ∈ L.1, ∃ q' ∈ L.1, q ≠ q' ∧ q.1 ∈ B ∧ q'.1 ∈ B ∧
      ∃ S ⊆ (I.prod 𝓘(ℝ, ℝ)).boundary (F × ℝ), IsPreconnected S ∧ q ∈ S ∧ q' ∈ S := by
  obtain ⟨g, hcont, -, hwall, -, q, hq, q', hq', hne, hqB, hq'B, ⟨S₀, hS₀, hS₀pre, h0, hqS⟩,
    S₁, hS₁, hS₁pre, h1, hq'S⟩ := h.exists_square
  have z0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have z1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  -- the three sides of the disc in the wall
  set T : Set (ℝ × ℝ) :=
    ({0} ×ˢ Icc (0 : ℝ) 1 ∪ Icc (0 : ℝ) 1 ×ˢ {1}) ∪ {1} ×ˢ Icc (0 : ℝ) 1 with hT
  have hTsub : T ⊆ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := by
    rintro ⟨x, y⟩ ((⟨rfl : x = 0, hy⟩ | ⟨hx, rfl : y = 1⟩) | ⟨rfl : x = 1, hy⟩)
    · exact ⟨z0, hy⟩
    · exact ⟨hx, z1⟩
    · exact ⟨z1, hy⟩
  have hTpre : IsPreconnected T := by
    refine IsPreconnected.union (1, 1) (Or.inr ⟨z1, rfl⟩) ⟨rfl, z1⟩
      (IsPreconnected.union (0, 1) ⟨rfl, z1⟩ ⟨z0, rfl⟩
        (isPreconnected_singleton.prod isPreconnected_Icc)
        (isPreconnected_Icc.prod isPreconnected_singleton))
      (isPreconnected_singleton.prod isPreconnected_Icc)
  have hSpre : IsPreconnected (g '' T) := hTpre.image _ (hcont.mono hTsub)
  have hSbd : g '' T ⊆ (I.prod 𝓘(ℝ, ℝ)).boundary (F × ℝ) := by
    rintro _ ⟨p, hp, rfl⟩
    refine hwall p (hTsub hp) ?_
    rcases hp with (hp | hp) | hp
    · exact Or.inl hp.1
    · exact Or.inr (Or.inr hp.2)
    · exact Or.inr (Or.inl hp.1)
  have hc0 : g (0, 0) ∈ g '' T := ⟨(0, 0), Or.inl (Or.inl ⟨rfl, z0⟩), rfl⟩
  have hc1 : g (1, 0) ∈ g '' T := ⟨(1, 0), Or.inr ⟨rfl, z0⟩, rfl⟩
  exact ⟨q, hq, q', hq', hne, hqB, hq'B, (S₀ ∪ g '' T) ∪ S₁,
    union_subset (union_subset (hS₀.trans inter_subset_right) hSbd)
      (hS₁.trans inter_subset_right),
    IsPreconnected.union (g (1, 0)) (Or.inr hc1) h1
      (IsPreconnected.union (g (0, 0)) h0 hc0 hS₀pre hSpre) hS₁pre,
    Or.inl (Or.inl hqS), Or.inr hq'S⟩

/-! ### Maps into an open subset -/

section Opens

variable {N : Type*} [TopologicalSpace N] [ChartedSpace H N] {U : TopologicalSpace.Opens N}
  {s : Set (ℝ × ℝ)} {f : ℝ × ℝ → U} {g : ℝ × ℝ → N}

/-- A map into an open subset of a manifold which agrees on a set with a map into the manifold
that is smooth on that set is smooth on it. -/
theorem contMDiffOn_opens_of_eqOn (hg : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ g s)
    (hfg : ∀ p ∈ s, (f p : N) = g p) : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ f s := fun p hp =>
  (ContMDiffWithinAt.subtypeVal_comp_iff U f s p).1 ((hg p hp).congr hfg (hfg p hp))

/-- A map into an open subset of a manifold which agrees on a set with a smooth map into the
manifold has an injective differential within the set wherever that map has one. -/
theorem injective_mfderivWithin_opens_of_eqOn (hg : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ g s)
    (hfg : ∀ p ∈ s, (f p : N) = g p) {p : ℝ × ℝ} (hp : p ∈ s)
    (hs : UniqueMDiffWithinAt 𝓘(ℝ, ℝ × ℝ) s p)
    (hinj : Function.Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) I g s p)) :
    Function.Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) I f s p) := by
  have hf : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) I f s p :=
    (contMDiffOn_opens_of_eqOn hg hfg p hp).mdifferentiableWithinAt (by simp)
  have hval : HasMFDerivAt I I (Subtype.val : U → N) (f p) (mfderiv I I Subtype.val (f p)) :=
    ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero).hasMFDerivAt
  have h1 : HasMFDerivWithinAt 𝓘(ℝ, ℝ × ℝ) I g s p
      ((mfderiv I I Subtype.val (f p)).comp (mfderivWithin 𝓘(ℝ, ℝ × ℝ) I f s p)) :=
    (HasMFDerivAt.comp_hasMFDerivWithinAt p hval hf.hasMFDerivWithinAt).congr_mono
      (fun q hq => (hfg q hq).symm) (hfg p hp).symm subset_rfl
  rw [h1.mfderivWithin hs] at hinj
  intro v w hvw
  exact hinj (congrArg (mfderiv I I (Subtype.val : U → N) (f p)) hvw)

/-- A map into a thickened surface with constant height has an injective differential within a
set wherever its projection to the surface has one. -/
theorem injective_mfderivWithin_prodMk_const {k : ℝ × ℝ → F} {p : ℝ × ℝ}
    (hk : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) I k s p) (hs : UniqueMDiffWithinAt 𝓘(ℝ, ℝ × ℝ) s p)
    (z : ℝ) (hinj : Function.Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) I k s p)) :
    Function.Injective
      (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) (fun q => (k q, z)) s p) := by
  rw [mfderivWithin_prodMk hk mdifferentiableWithinAt_const hs]
  intro v w hvw
  exact hinj (congrArg Prod.fst hvw)

end Opens

end Skein
