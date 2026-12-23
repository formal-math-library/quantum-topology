/-
Systems of discs with bands in a manifold with boundary, and colours carried to what they leave.
-/
import Canon.Lemmas.LowDimensionalTopology.Topology.CylinderPush
import Canon.Manifold3.Hierarchy.Proofs.WitnessTest.CutSides

/-!
# Systems of discs

A system of discs is finitely many disjoint bands `Disc × ℝ`, each meeting the boundary in the band
of its rim.  Its core is what the open bands of height one leave.  A colouring of the boundary by
closed disjoint sets is carried to the core: an end of a band takes the colour of its rim.

## Main definitions

* `LowDimensionalTopology.IsBoundaryColouring`.
* `LowDimensionalTopology.DiscSystem`, with `core`, `coreColour`, `toTwoSidedCut` and `map`.

## Main results

* `LowDimensionalTopology.DiscSystem.mem_manifoldBoundary_core_iff`.
* `LowDimensionalTopology.DiscSystem.isBoundaryColouring_coreColour`.

This file contains lemmas and auxiliary definitions only.
-/

open Set Metric Topology Function
open Canon (manifoldBoundary TwoSidedCut IsTopologicalManifoldWithBoundary)

noncomputable section

namespace LowDimensionalTopology

open CylinderPush (Disc)

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- Closed disjoint sets that make up the boundary. -/
structure IsBoundaryColouring {ι : Type*} (col : ι → Set X) : Prop where
  /-- Each colour is closed. -/
  isClosed : ∀ j, IsClosed (col j)
  /-- No point has two colours. -/
  disjoint : Pairwise (Disjoint on col)
  /-- The coloured points are the boundary. -/
  iUnion_eq : ⋃ j, col j = manifoldBoundary 3 X

/-- A connected set of the boundary has one colour. -/
theorem IsBoundaryColouring.subset_of_isPreconnected {ι : Type*} [Finite ι] {col : ι → Set X}
    (hc : IsBoundaryColouring col) {S : Set X} (hS : IsPreconnected S)
    (hSb : S ⊆ manifoldBoundary 3 X) {x : X} (hx : x ∈ S) {j : ι} (hxj : x ∈ col j) :
    S ⊆ col j := by
  intro y hy
  by_contra hyj
  obtain ⟨z, -, hzj, hzo⟩ := isPreconnected_closed_iff.1 hS (col j) (⋃ i : {i // i ≠ j}, col i)
    (hc.isClosed j) (isClosed_iUnion_of_finite fun i => hc.isClosed i)
    (fun z hz => by
      obtain ⟨i, hi⟩ := mem_iUnion.1 (hc.iUnion_eq.ge (hSb hz))
      by_cases h : i = j
      · exact Or.inl (h ▸ hi)
      · exact Or.inr (mem_iUnion.2 ⟨⟨i, h⟩, hi⟩))
    ⟨x, hx, hxj⟩ (by
      obtain ⟨i, hi⟩ := mem_iUnion.1 (hc.iUnion_eq.ge (hSb hy))
      exact ⟨y, hy, mem_iUnion.2 ⟨⟨i, fun h => hyj (h ▸ hi)⟩, hi⟩⟩)
  obtain ⟨i, hi⟩ := mem_iUnion.1 hzo
  exact disjoint_left.1 (hc.disjoint i.2) hi hzj

/-- Finitely many disjoint bands of discs, each meeting the boundary in the band of its rim. -/
structure DiscSystem (X : Type) [TopologicalSpace X] where
  /-- The number of discs. -/
  num : ℕ
  /-- The bands. -/
  band : Fin num × Disc × ℝ → X
  /-- They are open and disjoint. -/
  isOpenEmbedding : IsOpenEmbedding band
  /-- They meet the boundary over the rims. -/
  band_mem_boundary : ∀ p, band p ∈ manifoldBoundary 3 X ↔ ‖(p.2.1 : ℂ)‖ = 1

namespace DiscSystem

variable (D : DiscSystem X)

/-- A point of the rim of the unit disc. -/
def rimPoint : Disc := ⟨1, by simp⟩

/-- A point of the rim of a disc of the system. -/
def base (i : Fin D.num) : X := D.band (i, rimPoint, 0)

/-- What the open bands of height one leave. -/
def core : Set X := (D.band '' {p | |p.2.2| < 1})ᶜ

/-- The two ends of the bands of height one. -/
def ends : Set X := D.band '' {p | |p.2.2| = 1}

/-- The colour of the core: the old colour, with the ends whose rims had it. -/
def coreColour {ι : Type*} (col : ι → Set X) (j : ι) : Set D.core :=
  {x | (x : X) ∈ col j ∨ ∃ p, |p.2.2| = 1 ∧ D.base p.1 ∈ col j ∧ D.band p = x}

theorem band_mem_core_iff {p : Fin D.num × Disc × ℝ} : D.band p ∈ D.core ↔ 1 ≤ |p.2.2| := by
  rw [core, mem_compl_iff, D.isOpenEmbedding.injective.mem_set_image]
  show ¬ |p.2.2| < 1 ↔ _
  exact not_lt

theorem isClosed_core : IsClosed D.core :=
  (D.isOpenEmbedding.isOpenMap _ (isOpen_lt (by fun_prop) continuous_const)).isClosed_compl

theorem ends_subset_core : D.ends ⊆ D.core := by
  rintro _ ⟨p, hp, rfl⟩
  exact D.band_mem_core_iff.2 hp.ge

theorem base_mem_boundary (i : Fin D.num) : D.base i ∈ manifoldBoundary 3 X :=
  (D.band_mem_boundary _).2 (by simp [rimPoint])

/-- Closed bands are compact. -/
theorem isCompact_band_image {I : Set ℝ} (hI : IsCompact I) :
    IsCompact (D.band '' {p | p.2.2 ∈ I}) := by
  have h : {p : Fin D.num × Disc × ℝ | p.2.2 ∈ I} = univ ×ˢ (univ ×ˢ I) := by ext; simp
  exact h ▸ (isCompact_univ.prod (isCompact_univ.prod hI)).image D.isOpenEmbedding.continuous

/-- The band of a rim is connected. -/
theorem isPreconnected_rimBand (i : Fin D.num) :
    IsPreconnected (D.band '' {p | p.1 = i ∧ ‖(p.2.1 : ℂ)‖ = 1}) := by
  have hs : IsPreconnected (sphere (0 : ℂ) 1) :=
    isPreconnected_sphere (by simp) 0 1
  have h : {p : Fin D.num × Disc × ℝ | p.1 = i ∧ ‖(p.2.1 : ℂ)‖ = 1} =
      {i} ×ˢ ((((↑) : Disc → ℂ) ⁻¹' sphere 0 1) ×ˢ univ) := by
    ext; simp
  rw [h]
  refine (isPreconnected_singleton.prod (IsPreconnected.prod ?_ isPreconnected_univ)).image _
    D.isOpenEmbedding.continuous.continuousOn
  refine IsInducing.subtypeVal.isPreconnected_image.1 ?_
  rwa [image_preimage_eq_of_subset (by
    rw [Subtype.range_coe]
    exact sphere_subset_closedBall)]

variable {ι : Type*} [Finite ι] {col : ι → Set X}

/-- A band has the colour of its rim. -/
theorem band_mem_iff (hc : IsBoundaryColouring col) {p : Fin D.num × Disc × ℝ}
    (hp : ‖(p.2.1 : ℂ)‖ = 1) {j : ι} : D.band p ∈ col j ↔ D.base p.1 ∈ col j := by
  have hsub : ∀ x ∈ D.band '' {q | q.1 = p.1 ∧ ‖(q.2.1 : ℂ)‖ = 1}, x ∈ manifoldBoundary 3 X := by
    rintro _ ⟨q, hq, rfl⟩
    exact (D.band_mem_boundary q).2 hq.2
  have h1 : D.band p ∈ D.band '' {q | q.1 = p.1 ∧ ‖(q.2.1 : ℂ)‖ = 1} := ⟨p, ⟨rfl, hp⟩, rfl⟩
  have h2 : D.base p.1 ∈ D.band '' {q | q.1 = p.1 ∧ ‖(q.2.1 : ℂ)‖ = 1} :=
    ⟨(p.1, rimPoint, 0), ⟨rfl, by simp [rimPoint]⟩, rfl⟩
  exact ⟨fun h => hc.subset_of_isPreconnected (D.isPreconnected_rimBand _) hsub h1 h h2,
    fun h => hc.subset_of_isPreconnected (D.isPreconnected_rimBand _) hsub h2 h h1⟩

omit [Finite ι] in
/-- The discs are embedded. -/
theorem isEmbedding_discs : IsEmbedding fun q : Fin D.num × Disc => D.band (q.1, q.2, 0) :=
  D.isOpenEmbedding.isEmbedding.comp (IsEmbedding.id.prodMap (isEmbedding_prodMkLeft (0 : ℝ)))

/-- The system as a surface with a collar. -/
def toTwoSidedCut : TwoSidedCut X where
  surface := range fun q : Fin D.num × Disc => D.band (q.1, q.2, 0)
  collar s := D.band ((D.isEmbedding_discs.toHomeomorph.symm s.1).1,
    (D.isEmbedding_discs.toHomeomorph.symm s.1).2, s.2)
  isCompact := isCompact_range D.isEmbedding_discs.continuous
  isOpenEmbedding := D.isOpenEmbedding.comp
    ((D.isEmbedding_discs.toHomeomorph.symm.prodCongr (Homeomorph.refl ℝ)).trans
      (Homeomorph.prodAssoc _ _ _)).isOpenEmbedding
  collar_zero s := (congrArg Subtype.val (D.isEmbedding_discs.toHomeomorph.apply_symm_apply s) :)

omit [Finite ι] in
/-- The bands of the collar are the bands of the system. -/
theorem toTwoSidedCut_collar_image (I : Set ℝ) :
    D.toTwoSidedCut.collar '' (univ ×ˢ I) = D.band '' {p | p.2.2 ∈ I} := by
  ext x
  constructor
  · rintro ⟨s, ⟨-, hs⟩, rfl⟩
    exact ⟨_, hs, rfl⟩
  · rintro ⟨⟨i, z, t⟩, ht, rfl⟩
    refine ⟨(D.isEmbedding_discs.toHomeomorph (i, z), t), ⟨trivial, ht⟩, ?_⟩
    show D.band ((D.isEmbedding_discs.toHomeomorph.symm _).1,
      (D.isEmbedding_discs.toHomeomorph.symm _).2, t) = _
    rw [Homeomorph.symm_apply_apply]

/-- **The boundary of the core** is what is left of the boundary and the ends. -/
theorem mem_manifoldBoundary_core_iff (hX : IsTopologicalManifoldWithBoundary 3 X) {x : D.core} :
    x ∈ manifoldBoundary 3 D.core ↔ (x : X) ∈ manifoldBoundary 3 X ∨ (x : X) ∈ D.ends := by
  have h1 : D.toTwoSidedCut.collar '' (univ ×ˢ Ioo (-1) 1) = D.band '' {p | |p.2.2| < 1} :=
    (D.toTwoSidedCut_collar_image _).trans (by simp [abs_lt])
  have h2 : D.toTwoSidedCut.collar '' (univ ×ˢ {-1, 1}) = D.ends :=
    (D.toTwoSidedCut_collar_image _).trans (congrArg (D.band '' ·) (by
      ext p
      simp [abs_eq, or_comm]))
  let e : D.core ≃ₜ ↥(D.toTwoSidedCut.collar '' (univ ×ˢ Ioo (-1) 1))ᶜ :=
    Homeomorph.setCongr (by rw [core, h1])
  rw [← e.injective.mem_set_image, Canon.image_manifoldBoundary]
  refine (NormalSurfaces.Haken.Hierarchy.mem_manifoldBoundary_band_compl D.toTwoSidedCut hX
    (e x)).trans ?_
  rw [h2]
  rfl

/-- **The colours of the core colour its boundary.** -/
theorem isBoundaryColouring_coreColour (hX : IsTopologicalManifoldWithBoundary 3 X)
    (hc : IsBoundaryColouring col) : IsBoundaryColouring (D.coreColour col) := by
  have := hX.t2Space
  refine ⟨fun j => ?_, fun i j hij => disjoint_left.2 fun x hi hj => ?_, ?_⟩
  · have : D.coreColour col j = Subtype.val ⁻¹' (col j ∪ D.band ''
        {p | p.2.2 ∈ ({-1, 1} : Set ℝ) ∧ D.base p.1 ∈ col j}) := by
      ext x
      refine or_congr Iff.rfl ⟨?_, ?_⟩
      · rintro ⟨p, hp, hb, e⟩
        exact ⟨p, ⟨((abs_eq zero_le_one).1 hp).symm, hb⟩, e⟩
      · rintro ⟨p, ⟨hp, hb⟩, e⟩
        exact ⟨p, (abs_eq zero_le_one).2 (Or.symm hp), hb, e⟩
    rw [this]
    refine ((hc.isClosed j).union ?_).preimage continuous_subtype_val
    refine (IsCompact.image ?_ D.isOpenEmbedding.continuous).isClosed
    have h : {p : Fin D.num × Disc × ℝ | p.2.2 ∈ ({-1, 1} : Set ℝ) ∧ D.base p.1 ∈ col j} =
        {i | D.base i ∈ col j} ×ˢ (univ ×ˢ {-1, 1}) := by ext; simp [and_comm]
    exact h ▸ (toFinite _).isCompact.prod (isCompact_univ.prod (toFinite _).isCompact)
  · have key : ∀ {k l : ι}, (x : X) ∈ col k →
        (∃ p, |p.2.2| = 1 ∧ D.base p.1 ∈ col l ∧ D.band p = x) → k = l := by
      rintro k l hk ⟨p, -, hp, e⟩
      by_contra hkl
      rw [← e] at hk
      have hb : D.band p ∈ manifoldBoundary 3 X := hc.iUnion_eq.le (mem_iUnion.2 ⟨k, hk⟩)
      exact disjoint_left.1 (hc.disjoint hkl)
        ((D.band_mem_iff hc ((D.band_mem_boundary p).1 hb)).1 hk) hp
    rcases hi with hi | hi <;> rcases hj with hj | hj
    · exact disjoint_left.1 (hc.disjoint hij) hi hj
    · exact hij (key hi hj)
    · exact hij.symm (key hj hi)
    · obtain ⟨p, -, hp, e⟩ := hi
      obtain ⟨q, -, hq, e'⟩ := hj
      rw [D.isOpenEmbedding.injective (e.trans e'.symm)] at hp
      exact disjoint_left.1 (hc.disjoint hij) hp hq
  · ext x
    rw [D.mem_manifoldBoundary_core_iff hX, mem_iUnion]
    constructor
    · rintro ⟨j, hj | ⟨p, hp, -, e⟩⟩
      · exact Or.inl (hc.iUnion_eq.le (mem_iUnion.2 ⟨j, hj⟩))
      · exact Or.inr ⟨p, hp, e⟩
    · rintro (h | ⟨p, hp, e⟩)
      · obtain ⟨j, hj⟩ := mem_iUnion.1 (hc.iUnion_eq.ge h)
        exact ⟨j, Or.inl hj⟩
      · obtain ⟨j, hj⟩ := mem_iUnion.1 (hc.iUnion_eq.ge (D.base_mem_boundary p.1))
        exact ⟨j, Or.inr ⟨p, hp, hj, e⟩⟩

/-- The system carried by a homeomorphism. -/
def map (e : X ≃ₜ Y) : DiscSystem Y where
  num := D.num
  band := e ∘ D.band
  isOpenEmbedding := e.isOpenEmbedding.comp D.isOpenEmbedding
  band_mem_boundary p := by
    rw [comp_apply, ← Canon.image_manifoldBoundary e, e.injective.mem_set_image,
      D.band_mem_boundary]

/-- The core of the carried system is the image of the core. -/
theorem image_core (e : X ≃ₜ Y) : e '' D.core = (D.map e).core := by
  rw [core, core, image_compl_eq e.bijective, ← image_comp]
  rfl

end DiscSystem

end LowDimensionalTopology

end
