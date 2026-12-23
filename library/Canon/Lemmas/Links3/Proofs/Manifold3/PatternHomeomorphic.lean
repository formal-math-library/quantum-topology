import Canon.Lemmas.FiniteTypeFoundations.LocalDegree.Carries
import Canon.Lemmas.Links3.Proofs.AlgebraicTopology.OrientationPullback
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.BoundarySign.SignDegree
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.PieceSpace.BoundaryColours
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Refuter.Recolour
import Canon.Published3.Manifold3.PatternHomeomorphic

/-!
# Homeomorphisms of coloured Haken pieces

The proofs ask for homeomorphisms of triangulated Haken manifolds whose boundary components are
coloured, and read the effect on the orientations from the cup pairing of the boundary.  The signs
of the tetrahedra orient a piece; the homeomorphisms of the proofs are those with the given effect
on these orientations that take the part of each colour to the part of the same colour.

The homeomorphisms of 3-manifolds with boundary patterns have neither colours nor a sign, and no
curves are drawn on the pieces. If all boundary components have one colour, some sign occurs exactly
when the pieces with empty patterns are homeomorphic.

## Main results

* `Published3.Links.PatternHomeomorphic.exists_isSigned`: the signs orient a piece.
* `Published3.Links.PatternHomeomorphic.signedHomeo_iff`: the homeomorphisms of the proofs.
* `Published3.Links.PatternHomeomorphic.exists_signedHomeo_iff`: without colours and sign they are
  those of manifolds with empty boundary patterns.
-/

open AlgebraicTopology Set Topology
open LowDimensionalTopology LowDimensionalTopology.ListedGroup LowDimensionalTopology.BoundarySign
open FiniteTypeFoundations.LocalDegree (localClass ClassFamily IsFamilyOn Carries)
open Manifold3 (tetrahedraSpace)
open TopManifold (Orientation manifoldInterior)

noncomputable section

namespace Published3.Links.PatternHomeomorphic

section Orientation

variable {n : ℕ} [NeZero n] {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- The values of an orientation are determined by its classes in the manifold. -/
theorem val_eq_smul_iff (hY : TopManifold.IsTopologicalManifold n Y) (ν ν' : Orientation n Y)
    (ε : ℤˣ) (y : manifoldInterior n Y) :
    (ν'.toFun y).val = ε • (ν.toFun y).val ↔ localClass ν' y = ε • localClass ν y := by
  have := hY.t2Space
  rw [← FiniteTypeFoundations.LocalDegree.localClass_eq,
    ← FiniteTypeFoundations.LocalDegree.localClass_eq, Units.smul_def, Units.smul_def, ← map_zsmul]
  exact (homologyAlong.bijective_map ℤ _ (FiniteTypeFoundations.LocalDegree.isOpen_manifoldInterior
    hY).isOpenEmbedding_subtypeVal y n).injective.eq_iff.symm

/-- The multiples of an orientation by a sign. -/
theorem exists_smul (hY : TopManifold.IsTopologicalManifold n Y) (ν : Orientation n Y) (ε : ℤˣ) :
    ∃ ν' : Orientation n Y, ∀ y, (ν'.toFun y).val = ε • (ν.toFun y).val := by
  rcases Int.units_eq_one_or ε with rfl | rfl
  · exact ⟨ν, fun y => (one_smul _ _).symm⟩
  · have := hY.t2Space
    obtain ⟨ν', h⟩ := FiniteTypeFoundations.LocalDegree.exists_orientation hY
      (FiniteTypeFoundations.LocalDegree.isFamilyOn_localClass ν hY).neg
    exact ⟨ν', fun y => (val_eq_smul_iff hY ν ν' _ y).2 ((h y y.2).trans (neg_one_zsmul _).symm)⟩

/-- A homeomorphism that carries the orientation `μ` to `u ν` carries it to no other multiple. -/
theorem exists_preservesOn_iff (hX : TopManifold.IsTopologicalManifold n X)
    (hY : TopManifold.IsTopologicalManifold n Y) (μ : Orientation n X) (ν : Orientation n Y)
    (h : X ≃ₜ Y) {u : ℤˣ} (hne : (manifoldInterior n X).Nonempty)
    (hu : ∀ p ∈ manifoldInterior n X, Carries (localClass μ) (fun q => u • localClass ν q) h p)
    (ε : ℤˣ) : (∃ ν' : Orientation n Y, (∀ y, (ν'.toFun y).val = ε • (ν.toFun y).val) ∧
      μ.PreservesOn ν' h univ) ↔ u = ε := by
  have := hX.t2Space
  have := hY.t2Space
  have hemb : IsOpenEmbedding (univ.domRestrict h) :=
    h.isOpenEmbedding.comp isOpen_univ.isOpenEmbedding_subtypeVal
  have hint : ∀ {p}, p ∈ manifoldInterior n X → h p ∈ manifoldInterior n Y := fun {p} hp =>
    (FiniteTypeFoundations.LocalDegree.mem_manifoldInterior_iff_of_embedding isOpen_univ hemb
      (mem_univ p)).2 hp
  constructor
  · rintro ⟨ν', hν', hP⟩
    obtain ⟨p, hp⟩ := hne
    have h1 := (FiniteTypeFoundations.LocalDegree.preservesOn_iff hX hY isOpen_univ hemb).1 hP p
      (mem_univ p) hp
    have h2 := (hu p hp).unique h1
    rw [(val_eq_smul_iff hY ν ν' ε ⟨h p, hint hp⟩).1 (hν' _)] at h2
    have h3 := (FiniteTypeFoundations.LocalDegree.isFamilyOn_localClass ν hY).ne_neg (hint hp)
    rcases Int.units_eq_one_or u with rfl | rfl <;> rcases Int.units_eq_one_or ε with rfl | rfl
    · rfl
    · exact absurd ((one_smul ℤˣ _).symm.trans (h2.trans (neg_one_zsmul _))) h3
    · exact absurd ((one_smul ℤˣ _).symm.trans (h2.symm.trans (neg_one_zsmul _))) h3
    · rfl
  · rintro rfl
    obtain ⟨ν', hν'⟩ := exists_smul hY ν u
    refine ⟨ν', hν', (FiniteTypeFoundations.LocalDegree.preservesOn_iff hX hY isOpen_univ hemb).2
      fun p _ hp => (hu p hp).congr_target ?_⟩
    exact ((val_eq_smul_iff hY ν ν' u ⟨h p, hint hp⟩).1 (hν' _)).symm

end Orientation

variable {x y : PieceInput}

/-- The part of a piece with the colour `c`: the sides of this colour. -/
def colourSet (x : PieceInput) (c : ℕ) : Set x.space :=
  {p | ∃ u ∈ sideList x.1, x.colourOf u = c ∧
    (p : Fin (x.1.1 + 1) → ℝ) ∈ tetrahedraSpace (x.1.1, [u])}

/-- The signs of the tetrahedra of a piece give the orientation `μ`: at every interior point it is
the class of the signed sum of the tetrahedra. -/
def IsSigned (x : PieceInput) (μ : Orientation 3 x.space) : Prop :=
  ∀ p ∈ manifoldInterior 3 x.space, localClass μ p = relChainClass {p}ᶜ 3 (signChain x.1 x.2.1)

/-- The part of a piece with the colour `c` consists of the boundary points of this colour. -/
theorem mem_colourSet_iff (hx : IsPiece x) {p : x.space} {c : ℕ} : p ∈ colourSet x c ↔
    ∃ hp : p ∈ Canon.manifoldBoundary 3 x.space, hx.boundaryColour ⟨p, hp⟩ = c := by
  constructor
  · rintro ⟨u, hu, rfl, hp⟩
    exact ⟨hx.mem_manifoldBoundary_iff.2 (tetrahedraSpace_subset (c := x.sides) (L := [u])
      (fun m hm => ⟨u, hu, (List.mem_singleton.1 hm) ▸ List.Subset.refl _⟩) hp),
      hx.boundaryColour_eq hu hp⟩
  · rintro ⟨hp, rfl⟩
    obtain ⟨u, hu, h⟩ := hx.exists_side ⟨p, hp⟩
    exact ⟨u, hu, (hx.boundaryColour_eq hu h).symm, h⟩

/-- A homeomorphism of pieces keeps the colours exactly when it takes the parts to the parts of the
same colour. -/
theorem keepsColours_iff (hx : IsPiece x) (hy : IsPiece y) (h : x.space ≃ₜ y.space) :
    KeepsColours x y h ↔ ∀ c, h '' colourSet x c = colourSet y c := by
  rw [keepsColours_iff_boundaryColour hx hy]
  constructor
  · intro H c
    refine Subset.antisymm ?_ fun q hq => ?_
    · rintro _ ⟨p, hp, rfl⟩
      obtain ⟨hpb, hc⟩ := (mem_colourSet_iff hx).1 hp
      exact (mem_colourSet_iff hy).2 ⟨(boundaryImage h ⟨p, hpb⟩).2, (H ⟨p, hpb⟩).trans hc⟩
    · obtain ⟨hqb, hc⟩ := (mem_colourSet_iff hy).1 hq
      obtain ⟨p, hp, rfl⟩ := (Canon.image_manifoldBoundary h).symm.subset hqb
      exact ⟨p, (mem_colourSet_iff hx).2 ⟨hp, (H ⟨p, hp⟩).symm.trans hc⟩, rfl⟩
  · intro H p
    have h1 := (H _).subset (mem_image_of_mem h ((mem_colourSet_iff hx).2 ⟨p.2, rfl⟩))
    obtain ⟨h2, h3⟩ := (mem_colourSet_iff hy).1 h1
    exact h3

/-- The interior in the sense of the proofs. -/
theorem manifoldInterior_eq (hx : IsPiece x) :
    Canon.manifoldInterior 3 x.space = manifoldInterior 3 x.space := by
  have h : Canon.manifoldInterior 3 x.space = (TopManifold.boundary 3 x.space)ᶜ := by
    rw [hx.isTopologicalManifold.boundary_eq_other]
    exact (compl_compl _).symm
  exact h.trans (Set.ext fun p => ⟨fun h {_} => h, fun h => h⟩)

/-- The boundary of the signed sum of the tetrahedra misses the interior points. -/
theorem boundary_mem (hx : IsPiece x) {p : x.space} (hp : p ∈ manifoldInterior 3 x.space) :
    singularChainBoundary x.space 3 (signChain x.1 x.2.1) ∈ singularChainsIn x.space {p}ᶜ 2 := by
  let f : C(tetrahedraSpace x.sides, x.space) :=
    ⟨Set.inclusion hx.sides_subset, continuous_inclusion _⟩
  rw [boundary_signChain hx.isTetrahedronList hx.bounds f fun _ => rfl]
  refine singularChainPush_mem_singularChainsIn_of_forall 2 f (fun q => ?_) _
  intro hq
  have h1 : (p : Fin (x.1.1 + 1) → ℝ) = q := congrArg Subtype.val (mem_singleton_iff.1 hq).symm
  have h2 : p ∈ Canon.manifoldBoundary 3 x.space := hx.mem_manifoldBoundary_iff.2 (h1 ▸ q.2)
  exact h2 ((manifoldInterior_eq hx).symm.subset hp)

/-- The class of a chain that represents an orientation of an open set at each of its points. -/
theorem isFamilyOn_relChainClass {X : Type} [TopologicalSpace X] {S : Set X} [T2Space S]
    (hS : IsOpen S) (hch : ∀ p ∈ S, ∃ e : OpenPartialHomeomorph X
      (ULift.{0} (EuclideanSpace ℝ (Fin 3))), p ∈ e.source)
    {O : singularChain S 3 → S → Prop} (hO : IsOrientation O) {Z : singularChain X 3}
    (h : MapsOrientation ⟨Subtype.val, continuous_subtype_val⟩ O
      fun z p => HomologousRel {p}ᶜ z Z) :
    IsFamilyOn (fun p => relChainClass {p}ᶜ 3 Z) S := by
  obtain ⟨κ, rfl⟩ := ChainOrientation.exists_eq_represents hO
  refine ⟨hS, hch, fun p => (κ.toFun p).val, fun p => ?_, fun p => (κ.toFun p).span_eq_top,
    fun p => ?_⟩
  · obtain ⟨U, hU, hp, z, -, hz⟩ := κ.locally_consistent p
    exact ⟨U, hU, hp, z, hz⟩
  · obtain ⟨z, hz, hzκ⟩ := ChainOrientation.exists_relChainClass {p}ᶜ (κ.toFun p).val
    let ι : C(S, X) := ⟨Subtype.val, continuous_subtype_val⟩
    have hι : MapsTo ι {p}ᶜ {(p : X)}ᶜ := fun _ hq h => hq (Subtype.ext h)
    have hb : singularChainBoundary X 3 (singularChainPush 3 ι z) ∈
        singularChainsIn X {(p : X)}ᶜ (3 - 1) := by
      rw [singularChainBoundary_singularChainPush]
      exact singularChainPush_mem_singularChainsIn _ ι hι hz
    exact (congrArg _ hzκ.symm).trans ((map_relChainClass ι hι hz).trans
      (relChainClass_eq_of_homologousRel hb (h z p ⟨hz, hzκ⟩)))

/-- **The signs of the tetrahedra orient a piece.** -/
theorem exists_isSigned (hx : IsPiece x) : ∃ μ, IsSigned x μ := by
  have := hx.connectedSpace
  have := hx.isTopologicalManifold.t2Space
  obtain ⟨O, hO, hm⟩ := exists_isSignOrientation hx.isTetrahedronList hx.isTopologicalManifold
    hx.bounds
  obtain ⟨o⟩ := hx.isHaken.2.2.2.1
  obtain ⟨hI, hch, -⟩ :=
    FiniteTypeFoundations.LocalDegree.isFamilyOn_localClass o hx.isTopologicalManifold
  rw [← manifoldInterior_eq hx] at hI hch
  have key := isFamilyOn_relChainClass hI hch hO hm
  rw [manifoldInterior_eq hx] at key
  exact FiniteTypeFoundations.LocalDegree.exists_orientation hx.isTopologicalManifold key

/-- A homeomorphism of pieces that has the sign `u` on the interiors carries the orientation of the
first piece to `u` times that of the second. -/
theorem carries_of_hasOrientationSign (hx : IsPiece x) (hy : IsPiece y)
    {μ : Orientation 3 x.space} {ν : Orientation 3 y.space} (hμ : IsSigned x μ)
    (hν : IsSigned y ν) (h : x.space ≃ₜ y.space)
    {O : singularChain (Canon.manifoldInterior 3 x.space) 3 →
      Canon.manifoldInterior 3 x.space → Prop}
    {O' : singularChain (Canon.manifoldInterior 3 y.space) 3 →
      Canon.manifoldInterior 3 y.space → Prop}
    (hO : IsSignOrientation x.1 x.2.1 O) (hO' : IsSignOrientation y.1 y.2.1 O') {u : ℤˣ}
    (hu : HasOrientationSign (interiorMap h) O O' u) {p : x.space}
    (hp : p ∈ manifoldInterior 3 x.space) :
    Carries (localClass μ) (fun q => u • localClass ν q) h p := by
  have hq : h p ∈ Canon.manifoldInterior 3 y.space :=
    (Canon.image_manifoldInterior h).subset
      (mem_image_of_mem h ((manifoldInterior_eq hx).symm.subset hp))
  have hq' : h p ∈ manifoldInterior 3 y.space := (manifoldInterior_eq hy).subset hq
  have hc : MapsTo h {p}ᶜ {h p}ᶜ := fun _ ha hb => ha (h.injective hb)
  have hb : singularChainBoundary y.space 3 (singularChainPush 3 (h : C(x.space, y.space))
      (signChain x.1 x.2.1)) ∈ singularChainsIn y.space {h p}ᶜ 2 := by
    rw [singularChainBoundary_singularChainPush]
    exact singularChainPush_mem_singularChainsIn _ (h : C(x.space, y.space)) hc
      (boundary_mem hx hp)
  refine Carries.intro (e := id) IsOpenEmbedding.id p h.continuous h.injective (localClass μ p)
    (homologyAlong.map_eq_of_eq_id ℤ id _ _ (fun _ => rfl) (localClass μ) p) ?_
  have h1 := (congrArg (homologyAlong.map ℤ h h.continuous h.injective p 3).hom (hμ p hp)).trans
    (map_relChainClass (h : C(x.space, y.space)) hc (boundary_mem hx hp))
  have h2 := relChainClass_eq_of_homologousRel (n := 3) hb
    (homologousRel_push_of_hasOrientationSign hO.1 hO.2 hO'.2 hu hq)
  have h3 := relChainClass_zsmul (n := 3) (boundary_mem hy hq') u
  exact h1.trans (h2.trans (h3.trans (congrArg (fun a => (u : ℤ) • a) (hν _ hq').symm)))

/-- A homeomorphism of pieces with boundary has a sign: it carries the orientation of the first
piece to plus or minus that of the second. -/
theorem hasSign_iff (hx : IsPiece x) (hy : IsPiece y) (hne : sideList x.1 ≠ [])
    {μ : Orientation 3 x.space} {ν : Orientation 3 y.space} (hμ : IsSigned x μ)
    (hν : IsSigned y ν) (h : x.space ≃ₜ y.space) : ∃ u : ℤˣ, ∀ e : Bool,
      (HasSign x y h e ↔ u = bif e then 1 else -1) ∧ (HasSign x y h e ↔
        ∃ ν' : Orientation 3 y.space,
          (∀ q, (ν'.toFun q).val = (bif e then 1 else -1 : ℤˣ) • (ν.toFun q).val) ∧
            μ.PreservesOn ν' h univ) := by
  have hX := hx.isTopologicalManifold
  have hY := hy.isTopologicalManifold
  have := hx.connectedSpace
  have := hy.connectedSpace
  have := hx.compactSpace
  have := hX.t2Space
  have := hY.t2Space
  obtain ⟨O, hO⟩ := exists_isSignOrientation hx.isTetrahedronList hX hx.bounds
  obtain ⟨O', hO'⟩ := exists_isSignOrientation hy.isTetrahedronList hY hy.bounds
  have := hX.pathConnectedSpace_manifoldInterior
  obtain ⟨p⟩ := (inferInstance : Nonempty (manifoldInterior 3 x.space))
  obtain ⟨u, hu⟩ := exists_hasOrientationSign_interiorMap hX.toOther hO.1 hO'.1 h
  refine ⟨u, fun e => ?_⟩
  have key : HasSign x y h e ↔ u = bif e then 1 else -1 := by
    rw [hasSign_iff_hasOrientationSign hx hy hne hO hO' hu e, ← Units.val_inj]
    cases e <;> rfl
  exact ⟨key, key.trans (exists_preservesOn_iff hX hY μ ν h ⟨p, p.2⟩ (fun p hp =>
    carries_of_hasOrientationSign hx hy hμ hν h hO hO' hu hp) _).symm⟩

/-- **The homeomorphisms of the proofs**: pieces with boundary have a homeomorphism that keeps the
colours and has the sign exactly when a homeomorphism takes the part of each colour to the part of
the same colour and carries the orientation of the first piece to that of the second, up to this
sign. -/
theorem signedHomeo_iff (hx : IsPiece x) (hy : IsPiece y) (hne : sideList x.1 ≠ [])
    {μ : Orientation 3 x.space} {ν : Orientation 3 y.space} (hμ : IsSigned x μ)
    (hν : IsSigned y ν) (e : Bool) : SignedHomeo x y e ↔
      ∃ (h : x.space ≃ₜ y.space) (ν' : Orientation 3 y.space),
        (∀ q, (ν'.toFun q).val = (bif e then 1 else -1 : ℤˣ) • (ν.toFun q).val) ∧
          μ.PreservesOn ν' h univ ∧ ∀ c, h '' colourSet x c = colourSet y c := by
  constructor
  · rintro ⟨h, hc, hs⟩
    obtain ⟨u, hu⟩ := hasSign_iff hx hy hne hμ hν h
    obtain ⟨ν', hν', hP⟩ := (hu e).2.1 hs
    exact ⟨h, ν', hν', hP, (keepsColours_iff hx hy h).1 hc⟩
  · rintro ⟨h, ν', hν', hP, hc⟩
    obtain ⟨u, hu⟩ := hasSign_iff hx hy hne hμ hν h
    exact ⟨h, (keepsColours_iff hx hy h).2 hc, (hu e).2.2 ⟨ν', hν', hP⟩⟩

/-- **Without colours and sign** the homeomorphisms of the proofs are the homeomorphisms of
manifolds with boundary patterns, for empty patterns: the pieces, with all their boundary components
in one colour, have a homeomorphism with some sign exactly when they are homeomorphic with the empty
patterns. -/
theorem exists_signedHomeo_iff (hx : IsPiece x) (hy : IsPiece y) (hne : sideList x.1 ≠ [])
    (hX : IsBoundaryPattern (∅ : Set x.space)) (hY : IsBoundaryPattern (∅ : Set y.space)) :
    (∃ e, SignedHomeo (x.recolour []) (y.recolour []) e) ↔
      PatternHomeomorphic ⟨∅, hX⟩ ⟨∅, hY⟩ := by
  constructor
  · rintro ⟨e, h, -, -⟩
    exact ⟨h, image_empty h⟩
  · rintro ⟨h, -⟩
    obtain ⟨μ, hμ⟩ := exists_isSigned (hx.recolour [])
    obtain ⟨ν, hν⟩ := exists_isSigned (hy.recolour [])
    obtain ⟨u, hu⟩ := hasSign_iff (hx.recolour []) (hy.recolour []) hne hμ hν h
    obtain ⟨e, he⟩ : ∃ e : Bool, u = bif e then 1 else -1 := by
      rcases Int.units_eq_one_or u with rfl | rfl
      exacts [⟨true, rfl⟩, ⟨false, rfl⟩]
    have h0 : ∀ (z : PieceInput) v, (z.recolour []).colourOf v = 0 := fun z v => by
      rw [PieceInput.colourOf, PieceInput.recolour, List.getD_eq_getElem?_getD, List.getElem?_map]
      cases (List.range (z.1.1 + 1))[v.getD 0 0]? <;> rfl
    exact ⟨e, h, fun p v _ v' _ _ _ => (h0 x v).trans (h0 y v').symm, (hu e).1.2 he⟩

end Published3.Links.PatternHomeomorphic
