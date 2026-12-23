/-
The quotient of the chambers by the deck group.
-/
import Canon.Lemmas.Manifold3.ColourCover.Chambers.Basic
import Canon.Lemmas.Port.Topology.CoveringSecondCountable
import Canon.Lemmas.Topology.IntermediateCovering

/-!
# The quotient of the chambers by the deck group

The chambers are connected.  Their quotient by the deck group covers the colour cover; in it the
chamber of the neutral element is a copy of the manifold.

## Main definitions

* `Manifold3.ColourPattern.RootQuotient`, with `Manifold3.ColourPattern.toRoot` and
  `Manifold3.ColourPattern.rootCover`.

## Main results

* `Manifold3.ColourPattern.preconnectedSpace_chambers`;
* `Manifold3.ColourPattern.isCoveringMap_rootCover`.
-/

attribute [-simp] CoxeterMatrix.toCoxeterSystem_simple

noncomputable section

open Set Topology TopManifold CoxeterExtension

namespace Manifold3.ColourPattern

variable {N W : Type} [TopologicalSpace N] [TopologicalSpace W] (P : ColourPattern N) (p : W → N)

/-- The deck group in the extension. -/
abbrev RootGroup : Subgroup (P.Symmetry p) := (incl (P.isInvariant_faceGraph p)).range

/-- The quotient of the chambers by the deck group. -/
abbrev RootQuotient : Type := MulAction.orbitRel.Quotient (P.RootGroup p) (P.Chambers p)

/-- The map to the quotient by the deck group. -/
abbrev toRoot (u : P.Chambers p) : P.RootQuotient p := Quotient.mk'' u

variable {P p}

/-- The deck group consists of even elements. -/
theorem rootGroup_le_Even : P.RootGroup p ≤ P.Even p := by
  rintro _ ⟨δ, rfl⟩
  exact mem_Even_iff.2 fun b => by simp [incl]

/-- Points with the same image differ by a deck transformation. -/
theorem toRoot_eq_iff {a c : P.Chambers p} :
    P.toRoot p a = P.toRoot p c ↔ ∃ δ, incl (P.isInvariant_faceGraph p) δ • c = a := by
  refine Quotient.eq''.trans ?_
  change a ∈ MulAction.orbit (P.RootGroup p) c ↔ _
  constructor
  · rintro ⟨⟨_, δ, rfl⟩, h⟩
    exact ⟨δ, h⟩
  · rintro ⟨δ, h⟩
    exact ⟨⟨_, δ, rfl⟩, h⟩

/-- The image of a point of a chamber under a deck transformation. -/
theorem incl_smul_chamber (δ : Port.deckTransformations p)
    (d : (P.faceGraph p).coxeterMatrix.Group) (w : W) :
    incl (P.isInvariant_faceGraph p) δ • P.chamber p d w =
      P.chamber p (autHom (P.isInvariant_faceGraph p) δ d) (δ • w) := by
  rw [smul_chamber, right_incl]
  simp [incl]

/-- Even elements keep the map to the colour cover. -/
theorem toCover_smul {z : P.Symmetry p} (hz : z ∈ P.Even p) (a : P.Chambers p) :
    P.toCover p (z • a) = P.toCover p a := by
  obtain ⟨d, w, rfl⟩ := MirrorSpace.exists_cell a
  refine (P.mk_eq_mk_iff (c := P.parity p _) (d := P.parity p d)).2
    ⟨z.right.2 w, fun b _ => parity_eq_iff.2 ?_⟩
  rw [map_mul, colourSign_autHom, mem_Even_iff.1 hz, one_mul]

variable (P p) in
/-- The map from the quotient by the deck group to the colour cover. -/
def rootCover : P.RootQuotient p → P.Cover :=
  Quotient.lift (P.toCover p) fun a c (h : a ∈ MulAction.orbit (P.RootGroup p) c) => by
    obtain ⟨⟨z, hz⟩, rfl⟩ := h
    exact toCover_smul (rootGroup_le_Even hz) c

/-- The map from the quotient on an image. -/
@[simp] theorem rootCover_toRoot (a : P.Chambers p) :
    P.rootCover p (P.toRoot p a) = P.toCover p a := rfl

/-- The quotient map is open. -/
theorem isOpenMap_toRoot : IsOpenMap (P.toRoot p) := fun O hO => by
  rw [isOpen_coinduced]
  change IsOpen (P.toRoot p ⁻¹' (P.toRoot p '' O))
  have h : P.toRoot p ⁻¹' (P.toRoot p '' O) =
      ⋃ δ, (fun a => incl (P.isInvariant_faceGraph p) δ • a) ⁻¹' O := by
    ext a
    simp only [mem_preimage, mem_image, mem_iUnion]
    constructor
    · rintro ⟨o, ho, h⟩
      obtain ⟨δ, hδ⟩ := toRoot_eq_iff.1 h
      exact ⟨δ, hδ ▸ ho⟩
    · rintro ⟨δ, h⟩
      exact ⟨_, h, toRoot_eq_iff.2 ⟨δ, rfl⟩⟩
  exact h ▸ isOpen_iUnion fun δ => hO.preimage (continuous_const_smul _)

/-- **The chambers are connected.** -/
theorem preconnectedSpace_chambers [PreconnectedSpace W] : PreconnectedSpace (P.Chambers p) := by
  refine ⟨isPreconnected_of_forall_pair fun a _ c _ => ?_⟩
  obtain ⟨d, w, rfl⟩ := MirrorSpace.exists_cell a
  obtain ⟨d', w', rfl⟩ := MirrorSpace.exists_cell c
  suffices h : ∀ e, connectedComponent (P.chamber p (1 : (P.faceGraph p).coxeterMatrix.Group) w) =
      connectedComponent (P.chamber p e w) by
    refine ⟨connectedComponent (P.chamber p 1 w), subset_univ _, h d ▸ mem_connectedComponent, ?_,
      isPreconnected_connectedComponent⟩
    rw [h d']
    exact (isPreconnected_range (MirrorSpace.continuous_cell d')).subset_connectedComponent
      (mem_range_self w) (mem_range_self w')
  intro e
  induction e using (P.faceGraph p).coxeterMatrix.toCoxeterSystem.simple_induction_left with
  | one => rfl
  | mul_simple_left e u ih =>
    obtain ⟨x, hx⟩ := u.isConnected.nonempty
    -- the translate by the reflection of `u` shares the copy of `x` with the first chamber
    let g : P.Symmetry p := gen (P.isInvariant_faceGraph p) u
    have hg : ∀ e' y, g • P.chamber p e' y = P.chamber p
        ((P.faceGraph p).coxeterMatrix.toCoxeterSystem.simple u * e') y := fun e' y => by
      rw [smul_chamber]
      simp [g, gen]
    have hx1 : g • P.chamber p 1 x = P.chamber p 1 x := by
      rw [hg, mul_one]
      exact (one_mul ((P.faceGraph p).coxeterMatrix.toCoxeterSystem.simple u)) ▸
        Development.cell_mul_simple 1 (show u ∈ mirrorsAt (P.mirrors p) x from hx)
    have h1 : connectedComponent (P.chamber p 1 x) = connectedComponent (P.chamber p 1 w) :=
      connectedComponent_eq ((isPreconnected_range
        (MirrorSpace.continuous_cell 1)).subset_connectedComponent (mem_range_self x)
        (mem_range_self w))
    have hmap := (continuous_const_smul g).image_connectedComponent_subset (P.chamber p 1 w)
    have hfix : connectedComponent (g • P.chamber p 1 w) = connectedComponent (P.chamber p 1 w) :=
      connectedComponent_eq (hmap ⟨_, (h1 ▸ mem_connectedComponent :
        P.chamber p 1 x ∈ connectedComponent (P.chamber p 1 w)), hx1⟩) |>.trans h1
    refine hfix.symm.trans (connectedComponent_eq ?_)
    rw [← hg]
    exact hmap ⟨_, ih ▸ mem_connectedComponent, rfl⟩

variable [T2Space N] [T2Space W] [SimplyConnectedSpace W] [LocallyPathConnectedSpace W]

/-- **The quotient by the deck group covers the colour cover.** -/
theorem isCoveringMap_rootCover (hp : IsCoveringMap p) (hps : Function.Surjective p)
    (hcol : ∀ b, ∃ f, P.colour f = b) : IsCoveringMap (P.rootCover p) := by
  refine Canon.isCoveringMap_of_comp_quotient_subgroup (isQuotientCoveringMap_toCover hp hps hcol)
    isQuotientMap_quotient_mk' ((P.RootGroup p).subgroupOf (P.Even p)) (fun {a c} => ?_)
    fun _ => rfl
  refine Quotient.eq''.trans ?_
  change a ∈ MulAction.orbit (P.RootGroup p) c ↔ _
  constructor
  · rintro ⟨⟨z, hz⟩, h⟩
    exact ⟨⟨z, rootGroup_le_Even hz⟩, hz, h⟩
  · rintro ⟨⟨z, hz'⟩, hz, h⟩
    exact ⟨⟨z, hz⟩, h⟩

omit [T2Space N] [T2Space W] [LocallyPathConnectedSpace W] in
/-- The quotient by the deck group is connected. -/
theorem preconnectedSpace_rootQuotient : PreconnectedSpace (P.RootQuotient p) :=
  have := preconnectedSpace_chambers (P := P) (p := p)
  (Quotient.mk''_surjective.denseRange).preconnectedSpace continuous_quotient_mk'

/-- The chambers are Hausdorff. -/
theorem t2Space_chambers (hp : IsCoveringMap p) (hps : Function.Surjective p)
    (hcol : ∀ b, ∃ f, P.colour f = b) : T2Space (P.Chambers p) :=
  Port.t2Space_of_isCoveringMap (isQuotientCoveringMap_toCover hp hps hcol).isCoveringMap

/-- The quotient by the deck group is Hausdorff. -/
theorem t2Space_rootQuotient (hp : IsCoveringMap p) (hps : Function.Surjective p)
    (hcol : ∀ b, ∃ f, P.colour f = b) : T2Space (P.RootQuotient p) :=
  Port.t2Space_of_isCoveringMap (isCoveringMap_rootCover hp hps hcol)

/-- The quotient by the deck group is second countable. -/
theorem secondCountableTopology_rootQuotient [CompactSpace N] (hp : IsCoveringMap p)
    (hps : Function.Surjective p) (hcol : ∀ b, ∃ f, P.colour f = b) :
    SecondCountableTopology (P.RootQuotient p) :=
  have := P.isTopologicalManifold_cover.secondCountableTopology
  have := preconnectedSpace_rootQuotient (P := P) (p := p)
  Port.secondCountableTopology_of_isCoveringMap (isCoveringMap_rootCover hp hps hcol)

/-- The quotient by the deck group has the charts of the colour cover. -/
theorem exists_chart_rootQuotient (hp : IsCoveringMap p) (hps : Function.Surjective p)
    (hcol : ∀ b, ∃ f, P.colour f = b) (v : P.RootQuotient p) :
    ∃ (φ : OpenPartialHomeomorph N (EuclideanQuadrant 3)) (hφ : P.IsColourChart φ)
      (e : OpenPartialHomeomorph (P.RootQuotient p) P.Cover),
      v ∈ e.source ∧ P.base (P.rootCover p v) ∈ φ.source ∧ ⇑e = P.rootCover p ∧
        v ∈ (e.trans (liftChart hφ)).source := by
  obtain ⟨φ, hφ, hx⟩ := P.exists_isColourChart (P.base (P.rootCover p v))
  obtain ⟨e, hve, he⟩ := (isCoveringMap_rootCover hp hps hcol).isLocalHomeomorph v
  refine ⟨φ, hφ, e, hve, hx, he.symm, hve, ?_⟩
  show e v ∈ P.base ⁻¹' φ.source
  rw [mem_preimage, ← he]
  exact hx

/-- **The quotient by the deck group is a manifold.** -/
theorem isTopologicalManifold_rootQuotient [CompactSpace N] (hp : IsCoveringMap p)
    (hps : Function.Surjective p) (hcol : ∀ b, ∃ f, P.colour f = b) :
    IsTopologicalManifold 3 (P.RootQuotient p) := by
  have := t2Space_rootQuotient hp hps hcol
  have := secondCountableTopology_rootQuotient hp hps hcol
  refine isTopologicalManifold_of_forall_exists_chart fun v => ?_
  obtain ⟨φ, hφ, e, -, -, -, hv⟩ := exists_chart_rootQuotient hp hps hcol v
  exact ⟨e.trans (liftChart hφ), hv⟩

end Manifold3.ColourPattern

end
