/-
The laws of the theory of contact classes over the field with two elements.
-/
import Canon.HeegaardFloer.ContactClass.Proofs
import Canon.Lemmas.RefinedNotions.ClosedTwist.InfiniteGenus
import Canon.Lemmas.RefinedNotions.ClosedTwist.Proofs.ClosedGenerators
import Canon.Lemmas.RefinedNotions.ClosedTwist.Proofs.ContactTriples
import Canon.Lemmas.RefinedNotions.ClosedTwist.Proofs.HatContacts
import Canon.Lemmas.RefinedNotions.ClosedTwist.Proofs.SideValues
import Canon.Lemmas.RefinedNotions.ClosedTwist.Proofs.ThinSurgery
import Canon.Lemmas.RefinedNotions.OpenBookClass.Proofs.LeastClass
import Canon.Lemmas.RefinedNotions.OpenBookClass.Proofs.TripleValue
import Canon.Lemmas.RefinedNotions.TurnedTwoHandle.Proofs.SquareTotals

/-!
# The laws of contact classes over the field with two elements

The contact elements and the fundamental classes of fibred manifolds obey the laws of
`ContactClasses.IsCompatible`.  If a triple carries the generator of one contact diagram to that of
another, the classes of the two go to each other at the side of the triple.

## Main results

* `RefinedNotions.goesTo_of_carriesClass`: classes of generators that are carried to each other.
* `RefinedNotions.isCompatible_hatContacts`: the laws.
-/

open Set FloerAnalysis HeegaardFloer Manifold3 StatementNotions
open FurtherTheory.FloerNaturality FurtherProofs.ContactClass
open FloerAnalysis.TurnedTwoHandleTriple (reversed)
open scoped Manifold ENNReal Polynomial

namespace RefinedNotions

open OpenBookClass ClosedTwist

private local instance : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩

variable {X X₀ : BasedThreeManifold} {C : Knot.Link (𝓡 3) X.carrier 1} {T : Knot.Tube C}
  {E : DualTube X X₀ T} {k : (reversed X₀).SpinClass} {s : (reversed X).SpinClass}
  {W : BasedSide X}

/-- The class of a generator among all generators is the image of its class in its structure. -/
theorem isGeneratorClass_map_inclusion {Y : BasedThreeManifold} {t : Y.SpinClass}
    {n : FloerVertex Y .hat t} {x : n.diagram.spinGenerators t} {a : n.floerGroup}
    (ha : IsGeneratorClass x a)
    {ι : n.floerGroup →ₗ[(ZMod 2)[X]] n.diagram.homology n.path .hat univ}
    (hι : InducesOnHomology (Finsupp.lmapDomain (ZMod 2) (ZMod 2)
      (Prod.map (fun x => ⟨x.1, trivial⟩) id)) ι) : IsGeneratorClass (member n x) (ι a) := by
  obtain ⟨hx, rfl⟩ := ha
  obtain ⟨hfx, e⟩ := hι.2.2 _ hx
  have key : Finsupp.lmapDomain (ZMod 2) (ZMod 2) (Prod.map (fun x => ⟨x.1, trivial⟩) id)
      (Finsupp.single (x, (⟨0, rfl⟩ : Flavour.hat.levels)) 1) =
        Finsupp.single (member n x, ⟨0, rfl⟩) 1 := Finsupp.mapDomain_single
  exact (show HasClass _ _ from key ▸ ⟨hfx, e.symm⟩)

/-- A map, read on the elements of a smaller set of generators. -/
theorem inducesOnHomology_comp_mapDomain {R : Type*} [CommRing R] {G G' Y : Type*} {L : Set ℤ}
    {c : G → G → ℤ → R} {c' : G' → G' → ℤ → R} {c'' : Y → Y → ℤ → R} {F : G' → Y → ℤ → R}
    {e : G → G'} {f : levelHomology c' L →ₗ[R[X]] levelHomology c'' L}
    {ι : levelHomology c L →ₗ[R[X]] levelHomology c' L}
    (hf : InducesOnHomology (levelMap F L) f)
    (hι : InducesOnHomology (Finsupp.lmapDomain R R (Prod.map e id)) ι) :
    InducesOnHomology (levelMap (fun x => F (e x)) L) (f ∘ₗ ι) :=
  levelMap_comp_mapDomain F e L ▸ hf.comp hι

variable {Z : BasedCobordism X X₀} {κ : X.carrier × unitInterval → Z.bordism.carrier}
  {hZ : Z.IsTwoHandle T κ}

/-- **The map on some of the generators** is that on all of them. -/
theorem eq_comp_of_isMap {D₀ : AnalyticDiagram (-X₀.orientation)} {J₀ : D₀.StructurePath}
    {D : AnalyticDiagram (-X.orientation)} {J : D.StructurePath}
    {σ : TurnedTwoHandleTriple hZ D₀ J₀ D J} {G₀ : Set D₀.Generator}
    {μ : D₀.homology J₀ .hat G₀ →ₗ[(ZMod 2)[X]] D.homology J .hat univ}
    {m : D₀.homology J₀ .hat univ →ₗ[(ZMod 2)[X]] D.homology J .hat univ}
    (hμ : σ.IsMap G₀ univ μ) (hm : σ.IsMap univ univ m)
    {ι : D₀.homology J₀ .hat G₀ →ₗ[(ZMod 2)[X]] D₀.homology J₀ .hat univ}
    (hι : InducesOnHomology (Finsupp.lmapDomain (ZMod 2) (ZMod 2)
      (Prod.map (fun x => ⟨x.1, trivial⟩) id)) ι) : μ = m ∘ₗ ι := by
  have := INV.compactSpace_surface D₀.isDiagram
  obtain ⟨J₂, ⟨⟨θ, hθ⟩, h₁⟩, -, h₂⟩ := (hμ.and_of_compactSpace hm).exists_path
  obtain ⟨L, hL, hL'⟩ := FloerTheory.TriangleEdges.exists_family_and
    (σ.exists_isNearlySymmetric.imp fun _ h => h.1)
    (σ.exists_isNearlySymmetric.imp fun _ h => h.2.1) (h₁ θ hθ) (h₂ θ hθ)
  have h3 := inducesOnHomology_comp_mapDomain
    (F := fun x y n => σ.coefficient L θ univ univ x y n) hL' hι
  have h4 : InducesOnHomology (levelMap (fun x y n => σ.coefficient L θ G₀ univ x y n) _) μ := hL
  have h5 : InducesOnHomology (levelMap (fun x y n => σ.coefficient L θ G₀ univ x y n) _)
    (m ∘ₗ ι) := h3
  exact h4.unique h5

/-- **Generators that are carried to each other** by the maps of a two-handle: their classes go to
each other at its side. -/
theorem goesTo_of_carriesClass
    (hE : ∀ y, E.toBase y ∉ T.closedTube → Z.bordism.outEnd y = κ (E.toBase y, 1))
    {n₀ : FloerVertex (reversed X₀) .hat k} {n : FloerVertex (reversed X) .hat s}
    {σ : TurnedTwoHandleTriple hZ n₀.diagram n₀.path n.diagram n.path}
    (hW : n.side = turnedSide W) {x : n₀.diagram.spinGenerators k} {y : n.diagram.spinGenerators s}
    (h : CarriesClass σ x.1 y.1) {a : n₀.floerGroup} (ha : IsGeneratorClass x a)
    {b : n.floerGroup} (hb : IsGeneratorClass y b) :
    hatClasses.GoesTo E W (FloerLimit.of n₀ a) (FloerLimit.of n b) := by
  have hd := pos_of_turnedTwoHandle σ
  have hd' := pos_of_turnedTwoHandle' σ
  have hJ₀ := FloerTheory.GenericPaths.isRegular_of_mem hd n₀.mem_generic
  have hJ := FloerTheory.GenericPaths.isRegular_of_mem hd' n.mem_generic
  obtain ⟨μ, hμ, -⟩ := exists_isMap_turned σ hJ₀ hJ
    (HeegaardFloer.isClassClosed_spinGenerators hd k)
  obtain ⟨m, hm, -⟩ := exists_isMap_turned σ hJ₀ hJ (FlavourLevels.isClassClosed_univ _)
  obtain ⟨ι, hι⟩ := exists_inducesOnHomology_inclusion n₀
  obtain ⟨ι', hι'⟩ := exists_inducesOnHomology_inclusion n
  have e := eq_comp_of_isMap hμ hm hι
  refine goesTo_of_isMap σ hE hW hμ ?_
  rw [e, map_inclusion_eq n hι' b]
  exact eq_of_isGeneratorClass (h.modTwo m hm _ (isGeneratorClass_map_inclusion ha hι))
    (isGeneratorClass_map_inclusion hb hι')

variable {α : (x : X.carrier) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}

/-- The distinguished generator of a contact diagram has a class. -/
theorem exists_isGeneratorClass_contactDiagram (D : ContactDiagram X α s) :
    ∃ g : D.vertex.floerGroup, IsGeneratorClass D.generator g :=
  (FloerTheory.ContactClass.existsUnique_isGeneratorClass D.vertex D.generator.1 D.isContactDiagram
    (isAdmissible_of_isContactDiagram D.isContactDiagram) D.generator.2).exists

open scoped Classical in
/-- **The contact element** is the class of the generator of each contact diagram. -/
theorem exists_isGeneratorClass_of_isContactElement (hα : IsContactForm X.orientation α)
    (D : ContactDiagram X α s) {c : FloerLimit (reversed X) .hat s}
    (hc : IsContactElement X α (DirectSum.of (FloerLimit (reversed X) .hat) s c)) :
    ∃ g, IsGeneratorClass D.generator g ∧ FloerLimit.of D.vertex g = c := by
  obtain ⟨c₀, hc₀, -⟩ := exists_isContactElement hα (hasCarriedDiagrams X.orientation X.basepoint α)
  obtain ⟨g, hg⟩ := exists_isGeneratorClass_contactDiagram D
  exact ⟨g, hg, DirectSum.of_injective s (((hc₀ _).1
    ⟨s, D.vertex, D.generator, g, D.isContactDiagram, hg, rfl⟩).trans ((hc₀ _).1 hc).symm)⟩

/-- **The laws of contact classes over the field with two elements.** -/
theorem isCompatible_hatContacts : hatContacts.IsCompatible where
  exists_isFundamental hB S hS := by
    obtain ⟨n, a, ha, -⟩ := exists_floerVertex_isPlusGenerator (hasCyclicPlusGroup hB S hS)
    exact ⟨_, n, a, ha, rfl⟩
  exists_isContact {X α} hα := by
    obtain ⟨v, hv, hαv⟩ := exists_field_pos hα
    have hs : IsContactSpinClass X.orientation α (Manifold.VectorFieldClass.mk v hv) :=
      ⟨hα, v, hv, hαv, rfl⟩
    obtain ⟨D⟩ := (nonempty_contactDiagram_iff hα).2 hs
    obtain ⟨g, hg⟩ := exists_isGeneratorClass_contactDiagram D
    exact ⟨_, FloerLimit.of D.vertex g, hs, _, D.vertex, D.generator, g, D.isContactDiagram, hg,
      rfl⟩
  goesTo_binding _ S _ _ _ _ _ _ _ _ hW hW' h := goesTo_of_isTubeSide S.isTwoHandle.2.1
    (.inl fun n => genus_pos_of_bindingSurgery S n.diagram) hW hW' h
  goesTo_core _ hC hw _ _ _ _ _ _ hW hW' h :=
    goesTo_of_isTubeSide hw (.inr fun _ n => hC.genus_pos n.diagram) hW hW' h
  goesTo_contact h hC hw _ _ _ _ hc hc' := by
    obtain ⟨Z, κ, hZ, D, D', σ, hE, hσ⟩ := h.exists_contactDiagram hw hc.1 hc'.1
    obtain ⟨g, hg, rfl⟩ := exists_isGeneratorClass_of_isContactElement hc.1.1 D hc.2
    obtain ⟨g', hg', rfl⟩ := exists_isGeneratorClass_of_isContactElement hc'.1.1 D' hc'.2
    obtain ⟨W, hW, hWT⟩ := exists_isTubeSide_turned σ
    exact ⟨W, hWT, goesTo_of_carriesClass hE hW hσ hg hg'⟩
  goesTo_fibred hB hB' S S' C P E hP hC hi hw v hv hSv g hg hS hS' a b ha hb W hW := by
    obtain ⟨n₀, a, ha, rfl⟩ := ha
    obtain ⟨n, b, hb, rfl⟩ := hb
    exact goesTo_of_isPlusGenerator hB' (hasCyclicPlusGroup hB S ⟨g, by omega, hS⟩)
      (hasCyclicPlusGroup hB' S' ⟨g, by omega, hS'⟩) (by omega) hS hS' hw hP hC E hv hSv hW ha hb
  hasTotals Q _ _ _ _ _ _ _ D _ hD hfT hfS hwT hwS := Q.hasTotals D hD hfT hfS hwT hwS

end RefinedNotions
