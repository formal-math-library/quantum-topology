/-
The value of a surgery on the binding of an open book modulo two, for all diagrams.
-/
import Canon.Lemmas.Supplements.ContactIndependence.Proofs.FibredPlusGroup
import Canon.Lemmas.RefinedNotions.OpenBookClass.Proofs.GeneratorLimit
import Canon.Lemmas.RefinedNotions.OpenBookClass.TripleImage
import Canon.Lemmas.RefinedNotions.TurnedTwoHandle.Proofs.OfficialImages
import Canon.Lemmas.FurtherProofs.Refutations.OpenBook.Proofs.FrameImages

/-!
# One value for all diagrams of a surgery on a binding

The surgery on the binding of an open book, turned around, carries the homogeneous generators of the
fibred manifold to a class of the base. If the map of one triple carries them to the class of a
generator, then modulo two the maps of all triples, for all homogeneous generators, have that class
as their value, read in the direct limit.

## Main results

* `RefinedNotions.OpenBookClass.exists_map_inclusion_eq`: the class of a generator among all
  structures.
* `RefinedNotions.OpenBookClass.exists_isHomogeneousGenerator_vertex`: homogeneous generators exist.
* `RefinedNotions.OpenBookClass.exists_forall_map_eq`: one value for all triples.
-/

open CategoryTheory Set HeegaardFloer FloerAnalysis StatementNotions
open FurtherTheory.FloerNaturality FurtherProofs.ContactClass FurtherProofs.FloerNaturality
open FloerAnalysis.TurnedTwoHandleTriple (reversed)
open scoped Manifold ContDiff Polynomial ENNReal

noncomputable section

namespace RefinedNotions.OpenBookClass

private local instance : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩

/-- A cycle that two chain maps carry to a cycle and back represents a class that goes to the class
of the other one. -/
theorem exists_map_mk_eq {R : Type} [CommRing R] {C C' : VariableComplex.{0, 0} R}
    {φ : C.carrier →ₗ[R] C'.carrier} {ψ : C'.carrier →ₗ[R] C.carrier}
    (h : IsEquivariantChainMap C.variableMap C.differential C'.variableMap C'.differential φ)
    (h' : IsEquivariantChainMap C'.variableMap C'.differential C.variableMap C.differential ψ)
    {v : C.carrier} {v' : C'.carrier} (e : φ v = v') (e' : ψ v' = v)
    (hv' : Module.AEval'.of C'.variableMap v' ∈ stableCycles C'.variableMap C'.differential) :
    ∃ hv : Module.AEval'.of C.variableMap v ∈ stableCycles C.variableMap C.differential,
      (homologyFunctor R).map (VariableComplex.homMk φ h) (Submodule.Quotient.mk ⟨_, hv⟩) =
        Submodule.Quotient.mk ⟨_, hv'⟩ := by
  obtain ⟨m, hm⟩ := exists_carriesCycles h
  obtain ⟨m', hm'⟩ := exists_carriesCycles h'
  subst e
  obtain ⟨hw, -⟩ := hm' _ hv'
  rw [e'] at hw
  exact ⟨hw, (ConcreteCategory.congr_hom (homologyFunctor_map_homMk hm h) _).trans (hm _ hw).2⟩

section Inclusion

variable {X : BasedThreeManifold} {s : X.SpinClass} (n : FloerVertex X .hat s)

/-- The map of the homology of one structure to that of all generators is the one that the
inclusion of the generators induces. -/
theorem map_inclusion_eq {ι : n.floerGroup →ₗ[(ZMod 2)[X]] n.diagram.homology n.path .hat univ}
    (hι : InducesOnHomology (Finsupp.lmapDomain (ZMod 2) (ZMod 2)
      (Prod.map (fun x => ⟨x.1, trivial⟩) id)) ι) (x : n.floerGroup) :
    (homologyFunctor (ZMod 2)).map (inclusion n) x = ι x :=
  congrArg (fun g => g x) (homologyFunctor_map_homMk (C := vertexComplex n)
    (C' := totalComplex n) hι.2.2 (isEquivariantChainMap_member n).1)

/-- The inclusion of the generators of one structure induces a map on homology. -/
theorem exists_inducesOnHomology_inclusion :
    ∃ ι : n.floerGroup →ₗ[(ZMod 2)[X]] n.diagram.homology n.path .hat univ,
      InducesOnHomology (Finsupp.lmapDomain (ZMod 2) (ZMod 2)
        (Prod.map (fun x => ⟨x.1, trivial⟩) id)) ι := by
  have h := (isEquivariantChainMap_member n).1
  obtain ⟨ι, hι⟩ := exists_carriesCycles (C := vertexComplex n) (C' := totalComplex n) h
  exact ⟨ι, h.2, h.1, hι⟩

variable {n} in
/-- **The class of a generator** among all generators is the image of its class in its structure. -/
theorem exists_map_inclusion_eq {x : n.diagram.spinGenerators s}
    {b : n.diagram.homology n.path .hat univ} (hb : IsGeneratorClass (member n x) b) :
    ∃ g : n.floerGroup, IsGeneratorClass x g ∧
      (homologyFunctor (ZMod 2)).map (inclusion n) g = b := by
  obtain ⟨hx, rfl⟩ := hb
  have e : chainsOn (ZMod 2) Flavour.hat.levels (member n) (Finsupp.single (x, ⟨0, rfl⟩) 1) =
      Finsupp.single (member n x, ⟨0, rfl⟩) 1 := Finsupp.mapDomain_single
  have e' : partOn (ZMod 2) Flavour.hat.levels (injective_member n)
      (Finsupp.single (member n x, ⟨0, rfl⟩) 1) = Finsupp.single (x, ⟨0, rfl⟩) 1 := by
    rw [← e]
    exact LinearMap.congr_fun (partOn_comp_chainsOn (injective_member n)) _
  obtain ⟨hv, e₁⟩ := exists_map_mk_eq (C := vertexComplex n) (C' := totalComplex n)
    (isEquivariantChainMap_member n).1 (isEquivariantChainMap_member n).2 e e' hx
  exact ⟨_, ⟨hv, rfl⟩, e₁⟩

end Inclusion

section Turned

variable {X X₀ : BasedThreeManifold} {L : Knot.Link (𝓡 3) X.carrier 1} {T : Knot.Tube L}
  {Z : BasedCobordism X X₀} {c : X.carrier × unitInterval → Z.bordism.carrier}
  {h : Z.IsTwoHandle T c} {D₀ : AnalyticDiagram (reversed X₀).orientation} {J₀ : D₀.StructurePath}
  {D : AnalyticDiagram (reversed X).orientation} {J : D.StructurePath}

/-- The basepoint of the first diagram of a two-handle turned around. -/
theorem inclusion_basepoint_turned (σ : TurnedTwoHandleTriple h D₀ J₀ D J)
    (hb : D.inclusion D.basepoint = X.basepoint) :
    D₀.inclusion D₀.basepoint = X₀.basepoint := by
  obtain ⟨E, hE⟩ := exists_dualTube_of_isTwoHandle h
  refine E.toBase.injective ((toBase_inclusion E hE σ _).trans ?_)
  rw [E.toBase_basepoint, ← hb]
  exact congrArg D.inclusion σ.surfaceEquiv.2.1.2.2.2.1

end Turned

variable {X : BasedThreeManifold} {K : Knot.Link (𝓡 3) X.carrier 1} {ρ : X.carrier → ℂ}
  {S : BindingSurgery X K ρ} {s : (reversed X).SpinClass}

section Generators

variable (h : HasCyclicPlusGroup S) (m : FloerVertex (reversed S.result) .hat S.canonicalClass)
  (o : m.diagram.Orientations)

include h

/-- Homogeneous generators exist at every vertex of the fibred manifold. -/
theorem exists_isHomogeneousGenerator_vertex : ∃ a, m.diagram.IsHomogeneousGenerator o m.path
    (m.diagram.spinGenerators S.canonicalClass) a := by
  have hd := genus_pos_of_bindingSurgery S m.diagram
  have hd' : 0 < m.diagram.genus + 1 - 1 := hd
  obtain ⟨e⟩ := Supplements.ContactIndependence.nonempty_plusGroup_equiv h m hd o
  exact (isHomogeneousGenerator_of_equiv hd' (levelDifferential_plus_comp_self_of_antichain
    (FloerTheory.GenericPaths.isRegular_of_mem hd' m.mem_generic)
    (FloerTheory.GenericPaths.hasDomainAntichain_of_isAdmissibleFor hd' m.isAdmissible) o) e).1

variable {m o} in
/-- **Homogeneous generators** of the fibred manifold of a surgery on a binding reduce to
generators of the plus group modulo two. -/
theorem isPlusGenerator_of_isHomogeneousGenerator
    {a : m.diagram.integralHomology o m.path .hat (m.diagram.spinGenerators S.canonicalClass)}
    {g : m.floerGroup}
    (ha : m.diagram.IsHomogeneousGenerator o m.path (m.diagram.spinGenerators S.canonicalClass) a)
    (hg : IsModTwoReduction a g) :
    IsPlusGenerator m.path (m.diagram.spinGenerators S.canonicalClass) g :=
  FurtherProofs.OpenBook.isPlusGenerator_vertex m o (genus_pos_of_bindingSurgery S m.diagram)
    (Supplements.ContactIndependence.nonempty_plusGroup_equiv h m
      (genus_pos_of_bindingSurgery S m.diagram) o) ha hg

end Generators

/-- The map of a two-handle turned around exists for the vertices of the two ends. -/
theorem exists_isMap_vertex {n₀ : FloerVertex (reversed S.result) .hat S.canonicalClass}
    {n : FloerVertex (reversed X) .hat s}
    (σ : TurnedTwoHandleTriple S.isTwoHandle n₀.diagram n₀.path n.diagram n.path) :
    ∃ m, σ.IsMap (n₀.diagram.spinGenerators S.canonicalClass) univ m := by
  have hd := pos_of_turnedTwoHandle σ
  have hd' := pos_of_turnedTwoHandle' σ
  obtain ⟨m, hm, -⟩ := exists_isMap_turned σ (hd := hd) (hd' := hd')
    (FloerTheory.GenericPaths.isRegular_of_mem hd n₀.mem_generic)
    (FloerTheory.GenericPaths.isRegular_of_mem hd' n.mem_generic)
    (HeegaardFloer.isClassClosed_spinGenerators hd S.canonicalClass)
  exact ⟨m, hm⟩

/-- **One value for all diagrams.** If one triple carries the homogeneous classes to the class of a
generator, every map of every triple carries their reductions to the element that is that class in
the direct limit. -/
theorem exists_forall_map_eq (hS : HasCyclicPlusGroup S)
    {n₀' : FloerVertex (reversed S.result) .hat S.canonicalClass}
    {n' : FloerVertex (reversed X) .hat s}
    {σ' : TurnedTwoHandleTriple S.isTwoHandle n₀'.diagram n₀'.path n'.diagram n'.path}
    {v : n'.diagram.spinGenerators s} (hσ' : HasTripleImage σ' S.canonicalClass (member n' v)) :
    ∃ g' : n'.floerGroup, IsGeneratorClass v g' ∧
      ∀ {n₀ : FloerVertex (reversed S.result) .hat S.canonicalClass}
        {n : FloerVertex (reversed X) .hat s}
        (σ : TurnedTwoHandleTriple S.isTwoHandle n₀.diagram n₀.path n.diagram n.path)
        {y : n.floerGroup}, FloerLimit.of n y = FloerLimit.of n' g' → ∀ o a (g : n₀.floerGroup) m,
          n₀.diagram.IsHomogeneousGenerator o n₀.path
            (n₀.diagram.spinGenerators S.canonicalClass) a → IsModTwoReduction a g →
          σ.IsMap (n₀.diagram.spinGenerators S.canonicalClass) univ m →
            m g = (homologyFunctor (ZMod 2)).map (inclusion n) y := by
  obtain ⟨o'⟩ := n₀'.diagram.nonempty_orientations
  obtain ⟨a', ha'⟩ := exists_isHomogeneousGenerator_vertex hS n₀' o'
  obtain ⟨g₁, hg₁, -⟩ := FloerTheory.ContactClass.existsUnique_reducesModTwo_vertex n₀' o' a'
  obtain ⟨μ, hμ⟩ := exists_isMap_vertex σ'
  obtain ⟨g', hg', e⟩ := exists_map_inclusion_eq (hσ'.modTwo o' a' g₁ μ ha' hg₁ hμ)
  exact ⟨g', hg', fun σ y hy o a g m ha hg hm => map_eq_of_isMap_binding σ' σ hμ hm
    (floerLimit_of_eq_of_isPlusGenerator (isPlusGenerator_of_isHomogeneousGenerator hS ha' hg₁)
      (isPlusGenerator_of_isHomogeneousGenerator hS ha hg)) hy.symm e.symm⟩

end RefinedNotions.OpenBookClass

end
