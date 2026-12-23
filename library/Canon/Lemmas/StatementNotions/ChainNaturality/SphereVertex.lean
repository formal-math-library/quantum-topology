/-
A vertex of genus zero of the three-sphere that regular choices join to itself.
-/
import Canon.FloerAnalysis.Naturality.SmallPerturbation
import Canon.Lemmas.FloerAnalysis.Naturality.InducedOnHomology
import Canon.Lemmas.FloerAnalysis.Naturality.SphereVertices
import Canon.Lemmas.HeegaardFloer.ComplexStructurePath

/-!
# A vertex of the three-sphere

At a generic path of the diagram of genus zero the constant family consists of regular choices.

## Main result

* `StatementNotions.ChainNaturality.exists_vertex`.
-/

open FloerAnalysis HeegaardFloer Set
open scoped Manifold ContDiff

namespace StatementNotions.ChainNaturality

open StabilisationExample (baseSphere)

/-- For every flavour the three-sphere has a vertex of genus zero with a generator, at which the
constant family consists of regular choices. -/
theorem exists_vertex (f : Flavour) :
    ∃ n : FloerVertex baseSphere f SphereVertices.frameClass, n.diagram.genus = 0 ∧
      Nonempty (n.diagram.spinGenerators SphereVertices.frameClass) ∧
      AreJoinedByRegularChoices SphereVertices.frameClass n.diagram n.path n.diagram n.path ∧
      IsImageDiagram (Diffeomorph.refl (𝓡 3) baseSphere.carrier ∞) n.diagram n.diagram
        (Homeomorph.refl _) := by
  have : PreconnectedSpace SphereDiagram.analyticDiagram.Surface :=
    inferInstanceAs (PreconnectedSpace (OnePoint ℂ))
  obtain ⟨J, hJ⟩ := GenericPaths.nonempty_of_genus_eq_zero SphereDiagram.analyticDiagram rfl
  let n : FloerVertex baseSphere f SphereVertices.frameClass :=
    ⟨SphereDiagram.analyticDiagram, J, rfl,
      SphereVertices.isAdmissibleFor_of_genus_eq_zero _ rfl _ _, hJ⟩
  have hi : IsImageDiagram (Diffeomorph.refl (𝓡 3) baseSphere.carrier ∞) n.diagram n.diagram
      (Homeomorph.refl _) := by
    refine ⟨rfl, image_id _, image_id _, rfl, ?_, ?_, rfl⟩ <;>
      simp only [Diffeomorph.coe_refl, image_id]
  refine ⟨n, rfl, ⟨⟨_, SphereDiagram.spinGenerators_nonempty.some_mem⟩⟩,
    ⟨SphereVertices.isAdmissibleFor_of_genus_eq_zero _ rfl _ _, fun _ => n.diagram, fun _ => n.path,
      fun _ => Homeomorph.refl _, fun _ => id, rfl, rfl,
      fun t _ => ⟨⟨hi, fun x => (carries_id_iff x x).2 rfl, image_id _, rfl, fun p v w => ?_⟩,
        n.mem_generic.1, ?_⟩,
      fun _ _ => ⟨(Diffeomorph.refl _ _ _).isLocalDiffeomorph,
        fun x => (Diffeomorph.refl _ _ _).isLocalDiffeomorph x.1⟩,
      ⟨fun _ _ => Complex.I • ContinuousLinearMap.id ℝ ℂ, fun p _ z _ v => ?_,
        (ComplexStructurePath.contMDiff_tangent_smul_I.comp contMDiff_snd).contMDiffOn⟩,
      ⟨fun p => n.path p.2, fun p _ z _ v => ?_, ?_⟩⟩, hi⟩
  · erw [mfderiv_id]
    rfl
  · rintro _ ⟨x, -, rfl⟩ _ ⟨y, -, rfl⟩ φ - - -
    exact n.mem_generic.2.2 ⟨x.1, x.2⟩ ⟨y.1, y.2⟩ φ
  · erw [mfderiv_id]
    rfl
  · erw [mfderiv_id]
    rfl
  · exact n.mem_generic.1.1.2.comp (((contDiff_snd (E := ℝ) (F := ℝ)).contMDiff.comp
      contMDiff_fst).prodMk contMDiff_snd).contMDiffOn fun _ h => ⟨h.1.2, trivial⟩

end StatementNotions.ChainNaturality
