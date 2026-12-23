/-
A triangulated lens space is not its own mirror image.
-/
import Canon.Lemmas.FiniteGauge.LensStateSum
import Canon.Lemmas.SimplicialComplex.PLHomeomorphic
import Canon.Lemmas.StateSum.DijkgraafWitten
import Canon.Lemmas.StateSum.FamilyInvariance
import Canon.Lemmas.Triangulation.LensSingularManifold
import Canon.Lemmas.Triangulation.NegSigns

/-!
# A lens space and its mirror image

No orientation-preserving piecewise-linear homeomorphism leads from the triangulated lens space of
`Canon.Lemmas.Triangulation.LensSpace` to the same complex with the opposite orientation: the state
sum of a 3-cocycle of the cyclic group of order three is `i / √3` on the one and `-i / √3` on the
other.

* `TriangulationB.Orientation.positiveOrderings_negSigns`: with all signs reversed, the positive
  orderings of the tetrahedra are those that were not positive.
* `LensThreeOne.not_orientedPLHomeomorphic_opposite`: the lens space and its mirror image.
* `LensThreeOne.exists_isPLInvariant_not_iff_opposite`: some piecewise-linear invariant tells them
  apart.
-/

open CategoryTheory PreAbstractSimplicialComplex TensorCat

/-- With all signs reversed, the positive orderings of the tetrahedra are the orderings that were
not positive. -/
theorem TriangulationB.Orientation.positiveOrderings_negSigns {X : Type*} [TopologicalSpace X]
    {T : TriangulationB X} (o : T.Orientation 3) :
    o.negSigns.positiveOrderings = {v | Function.Injective v ∧
      Finset.univ.image v ∈ T.complex.toPreAbstractSimplicialComplex.faces ∧
        v ∉ o.positiveOrderings} := by
  have key : ∀ (s : T.Simplex 3) (π : Equiv.Perm (Fin 4)),
      s.vertex ∘ π ∈ o.negSigns.positiveOrderings ↔ s.vertex ∘ π ∉ o.positiveOrderings := by
    intro s π
    rw [vertex_comp_mem_positiveOrderings_iff, vertex_comp_mem_positiveOrderings_iff]
    change _ = -o.sign s ↔ _
    rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;>
      rcases Int.units_eq_one_or (o.sign s) with h' | h' <;> simp [h, h']
  ext v
  constructor
  · intro hv
    obtain ⟨s, π, rfl, -⟩ := id hv
    exact ⟨s.vertex.injective.comp π.injective, by rw [s.image_vertex_comp]; exact s.2.1,
      (key s π).1 hv⟩
  · rintro ⟨hv, hf, hn⟩
    obtain ⟨s, π, rfl⟩ := Simplex.exists_vertex_comp_eq hv hf
    exact (key s π).2 hn

namespace LensThreeOne

/-- The triangulated lens space and its mirror image are not related by an orientation-preserving
piecewise-linear homeomorphism. -/
theorem not_orientedPLHomeomorphic_opposite :
    ¬ IsPLInvariant.OrientedPLHomeomorphic triangulation.complex.toPreAbstractSimplicialComplex
      orientation.positiveOrderings triangulation.complex.toPreAbstractSimplicialComplex
      {v | Function.Injective v ∧
        Finset.univ.image v ∈ triangulation.complex.toPreAbstractSimplicialComplex.faces ∧
          v ∉ orientation.positiveOrderings} := by
  rw [← orientation.positiveOrderings_negSigns]
  intro h
  let ω := groupCohomology.mulCocycles₃.reverseInv cocycle isMulCocycle₃_cocycle
  have : ∀ X Y : VecG ℂ ω, Module.Finite ℂ (X ⟶ Y) := VecG.finite_hom
  have hall : ∀ X : VecG ℂ ω, IsSimpleObject ℂ X → ∃ g, Nonempty (X ≅ VecG.single ℂ ω g) :=
    fun X hX => (VecG.existsUnique_iso_single hX).exists
  have hinj : ∀ g g', Nonempty (VecG.single ℂ ω g ≅ VecG.single ℂ ω g') → g = g' :=
    fun g g' e => VecG.single_iso_iff.1 e
  have key := StateSum.familyInvariant_eq_of_orientedPLHomeomorphic
    VecG.isFiniteSemisimpleSpherical (fun g => VecG.single ℂ ω g) (fun g => VecG.single ℂ ω g)
    VecG.isSimpleObject_single hinj hall VecG.isSimpleObject_single hinj hall (by
      rw [PivotalCategoryB.categoryDim, finsum_eq_sum_of_fintype]
      simp [VecG.scalarDim_eq]) _ _ _ _ isSingularManifold h.1 isSingularManifold h.2.1 h
  rw [TriangulationB.familyInvariant_single_eq_dijkgraafWitten _ _ isSingularManifold,
    TriangulationB.familyInvariant_single_eq_dijkgraafWitten _ _ isSingularManifold,
    TriangulationB.dijkgraafWitten_negSigns, dijkgraafWitten_cocycle_eq_I_div_sqrt,
    map_div₀, Complex.conj_I, Complex.conj_ofReal] at key
  have him := congrArg Complex.im key
  rw [Complex.div_ofReal_im, Complex.div_ofReal_im, Complex.neg_im, Complex.I_im, neg_div] at him
  have hpos : (0 : ℝ) < 1 / Real.sqrt 3 := by positivity
  linarith

/-- Some piecewise-linear invariant tells the triangulated lens space from its mirror image. -/
theorem exists_isPLInvariant_not_iff_opposite :
    ∃ F : ∀ (V : Type) [LinearOrder V], PreAbstractSimplicialComplex V → Set (Fin 4 → V) → Prop,
      IsPLInvariant F ∧
        ¬ (F _ triangulation.complex.toPreAbstractSimplicialComplex
              orientation.positiveOrderings ↔
            F _ triangulation.complex.toPreAbstractSimplicialComplex
              {v | Function.Injective v ∧
                Finset.univ.image v ∈ triangulation.complex.toPreAbstractSimplicialComplex.faces ∧
                  v ∉ orientation.positiveOrderings}) := by
  by_contra h
  push Not at h
  exact not_orientedPLHomeomorphic_opposite ((orientedPLHomeomorphic_iff_forall_isPLInvariant
    isSingularManifold (orientation.isOrientation_positiveOrderings isSingularManifold)
    isSingularManifold).2 h)

end LensThreeOne
