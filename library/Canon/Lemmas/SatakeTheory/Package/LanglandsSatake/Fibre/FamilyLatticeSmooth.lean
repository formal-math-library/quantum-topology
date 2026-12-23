import Mathlib.Algebra.EuclideanDomain.Defs
import Canon.LanglandsSatake.GraphLift
import Canon.Lemmas.LanglandsSatake.Convolution.LatticeLevelZero
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.GraphSmooth
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.FrameRows
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.GraphTranslations
import Mathlib.RingTheory.RegularLocalRing.Defs

/-!
# The lattices of graphs of a family with one root are smooth

The lattice `Λ₀` of the window of `(t - s)ᵃ` is the translate of that of `tᵃ` by the substitution.
So the map of the lattices of graphs of the family is a translation of graphs followed by the
lattices of graphs times the parameters, hence smooth.

## Main results

* `LanglandsSatake.latticeShear_familyOrigin`
* `LanglandsSatake.familyLattice_rootPolynomial_eq`
* `LanglandsSatake.smooth_familyLattice_rootPolynomial`
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry LanglandsStatement Polynomial Grassmannian

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] (ρ : MatrixRealisation k H)
  {R : Type u} [CommRing R] [Algebra k R] {a : ℕ} (s : R)

/-- **The lattice of the window of `(t - s)ᵃ`** is the translate of that of `tᵃ`. -/
theorem latticeShear_familyOrigin (hf : (rootPolynomial s a).Monic)
    (hfa : (rootPolynomial s a).natDegree = a) (hX : (X ^ a : R[X]).Monic)
    (hXa : (X ^ a : R[X]).natDegree = a) :
    latticeShear ρ (𝟙 (baseOver k R)) (familyOrigin ρ (X ^ a : R[X]) hX hXa)
        (slotTranslation ρ a (-s)) (slotTranslation_rightInverse ρ a (-s)) =
      familyOrigin ρ (rootPolynomial s a) hf hfa := by
  refine latticeAmbient_hom_ext ρ fun j => Over.OverMorphism.ext ?_
  have h := isPointOf_latticeShear ρ (𝟙 (baseOver k R)) (familyOrigin ρ (X ^ a : R[X]) hX hXa)
    (slotTranslation ρ a (-s)) (slotTranslation_rightInverse ρ a (-s)) j (A := R)
    (x := 𝟙 (Spec (CommRingCat.of R)))
    (by
      rw [show CommRingCat.ofHom (algebraMap R R) = 𝟙 (CommRingCat.of R) from rfl, Spec.map_id]
      exact Category.comp_id _)
    (V := LinearMap.ker (slotOrigin ρ a (X ^ a : R[X]) j).mulVecLin) (by
      rw [familyOrigin_proj]
      exact (Category.id_comp (matrixPointHom k (slotOrigin ρ a (X ^ a : R[X]) j)
        (exists_rightInverse_slotOrigin ρ hX hXa j)).left).symm ▸ isPointOf_matrixPointHom _ _)
  rw [show (slotTranslation ρ a (-s) j).map (algebraMap R R) = slotTranslation ρ a (-s) j from
      Matrix.map_id _, ← LinearMap.ker_comp, ← Matrix.mulVecLin_mul,
    slotOrigin_rootPolynomial ρ a j s, Matrix.mulVecLin_mul,
    LinearMap.ker_comp_of_ker_eq_bot _ (LinearMap.ker_eq_bot_of_inverse
      (g := (windowTranslation (ρ.size j) a s).mulVecLin) (by
        rw [← Matrix.mulVecLin_mul, windowTranslation_mul_neg, Matrix.mulVecLin_one]))] at h
  rw [familyOrigin_proj]
  refine (Category.id_comp _).symm.trans (h.unique ?_)
  exact isPointOf_matrixPointHom (slotOrigin ρ a (rootPolynomial s a) j)
    (exists_rightInverse_slotOrigin ρ hf hfa j)

variable (B : ℕ)

/-- Where the root is the origin the lattices of graphs do not depend on the parameters. -/
theorem familyLattice_X_pow (hX : (X ^ a : R[X]).Monic) (hXa : (X ^ a : R[X]).natDegree = a) :
    familyLattice ρ B (X ^ a : R[X]) hX hXa =
      prod.map (graphLattice ρ a B) (𝟙 (baseOver k R)) := by
  refine Limits.prod.hom_ext ?_ ?_
  · rw [familyLattice, prod.lift_fst, prod.map_fst, graphLattice, prod.comp_lift_assoc,
      ← baseMap_familyOrigin ρ (Algebra.ofId k R) (monic_X_pow a) (natDegree_X_pow a) hX hXa
        (Polynomial.map_pow _ _ |>.trans (congrArg (· ^ a) (Polynomial.map_X _))),
      ← familyOrigin_X_pow ρ (graphAmbient ρ a B) a, Category.comp_id,
      ← Category.assoc prod.snd, ← Category.assoc prod.fst]
    rw [comp_toBaseOver, ← comp_toBaseOver (prod.snd : graphAmbient ρ a B ⨯ baseOver k R ⟶ _)]
    rfl
  · rw [familyLattice, prod.lift_snd, prod.map_snd, Category.comp_id]

/-- **The lattices of graphs of the family of one root** are a translation followed by the
lattices of graphs. -/
theorem familyLattice_rootPolynomial_eq (hf : (rootPolynomial s a).Monic)
    (hfa : (rootPolynomial s a).natDegree = a) :
    familyLattice ρ B (rootPolynomial s a) hf hfa =
      graphRightTranslation ρ a B (slotTranslation ρ a (-s))
          (slotTranslation_rightInverse ρ a (-s)) ≫
        prod.map (graphLattice ρ a B) (𝟙 (baseOver k R)) := by
  have hXa : (X ^ a : R[X]).natDegree = a := by
    rcases subsingleton_or_nontrivial R with _ | _
    · rwa [Subsingleton.elim (X ^ a : R[X]) (rootPolynomial s a)]
    · exact natDegree_X_pow a
  rw [← familyLattice_X_pow ρ B (monic_X_pow a) hXa, familyLattice, familyLattice,
    ← latticeShear_familyOrigin ρ s hf hfa (monic_X_pow a) hXa, latticeShear,
    graphRightTranslation]
  refine Limits.prod.hom_ext ?_ ?_
  · simp only [Category.assoc, prod.lift_fst, prod.comp_lift_assoc, prod.lift_snd_assoc]
    conv_rhs => rw [← Category.comp_id (prod.snd ≫ familyOrigin ρ (X ^ a : R[X]) _ _),
      ← prod.lift_map_assoc, graphComp_act]
    simp [prod.lift_map_assoc, prod.associator_hom, prod.comp_lift_assoc, prod.lift_fst,
      prod.lift_snd, prod.lift_fst_assoc]
  · simp only [Category.assoc, prod.lift_snd]

/-- **The lattices of graphs of the family of one root are smooth.** -/
theorem smooth_familyLattice_rootPolynomial (hf : (rootPolynomial s a).Monic)
    (hfa : (rootPolynomial s a).natDegree = a) :
    Smooth (familyLattice ρ B (rootPolynomial s a) hf hfa).left := by
  have := isIso_graphRightTranslation ρ (a := a) (b := B) (slotTranslation ρ a (-s))
    (slotTranslation_rightInverse ρ a (-s))
  have := smooth_graphLattice ρ a B
  rw [familyLattice_rootPolynomial_eq, Over.comp_left]
  exact MorphismProperty.comp_mem @Smooth.{u} _ _ (smooth_left_of_isIso _)
    (MorphismProperty.of_isPullback (P := @Smooth)
      ((isPullback_prod_map_left (graphLattice ρ a B) (baseOver k R)).map (Over.forget _)) this)

end SatakePackage.LanglandsSatake

end
