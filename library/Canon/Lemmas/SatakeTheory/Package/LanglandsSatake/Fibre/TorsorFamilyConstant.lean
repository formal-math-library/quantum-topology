import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.GraphChartCover
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.FamilyLiftConstant
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.FamilyTorsorCharts
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.LineParameter

/-!
# The lift on the torsor of the family is constant over the line

The charts of graphs over the cells are source charts of the torsor, smooth over the windows of the
dimension of the jets, and with the complement of the closure of the points of level `N` they
cover the windows. So for a holonomic module supported on that closure the lift in the family of
`t ^ a` moved to a root is the only cohomology of the sections with support on the torsor, and its
products with modules on a second variety have constant direct image to the line.

## Main results

* `LanglandsSatake.smoothOfRelativeDimension_chartPointMap`
* `LanglandsSatake.mem_torsorFreeOpen_of_mem_familyOpen`
* `LanglandsSatake.isZeroOn_loopFreeOpen`: the support of Satake modules.
* `LanglandsSatake.isZero_homology_torsorLift`
* `LanglandsSatake.exists_constant_push_torsorLift`
* `LanglandsSatake.constant_push_externalProduct_torsorLift`
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace DerivedGeometry ClassicalLanglands
  LanglandsStatement HopfAlgebra ClassicalLanglands.ProperComparison
  SatakePackage.ClassicalLanglands.ProperComparison DerivedCategory

open scoped Polynomial

open Polynomial (X)

open LanglandsStatement.MatrixRealisation (cellColumns cellFrame cellOpen cellColumns_injective)

open AlgebraicGeometry (LoopGroup JetAlgebra)

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

open SatakePackage

attribute [local instance] AlgebraicGeometry.zariskiTopologyPoints smooth_line smooth_coordinates
  smooth_graphAmbient_baseOver smooth_latticeAmbient_baseOver quasiCompact_graphAmbient_baseOver
  MatrixRealisation.smooth_latticeAmbient standardDModuleDerived

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [ConnectedSpace (PrimeSpectrum H)] (hG : HopfAlgebra.IsReductive k H)
  (ρ : MatrixRealisation k H) {N : ℕ} {Λ : Type u}
  [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {P : BorelTorus k H Λ}
  (F : ∀ j, FDComod.WeightFrame P.torus (ρ.coeff j)) (a : ℕ)
  [Algebra.Smooth k (JetAlgebra k H (2 * a))]

include hG in
/-- **The point of the chart is smooth of the dimension of the jets** over the windows. -/
theorem smoothOfRelativeDimension_chartPointMap (l : Λ →+ ℤ) :
    SmoothOfRelativeDimension (jetsDimension k H (2 * a))
      (chartPointMap (N := N) ρ F (l := l) a).hom.left := by
  have hj := smoothOfRelativeDimension_jets hG (2 * a)
  let C := parameterVariety k (ChartRing ρ (cellColumns F l N))
  have := smoothOfRelativeDimension_isStableUnderBaseChange.{u} (n := jetsDimension k H (2 * a))
  have hs : SmoothOfRelativeDimension (jetsDimension k H (2 * a))
      (prod.snd : affineJetScheme k H (2 * a) ⨯ C.obj ⟶ _).left :=
    MorphismProperty.of_isPullback (P := @SmoothOfRelativeDimension (jetsDimension k H (2 * a)))
      (isPullback_prodVariety (parameterVariety k (JetAlgebra k H (2 * a))) C) hj
  have ho : IsOpenImmersion
      (chartHom ρ (cellColumns_injective F l N) (cellFrame F N)).left :=
    ρ.isOpenImmersion_frameChart N k (cellColumns_injective F l N) (cellFrame F N)
  have h₀ : SmoothOfRelativeDimension 0
      (chartHom ρ (cellColumns_injective F l N) (cellFrame F N)).left :=
    haveI := ho
    inferInstanceAs (SmoothOfRelativeDimension 0
      (ρ.frameChart N k (cellColumns_injective F l N) (cellFrame F N)))
  exact smoothOfRelativeDimension_comp (n := jetsDimension k H (2 * a)) (m := 0) (hf := hs)
    (hg := h₀) _ _

variable (hf : (rootPolynomial (X : k[X]) a).Monic)
  (hfa : (rootPolynomial (X : k[X]) a).natDegree = a)

include F hG in
omit [Algebra.Smooth k (JetAlgebra k H (2 * a))] in
/-- **The torsor lies over the closure of the points of loops.** -/
theorem mem_torsorFreeOpen_of_mem_familyOpen
    (o : (prodVariety (graphVariety ρ a (N + a)) (parameterVariety k k[X])).obj.left)
    (ho : o ∈ familyOpen (rootLatticeMap ρ a hf hfa) (rootInclusionMap ρ a hf hfa)
      (prodVarietyFst _ _) (loopFreeOpen ρ N)) :
    o ∈ torsorFreeOpen ρ N a := by
  intro hE
  obtain ⟨b, hb, hbo⟩ := familyLattice_mem_of_mem_familyTorsor hG ρ F a hf hfa hE
  exact (mem_familyOpen _ _ _).1 ho b hbo hb

omit [ConnectedSpace (PrimeSpectrum H)] [Algebra.Smooth k (JetAlgebra k H (2 * a))] in
/-- A Satake module is zero off the closure of the points of loops. -/
theorem isZeroOn_loopFreeOpen {A : SheafOfModules.{u}
    (differentialOperatorSheaf (ρ.latticeAmbient N k))} (hA : ρ.IsSatakeModule P N A) :
    IsZeroOn A (loopFreeOpen ρ N) := by
  obtain ⟨S, hS⟩ := hA.2.1
  refine hS _ (Set.disjoint_left.2 fun x hx hxS => ?_)
  obtain ⟨l, -, hl⟩ := Set.mem_iUnion₂.1 hxS
  refine hx (closure_mono (Set.image_mono ?_) hl)
  exact fun g hg => ⟨hg.1, trivial⟩

include hG in
omit [Algebra.Smooth k (JetAlgebra k H (2 * a))] in
/-- The cells of bounded cocharacters cover the closure of the points of loops. -/
theorem mem_loopFreeOpen_or_exists (v : (ρ.latticeAmbient N k).left) :
    v ∈ loopFreeOpen ρ N ∨
      ∃ l : {l : Λ →+ ℤ // ρ.IsBounded N (P.loopPoint l)}, v ∈ cellOpen F l.1 N :=
  or_iff_not_imp_left.2 fun hv => by
    obtain ⟨l, hl, hvl⟩ := exists_cellOpen_of_mem_closure ρ F hG (not_not.1 hv)
    exact ⟨⟨l, hl⟩, hvl⟩

variable (I : HolonomicInputs (holonomicPreservation.{u + 1} (k := k)))
  (E : _) (hE : E = familyTorsor ρ a (N + a) N (X : k[X]))
  {A : SheafOfModules.{u} (differentialOperatorSheaf (ambientVariety ρ N).obj)}
  (hA : IsHolonomicDModule A) (hoff : IsZeroOn A (loopFreeOpen ρ N))

include I F hG hE hA hoff in
/-- **The sections with support on the torsor have one cohomology module**, the lift. -/
theorem isZero_homology_torsorLift (m : ℤ) (hm : m ≠ -(jetsDimension k H (2 * a) : ℤ)) :
    IsZero ((homologyFunctor _ m).obj ((derivedSupportedSections E _).obj
      ((shriekPullback (familyLattice ρ (N + a) (rootPolynomial (X : k[X]) a) hf hfa)).obj
        ((singleFunctor _ 0).obj
          ((pushforwardDModule (familyInclusion ρ rfl (X ^ N : (k[X])[X])
            (rootPolynomial (X : k[X]) a)
            (Polynomial.monic_X_pow N) (Polynomial.natDegree_X_pow N) hf hfa)).obj
            ((modulePullback (prod.fst : ρ.latticeAmbient N k ⨯ baseOver k k[X] ⟶ _)).obj
              A)))))) := by
  subst hE
  have : SmoothOfRelativeDimension 1 (parameterVariety k k[X]).obj.hom :=
    smoothOfRelativeDimension_line k
  exact isZero_homology_familyLift ρ (X ^ N : (k[X])[X]) (rootPolynomial (X : k[X]) a)
    (Polynomial.monic_X_pow N) (Polynomial.natDegree_X_pow N) hf hfa rfl I
    (familyTorsor ρ a (N + a) N (X : k[X])) (torsorFreeOpen ρ N a) rfl hA
    ((vanishesOn_single_iff I _ _ hA.isQuasicoherent (Iso.refl _)).2 hoff) (loopFreeOpen ρ N)
    (mem_torsorFreeOpen_of_mem_familyOpen hG ρ F a hf hfa)
    (fun l : {l : Λ →+ ℤ // ρ.IsBounded N (P.loopPoint l)} => cellOpen F l.1 N)
    (mem_loopFreeOpen_or_exists hG ρ F)
    (fun l => familyTorsorChart hG ρ F a hf hfa l.2) 1
    (fun l => smoothOfRelativeDimension_chartPointMap hG ρ F a l.1) m hm

include I F hG hE hA hoff in
/-- **The lift on the torsor has constant direct image to the line.** -/
theorem exists_constant_push_torsorLift :
    ∃ hL : holonomicComplexes (prodVariety (graphVariety ρ a (N + a))
        (parameterVariety k k[X])).obj ((singleFunctor _ 0).obj
          ((familyLift ρ (X ^ N : (k[X])[X]) (rootPolynomial (X : k[X]) a)
            (Polynomial.monic_X_pow N) (Polynomial.natDegree_X_pow N) hf hfa rfl E).obj A)),
      constantObjects I.operations (parameterVariety k k[X])
        ((holonomicPreservation.holPush
          (prodVarietySnd (graphVariety ρ a (N + a)) _)).obj ⟨_, hL⟩) := by
  subst hE
  have : SmoothOfRelativeDimension 1 (parameterVariety k k[X]).obj.hom :=
    smoothOfRelativeDimension_line k
  have : Finite {l : Λ →+ ℤ // ρ.IsBounded N (P.loopPoint l)} :=
    (ρ.finite_setOf_isBounded_loopPoint hG P (N := N)).to_subtype
  have : (I.operations.pull (toPoint (parameterVariety k k[X]))).Full :=
    (nonempty_fullyFaithful_holPull_toPoint_line k holonomicPreservation).some.full
  exact exists_constant_push_familyLift ρ (X ^ N : (k[X])[X]) (rootPolynomial (X : k[X]) a)
    (Polynomial.monic_X_pow N) (Polynomial.natDegree_X_pow N) hf hfa rfl I
    (familyTorsor ρ a (N + a) N (X : k[X])) (torsorFreeOpen ρ N a) rfl hA
    ((vanishesOn_single_iff I _ _ hA.isQuasicoherent (Iso.refl _)).2 hoff) (loopFreeOpen ρ N)
    (mem_torsorFreeOpen_of_mem_familyOpen hG ρ F a hf hfa)
    (fun l : {l : Λ →+ ℤ // ρ.IsBounded N (P.loopPoint l)} => cellOpen F l.1 N)
    (mem_loopFreeOpen_or_exists hG ρ F)
    (fun l => familyTorsorChart hG ρ F a hf hfa l.2) 1
    (fun l => smoothOfRelativeDimension_chartPointMap hG ρ F a l.1)

variable {V : SmoothVariety k} {M : SheafOfModules.{u} (differentialOperatorSheaf V.obj)}
  (hM : IsHolonomicDModule M)

include F hG hE hA hoff hM in
/-- **The module of pairs on the torsor has constant direct image to the line.** -/
theorem constant_push_externalProduct_torsorLift
    (K : Hol.{u + 1} (prodVariety (prodVariety (graphVariety ρ a (N + a))
      (parameterVariety k k[X])) V))
    (hK : K.obj = (singleFunctor _ 0).obj
      (((externalProduct (prodVariety (graphVariety ρ a (N + a)) (parameterVariety k k[X])).obj
        V.obj).obj ((familyLift ρ (X ^ N : (k[X])[X]) (rootPolynomial (X : k[X]) a)
          (Polynomial.monic_X_pow N) (Polynomial.natDegree_X_pow N) hf hfa rfl E).obj A)).obj M)) :
    constantObjects I.operations (parameterVariety k k[X])
      ((holonomicPreservation.holPush (prodVarietyFst _ V ≫
        prodVarietySnd (graphVariety ρ a (N + a)) _)).obj K) := by
  subst hE
  have : SmoothOfRelativeDimension 1 (parameterVariety k k[X]).obj.hom :=
    smoothOfRelativeDimension_line k
  have : Finite {l : Λ →+ ℤ // ρ.IsBounded N (P.loopPoint l)} :=
    (ρ.finite_setOf_isBounded_loopPoint hG P (N := N)).to_subtype
  have : (I.operations.pull (toPoint (parameterVariety k k[X]))).Full :=
    (nonempty_fullyFaithful_holPull_toPoint_line k holonomicPreservation).some.full
  exact constant_push_externalProduct_familyLift ρ (X ^ N : (k[X])[X]) (rootPolynomial (X : k[X]) a)
    (Polynomial.monic_X_pow N) (Polynomial.natDegree_X_pow N) hf hfa rfl I
    (familyTorsor ρ a (N + a) N (X : k[X])) (torsorFreeOpen ρ N a) rfl hA
    ((vanishesOn_single_iff I _ _ hA.isQuasicoherent (Iso.refl _)).2 hoff) (loopFreeOpen ρ N)
    (mem_torsorFreeOpen_of_mem_familyOpen hG ρ F a hf hfa)
    (fun l : {l : Λ →+ ℤ // ρ.IsBounded N (P.loopPoint l)} => cellOpen F l.1 N)
    (mem_loopFreeOpen_or_exists hG ρ F)
    (fun l => familyTorsorChart hG ρ F a hf hfa l.2) 1
    (fun l => smoothOfRelativeDimension_chartPointMap hG ρ F a l.1) hM K hK

end SatakePackage.LanglandsSatake

end
