import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.FamilyChartData

/-!
# The charts of the pairs at the translations

Over the chart at `t ^ l` the frames with a root and the chart of the graphs give the chart of the
family of pairs, with a closed target.

## Main definitions

* `LanglandsSatake.chartPairChart`: the chart.

## Main results

* `LanglandsSatake.isClosedImmersion_chartPairChart_ι`: its target is closed.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry LanglandsStatement ClassicalLanglands DerivedGeometry
  HopfAlgebra ClassicalLanglands.ProperComparison

open scoped Polynomial

open Polynomial (X)

open LanglandsStatement.MatrixRealisation (cellColumns cellFrame cellOpen cellColumns_injective)

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

open SatakePackage

attribute [local instance] smooth_line smooth_coordinates

attribute [local simp] prod.lift_fst prod.lift_snd prod.lift_fst_assoc prod.lift_snd_assoc
  prod.map_fst prod.map_snd prod.map_fst_assoc prod.map_snd_assoc

/-- Coordinates on the last two factors give a graft. -/
theorem eq_chartGraft_of_associator {C : Type*} [Category C] [HasBinaryProducts C]
    {J W S R A : C} {e : (J ⨯ W) ⨯ S ≅ J ⨯ R} {i : W ⨯ S ≅ R}
    (he : e = Limits.prod.associator J W S ≪≫ Limits.prod.mapIso (Iso.refl J) i) (G : J ⨯ R ⟶ A) :
    e.hom ≫ G = chartGraft prod.fst prod.snd i G := by
  subst he
  rw [chartGraft]
  congr 1
  apply Limits.prod.hom_ext
  · simp [Limits.prod.associator_hom]
  · simp [Limits.prod.associator_hom]
    apply Limits.prod.hom_ext <;> simp

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  (ρ : MatrixRealisation k H) {N : ℕ} {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {P : BorelTorus k H Λ} (F : ∀ j, FDComod.WeightFrame P.torus (ρ.coeff j))
  {a : ℕ} {l : Λ →+ ℤ} (hl : ρ.IsBounded N (P.loopPoint l))
  [Algebra.Smooth k (JetAlgebra k H (2 * a))]

/-- The chart over the base, as a map of varieties. -/
def chartVarietyMap :
    parameterVariety k (ChartRing ρ (cellColumns F l N)) ⟶ ambientVariety ρ N :=
  ObjectProperty.homMk (chartHom ρ (cellColumns_injective F l N) (cellFrame F N))

instance : IsOpenImmersion (toSchemeHom (chartVarietyMap (N := N) ρ F (l := l))) :=
  ρ.isOpenImmersion_frameChart N k (cellColumns_injective F l N) (cellFrame F N)

/-- Its range is the cell. -/
theorem range_chartVarietyMap :
    Set.range (toSchemeHom (chartVarietyMap (N := N) ρ F (l := l))) =
      (cellOpen F l N : Set (ρ.latticeAmbient N k).left) :=
  rfl

/-- The chart times the line in the coordinates of the rows. -/
def chartLineIso :
    baseOver k (ChartRing ρ (cellColumns F l N)) ⨯ baseOver k k[X] ≅
      baseOver k (ChartRing ρ (cellColumns F l N))[X] :=
  have := isIso_lineProduct k (ChartRing ρ (cellColumns F l N))
  (asIso (lineProduct k (ChartRing ρ (cellColumns F l N)))).symm

omit [Algebra.Smooth k (JetAlgebra k H (2 * a))] in
/-- The chart of graphs in these coordinates. -/
theorem chartGraph_eq :
    chartGraph ρ F hl a =
      chartGraft prod.fst prod.snd (chartLineIso ρ F) (chartRows ρ F hl a).graphMap := by
  have he : chartProduct (N := N) ρ F (l := l) a = Limits.prod.associator _ _ _ ≪≫
      Limits.prod.mapIso (Iso.refl _) (chartLineIso ρ F) := rfl
  exact (chartGraph_eq_comp ρ F hl a).trans (eq_chartGraft_of_associator he _)

variable (hf : (rootPolynomial (X : k[X]) a).Monic)
  (hfa : (rootPolynomial (X : k[X]) a).natDegree = a)
  {D : (prodVariety (graphVariety ρ a (N + a)) (parameterVariety k k[X])).obj.left.Opens}
  {off : (ambientVariety ρ N).obj.left.Opens}
  (hoff : ∀ x : point (k := k) ⟶
      prodVariety (chartSourceVariety (N := N) ρ F (l := l) a) (parameterVariety k k[X]),
    pointImage (x ≫ chartGraphMap ρ F hl a) ∈ D →
      pointImage (x ≫ prodVarietyFst _ _ ≫ chartPointMap ρ F a) ∈ off)
  (hcover : ∀ o, o ∈ chartGraphOpen (N := N) ρ F (l := l) a hf hfa →
    o ∈ D ∨ o ∈ Set.range (toSchemeHom (chartGraphMap ρ F hl a)))

/-- The chart of graphs is the graft of the jets over the chart times the line. -/
theorem chartSourceChart_γ_hom :
    ((chartSourceChart ρ F hl a hf hfa D off hoff hcover).γ ≫ openInclusion _ _).hom =
      chartGraft
        (prodVarietyFst (jetVariety k H a)
          (parameterVariety k (ChartRing ρ (cellColumns F l N)))).hom
        (prodVarietySnd (jetVariety k H a)
          (parameterVariety k (ChartRing ρ (cellColumns F l N)))).hom
        (chartLineIso ρ F) (chartRows ρ F hl a).graphMap :=
  (congrArg (fun m => m.hom) (openLift_comp (chartGraphMap ρ F hl a) _
    (range_chartGraphMap_subset ρ F hl a hf hfa))).trans (chartGraph_eq ρ F hl)

/-- The point of the chart is the chart on the coordinates. -/
theorem prodVarietySnd_chartVarietyMap :
    prodVarietySnd (jetVariety k H a) (parameterVariety k (ChartRing ρ (cellColumns F l N))) ≫
        chartVarietyMap (N := N) ρ F (l := l) =
      chartPointMap (N := N) ρ F (l := l) a :=
  ObjectProperty.hom_ext _ rfl

/-- **The chart of the pairs at `t ^ l`.** -/
def chartPairChart :
    FamilyChart (prodVarietyFst (prodVariety (ambientVariety ρ N) (ambientVariety ρ a))
        (parameterVariety k k[X]))
      (familyEMap ρ hf hfa (rfl : N + a = N + a) ((X : (k[X])[X]) ^ N)
        (Polynomial.monic_X_pow N) (Polynomial.natDegree_X_pow N))
      (familyQMap ρ a (N + a) (rootPolynomial X a) hf hfa)
      (toSchemeHom (parameterFst _ _ _) ⁻¹ᵁ D) (toSchemeHom (prodVarietyFst _ _) ⁻¹ᵁ off)
      (familyRootPairMap ρ (X : k[X]) (N + a) (rootPolynomial X a) hf hfa)
      (prodVarietySnd _ _)
      (parameterFst (ambientVariety ρ (N + a)) (ambientVariety ρ (N + a))
        (parameterVariety k k[X]))
      (rootInclusionMap ρ a hf hfa) (prodVarietyFst _ _) (cellOpen F l N) :=
  (chartRows ρ F hl a).pairChart hf hfa (chartLineIso ρ F)
    (W := parameterVariety k (ChartRing ρ (cellColumns F l N)))
    (chartSourceChart ρ F hl a hf hfa D off hoff hcover)
    (prodVarietyFst (jetVariety k H a) (parameterVariety k (ChartRing ρ (cellColumns F l N))))
    (prodVarietySnd (jetVariety k H a) (parameterVariety k (ChartRing ρ (cellColumns F l N))))
    (chartSourceChart_γ_hom ρ F hl hf hfa hoff hcover) (chartVarietyMap ρ F)
    (prodVarietySnd_chartVarietyMap ρ F)
    (range_chartVarietyMap ρ F)

/-- Its target is closed in the open. -/
theorem isClosedImmersion_chartPairChart_ι :
    IsClosedImmersion (toSchemeHom (chartPairChart ρ F hl hf hfa hoff hcover).ι) :=
  (chartRows ρ F hl a).isClosedImmersion_pairChart_ι hf hfa _ _ _ _ _ _ _ _

end SatakePackage.LanglandsSatake

end
