import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.PairCharts
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.TorsorFamilyConstant

/-!
# The charts of the pairs over the torsor

The charts of the pairs over finitely many cells, with closed targets, cover the lattices of the
torsor and fix a module invariant under the jets of the second factor.

## Main definitions

* `LanglandsSatake.torsorPairChart`: the chart of the pairs over a cell.

## Main results

* `LanglandsSatake.mem_parameterFst_torsorFreeOpen_of_mem_familyOpen`: the support condition.
* `LanglandsSatake.exists_torsorPairCharts`: the finite family of charts, as products with the
  line near every point (`exists_local_product_of_familyCharts`) and constancy need.
-/

noncomputable section

universe w u

open CategoryTheory Limits Pretriangulated AlgebraicGeometry LanglandsStatement ClassicalLanglands
  DerivedGeometry HopfAlgebra ClassicalLanglands.ProperComparison
  SatakePackage.ClassicalLanglands.ProperComparison

open scoped Polynomial

open Polynomial (X)

open LanglandsStatement.MatrixRealisation (cellColumns cellOpen)

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

open SatakePackage

attribute [local instance] smooth_line smooth_coordinates

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [ConnectedSpace (PrimeSpectrum H)] (hG : HopfAlgebra.IsReductive k H)
  (ρ : MatrixRealisation k H) {N : ℕ} {Λ : Type u}
  [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {P : BorelTorus k H Λ}
  (F : ∀ j, FDComod.WeightFrame P.torus (ρ.coeff j)) (a : ℕ)
  [Algebra.Smooth k (JetAlgebra k H (2 * a))]
  (hf : (rootPolynomial (X : k[X]) a).Monic)
  (hfa : (rootPolynomial (X : k[X]) a).natDegree = a)

omit [Algebra.Smooth k (JetAlgebra k H (2 * a))] in
include F hG in
/-- **The support condition of the pairs.** -/
theorem mem_parameterFst_torsorFreeOpen_of_mem_familyOpen
    {o : (familyGraphs (R := k[X]) ρ a (N + a)).obj.left}
    (ho : toSchemeHom (familyRootPairMap ρ (X : k[X]) (N + a) (rootPolynomial X a) hf hfa) o ∈
      familyOpen (parameterFst (ambientVariety ρ (N + a)) (ambientVariety ρ (N + a))
          (parameterVariety k k[X]))
        (rootInclusionMap ρ a hf hfa) (prodVarietyFst _ _) (loopFreeOpen ρ N)) :
    o ∈ toSchemeHom (parameterFst (graphVariety ρ a (N + a)) (ambientVariety ρ a)
      (parameterVariety k k[X])) ⁻¹ᵁ torsorFreeOpen ρ N a :=
  mem_of_mem_familyOpen_pair _ (FrameRows.familyRootPairMap_parameterFst hf hfa)
    (mem_torsorFreeOpen_of_mem_familyOpen hG ρ F a hf hfa) ho

/-- **The chart of the pairs of the torsor over a cell.** -/
def torsorPairChart {l : Λ →+ ℤ} (hl : ρ.IsBounded N (P.loopPoint l)) :
    FamilyChart (prodVarietyFst (prodVariety (ambientVariety ρ N) (ambientVariety ρ a))
        (parameterVariety k k[X]))
      (familyEMap ρ hf hfa (rfl : N + a = N + a) ((X : (k[X])[X]) ^ N)
        (Polynomial.monic_X_pow N) (Polynomial.natDegree_X_pow N))
      (familyQMap ρ a (N + a) (rootPolynomial X a) hf hfa)
      (toSchemeHom (parameterFst _ _ _) ⁻¹ᵁ torsorFreeOpen ρ N a)
      (toSchemeHom (prodVarietyFst _ _) ⁻¹ᵁ loopFreeOpen ρ N)
      (familyRootPairMap ρ (X : k[X]) (N + a) (rootPolynomial X a) hf hfa)
      (prodVarietySnd _ _)
      (parameterFst (ambientVariety ρ (N + a)) (ambientVariety ρ (N + a))
        (parameterVariety k k[X]))
      (rootInclusionMap ρ a hf hfa) (prodVarietyFst _ _) (cellOpen F l N) :=
  chartPairChart ρ F hl hf hfa (pointImage_mem_loopFreeOpen hG ρ F a hl)
    (mem_torsorFreeOpen_or_mem_range hG ρ F a hf hfa hl)

variable [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  (Q : HolonomicPreservation.{w} k) (I : HolonomicInputs Q)
  {M : Hol.{w} (prodVariety (ambientVariety ρ N) (ambientVariety ρ a))}
  (hjets : Nonempty ((Q.holPull (ObjectProperty.homMk
      (prod.map (𝟙 (ambientVariety ρ N).obj) (jetActMap ρ a).hom) :
        prodVariety (ambientVariety ρ N) (prodVariety (jetVariety k H a) (ambientVariety ρ a)) ⟶
          prodVariety (ambientVariety ρ N) (ambientVariety ρ a))).obj M ≅
    (Q.holPull (ObjectProperty.homMk (prod.map (𝟙 (ambientVariety ρ N).obj)
      (prodVarietySnd (jetVariety k H a) (ambientVariety ρ a)).hom) :
        prodVariety (ambientVariety ρ N) (prodVariety (jetVariety k H a) (ambientVariety ρ a)) ⟶
          prodVariety (ambientVariety ρ N) (ambientVariety ρ a))).obj M))

include I hjets in
/-- The invariance of the chart. -/
theorem nonempty_torsorPairChart_invariance {l : Λ →+ ℤ} (hl : ρ.IsBounded N (P.loopPoint l)) :
    Nonempty ((Q.holPull ((torsorPairChart hG ρ F a hf hfa hl).τ.inv ≫
          (torsorPairChart hG ρ F a hf hfa hl).forget ≫
          (torsorPairChart hG ρ F a hf hfa hl).point₀)).obj M ≅
      (Q.holPull ((torsorPairChart hG ρ F a hf hfa hl).forget ≫
          (torsorPairChart hG ρ F a hf hfa hl).point₀)).obj M) := by
  delta torsorPairChart chartPairChart
  exact (chartRows ρ F hl a).nonempty_pairChart_invariance hf hfa (chartLineIso ρ F)
    (W := parameterVariety k (ChartRing ρ (cellColumns F l N)))
    (chartSourceChart ρ F hl a hf hfa (torsorFreeOpen ρ N a) (loopFreeOpen ρ N)
      (pointImage_mem_loopFreeOpen hG ρ F a hl)
      (mem_torsorFreeOpen_or_mem_range hG ρ F a hf hfa hl))
    (prodVarietyFst (jetVariety k H a) (parameterVariety k (ChartRing ρ (cellColumns F l N))))
    (prodVarietySnd (jetVariety k H a) (parameterVariety k (ChartRing ρ (cellColumns F l N))))
    (chartSourceChart_γ_hom ρ F hl hf hfa (pointImage_mem_loopFreeOpen hG ρ F a hl)
      (mem_torsorFreeOpen_or_mem_range hG ρ F a hf hfa hl)) (chartVarietyMap ρ F)
    (prodVarietySnd_chartVarietyMap ρ F) (range_chartVarietyMap ρ F) Q I hjets

include hG F hf hfa I hjets in
/-- **Finitely many charts of the pairs of the torsor**, with closed targets, cover the support and
fix an invariant module, as products with the line near every point and constancy along it need. -/
theorem exists_torsorPairCharts :
    ∃ (κ : Type u) (_ : Finite κ) (U : κ → (ambientVariety ρ N).obj.left.Opens)
      (C : ∀ i, FamilyChart (prodVarietyFst (prodVariety (ambientVariety ρ N) (ambientVariety ρ a))
          (parameterVariety k k[X]))
        (familyEMap ρ hf hfa (rfl : N + a = N + a) ((X : (k[X])[X]) ^ N)
          (Polynomial.monic_X_pow N) (Polynomial.natDegree_X_pow N))
        (familyQMap ρ a (N + a) (rootPolynomial X a) hf hfa)
        (toSchemeHom (parameterFst _ _ _) ⁻¹ᵁ torsorFreeOpen ρ N a)
        (toSchemeHom (prodVarietyFst _ _) ⁻¹ᵁ loopFreeOpen ρ N)
        (familyRootPairMap ρ (X : k[X]) (N + a) (rootPolynomial X a) hf hfa)
        (prodVarietySnd _ _)
        (parameterFst (ambientVariety ρ (N + a)) (ambientVariety ρ (N + a))
          (parameterVariety k k[X]))
        (rootInclusionMap ρ a hf hfa) (prodVarietyFst _ _) (U i)),
      (∀ v, v ∈ loopFreeOpen ρ N ∨ ∃ i, v ∈ U i) ∧
        ∀ i, IsClosedImmersion (toSchemeHom (C i).ι) ∧
          Nonempty ((Q.holPull ((C i).τ.inv ≫ (C i).forget ≫ (C i).point₀)).obj M ≅
            (Q.holPull ((C i).forget ≫ (C i).point₀)).obj M) := by
  obtain ⟨s, hs, hcover⟩ := exists_finite_cover_cellOpen hG ρ F N
  exact ⟨s, inferInstance, fun l => cellOpen F l.1 N,
    fun l => torsorPairChart hG ρ F a hf hfa (hs _ l.2),
    fun v => (hcover v).imp_right fun ⟨l, h, hv⟩ => ⟨⟨l, h⟩, hv⟩,
    fun l => ⟨isClosedImmersion_chartPairChart_ι ρ F (hs _ l.2) hf hfa _ _,
      nonempty_torsorPairChart_invariance hG ρ F a hf hfa Q I hjets (hs _ l.2)⟩⟩

end SatakePackage.LanglandsSatake

end
