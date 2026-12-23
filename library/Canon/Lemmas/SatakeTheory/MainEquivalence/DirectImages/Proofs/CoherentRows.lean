import Canon.Lemmas.SatakeTheory.MainEquivalence.DirectImages.Proofs.ClosedFamilies
import Canon.Lemmas.SatakeTheory.MainEquivalence.Finiteness.Proofs.NoetherianCharts

/-!
# Rows of direct images are coherent

The direct image of a closed equivariant family of framed local systems is a sum of rows that
transform by comatrices.  Each of them is coherent on the smooth charts.

## Main result

* `SatakeTheory.MainEquivalence.noetherianSheaves_rows`
-/

noncomputable section

universe u

open CategoryTheory Limits Simplicial Opposite SSet MonoidalCategory TensorProduct Coalgebra
  HopfAlgebra DerivedGeometry InfinityCat InfinityCat.Operators InfinityFoundations
  SatakeTheory.CoarseFunctor DerivedGeometry.Prestack LanglandsSpectral LanglandsSpectral.RankOne
open ClassicalLanglands.BunG ClassicalLanglands.BunG.TwoChartTorsor
open ClassicalLanglands.Picard (TwoChartCurve)
open LanglandsSpectral.TwoChartSystem (algebra of ofHom)

namespace SatakeTheory.MainEquivalence

open LanglandsTheory

attribute [local instance] preadditiveColours hasShiftColours hasZeroObjectColours
  additiveShiftColours pretriangulatedColours monoidalPreadditiveColours commShiftLeftColours
  commShiftRightColours isTriangulatedLeftColours isTriangulatedRightColours commShiftPullback
  isTriangulated_pullbackColourMap isTriangulatedColours hasCoproductsColours linearColours
  linear_pullbackColourMap

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {H : Type u} [CommRing H] [HopfAlgebra k H]
  {C : TwoChartCurve k} {F : C.CoordinateFields} {S Y : Prestack k}
  {Φ : Over.mk (nerveMap (algebra H F) ≫ animatedAlgebras.ofAlgebraFunctor k) ⟶ Y.obj}
  {R : CommAlgCat.{u} k} {Ψ : Over.mk (nerveMap (StructuredArrow.proj R (algebra H F) ⋙
    algebra H F) ≫ animatedAlgebras.ofAlgebraFunctor k) ⟶ (prod S Y).obj}
  {D : ∀ z : (prod S Y).points _⦋0⦌, DirectImage (pointSlice.toBase (prod S Y) z)}
  {hΨ : Ψ.left ≫ Hom.points (prod.snd S Y) =
    nerveMap (StructuredArrow.proj R (algebra H F)) ≫ Φ.left}
  {B : Type u} [CommRing B] [Algebra k B] [Algebra R B] [IsScalarTower k R B]
  {N : TwoChartTorsor H C B} {DN : N.Connection F}

/-- **The rows of the direct image** of a closed equivariant family are coherent on charts. -/
theorem noetherianSheaves_rows [IsNoetherianRing R] (hY : IsQuasiSmoothStack Y) {y : Y.points _⦋0⦌}
    (hy : IsSmoothPoint Y y) (V : ChartValues D hΨ y) {x : S.points _⦋0⦌} (hx : IsStronglyInitial x)
    (hR : S.proj.app _ x = DerivedGeometry.discreteVertex R) {P : Type u} [CommRing P] [Algebra k P]
    {U : TwoChartTorsor H C P} {DU : U.Connection F} (hU : IsSmoothCover DU)
    {w : C.A →ₐ[k] k} {φ : N.FrameAt w} (hN : IsClosedFamily R DN φ DU) {ρ : B →ₐ[k] B ⊗[k] H}
    (hρ : ∀ r, ρ (algebraMap R B r) = algebraMap R B r ⊗ₜ 1) {N₂ : TwoChartTorsor H C (B ⊗[k] H)}
    {D₂ : N₂.Connection F} {φ₂ : N₂.FrameAt w} {c : Hom Algebra.TensorProduct.includeLeft N N₂}
    {e : Hom ρ N N₂} (hc : c.Carries DN D₂) (he : e.Carries DN D₂) (hcφ : c.IsTwist φ φ₂)
    (heφ : e.CarriesFrame φ φ₂)
    {T : (H →ₗ[k] k) →ₗ[k] ((diagramImages Ψ D).obj (overParameters R DN) ⟶
      (diagramImages Ψ D).obj (overParameters R DN))}
    (hT : ∀ ξ, ∃ κ : (diagramImages Ψ D).obj (overParameters R D₂) ⟶
      (diagramImages Ψ D).obj (overParameters R DN),
        (∀ h : H, (diagramImages Ψ D).map (overMap c hc fun _ => rfl) ≫
          (diagramScalar D hΨ (overParameters R D₂) (1 ⊗ₜ[k] h : B ⊗[k] H)).asHom ≫ κ = ξ h • 𝟙 _) ∧
            T ξ = (diagramImages Ψ D).map (overMap e he hρ) ≫ κ)
    (hT₁ : T counit = 𝟙 _)
    (hT₂ : ∀ ξ η, T ξ ≫ T η = T (LinearMap.mul' k k ∘ₗ TensorProduct.map η ξ ∘ₗ comul))
    {μ : H →ₗ[k] k} (hμ : RightComodule.IsNormalizedIntegral μ) {n : ℕ}
    {a : Fin n → Fin n → H} (ha : FDComod.IsComatrix (k := k) a)
    {E : StableHomotopy (isStableCategory_qcoh (prod S Y))}
    {ι : E ⟶ ⨁ fun _ : Fin n => (diagramImages Ψ D).obj (overParameters R DN)}
    {π : (⨁ fun _ : Fin n => (diagramImages Ψ D).obj (overParameters R DN)) ⟶ E} (hE : ι ≫ π = 𝟙 E)
    (hE' : ∀ i j, biproduct.ι _ i ≫ π ≫ ι ≫ biproduct.π _ j = T (rowCoefficient μ a i j)) :
    noetherianSheaves hm (prod S (pointSlice Y y))
        ((pullbackColourMap hm (prod.map (𝟙 S) (pointSlice.toBase Y y))).obj
          ((toColours hm _).obj E)) ∧
      ∃ l : ℤ, ∀ m < l, ∀ f : (𝟙_ (ColoursQCoh hm (prod S (pointSlice Y y))))⟦m⟧ ⟶
        (pullbackColourMap hm (prod.map (𝟙 S) (pointSlice.toBase Y y))).obj
          ((toColours hm _).obj E), f = 0 := by
  obtain ⟨p, s, hs⟩ := exists_rowGenerators V hU hN hρ hc he hcφ heφ hT hT₁ hT₂ hμ ha hE hE'
  refine noetherianSheaves_of_generators hY hx hR hy hs fun m hm => ⟨fun f g => ?_⟩
  let G := hoPull (prod.map (𝟙 S) (pointSlice.toBase Y y))
  have := V.subsingleton (overParameters R DN) hm
  have h (f : (unitObject (prod S (pointSlice Y y)))⟦m⟧ ⟶ G.obj E) :
      f = ∑ j, (f ≫ G.map (ι ≫ biproduct.π _ j)) ≫ G.map (biproduct.ι (fun _ => _) j ≫ π) := by
    simp_rw [Category.assoc, ← G.map_comp, ← Preadditive.comp_sum, ← G.map_sum, Category.assoc,
      ← Preadditive.comp_sum, ← Category.assoc (biproduct.π _ _), ← Preadditive.sum_comp,
      biproduct.total, Category.id_comp, hE, G.map_id, Category.comp_id]
  rw [h f, h g]
  exact Finset.sum_congr rfl fun j _ => congrArg (· ≫ _) (Subsingleton.elim _ _)

end SatakeTheory.MainEquivalence
