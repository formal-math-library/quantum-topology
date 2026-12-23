import Canon.Lemmas.SatakeTheory.MainEquivalence.DirectImages.Proofs.CoherentRows
import Canon.Lemmas.SatakeTheory.MainEquivalence.DirectImages.Proofs.EquivariantFamily
import Canon.Lemmas.SatakeTheory.MainEquivalence.ProductPoints

/-!
# Closed families of local systems as equivariant families

A closed equivariant family of framed local systems gives an equivariant family in the stack of
local systems. The rows of its direct image are coherent on smooth charts.

## Main definition and result

* `SatakeTheory.MainEquivalence.EquivariantFamily.HasCoherentRows`
* `SatakeTheory.MainEquivalence.exists_orbitFamily`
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

section Rows

variable {k H B : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H] [CommRing B]
  [Algebra k B] {S Y : Prestack k} {ρ : B →ₐ[k] B ⊗[k] H} [Quasicategory (DGAlgebra k)]
  (hm : IsCoCartesianFamily (moduleFamilyProj k))

/-- The *rows* of the direct image that transform by a comatrix are coherent on smooth charts. -/
def EquivariantFamily.HasCoherentRows (Z : EquivariantFamily S Y ρ) (μ : H →ₗ[k] k) : Prop :=
  ∀ {T : (H →ₗ[k] k) →ₗ[k] (Z.obj ⟶ Z.obj)},
    (∀ ξ, ∃ κ : Z.functions ⟶ Z.obj,
      (∀ h, Z.const ≫ (Z.scalar₁ (1 ⊗ₜ h)).asHom ≫ κ = ξ h • 𝟙 _) ∧ T ξ = Z.act ≫ κ) →
    ∀ {n : ℕ} {c : Fin n → Fin n → H}, FDComod.IsComatrix (k := k) c →
      ∀ {E : StableHomotopy (isStableCategory_qcoh (prod S Y))}
        {ι : E ⟶ ⨁ fun _ : Fin n => Z.obj} {π : (⨁ fun _ : Fin n => Z.obj) ⟶ E}, ι ≫ π = 𝟙 E →
        (∀ i j, biproduct.ι _ i ≫ π ≫ ι ≫ biproduct.π _ j = T (rowCoefficient μ c i j)) →
        ∀ y, IsSmoothPoint Y y →
          noetherianSheaves hm (prod S (pointSlice Y y))
              ((pullbackColourMap hm (prod.map (𝟙 S) (pointSlice.toBase Y y))).obj
                ((toColours hm _).obj E)) ∧
            ∃ l : ℤ, ∀ m < l, ∀ f : (𝟙_ (ColoursQCoh hm (prod S (pointSlice Y y))))⟦m⟧ ⟶
              (pullbackColourMap hm (prod.map (𝟙 S) (pointSlice.toBase Y y))).obj
                ((toColours hm _).obj E), f = 0

end Rows

variable {k H R : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [CommRing R] [Algebra k R] [IsNoetherianRing R]
  {C : TwoChartCurve k} {F : C.CoordinateFields} {S Y : Prestack k}
  {Φ : Over.mk (nerveMap (algebra H F) ≫ animatedAlgebras.ofAlgebraFunctor k) ⟶ Y.obj}
  [(nerveClasses Φ.left).Full] [(nerveClasses Φ.left).Faithful]
  {B : Type u} [CommRing B] [Algebra k B] [Algebra R B] [IsScalarTower k R B] [IsNoetherianRing B]
  {N : TwoChartTorsor H C B} {DN : N.Connection F} {w : C.A →ₐ[k] k} {φ : N.FrameAt w}
  {ρ : B →ₐ[k] B ⊗[k] H} {P : Type u} [CommRing P] [Algebra k P] {U : TwoChartTorsor H C P}
  {DU : U.Connection F} [Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)}

/-- **Closed equivariant families** of framed local systems are equivariant families in the stack of
local systems, with coherent rows. -/
theorem exists_orbitFamily (hF : F.IsDual) {μ : H →ₗ[k] k}
    (hμ : RightComodule.IsNormalizedIntegral μ) (hU : IsSmoothCover DU)
    (hΦ : IsEssentiallySurjectiveOnOrdinary Φ) (hY : IsPerfectArtinStack Y)
    (hY' : IsQuasiSmoothStack Y) (hZ : IsPerfectArtinStack (prod S Y)) {x : S.points _⦋0⦌}
    (hx : IsStronglyInitial x)
    (hR : S.proj.app _ x = DerivedGeometry.discreteVertex (CommAlgCat.of k R))
    (h : IsEquivariant ρ DN φ) (hN : IsClosedFamily R DN φ DU)
    (hρ : ∀ b, Algebra.TensorProduct.map ρ (AlgHom.id k H) (ρ b) = orbitAction (k := k) H B (ρ b))
    (hρ' : ∀ b, valueAtOne (k := k) H B (ρ b) = b)
    (hρR : ∀ r, ρ (algebraMap R B r) = algebraMap R B r ⊗ₜ 1) :
    ∃ Z : EquivariantFamily S Y ρ, Z.HasCoherentRows hm μ ∧
      (Hom.points Z.family.map).app _ Z.family.point = objectPoint Φ (of DN) ∧
        (∀ b, ordinaryValue Z.family.proj_point (Z.family.functions b) = b) ∧
          ∃ e : Edge x ((Hom.points (Z.toProd ≫ prod.fst S Y)).app _ Z.family.point),
            S.proj.app _ e.edge = (discreteEdge (CommAlgCat.ofHom
              (IsScalarTower.toAlgHom k R B))).edge := by
  obtain ⟨N₂, D₂, φ₂, c, e, hc, he, N₃, D₃, c₂, a, d, r, hcφ, heφ, hc₂, ha, hd, hr, hca, hcd, hea,
    hcr, her⟩ := TwoChartSystem.exists_diagram hF hμ h hρ hρ'
  obtain ⟨Ψ, hΨ, hΨ'⟩ := exists_productMap Φ hR
  choose T adj hT using fun z => exists_adjunction_pointSlice hZ z
  let D (z) : DirectImage (pointSlice.toBase (prod S Y) z) := .ofAdjunction (adj z).some
  let X₁ := overParameters (CommAlgCat.of k R) DN
  let X₂ := overParameters (CommAlgCat.of k R) D₂
  let X₃ := overParameters (CommAlgCat.of k R) D₃
  let c₂' : X₂ ⟶ X₃ := StructuredArrow.homMk c₂
    (CommAlgCat.hom_ext (AlgHom.ext fun r => congr($(hc₂).hom (algebraMap R (B ⊗[k] H) r))))
  let a' : X₂ ⟶ X₃ := StructuredArrow.homMk a (CommAlgCat.hom_ext (AlgHom.ext fun r =>
    congr($(ha).hom (algebraMap R (B ⊗[k] H) r)).trans (congrArg (· ⊗ₜ[k] (1 : H)) (hρR r))))
  let d' : X₂ ⟶ X₃ := StructuredArrow.homMk d (CommAlgCat.hom_ext (AlgHom.ext fun r =>
    congr($(hd).hom (algebraMap R (B ⊗[k] H) r)).trans ((orbitAction (k := k) H B).commutes _)))
  let r' : X₂ ⟶ X₁ := StructuredArrow.homMk r (CommAlgCat.hom_ext (AlgHom.ext fun x =>
    congr($(hr).hom (algebraMap R (B ⊗[k] H) x)).trans ((valueAtOne (k := k) H B).commutes _)))
  let X := equivariantImage D hΨ hZ (i := AlgEquiv.refl) (i₂ := AlgEquiv.refl) (i₃ := AlgEquiv.refl)
    (overMap (R := CommAlgCat.of k R) c hc fun _ => rfl) (overMap e he hρR) c₂' a' d' r'
    (fun _ => rfl) (fun _ => rfl) (fun b => congr($(hc₂).hom b)) (fun b => congr($(ha).hom b))
    (fun b => congr($(hd).hom b)) (fun b => congr($(hr).hom b)) (StructuredArrow.ext _ _ hca)
    (StructuredArrow.ext _ _ hcd) (StructuredArrow.ext _ _ hea) (StructuredArrow.ext _ _ hcr)
    (StructuredArrow.ext _ _ her)
  obtain ⟨T', adj', -⟩ := exists_adjunction_of_isAffineMorphism
    (isAffineMorphism_of_isStronglyInitial hY.1.2.1 (diagramSlice Ψ X₁)
      (isStronglyInitial_identityPoint _))
  let Z : EquivariantFamily S Y ρ := { X with
    family := diagramFamily hΨ X₁ adj'
    toProd := pointSlice.toBase _ _
    toProd_snd := rfl
    counit := (D _).counit
    bijective_counit := (D _).bijective
    map_scalar := fun _ => (D _).map_scalar _ }
  refine ⟨Z, fun {T} hT {n a} ha {E ι π} hE hE' y hy => ?_, diagramSlice_identityPoint hΨ X₁,
    fun b => (diagramFunctions hΨ X₁).apply_symm_apply b, ?_⟩
  · obtain ⟨V⟩ := nonempty_chartValues D hΨ hΦ hy hx hR hΨ' fun N =>
      isAffineMorphism_of_isStronglyInitial hZ.1.2.1 _ (isStronglyInitial_identityPoint _)
    obtain ⟨hT₁, hT₂⟩ := X.comp_operators hT
    exact noetherianSheaves_rows hY' hy V hx hR hU hN hρR hc he hcφ heφ hT hT₁ hT₂ hμ ha hE hE'
  · obtain ⟨ε, hε⟩ := hΨ' X₁
    exact ⟨ε.ofEq rfl (congrArg ((Hom.points (prod.fst S Y)).app _)
      (pointSlice.toBase_identityPoint _ _).symm), hε⟩

end SatakeTheory.MainEquivalence
