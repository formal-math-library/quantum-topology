import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.LS.Cotangent.Chart.ChartComponents
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.LS.Cotangent.Chart.ChartRestriction
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.LS.Cotangent.Chart.RowLegs

/-!
# Components of deformations of a local system restricted to a smaller chart

A map of fibrations that agrees with restriction of deformations to a smaller chart acts on the
components by the restriction of rows modulo derivatives.

## Main results

* `LanglandsSpectral.Internal.isTensorComponentsMap_of_isRowDeformation`
* `LanglandsSpectral.Internal.isTensorComponentsMap_rowComponents`
-/

noncomputable section

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open AlgebraicGeometry
open SatakeTheory.RankOne.AlgebraicGeometry.SchemeTorsor (AffineRestriction)
open ClassicalLanglands
open ClassicalLanglands.LocalSystemPoint (restrict restrictObj restrictMap toAlgebra)
open HopfAlgebra (AffineTorsor PointDerivation adjointCoact antipode)
open HigherCat (hoMap hoVertex)
open SatakeTheory.RankOne.LanglandsStatement.ProjectiveLine (baseDerivation)
open SSet (leftFibrations overFibreMap)
open InfinityCat
open scoped TensorProduct

attribute [local instance] SatakeTheory.RankOne.HopfAlgebra.AffineTorsor.rowsModule
    DerivedGeometry.rightModule
  DerivedGeometry.isCentralScalar_rightModule DerivedGeometry.squareZeroAlgebra

set_option linter.unusedSectionVars false -- slow on modules of rows

namespace SatakeTheory.RankOne.LanglandsSpectral.Internal

open SatakeTheory.RankOne _root_.LanglandsSpectral

section Rows

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {R : Type u} [CommRing R]
  [Algebra k R] {S S' : Type u} [CommRing S] [Algebra k S] [CommRing S'] [Algebra k S']
  {φ : S →ₐ[k] S'} {T : AffineTorsor k H (R ⊗[k] S)} {T' : AffineTorsor k H (R ⊗[k] S')}
  (F : AffineTorsor.Hom (Algebra.TensorProduct.map (AlgHom.id k R) φ) T T') {n : ℕ}
  (c : Fin n → Fin n → H) {D : Derivation k S S} {D' : Derivation k S' S'}
  {δ : Derivation k T.A T.A} {δ' : Derivation k T'.A T'.A}
  (hδ : T.IsConnectionOver (baseDerivation R D) δ)
  (hδ' : T'.IsConnectionOver (baseDerivation R D') δ') {f : S'}
  (hF : F.IsRestriction ((1 : R) ⊗ₜ[k] f) δ δ')

/-- Restriction of classes is that of tensors of rows. -/
theorem rowClass_scaledRowsMap {V : Type u} [AddCommGroup V] [Module R V] (t : T.rows c ⊗[R] V) :
    (rowClassesMap F c hδ hδ' hF).rTensor V (rowClass hδ c V t) =
      rowClass hδ' c V ((scaledRowsMap F f).rTensor V t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul x v => rfl

end Rows

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {U : Over (Spec (CommRingCat.of k))} [IsSeparated U.hom] [SmoothOfRelativeDimension 1 U.hom]
  {S : Type u} [CommRing S] [Algebra k S] [Algebra (Polynomial k) S]
  [IsScalarTower k (Polynomial k) S] [Algebra.FormallyEtale (Polynomial k) S]
  {j : (Spec (.of S)).asOver (Spec (.of k)) ⟶ U} [IsIso j]
  {D : Derivation k S S} (hD : D (algebraMap (Polynomial k) S Polynomial.X) = 1)
  {A : LocalSystemPoint U ((Spec (.of H)).asOver (Spec (.of k)))}
  {r : AffineRestriction A.toBunPoint.torsor (prodChart j A.toBunPoint.algebra)}
  {δ : Derivation k r.torsor.A r.torsor.A}
  (hδ : r.torsor.IsConnectionOver (baseDerivation A.toBunPoint.algebra D) δ)
  (hA : A.connection.HasDerivation r δ)
  {n : ℕ} {d : Fin n → Fin n → H} {b : Module.Basis (Fin n) k (HopfAlgebra.PointDerivation k H)}
  (hb : ∀ j, adjointCoact k H (b j) = ∑ i, b i ⊗ₜ d i j)
  {C : Type (u + 1)} [Category.{u} C] {T : ModuleCat.{u} A.toBunPoint.algebra ⥤ C}
  {P : Over (nerve C : SSet.{u + 1})} (Ψ : nerve (SystemDeformation A) ⟶ P.left)
  (hΨ : Ψ ≫ P.hom =
    nerveMap (ObjectDeformation.forget A.toBunPoint.algebra (toAlgebra U _) A) ≫ nerveMap T)
  (hp : leftFibrations
    (nerveMap (ObjectDeformation.forget A.toBunPoint.algebra (toAlgebra U _) A)))
  {U' : Over (Spec (CommRingCat.of k))} [IsSeparated U'.hom]
  [SmoothOfRelativeDimension 1 U'.hom] {jU : U' ⟶ U}
  {S' : Type u} [CommRing S'] [Algebra k S']
  {j' : (Spec (.of S')).asOver (Spec (.of k)) ⟶ U'} {D' : Derivation k S' S'}
  {P' : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k)))
    (U' ⊗ (algSpec (CommRingCat.of k)).obj (op A.toBunPoint.algebra))}
  {C' : P'.ConnectionAlongFst}
  {r' : AffineRestriction P' (prodChart j' A.toBunPoint.algebra)}
  {δ' : Derivation k r'.torsor.A r'.torsor.A}
  (hδ' : r'.torsor.IsConnectionOver (baseDerivation A.toBunPoint.algebra D') δ')
  (L : LocalSystemPoint U ((Spec (.of H)).asOver (Spec (.of k))) ⥤
    LocalSystemPoint U' ((Spec (.of H)).asOver (Spec (.of k))))
  (hL : L ⋙ toAlgebra U' _ = toAlgebra U _) (hLA : L.obj A = ⟨⟨A.toBunPoint.algebra, P'⟩, C'⟩)
  {Q : Over (nerve C : SSet.{u + 1})}
  (Ψ' : nerve (SystemDeformation (A := (⟨⟨A.toBunPoint.algebra, P'⟩, C'⟩ :
    LocalSystemPoint U' ((Spec (.of H)).asOver (Spec (.of k)))))) ⟶ Q.left)
  (hΨ' : Ψ' ≫ Q.hom =
    nerveMap (ObjectDeformation.forget A.toBunPoint.algebra (toAlgebra U' _) _) ≫ nerveMap T)
  (hQ : leftFibrations Q.hom) (m : P ⟶ Q)
  (Hh : nerve (SystemDeformation A) ⊗ Δ[1] ⟶ Q.left) (h₀ : SSet.ι₀ ≫ Hh = Ψ ≫ m.left)
  (h₁ : SSet.ι₁ ≫ Hh = nerveMap (ObjectDeformation.mapFunctor A.toBunPoint.algebra L hL hLA) ≫ Ψ')
  (hH : Hh ≫ Q.hom = fst _ _ ≫
    nerveMap (ObjectDeformation.forget A.toBunPoint.algebra (toAlgebra U _) A) ≫ nerveMap T)

include hp hQ h₀ h₁ hH in
omit [Algebra (Polynomial k) S] [IsScalarTower k (Polynomial k) S]
    [Algebra.FormallyEtale (Polynomial k) S] [IsIso j] [Algebra.FiniteType k H] in
/-- The map of fibrations takes the component of the point of a deformation to that of the point
of its restriction. -/
theorem mapπ₀_overFibreMap_classifiedPoint (x : SystemDeformation A) :
    SSet.mapπ₀ (overFibreMap m (LanglandsSpectral.objectVertex (T.obj x.module)))
        (SSet.π₀.mk (classifiedPoint Ψ hΨ (Functor.Fiber.mk (rfl :
          (ObjectDeformation.forget A.toBunPoint.algebra (toAlgebra U _) A).obj x = x.module)))) =
      SSet.π₀.mk (classifiedPoint Ψ' hΨ' (Functor.Fiber.mk (rfl :
        (ObjectDeformation.forget A.toBunPoint.algebra (toAlgebra U' _) _).obj
          (pushedDeformation L hL hLA x) = x.module))) := by
  obtain ⟨η⟩ := nonempty_iso_classifiedFunctor Ψ hΨ hp Ψ' hΨ'
    (ObjectDeformation.mapFunctor A.toBunPoint.algebra L hL hLA) rfl hQ m Hh h₀ h₁ hH x.module
  have := InfinityCat.kanComplex_fibre_of_leftFibration hQ
    (LanglandsSpectral.objectVertex (T.obj x.module))
  exact (SSet.mapπ₀_mk _ _).trans ((π₀_mk_eq_iff_nonempty_hom
    (X := objectFibre Q (T.obj x.module))).2 ⟨η.hom.app _⟩)

include hp hQ h₀ h₁ hH in
omit [Algebra (Polynomial k) S] [IsScalarTower k (Polynomial k) S]
    [Algebra.FormallyEtale (Polynomial k) S] [IsIso j] in
/-- The map of fibrations takes the class of a row to the class of the row of the restriction. -/
theorem mapπ₀_overFibreMap_rowClass
    {φ φ'} (hφ : IsRowComponents D δ hb hδ Ψ hΨ φ)
    (hφ' : IsRowComponents D' δ' hb hδ' Ψ' hΨ' φ') {x : SystemDeformation A}
    {t : r.torsor.rows (fun i l ↦ antipode k (d l i)) ⊗[A.toBunPoint.algebra] x.module}
    {t' : r'.torsor.rows (fun i l ↦ antipode k (d l i)) ⊗[A.toBunPoint.algebra] x.module}
    (h : IsRowDeformation D r δ hb x t)
    (h' : IsRowDeformation D' r' δ' hb (pushedDeformation L hL hLA x) t') :
    SSet.mapπ₀ (overFibreMap m (LanglandsSpectral.objectVertex (T.obj x.module)))
        (φ x.module (rowClass hδ (fun i l ↦ antipode k (d l i)) x.module t)) =
      φ' x.module (rowClass hδ' (fun i l ↦ antipode k (d l i)) x.module t') :=
  (congrArg (SSet.mapπ₀ (overFibreMap m (LanglandsSpectral.objectVertex (T.obj x.module))))
    (hφ x t h)).trans
    ((mapπ₀_overFibreMap_classifiedPoint Ψ hΨ hp L hL hLA Ψ' hΨ' hQ m Hh h₀ h₁ hH x).trans
      (hφ' (pushedDeformation L hL hLA x) t' h').symm)

include hD hA hp hQ h₀ h₁ hH in
/-- **A map that carries rows by `ρ` acts by it on components.** -/
theorem isTensorComponentsMap_of_isRowDeformation [Algebra.FinitePresentation k H]
    {φ φ'} (hφ : IsRowComponents D δ hb hδ Ψ hΨ φ)
    (hφ' : IsRowComponents D' δ' hb hδ' Ψ' hΨ' φ')
    (ρ₀ : r.torsor.rows (fun i l ↦ antipode k (d l i)) →ₗ[A.toBunPoint.algebra]
      r'.torsor.rows (fun i l ↦ antipode k (d l i)))
    (ρ : rowClassesModule d hδ ⟶
      rowClassesModule (A := ⟨⟨A.toBunPoint.algebra, P'⟩, C'⟩) (r := r') d hδ')
    (hρ : ∀ (V : ModuleCat.{u} A.toBunPoint.algebra) t,
      ρ.hom.rTensor V (rowClass hδ (fun i l ↦ antipode k (d l i)) V t) =
        rowClass hδ' (fun i l ↦ antipode k (d l i)) V (ρ₀.rTensor V t))
    (hrow : ∀ (x : SystemDeformation A) t, IsRowDeformation D r δ hb x t →
      IsRowDeformation D' r' δ' hb (pushedDeformation L hL hLA x) (ρ₀.rTensor x.module t)) :
    IsTensorComponentsMap m ρ φ φ' := by
  intro V c
  refine Exists.elim (exists_deformation_of_rowClass hb hδ hD hA V c) fun Z hZ ↦
    hZ.elim fun h hh ↦ hh.elim fun hl ht ↦ ht.elim fun t htc ↦ ?_
  refine (congrArg (fun c' ↦ SSet.mapπ₀ (overFibreMap m (LanglandsSpectral.objectVertex (T.obj V)))
    (φ V c'))
    htc.2.symm).trans (Eq.trans ?_ (congrArg (φ' V) (((congrArg (ρ.hom.rTensor V) htc.2.symm).trans
      (hρ V t)).symm)))
  exact mapπ₀_overFibreMap_rowClass hδ hb Ψ hΨ hp hδ' L hL hLA Ψ' hΨ' hQ m Hh h₀ h₁ hH hφ hφ'
    (x := ⟨V, Z, h, hl⟩) htc.1 (hrow ⟨V, Z, h, hl⟩ t htc.1)

variable {γ : S →ₐ[k] S'} (w : algHomEquivSpec γ ≫ j = j' ≫ jU) {e : S'}
  (he : ∀ a, D' (γ a) = e * γ (D a))
  {θ : restrict U' U jU ((Spec (.of H)).asOver (Spec (.of k))) ≅ L}
  (hθ : ∀ B, ∃ h, (toAlgebra U' _).map (θ.hom.app B) = eqToHom h)
  {F : AffineTorsor.Hom (Algebra.TensorProduct.map (AlgHom.id k A.toBunPoint.algebra) γ)
    r.torsor r'.torsor}
  (hF : algHomEquivSpec F.toAlgHom ≫ r.point = r'.point ≫
    (θ.hom.app A ≫ eqToHom hLA).toBunHom.torsor.hom ≫ (restrictMap jU A).hom)
  (hFr : F.IsRestriction ((1 : A.toBunPoint.algebra) ⊗ₜ e) δ δ')

include hD hA hp hQ h₀ h₁ hH w he hθ hF hFr in
/-- **Restriction acts on components by restriction of rows modulo derivatives.** -/
theorem isTensorComponentsMap_rowComponents [Algebra.FinitePresentation k H]
    {φ φ'} (hφ : IsRowComponents D δ hb hδ Ψ hΨ φ)
    (hφ' : IsRowComponents D' δ' hb hδ' Ψ' hΨ' φ') :
    IsTensorComponentsMap m
      (ModuleCat.ofHom (rowClassesMap F (fun i l ↦ antipode k (d l i)) hδ hδ' hFr)) φ φ' :=
  isTensorComponentsMap_of_isRowDeformation hD hδ hA hb Ψ hΨ hp hδ' L hL hLA Ψ' hΨ' hQ m Hh h₀ h₁
    hH hφ hφ' (scaledRowsMap F e) _ (fun _ t ↦ rowClass_scaledRowsMap F _ hδ hδ' hFr t)
    fun _ _ h ↦ h.restrict L hL hLA hθ hF w hb he hδ' hFr _ (scaledRowsMap_apply F e)

end SatakeTheory.RankOne.LanglandsSpectral.Internal

end
