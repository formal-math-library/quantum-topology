import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.Chart.DeformationCategoryFibres
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.LS.Cotangent.Chart.ChartDeformations
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.LS.Cotangent.Chart.ClassifiedTensor
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.LS.Cotangent.GluedDeformations

/-!
# The components of the deformations of a local system in a chart

When the deformations of a local system on a curve with a coordinate classify those of its point,
the components of the latter over a module `V` are the rows tensored with `V` up to derivatives.
The bijection is characterised by sending the class of a row of a deformation to the component of
the point of that deformation, so maps that carry rows by a linear map act on components by it.

## Main definitions

* `LanglandsSpectral.Internal.rowClass`, `LanglandsSpectral.Internal.rowClassesModule`
* `LanglandsSpectral.Internal.IsRowComponents`

## Main results

* `LanglandsSpectral.Internal.exists_isRowComponents`
-/

noncomputable section

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open AlgebraicGeometry
open SatakeTheory.RankOne.AlgebraicGeometry.SchemeTorsor (AffineRestriction)
open ClassicalLanglands DerivedGeometry
open HopfAlgebra (AffineTorsor PointDerivation adjointCoact antipode)
open SatakeTheory.RankOne.LanglandsStatement.ProjectiveLine (baseDerivation)
open scoped TensorProduct
open InfinityCat SSet
open ClassicalLanglands.LocalSystemPoint (toAlgebra)

attribute [local instance] SatakeTheory.RankOne.HopfAlgebra.AffineTorsor.rowsModule
    DerivedGeometry.rightModule
  DerivedGeometry.isCentralScalar_rightModule DerivedGeometry.squareZeroAlgebra

set_option linter.unusedSectionVars false -- slow on modules of rows

namespace SatakeTheory.RankOne.LanglandsSpectral.Internal

open SatakeTheory.RankOne _root_.LanglandsSpectral

section Rows

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {R : Type u} [CommRing R]
  [Algebra k R] {S : Type u} [CommRing S] [Algebra k S] {T : AffineTorsor k H (R ⊗[k] S)}
  {D : Derivation k S S} {δ : Derivation k T.A T.A}
  (hδ : T.IsConnectionOver (baseDerivation R D) δ) {n : ℕ}

/-- The class of a tensor of rows modulo derivatives. -/
abbrev rowClass (c : Fin n → Fin n → H) (V : Type u) [AddCommGroup V] [Module R V] :
    T.rows c ⊗[R] V →ₗ[R]
      (T.rows c ⧸ LinearMap.range (rowsDerivativeLinear (m := c) hδ)) ⊗[R] V :=
  (LinearMap.range (rowsDerivativeLinear (m := c) hδ)).mkQ.rTensor V

/-- Classes agree exactly when the tensors differ by a derivative. -/
theorem rowClass_eq_iff {c : Fin n → Fin n → H} {V : Type u} [AddCommGroup V] [Module R V]
    {t t' : T.rows c ⊗[R] V} :
    rowClass hδ c V t = rowClass hδ c V t' ↔
      ∃ ε, t + (rowsDerivativeLinear hδ).rTensor V ε = t' := by
  have h := rTensor_exact V (LinearMap.exact_map_mkQ_range (rowsDerivativeLinear (m := c) hδ))
    (Submodule.mkQ_surjective _)
  rw [eq_comm, ← sub_eq_zero, ← map_sub, h (t' - t)]
  exact ⟨fun ⟨ε, hε⟩ ↦ ⟨ε, by rw [hε, add_sub_cancel]⟩,
    fun ⟨ε, hε⟩ ↦ ⟨ε, eq_sub_of_add_eq' hε⟩⟩

/-- Classes are natural in maps of modules. -/
theorem rowClass_lTensor {c : Fin n → Fin n → H} {V V' : Type u} [AddCommGroup V] [Module R V]
    [AddCommGroup V'] [Module R V'] (f : V →ₗ[R] V') (t : T.rows c ⊗[R] V) :
    rowClass hδ c V' (f.lTensor (T.rows c) t) = f.lTensor _ (rowClass hδ c V t) :=
  DFunLike.congr_fun ((LinearMap.rTensor_comp_lTensor _ _ _).trans
    (LinearMap.lTensor_comp_rTensor _ _ _).symm) t

/-- A map that takes one class to another takes the tensors to tensors that differ by a
derivative. -/
theorem exists_add_eq_of_lTensor_rowClass_eq {c : Fin n → Fin n → H} {V V' : Type u}
    [AddCommGroup V] [Module R V] [AddCommGroup V'] [Module R V'] {f : V →ₗ[R] V'}
    {t : T.rows c ⊗[R] V} {t' : T.rows c ⊗[R] V'}
    (h : f.lTensor _ (rowClass hδ c V t) = rowClass hδ c V' t') :
    ∃ ε, t' + (rowsDerivativeLinear hδ).rTensor V' ε = f.lTensor (T.rows c) t :=
  (rowClass_eq_iff hδ).1 (h.symm.trans (rowClass_lTensor hδ f t).symm)

end Rows

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  {U : Over (Spec (CommRingCat.of k))} [IsSeparated U.hom] [SmoothOfRelativeDimension 1 U.hom]
  {S : Type u} [CommRing S] [Algebra k S]
  {j : (Spec (.of S)).asOver (Spec (.of k)) ⟶ U}
  {D : Derivation k S S} {A : LocalSystemPoint U ((Spec (.of H)).asOver (Spec (.of k)))}
  {r : AffineRestriction A.toBunPoint.torsor (prodChart j A.toBunPoint.algebra)}
  {δ : Derivation k r.torsor.A r.torsor.A} {n : ℕ} [Algebra.FiniteType k H]
  {d : Fin n → Fin n → H} {b : Module.Basis (Fin n) k (HopfAlgebra.PointDerivation k H)}
  (hb : ∀ j, adjointCoact k H (b j) = ∑ i, b i ⊗ₜ d i j)
  (hδ : r.torsor.IsConnectionOver (baseDerivation A.toBunPoint.algebra D) δ)

variable (d) in
/-- The rows modulo derivatives. -/
abbrev rowClassesModule : ModuleCat.{u} A.toBunPoint.algebra :=
  ModuleCat.of A.toBunPoint.algebra ((r.torsor.rows fun i l ↦ antipode k (d l i)) ⧸
    LinearMap.range (rowsDerivativeLinear (m := fun i l ↦ antipode k (d l i)) hδ))

variable {C : Type (u + 1)} [Category.{u} C] {T : ModuleCat.{u} A.toBunPoint.algebra ⥤ C}
  {P : Over (nerve C : SSet.{u + 1})} (Ψ : nerve (SystemDeformation A) ⟶ P.left)
  (hΨ : Ψ ≫ P.hom =
    nerveMap (ObjectDeformation.forget A.toBunPoint.algebra (toAlgebra U _) A) ≫ nerveMap T)

variable (D δ) in
/-- The bijections send the class of a row of a deformation to the component of the point of that
deformation. -/
def IsRowComponents
    (φ : ∀ V : ModuleCat.{u} A.toBunPoint.algebra,
      rowClassesModule d hδ ⊗[A.toBunPoint.algebra] V ≃
        SSet.π₀ (objectFibre P (T.obj V))) : Prop :=
  ∀ (x : SystemDeformation A)
    (t : (r.torsor.rows fun i l ↦ antipode k (d l i)) ⊗[A.toBunPoint.algebra] x.module),
    IsRowDeformation D r δ hb x t →
      φ x.module (rowClass hδ (fun i l ↦ antipode k (d l i)) x.module t) =
        SSet.π₀.mk (classifiedPoint Ψ hΨ (Functor.Fiber.mk (rfl :
          (ObjectDeformation.forget A.toBunPoint.algebra (toAlgebra U _) A).obj x = x.module)))

variable [IsIso j] [Algebra (Polynomial k) S] [IsScalarTower k (Polynomial k) S]
  [Algebra.FormallyEtale (Polynomial k) S]
  (hD : D (algebraMap (Polynomial k) S Polynomial.X) = 1)
  (hA : A.connection.HasDerivation r δ) (hd : FDComod.IsComatrix (k := k) d)

include hD in
/-- **A map of modules that takes the class of a row to that of a row** is that of a map of
deformations. -/
theorem IsRowDeformation.exists_map_of_rowClass_eq {x y : SystemDeformation A}
    {t : r.torsor.rows (fun i l ↦ antipode k (d l i)) ⊗[A.toBunPoint.algebra] x.module}
    {t' : r.torsor.rows (fun i l ↦ antipode k (d l i)) ⊗[A.toBunPoint.algebra] y.module}
    (h : IsRowDeformation D r δ hb x t) (h' : IsRowDeformation D r δ hb y t')
    (f : x.module ⟶ y.module)
    (hc : f.hom.lTensor _ (rowClass hδ (fun i l ↦ antipode k (d l i)) x.module t) =
      rowClass hδ (fun i l ↦ antipode k (d l i)) y.module t') :
    ∃ φ : x ⟶ y, φ.linear = f := by
  exact (exists_add_eq_of_lTensor_rowClass_eq hδ hc).elim fun ε hε ↦
    h.exists_map hb hD f (hε ▸ h'.add hb hδ ε)

include hD in
/-- **Deformations over one module with rows of one class are joined over it.** -/
theorem IsRowDeformation.nonempty_fiberHom_of_rowClass_eq {x : SystemDeformation A}
    {X : LocalSystemPoint U ((Spec (.of H)).asOver (Spec (.of k)))} {h : X ⟶ A}
    {hl : (toAlgebra U _).IsHomLift ((squareZeroFst A.toBunPoint.algebra).app x.module) h}
    {s t : r.torsor.rows (fun i l ↦ antipode k (d l i)) ⊗[A.toBunPoint.algebra] x.module}
    (hs : IsRowDeformation D r δ hb ⟨x.module, X, h, hl⟩ s) (ht : IsRowDeformation D r δ hb x t)
    (hc : rowClass hδ (fun i l ↦ antipode k (d l i)) x.module s =
      rowClass hδ (fun i l ↦ antipode k (d l i)) x.module t) :
    Nonempty
      ((Functor.Fiber.mk (rfl :
          (ObjectDeformation.forget A.toBunPoint.algebra (toAlgebra U _) A).obj
            ⟨x.module, X, h, hl⟩ = x.module)) ⟶
        Functor.Fiber.mk (rfl :
          (ObjectDeformation.forget A.toBunPoint.algebra (toAlgebra U _) A).obj x = x.module)) := by
  obtain ⟨φ, hφ⟩ := hs.exists_map_of_rowClass_eq hb hδ hD ht (𝟙 x.module)
    ((LinearMap.lTensor_id_apply _ _ _).trans hc)
  have : (ObjectDeformation.forget A.toBunPoint.algebra (toAlgebra U _) A).IsHomLift
      (𝟙 x.module) φ :=
    IsHomLift.of_fac' _ _ φ rfl rfl
      (hφ.trans ((Category.comp_id _).symm.trans (Category.id_comp _).symm))
  exact ⟨Functor.Fiber.homMk _ x.module φ⟩

omit [IsIso j] [Algebra (Polynomial k) S] [IsScalarTower k (Polynomial k) S]
    [Algebra.FormallyEtale (Polynomial k) S] in
include hd in
/-- **Deformations joined over one module have rows of one class.** -/
theorem IsRowDeformation.rowClass_eq_of_fiberHom {V : ModuleCat.{u} A.toBunPoint.algebra}
    {X X' : LocalSystemPoint U ((Spec (.of H)).asOver (Spec (.of k)))} {h : X ⟶ A} {h' : X' ⟶ A}
    {hl : (toAlgebra U _).IsHomLift ((squareZeroFst A.toBunPoint.algebra).app V) h}
    {hl' : (toAlgebra U _).IsHomLift ((squareZeroFst A.toBunPoint.algebra).app V) h'}
    {s t : r.torsor.rows (fun i l ↦ antipode k (d l i)) ⊗[A.toBunPoint.algebra] V}
    (hs : IsRowDeformation D r δ hb ⟨V, X, h, hl⟩ s)
    (ht : IsRowDeformation D r δ hb ⟨V, X', h', hl'⟩ t)
    (f : (Functor.Fiber.mk (rfl :
          (ObjectDeformation.forget A.toBunPoint.algebra (toAlgebra U _) A).obj
            ⟨V, X, h, hl⟩ = V)) ⟶
        Functor.Fiber.mk (rfl :
          (ObjectDeformation.forget A.toBunPoint.algebra (toAlgebra U _) A).obj
            ⟨V, X', h', hl'⟩ = V)) :
    rowClass hδ (fun i l ↦ antipode k (d l i)) V s =
      rowClass hδ (fun i l ↦ antipode k (d l i)) V t := by
  have : (ObjectDeformation.forget A.toBunPoint.algebra (toAlgebra U _) A).IsHomLift
      (𝟙 V) f.1 := f.2
  have hf : f.1.linear = 𝟙 V :=
    (IsHomLift.fac' (ObjectDeformation.forget A.toBunPoint.algebra (toAlgebra U _) A)
      (𝟙 V) f.1).trans ((Category.id_comp _).trans (Category.comp_id _))
  have e : f.1.linear.hom.lTensor (r.torsor.rows fun i l ↦ antipode k (d l i)) s = s :=
    (congrArg (fun m : V ⟶ V ↦ m.hom.lTensor (r.torsor.rows fun i l ↦ antipode k (d l i)) s)
      hf).trans (LinearMap.lTensor_id_apply _ _ _)
  exact (congrArg _ e).symm.trans ((rowClass_eq_iff hδ).2
    (hs.exists_add_eq_of_map hb hδ hd ht f.1))

include hD hA in
/-- **Every class of rows is that of a deformation.** -/
theorem exists_deformation_of_rowClass [Algebra.FinitePresentation k H]
    (V : ModuleCat.{u} A.toBunPoint.algebra)
    (c : rowClassesModule d hδ ⊗[A.toBunPoint.algebra] V) :
    ∃ (X : LocalSystemPoint U ((Spec (.of H)).asOver (Spec (.of k)))) (h : X ⟶ A)
      (hl : (toAlgebra U _).IsHomLift ((squareZeroFst A.toBunPoint.algebra).app V) h)
      (t : r.torsor.rows (fun i l ↦ antipode k (d l i)) ⊗[A.toBunPoint.algebra] V),
      IsRowDeformation D r δ hb ⟨V, X, h, hl⟩ t ∧
        rowClass hδ (fun i l ↦ antipode k (d l i)) V t = c := by
  refine (LinearMap.rTensor_surjective V (Submodule.mkQ_surjective
    (LinearMap.range (rowsDerivativeLinear (m := fun i l ↦ antipode k (d l i)) hδ))) c).elim
      fun t ht ↦ ?_
  exact (exists_deformation_of_row hb hδ hA hD V t).elim fun X hX ↦ hX.elim fun h hh ↦
    hh.elim fun hl hrow ↦ ⟨X, h, hl, t, hrow, ht⟩

variable (hp : SSet.leftFibrations (nerveMap (ObjectDeformation.forget A.toBunPoint.algebra
    (toAlgebra U ((Spec (.of H)).asOver (Spec (.of k)))) A)))
  (hP : SSet.leftFibrations P.hom)
  (hfib : ∀ a, HigherCat.IsWeakEquivalence (mapOver.fibrePushforward
    (P := Over.mk (nerveMap (ObjectDeformation.forget A.toBunPoint.algebra (toAlgebra U _) A)))
      Ψ hΨ (rfl : (nerveMap T).app _ a = _)))

include hD hA hd hp hP hfib

/-- **The components over `V` are the rows tensored with `V` up to derivatives**, naturally. -/
theorem exists_isRowComponents [Algebra.Smooth k H] [Algebra.FinitePresentation k H] :
    ∃ φ, IsTensorComponents T (rowClassesModule d hδ) φ ∧
      IsRowComponents D δ hb hδ Ψ hΨ φ := by
  choose X hX hl row hrow hc using exists_deformation_of_rowClass hb hδ hD hA
  obtain ⟨φ, hφ, hφobj⟩ := exists_isTensorComponents_of_classified Ψ hΨ hp hP hfib
    (N := rowClassesModule d hδ)
    (fun V t ↦ Functor.Fiber.mk (rfl :
      (ObjectDeformation.forget A.toBunPoint.algebra (toAlgebra U _) A).obj
        ⟨V, X V t, hX V t, hl V t⟩ = V))
    (fun V x ↦ by
      obtain ⟨x, rfl⟩ := x
      obtain ⟨t, ht⟩ := exists_isRowDeformation hb hδ hA hd x
      exact ⟨_, (hrow x.module _).nonempty_fiberHom_of_rowClass_eq hb hδ hD ht (hc x.module _)⟩)
    (fun V t t' ⟨f⟩ ↦ (hc V t).symm.trans
      (((hrow V t).rowClass_eq_of_fiberHom hb hδ hd (hrow V t') f).trans (hc V t')))
    (fun {V V'} f t ↦ by
      obtain ⟨φ, hφ⟩ := (hrow V t).exists_map_of_rowClass_eq hb hδ hD
        (hrow V' (f.hom.lTensor _ t)) f
        ((congrArg (f.hom.lTensor _) (hc V t)).trans (hc V' _).symm)
      exact ⟨φ, IsHomLift.of_fac' _ _ φ rfl rfl
        (hφ.trans ((Category.comp_id _).symm.trans (Category.id_comp _).symm))⟩)
  exact ⟨φ, hφ, fun x t ht ↦ (hφobj _ _).trans ((π₀_mk_classifiedPoint_eq_iff _ _ hp hP hfib).2
    ((hrow x.module _).nonempty_fiberHom_of_rowClass_eq hb hδ hD ht (hc x.module _)))⟩

end SatakeTheory.RankOne.LanglandsSpectral.Internal

end
