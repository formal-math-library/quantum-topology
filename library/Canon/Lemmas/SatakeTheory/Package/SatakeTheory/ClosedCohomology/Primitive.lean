import Mathlib.CategoryTheory.Sites.ConcreteSheafification
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.ClosedCohomology.Grassmannian
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.ClosedCohomology.Unit
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.PinningPart2.CupProduct.Action

/-!
# Primitive classes as derivations

A class on the affine Grassmannian has the coproduct `x ⊗ 1 + 1 ⊗ x` exactly when cup product by it
is a derivation for convolution.

## Main results

* `SatakeTheory.isPrimitiveClass_iff`, `SatakeTheory.isLieAlgebraImage_iff`: primitive classes and their
  images in a Lie algebra, in both descriptions of the cohomology of closed subsets.
-/

universe v u

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry

open DerivedGeometry ClassicalLanglands LanglandsStatement LanglandsStatement.MatrixRealisation

open scoped DirectSum TensorProduct

noncomputable section

namespace SatakePackage.SatakeTheory

open _root_.SatakeTheory

open SatakePackage

attribute [local instance] smooth_latticeAmbient isProper_latticeAmbient SheafOfModules.hasExt
  HasDerivedCategory.standard

section Leibniz

open Functor.LaxMonoidal

variable {k : Type u} [Field k] {C : Type*} [Category C] [MonoidalCategory C]
  {F : C ⥤ ModuleCat.{u} k} [F.Monoidal]

/-- The Leibniz rule alone makes a derivation. -/
theorem isMonoidalDerivation_of_app_μ {c : F ⟶ F}
    (hc : ∀ (X Y : C) (x : F.obj X) (y : F.obj Y),
      (c.app (X ⊗ Y)).hom ((μ F X Y).hom (x ⊗ₜ[k] y)) =
        (μ F X Y).hom ((c.app X).hom x ⊗ₜ[k] y) + (μ F X Y).hom (x ⊗ₜ[k] (c.app Y).hom y)) :
    F.IsMonoidalDerivation c := by
  refine ⟨?_, hc⟩
  have hl : ∀ v : F.obj (𝟙_ C), (F.map (λ_ (𝟙_ C)).hom).hom
      ((μ F (𝟙_ C) (𝟙_ C)).hom ((ε F).hom (1 : k) ⊗ₜ[k] v)) = v := fun v => by
    have h := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (left_unitality F (𝟙_ C)))
      ((1 : k) ⊗ₜ[k] v)
    exact h.symm.trans (one_smul k v)
  have hr : ∀ v : F.obj (𝟙_ C), (F.map (λ_ (𝟙_ C)).hom).hom
      ((μ F (𝟙_ C) (𝟙_ C)).hom (v ⊗ₜ[k] (ε F).hom (1 : k))) = v := fun v => by
    have h := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (right_unitality F (𝟙_ C)))
      (v ⊗ₜ[k] (1 : k))
    rw [← unitors_equal] at h
    exact h.symm.trans (one_smul k v)
  have key := congrArg (F.map (λ_ (𝟙_ C)).hom).hom
    (hc (𝟙_ C) (𝟙_ C) ((ε F).hom (1 : k)) ((ε F).hom (1 : k)))
  have hn := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (c.naturality (λ_ (𝟙_ C)).hom))
    ((μ F (𝟙_ C) (𝟙_ C)).hom ((ε F).hom (1 : k) ⊗ₜ[k] (ε F).hom (1 : k)))
  rw [map_add, hl, hr] at key
  have h := hn.symm.trans (congrArg (c.app (𝟙_ C)).hom (hl ((ε F).hom (1 : k))))
  exact left_eq_add.1 (h.symm.trans key)

end Leibniz

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {ρ : MatrixRealisation k H}
  [∀ n, PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion n k))]
  [∀ n, PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion n k))] {d : ℕ → ℕ}
  {γ : ∀ n, Abelian.Ext (structureModule (ρ.latticeAmbient (n + 1) k))
    ((pushforwardDModule (ρ.ambientInclusion n k)).obj (structureModule (ρ.latticeAmbient n k)))
    (d n)} {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  {P : HopfAlgebra.BorelTorus k H X} {a : ℕ} (hG : HopfAlgebra.IsReductive k H)
  (hγ : ∀ n, IsFundamentalClass (γ n))

include hG hγ in
/-- **`H*(Gr)` acts on cohomology by cup product.** -/
theorem exists_forall_isActionOf :
    ∃ act : TotalCohomology ρ γ →ₗ[k] (ρ.cohomology P γ ⟶ ρ.cohomology P γ),
      ∀ a x, IsActionOf ρ γ P x.1
        (act (DirectSum.lof k ℕ (fun a => grassmannianCohomology ρ γ a) a x)) := by
  choose act hact using fun (a : ℕ) (x : grassmannianCohomology ρ γ a) =>
    exists_isActionOf (P := P) ((mem_grassmannianCohomology_iff hG P hγ).1 x.2) hγ
  refine ⟨DirectSum.toModule k ℕ _ fun a =>
    { toFun := act a
      map_add' := fun x y => ?_
      map_smul' := fun c x => ?_ }, fun a x => ?_⟩
  · refine (hact a (x + y)).unique hγ ?_
    rw [Submodule.coe_add, map_add]
    exact (hact a x).add (hact a y)
  · refine (hact a (c • x)).unique hγ ?_
    rw [Submodule.coe_smul, map_smul]
    exact (hact a x).smul c
  · rw [DirectSum.toModule_lof]
    exact (isActionOf_iff P).2 (hact a x)

omit [ConnectedSpace (PrimeSpectrum H)] in
/-- When `e` acts as the identity, `y ⊗ e + e ⊗ y` acts by the Leibniz rule. -/
theorem map_cupWith_add {act : TotalCohomology ρ γ →ₗ[k] (ρ.cohomology P γ ⟶ ρ.cohomology P γ)}
    {e : TotalCohomology ρ γ} (he : act e = 𝟙 _) (y : TotalCohomology ρ γ)
    {A B : ρ.SatakeCategory P} (u : (ρ.cohomology P γ).obj A) (v : (ρ.cohomology P γ).obj B) :
    TensorProduct.map (cupWith act u) (cupWith act v) (y ⊗ₜ e + e ⊗ₜ y) =
      ((act y).app A).hom u ⊗ₜ[k] v + u ⊗ₜ[k] ((act y).app B).hom v := by
  have h : ∀ {A : ρ.SatakeCategory P} (u : (ρ.cohomology P γ).obj A), cupWith act u e = u :=
    fun {A} u => LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (NatTrans.congr_app he A)) u
  rw [map_add, TensorProduct.map_tmul, TensorProduct.map_tmul, h, h]
  rfl

variable [MonoidalCategory (ρ.SatakeCategory P)] [(ρ.cohomology P γ).Monoidal]

include hG hγ in
/-- **A class is primitive when cup product by it is a derivation for convolution.** -/
theorem isPrimitiveClass_iff {x : LevelClasses ρ a} :
    IsPrimitiveClass ρ γ P x ↔ ρ.IsConvolutionProduct P (fun A B => A ⊗ B) ∧
      Paired.IsPrimitiveClass ρ γ P (pairedLevels ρ a x) := by
  constructor
  · rintro ⟨y, e, rfl, he, hconv, act, hact, hco⟩
    refine ⟨hconv, (mem_grassmannianCohomology_iff hG P hγ).1 y.2, _,
      (isActionOf_iff P).1 (hact a y), isMonoidalDerivation_of_app_μ fun A B u v => ?_⟩
    have he' : act (DirectSum.lof k ℕ (fun a => grassmannianCohomology ρ γ a) 0 e) = 𝟙 _ :=
      ((isActionOf_iff P).1 (hact 0 e)).unique hγ ((isActionOf_iff P).1 he)
    exact (hco A B u v).trans ((congrArg _ (map_cupWith_add he' _ u v)).trans (map_add _ _ _))
  · rintro ⟨hconv, hx, η, hη, hder⟩
    obtain ⟨act, hact⟩ := exists_forall_isActionOf (P := P) hG hγ
    refine ⟨⟨x, (mem_grassmannianCohomology_iff hG P hγ).2 hx⟩, ⟨unitFamily ρ, unitFamily_mem γ⟩,
      rfl, isActionOf_unitFamily γ P, hconv, act, hact, fun A B u v => ?_⟩
    have he := ((isActionOf_iff P).1 (hact 0 ⟨unitFamily ρ, unitFamily_mem γ⟩)).unique hγ
      ((isActionOf_iff P).1 (isActionOf_unitFamily γ P))
    obtain rfl := hη.unique hγ ((isActionOf_iff P).1 (hact a ⟨x,
      (mem_grassmannianCohomology_iff hG P hγ).2 hx⟩))
    exact (hder.app_μ A B u v).trans
      ((map_add _ _ _).symm.trans (congrArg _ (map_cupWith_add he _ u v).symm))

include hG hγ in
/-- **The images of primitive classes, in both descriptions.** -/
theorem isLieAlgebraImage_iff {A : Type v} [CommRing A] [HopfAlgebra k A]
    {S : FDComod k A ⥤ ρ.SatakeCategory P} [S.Monoidal]
    {β : S ⋙ ρ.cohomology P γ ≅ FDComod.forgetModule} {x : LevelClasses ρ a}
    {ξ : HopfAlgebra.PointDerivation k A} :
    IsLieAlgebraImage ρ γ P S β x ξ ↔ S.IsEquivalence ∧ β.hom.IsMonoidal ∧
      IsPrimitiveClass ρ γ P x ∧ Paired.IsLieAlgebraImage ρ γ P S β (pairedLevels ρ a x) ξ := by
  refine and_congr_right' (and_congr_right' (and_congr_right fun hx => exists_congr fun η =>
    (and_congr_left' (isActionOf_iff P)).trans (and_congr_right fun hη => and_iff_right ?_)))
  obtain ⟨-, -, η', hη', hder⟩ := (isPrimitiveClass_iff hG hγ).1 hx
  exact hη.unique hγ hη' ▸ hder

end SatakePackage.SatakeTheory

end
