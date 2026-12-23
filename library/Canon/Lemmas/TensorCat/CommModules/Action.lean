/-
Modules over a commutative ring acting on the finitely generated modules over an algebra.
-/
import Canon.Lemmas.TensorCat.FiniteModules.Presentation
import Canon.TensorCat.Bimodule
import Canon.TensorCat.LinearFunctor
import Mathlib.Algebra.Category.FGModuleCat.Basic
import Mathlib.CategoryTheory.Monoidal.Action.Basic
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.RingTheory.TensorProduct.Finite

/-!
# Module categories over the modules over a commutative ring

Let `S` be a commutative ring and `A` an algebra over `S`. For a finitely generated
`A`-module `M` and a finitely generated `S`-module `X`, the tensor product `M ⊗[S] X` is a
finitely generated `A`-module, `A` acting on the factor `M` (`actObj`). This makes the
monoidal category `FGModuleCat S`, with the tensor product over `S`, act on `FGModuleCat A`:

* `rightAction S A`: the right action `M ⊙ᵣ X = M ⊗[S] X`, with associator
  `M ⊗ (X ⊗ Y) ≅ (M ⊗ X) ⊗ Y` and unit isomorphism `M ⊗ S ≅ M`;
* `leftAction S A`: the left action, on the same objects `X ⊙ₗ M = M ⊗[S] X`, obtained from
  the right action through the symmetry of the tensor product over `S`;
* `bimoduleCategory S T A`: for a second commutative ring `T` over which `A` is an algebra,
  the left action of `FGModuleCat S` and the right action of `FGModuleCat T` commute, by the
  isomorphism `(M ⊗[S] X) ⊗[T] Y ≅ (M ⊗[T] Y) ⊗[S] X`, and make `FGModuleCat A` a bimodule
  category;
* `isRightExactBilinear_rightAction`, `isRightExactBilinear_leftAction`: over a field `k`
  over which `S` and `A` are compatible algebras, both actions are additive, `k`-linear and
  right exact in each variable.

For `S` a field and `A` an algebra over it this is the action of vector spaces of
`Canon.Lemmas.TensorCat.FiniteModules.VectAction`. The three structures are definitions, to
be used as local instances. All laws are checked on pure tensors (`actObj_hom_ext` and its
variants for iterated tensor products).
-/

open CategoryTheory CategoryTheory.Limits TensorProduct MonoidalCategory

universe w

namespace TensorCat.CommModules

section Scalars

variable (S : Type w) [CommRing S] {A : Type w} [Ring A] [Algebra S A]

/-- A module over an `S`-algebra `A` is a module over `S`, by restriction of scalars. -/
@[instance_reducible]
def moduleOfAlgebraModule (M : ModuleCat.{w} A) : Module S M :=
  Module.restrictScalars S A M

attribute [local instance] moduleOfAlgebraModule

/-- The scalars of `S` act on a module over an `S`-algebra `A` through `A`. -/
theorem isScalarTower_of_algebraModule (M : ModuleCat.{w} A) : IsScalarTower S A M :=
  IsScalarTower.restrictScalars S A M

/-- On a module over an algebra `A` over two commutative rings `S` and `T`, the scalars of
`S` and of `T` commute, both being central in `A`. -/
theorem smulCommClass_of_algebraModule (T : Type w) [CommRing T] [Algebra T A]
    (M : ModuleCat.{w} A) : SMulCommClass S T M :=
  ⟨fun s t m => by
    change algebraMap S A s • algebraMap T A t • m = algebraMap T A t • algebraMap S A s • m
    rw [smul_smul, smul_smul, Algebra.commutes]⟩

end Scalars

attribute [local instance] moduleOfAlgebraModule isScalarTower_of_algebraModule
  smulCommClass_of_algebraModule

section ActObj

variable (S : Type w) [CommRing S] {A : Type w} [Ring A] [Algebra S A]

/-- The tensor product over `S` of a finitely generated module over an `S`-algebra `A` with
a finitely generated `S`-module is a finitely generated `A`-module. -/
theorem finite_tensor (M : FGModuleCat.{w} A) (X : FGModuleCat.{w} S) :
    Module.Finite A (M ⊗[S] X) := by
  obtain ⟨s, hs⟩ := (inferInstance : Module.Finite A M).fg_top
  obtain ⟨t, ht⟩ := (inferInstance : Module.Finite S X).fg_top
  classical
  refine ⟨⟨Finset.image₂ (fun m x => m ⊗ₜ[S] x) s t, eq_top_iff.mpr ?_⟩⟩
  rintro z -
  induction z using TensorProduct.induction_on with
  | zero => exact zero_mem _
  | add x y hx hy => exact add_mem hx hy
  | tmul m x =>
    have hm : m ∈ Submodule.span A (s : Set M) := hs ▸ Submodule.mem_top
    have hx : x ∈ Submodule.span S (t : Set X) := ht ▸ Submodule.mem_top
    induction hx using Submodule.span_induction with
    | mem x hx =>
      induction hm using Submodule.span_induction with
      | mem m hm =>
        exact Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_image₂_of_mem hm hx))
      | zero =>
        rw [TensorProduct.zero_tmul]
        exact zero_mem _
      | add m m' _ _ h h' =>
        rw [TensorProduct.add_tmul]
        exact add_mem h h'
      | smul a m _ h =>
        rw [← TensorProduct.smul_tmul']
        exact Submodule.smul_mem _ a h
    | zero =>
      rw [TensorProduct.tmul_zero]
      exact zero_mem _
    | add x x' _ _ h h' =>
      rw [TensorProduct.tmul_add]
      exact add_mem h h'
    | smul c x _ h =>
      rw [TensorProduct.tmul_smul, ← algebraMap_smul A c (m ⊗ₜ[S] x)]
      exact Submodule.smul_mem _ _ h

/-- The tensor product `M ⊗[S] X` of a finitely generated `A`-module `M` with a finitely
generated `S`-module `X`, as a finitely generated `A`-module: `A` acts on the factor `M`. -/
noncomputable def actObj (M : FGModuleCat.{w} A) (X : FGModuleCat.{w} S) : FGModuleCat.{w} A :=
  haveI := finite_tensor S M X
  FGModuleCat.of A (M ⊗[S] X)

/-- A pure tensor, as an element of `actObj S M X`. -/
abbrev actObj.tmul {M : FGModuleCat.{w} A} {X : FGModuleCat.{w} S} (m : M) (x : X) :
    actObj S M X := m ⊗ₜ[S] x

/-- Two morphisms out of `M ⊗ X` agree when they agree on pure tensors. -/
theorem actObj_hom_ext {M : FGModuleCat.{w} A} {X : FGModuleCat.{w} S} {N : FGModuleCat.{w} A}
    {φ ψ : actObj S M X ⟶ N}
    (h : ∀ (m : M) (x : X), φ.hom.hom (actObj.tmul S m x) = ψ.hom.hom (actObj.tmul S m x)) :
    φ = ψ := by
  apply FGModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  obtain ⟨z', rfl⟩ : ∃ z' : M ⊗[S] X, z' = z := ⟨z, rfl⟩
  induction z' using TensorProduct.induction_on with
  | zero => exact (map_zero φ.hom.hom).trans (map_zero ψ.hom.hom).symm
  | tmul m x => exact h m x
  | add z z' hz hz' =>
    exact (map_add φ.hom.hom z z').trans
      ((congrArg₂ (· + ·) hz hz').trans (map_add ψ.hom.hom z z').symm)

/-- Two morphisms out of `M ⊗ X'`, where `X'` is a tensor product `X ⊗ Y` of `S`-modules,
agree when they agree on pure tensors. -/
theorem actObj_hom_ext_tensor {M : FGModuleCat.{w} A} {X Y : FGModuleCat.{w} S}
    {N : FGModuleCat.{w} A} {φ ψ : actObj S M (X ⊗ Y) ⟶ N}
    (h : ∀ (m : M) (x : X) (y : Y),
      φ.hom.hom (actObj.tmul S (X := X ⊗ Y) m (x ⊗ₜ[S] y)) =
        ψ.hom.hom (actObj.tmul S (X := X ⊗ Y) m (x ⊗ₜ[S] y))) : φ = ψ := by
  refine actObj_hom_ext S fun m z => ?_
  obtain ⟨z', rfl⟩ : ∃ z' : X ⊗[S] Y, z' = z := ⟨z, rfl⟩
  induction z' using TensorProduct.induction_on with
  | zero =>
    have h0 : actObj.tmul S (X := X ⊗ Y) m (0 : X ⊗[S] Y) = 0 := TensorProduct.tmul_zero _ m
    exact (congrArg φ.hom.hom h0).trans ((map_zero φ.hom.hom).trans
      ((map_zero ψ.hom.hom).symm.trans (congrArg ψ.hom.hom h0).symm))
  | tmul x y => exact h m x y
  | add z z' hz hz' =>
    have ha : actObj.tmul S (X := X ⊗ Y) m (z + z') =
        actObj.tmul S (X := X ⊗ Y) m z + actObj.tmul S (X := X ⊗ Y) m z' :=
      TensorProduct.tmul_add m z z'
    exact (congrArg φ.hom.hom ha).trans ((map_add φ.hom.hom _ _).trans
      ((congrArg₂ (· + ·) hz hz').trans
        ((map_add ψ.hom.hom _ _).symm.trans (congrArg ψ.hom.hom ha).symm)))

/-- Two morphisms out of `M ⊗ ((X₁ ⊗ X₂) ⊗ X₃)` agree when they agree on pure tensors. -/
theorem actObj_hom_ext_tensor₃ {M : FGModuleCat.{w} A} {X₁ X₂ X₃ : FGModuleCat.{w} S}
    {N : FGModuleCat.{w} A} {φ ψ : actObj S M ((X₁ ⊗ X₂) ⊗ X₃) ⟶ N}
    (h : ∀ (m : M) (x₁ : X₁) (x₂ : X₂) (x₃ : X₃),
      φ.hom.hom (actObj.tmul S (X := (X₁ ⊗ X₂) ⊗ X₃) m ((x₁ ⊗ₜ[S] x₂) ⊗ₜ[S] x₃)) =
        ψ.hom.hom (actObj.tmul S (X := (X₁ ⊗ X₂) ⊗ X₃) m ((x₁ ⊗ₜ[S] x₂) ⊗ₜ[S] x₃))) :
    φ = ψ := by
  refine actObj_hom_ext_tensor S fun m z x₃ => ?_
  obtain ⟨z', rfl⟩ : ∃ z' : X₁ ⊗[S] X₂, z' = z := ⟨z, rfl⟩
  induction z' using TensorProduct.induction_on with
  | zero =>
    have h0 : actObj.tmul S (X := (X₁ ⊗ X₂) ⊗ X₃) m ((0 : X₁ ⊗[S] X₂) ⊗ₜ[S] x₃) = 0 := by
      change m ⊗ₜ[S] ((0 : X₁ ⊗[S] X₂) ⊗ₜ[S] x₃) = 0
      rw [TensorProduct.zero_tmul, TensorProduct.tmul_zero]
    exact (congrArg φ.hom.hom h0).trans ((map_zero φ.hom.hom).trans
      ((map_zero ψ.hom.hom).symm.trans (congrArg ψ.hom.hom h0).symm))
  | tmul x₁ x₂ => exact h m x₁ x₂ x₃
  | add z z' hz hz' =>
    have ha : actObj.tmul S (X := (X₁ ⊗ X₂) ⊗ X₃) m ((z + z') ⊗ₜ[S] x₃) =
        actObj.tmul S (X := (X₁ ⊗ X₂) ⊗ X₃) m (z ⊗ₜ[S] x₃) +
          actObj.tmul S (X := (X₁ ⊗ X₂) ⊗ X₃) m (z' ⊗ₜ[S] x₃) := by
      change m ⊗ₜ[S] ((z + z') ⊗ₜ[S] x₃) = m ⊗ₜ[S] (z ⊗ₜ[S] x₃) + m ⊗ₜ[S] (z' ⊗ₜ[S] x₃)
      rw [TensorProduct.add_tmul, TensorProduct.tmul_add]
    exact (congrArg φ.hom.hom ha).trans ((map_add φ.hom.hom _ _).trans
      ((congrArg₂ (· + ·) hz hz').trans
        ((map_add ψ.hom.hom _ _).symm.trans (congrArg ψ.hom.hom ha).symm)))

/-- The tensor product of a morphism of `A`-modules and a morphism of `S`-modules. -/
noncomputable def actHom {M M' : FGModuleCat.{w} A} {X X' : FGModuleCat.{w} S} (f : M ⟶ M')
    (g : X ⟶ X') : actObj S M X ⟶ actObj S M' X' :=
  haveI := finite_tensor S M X
  haveI := finite_tensor S M' X'
  FGModuleCat.ofHom (TensorProduct.AlgebraTensorModule.map f.hom.hom g.hom.hom)

/-- The tensor product of two morphisms on a pure tensor. -/
theorem actHom_tmul {M M' : FGModuleCat.{w} A} {X X' : FGModuleCat.{w} S} (f : M ⟶ M')
    (g : X ⟶ X') (m : M) (x : X) :
    (actHom S f g).hom.hom (actObj.tmul S m x) = actObj.tmul S (f.hom.hom m) (g.hom.hom x) :=
  rfl

/-- The associativity isomorphism `M ⊗ (X ⊗ Y) ≅ (M ⊗ X) ⊗ Y` of `A`-modules. -/
noncomputable def actAssocIso (M : FGModuleCat.{w} A) (X Y : FGModuleCat.{w} S) :
    actObj S M (X ⊗ Y) ≅ actObj S (actObj S M X) Y :=
  haveI : Module.Finite A (M ⊗[S] (X ⊗[S] Y)) := finite_tensor S M (X ⊗ Y)
  haveI : Module.Finite A ((M ⊗[S] X) ⊗[S] Y) := finite_tensor S (actObj S M X) Y
  let i := LinearEquiv.toFGModuleCatIso
    (TensorProduct.AlgebraTensorModule.assoc S S A M X Y).symm
  i

/-- The associativity isomorphism on a pure tensor. -/
theorem actAssocIso_hom_tmul (M : FGModuleCat.{w} A) (X Y : FGModuleCat.{w} S) (m : M) (x : X)
    (y : Y) :
    (actAssocIso S M X Y).hom.hom.hom (actObj.tmul S (X := X ⊗ Y) m (x ⊗ₜ[S] y)) =
      actObj.tmul S (actObj.tmul S m x) y := rfl

/-- The inverse of the associativity isomorphism on a pure tensor. -/
theorem actAssocIso_inv_tmul (M : FGModuleCat.{w} A) (X Y : FGModuleCat.{w} S) (m : M) (x : X)
    (y : Y) :
    (actAssocIso S M X Y).inv.hom.hom (actObj.tmul S (actObj.tmul S m x) y) =
      actObj.tmul S (X := X ⊗ Y) m (x ⊗ₜ[S] y) := rfl

/-- The unit isomorphism `M ⊗ S ≅ M` of `A`-modules. -/
noncomputable def actUnitIso (M : FGModuleCat.{w} A) :
    actObj S M (𝟙_ (FGModuleCat.{w} S)) ≅ M :=
  haveI : Module.Finite A (M ⊗[S] S) := finite_tensor S M (𝟙_ (FGModuleCat.{w} S))
  let i := LinearEquiv.toFGModuleCatIso (TensorProduct.AlgebraTensorModule.rid S A M)
  i

/-- The unit isomorphism on a pure tensor. -/
theorem actUnitIso_hom_tmul (M : FGModuleCat.{w} A) (m : M) (c : S) :
    (actUnitIso S M).hom.hom.hom (actObj.tmul S (X := 𝟙_ (FGModuleCat.{w} S)) m c) = c • m :=
  rfl

end ActObj

section TwoRings

variable (S T : Type w) [CommRing S] [CommRing T] {A : Type w} [Ring A] [Algebra S A]
  [Algebra T A]

/-- Two morphisms out of `(M ⊗[S] X) ⊗[T] Y` agree when they agree on pure tensors. -/
theorem actObj_hom_ext₂ {M : FGModuleCat.{w} A} {X : FGModuleCat.{w} S} {Y : FGModuleCat.{w} T}
    {N : FGModuleCat.{w} A} {φ ψ : actObj T (actObj S M X) Y ⟶ N}
    (h : ∀ (m : M) (x : X) (y : Y),
      φ.hom.hom (actObj.tmul T (actObj.tmul S m x) y) =
        ψ.hom.hom (actObj.tmul T (actObj.tmul S m x) y)) : φ = ψ := by
  refine actObj_hom_ext T fun z y => ?_
  obtain ⟨z', rfl⟩ : ∃ z' : M ⊗[S] X, z' = z := ⟨z, rfl⟩
  induction z' using TensorProduct.induction_on with
  | zero =>
    have h0 : actObj.tmul T (M := actObj S M X) (0 : M ⊗[S] X) y = 0 :=
      TensorProduct.zero_tmul _ y
    exact (congrArg φ.hom.hom h0).trans ((map_zero φ.hom.hom).trans
      ((map_zero ψ.hom.hom).symm.trans (congrArg ψ.hom.hom h0).symm))
  | tmul m x => exact h m x y
  | add z z' hz hz' =>
    have ha : actObj.tmul T (M := actObj S M X) (z + z') y =
        actObj.tmul T (M := actObj S M X) z y + actObj.tmul T (M := actObj S M X) z' y :=
      TensorProduct.add_tmul z z' y
    exact (congrArg φ.hom.hom ha).trans ((map_add φ.hom.hom _ _).trans
      ((congrArg₂ (· + ·) hz hz').trans
        ((map_add ψ.hom.hom _ _).symm.trans (congrArg ψ.hom.hom ha).symm)))

/-- Two morphisms out of `(M ⊗[S] (X ⊗ X')) ⊗[T] Y` agree when they agree on pure
tensors. -/
theorem actObj_hom_ext₂_tensor {M : FGModuleCat.{w} A} {X X' : FGModuleCat.{w} S}
    {Y : FGModuleCat.{w} T} {N : FGModuleCat.{w} A}
    {φ ψ : actObj T (actObj S M (X ⊗ X')) Y ⟶ N}
    (h : ∀ (m : M) (x : X) (x' : X') (y : Y),
      φ.hom.hom (actObj.tmul T (actObj.tmul S (X := X ⊗ X') m (x ⊗ₜ[S] x')) y) =
        ψ.hom.hom (actObj.tmul T (actObj.tmul S (X := X ⊗ X') m (x ⊗ₜ[S] x')) y)) :
    φ = ψ := by
  refine actObj_hom_ext₂ S T fun m z y => ?_
  obtain ⟨z', rfl⟩ : ∃ z' : X ⊗[S] X', z' = z := ⟨z, rfl⟩
  induction z' using TensorProduct.induction_on with
  | zero =>
    have h0 : actObj.tmul T (actObj.tmul S (X := X ⊗ X') m (0 : X ⊗[S] X')) y = 0 := by
      change (m ⊗ₜ[S] (0 : X ⊗[S] X')) ⊗ₜ[T] y = 0
      rw [TensorProduct.tmul_zero, TensorProduct.zero_tmul]
    exact (congrArg φ.hom.hom h0).trans ((map_zero φ.hom.hom).trans
      ((map_zero ψ.hom.hom).symm.trans (congrArg ψ.hom.hom h0).symm))
  | tmul x x' => exact h m x x' y
  | add z z' hz hz' =>
    have ha : actObj.tmul T (actObj.tmul S (X := X ⊗ X') m (z + z')) y =
        actObj.tmul T (actObj.tmul S (X := X ⊗ X') m z) y +
          actObj.tmul T (actObj.tmul S (X := X ⊗ X') m z') y := by
      change (m ⊗ₜ[S] (z + z')) ⊗ₜ[T] y = (m ⊗ₜ[S] z) ⊗ₜ[T] y + (m ⊗ₜ[S] z') ⊗ₜ[T] y
      rw [TensorProduct.tmul_add, TensorProduct.add_tmul]
    exact (congrArg φ.hom.hom ha).trans ((map_add φ.hom.hom _ _).trans
      ((congrArg₂ (· + ·) hz hz').trans
        ((map_add ψ.hom.hom _ _).symm.trans (congrArg ψ.hom.hom ha).symm)))

/-- Two morphisms out of `(M ⊗[S] X) ⊗[T] (Y ⊗ Y')` agree when they agree on pure
tensors. -/
theorem actObj_hom_ext_tensor₂ {M : FGModuleCat.{w} A} {X : FGModuleCat.{w} S}
    {Y Y' : FGModuleCat.{w} T} {N : FGModuleCat.{w} A}
    {φ ψ : actObj T (actObj S M X) (Y ⊗ Y') ⟶ N}
    (h : ∀ (m : M) (x : X) (y : Y) (y' : Y'),
      φ.hom.hom (actObj.tmul T (X := Y ⊗ Y') (actObj.tmul S m x) (y ⊗ₜ[T] y')) =
        ψ.hom.hom (actObj.tmul T (X := Y ⊗ Y') (actObj.tmul S m x) (y ⊗ₜ[T] y'))) :
    φ = ψ := by
  refine actObj_hom_ext_tensor T fun z y y' => ?_
  obtain ⟨z', rfl⟩ : ∃ z' : M ⊗[S] X, z' = z := ⟨z, rfl⟩
  induction z' using TensorProduct.induction_on with
  | zero =>
    have h0 : actObj.tmul T (M := actObj S M X) (X := Y ⊗ Y') (0 : M ⊗[S] X) (y ⊗ₜ[T] y') = 0 :=
      TensorProduct.zero_tmul _ _
    exact (congrArg φ.hom.hom h0).trans ((map_zero φ.hom.hom).trans
      ((map_zero ψ.hom.hom).symm.trans (congrArg ψ.hom.hom h0).symm))
  | tmul m x => exact h m x y y'
  | add z z' hz hz' =>
    have ha : actObj.tmul T (M := actObj S M X) (X := Y ⊗ Y') (z + z') (y ⊗ₜ[T] y') =
        actObj.tmul T (M := actObj S M X) (X := Y ⊗ Y') z (y ⊗ₜ[T] y') +
          actObj.tmul T (M := actObj S M X) (X := Y ⊗ Y') z' (y ⊗ₜ[T] y') :=
      TensorProduct.add_tmul z z' _
    exact (congrArg φ.hom.hom ha).trans ((map_add φ.hom.hom _ _).trans
      ((congrArg₂ (· + ·) hz hz').trans
        ((map_add ψ.hom.hom _ _).symm.trans (congrArg ψ.hom.hom ha).symm)))

/-- The isomorphism `(M ⊗[S] X) ⊗[T] Y ≅ (M ⊗[T] Y) ⊗[S] X` of `A`-modules exchanging the
two factors. -/
noncomputable def actSwapIso (M : FGModuleCat.{w} A) (X : FGModuleCat.{w} S)
    (Y : FGModuleCat.{w} T) : actObj T (actObj S M X) Y ≅ actObj S (actObj T M Y) X :=
  haveI : Module.Finite A ((M ⊗[S] X) ⊗[T] Y) := finite_tensor T (actObj S M X) Y
  haveI : Module.Finite A ((M ⊗[T] Y) ⊗[S] X) := finite_tensor S (actObj T M Y) X
  let i := LinearEquiv.toFGModuleCatIso
    (TensorProduct.AlgebraTensorModule.rightComm T S A M X Y)
  i

/-- The exchange isomorphism on a pure tensor. -/
theorem actSwapIso_hom_tmul (M : FGModuleCat.{w} A) (X : FGModuleCat.{w} S)
    (Y : FGModuleCat.{w} T) (m : M) (x : X) (y : Y) :
    (actSwapIso S T M X Y).hom.hom.hom (actObj.tmul T (actObj.tmul S m x) y) =
      actObj.tmul S (actObj.tmul T m y) x := rfl

/-- The inverse of the exchange isomorphism on a pure tensor. -/
theorem actSwapIso_inv_tmul (M : FGModuleCat.{w} A) (X : FGModuleCat.{w} S)
    (Y : FGModuleCat.{w} T) (m : M) (x : X) (y : Y) :
    (actSwapIso S T M X Y).inv.hom.hom (actObj.tmul S (actObj.tmul T m y) x) =
      actObj.tmul T (actObj.tmul S m x) y := rfl

end TwoRings

section RightAction

variable (S : Type w) [CommRing S] (A : Type w) [Ring A] [Algebra S A]

/-- The finitely generated modules over a commutative ring `S` act from the right on the
finitely generated modules over an `S`-algebra `A`, by `(M, X) ↦ M ⊗[S] X`. -/
@[reducible]
noncomputable def rightAction :
    MonoidalRightAction (FGModuleCat.{w} S) (FGModuleCat.{w} A) where
  actionObj M X := actObj S M X
  actionHomRight M _ _ g := actHom S (𝟙 M) g
  actionHomLeft f X := actHom S f (𝟙 X)
  actionHom f g := actHom S f g
  actionAssocIso M X Y := actAssocIso S M X Y
  actionUnitIso M := actUnitIso S M
  actionHom_def _ _ := actObj_hom_ext S fun _ _ => rfl
  actionHomRight_id _ _ := actObj_hom_ext S fun _ _ => rfl
  id_actionHomLeft _ _ := actObj_hom_ext S fun _ _ => rfl
  actionHom_comp _ _ _ _ := actObj_hom_ext S fun _ _ => rfl
  actionAssocIso_hom_naturality _ _ _ := actObj_hom_ext_tensor S fun _ _ _ => rfl
  actionUnitIso_hom_naturality f := actObj_hom_ext S fun m c =>
    map_smul f.hom.hom (algebraMap S A c) m
  actionHomRight_whiskerRight := by
    intros
    exact actObj_hom_ext_tensor S fun _ _ _ => rfl
  whiskerRight_actionHomLeft := by
    intros
    exact actObj_hom_ext_tensor S fun _ _ _ => rfl
  actionHom_associator _ _ _ _ := actObj_hom_ext_tensor₃ S fun _ _ _ _ => rfl
  actionHom_leftUnitor _ _ := actObj_hom_ext_tensor S fun m c x =>
    (TensorProduct.smul_tmul c m x).symm
  actionHom_rightUnitor _ _ := actObj_hom_ext_tensor S fun m x c =>
    TensorProduct.tmul_smul c m x

end RightAction

section LeftAction

variable (S : Type w) [CommRing S] (A : Type w) [Ring A] [Algebra S A]

/-- The finitely generated modules over a commutative ring `S` act from the left on the
finitely generated modules over an `S`-algebra `A`. The object `X ⊙ₗ M` is again
`M ⊗[S] X`: the left action is the right action `rightAction` read through the symmetry of
the tensor product over `S`, so that its associator `M ⊗ (X ⊗ Y) ≅ (M ⊗ Y) ⊗ X` exchanges
the two factors. -/
@[reducible]
noncomputable def leftAction :
    MonoidalLeftAction (FGModuleCat.{w} S) (FGModuleCat.{w} A) where
  actionObj X M := actObj S M X
  actionHomLeft f M := actHom S (𝟙 M) f
  actionHomRight X _ _ g := actHom S g (𝟙 X)
  actionHom f g := actHom S g f
  actionAssocIso X Y M := actAssocIso S M X Y ≪≫ actSwapIso S S M X Y
  actionUnitIso M := actUnitIso S M
  actionHom_def _ _ := actObj_hom_ext S fun _ _ => rfl
  actionHomRight_id _ _ := actObj_hom_ext S fun _ _ => rfl
  id_actionHomLeft _ _ := actObj_hom_ext S fun _ _ => rfl
  actionHom_comp _ _ _ _ := actObj_hom_ext S fun _ _ => rfl
  actionAssocIso_hom_naturality _ _ _ := actObj_hom_ext_tensor S fun _ _ _ => rfl
  actionUnitIso_hom_naturality f := actObj_hom_ext S fun m c =>
    map_smul f.hom.hom (algebraMap S A c) m
  whiskerLeft_actionHomLeft := by
    intros
    exact actObj_hom_ext_tensor S fun _ _ _ => rfl
  whiskerRight_actionHomLeft := by
    intros
    exact actObj_hom_ext_tensor S fun _ _ _ => rfl
  associator_actionHom _ _ _ _ := actObj_hom_ext_tensor₃ S fun _ _ _ _ => rfl
  leftUnitor_actionHom _ _ := actObj_hom_ext_tensor S fun m c x =>
    TensorProduct.tmul_smul c m x
  rightUnitor_actionHom _ _ := actObj_hom_ext_tensor S fun m x c =>
    (TensorProduct.smul_tmul c m x).symm

end LeftAction

section Bimodule

variable (S T : Type w) [CommRing S] [CommRing T] (A : Type w) [Ring A] [Algebra S A]
  [Algebra T A]

attribute [local instance] rightAction leftAction

/-- With the left action of the modules over `S` and the right action of the modules over
`T`, the finitely generated modules over an algebra `A` over both rings form a bimodule
category: the middle associator `(M ⊗[S] X) ⊗[T] Y ≅ (M ⊗[T] Y) ⊗[S] X` exchanges the two
factors. -/
@[reducible]
noncomputable def bimoduleCategory :
    BimoduleCategory (FGModuleCat.{w} S) (FGModuleCat.{w} T) (FGModuleCat.{w} A) where
  middleAssocIso X M Y := actSwapIso S T M X Y
  middleAssocIso_hom_naturality _ _ _ := actObj_hom_ext₂ S T fun _ _ _ => rfl
  pentagon_left _ _ _ _ := actObj_hom_ext₂_tensor S T fun _ _ _ _ => rfl
  pentagon_right _ _ _ _ := actObj_hom_ext_tensor₂ S T fun _ _ _ _ => rfl
  triangle_left _ _ := actObj_hom_ext₂ S T fun m c y => TensorProduct.smul_tmul' c m y
  triangle_right _ _ := actObj_hom_ext₂ S T fun m x c => (TensorProduct.smul_tmul' c m x).symm

end Bimodule

section Bilinear

variable (k : Type w) [Field k] (S : Type w) [CommRing S] [Algebra k S] [Module.Finite k S]
  (A : Type w) [Ring A] [Algebra k A] [Module.Finite k A] [Algebra S A] [IsScalarTower k S A]

attribute [local instance] rightAction leftAction

omit [Algebra k S] [Module.Finite k S] [IsScalarTower k S A] in
/-- Tensoring over `S` with a fixed finitely generated `S`-module is an additive, `k`-linear
and right exact endofunctor of the finitely generated `A`-modules. -/
theorem isRightExactLinear_actionRight (X : FGModuleCat.{w} S) :
    IsRightExactLinear k (MonoidalRightAction.actionRight (FGModuleCat.{w} A) X) := by
  have hA : IsNoetherianRing A := IsNoetherianRing.of_finite k A
  have hadd : (MonoidalRightAction.actionRight (FGModuleCat.{w} A) X).Additive := by
    refine ⟨fun {M M' f f'} => actObj_hom_ext S fun m x => ?_⟩
    exact TensorProduct.add_tmul (f.hom.hom m) (f'.hom.hom m) x
  refine ⟨hadd, ⟨fun {M M'} f c => actObj_hom_ext S fun m x => ?_⟩, ?_⟩
  · exact (TensorProduct.smul_tmul' (algebraMap k A c) (f.hom.hom m) x).symm
  · refine FiniteModules.preservesFiniteColimits_of_exact _ fun {M M' M''} r p hex hs => ⟨?_, ?_⟩
    · exact rTensor_exact X (f := r.hom.hom.restrictScalars S)
        (g := p.hom.hom.restrictScalars S) hex hs
    · exact LinearMap.rTensor_surjective X (g := p.hom.hom.restrictScalars S) hs

/-- Tensoring a fixed finitely generated `A`-module over `S` with finitely generated
`S`-modules is an additive, `k`-linear and right exact functor. -/
theorem isRightExactLinear_actionLeft (M : FGModuleCat.{w} A) :
    IsRightExactLinear k (MonoidalRightAction.actionLeft (FGModuleCat.{w} S) M) := by
  have hA : IsNoetherianRing A := IsNoetherianRing.of_finite k A
  have hS : IsNoetherianRing S := IsNoetherianRing.of_finite k S
  have hadd : (MonoidalRightAction.actionLeft (FGModuleCat.{w} S) M).Additive := by
    refine ⟨fun {X X' g g'} => actObj_hom_ext S fun m x => ?_⟩
    exact TensorProduct.tmul_add m (g.hom.hom x) (g'.hom.hom x)
  refine ⟨hadd, ⟨fun {X X'} g c => actObj_hom_ext S fun m x => ?_⟩, ?_⟩
  · change m ⊗ₜ[S] (algebraMap k S c • g.hom.hom x) =
      algebraMap k A c • (m ⊗ₜ[S] g.hom.hom x)
    rw [← TensorProduct.smul_tmul, ← algebraMap_smul A (algebraMap k S c) m,
      ← IsScalarTower.algebraMap_apply k S A]
    rfl
  · refine FiniteModules.preservesFiniteColimits_of_exact _ fun {X X' X''} r p hex hs => ⟨?_, ?_⟩
    · exact lTensor_exact M (f := r.hom.hom) (g := p.hom.hom) hex hs
    · exact LinearMap.lTensor_surjective M (g := p.hom.hom) hs

/-- The right action of the finitely generated `S`-modules on the finitely generated modules
over an `S`-algebra `A` is right exact and `k`-linear in each variable. -/
theorem isRightExactBilinear_rightAction :
    IsRightExactBilinear k
      (MonoidalRightAction.curriedAction (FGModuleCat.{w} S) (FGModuleCat.{w} A)) :=
  ⟨isRightExactLinear_actionRight k S A, isRightExactLinear_actionLeft k S A⟩

/-- The left action of the finitely generated `S`-modules on the finitely generated modules
over an `S`-algebra `A` is right exact and `k`-linear in each variable. -/
theorem isRightExactBilinear_leftAction :
    IsRightExactBilinear k
      (MonoidalLeftAction.curriedAction (FGModuleCat.{w} S) (FGModuleCat.{w} A)) :=
  ⟨isRightExactLinear_actionRight k S A, isRightExactLinear_actionLeft k S A⟩

end Bilinear

end TensorCat.CommModules
