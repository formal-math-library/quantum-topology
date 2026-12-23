/-
The action of the product of two modules over a commutative algebra `S` on a module over `S`,
on which `S ⊗ S` acts through the multiplication.
-/
import Canon.Lemmas.TensorCat.CommModules.External
import Canon.Lemmas.TensorCat.CommModules.Regular
import Canon.Lemmas.TensorCat.CommModules.ZigzagAlgebra

/-!
# The action of `S ⊗ S` on the modules over `S` through the multiplication

Let `S` be a commutative finite-dimensional algebra over a field `k`. A module `M` over `S`
is a module over `S ⊗ S` through the multiplication `S ⊗ S → S`, that is, a module over the
algebra `DiagAlg k S` (`diagObj`). For modules `X` and `Y` over `S`, the module `X ⊗[k] Y`
over `S ⊗ S` acts on it by

`M ⊗[S ⊗ S] (X ⊗[k] Y) ≅ (M ⊗ X) ⊗ Y`, `m ⊗ (x ⊗ y) ↦ (m ⊗ x) ⊗ y`

(`diagActEquiv`, `diagActIso`), the tensor products on the right being over `S`. So the
bimodule category of modules over `DiagAlg k S` is the category of `S`-modules on which the
product of two copies of it acts through its tensor product: the evaluation and the
coevaluation of the self-duality of the modules over `S`.
-/

open CategoryTheory MonoidalCategory TensorProduct

universe w

namespace TensorCat.CommModules

open FiniteModules

attribute [local instance] moduleOfAlgebraModule isScalarTower_of_algebraModule
  smulCommClass_of_algebraModule

section DiagonalAction

open ModuleCat

variable (k : Type w) [Field k] {S : Type w} [CommRing S] [Algebra k S]

/-- A module over `S`, as a module over `S ⊗ S` through the multiplication: a module over
the algebra `DiagAlg k S`. -/
abbrev diagObj (M : FGModuleCat.{w} S) : FGModuleCat.{w} (DiagAlg k S) :=
  M

variable [Module.Finite k S] (M X Y : FGModuleCat.{w} S)

/-- The additive map `x ⊗ y ↦ (m ⊗ x) ⊗ y`, for fixed `m`. -/
noncomputable def diagActAux (m : M) :
    prodObj (AlgEquiv.refl : S ⊗[k] S ≃ₐ[k] S ⊗[k] S) X Y →+ actObj S (actObj S M X) Y :=
  liftAddHom₂ (fun x y => actObj.tmul S (actObj.tmul S m x) y)
    (fun x x' y => (congrArg (fun t : actObj S M X => actObj.tmul S t y)
      (TensorProduct.tmul_add m x x')).trans (TensorProduct.add_tmul _ _ _))
    (fun x y y' => TensorProduct.tmul_add _ y y')
    (fun c x y => by
      change actObj.tmul S (actObj.tmul S m (c • x)) y =
        actObj.tmul S (actObj.tmul S m x) (c • y)
      rw [← smul_actObj_tmul S k c m x, ← smul_actObj_tmul S k c (actObj.tmul S m x) y]
      rfl)

/-- The map `diagActAux` is additive in the element of `M`. -/
theorem diagActAux_add (m m' : M) :
    diagActAux k M X Y (m + m') = diagActAux k M X Y m + diagActAux k M X Y m' :=
  addMonoidHom_tensor_ext fun x y =>
    (congrArg (fun t : actObj S M X => actObj.tmul S t y) (TensorProduct.add_tmul m m' x)).trans
      (TensorProduct.add_tmul _ _ _)

/-- The biadditive map `(m, x ⊗ y) ↦ (m ⊗ x) ⊗ y`. -/
noncomputable def diagActAux₁ :
    M →+ prodObj (AlgEquiv.refl : S ⊗[k] S ≃ₐ[k] S ⊗[k] S) X Y →+ actObj S (actObj S M X) Y :=
  AddMonoidHom.mk' (fun m => diagActAux k M X Y m) (diagActAux_add k M X Y)

/-- The map `diagActAux₁` is balanced over `S ⊗ S`, which acts on `M` through the
multiplication of `S`. -/
theorem diagActAux₁_smul (r : S ⊗[k] S) (m : diagObj k M)
    (p : prodObj (AlgEquiv.refl : S ⊗[k] S ≃ₐ[k] S ⊗[k] S) X Y) :
    diagActAux₁ k M X Y (r • m) p = diagActAux₁ k M X Y m (r • p) := by
  induction r using TensorProduct.induction_on with
  | zero => rw [zero_smul, zero_smul, map_zero, map_zero]; rfl
  | add r r' hr hr' =>
    rw [add_smul, add_smul, map_add, map_add, AddMonoidHom.add_apply, hr, hr']
  | tmul a b =>
    induction p using prodObj_induction AlgEquiv.refl with
    | zero => rw [smul_zero, map_zero, map_zero]
    | add p p' hp hp' => rw [smul_add, map_add, map_add, hp, hp']
    | tmul x y =>
      obtain ⟨m', rfl⟩ : ∃ m' : M, m' = m := ⟨m, rfl⟩
      have h : (a ⊗ₜ[k] b : S ⊗[k] S) • prodObj.tmul AlgEquiv.refl x y =
          prodObj.tmul (AlgEquiv.refl : S ⊗[k] S ≃ₐ[k] S ⊗[k] S) (a • x) (b • y) :=
        map_tmul_smul_prodObj_tmul AlgEquiv.refl a b x y
      rw [h]
      change (((a * b) • m') ⊗ₜ[S] x) ⊗ₜ[S] y = (m' ⊗ₜ[S] (a • x)) ⊗ₜ[S] (b • y)
      rw [TensorProduct.tmul_smul, TensorProduct.tmul_smul, TensorProduct.smul_tmul',
        TensorProduct.smul_tmul', TensorProduct.smul_tmul', smul_smul, mul_comm]

/-- The additive map `m ⊗ (x ⊗ y) ↦ (m ⊗ x) ⊗ y`. -/
noncomputable def diagActAddHom :
    actObj (S ⊗[k] S) (diagObj k M) (prodObj (AlgEquiv.refl : S ⊗[k] S ≃ₐ[k] S ⊗[k] S) X Y) →+
      actObj S (actObj S M X) Y :=
  liftAddHom₂ (fun m p => diagActAux₁ k M X Y m p)
    (fun m m' p => by rw [map_add]; rfl) (fun m p p' => map_add _ p p')
    (diagActAux₁_smul k M X Y)

/-- The additive map `m ⊗ x ↦ m ⊗ (x ⊗ y)`, for fixed `y`. -/
noncomputable def diagActInvAux (y : Y) :
    actObj S M X →+ actObj (S ⊗[k] S) (diagObj k M)
      (prodObj (AlgEquiv.refl : S ⊗[k] S ≃ₐ[k] S ⊗[k] S) X Y) :=
  liftAddHom₂ (fun m x => actObj.tmul (S ⊗[k] S) (M := diagObj k M) m
      (prodObj.tmul AlgEquiv.refl x y))
    (fun m m' x => TensorProduct.add_tmul _ _ _)
    (fun m x x' => (congrArg (fun t : prodObj (AlgEquiv.refl : S ⊗[k] S ≃ₐ[k] S ⊗[k] S) X Y =>
      actObj.tmul (S ⊗[k] S) (M := diagObj k M) m t) (TensorProduct.add_tmul x x' y)).trans
        (TensorProduct.tmul_add _ _ _))
    (fun s m x => by
      have h1 : (s • m : M) = (s ⊗ₜ[k] (1 : S) : S ⊗[k] S) • (show diagObj k M from m) := by
        change s • m = (s * 1) • m
        rw [mul_one]
      have h2 : prodObj.tmul (AlgEquiv.refl : S ⊗[k] S ≃ₐ[k] S ⊗[k] S) (s • x) y =
          (s ⊗ₜ[k] (1 : S) : S ⊗[k] S) • prodObj.tmul AlgEquiv.refl x y := by
        refine Eq.trans ?_ (map_tmul_smul_prodObj_tmul AlgEquiv.refl s 1 x y).symm
        rw [one_smul]
      change actObj.tmul (S ⊗[k] S) (M := diagObj k M) (s • m) (prodObj.tmul AlgEquiv.refl x y) =
        actObj.tmul (S ⊗[k] S) (M := diagObj k M) m (prodObj.tmul AlgEquiv.refl (s • x) y)
      rw [h1, h2]
      exact TensorProduct.smul_tmul _ _ _)

/-- The map `diagActInvAux` is additive in the element of `Y`. -/
theorem diagActInvAux_add (y y' : Y) :
    diagActInvAux k M X Y (y + y') = diagActInvAux k M X Y y + diagActInvAux k M X Y y' :=
  addMonoidHom_tensor_ext fun m x =>
    (congrArg (fun t : prodObj (AlgEquiv.refl : S ⊗[k] S ≃ₐ[k] S ⊗[k] S) X Y =>
      actObj.tmul (S ⊗[k] S) (M := diagObj k M) m t) (TensorProduct.tmul_add x y y')).trans
        (TensorProduct.tmul_add _ _ _)

/-- The biadditive map `(y, m ⊗ x) ↦ m ⊗ (x ⊗ y)`. -/
noncomputable def diagActInvAux₁ :
    Y →+ actObj S M X →+ actObj (S ⊗[k] S) (diagObj k M)
      (prodObj (AlgEquiv.refl : S ⊗[k] S ≃ₐ[k] S ⊗[k] S) X Y) :=
  AddMonoidHom.mk' (fun y => diagActInvAux k M X Y y) (diagActInvAux_add k M X Y)

/-- The map `diagActInvAux₁` is balanced over `S`. -/
theorem diagActInvAux₁_smul (s : S) (u : actObj S M X) (y : Y) :
    diagActInvAux₁ k M X Y y (s • u) = diagActInvAux₁ k M X Y (s • y) u := by
  induction u using actObj_induction S with
  | zero => rw [smul_zero, map_zero, map_zero]
  | add u u' hu hu' => rw [smul_add, map_add, map_add, hu, hu']
  | tmul m x =>
    have h1 : (s • m : M) = ((1 : S) ⊗ₜ[k] s : S ⊗[k] S) • (show diagObj k M from m) := by
      change s • m = (1 * s) • m
      rw [one_mul]
    have h2 : prodObj.tmul (AlgEquiv.refl : S ⊗[k] S ≃ₐ[k] S ⊗[k] S) x (s • y) =
        ((1 : S) ⊗ₜ[k] s : S ⊗[k] S) • prodObj.tmul AlgEquiv.refl x y := by
      refine Eq.trans ?_ (map_tmul_smul_prodObj_tmul AlgEquiv.refl 1 s x y).symm
      rw [one_smul]
    change actObj.tmul (S ⊗[k] S) (M := diagObj k M) (s • m) (prodObj.tmul AlgEquiv.refl x y) =
      actObj.tmul (S ⊗[k] S) (M := diagObj k M) m (prodObj.tmul AlgEquiv.refl x (s • y))
    rw [h1, h2]
    exact TensorProduct.smul_tmul _ _ _

/-- The additive map `(m ⊗ x) ⊗ y ↦ m ⊗ (x ⊗ y)`. -/
noncomputable def diagActInvAddHom :
    actObj S (actObj S M X) Y →+ actObj (S ⊗[k] S) (diagObj k M)
      (prodObj (AlgEquiv.refl : S ⊗[k] S ≃ₐ[k] S ⊗[k] S) X Y) :=
  liftAddHom₂ (fun u y => diagActInvAux₁ k M X Y y u)
    (fun u u' y => map_add _ u u') (fun u y y' => by rw [map_add]; rfl)
    (fun s u y => diagActInvAux₁_smul k M X Y s u y)

/-- The sums of the pure tensors `m ⊗ (x ⊗ y)` exhaust `M ⊗[S ⊗ S] (X ⊗[k] Y)`. -/
theorem closure_diagAct_tmul :
    AddSubmonoid.closure (Set.image2 (fun (m : diagObj k M)
        (p : prodObj (AlgEquiv.refl : S ⊗[k] S ≃ₐ[k] S ⊗[k] S) X Y) =>
          actObj.tmul (S ⊗[k] S) m p) Set.univ
        (Set.image2 (fun x y => prodObj.tmul AlgEquiv.refl x y)
          (Set.univ : Set X) (Set.univ : Set Y))) = ⊤ :=
  closure_image2_tmul (S ⊗[k] S) AddSubmonoid.closure_univ
    (closure_prodObj_tmul AlgEquiv.refl X Y)

/-- The sums of the pure tensors `(m ⊗ x) ⊗ y` exhaust `(M ⊗[S] X) ⊗[S] Y`. -/
theorem closure_actObj_actObj_tmul :
    AddSubmonoid.closure (Set.image2 (fun (u : actObj S M X) (y : Y) => actObj.tmul S u y)
        (Set.image2 (fun m x => actObj.tmul S m x) (Set.univ : Set M) (Set.univ : Set X))
        Set.univ) = ⊤ :=
  closure_image2_tmul S (closure_actObj_tmul S M X) AddSubmonoid.closure_univ

/-- The map `m ⊗ (x ⊗ y) ↦ (m ⊗ x) ⊗ y` commutes with the scalars of `S`. -/
theorem diagActAddHom_smul (s : DiagAlg k S)
    (z : actObj (S ⊗[k] S) (diagObj k M)
      (prodObj (AlgEquiv.refl : S ⊗[k] S ≃ₐ[k] S ⊗[k] S) X Y)) :
    diagActAddHom k M X Y (s • z) = (show S from s) • diagActAddHom k M X Y z := by
  have h : (diagActAddHom k M X Y).comp (DistribSMul.toAddMonoidHom _ s) =
      (DistribSMul.toAddMonoidHom _ (show S from s)).comp (diagActAddHom k M X Y) := by
    refine AddMonoidHom.eq_of_eqOn_denseM (closure_diagAct_tmul k M X Y) ?_
    rintro _ ⟨m, -, _, ⟨x, -, y, -, rfl⟩, rfl⟩
    rfl
  exact DFunLike.congr_fun h z

/-- The linear equivalence `M ⊗[S ⊗ S] (X ⊗[k] Y) ≃ (M ⊗[S] X) ⊗[S] Y`,
`m ⊗ (x ⊗ y) ↦ (m ⊗ x) ⊗ y`, for modules `M`, `X` and `Y` over `S`, the algebra `S ⊗ S` acting
on `M` through the multiplication of `S`. -/
noncomputable def diagActEquiv :
    actObj (S ⊗[k] S) (diagObj k M) (prodObj (AlgEquiv.refl : S ⊗[k] S ≃ₐ[k] S ⊗[k] S) X Y)
      ≃ₗ[DiagAlg k S] diagObj k (actObj S (actObj S M X) Y) :=
  { toFun := diagActAddHom k M X Y
    map_add' := map_add _
    map_smul' := diagActAddHom_smul k M X Y
    invFun := diagActInvAddHom k M X Y
    left_inv := fun z => by
      have h : (diagActInvAddHom k M X Y).comp (diagActAddHom k M X Y) = AddMonoidHom.id _ := by
        refine AddMonoidHom.eq_of_eqOn_denseM (closure_diagAct_tmul k M X Y) ?_
        rintro _ ⟨m, -, _, ⟨x, -, y, -, rfl⟩, rfl⟩
        rfl
      exact DFunLike.congr_fun h z
    right_inv := fun z => by
      have h : (diagActAddHom k M X Y).comp (diagActInvAddHom k M X Y) = AddMonoidHom.id _ := by
        refine AddMonoidHom.eq_of_eqOn_denseM (closure_actObj_actObj_tmul M X Y) ?_
        rintro _ ⟨_, ⟨m, -, x, -, rfl⟩, y, -, rfl⟩
        rfl
      exact DFunLike.congr_fun h z }

/-- The isomorphism `M ⊗[S ⊗ S] (X ⊗[k] Y) ≅ (M ⊗ X) ⊗ Y` of modules over `S`: the product
of the `S`-modules `X` and `Y`, a module over `S ⊗ S`, acts on a module `M` over `S`, on which
`S ⊗ S` acts through the multiplication, as the tensor product with `X` and with `Y`. -/
noncomputable def diagActIso :
    actObj (S ⊗[k] S) (diagObj k M) (prodObj (AlgEquiv.refl : S ⊗[k] S ≃ₐ[k] S ⊗[k] S) X Y) ≅
      diagObj k ((M ⊗ X) ⊗ Y) :=
  isoOfLinearEquiv (X := actObj (S ⊗[k] S) (diagObj k M) (prodObj AlgEquiv.refl X Y))
    (Y := diagObj k ((M ⊗ X) ⊗ Y)) (diagActEquiv k M X Y)

/-- The isomorphism `diagActIso` on a pure tensor. -/
theorem diagActIso_hom_tmul (m : M) (x : X) (y : Y) :
    (diagActIso k M X Y).hom.hom.hom
        (actObj.tmul (S ⊗[k] S) (M := diagObj k M) m (prodObj.tmul AlgEquiv.refl x y)) =
      (m ⊗ₜ[S] x) ⊗ₜ[S] y :=
  rfl

/-- The inverse of the isomorphism `diagActIso` on a pure tensor. -/
theorem diagActIso_inv_tmul (m : M) (x : X) (y : Y) :
    (diagActIso k M X Y).inv.hom.hom ((m ⊗ₜ[S] x) ⊗ₜ[S] y) =
      actObj.tmul (S ⊗[k] S) (M := diagObj k M) m (prodObj.tmul AlgEquiv.refl x y) :=
  rfl

end DiagonalAction

end TensorCat.CommModules
