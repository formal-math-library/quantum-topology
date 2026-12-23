/-
Super vector spaces from vector spaces with an involution.
-/
import Canon.Lemmas.TensorCat.VecG.SVecBridge

/-!
# Super vector spaces from involutions

A complex vector space of finite dimension with an involution is a super vector space, and a linear
map that commutes with the involutions is a morphism.

## Main definitions

* `TensorCat.SVec.ofInvolution V P h`: the super vector space.
* `TensorCat.SVec.homOfEven f h`, `TensorCat.SVec.isoOfEven f h`: morphisms and isomorphisms.

## Main results

* `TensorCat.SVec.braiding_hom_tmul_of_parity`: the sign of Koszul.
* `TensorCat.SVec.tensor_hom_ext`, `TensorCat.SVec.tensor_hom_ext_of_parity`: a morphism from a
  tensor product is given by its values on tensors of homogeneous vectors.
-/

open CategoryTheory MonoidalCategory
open scoped TensorProduct

noncomputable section

namespace TensorCat.SVec

/-- The action of the group with two elements by an involution. -/
def involutionAction {M : Type*} [Monoid M] (u : M) (h : u * u = 1) :
    Multiplicative (ZMod 2) →* M where
  toFun g := u ^ g.toAdd.val
  map_one' := pow_zero u
  map_mul' g g' := by
    rcases eq_one_or_eq_ofAdd_one g with rfl | rfl <;>
      rcases eq_one_or_eq_ofAdd_one g' with rfl | rfl
    · simp
    · simp
    · simp
    · exact (pow_zero u).trans (h.symm.trans (congrArg₂ (· * ·) (pow_one u) (pow_one u)).symm)

/-- The **super vector space** of a vector space of finite dimension with an involution, whose
eigenspaces for `1` and `-1` are the even and the odd part. -/
def ofInvolution (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (P : V →ₗ[ℂ] V)
    (h : ∀ x, P (P x) = x) : SVec.1 :=
  Action.mk (FGModuleCat.of ℂ V) (involutionAction (M := End (FGModuleCat.of ℂ V))
    (FGModuleCat.ofHom P) (FGModuleCat.hom_ext (LinearMap.ext h)))

theorem parity_ofInvolution {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {P : V →ₗ[ℂ] V} (h : ∀ x, P (P x) = x) (x : V) :
    (parity (ofInvolution V P h)).hom.hom.hom x = P x :=
  congrArg (fun f : End (FGModuleCat.of ℂ V) => f.hom.hom x)
    (pow_one (M := End (FGModuleCat.of ℂ V)) (FGModuleCat.ofHom P))

variable {X Y Z : SVec.1}

theorem hom_ext {f g : X ⟶ Y} (h : ∀ x, f.hom.hom.hom x = g.hom.hom.hom x) : f = g :=
  Action.Hom.ext (FGModuleCat.hom_ext (LinearMap.ext h))

/-- A morphism commutes with the parities. -/
theorem hom_parity_apply (f : X ⟶ Y) (x : X.V) :
    f.hom.hom.hom ((parity X).hom.hom.hom x) = (parity Y).hom.hom.hom (f.hom.hom.hom x) :=
  congrArg (fun k : X ⟶ Y => k.hom.hom.hom x) (parity_naturality f)

/-- A linear map that commutes with the parities is a morphism. -/
def homOfEven (f : X.V →ₗ[ℂ] Y.V)
    (h : ∀ x, f ((parity X).hom.hom.hom x) = (parity Y).hom.hom.hom (f x)) : X ⟶ Y :=
  Action.Hom.mk (FGModuleCat.ofHom f) fun g => by
    rcases eq_one_or_eq_ofAdd_one g with rfl | rfl
    · rw [map_one, map_one]
      rfl
    · exact FGModuleCat.hom_ext (LinearMap.ext h)

/-- A linear equivalence that commutes with the parities is an isomorphism. -/
@[simps]
def isoOfEven (f : X.V ≃ₗ[ℂ] Y.V)
    (h : ∀ x, f ((parity X).hom.hom.hom x) = (parity Y).hom.hom.hom (f x)) : X ≅ Y where
  hom := homOfEven f.toLinearMap h
  inv := homOfEven f.symm.toLinearMap fun y => f.symm_apply_eq.2
    ((h _).trans (congrArg (parity Y).hom.hom.hom (f.apply_symm_apply y))).symm
  hom_inv_id := hom_ext f.symm_apply_apply
  inv_hom_id := hom_ext f.apply_symm_apply

/-- A morphism from a tensor product is given by its values on pure tensors. -/
theorem tensor_hom_ext {f g : X ⊗ Y ⟶ Z}
    (h : ∀ (x : X.V) (y : Y.V), f.hom.hom.hom (x ⊗ₜ[ℂ] y) = g.hom.hom.hom (x ⊗ₜ[ℂ] y)) : f = g :=
  Action.Hom.ext (FGModuleCat.hom_ext (TensorProduct.ext' h))

/-- **The sign of Koszul**: the braiding puts `(-1)^(ab)` on vectors of degrees `a` and `b`. -/
theorem braiding_hom_tmul_of_parity {a b : ZMod 2} {x : X.V} {y : Y.V}
    (hx : (parity X).hom.hom.hom x = (-1 : ℂ) ^ a.val • x)
    (hy : (parity Y).hom.hom.hom y = (-1 : ℂ) ^ b.val • y) :
    (β_ X Y).hom.hom.hom.hom (x ⊗ₜ[ℂ] y) = (-1 : ℂ) ^ (a.val * b.val) • (y ⊗ₜ[ℂ] x) := by
  have key (s t c : ℂ) (hc : 2⁻¹ * (1 + s + t - s * t) = c) (w : Y.V ⊗[ℂ] X.V) :
      (2⁻¹ : ℂ) • (w + s • w + t • w - s • t • w) = c • w := by
    rw [← hc]
    module
  rw [braiding_hom_tmul, hx, hy, TensorProduct.tmul_smul, TensorProduct.tmul_smul]
  refine key _ _ _ ?_ _
  have ha := a.val_lt
  have hb := b.val_lt
  interval_cases a.val <;> interval_cases b.val <;> norm_num

/-- Linear maps that agree on the homogeneous vectors are equal. -/
theorem linearMap_ext_of_parity {W : Type*} [AddCommGroup W] [Module ℂ W] {f g : X.V →ₗ[ℂ] W}
    (h : ∀ (a : ZMod 2) (x : X.V), (parity X).hom.hom.hom x = (-1 : ℂ) ^ a.val • x → f x = g x) :
    f = g := by
  refine LinearMap.ext fun x => ?_
  have hP : (parity X).hom.hom.hom ((parity X).hom.hom.hom x) = x :=
    congrArg (fun k : X ⟶ X => k.hom.hom.hom x) (parity_comp_parity X)
  have h₀ := h 0 (x + (parity X).hom.hom.hom x) (by
    rw [map_add, hP, ZMod.val_zero, pow_zero, one_smul, add_comm])
  have h₁ := h 1 (x - (parity X).hom.hom.hom x) (by
    rw [map_sub, hP, ZMod.val_one, pow_one, neg_one_smul, neg_sub])
  rw [map_add, map_add] at h₀
  rw [map_sub, map_sub] at h₁
  refine smul_right_injective W (two_ne_zero' ℂ) ?_
  calc
    (2 : ℂ) • f x = f x + f ((parity X).hom.hom.hom x) + (f x - f ((parity X).hom.hom.hom x)) := by
      module
    _ = g x + g ((parity X).hom.hom.hom x) + (g x - g ((parity X).hom.hom.hom x)) := by rw [h₀, h₁]
    _ = (2 : ℂ) • g x := by module

/-- A morphism from a tensor product is given by its values on tensors of homogeneous vectors. -/
theorem tensor_hom_ext_of_parity {f g : X ⊗ Y ⟶ Z}
    (h : ∀ (a b : ZMod 2) (x : X.V) (y : Y.V),
      (parity X).hom.hom.hom x = (-1 : ℂ) ^ a.val • x →
      (parity Y).hom.hom.hom y = (-1 : ℂ) ^ b.val • y →
        f.hom.hom.hom (x ⊗ₜ[ℂ] y) = g.hom.hom.hom (x ⊗ₜ[ℂ] y)) : f = g := by
  refine Action.Hom.ext (FGModuleCat.hom_ext (TensorProduct.ext ?_))
  exact linearMap_ext_of_parity fun a x hx => linearMap_ext_of_parity fun b y hy => h a b x y hx hy

end TensorCat.SVec
