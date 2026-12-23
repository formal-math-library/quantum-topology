import Canon.Other.Proofs.AlgebraicGroup.Representation
import Canon.Other.Proofs.Lemmas.CharacterVariety.RepresentationAlgebra
import Mathlib.LinearAlgebra.TensorProduct.Tower

/-!
# Equivariant modules over the algebra of homomorphisms

A representation of an affine group with an action of the algebra representing homomorphisms of a
group into it, compatible with conjugation. These are quasi-coherent sheaves on the character
stack, see `Canon.Lemmas.CharacterVariety.CharacterStack.QuasiCoherent`.
-/

noncomputable section

open CategoryTheory TensorProduct WithConv

namespace Canon

universe u

variable {k : Type u} [CommRing k] {O : Type u} [CommRing O] [HopfAlgebra k O]
  {Γ : Type u} [Group Γ]

/-- An action of an algebra on a module, extended to `R`. -/
def baseChangeAction {A V : Type u} [CommRing A] [Algebra k A] [AddCommGroup V] [Module k V]
    (μ : A →ₐ[k] Module.End k V) (R : CommAlgCat.{u} k) :
    R ⊗[k] A →ₐ[R] Module.End R (R ⊗[k] V) :=
  Algebra.TensorProduct.lift (Algebra.ofId R _) ((Module.End.baseChangeHom k R V).comp μ)
    fun r _ ↦ Algebra.commutes r _

@[simp]
theorem baseChangeAction_tmul {A V : Type u} [CommRing A] [Algebra k A] [AddCommGroup V]
    [Module k V] (μ : A →ₐ[k] Module.End k V) (R : CommAlgCat.{u} k) (r : R) (a : A)
    (x : R ⊗[k] V) :
    baseChangeAction μ R (r ⊗ₜ a) x = r • (μ a).baseChange R x :=
  rfl

variable (k O Γ) in
/-- A representation with an equivariant action of the algebra of homomorphisms. -/
structure EquivariantModule where
  /-- The representation. -/
  rep : AlgebraicRep (affineGroupPoints k O)
  /-- The action of the algebra. -/
  smul : HomAlgebra k O Γ →ₐ[k] Module.End k rep.module
  /-- A point of the group carries the action of `a` into that of its conjugate. -/
  equivariant (R : CommAlgCat.{u} k) (g : (affineGroupPoints k O).obj R) (a : HomAlgebra k O Γ)
    (v : rep.module) : rep.action R g (1 ⊗ₜ smul a v) =
      baseChangeAction smul R (HomAlgebra.conjMap g a) (rep.action R g (1 ⊗ₜ v))

namespace EquivariantModule

open HomAlgebra

/-- A map of equivariant modules. -/
@[ext]
structure Hom (V W : EquivariantModule k O Γ) where
  /-- The map of representations. -/
  hom : V.rep ⟶ W.rep
  /-- It commutes with the actions of the algebra. -/
  map_smul (a : HomAlgebra k O Γ) (v : V.rep.module) :
    hom.hom (V.smul a v) = W.smul a (hom.hom v)

instance : Category (EquivariantModule k O Γ) where
  Hom := Hom
  id V := ⟨𝟙 V.rep, fun a v ↦ rfl⟩
  comp f g := ⟨f.hom ≫ g.hom, fun a v ↦ by simp [f.map_smul, g.map_smul]⟩

variable {U V W : EquivariantModule k O Γ}

@[ext]
theorem hom_ext {f g : V ⟶ W} (h : f.hom.hom = g.hom.hom) : f = g :=
  Hom.ext (AlgebraicRep.hom_ext h)

@[simp]
theorem id_hom (V : EquivariantModule k O Γ) : Hom.hom (𝟙 V) = 𝟙 V.rep := rfl

@[simp]
theorem comp_hom (f : U ⟶ V) (g : V ⟶ W) : (f ≫ g).hom = f.hom ≫ g.hom := rfl

instance : Zero (V ⟶ W) :=
  ⟨⟨0, fun a v ↦ by simp⟩⟩

instance : Add (V ⟶ W) :=
  ⟨fun f g ↦ ⟨f.hom + g.hom, fun a v ↦ by simp [f.map_smul, g.map_smul]⟩⟩

instance : SMul k (V ⟶ W) :=
  ⟨fun c f ↦ ⟨c • f.hom, fun a v ↦ by simp [f.map_smul]⟩⟩

instance : Neg (V ⟶ W) :=
  ⟨fun f ↦ ⟨-f.hom, fun a v ↦ by simp [f.map_smul]⟩⟩

@[simp] theorem zero_hom : (0 : V ⟶ W).hom = 0 := rfl

@[simp] theorem add_hom (f g : V ⟶ W) : (f + g).hom = f.hom + g.hom := rfl

@[simp] theorem neg_hom (f : V ⟶ W) : (-f).hom = -f.hom := rfl

@[simp] theorem smul_hom (c : k) (f : V ⟶ W) : (c • f).hom = c • f.hom := rfl

instance : AddCommGroup (V ⟶ W) where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc _ _ _ := Hom.ext (add_assoc _ _ _)
  zero_add _ := Hom.ext (zero_add _)
  add_zero _ := Hom.ext (add_zero _)
  neg_add_cancel _ := Hom.ext (neg_add_cancel _)
  add_comm _ _ := Hom.ext (add_comm _ _)

instance : Module k (V ⟶ W) where
  one_smul _ := Hom.ext (one_smul _ _)
  mul_smul _ _ _ := Hom.ext (mul_smul _ _ _)
  smul_zero _ := Hom.ext (smul_zero _)
  smul_add _ _ _ := Hom.ext (smul_add _ _ _)
  add_smul _ _ _ := Hom.ext (add_smul _ _ _)
  zero_smul _ := Hom.ext (zero_smul _ _)

instance : Preadditive (EquivariantModule k O Γ) where
  add_comp _ _ _ _ _ _ := Hom.ext (Preadditive.add_comp ..)
  comp_add _ _ _ _ _ _ := Hom.ext (Preadditive.comp_add ..)

instance : Linear k (EquivariantModule k O Γ) where
  smul_comp _ _ _ _ _ _ := Hom.ext (Linear.smul_comp ..)
  comp_smul _ _ _ _ _ _ := Hom.ext (Linear.comp_smul ..)

variable (k O Γ) in
/-- The underlying representation. -/
@[simps]
def forget : EquivariantModule k O Γ ⥤ AlgebraicRep (affineGroupPoints k O) where
  obj V := V.rep
  map f := f.hom

instance : (forget k O Γ).Additive where

instance : (forget k O Γ).Linear k where

instance : (forget k O Γ).Faithful where
  map_injective h := Hom.ext h

/-- An isomorphism of representations commuting with the action gives one of equivariant
modules. -/
@[simps]
def isoMk (e : V.rep ≅ W.rep)
    (h : ∀ a v, e.hom.hom (V.smul a v) = W.smul a (e.hom.hom v)) : V ≅ W where
  hom := ⟨e.hom, h⟩
  inv := ⟨e.inv, fun a w ↦ by
    have h₁ : ∀ x, e.inv.hom (e.hom.hom x) = x := fun x ↦
      LinearMap.congr_fun (congrArg AlgebraicRep.Hom.hom e.hom_inv_id) x
    have h₂ : ∀ x, e.hom.hom (e.inv.hom x) = x := fun x ↦
      LinearMap.congr_fun (congrArg AlgebraicRep.Hom.hom e.inv_hom_id) x
    conv_lhs => rw [← h₂ w, ← h, h₁]⟩
  hom_inv_id := Hom.ext e.hom_inv_id
  inv_hom_id := Hom.ext e.inv_hom_id

instance : (forget k O Γ).ReflectsIsomorphisms where
  reflects {V W} f hf := by
    have : IsIso f.hom := hf
    exact (isoMk (asIso f.hom) f.map_smul).isIso_hom

/-- The elements on which a given action is equivariant form a subalgebra, so equivariance need
only be checked on coordinates. -/
theorem equivariant_of_coord (V : AlgebraicRep (affineGroupPoints k O))
    (μ : HomAlgebra k O Γ →ₐ[k] Module.End k V.module)
    (h : ∀ (R : CommAlgCat.{u} k) (g : (affineGroupPoints k O).obj R) (γ : Γ) (o : O) (v :
        V.module),
      V.action R g (1 ⊗ₜ μ (coord γ o) v) =
        baseChangeAction μ R (conjMap g (coord γ o)) (V.action R g (1 ⊗ₜ v)))
    (R : CommAlgCat.{u} k) (g : (affineGroupPoints k O).obj R) (a : HomAlgebra k O Γ)
    (v : V.module) :
    V.action R g (1 ⊗ₜ μ a v) = baseChangeAction μ R (conjMap g a) (V.action R g (1 ⊗ₜ v)) := by
  have ha : a ∈ Algebra.adjoin k (Set.range fun x : Γ × O ↦ coord (k := k) x.1 x.2) := by
    rw [adjoin_range_coord]
    trivial
  -- Both sides are linear in the vector, which turns the identity into one of endomorphisms.
  suffices ∀ x : R ⊗[k] V.module, V.action R g ((μ a).baseChange R x) =
      baseChangeAction μ R (conjMap g a) (V.action R g x) by simpa using this (1 ⊗ₜ v)
  induction ha using Algebra.adjoin_induction with
  | mem a ha =>
    obtain ⟨⟨γ, o⟩, rfl⟩ := ha
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul r v =>
      rw [LinearMap.baseChange_tmul, ← mul_one r, ← smul_eq_mul, ← TensorProduct.smul_tmul',
        map_smul, h, ← map_smul, ← map_smul, TensorProduct.smul_tmul']
  | algebraMap c =>
    intro x
    rw [AlgHom.commutes, AlgHom.commutes, IsScalarTower.algebraMap_apply k R (R ⊗[k] _),
      AlgHom.commutes, Module.algebraMap_end_apply, algebraMap_smul]
    rw [show (algebraMap k (Module.End k V.module) c).baseChange R = c • LinearMap.id from by
      ext; simp]
    exact (V.action R g).toLinearMap.map_smul_of_tower c x
  | add a b _ _ ha hb => intro x; simp [map_add, ha, hb]
  | mul a b _ _ ha hb => intro x; simp [map_mul, LinearMap.baseChange_mul, ha, hb]

end EquivariantModule

end Canon

end
