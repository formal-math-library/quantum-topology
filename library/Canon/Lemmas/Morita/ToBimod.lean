/-
Algebras, bimodules and Morita contexts as monoid objects, bimodule objects and Morita contexts
in the monoidal category of modules.
-/
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Canon.CategoryTheory.Bicategory.Morita
import Canon.Morita.Context

/-!
# From the Morita bicategory to bimodule objects of `k`-modules

Let `k` be a commutative ring. Mathlib has the bicategory of monoid objects and bimodule objects
of a monoidal category (`Bimod.monBicategory`), whose composition is a coequalizer, and
`CategoryTheory.MoritaContext` is the notion of a Morita context between two monoid objects in
that bicategory. This file compares the Morita bicategory `Morita.Alg2 k` with it, for the
monoidal category of `k`-modules.

* `Morita.Alg2.toMon A`: the monoid object of a `k`-algebra `A`.
* `Morita.BimoduleCat.toBimod M`: the bimodule object of a bimodule `M`, with the morphisms
  `Morita.BimoduleCat.toBimodHom f`; every morphism between two such bimodule objects is of
  this form (`Morita.BimoduleCat.ofBimodHom`).
* `Morita.bimodπ P Q`: the quotient map onto the tensor product of two bimodule objects, with
  the values of whiskerings, associators and unitors of `Bimod.monBicategory` on the classes of
  pure tensors.
* `Morita.BimoduleCat.tensorIso M N`: the tensor product of the bimodule objects of `M` and `N`
  is the bimodule object of `M ⊗_B N`; `Morita.BimoduleCat.regularIso A` is the same for the
  identity 1-cells.
* `Morita.Context.toMoritaContext c`: the Morita context between the monoid objects of `A` and
  `B` given by a Morita context `c` between `A` and `B`.
* `Morita.Context.homEquiv c c'`: the morphisms from `c` to `c'` are the morphisms between their
  Morita contexts of monoid objects.
-/

universe u

open CategoryTheory Limits MulOpposite
open scoped TensorProduct

namespace Morita

variable {k : Type u} [CommRing k]

/-- The monoid object of `k`-modules of a `k`-algebra. -/
noncomputable abbrev Alg2.toMon (A : Alg2.{u} k) : Mon (ModuleCat.{u} k) :=
  ModuleCat.MonModuleEquivalenceAlgebra.inverse.obj (AlgCat.of k A.carrier)

section Bimod

open MonoidalCategory

variable {R S T U : Mon (ModuleCat.{u} k)}

/-- The quotient map `P ⊗ Q → P ⊗_S Q` onto the tensor product of two bimodule objects of
`k`-modules. -/
noncomputable def bimodπ (P : Bimod R S) (Q : Bimod S T) :
    (P.X ⊗ Q.X : ModuleCat.{u} k) ⟶ (P.tensorBimod Q).X :=
  coequalizer.π _ _

/-- The quotient map onto the tensor product of two bimodule objects is balanced. -/
theorem bimodπ_actRight (P : Bimod R S) (Q : Bimod S T) (p : P.X) (s : S.X) (q : Q.X) :
    bimodπ P Q (P.actRight (p ⊗ₜ[k] s) ⊗ₜ[k] q) = bimodπ P Q (p ⊗ₜ[k] Q.actLeft (s ⊗ₜ[k] q)) :=
  congrArg (fun φ : ((P.X ⊗ S.X) ⊗ Q.X : ModuleCat.{u} k) ⟶ (P.tensorBimod Q).X =>
      φ.hom ((p ⊗ₜ[k] s) ⊗ₜ[k] q))
    (coequalizer.condition (P.actRight ▷ Q.X) ((α_ P.X S.X Q.X).hom ≫ P.X ◁ Q.actLeft))

/-- Two morphisms out of the tensor product of two bimodule objects that agree on the classes
of the pure tensors are equal. -/
theorem bimodπ_ext (P : Bimod R S) (Q : Bimod S T) {Z : ModuleCat.{u} k}
    {f g : (P.tensorBimod Q).X ⟶ Z}
    (h : ∀ (p : P.X) (q : Q.X), f (bimodπ P Q (p ⊗ₜ[k] q)) = g (bimodπ P Q (p ⊗ₜ[k] q))) :
    f = g :=
  coequalizer.hom_ext (ModuleCat.MonoidalCategory.tensor_ext h)

/-- The quotient map onto the tensor product of two bimodule objects, followed by a right
whiskering. -/
theorem bimodπ_whiskerRight {P P' : Bimod R S} (f : P ⟶ P') (Q : Bimod S T) :
    bimodπ P Q ≫ (Bimod.whiskerRight f Q).hom = (f.hom ▷ Q.X) ≫ bimodπ P' Q :=
  ι_colimMap _ WalkingParallelPair.one

/-- The quotient map onto the tensor product of two bimodule objects, followed by a left
whiskering. -/
theorem bimodπ_whiskerLeft (P : Bimod R S) {Q Q' : Bimod S T} (f : Q ⟶ Q') :
    bimodπ P Q ≫ (Bimod.whiskerLeft P f).hom = (P.X ◁ f.hom) ≫ bimodπ P Q' :=
  ι_colimMap _ WalkingParallelPair.one

/-- A right whiskering on the class of a pure tensor. -/
theorem whiskerRight_hom_bimodπ {P P' : Bimod R S} (f : P ⟶ P') (Q : Bimod S T) (p : P.X)
    (q : Q.X) :
    (Bimod.whiskerRight f Q).hom (bimodπ P Q (p ⊗ₜ[k] q)) = bimodπ P' Q (f.hom p ⊗ₜ[k] q) :=
  congrArg (fun φ : (P.X ⊗ Q.X : ModuleCat.{u} k) ⟶ (P'.tensorBimod Q).X => φ.hom (p ⊗ₜ[k] q))
    (bimodπ_whiskerRight f Q)

/-- A left whiskering on the class of a pure tensor. -/
theorem whiskerLeft_hom_bimodπ (P : Bimod R S) {Q Q' : Bimod S T} (f : Q ⟶ Q') (p : P.X)
    (q : Q.X) :
    (Bimod.whiskerLeft P f).hom (bimodπ P Q (p ⊗ₜ[k] q)) = bimodπ P Q' (p ⊗ₜ[k] f.hom q) :=
  congrArg (fun φ : (P.X ⊗ Q.X : ModuleCat.{u} k) ⟶ (P.tensorBimod Q').X => φ.hom (p ⊗ₜ[k] q))
    (bimodπ_whiskerLeft P f)

/-- The associator on the class of a pure tensor of a class of a pure tensor. -/
theorem associatorBimod_hom_bimodπ (P : Bimod R S) (Q : Bimod S T) (L : Bimod T U) (p : P.X)
    (q : Q.X) (l : L.X) :
    (Bimod.associatorBimod P Q L).hom.hom
        (bimodπ (P.tensorBimod Q) L (bimodπ P Q (p ⊗ₜ[k] q) ⊗ₜ[k] l)) =
      bimodπ P (Q.tensorBimod L) (p ⊗ₜ[k] bimodπ Q L (q ⊗ₜ[k] l)) := by
  have h : (bimodπ P Q ▷ L.X) ≫ bimodπ (P.tensorBimod Q) L ≫
      (Bimod.associatorBimod P Q L).hom.hom =
      (α_ P.X Q.X L.X).hom ≫ (P.X ◁ bimodπ Q L) ≫ bimodπ P (Q.tensorBimod L) := by
    have h₁ : bimodπ (P.tensorBimod Q) L ≫ (Bimod.associatorBimod P Q L).hom.hom =
        Bimod.AssociatorBimod.homAux P Q L :=
      coequalizer.π_desc _ _
    rw [h₁]
    exact π_tensor_id_preserves_coequalizer_inv_desc _ _ _ _
  exact congrArg (fun φ : ((P.X ⊗ Q.X) ⊗ L.X : ModuleCat.{u} k) ⟶
    (P.tensorBimod (Q.tensorBimod L)).X => φ.hom ((p ⊗ₜ[k] q) ⊗ₜ[k] l)) h

/-- The inverse of the associator on the class of a pure tensor with a class of a pure
tensor. -/
theorem associatorBimod_inv_bimodπ (P : Bimod R S) (Q : Bimod S T) (L : Bimod T U) (p : P.X)
    (q : Q.X) (l : L.X) :
    (Bimod.associatorBimod P Q L).inv.hom
        (bimodπ P (Q.tensorBimod L) (p ⊗ₜ[k] bimodπ Q L (q ⊗ₜ[k] l))) =
      bimodπ (P.tensorBimod Q) L (bimodπ P Q (p ⊗ₜ[k] q) ⊗ₜ[k] l) :=
  (congrArg (Bimod.associatorBimod P Q L).inv.hom
    (associatorBimod_hom_bimodπ P Q L p q l)).symm.trans
    (congrArg (fun φ : ((P.tensorBimod Q).tensorBimod L).X ⟶ ((P.tensorBimod Q).tensorBimod L).X =>
        φ.hom (bimodπ (P.tensorBimod Q) L (bimodπ P Q (p ⊗ₜ[k] q) ⊗ₜ[k] l)))
      (congrArg Bimod.Hom.hom (Bimod.associatorBimod P Q L).hom_inv_id))

/-- The left unitor on the class of a pure tensor. -/
theorem leftUnitorBimod_hom_bimodπ (P : Bimod R S) (r : R.X) (p : P.X) :
    (Bimod.leftUnitorBimod P).hom.hom (bimodπ (Bimod.regular R) P (r ⊗ₜ[k] p)) =
      P.actLeft (r ⊗ₜ[k] p) :=
  congrArg (fun φ : (R.X ⊗ P.X : ModuleCat.{u} k) ⟶ P.X => φ.hom (r ⊗ₜ[k] p))
    (coequalizer.π_desc P.actLeft _)

/-- The right unitor on the class of a pure tensor. -/
theorem rightUnitorBimod_hom_bimodπ (P : Bimod R S) (p : P.X) (s : S.X) :
    (Bimod.rightUnitorBimod P).hom.hom (bimodπ P (Bimod.regular S) (p ⊗ₜ[k] s)) =
      P.actRight (p ⊗ₜ[k] s) :=
  congrArg (fun φ : (P.X ⊗ S.X : ModuleCat.{u} k) ⟶ P.X => φ.hom (p ⊗ₜ[k] s))
    (coequalizer.π_desc P.actRight _)

/-- The left action on the tensor product of two bimodule objects. -/
theorem tensorBimod_actLeft_bimodπ (P : Bimod R S) (Q : Bimod S T) (r : R.X) (p : P.X) (q : Q.X) :
    (P.tensorBimod Q).actLeft (r ⊗ₜ[k] bimodπ P Q (p ⊗ₜ[k] q)) =
      bimodπ P Q (P.actLeft (r ⊗ₜ[k] p) ⊗ₜ[k] q) :=
  congrArg (fun φ : (R.X ⊗ (P.X ⊗ Q.X) : ModuleCat.{u} k) ⟶ (P.tensorBimod Q).X =>
      φ.hom (r ⊗ₜ[k] (p ⊗ₜ[k] q)))
    (Bimod.TensorBimod.whiskerLeft_π_actLeft P Q)

/-- The right action on the tensor product of two bimodule objects. -/
theorem tensorBimod_actRight_bimodπ (P : Bimod R S) (Q : Bimod S T) (p : P.X) (q : Q.X) (t : T.X) :
    (P.tensorBimod Q).actRight (bimodπ P Q (p ⊗ₜ[k] q) ⊗ₜ[k] t) =
      bimodπ P Q (p ⊗ₜ[k] Q.actRight (q ⊗ₜ[k] t)) :=
  congrArg (fun φ : ((P.X ⊗ Q.X) ⊗ T.X : ModuleCat.{u} k) ⟶ (P.tensorBimod Q).X =>
      φ.hom ((p ⊗ₜ[k] q) ⊗ₜ[k] t))
    (Bimod.TensorBimod.π_tensor_id_actRight P Q)

/-- Two morphisms out of `V ⊗ (P ⊗_S Q)` that agree on the pure tensors are equal. -/
theorem whiskerLeft_bimodπ_ext (P : Bimod R S) (Q : Bimod S T) (V : ModuleCat.{u} k)
    {Z : ModuleCat.{u} k} {f g : (V ⊗ (P.tensorBimod Q).X : ModuleCat.{u} k) ⟶ Z}
    (h : ∀ (v : V) (p : P.X) (q : Q.X),
      f (v ⊗ₜ[k] bimodπ P Q (p ⊗ₜ[k] q)) = g (v ⊗ₜ[k] bimodπ P Q (p ⊗ₜ[k] q))) : f = g :=
  (cancel_epi ((tensorLeft V).map (coequalizer.π _ _))).1
    (ModuleCat.MonoidalCategory.tensor_ext₃ h)

/-- Two morphisms out of `(P ⊗_S Q) ⊗ V` that agree on the pure tensors are equal. -/
theorem whiskerRight_bimodπ_ext (P : Bimod R S) (Q : Bimod S T) (V : ModuleCat.{u} k)
    {Z : ModuleCat.{u} k} {f g : ((P.tensorBimod Q).X ⊗ V : ModuleCat.{u} k) ⟶ Z}
    (h : ∀ (p : P.X) (q : Q.X) (v : V),
      f (bimodπ P Q (p ⊗ₜ[k] q) ⊗ₜ[k] v) = g (bimodπ P Q (p ⊗ₜ[k] q) ⊗ₜ[k] v)) : f = g :=
  (cancel_epi ((tensorRight V).map (coequalizer.π _ _))).1
    (ModuleCat.MonoidalCategory.tensor_ext₃' h)

end Bimod

namespace BimoduleCat

open MonoidalCategory

variable {A B : Alg2.{u} k}

/-- The left action of a bimodule, as a linear map `A ⊗ M → M`. -/
def actLeft (M : BimoduleCat k A.carrier B.carrier) : A.carrier ⊗[k] M.carrier →ₗ[k] M.carrier :=
  TensorProduct.lift M.str.lsmul.toLinearMap

/-- The right action of a bimodule, as a linear map `M ⊗ B → M`. -/
def actRight (M : BimoduleCat k A.carrier B.carrier) : M.carrier ⊗[k] B.carrier →ₗ[k] M.carrier :=
  TensorProduct.lift
    (LinearMap.flip (M.str.rsmul.toLinearMap ∘ₗ (opLinearEquiv k).toLinearMap))

/-- The bimodule object of `k`-modules of a bimodule. -/
noncomputable def toBimod (M : BimoduleCat k A.carrier B.carrier) : Bimod A.toMon B.toMon where
  X := ModuleCat.of k M.carrier
  actLeft := ModuleCat.ofHom (actLeft M)
  actRight := ModuleCat.ofHom (actRight M)
  one_actLeft := by
    refine ModuleCat.MonoidalCategory.tensor_ext fun (r : k) (m : M.carrier) => ?_
    show M.str.lsmul (algebraMap k A.carrier r) m = r • m
    rw [AlgHom.commutes, Module.algebraMap_end_apply]
  left_assoc := by
    refine ModuleCat.MonoidalCategory.tensor_ext₃' fun (a b : A.carrier) (m : M.carrier) => ?_
    show M.str.lsmul (a * b) m = M.str.lsmul a (M.str.lsmul b m)
    rw [map_mul, Module.End.mul_apply]
  actRight_one := by
    refine ModuleCat.MonoidalCategory.tensor_ext fun (m : M.carrier) (r : k) => ?_
    show M.str.rsmul (algebraMap k B.carrierᵐᵒᵖ r) m = r • m
    rw [AlgHom.commutes, Module.algebraMap_end_apply]
  right_assoc := by
    refine ModuleCat.MonoidalCategory.tensor_ext₃ fun (m : M.carrier) (b b' : B.carrier) => ?_
    show M.str.rsmul (op (b * b')) m = M.str.rsmul (op b') (M.str.rsmul (op b) m)
    rw [op_mul, map_mul, Module.End.mul_apply]
  middle_assoc := by
    refine ModuleCat.MonoidalCategory.tensor_ext₃' fun (a : A.carrier) (m : M.carrier)
      (b : B.carrier) => ?_
    show M.str.rsmul (op b) (M.str.lsmul a m) = M.str.lsmul a (M.str.rsmul (op b) m)
    exact (M.str.lsmul_rsmul a (op b) m).symm

/-- The morphism of bimodule objects of a morphism of bimodules. -/
noncomputable def toBimodHom {M N : BimoduleCat k A.carrier B.carrier} (f : M ⟶ N) :
    toBimod M ⟶ toBimod N where
  hom := ModuleCat.ofHom f.toLinearMap
  left_act_hom := by
    refine ModuleCat.MonoidalCategory.tensor_ext fun (a : A.carrier) (m : M.carrier) => ?_
    exact f.map_lsmul a m
  right_act_hom := by
    refine ModuleCat.MonoidalCategory.tensor_ext fun (m : M.carrier) (b : B.carrier) => ?_
    exact f.map_rsmul (op b) m

/-- The morphism of bimodules of a morphism between the bimodule objects of two bimodules. -/
noncomputable def ofBimodHom {M N : BimoduleCat k A.carrier B.carrier}
    (g : toBimod M ⟶ toBimod N) : M ⟶ N :=
  Hom.mk' g.hom.hom
    ⟨fun a m => congrArg (fun φ : (A.toMon.X ⊗ (toBimod M).X : ModuleCat.{u} k) ⟶ (toBimod N).X =>
        φ.hom (a ⊗ₜ[k] m)) g.left_act_hom,
      fun b m => congrArg (fun φ : ((toBimod M).X ⊗ B.toMon.X : ModuleCat.{u} k) ⟶ (toBimod N).X =>
        φ.hom (m ⊗ₜ[k] b.unop)) g.right_act_hom⟩

/-- The morphism of bimodule objects of an identity is an identity. -/
theorem toBimodHom_id (M : BimoduleCat k A.carrier B.carrier) :
    toBimodHom (𝟙 M) = 𝟙 (toBimod M) :=
  rfl

/-- The morphism of bimodule objects of a composite is the composite of the morphisms of
bimodule objects. -/
theorem toBimodHom_comp {M N P : BimoduleCat k A.carrier B.carrier} (f : M ⟶ N) (g : N ⟶ P) :
    toBimodHom (f ≫ g) = toBimodHom f ≫ toBimodHom g :=
  rfl

variable {C : Alg2.{u} k}

open Bimodule

/-- The map from the tensor product of the bimodule objects of two bimodules to the bimodule
object of their relative tensor product: the class of `m ⊗ n` goes to `m ⊗ n`. -/
noncomputable def tensorToBimodHom (M : BimoduleCat k A.carrier B.carrier)
    (N : BimoduleCat k B.carrier C.carrier) :
    ((toBimod M).tensorBimod (toBimod N)).X ⟶ (toBimod (tensorObj M N)).X :=
  coequalizer.desc (ModuleCat.ofHom (TensorProduct.lift (tmul M.str N.str)))
    (ModuleCat.MonoidalCategory.tensor_ext₃' fun (m : M.carrier) (b : B.carrier)
      (n : N.carrier) => tmul_rsmul b m n)

/-- The map from the bimodule object of the relative tensor product of two bimodules to the
tensor product of their bimodule objects: `m ⊗ n` goes to the class of `m ⊗ n`. -/
noncomputable def tensorToBimodInv (M : BimoduleCat k A.carrier B.carrier)
    (N : BimoduleCat k B.carrier C.carrier) :
    (toBimod (tensorObj M N)).X ⟶ ((toBimod M).tensorBimod (toBimod N)).X :=
  ModuleCat.ofHom (Tensor.lift
    ((TensorProduct.mk k M.carrier N.carrier).compr₂ (bimodπ (toBimod M) (toBimod N)).hom)
    fun b m n => bimodπ_actRight (toBimod M) (toBimod N) m b n)

/-- The comparison map sends the class of `m ⊗ n` to `m ⊗ n`. -/
@[simp]
theorem tensorToBimodHom_bimodπ (M : BimoduleCat k A.carrier B.carrier)
    (N : BimoduleCat k B.carrier C.carrier) (m : M.carrier) (n : N.carrier) :
    tensorToBimodHom M N (bimodπ (toBimod M) (toBimod N) (m ⊗ₜ[k] n)) = tmul M.str N.str m n :=
  congrArg (fun φ : ((toBimod M).X ⊗ (toBimod N).X : ModuleCat.{u} k) ⟶
      (toBimod (tensorObj M N)).X => φ.hom (m ⊗ₜ[k] n))
    (coequalizer.π_desc (ModuleCat.ofHom (TensorProduct.lift (tmul M.str N.str))) _)

/-- The tensor product of the bimodule objects of two bimodules is the bimodule object of
their relative tensor product. -/
noncomputable def tensorIso (M : BimoduleCat k A.carrier B.carrier)
    (N : BimoduleCat k B.carrier C.carrier) :
    (toBimod M).tensorBimod (toBimod N) ≅ toBimod (tensorObj M N) :=
  Bimod.isoOfIso
    { hom := tensorToBimodHom M N
      inv := tensorToBimodInv M N
      hom_inv_id := bimodπ_ext _ _ fun m n =>
        congrArg (tensorToBimodInv M N) (tensorToBimodHom_bimodπ M N m n)
      inv_hom_id := ModuleCat.hom_ext (Tensor.ext (LinearMap.ext₂ fun m n =>
        tensorToBimodHom_bimodπ M N m n)) }
    (whiskerLeft_bimodπ_ext _ _ _ fun (a : A.carrier) (m : M.carrier) (n : N.carrier) =>
      (congrArg (tensorToBimodHom M N)
        (tensorBimod_actLeft_bimodπ (toBimod M) (toBimod N) a m n)).trans
        ((tensorToBimodHom_bimodπ M N (M.str.lsmul a m) n).trans
          (congrArg (fun z : Tensor M.str N.str => (M.str.tensor N.str).lsmul a z)
            (tensorToBimodHom_bimodπ M N m n)).symm))
    (whiskerRight_bimodπ_ext _ _ _ fun (m : M.carrier) (n : N.carrier) (c : C.carrier) =>
      (congrArg (tensorToBimodHom M N)
        (tensorBimod_actRight_bimodπ (toBimod M) (toBimod N) m n c)).trans
        ((tensorToBimodHom_bimodπ M N m (N.str.rsmul (op c) n)).trans
          (congrArg (fun z : Tensor M.str N.str => (M.str.tensor N.str).rsmul (op c) z)
            (tensorToBimodHom_bimodπ M N m n)).symm))

/-- The comparison isomorphism sends the class of `m ⊗ n` to `m ⊗ n`. -/
@[simp]
theorem tensorIso_hom_bimodπ (M : BimoduleCat k A.carrier B.carrier)
    (N : BimoduleCat k B.carrier C.carrier) (m : M.carrier) (n : N.carrier) :
    (tensorIso M N).hom.hom (bimodπ (toBimod M) (toBimod N) (m ⊗ₜ[k] n)) = tmul M.str N.str m n :=
  tensorToBimodHom_bimodπ M N m n

/-- The inverse of the comparison isomorphism sends `m ⊗ n` to the class of `m ⊗ n`. -/
@[simp]
theorem tensorIso_inv_tmul (M : BimoduleCat k A.carrier B.carrier)
    (N : BimoduleCat k B.carrier C.carrier) (m : M.carrier) (n : N.carrier) :
    (tensorIso M N).inv.hom (tmul M.str N.str m n) = bimodπ (toBimod M) (toBimod N) (m ⊗ₜ[k] n) :=
  rfl

/-- The bimodule object of the regular bimodule of an algebra is the regular bimodule object
of its monoid object. -/
noncomputable def regularIso (A : Alg2.{u} k) :
    Bimod.regular A.toMon ≅ toBimod (of (regular k A.carrier)) :=
  Bimod.isoOfIso (Iso.refl _)
    (ModuleCat.MonoidalCategory.tensor_ext fun (_ _ : A.carrier) => rfl)
    (ModuleCat.MonoidalCategory.tensor_ext fun (_ _ : A.carrier) => rfl)

/-- The isomorphism of bimodule objects of an isomorphism of bimodules. -/
noncomputable def toBimodIso {M N : BimoduleCat k A.carrier B.carrier} (e : M ≅ N) :
    toBimod M ≅ toBimod N where
  hom := toBimodHom e.hom
  inv := toBimodHom e.inv
  hom_inv_id := (toBimodHom_comp e.hom e.inv).symm.trans
    ((congrArg toBimodHom e.hom_inv_id).trans (toBimodHom_id M))
  inv_hom_id := (toBimodHom_comp e.inv e.hom).symm.trans
    ((congrArg toBimodHom e.inv_hom_id).trans (toBimodHom_id N))

/-- The comparison of the two tensor products is natural in the first bimodule. -/
theorem tensorIso_inv_whiskerRight {M M' : BimoduleCat k A.carrier B.carrier} (f : M ⟶ M')
    (N : BimoduleCat k B.carrier C.carrier) :
    (tensorIso M N).inv ≫ Bimod.whiskerRight (toBimodHom f) (toBimod N) =
      toBimodHom (whiskerRight f N) ≫ (tensorIso M' N).inv :=
  Bimod.hom_ext _ _ (ModuleCat.hom_ext (Tensor.ext (LinearMap.ext₂ fun m n =>
    whiskerRight_hom_bimodπ (toBimodHom f) (toBimod N) m n)))

/-- The comparison of the two tensor products is natural in the second bimodule. -/
theorem tensorIso_inv_whiskerLeft (M : BimoduleCat k A.carrier B.carrier)
    {N N' : BimoduleCat k B.carrier C.carrier} (g : N ⟶ N') :
    (tensorIso M N).inv ≫ Bimod.whiskerLeft (toBimod M) (toBimodHom g) =
      toBimodHom (whiskerLeft M g) ≫ (tensorIso M N').inv :=
  Bimod.hom_ext _ _ (ModuleCat.hom_ext (Tensor.ext (LinearMap.ext₂ fun m n =>
    whiskerLeft_hom_bimodπ (toBimod M) (toBimodHom g) m n)))

/-- The comparison of the two tensor products is natural in the first bimodule. -/
theorem whiskerRight_tensorIso_hom {M M' : BimoduleCat k A.carrier B.carrier} (f : M ⟶ M')
    (N : BimoduleCat k B.carrier C.carrier) :
    Bimod.whiskerRight (toBimodHom f) (toBimod N) ≫ (tensorIso M' N).hom =
      (tensorIso M N).hom ≫ toBimodHom (whiskerRight f N) := by
  rw [← Iso.inv_comp_eq, ← Category.assoc, tensorIso_inv_whiskerRight, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]

/-- The comparison of the two tensor products is natural in the second bimodule. -/
theorem whiskerLeft_tensorIso_hom (M : BimoduleCat k A.carrier B.carrier)
    {N N' : BimoduleCat k B.carrier C.carrier} (g : N ⟶ N') :
    Bimod.whiskerLeft (toBimod M) (toBimodHom g) ≫ (tensorIso M N').hom =
      (tensorIso M N).hom ≫ toBimodHom (whiskerLeft M g) := by
  rw [← Iso.inv_comp_eq, ← Category.assoc, tensorIso_inv_whiskerLeft, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]

end BimoduleCat

section Zigzag

open Bicategory

variable {𝔅 : Type*} [Bicategory 𝔅] {a b : 𝔅} {f : a ⟶ b} {g : b ⟶ a}

/-- The left zigzag of two 2-cells `η` and `ε` of a bicategory, with its associator written out. -/
theorem leftZigzag_eq (η : 𝟙 a ⟶ f ≫ g) (ε : g ≫ f ⟶ 𝟙 b) :
    leftZigzag η ε = η ▷ f ≫ (α_ f g f).hom ≫ f ◁ ε := by
  simp [leftZigzag, bicategoricalComp]

/-- The right zigzag of two 2-cells `η` and `ε` of a bicategory, with its associator written
out. -/
theorem rightZigzag_eq (η : 𝟙 a ⟶ f ≫ g) (ε : g ≫ f ⟶ 𝟙 b) :
    rightZigzag η ε = g ◁ η ≫ (α_ g f g).inv ≫ ε ▷ g := by
  simp [rightZigzag, bicategoricalComp]

end Zigzag

namespace Context

open Bicategory BimoduleCat Bimodule

variable {A B : Alg2.{u} k}

/-- The unit of a Morita context, between the bimodule objects of its two bimodules. -/
noncomputable def bimodUnit (c : Context A B) :
    Bimod.regular B.toMon ≅ (toBimod c.M).tensorBimod (toBimod c.N) :=
  regularIso B ≪≫ toBimodIso (M := of (regular k B.carrier)) (N := tensorObj c.M c.N) c.unit ≪≫
    (tensorIso c.M c.N).symm

/-- The counit of a Morita context, between the bimodule objects of its two bimodules. -/
noncomputable def bimodCounit (c : Context A B) :
    (toBimod c.N).tensorBimod (toBimod c.M) ≅ Bimod.regular A.toMon :=
  tensorIso c.N c.M ≪≫
    toBimodIso (M := tensorObj c.N c.M) (N := of (regular k A.carrier)) c.counit ≪≫
    (regularIso A).symm

/-- The counit between the bimodule objects sends the class of `n ⊗ m` to `ε (n ⊗ m)`. -/
theorem bimodCounit_hom_bimodπ (c : Context A B) (n : c.N.carrier) (m : c.M.carrier) :
    (bimodCounit c).hom.hom (bimodπ (toBimod c.N) (toBimod c.M) (n ⊗ₜ[k] m)) =
      c.counit.hom (tmul c.N.str c.M.str n m) :=
  congrArg (fun z : Tensor c.N.str c.M.str => c.counit.hom z) (tensorIso_hom_bimodπ c.N c.M n m)

/-- The inverse of the unit between the bimodule objects sends the class of `m ⊗ n` to
`η⁻¹ (m ⊗ n)`. -/
theorem bimodUnit_inv_bimodπ (c : Context A B) (m : c.M.carrier) (n : c.N.carrier) :
    (bimodUnit c).inv.hom (bimodπ (toBimod c.M) (toBimod c.N) (m ⊗ₜ[k] n)) =
      c.unit.inv (tmul c.M.str c.N.str m n) :=
  congrArg (fun z : Tensor c.M.str c.N.str => c.unit.inv z) (tensorIso_hom_bimodπ c.M c.N m n)

/-- The composite of the associator and the counit on the class of `z ⊗ m`, for `z` in
`M ⊗_A N` and `m` in `M`, in terms of the same composite in the Morita bicategory. -/
theorem bimod_left_aux (c : Context A B) (z : Tensor c.M.str c.N.str) (m : c.M.carrier) :
    (Bimod.whiskerLeft (toBimod c.M) (bimodCounit c).hom).hom
        ((Bimod.associatorBimod (toBimod c.M) (toBimod c.N) (toBimod c.M)).hom.hom
          (bimodπ ((toBimod c.M).tensorBimod (toBimod c.N)) (toBimod c.M)
            ((tensorIso c.M c.N).inv.hom z ⊗ₜ[k] m))) =
      bimodπ (toBimod c.M) (Bimod.regular A.toMon)
        ((ρ_ c.M).hom ((c.M ◁ c.counit.hom) ((α_ c.M c.N c.M).hom
          (tmul (c.M.str.tensor c.N.str) c.M.str z m))) ⊗ₜ[k] (1 : A.carrier)) := by
  have h : (Bimod.whiskerLeft (toBimod c.M) (bimodCounit c).hom).hom.hom ∘ₗ
        (Bimod.associatorBimod (toBimod c.M) (toBimod c.N) (toBimod c.M)).hom.hom.hom ∘ₗ
        (bimodπ ((toBimod c.M).tensorBimod (toBimod c.N)) (toBimod c.M)).hom ∘ₗ
        (TensorProduct.mk k ((toBimod c.M).tensorBimod (toBimod c.N)).X c.M.carrier).flip m ∘ₗ
        (tensorIso c.M c.N).inv.hom.hom =
      (bimodπ (toBimod c.M) (Bimod.regular A.toMon)).hom ∘ₗ
        (TensorProduct.mk k c.M.carrier A.carrier).flip 1 ∘ₗ
        (ρ_ c.M).hom.toLinearMap ∘ₗ (c.M ◁ c.counit.hom).toLinearMap ∘ₗ
        (α_ c.M c.N c.M).hom.toLinearMap ∘ₗ
        (tmul (c.M.str.tensor c.N.str) c.M.str).flip m := by
    refine Tensor.ext (LinearMap.ext₂ fun m₁ n₁ => ?_)
    refine (congrArg (Bimod.whiskerLeft (toBimod c.M) (bimodCounit c).hom).hom
      (associatorBimod_hom_bimodπ (toBimod c.M) (toBimod c.N) (toBimod c.M) m₁ n₁ m)).trans ?_
    refine (whiskerLeft_hom_bimodπ (toBimod c.M) (bimodCounit c).hom m₁
      (bimodπ (toBimod c.N) (toBimod c.M) (n₁ ⊗ₜ[k] m))).trans ?_
    refine (congrArg (fun a : A.carrier =>
      bimodπ (toBimod c.M) (Bimod.regular A.toMon) (m₁ ⊗ₜ[k] a))
      ((bimodCounit_hom_bimodπ c n₁ m).trans
        (mul_one (M := A.carrier) (c.counit.hom (tmul c.N.str c.M.str n₁ m))).symm)).trans ?_
    exact (bimodπ_actRight (toBimod c.M) (Bimod.regular A.toMon) m₁
      (c.counit.hom (tmul c.N.str c.M.str n₁ m)) (1 : A.carrier)).symm
  exact LinearMap.congr_fun h z

/-- The first triangle condition of a Morita context, between the bimodule objects. -/
theorem bimod_left_triangle (c : Context A B) :
    Bimod.whiskerRight (bimodUnit c).hom (toBimod c.M) ≫
        (Bimod.associatorBimod (toBimod c.M) (toBimod c.N) (toBimod c.M)).hom ≫
        Bimod.whiskerLeft (toBimod c.M) (bimodCounit c).hom =
      (Bimod.leftUnitorBimod (toBimod c.M)).hom ≫ (Bimod.rightUnitorBimod (toBimod c.M)).inv := by
  refine Bimod.hom_ext _ _ (bimodπ_ext _ _ fun (b : B.carrier) (m : c.M.carrier) => ?_)
  refine (congrArg (fun x => (Bimod.whiskerLeft (toBimod c.M) (bimodCounit c).hom).hom
      ((Bimod.associatorBimod (toBimod c.M) (toBimod c.N) (toBimod c.M)).hom.hom x))
    (whiskerRight_hom_bimodπ (bimodUnit c).hom (toBimod c.M) b m)).trans ?_
  refine (bimod_left_aux c (c.unit.hom b) m).trans ?_
  have h := congrArg (fun φ : (𝟙 B ≫ c.M) ⟶ c.M => φ (tmul (regular k B.carrier) c.M.str b m))
    c.left_triangle
  have h' : (ρ_ c.M).hom ((c.M ◁ c.counit.hom) ((α_ c.M c.N c.M).hom
      (tmul (c.M.str.tensor c.N.str) c.M.str (c.unit.hom b) m))) = c.M.str.lsmul b m := h
  refine (congrArg (fun x : c.M.carrier =>
    bimodπ (toBimod c.M) (Bimod.regular A.toMon) (x ⊗ₜ[k] (1 : A.carrier))) h').trans ?_
  refine (congrArg (fun a : A.carrier =>
    bimodπ (toBimod c.M) (Bimod.regular A.toMon) (c.M.str.lsmul b m ⊗ₜ[k] a))
    (map_one (algebraMap k A.carrier)).symm).trans ?_
  exact (congrArg (Bimod.rightUnitorBimod (toBimod c.M)).inv.hom
    (leftUnitorBimod_hom_bimodπ (toBimod c.M) b m)).symm

/-- The composite of the inverse associator and the counit on the class of `n ⊗ z`, for `n` in
`N` and `z` in `M ⊗_A N`, in terms of the same composite in the Morita bicategory. -/
theorem bimod_right_aux (c : Context A B) (n : c.N.carrier) (z : Tensor c.M.str c.N.str) :
    (Bimod.whiskerRight (bimodCounit c).hom (toBimod c.N)).hom
        ((Bimod.associatorBimod (toBimod c.N) (toBimod c.M) (toBimod c.N)).inv.hom
          (bimodπ (toBimod c.N) ((toBimod c.M).tensorBimod (toBimod c.N))
            (n ⊗ₜ[k] (tensorIso c.M c.N).inv.hom z))) =
      bimodπ (Bimod.regular A.toMon) (toBimod c.N)
        ((1 : A.carrier) ⊗ₜ[k] (λ_ c.N).hom ((c.counit.hom ▷ c.N) ((α_ c.N c.M c.N).inv
          (tmul c.N.str (c.M.str.tensor c.N.str) n z)))) := by
  have h : (Bimod.whiskerRight (bimodCounit c).hom (toBimod c.N)).hom.hom ∘ₗ
        (Bimod.associatorBimod (toBimod c.N) (toBimod c.M) (toBimod c.N)).inv.hom.hom ∘ₗ
        (bimodπ (toBimod c.N) ((toBimod c.M).tensorBimod (toBimod c.N))).hom ∘ₗ
        TensorProduct.mk k c.N.carrier ((toBimod c.M).tensorBimod (toBimod c.N)).X n ∘ₗ
        (tensorIso c.M c.N).inv.hom.hom =
      (bimodπ (Bimod.regular A.toMon) (toBimod c.N)).hom ∘ₗ
        TensorProduct.mk k A.carrier c.N.carrier 1 ∘ₗ
        (λ_ c.N).hom.toLinearMap ∘ₗ (c.counit.hom ▷ c.N).toLinearMap ∘ₗ
        (α_ c.N c.M c.N).inv.toLinearMap ∘ₗ
        tmul c.N.str (c.M.str.tensor c.N.str) n := by
    refine Tensor.ext (LinearMap.ext₂ fun m₁ n₁ => ?_)
    refine (congrArg (Bimod.whiskerRight (bimodCounit c).hom (toBimod c.N)).hom
      (associatorBimod_inv_bimodπ (toBimod c.N) (toBimod c.M) (toBimod c.N) n m₁ n₁)).trans ?_
    refine (whiskerRight_hom_bimodπ (bimodCounit c).hom (toBimod c.N)
      (bimodπ (toBimod c.N) (toBimod c.M) (n ⊗ₜ[k] m₁)) n₁).trans ?_
    refine (congrArg (fun a : A.carrier =>
      bimodπ (Bimod.regular A.toMon) (toBimod c.N) (a ⊗ₜ[k] n₁))
      ((bimodCounit_hom_bimodπ c n m₁).trans
        (one_mul (M := A.carrier) (c.counit.hom (tmul c.N.str c.M.str n m₁))).symm)).trans ?_
    exact bimodπ_actRight (Bimod.regular A.toMon) (toBimod c.N) (1 : A.carrier)
      (c.counit.hom (tmul c.N.str c.M.str n m₁)) n₁
  exact LinearMap.congr_fun h z

/-- The second triangle condition of a Morita context, between the bimodule objects. -/
theorem bimod_right_triangle (c : Context A B) :
    Bimod.whiskerLeft (toBimod c.N) (bimodUnit c).hom ≫
        (Bimod.associatorBimod (toBimod c.N) (toBimod c.M) (toBimod c.N)).inv ≫
        Bimod.whiskerRight (bimodCounit c).hom (toBimod c.N) =
      (Bimod.rightUnitorBimod (toBimod c.N)).hom ≫ (Bimod.leftUnitorBimod (toBimod c.N)).inv := by
  refine Bimod.hom_ext _ _ (bimodπ_ext _ _ fun (n : c.N.carrier) (b : B.carrier) => ?_)
  refine (congrArg (fun x => (Bimod.whiskerRight (bimodCounit c).hom (toBimod c.N)).hom
      ((Bimod.associatorBimod (toBimod c.N) (toBimod c.M) (toBimod c.N)).inv.hom x))
    (whiskerLeft_hom_bimodπ (toBimod c.N) (bimodUnit c).hom n b)).trans ?_
  refine (bimod_right_aux c n (c.unit.hom b)).trans ?_
  have h := congrArg (fun φ : (c.N ≫ 𝟙 B) ⟶ c.N => φ (tmul c.N.str (regular k B.carrier) n b))
    c.right_triangle
  have h' : (λ_ c.N).hom ((c.counit.hom ▷ c.N) ((α_ c.N c.M c.N).inv
      (tmul c.N.str (c.M.str.tensor c.N.str) n (c.unit.hom b)))) = c.N.str.rsmul (op b) n := h
  refine (congrArg (fun x : c.N.carrier =>
    bimodπ (Bimod.regular A.toMon) (toBimod c.N) ((1 : A.carrier) ⊗ₜ[k] x)) h').trans ?_
  refine (congrArg (fun a : A.carrier =>
    bimodπ (Bimod.regular A.toMon) (toBimod c.N) (a ⊗ₜ[k] c.N.str.rsmul (op b) n))
    (map_one (algebraMap k A.carrier)).symm).trans ?_
  exact (congrArg (Bimod.leftUnitorBimod (toBimod c.N)).inv.hom
    (rightUnitorBimod_hom_bimodπ (toBimod c.N) n b)).symm

/-- The unit of a Morita context followed by two maps of its bimodules, between the bimodule
objects. -/
theorem bimodUnit_hom_comp_whisker {c c' : Context A B} (f : c.M ⟶ c'.M) (g : c.N ⟶ c'.N) :
    (bimodUnit c).hom ≫ Bimod.whiskerRight (toBimodHom f) (toBimod c.N) ≫
        Bimod.whiskerLeft (toBimod c'.M) (toBimodHom g) =
      (regularIso B).hom ≫
        toBimodHom (M := of (regular k B.carrier)) (N := tensorObj c'.M c'.N)
          (c.unit.hom ≫ f ▷ c.N ≫ c'.M ◁ g) ≫ (tensorIso c'.M c'.N).inv := by
  show ((regularIso B).hom ≫
      toBimodHom (M := of (regular k B.carrier)) (N := tensorObj c.M c.N) c.unit.hom ≫
      (tensorIso c.M c.N).inv) ≫ Bimod.whiskerRight (toBimodHom f) (toBimod c.N) ≫
      Bimod.whiskerLeft (toBimod c'.M) (toBimodHom g) = _
  rw [Category.assoc, Category.assoc, ← Category.assoc (tensorIso c.M c.N).inv,
    tensorIso_inv_whiskerRight, Category.assoc, tensorIso_inv_whiskerLeft]
  rfl

/-- Two maps of the bimodules of a Morita context followed by its counit, between the bimodule
objects. -/
theorem whisker_comp_bimodCounit_hom {c c' : Context A B} (f : c.M ⟶ c'.M) (g : c.N ⟶ c'.N) :
    (Bimod.whiskerRight (toBimodHom g) (toBimod c.M) ≫
        Bimod.whiskerLeft (toBimod c'.N) (toBimodHom f)) ≫ (bimodCounit c').hom =
      (tensorIso c.N c.M).hom ≫
        toBimodHom (M := tensorObj c.N c.M) (N := of (regular k A.carrier))
          (g ▷ c.M ≫ c'.N ◁ f ≫ c'.counit.hom) ≫ (regularIso A).inv := by
  show (Bimod.whiskerRight (toBimodHom g) (toBimod c.M) ≫
      Bimod.whiskerLeft (toBimod c'.N) (toBimodHom f)) ≫ (tensorIso c'.N c'.M).hom ≫
      toBimodHom (M := tensorObj c'.N c'.M) (N := of (regular k A.carrier)) c'.counit.hom ≫
      (regularIso A).inv = _
  rw [Category.assoc, ← Category.assoc (Bimod.whiskerLeft (toBimod c'.N) (toBimodHom f)),
    whiskerLeft_tensorIso_hom, Category.assoc, ← Category.assoc, whiskerRight_tensorIso_hom,
    Category.assoc]
  rfl

attribute [local instance] Bimod.monBicategory

/-- The Morita context between the monoid objects of `k`-modules of two algebras given by a
Morita context between the algebras: its bimodule objects are those of the two bimodules, and
its unit and counit are those of the Morita context, read through the comparison of the two
tensor products. -/
noncomputable def toMoritaContext (c : Context A B) :
    CategoryTheory.MoritaContext A.toMon B.toMon where
  M := toBimod c.M
  N := toBimod c.N
  adj :=
    { unit := (bimodUnit c).hom
      counit := (bimodCounit c).hom
      left_triangle := (leftZigzag_eq _ _).trans (bimod_left_triangle c)
      right_triangle := (rightZigzag_eq _ _).trans (bimod_right_triangle c) }
  isIso_unit := Iso.isIso_hom (bimodUnit c)
  isIso_counit := Iso.isIso_hom (bimodCounit c)

/-- The morphism between the Morita contexts of monoid objects given by a morphism of Morita
contexts. -/
noncomputable def Hom.toMoritaContextHom {c c' : Context A B} (p : Hom c c') :
    (toMoritaContext c).Hom (toMoritaContext c') where
  f := toBimodHom p.f
  g := toBimodHom p.g
  unit_comp := (bimodUnit_hom_comp_whisker p.f p.g).trans
    (congrArg (fun q : 𝟙 B ⟶ c'.M ≫ c'.N => (regularIso B).hom ≫
      toBimodHom (M := of (regular k B.carrier)) (N := tensorObj c'.M c'.N) q ≫
        (tensorIso c'.M c'.N).inv) p.unit_comp)
  comp_counit := (whisker_comp_bimodCounit_hom p.f p.g).trans
    (congrArg (fun q : c.N ≫ c.M ⟶ 𝟙 A => (tensorIso c.N c.M).hom ≫
      toBimodHom (M := tensorObj c.N c.M) (N := of (regular k A.carrier)) q ≫
        (regularIso A).inv) p.comp_counit)

/-- The morphism of Morita contexts given by a morphism between the Morita contexts of monoid
objects of two Morita contexts. -/
noncomputable def Hom.ofMoritaContextHom {c c' : Context A B}
    (q : (toMoritaContext c).Hom (toMoritaContext c')) : Hom c c' where
  f := ofBimodHom q.f
  g := ofBimodHom q.g
  unit_comp := by
    have h := (bimodUnit_hom_comp_whisker (ofBimodHom q.f) (ofBimodHom q.g)).symm.trans
      q.unit_comp
    exact congrArg ofBimodHom
      ((cancel_mono (tensorIso c'.M c'.N).inv).1 ((cancel_epi (regularIso B).hom).1 h))
  comp_counit := by
    have h := (whisker_comp_bimodCounit_hom (ofBimodHom q.f) (ofBimodHom q.g)).symm.trans
      q.comp_counit
    exact congrArg ofBimodHom
      ((cancel_mono (regularIso A).inv).1 ((cancel_epi (tensorIso c.N c.M).hom).1 h))

/-- The morphisms between two Morita contexts of algebras are the morphisms between their
Morita contexts of monoid objects of `k`-modules. -/
noncomputable def homEquiv (c c' : Context A B) :
    Hom c c' ≃ (toMoritaContext c).Hom (toMoritaContext c') where
  toFun := Hom.toMoritaContextHom
  invFun := Hom.ofMoritaContextHom
  left_inv _ := rfl
  right_inv _ := rfl

end Context

end Morita
