/-
Two forms of the canonical functor to the equivariantization of a de-equivariantization.
-/
import Canon.Lemmas.Published5.FreeEquivariantMonoidal
import Canon.Lemmas.TensorCat.Gauging.DeEquivImage
import Canon.Lemmas.TensorCat.Gauging.FreeEquivariantBraiding
import Canon.Published5.FreeEquivariantBraided

/-!
# Two forms of the canonical functor to the equivariantization

Let `D` be a monoidal category over the representations of a finite group `G`, and let `A` be the
algebra of functions on `G`. The functor `X ↦ A ⊗ X` from `D` to the equivariant modules over `A`
occurs twice: `Published5.freeEquivariant` has the tensor structure that multiplies functions, and
`TensorCat.Gauging.freeEquivariant`, which the proofs on gauging use, has the tensor structure of a
left adjoint of the functor that forgets the action. The two agree.

* `Links5.freeEquivariantIso`: the isomorphism, which is the identity on the modules.
* `Links5.isMonoidal_freeEquivariantIso`: it respects the tensor structures.
* `Links5.isMonoidal_freeEquivariantIso_braided`: it is an isomorphism of braided functors.
-/

noncomputable section

universe v₁ u₁ u

namespace Links5

open CategoryTheory MonoidalCategory TensorCat
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal

attribute [local instance] CentralFunctor.tensorCategory CentralFunctor.tensorProjection

variable {k : Type u} [Field k] {G : Type u} [Group G]
  {D : Type u₁} [Category.{v₁} D] [MonoidalCategory D]

section Monoidal

variable [Finite G]

/-- The endomorphism of the functions on `G` that belongs to `g⁻¹` in the proofs is right
translation by `g`. -/
theorem translationEnd_inv_eq (T : CentralFunctor (Rep.FinDim k G) D) (g : G) :
    Gauging.translationEnd T g⁻¹ = (Published5.regularTranslationAut T g).hom :=
  congrArg (fun h => (T.regularTranslation h).hom) (inv_inv g)

/-- The product of the free modules on `X` and `Y` is the right action of the functions on the
first one, tensored with `Y`. -/
theorem freeProduct_eq (T : CentralFunctor (Rep.FinDim k G) D) (X Y : D) :
    Published5.freeProduct T X Y =
      Gauging.nu T ((Gauging.freeModule T).obj X) Y ≫ (α_ T.regularAlgebra.X X Y).hom :=
  (FreeFactsBare.nuB'_eq (A := T.regularAlgebra.X) (b := fun U => (T.regularBraiding U).inv)
    (CentralFunctor.𝔸 T).β_inv_tensor (CentralFunctor.𝔸 T).mul_comm X Y).symm

variable [IsIdempotentComplete D] (T : CentralFunctor (Rep.FinDim k G) D)

/-- The two functors from `D` to the equivariant modules over the functions on `G` that send `X` to
the free module `A ⊗ X` are isomorphic, by the identity of `A ⊗ X`. -/
def freeEquivariantIso :
    (Published5.freeEquivariant T).toFunctor ≅ Gauging.freeEquivariant T :=
  NatIso.ofComponents (fun X => Equivariant.isoMk (Iso.refl ((Published5.freeOver T).obj X))
    fun g => Mod.hom_ext _ _ ((Category.id_comp _).trans ((congrArg (· ▷ X)
      (translationEnd_inv_eq T g)).trans (Category.comp_id _).symm)))
    fun _ => Equivariant.hom_ext (Mod.hom_ext _ _
      ((Category.comp_id _).trans (Category.id_comp _).symm))

/-- The isomorphism from the unit object to the free module on the unit object is inverse to the
comparison of the left adjoint. -/
theorem ε_comp_eta :
    letI := Gauging.freeModOplaxMonoidal T
    (ε (Published5.freeEquivariant T).toFunctor).1 ≫ η (Gauging.freeModule T) = 𝟙 _ := by
  let _ := Gauging.freeModOplaxMonoidal T
  have h1 := Published5.ε_freeEquivariant T
  have h2 := (Gauging.freeAdj T.regularAlgebra.X).unit_app_unit_comp_map_η
  exact Published5.modUnit_hom_ext ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ (η (Gauging.freeModule T)).hom) (h1.trans (Category.comp_id _).symm)).trans
      (h2.trans (Category.comp_id _).symm)))

variable [BraidedCategory D] (hβ : ∀ X : D, T.regularBraiding X = β_ T.regularAlgebra.X X)

include hβ in
/-- The isomorphism from the tensor product of two free modules to a free module is inverse to the
comparison of the left adjoint. -/
theorem μ_comp_freeDelta (X Y : D) :
    (μ (Published5.freeEquivariant T).toFunctor X Y).1 ≫ Gauging.freeDelta T X Y = 𝟙 _ := by
  have h := T.tensorCategory_spec.1
  have h1 : Gauging.proj T ((Published5.freeOver T).obj X) ((Published5.freeOver T).obj Y) ≫
      (μ (Published5.freeEquivariant T).toFunctor X Y).1.hom = _ :=
    Published5.μ_freeEquivariant T X Y
  refine Mod.hom_ext _ _ (Gauging.proj_hom_ext h _ _ ?_)
  refine (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) (h1.trans (freeProduct_eq T X Y))).trans ?_)
  exact (congrArg (_ ≫ ·) (Gauging.freeDelta_hom h X Y)).trans
    ((Published5.comp_hom_comp_inv_comp _ _ _).trans
      ((Gauging.nu_freeUnit_proj hβ h ((Gauging.freeModule T).obj X) Y).trans
        (Category.comp_id _).symm))

variable [IsCommMonObj T.regularAlgebra.X]

/-- The isomorphism between the two functors to the equivariant modules respects their tensor
structures. -/
theorem isMonoidal_freeEquivariantIso :
    letI := Gauging.freeEquivariantMonoidal T hβ
    NatTrans.IsMonoidal (freeEquivariantIso T).hom := by
  let _ := Gauging.freeEquivariantMonoidal T hβ
  let _ := Gauging.freeModOplaxMonoidal T
  constructor
  · rw [← cancel_mono (η (Gauging.freeEquivariant T)), Category.assoc, ε_η]
    exact Equivariant.hom_ext ((congrArg ((ε (Published5.freeEquivariant T).toFunctor).1 ≫ ·)
      (Category.id_comp _)).trans (ε_comp_eta T))
  · intro X Y
    have h1 := id_tensorHom_id ((Published5.freeOver T).obj X) ((Published5.freeOver T).obj Y)
    have h2 := Equivariant.tensorHom_val ((freeEquivariantIso T).hom.app X)
      ((freeEquivariantIso T).hom.app Y)
    rw [← cancel_mono (δ (Gauging.freeEquivariant T) X Y), Category.assoc, Category.assoc, μ_δ,
      Category.comp_id]
    exact Equivariant.hom_ext ((congrArg ((μ (Published5.freeEquivariant T).toFunctor X Y).1 ≫ ·)
      ((Category.id_comp _).trans (Gauging.freeModOplax_delta X Y))).trans
        ((μ_comp_freeDelta T hβ X Y).trans (h1.symm.trans h2.symm)))

end Monoidal

attribute [local instance] Gauging.braidedViaCenter in
/-- For a braided functor `ι` from the representations of `G` to `D`, the isomorphism between the
two functors to the equivariant modules is an isomorphism of braided functors. The braiding of the
equivariant modules is the one that the crossed braiding of the modules induces. The proofs describe
it on the modules with a property `P`, such as the homogeneous modules, of which all modules are
sums. -/
theorem isMonoidal_freeEquivariantIso_braided [Fintype G] [DecidableEq G] [IsIdempotentComplete D]
    [BraidedCategory D] [Preadditive D] [Linear k D] [MonoidalPreadditive D] [MonoidalLinear k D]
    {ι : Rep.FinDim k G ⥤ D} [ι.Braided] (hι : IsTensorFunctor k ι)
    (P : G → Mod D (Gauging.centralFunctorOfBraided ι).regularAlgebra.X → Prop) (hdec hrule) :
    haveI := Gauging.isCommMonObj_ofBraided ι
    letI := Published5.deEquivBraided hι
    letI := (Gauging.freeEquivariantBraided (Published5.deEquivBraided hι) P hdec hrule
      (Gauging.centralFunctorOfBraided_regularBraiding ι)).toMonoidal
    NatTrans.IsMonoidal (F₁ := (Published5.freeEquivariantBraided hι).toFunctor)
      (freeEquivariantIso (Gauging.centralFunctorOfBraided ι)).hom :=
  haveI := Gauging.isCommMonObj_ofBraided ι
  isMonoidal_freeEquivariantIso _ _

end Links5

end
