/-
Local modules in the Drinfeld centre of the modules: the two presentations agree.
-/
import Canon.Lemmas.Links5.Proofs.LocalModules.RightCentre
import Canon.Lemmas.Published5.BraidedCentre
import Canon.Published5.LocalModules.Centre

/-!
# The half-braiding of a local module

The published functor `Published5.LocalModules.centre` puts a local module in the centre of the
category of right modules.  It is taken here for an algebra of a braided category, which is an
algebra of the Drinfeld centre.  The proofs use `Canon.LocalModules.centre`, in which modules are
idempotents of free modules.  When a local module and a right module are the images of idempotents
of free modules, the published half-braiding is the one of the proofs for the reverse braiding of
the ambient category (`halfBraiding_centre`).  Over a separable algebra every right module is such
an image (`exists_halfBraiding_centre`).

The two differ in this convention: for the same braiding the published half-braiding
`M ⊗_A V ⟶ V ⊗_A M` comes from `c_{M,V}`, the one of the proofs from `c_{V,M}⁻¹`.
-/

universe v u

open CategoryTheory MonoidalCategory Limits TensorCat

namespace Links5

open Canon Canon.CentralAlgebra

/-- A crossing of two retracts is determined by the crossing that it induces. -/
theorem eq_of_tensor_retracts {D : Type*} [Category D] [MonoidalCategory D] {M X M' X' : D}
    {c : M ⊗ X ⟶ X ⊗ M} {m : M' ⊗ X' ⟶ X' ⊗ M'} {i : M ⟶ M'} {p : M' ⟶ M} {j : X ⟶ X'}
    {r : X' ⟶ X} (hi : i ≫ p = 𝟙 M) (hj : j ≫ r = 𝟙 X) (h : (p ⊗ₘ r) ≫ c ≫ (j ⊗ₘ i) = m) :
    c = (i ⊗ₘ j) ≫ m ≫ (r ⊗ₘ p) := by
  rw [← h, Category.assoc, Category.assoc, tensorHom_comp_tensorHom, hi, hj, id_tensorHom_id,
    Category.comp_id, ← Category.assoc, tensorHom_comp_tensorHom, hi, hj, id_tensorHom_id,
    Category.id_comp]

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
variable {A : C} [MonObj A] [IsCommMonObj A] [HasCoequalizers C]
variable [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
variable [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]
variable [∀ X : TensorCat.DrinfeldCenter C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
variable [∀ X : TensorCat.DrinfeldCenter C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

/-- **The published half-braiding of a local module is the one of the proofs.**  Let the local
module `M` and the right module `X` be the images of the idempotents `P` and `U` of free modules.
The published half-braiding of `M` with `X` is that of `P` with `U` in
`Canon.LocalModules.centre`, for the reverse braiding. -/
theorem halfBraiding_centre (M : LocalMod A) (X : RightMod A)
    (P : LocalModules (RevBraided.of A)) (U : ModuleCompletion (centralOf (RevBraided.of A)))
    {i : (LocalMod.toRightMod A).obj M ⟶ (freeRight A).obj P.obj.X}
    {p : (freeRight A).obj P.obj.X ⟶ (LocalMod.toRightMod A).obj M}
    (hip : i ≫ p = 𝟙 _) (hpi : p ≫ i = (freeRight A).map P.obj.p)
    {j : X ⟶ (freeRight A).obj U.X} {r : (freeRight A).obj U.X ⟶ X}
    (hjr : j ≫ r = 𝟙 _) (hrj : r ≫ j = (freeRight A).map U.p) :
    Published5.CentralMod.val
        (((Published5.LocalModules.centre (Published5.toCentre A)).toCenter.obj
          (Published5.localToCentre M)).2.β (Published5.ofRight X)).hom =
      ((i ⊗ₘ j) ≫ (Functor.LaxMonoidal.μ (freeRight A) P.obj.X U.X ≫
        (freeRight A).map ((LocalModules.centre P).2.β U).hom.f ≫
          Functor.OplaxMonoidal.δ (freeRight A) U.X P.obj.X) ≫ (r ⊗ₘ p)).1 :=
  congrArg Subtype.val (eq_of_tensor_retracts hip hjr (crossing_eq_centre_β P U hpi hrj
    (Published5.RightMod.tensorπ_halfBraidingIso (M := (LocalMod.toRightMod A).obj M)
      M.act_local X)))

/-- Over a separable algebra every local module and every right module are images of idempotents of
free modules, so that `halfBraiding_centre` determines the published half-braiding. -/
theorem exists_halfBraiding_centre (hA : IsSeparableAlgebra A) (M : LocalMod A) (X : RightMod A) :
    ∃ (P : LocalModules (RevBraided.of A)) (U : ModuleCompletion (centralOf (RevBraided.of A)))
      (i : (LocalMod.toRightMod A).obj M ⟶ (freeRight A).obj P.obj.X)
      (p : (freeRight A).obj P.obj.X ⟶ (LocalMod.toRightMod A).obj M)
      (j : X ⟶ (freeRight A).obj U.X) (r : (freeRight A).obj U.X ⟶ X),
      (i ≫ p = 𝟙 _ ∧ p ≫ i = (freeRight A).map P.obj.p) ∧
      (j ≫ r = 𝟙 _ ∧ r ≫ j = (freeRight A).map U.p) ∧
      Published5.CentralMod.val
          (((Published5.LocalModules.centre (Published5.toCentre A)).toCenter.obj
            (Published5.localToCentre M)).2.β (Published5.ofRight X)).hom =
        ((i ⊗ₘ j) ≫ (Functor.LaxMonoidal.μ (freeRight A) P.obj.X U.X ≫
          (freeRight A).map ((LocalModules.centre P).2.β U).hom.f ≫
            Functor.OplaxMonoidal.δ (freeRight A) U.X P.obj.X) ≫ (r ⊗ₘ p)).1 := by
  obtain ⟨P, i, p, hip, hpi⟩ :=
    exists_localIdempotent_freeRight hA (M := (LocalMod.toRightMod A).obj M) M.act_local
  obtain ⟨U, j, r, hjr, hrj⟩ := exists_idempotent_freeRight hA X
  exact ⟨P, U, i, p, j, r, ⟨hip, hpi⟩, ⟨hjr, hrj⟩, halfBraiding_centre M X P U hip hpi hjr hrj⟩

end Links5
