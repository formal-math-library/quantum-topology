import Canon.Other.Proofs.Category.MuegerCentre
import Canon.Other.Proofs.Lemmas.Category.CentralAlgebra.LocalModulesFusion
import Canon.Other.Proofs.Lemmas.Category.Monoidal.Lift
import Canon.Other.Proofs.Lemmas.Category.MuegerCentre
import Canon.Other.Proofs.Lemmas.Category.Modular.MuegerCriterion

/-!
# Modules over a transparent algebra

Over an algebra that centralizes every object all modules are local, so the free module functor is
a braided functor to local modules. A local module is transparent only if its underlying object is,
so the category of modules is non-degenerate when the free modules on transparent simples are
trivial.
-/

noncomputable section

open CategoryTheory CategoryTheory.Idempotents Limits MonoidalCategory
open scoped MonObj

namespace Canon

universe w v u

variable {Q : Type u} [Category.{v} Q] [MonoidalCategory Q] [BraidedCategory Q] {A : Q}
  [MonObj A] [IsCommMonObj A]

open CentralAlgebra FreeModule

variable (hA : ∀ X : Q, Centralizes X A)

namespace FreeModule

include hA

omit [IsCommMonObj A] in
/-- Over a transparent algebra every module map absorbs the double braiding. -/
theorem absorbsMonodromy_of_transparent {X Y : FreeModule (centralOf A)} (f : X ⟶ Y) :
    AbsorbsMonodromy f := by
  unfold AbsorbsMonodromy
  rw [show (β_ X.of A).hom ≫ (β_ A X.of).hom = 𝟙 _ from hA X.of, Category.id_comp]

omit [MonObj A] [IsCommMonObj A] in
/-- Beside a transparent algebra, the double braiding of `X ⊗ A` with `Z` is that of `X` with
`Z`. -/
theorem monodromy_tensor_of_transparent (X Z : Q) :
    (β_ (X ⊗ A) Z).hom ≫ (β_ Z (X ⊗ A)).hom = (swap (centralOf A) X Z).inv ≫
      ((β_ X Z).hom ≫ (β_ Z X).hom) ▷ A ≫ (swap (centralOf A) X Z).hom := by
  have h : (β_ A Z).hom = (β_ Z A).inv := Centralizes.iff_braiding_eq.1 (hA Z).symm
  simp [swap, BraidedCategory.braiding_tensor_left_hom, BraidedCategory.braiding_tensor_right_hom,
    h]

end FreeModule

namespace LocalModules

/-- The free modules over a transparent algebra, as local modules. -/
def free : Q ⥤ LocalModules A :=
  ObjectProperty.lift _ (ModuleCompletion.free (centralOf A))
    fun _ => absorbsMonodromy_of_transparent hA _

/-- The free module functor to local modules is monoidal. -/
instance : (free hA).Monoidal :=
  liftMonoidal _ _ _

/-- The free module functor to local modules is braided. -/
instance : (free hA).Braided where
  braided X Y := ObjectProperty.hom_ext _ <| Karoubi.hom_ext _ _ <| FreeModule.hom_ext <| by
    change (𝟙 ((X ⊗ Y) ⊗ A) ≫ 𝟙 ((X ⊗ Y) ⊗ A)) ≫ (β_ X Y).hom ▷ A =
      (((𝟙 (⟨X⟩ : FreeModule (centralOf A)) ⊗ₘ 𝟙 ⟨Y⟩) ≫ (braid ⟨X⟩ ⟨Y⟩).hom).map) ≫
        (𝟙 ((Y ⊗ X) ⊗ A) ≫ 𝟙 ((Y ⊗ X) ⊗ A))
    rw [id_tensorHom_id]
    simp

section Linear

variable [Preadditive Q] [MonoidalPreadditive Q]

instance : (free hA).Additive where
  map_add := ObjectProperty.hom_ext _ <| (ModuleCompletion.free (centralOf A)).map_add

instance {k : Type w} [Semiring k] [Linear k Q] [MonoidalLinear k Q] :
    (free hA).Linear k where
  map_smul f r := ObjectProperty.hom_ext _ <| (ModuleCompletion.free (centralOf A)).map_smul r f

end Linear

/-- Every module over a transparent algebra is a retract of a free one. -/
def retractFree (P : LocalModules A) : Retract P ((free hA).obj P.obj.X.of) where
  i := ObjectProperty.homMk (ModuleCompletion.retractFree P.obj).i
  r := ObjectProperty.homMk (ModuleCompletion.retractFree P.obj).r
  retract := ObjectProperty.hom_ext _ (ModuleCompletion.retractFree P.obj).retract

variable [IsIdempotentComplete Q]

/-- The free module functor is left adjoint to the underlying object. -/
def freeForgetAdjunction :
    free hA ⊣ (isLocalModule A).ι ⋙ ModuleCompletion.forget (centralOf A) :=
  (ModuleCompletion.freeForgetAdjunction (centralOf A)).restrictFullyFaithful
    (Functor.FullyFaithful.id Q) (isLocalModule A).fullyFaithfulι (Iso.refl _) (Iso.refl _)

include hA

/-- The underlying object of a transparent local module is transparent. -/
theorem muegerCentre_underlying {P : LocalModules A} (hP : muegerCentre (LocalModules A) P) :
    muegerCentre Q (ModuleCompletion.underlying P.obj) := by
  refine muegerCentre_iff.2 fun Z => ?_
  let X := P.obj.X
  let p : X ⟶ X := P.obj.p
  let W : FreeModule (centralOf A) := ⟨Z⟩
  have h : ((p ⊗ₘ 𝟙 W) ≫ (braid X W).hom) ≫ (𝟙 W ⊗ₘ p) ≫ (braid W X).hom = p ⊗ₘ 𝟙 W :=
    congrArg (fun f => f.hom.f) (muegerCentre_iff.1 hP ((free hA).obj Z))
  rw [Category.assoc,
    ← reassoc_of% (absorbsMonodromy_of_transparent hA (𝟙 W)).tensorHom_comp_braid p,
    tensorHom_comp_tensorHom_assoc, show p ≫ p = p from P.obj.idem, Category.comp_id,
    tensorHom_id] at h
  have h' := congrArg (fun f => (swap (centralOf A) X.of Z).inv ≫ Hom.map f ≫
    (swap (centralOf A) X.of Z).hom) h
  simp only [FreeModule.comp_map, whiskerRight_map, braid_hom_map, Category.assoc,
    Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id, W] at h'
  rw [← comp_whiskerRight_assoc, ← monodromy_tensor_of_transparent hA] at h'
  change p.map ▷ Z ≫ _ = p.map ▷ Z at h'
  set i := ModuleCompletion.underlyingι P.obj
  have hi : i ≫ p.map = i := by
    rw [← ModuleCompletion.underlyingπ_ι, ModuleCompletion.underlyingι_π_assoc]
  have : IsSplitMono i := ⟨⟨⟨ModuleCompletion.underlyingπ P.obj,
    ModuleCompletion.underlyingι_π P.obj⟩⟩⟩
  unfold Centralizes
  have : Mono (i ▷ Z) := inferInstanceAs (Mono ((tensorRight Z).map i))
  rw [← cancel_mono (i ▷ Z), Category.id_comp, Category.assoc,
    ← BraidedCategory.braiding_naturality_right,
    ← BraidedCategory.braiding_naturality_left_assoc]
  conv_lhs => rw [← hi, comp_whiskerRight_assoc, h', ← comp_whiskerRight, hi]

variable {k : Type w} [Field k] [Abelian Q] [Linear k Q] [MonoidalPreadditive Q]
  [MonoidalLinear k Q] [RigidCategory Q] [IsFusionCategory k Q]

/-- Modules over a transparent algebra have trivial Müger centre when the free modules on simple
transparent objects are trivial. -/
theorem hasTrivialMuegerCentre (hsep : CentralAlgebra.IsSeparable (centralOf A))
    (hconn : Module.finrank k (𝟙_ Q ⟶ A) = 1)
    (h : ∀ s : Q, Simple s → muegerCentre Q s →
      Nonempty ((free hA).obj s ≅ 𝟙_ (LocalModules A))) :
    letI := abelian (k := k) hsep
    HasTrivialMuegerCentre (LocalModules A) := by
  let := abelian (k := k) hsep
  have := isFusionCategory hsep hconn
  have := IsMultifusionCategory.toIsSemisimpleCategory k (C := LocalModules A)
  have := IsMultifusionCategory.toIsSemisimpleCategory k (C := Q)
  have := simple_unit k (C := LocalModules A)
  refine hasTrivialMuegerCentre_of_simple fun P hP hPc => ?_
  obtain ⟨n, T, p, i, hT, -, htot⟩ :=
    (IsSemisimpleCategory.isSemisimpleObject P.obj.X.of).exists_total
  obtain ⟨a, ha⟩ : ∃ a, (free hA).map (i a) ≫ (retractFree hA P).r ≠ 0 := by
    by_contra hall
    simp only [not_exists, not_not] at hall
    refine id_nonzero P ?_
    rw [← (retractFree hA P).retract, ← Category.id_comp (retractFree hA P).r, ← (free hA).map_id,
      ← htot, Functor.map_sum, Preadditive.sum_comp, Preadditive.comp_sum]
    exact Finset.sum_eq_zero fun a _ => by
      rw [(free hA).map_comp, Category.assoc, hall a, comp_zero, comp_zero]
  have := hT a
  let f := (free hA).map (i a) ≫ (retractFree hA P).r
  let g := (freeForgetAdjunction hA).homEquiv (T a) P f
  have hg : g ≠ 0 := fun e => ha <| by
    change f = 0
    rw [← ((freeForgetAdjunction hA).homEquiv (T a) P).symm_apply_apply f,
      show (freeForgetAdjunction hA).homEquiv (T a) P f = 0 from e,
      Adjunction.homEquiv_counit, Functor.map_zero, zero_comp]
  have := mono_of_nonzero_from_simple hg
  obtain ⟨ρ, hρ⟩ := exists_retraction_of_simple g
  obtain ⟨e⟩ := h (T a) inferInstance
    ((muegerCentre Q).prop_of_retract ⟨g, ρ, hρ⟩ (muegerCentre_underlying hA hPc))
  have hne : e.inv ≫ f ≠ 0 := fun h0 => ha (by
    rw [← cancel_epi e.inv, comp_zero]; exact h0)
  have := isIso_of_hom_simple hne
  exact ⟨(asIso (e.inv ≫ f)).symm⟩

end LocalModules

end Canon
