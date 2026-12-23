/-
The algebra that represents the morphisms to the unit object along a surjective tensor functor.
-/
import Canon.Lemmas.Ostrik.Representable
import Canon.Lemmas.TensorCat.CentralAlgebra.AveragingDatum
import Canon.Lemmas.TensorCat.CentralAlgebra.NaturalSection
import Canon.Lemmas.TensorCat.Dual.CanonicalSeparable
import Canon.Lemmas.TensorCat.MoritaRestrict

/-!
# The algebra of a surjective tensor functor

Let `F : C ⥤ D` be a linear monoidal functor from a fusion category over an algebraically closed
field of characteristic zero to a semisimple linear monoidal category in which every object is a
retract of a value of `F`.  The functor `X ↦ Hom(F X, 𝟙)` is represented by an algebra `A` of `C`
with a morphism `e : F A ⟶ 𝟙` that is multiplicative and unital (the value at `𝟙` of the right
adjoint of `F`), and `A` is separable (Etingof, Nikshych and Ostrik's averaging):
`TensorCat.exists_separableAlgebra_of_surjective`.
-/

universe w v u v' u'

open CategoryTheory MonoidalCategory MonoidalLeftAction MonObj

namespace TensorCat

variable (k : Type w) [Field k] [IsAlgClosed k]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [IsFusion k C]
  [MonoidalPreadditive C] [MonoidalLinear k C]
  {D : Type u'} [Category.{v'} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [MonoidalPreadditive D] [MonoidalLinear k D] [IsLocallyFinite k D] [IsSemisimple D]
  (F : C ⥤ D) [F.Monoidal] [F.Additive] [F.Linear k]

open Functor.LaxMonoidal Functor.OplaxMonoidal

omit [Preadditive C] [Preadditive D] in
/-- An evaluation `F A ⊗ 𝟙 ⟶ 𝟙` read as a morphism `e : F A ⟶ 𝟙`: it turns `F f ▷ 𝟙` into
`F f`, and a composite of two evaluations into `e ⊗ e`. -/
theorem rightUnitor_evaluation (A : C) (ev : F.obj A ⊗ 𝟙_ D ⟶ 𝟙_ D) :
    (∀ {X : C} (g : X ⟶ A),
        F.map g ▷ 𝟙_ D ≫ ev = (ρ_ (F.obj X)).hom ≫ F.map g ≫ (ρ_ (F.obj A)).inv ≫ ev) ∧
      (δ F A A ▷ 𝟙_ D ≫ (α_ (F.obj A) (F.obj A) (𝟙_ D)).hom) ≫ F.obj A ◁ ev ≫ ev =
        (ρ_ (F.obj (A ⊗ A))).hom ≫ δ F A A ≫
          (((ρ_ (F.obj A)).inv ≫ ev) ⊗ₘ ((ρ_ (F.obj A)).inv ≫ ev)) ≫ (λ_ (𝟙_ D)).hom := by
  obtain ⟨e, rfl⟩ : ∃ e : F.obj A ⟶ 𝟙_ D, ev = (ρ_ (F.obj A)).hom ≫ e :=
    ⟨(ρ_ (F.obj A)).inv ≫ ev, by rw [Iso.hom_inv_id_assoc]⟩
  refine ⟨fun {X} g => by rw [Iso.inv_hom_id_assoc, rightUnitor_naturality_assoc], ?_⟩
  rw [Iso.inv_hom_id_assoc, tensorHom_def e e, ← rightUnitor_naturality_assoc (δ F A A)]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [rightUnitor_tensor_hom]
  simp only [Category.assoc]
  rw [← rightUnitor_naturality e, whisker_exchange_assoc, unitors_equal]

omit [MonoidalLinear k C] in
include k in
/-- For a linear monoidal functor `F` from a fusion category in characteristic zero such that
every object of the target is a retract of a value of `F`, the functor `X ↦ Hom(F X, 𝟙)` is
represented by a separable algebra, with multiplicative and unital universal morphism. -/
theorem exists_separableAlgebra_of_surjective [CharZero k]
    (hgen : ∀ d : D, ∃ (X : C) (i : d ⟶ F.obj X) (r : F.obj X ⟶ d), i ≫ r = 𝟙 d) :
    ∃ (A : C) (_ : MonObj A) (e : F.obj A ⟶ 𝟙_ D),
      (∀ X : C, Function.Bijective fun g : X ⟶ A => F.map g ≫ e) ∧
        F.map μ[A] ≫ e = δ F A A ≫ (e ⊗ₘ e) ≫ (λ_ (𝟙_ D)).hom ∧
        F.map η[A] ≫ e = Functor.OplaxMonoidal.η F ∧ IsSeparableAlgebra A := by
  have hreg : ActionLinear k D D :=
    { add_actionHomLeft := fun f g m => MonoidalPreadditive.add_whiskerRight f g
      actionHomRight_add := fun c _ _ f g => MonoidalPreadditive.whiskerLeft_add f g
      smul_actionHomLeft := fun r _ _ f m => MonoidalLinear.smul_whiskerRight r f m
      actionHomRight_smul := fun r c _ _ f => MonoidalLinear.whiskerLeft_smul c r f }
  let N := RestrictAlong F D
  have : IsLocallyFinite k N := inferInstanceAs (IsLocallyFinite k D)
  have : IsSemisimple N := inferInstanceAs (IsSemisimple D)
  let m : N := 𝟙_ D
  have ih : ∀ n : N, InternalHom C m n := fun n => (nonempty_internalHom k m n).some
  obtain ⟨rig⟩ := (inferInstance : IsMultitensor k C).rigid
  obtain ⟨Dat, hDat⟩ := exists_averagingDatum_of_charZero k C
  have hgen' : ∀ d : D, ∃ (X : C) (i : d ⟶ F.obj X ⊗ 𝟙_ D) (r : F.obj X ⊗ 𝟙_ D ⟶ d),
      i ≫ r = 𝟙 d := fun d => by
    obtain ⟨X, i, r, hir⟩ := hgen d
    exact ⟨X, i ≫ (ρ_ (F.obj X)).inv, (ρ_ (F.obj X)).hom ≫ r,
      by rw [Category.assoc, Iso.inv_hom_id_assoc, hir]⟩
  obtain ⟨q, hqn, hq⟩ := Ostrik.exists_natural_section_ev k ih fun n => hgen' n
  have hsep := Ostrik.isSeparableAlgebra_endMon_of_natural_section k ih
    (fun U => ⟨Uᘁ, ⟨inferInstance⟩⟩) Dat hDat q hqn hq
  let A : C := (Ostrik.endMon ih).X
  let ev : F.obj A ⊗ 𝟙_ D ⟶ 𝟙_ D := (ih m).ev
  obtain ⟨hg, hmul⟩ := rightUnitor_evaluation F A ev
  refine ⟨A, (Ostrik.endMon ih).mon, (ρ_ (F.obj A)).inv ≫ ev, fun X => ?_, ?_, ?_, hsep⟩
  · have hb : Function.Bijective fun g : X ⟶ A => F.map g ▷ 𝟙_ D ≫ ev :=
      (funext fun g : X ⟶ A => InternalHom.homEquiv_symm_apply (ih m) g) ▸
        ((ih m).homEquiv X).symm.bijective
    simp only [hg] at hb
    refine ⟨fun a b h => hb.1 (congrArg ((ρ_ (F.obj X)).hom ≫ ·) h), fun f => ?_⟩
    obtain ⟨g, hgf⟩ := hb.2 ((ρ_ (F.obj X)).hom ≫ f)
    exact ⟨g, (cancel_epi (ρ_ (F.obj X)).hom).1 hgf⟩
  · have h : F.map μ[(Ostrik.endMon ih).X] ▷ 𝟙_ D ≫ ev =
        (δ F A A ▷ 𝟙_ D ≫ (α_ (F.obj A) (F.obj A) (𝟙_ D)).hom) ≫ F.obj A ◁ ev ≫ ev :=
      InternalHom.comp_ev (ih m) (ih m) (ih m)
    exact (cancel_epi (ρ_ (F.obj (A ⊗ A))).hom).1 ((hg _).symm.trans (h.trans hmul))
  · have h : F.map η[(Ostrik.endMon ih).X] ▷ 𝟙_ D ≫ ev =
        Functor.OplaxMonoidal.η F ▷ 𝟙_ D ≫ (λ_ (𝟙_ D)).hom :=
      InternalHom.unit_ev (ih m)
    refine (cancel_epi (ρ_ (F.obj (𝟙_ C))).hom).1 ((hg _).symm.trans (h.trans ?_))
    rw [unitors_equal, rightUnitor_naturality]

end TensorCat
