import Canon.Lemmas.FurtherProofs.EmergentFermions.Deligne.SuperVector
import Canon.Lemmas.FurtherProofs.EmergentFermions.Model.OfFermion
import Canon.Lemmas.StatementNotions.Supercohomology.Ising.Charge
import Canon.Lemmas.TensorCat.RelativeCenter
import Canon.Lemmas.TensorCat.VecG.SuperLine

/-!
# The lines of super vector spaces

The odd line of super vector spaces is a fermion.  A braided functor from super vector spaces takes
its lines to those of a fermion, and charges are seen by the odd line.

## Main definitions

* `FurtherProofs.EmergentFermions.FermionLines.map`: the images of lines under a braided functor.
* `StatementNotions.superLines`: the lines of super vector spaces.

## Main results

* `StatementNotions.HasCharge.of_fermionLine`: charges are seen by the odd line.
* `StatementNotions.hasCharge_map_iff`: they are the charges for the images of the lines.
-/

universe u v w v' u'

open CategoryTheory MonoidalCategory HigherFusion TensorCat
open FurtherProofs.EmergentFermions (FermionLines sign sign_zero sign_one bit_cases)
open FurtherProofs.MultifusionClassification

namespace FurtherProofs.EmergentFermions

variable {M : Type u} [Category.{v} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]
  [BraidedCategory M] {M' : Type u'} [Category.{v'} M'] [Preadditive M'] [Linear ℂ M']
  [MonoidalCategory M'] [BraidedCategory M']

open Functor.Monoidal in
/-- The images of the lines of a fermion under a braided functor. -/
noncomputable def FermionLines.map (F : FermionLines M) (j : M ⥤ M') [j.Braided] [j.Linear ℂ] :
    FermionLines M' where
  line a := j.obj (F.line a)
  unit := εIso j ≪≫ j.mapIso F.unit
  mul h := μIso j _ _ ≪≫ j.mapIso (F.mul h)
  mul_assoc h₁ h₂ h₃ h₄ := by
    simp only [Iso.trans_hom, μIso_hom, Functor.mapIso_hom, comp_whiskerRight, Category.assoc,
      MonoidalCategory.whiskerLeft_comp, Functor.LaxMonoidal.μ_natural_left_assoc,
      Functor.LaxMonoidal.μ_natural_right_assoc, ← j.map_comp, F.mul_assoc h₁ h₂ h₃ h₄]
    simp
  unit_mul a := by
    simp [← F.unit_mul, Functor.LaxMonoidal.μ_natural_left_assoc]
  mul_unit a := by
    simp [← F.mul_unit, Functor.LaxMonoidal.μ_natural_right_assoc]
  braiding h h' := by
    simp only [Iso.trans_hom, μIso_hom, Functor.mapIso_hom]
    rw [← Functor.LaxBraided.braided_assoc, ← j.map_comp, F.braiding h h', j.map_smul,
      Linear.comp_smul]

end FurtherProofs.EmergentFermions

namespace StatementNotions

/-- The lines of super vector spaces: the unit and the odd line. -/
noncomputable def superLines : FermionLines (SuperVec ℂ).1 :=
  .ofFermion (ψ := SuperVec.fermionLine ℂ) (SuperVec.pointData ℂ).m
    ((VecG.braiding_single_sVec ℂ).trans (neg_one_smul ℂ _).symm)

theorem signHom_fermionLine (k : Type u) [Field k] :
    signHom k (Multiplicative.ofAdd 1) (SuperVec.fermionLine k) = -𝟙 _ :=
  (signHom_neg k _).trans (FurtherProofs.EmergentFermions.parityMap_odd k)

section

variable {k : Type u} [Field k] {D : Type w} [Category.{v} D] [Preadditive D] [MonoidalCategory D]
  [MonoidalPreadditive D] [BraidedCategory D] {j : (SuperVec k).1 ⥤ D} [j.Braided] [j.Additive]
  {s : Multiplicative (ZMod 2)} {V : D}

/-- An object has a charge as soon as its double braiding with the odd line is that sign. -/
theorem HasCharge.of_fermionLine (h : (β_ (j.obj (SuperVec.fermionLine k)) V).hom ≫
    (β_ V (j.obj (SuperVec.fermionLine k))).hom = j.map (signHom k s _) ▷ V) :
    HasCharge j s V := fun e => by
  obtain ⟨J, _, a, π, ι, hd⟩ := (SuperVec.pointData k).decomp_pt e
  have hpt : ∀ b, (β_ (j.obj ((SuperVec.pointData k).pt b)) V).hom ≫
      (β_ V (j.obj ((SuperVec.pointData k).pt b))).hom = j.map (signHom k s _) ▷ V := by
    rintro (_ | _)
    · have hs : signHom k s (𝟙_ (SuperVec k).1) = 𝟙 _ := by
        obtain rfl | rfl := SVec.eq_one_or_eq_ofAdd_one s
        · exact signHom_one k _
        · exact (signHom_neg k _).trans (parity k).unit
      refine ((centralize_unit_left V).of_iso_left (Functor.Monoidal.εIso j)).trans ?_
      exact (id_whiskerRight _ _).symm.trans
        (congrArg (· ▷ V) ((congrArg j.map hs).trans (j.map_id _)).symm)
    · exact h
  have hid (f : j.obj e ⊗ V ⟶ j.obj e ⊗ V) :
      f = ∑ l, j.map (π l) ▷ V ≫ j.map (ι l) ▷ V ≫ f := by
    simp only [← Category.assoc, ← Preadditive.sum_comp, ← comp_whiskerRight, ← j.map_comp,
      ← sum_whiskerRight, ← j.map_sum, hd]
    simp
  rw [hid (_ ≫ _), hid (_ ▷ _)]
  refine Finset.sum_congr rfl fun l _ => congrArg (_ ≫ ·) ?_
  rw [BraidedCategory.braiding_naturality_left_assoc, BraidedCategory.braiding_naturality_right,
    reassoc_of% hpt (a l), ← comp_whiskerRight, ← comp_whiskerRight, ← j.map_comp, ← j.map_comp,
    signHom_naturality]

end

/-- Charges are those for the images of the lines. -/
theorem hasCharge_map_iff {D : Type u} [Category.{v} D] [Preadditive D] [Linear ℂ D]
    [MonoidalCategory D] [MonoidalPreadditive D] [MonoidalLinear ℂ D] [BraidedCategory D]
    {j : (SuperVec ℂ).1 ⥤ D} [j.Braided] [j.Additive] [j.Linear ℂ] {V : D} (e : ZMod 2) :
    (superLines.map j).HasCharge e V ↔ HasCharge j (Multiplicative.ofAdd e) V := by
  have hs : signHom ℂ (Multiplicative.ofAdd e) (superLines.line 1) = sign e • 𝟙 _ := by
    obtain rfl | rfl := bit_cases e
    · rw [sign_zero, one_smul]
      exact signHom_one ℂ _
    · rw [sign_one, neg_one_smul]
      exact signHom_fermionLine ℂ
  have h : j.map (signHom ℂ (Multiplicative.ofAdd e) (superLines.line 1)) = sign e • 𝟙 _ := by
    rw [hs, j.map_smul, j.map_id]
  refine ⟨fun h' => .of_fermionLine ?_, fun h' => ?_⟩
  · replace h' : (β_ V (j.obj (superLines.line 1))).hom ≫ (β_ (j.obj (superLines.line 1)) V).hom =
      sign e • 𝟙 _ := h'
    change (β_ (j.obj (superLines.line 1)) V).hom ≫ (β_ V (j.obj (superLines.line 1))).hom =
      j.map (signHom ℂ _ (superLines.line 1)) ▷ V
    rw [h, ← cancel_mono (β_ (j.obj (superLines.line 1)) V).hom, Category.assoc, h']
    simp
  · refine (h'.symm (superLines.line 1)).trans ?_
    rw [h, MonoidalLinear.whiskerLeft_smul, MonoidalCategory.whiskerLeft_id]
    rfl

end StatementNotions
