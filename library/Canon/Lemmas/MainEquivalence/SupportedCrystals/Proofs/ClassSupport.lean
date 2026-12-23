import Canon.Lemmas.MainEquivalence.CasselmanShalika.Proofs.ReachedSupport
import Canon.Lemmas.MainEquivalence.SupportedCrystals.Proofs.FieldSupport
import Canon.Lemmas.MainEquivalence.SupportedCrystals.Proofs.JointLifts
import Canon.Lemmas.SatakeTheory.Existence.Rigidity.Proofs.ChainUnits

/-!
# Classes of crystals that vanish at a point

A class of crystals on a prestack in groupoids vanishes at a point if it does so at an extension of
the point over a field.  The pullback of a class vanishes at a point exactly when the class does so
at the image, and a product vanishes where a factor does.

## Main definitions and results

* `MainEquivalence.VanishesAt`: classes of crystals that vanish at a point.
* `MainEquivalence.vanishesAt_pullbackClass_iff`: pullbacks.
* `MainEquivalence.VanishesAt.prod`: products.
* `MainEquivalence.isZeroAtFields_iff_vanishesAt`: crystals that vanish at points over fields.
* `MainEquivalence.IsZeroAtFields.of_retract`: retracts of such crystals.
-/

universe u

open CategoryTheory Simplicial SSet DerivedGeometry InfinityCat LanglandsStatement
  LanglandsSpectral LanglandsTheory SatakeTheory
open DerivedGeometry.ClassicalPrestack (deRhamMap)
open DerivedGeometry.Prestack hiding deRhamMap
open SatakeTheory.OneLabel (ZeroOver mem_zeroCrystals_iff zeroOver_crystalPullback)

noncomputable section

namespace MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {P Q : ClassicalPrestack k}

/-- A class of crystals **vanishes at a point** if it does so at an extension over a field. -/
def VanishesAt (s : SheafClasses P.deRham) (a : P.obj) : Prop :=
  ∃ b, IsField (P.p.obj b) ∧ Nonempty (a ⟶ b) ∧ ∀ M : (QCoh P.deRham : SSet.{u + 1}) _⦋0⦌,
    sheafClass M = s → ZeroOver {c | Nonempty (b ⟶ c)} (hoObj M)

variable {s : SheafClasses P.deRham} {a b : P.obj}

/-- Classes vanish at a point if they do at an extension. -/
theorem VanishesAt.of_hom (h : VanishesAt s b) (f : a ⟶ b) : VanishesAt s a := by
  obtain ⟨c, hc, ⟨g⟩, h⟩ := h
  exact ⟨c, hc, ⟨f ≫ g⟩, h⟩

/-- **Pullbacks vanish** at a point exactly when the class does so at the image. -/
theorem vanishesAt_pullbackClass_iff (Φ : Q.toBasedCategory ⥤ᵇ P.toBasedCategory) {a : Q.obj} :
    VanishesAt (pullbackClass (deRhamMap Φ) s) a ↔ VanishesAt s (Φ.obj a) := by
  refine ⟨fun ⟨b, hb, ⟨f⟩, h⟩ => ?_, fun ⟨b, hb, ⟨f⟩, h⟩ => ?_⟩
  · refine ⟨Φ.obj b, (Φ.w_obj b).symm ▸ hb, ⟨Φ.map f⟩, fun M hM => ?_⟩
    have h := h _ ((pullbackClass_sheafClass (deRhamMap Φ) M).symm.trans
      (congrArg (pullbackClass (deRhamMap Φ)) hM))
    exact fun y ⟨g⟩ => SatakeTheory.MainEquivalence.zeroOver_reached (M := hoObj M) Φ
      (O := {c | Nonempty (b ⟶ c)}) (fun g ⟨i⟩ => ⟨i ≫ g⟩) h y ⟨b, ⟨𝟙 b⟩, ⟨g⟩⟩
  · obtain ⟨c, g, e, i, -⟩ := exists_hom_obj f
    obtain ⟨M, hM⟩ := exists_sheafClass_eq s
    refine ⟨c, (e.trans (Φ.w_obj c)) ▸ hb, ⟨g⟩, fun N hN => ?_⟩
    obtain ⟨j⟩ := sheafClass_eq_iff.1 (((pullbackClass_sheafClass (deRhamMap Φ) M).symm.trans
      (congrArg (pullbackClass (deRhamMap Φ)) hM)).trans hN.symm)
    exact (zeroOver_crystalPullback (F := Φ) (O := {x | Nonempty (b ⟶ x)})
      (O' := {x | Nonempty (c ⟶ x)}) (fun x ⟨l⟩ => ⟨i ≫ Φ.map l⟩) (h M hM)).of_iso j

/-- **Products vanish** where a factor does. -/
theorem VanishesAt.prod {ι : Type*} [Fintype ι] {s : ι → SheafClasses P.deRham} {i : ι}
    (h : VanishesAt (s i) a) : VanishesAt (∏ i, s i) a := by
  classical
  obtain ⟨b, hb, f, h⟩ := h
  obtain ⟨M, hM⟩ := exists_sheafClass_eq (s i)
  exact ⟨b, hb, f, fun N hN => zeroOver_of_sheafClass_eq_mul (O := {c | Nonempty (b ⟶ c)})
    (fun g ⟨i⟩ => ⟨i ≫ g⟩) (hN.trans ((Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm.trans
      (congrArg (· * _) hM.symm))) (h M hM)⟩

/-- Crystals vanish at points over fields exactly when their classes do. -/
theorem isZeroAtFields_iff_vanishesAt {O : Set P.obj} {M : (QCoh P.deRham : SSet.{u + 1}) _⦋0⦌} :
    IsZeroAtFields O M ↔ ∀ a ∈ O, IsField (P.p.obj a) → VanishesAt (sheafClass M) a := by
  refine forall₃_congr fun a _ _ => exists_congr fun b => and_congr_right fun _ =>
    and_congr_right fun _ => ⟨fun h N hN => ?_, fun h => (mem_zeroCrystals_iff (M := hoObj M)).2
      (h M rfl)⟩
  obtain ⟨i⟩ := sheafClass_eq_iff.1 hN
  exact ((mem_zeroCrystals_iff (M := hoObj M)).1 h).of_iso i.symm

/-- **Retracts vanish** at the points over fields at which a crystal does. -/
theorem IsZeroAtFields.of_retract {O : Set P.obj} {M N : (QCoh P.deRham : SSet.{u + 1}) _⦋0⦌}
    (h : IsZeroAtFields O N) (r : Retract (hoObj M) (hoObj N)) : IsZeroAtFields O M :=
  fun a ha ha' => (h a ha ha').imp fun _ ⟨hb, f, h⟩ => ⟨hb, f,
    (mem_zeroCrystals_iff (M := hoObj M)).2 fun y hy n => forall_valueTuple_of_retract r y
      (fun K => K.HomologyVanishes n) (fun g g' hg hK => .of_maps g g' hg hK)
        ((mem_zeroCrystals_iff (M := hoObj N)).1 h y hy n)⟩

end MainEquivalence

end
