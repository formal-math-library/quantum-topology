import Canon.Lemmas.LanglandsSpectral.SL.Proofs.FullyFaithfulLocal
import Canon.Lemmas.SatakeTheory.DerivedFoundations.Shifts
import Canon.Lemmas.SatakeTheory.Existence.Rigidity.Proofs.CrystalBounds
import Canon.Lemmas.SatakeTheory.Tori.DiscreteLines.Proofs.ConnectiveClasses
import Canon.Lemmas.SatakeTheory.Tori.Equivalence.Proofs.ExteriorDetection

/-!
# Values of crystals, tensored with a line

Tensoring with a line keeps the degrees in which the values of a sheaf have no homology, from some
degree on.

## Main results

* `SatakeTheory.Tori.isOrthogonalToConnective_tensorClass`: sheaves orthogonal to the connective ones.
* `SatakeTheory.homologyVanishes_of_line`: crystals.
-/

noncomputable section

universe u

open CategoryTheory InfinityCat DerivedGeometry DerivedGeometry.Prestack SSet LanglandsSpectral
  LanglandsStatement LanglandsTheory Opposite Simplicial

namespace SatakeTheory

variable {k : Type u} [Field k] [CharZero k]

/-- **Tensoring with a line** keeps the sheaves orthogonal to the connective ones. -/
theorem Tori.isOrthogonalToConnective_tensorClass {Y : Prestack k} (l : (connectiveClasses Y)ˣ)
    {N : qcohHo.obj (op Y)} (hN : IsOrthogonalToConnective N) :
    IsOrthogonalToConnective ((tensorClass l.val.1).obj N) := fun C hC => by
  let c : (SheafClasses Y)ˣ := Units.map (connectiveClasses Y).subtype l
  let T := tensorClass ((c⁻¹ : (SheafClasses Y)ˣ) : SheafClasses Y)
  obtain ⟨i⟩ := nonempty_tensorClass_mul_iso (c : SheafClasses Y) (c⁻¹ : (SheafClasses Y)ˣ)
  rw [Units.mul_inv] at i
  obtain ⟨j⟩ := nonempty_tensorClass_one_iso (Y := Y)
  have h : Subsingleton (T.obj C ⟶ N) := hN _ (connectiveHo_tensorClass l.inv.2 hC)
  exact ⟨fun f g => T.map_injective ((cancel_mono ((i ≪≫ j).hom.app N)).1 (h.elim _ _))⟩

variable {P : ClassicalPrestack k} {M N : StableHomotopy (isStableCategory_qcoh P.deRham)}

/-- **Values of crystals**, tensored with a line, have no homology from the same degree on. -/
theorem homologyVanishes_of_line (l : (Tori.connectiveClasses P.deRham)ˣ)
    (h : sheafClass M.as.as = l.val.1 * sheafClass N.as.as)
    {z : (dgPoints P.deRham : SSet.{u + 1}) _⦋0⦌} {n : ℤ} (hN : ∀ m, n ≤ m → ∀ i,
      ((valueTuple _ N.as.as z).obj i).toDGModule.HomologyVanishes m) :
    ∀ i, ((valueTuple _ M.as.as z).obj i).toDGModule.HomologyVanishes n := by
  have hC := isStableCategory_qcoh P.deRham
  have := hC.quasicategory
  have val (F : (QCoh P.deRham : SSet.{u + 1}) _⦋0⦌) (m : ℤ) : ValueVanishes P F z m ↔
      ∀ i, ((valueTuple _ F z).obj i).toDGModule.HomologyVanishes m := by
    unfold ValueVanishes
    rw [tupleOf_sectionValue]
  refine (val _ n).1 ?_
  replace hN m hm := (val _ m).2 (hN m hm)
  obtain ⟨A, t, y, hy, rfl⟩ := exists_point_pathReplacement (isEquivalence_toAnimated k) z
  let q := pathReplacement.proj t
  have key (F : (QCoh P.deRham : SSet.{u + 1}) _⦋0⦌) (m : ℤ) :
      ValueVanishes P F ((dgPointsMap q).app _ y) m ↔
        ∀ a, ((valueTuple _ ((underlyingPullback q).app _ F) y).obj a).toDGModule.HomologyVanishes
          m := by
    unfold ValueVanishes
    rw [tupleOf_sectionValue, valueTuple_pullback]
  obtain ⟨N₁, hN₁⟩ := DerivedFoundations.exists_isShift hC (-n) N.as.as
  replace hN₁ := (hN₁ N₁).2 ⟨Iso.refl _⟩
  let c := Units.map (Tori.connectiveClasses P.deRham).subtype l
  obtain ⟨f, hf, ef⟩ := Tori.exists_tensorClass_eq c
  obtain ⟨i⟩ := Tori.nonempty_tensorClass_obj_iso (h.trans (mul_comm _ _))
  have hM₁ : IsShift _ (-n) M.as.as (f.app _ N₁) := by
    refine IsShift.of_iso hC (?_ ≪≫ i) (Iso.refl _) (hN₁.map fun _ _ => hf.isSuspension_app)
    exact eqToIso (congrArg (fun G : qcohHo.obj (op P.deRham) ⥤ _ => G.obj (hoObj N.as.as)) ef.symm)
  have hv := valueVanishes_iff_of_isShift P (-n) hM₁ ((dgPointsMap q).app _ y) 0
  rw [zero_sub, neg_neg] at hv
  refine hv.1 ((key _ 0).2 fun a => ?_)
  let ψ : Tori.connectiveClasses P.deRham →* Tori.connectiveClasses (pathReplacement t) :=
    ((pullbackClass q).comp (Tori.connectiveClasses P.deRham).subtype).codRestrict _
      fun x => Tori.pullbackClass_mem_connectiveClasses q x.2
  have h₁ : IsOrthogonalToConnective ((sheafPullback q).obj (hoObj N₁)) :=
    (isOrthogonalToConnective_iff_value hy).2 fun a m hm => (key N₁ m).1
      ((valueVanishes_iff_of_isShift P (-n) hN₁ _ m).2 (hN _ (by lia))) a
  have h₂ := Tori.isOrthogonalToConnective_tensorClass (Units.map ψ l) h₁
  obtain ⟨j⟩ := Tori.nonempty_tensorClass_comp_sheafPullback_iso q (c : SheafClasses P.deRham)
  rw [ef] at j
  refine (isOrthogonalToConnective_iff_value hy (M := hoObj _)).1 (fun C hC => ?_) a 0 le_rfl
  exact ((j.app (hoObj N₁)).homToEquiv (Z := C)).subsingleton_congr.2 (h₂ C hC)

end SatakeTheory

end
