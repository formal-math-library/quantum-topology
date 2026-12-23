import Canon.Lemmas.SatakeTheory.CoarseFunctor.Cover.Coordinates
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Powers.AltExact
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Powers.SymmetricMaps

/-!
# Bounds on the powers of a family of coordinates

Let a finite family of coordinates be given in a closed symmetric monoidal triangulated category,
and a class of objects that is stable under internal homomorphisms from the members of the family.
If the maps from some power of the smallest member to this class vanish on the largest member, then
some exterior power of the largest member and some symmetric power of the smallest one have no
internal homomorphisms to the class.

## Main results

* `SatakeTheory.CoarseFunctor.CoordinateFamily.exists_isZero_altPow`: the exterior powers.
* `SatakeTheory.CoarseFunctor.CoordinateFamily.exists_isZero_symPow`: the symmetric powers.
-/

universe v u

open CategoryTheory Limits MonoidalCategory BraidRep Pretriangulated

noncomputable section

namespace SatakeTheory.CoarseFunctor

section Classes

variable {D : Type u} [Category.{v} D] [MonoidalCategory D] [MonoidalClosed D]
  {P : ObjectProperty D} [P.IsStableUnderRetracts] {C : D}

/-- A class that is stable under internal homomorphisms from an object is stable under those from
its tensor powers. -/
theorem prop_ihom_tensorPow_obj (hC : ∀ N, P N → P ((ihom C).obj N)) (n : ℕ) {N : D} (hN : P N) :
    P ((ihom (tensorPow C n)).obj N) := by
  induction n generalizing N with
  | zero => exact P.prop_of_iso (MonoidalClosed.unitNatIso.app N) hN
  | succ n ih => exact P.prop_of_iso ((ihomTensor C (tensorPow C n)).symm.app N) (ih (hC N hN))

variable [Preadditive D] [SymmetricCategory D] [Linear ℚ D] [IsIdempotentComplete D]

/-- A class that is stable under internal homomorphisms from an object is stable under those from
its symmetric and exterior powers. -/
theorem prop_ihom_charPow_obj (hC : ∀ N, P N → P ((ihom C).obj N)) (χ : ℤˣ →* ℤˣ) (n : ℕ) {N : D}
    (hN : P N) : P ((ihom (charPow χ C n)).obj N) :=
  let r : Retract (charPow χ C n) (tensorPow C n) :=
    ⟨charPow.ι χ C n, charPow.π χ C n, charPow.ι_π χ C n⟩
  P.prop_of_retract ((r.op.map MonoidalClosed.internalHom).map ((evaluation _ _).obj N))
    (prop_ihom_tensorPow_obj hC n hN)

omit [P.IsStableUnderRetracts] in
/-- If all maps from a power to a class of objects vanish, so do the internal homomorphisms. -/
theorem DiesOnPower.isZero_ihom [HasZeroObject D] {G : ObjectProperty D} {χ : ℤˣ →* ℤˣ} {n : ℕ}
    (h : DiesOnPower P χ (𝟙 C) n) (hG : ∀ Y, (∀ Z, G Z → ∀ f : Z ⟶ Y, f = 0) → IsZero Y)
    (hP : ∀ Z, G Z → ∀ N, P N → P ((ihom Z).obj N)) {N : D} (hN : P N) :
    IsZero ((ihom (charPow χ C n)).obj N) := by
  refine hG _ fun Z hZ f => ?_
  have h₁ := h _ (hP Z hZ N hN) (MonoidalClosed.curry ((β_ Z _).hom ≫ MonoidalClosed.uncurry f))
  rw [tensorPowMap_id, Category.id_comp] at h₁
  have h₂ := curry_eq_zero_iff.1 ((cancel_epi (charPow.π χ C n)).1 (h₁.trans comp_zero.symm))
  rw [← MonoidalClosed.curry_uncurry f, curry_eq_zero_iff, ← cancel_epi (β_ Z _).hom, h₂, comp_zero]

end Classes

namespace CoordinateFamily

variable {D : Type u} [Category.{v} D] [HasShift D ℤ] [HasZeroObject D] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [MonoidalCategory D]
  [SymmetricCategory D] [Linear ℚ D] [IsIdempotentComplete D] [MonoidalPreadditive D]
  [MonoidalClosed D] [∀ M : D, (tensorRight M).CommShift ℤ]
  [∀ M : D, (tensorRight M).IsTriangulated] {ι : Type*} [DecidableEq ι] [Fintype ι]
  (F : CoordinateFamily D ι) (hid : ∀ I, F.res (Finset.Subset.refl I) = 𝟙 _)
  (hcomp : ∀ {I J K : Finset ι} (h : I ⊆ J) (h' : J ⊆ K), F.res h' ≫ F.res h = F.res (h.trans h'))
  (hN : ∀ a b, NoNegativeMaps (tensorPow (F.obj Finset.univ) a) (tensorPow (F.obj ∅) b))
  (hD : ∀ {i : ι} {I : Finset ι} (_ : i ∉ I) (K : D),
    (∀ Y, HasSection (F.coeff (Finset.mem_insert_self i I)) Y → ∀ f : K ⟶ Y, f = 0) → IsZero K)
  {G P : ObjectProperty D} [P.IsStableUnderRetracts] (hF : ∀ I, G (F.obj I))
  (hG : ∀ Y, (∀ Z, G Z → ∀ f : Z ⟶ Y, f = 0) → IsZero Y)
  (hP : ∀ Z, G Z → ∀ N, P N → P ((ihom Z).obj N))
  {w : ℕ} (hw : ∀ N, P N → ∀ f : tensorPow (F.obj ∅) (w + 1) ⟶ N,
    tensorPowMap (F.res (Finset.empty_subset Finset.univ)) (w + 1) ≫ f = 0)

include hid hcomp hN hD hF hG hP hw in
/-- **Bounds on exterior powers** of the largest member. -/
theorem exists_isZero_altPow :
    ∃ r, ∀ N, P N → IsZero ((ihom (altPow (F.obj Finset.univ) (r + 1))).obj N) := by
  suffices h : ∀ I : Finset ι, ∃ m,
      DiesOnPower P (MonoidHom.id _) (F.res (Finset.subset_univ I)) (m + 1) by
    obtain ⟨r, hr⟩ := h Finset.univ
    exact ⟨r, fun N hN => (hid _ ▸ hr).isZero_ihom hG hP hN⟩
  intro I
  induction I using Finset.induction_on with
  | empty => exact ⟨w, fun N hN f => hw N hN _⟩
  | insert i I hi ih =>
    obtain ⟨m, hm⟩ := ih
    obtain ⟨δ, hT⟩ := F.exists_distinguished hi
    obtain ⟨e, ε, hK⟩ := exists_distinguished_altPow hT (hD hi) m
    exact ⟨m + 1 + m, .of_cofibre hT (fun _ _ => BuiltFrom.noNegativeMaps
      (fun _ _ h => ⟨_, _, F.exists_distinguished h⟩) hN) hK (.charPow_built _ _ _)
      (fun N hN => prop_ihom_charPow_obj (hP _ (hF I)) _ _ hN)
      (fun N hN => prop_ihom_tensorPow_obj (hP _ (hF _)) _ hN) ((hcomp _ _).symm ▸ hm)⟩

include hid hcomp hN hD hF hG hP hw in
/-- **Bounds on symmetric powers** of the smallest member. -/
theorem exists_isZero_symPow [P.IsStableUnderShift ℤ] :
    ∃ s, ∀ N, P N → IsZero ((ihom (symPow (F.obj ∅) (s + 1))).obj N) := by
  suffices h : ∀ I : Finset ι, ∃ m, DiesOnPower P 1 (F.res (Finset.empty_subset I)) (m + 1) by
    obtain ⟨s, hs⟩ := h ∅
    exact ⟨s, fun N hN => (hid _ ▸ hs).isZero_ihom hG hP hN⟩
  intro I
  induction hn : (Finset.univ \ I).card generalizing I with
  | zero =>
    obtain rfl : I = Finset.univ := by
      rwa [Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset, Finset.univ_subset_iff] at hn
    exact ⟨w, fun N hN f => hw N hN _⟩
  | succ n ih =>
    obtain ⟨i, hi⟩ := Finset.card_pos.1 (n.succ_pos.trans_eq hn.symm)
    have hi := (Finset.mem_sdiff.1 hi).2
    obtain ⟨m, hm⟩ := ih (insert i I) (by
      rw [Finset.sdiff_insert, Finset.card_erase_of_mem (by simpa using hi), hn,
        Nat.add_sub_cancel])
    obtain ⟨δ, hT⟩ := F.exists_distinguished hi
    exact ⟨m + 1 + m, .of_fibre (comp_distTriang_mor_zero₁₂ _ hT) (isSymExact_of_detect hT (hD hi))
      (BuiltFrom.noNegativeMaps (fun _ _ h => ⟨_, _, F.exists_distinguished h⟩) hN
        (.charPow_built _ _ _) (.tensor_built (.charPow_built _ _ _) (.charPow_built _ _ _))
        1 one_pos)
      (fun N hN => prop_ihom_charPow_obj (hP _ (hF _)) _ _ (P.le_shift (-1 : ℤ) _ hN))
      (fun N hN => prop_ihom_charPow_obj (hP _ (hF _)) _ _ hN) ((hcomp _ _).symm ▸ hm)⟩

end CoordinateFamily

end SatakeTheory.CoarseFunctor

end
