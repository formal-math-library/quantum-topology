import Canon.Other.Proofs.FactorizationHomology.Balanced
import Canon.Other.Proofs.Lemmas.Category.Pattern.Slots.TensorList
import Mathlib.CategoryTheory.Limits.Preserves.Basic
import Mathlib.CategoryTheory.Monoidal.Linear

/-!
# Products of lists of discs in each variable

One entry of the tuple varying, the product along a list without repetition which contains it is
linear and cocontinuous.

## Main results

* `Canon.DiscTuple.preservesColimits_update_tensorListFunctor`,
  `Canon.DiscTuple.additive_update_tensorListFunctor`,
  `Canon.DiscTuple.linear_update_tensorListFunctor`
-/

open CategoryTheory Limits MonoidalCategory

noncomputable section

namespace Canon.DiscTuple

universe w v u

variable {A : Type u} [Category.{v} A] {r : ℕ}

/-- An entry which does not vary. -/
def updateEvalConstIso (X : Fin r → A) {i b : Fin r} (h : b ≠ i) :
    update X i ⋙ Pi.eval (fun _ => A) b ≅ (Functor.const A).obj (X b) :=
  NatIso.ofComponents (fun a => eqToIso (by simp [update, h])) fun f => by
    have key {p q x : A} {m : p ⟶ q} (h₁ : p = q) (h₂ : q = x) (h₃ : p = x)
        (hm : m = eqToHom h₁) : m ≫ eqToHom h₂ = eqToHom h₃ ≫ 𝟙 x := by
      subst hm h₁ h₂
      simp
    exact key (by simp [update, h]) (by simp [update, h]) (by simp [update, h]) (dif_neg h)

/-- The varying entry. -/
def updateEvalIso (X : Fin r → A) (i : Fin r) : update X i ⋙ Pi.eval (fun _ => A) i ≅ 𝟭 A :=
  NatIso.ofComponents (fun a => eqToIso (by simp [update])) fun f => by
    have key {p q a a' : A} {g : a ⟶ a'} {m : p ⟶ q} (h₁ : p = a) (h₂ : a' = q) (h₃ : q = a')
        (hm : m = eqToHom h₁ ≫ g ≫ eqToHom h₂) : m ≫ eqToHom h₃ = eqToHom h₁ ≫ g := by
      subst hm h₁ h₂
      simp
    exact key (by simp [update]) (by simp [update]) (by simp [update]) (dif_pos rfl)

variable [MonoidalCategory A]

/-- Products of a list without the varying entry are constant. -/
def tensorListUpdateConstIso (X : Fin r → A) {i : Fin r} : ∀ {L : List (Fin r)}, i ∉ L →
    (update X i ⋙ tensorListFunctor A L ≅ (Functor.const A).obj (tensorList X L))
  | [], _ => NatIso.ofComponents (fun _ => Iso.refl _) fun _ => rfl
  | b :: L, h =>
    NatIso.ofComponents
      (fun a => (updateEvalConstIso X (Ne.symm (List.ne_of_not_mem_cons h))).app a ⊗ᵢ
        (tensorListUpdateConstIso X (List.not_mem_of_not_mem_cons h)).app a)
      fun {a a'} f => by
        have h₁ := (updateEvalConstIso X (Ne.symm (List.ne_of_not_mem_cons h))).hom.naturality f
        have h₂ := (tensorListUpdateConstIso X (List.not_mem_of_not_mem_cons h)).hom.naturality f
        exact (tensorHom_comp_tensorHom _ _ _ _).trans (((congrArg₂ (· ⊗ₘ ·) h₁ h₂).trans
          (congrArg₂ (· ⊗ₘ ·) (Category.comp_id _) (Category.comp_id _))).trans
            (Category.comp_id _).symm)

/-- The varying entry in front. -/
def tensorListUpdateHeadIso (X : Fin r → A) {i : Fin r} {L : List (Fin r)} (h : i ∉ L) :
    update X i ⋙ tensorListFunctor A (i :: L) ≅ tensorRight (tensorList X L) :=
  NatIso.ofComponents
    (fun a => (updateEvalIso X i).app a ⊗ᵢ (tensorListUpdateConstIso X h).app a)
    fun {a a'} f => by
      exact (tensorHom_comp_tensorHom _ _ _ _).trans
        ((congrArg₂ (· ⊗ₘ ·) ((updateEvalIso X i).hom.naturality f)
          (((tensorListUpdateConstIso X h).hom.naturality f).trans (Category.comp_id _))).trans
            ((congrArg (_ ⊗ₘ ·) (Category.comp_id _).symm).trans
              ((tensorHom_comp_tensorHom _ _ _ _).symm.trans
                (congrArg (_ ≫ ·) (tensorHom_id _ _)))))

/-- Another entry in front. -/
def tensorListUpdateConsIso (X : Fin r → A) {i b : Fin r} (L : List (Fin r)) (h : b ≠ i) :
    update X i ⋙ tensorListFunctor A (b :: L) ≅
      (update X i ⋙ tensorListFunctor A L) ⋙ tensorLeft (X b) :=
  NatIso.ofComponents (fun a => (updateEvalConstIso X h).app a ⊗ᵢ Iso.refl _)
    fun {a a'} f => by
      exact (tensorHom_comp_tensorHom _ _ _ _).trans
        ((congrArg₂ (· ⊗ₘ ·) ((updateEvalConstIso X h).hom.naturality f)
          ((Category.comp_id _).trans (Category.id_comp _).symm)).trans
            ((tensorHom_comp_tensorHom _ _ _ _).symm.trans
              (congrArg (_ ≫ ·) (id_tensorHom _ _))))

/-- The product along a list with the entry once is cocontinuous in it. -/
theorem preservesColimits_update_tensorListFunctor
    [∀ X : A, PreservesColimitsOfSize.{v, v} (tensorLeft X)]
    [∀ X : A, PreservesColimitsOfSize.{v, v} (tensorRight X)] (X : Fin r → A) {i : Fin r} :
    ∀ {L : List (Fin r)}, L.Nodup → i ∈ L →
      PreservesColimitsOfSize.{v, v} (update X i ⋙ tensorListFunctor A L)
  | b :: L, hL, hi => by
    rcases eq_or_ne b i with rfl | h
    · exact preservesColimits_of_natIso (tensorListUpdateHeadIso X (List.nodup_cons.1 hL).1).symm
    · have := preservesColimits_update_tensorListFunctor X (List.nodup_cons.1 hL).2
        ((List.mem_cons.1 hi).resolve_left h.symm)
      exact preservesColimits_of_natIso (tensorListUpdateConsIso X L h).symm

variable [Preadditive A] [MonoidalPreadditive A]

/-- The product along a list with the entry once is additive in it. -/
theorem additive_update_tensorListFunctor (X : Fin r → A) {i : Fin r} :
    ∀ {L : List (Fin r)}, L.Nodup → i ∈ L → (update X i ⋙ tensorListFunctor A L).Additive
  | b :: L, hL, hi => by
    rcases eq_or_ne b i with rfl | h
    · exact Functor.additive_of_iso (tensorListUpdateHeadIso X (List.nodup_cons.1 hL).1).symm
    · have := additive_update_tensorListFunctor X (List.nodup_cons.1 hL).2
        ((List.mem_cons.1 hi).resolve_left h.symm)
      exact Functor.additive_of_iso (tensorListUpdateConsIso X L h).symm

/-- The product along a list with the entry once is linear in it. -/
theorem linear_update_tensorListFunctor (k : Type w) [CommRing k] [Linear k A] [MonoidalLinear k A]
    (X : Fin r → A) {i : Fin r} : ∀ {L : List (Fin r)} (hL : L.Nodup) (hi : i ∈ L),
      haveI := additive_update_tensorListFunctor X hL hi
      (update X i ⋙ tensorListFunctor A L).Linear k
  | b :: L, hL, hi => by
    have := additive_update_tensorListFunctor X hL hi
    rcases eq_or_ne b i with rfl | h
    · exact Functor.linear_of_iso k (tensorListUpdateHeadIso X (List.nodup_cons.1 hL).1).symm
    · have := additive_update_tensorListFunctor X (List.nodup_cons.1 hL).2
        ((List.mem_cons.1 hi).resolve_left h.symm)
      have := linear_update_tensorListFunctor k X (List.nodup_cons.1 hL).2
        ((List.mem_cons.1 hi).resolve_left h.symm)
      exact Functor.linear_of_iso k (tensorListUpdateConsIso X L h).symm

end Canon.DiscTuple

end
