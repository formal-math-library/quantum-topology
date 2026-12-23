import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TwoKacMoody.Action.Basic
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Prod

/-!
# Inverting comparisons in a category of modules

In a category of modules the comparison of index `n` is one linear map, from `E F M` and
`(-n)₊` copies of `M` to `F E M` and `n₊` copies of `M`. If it is bijective, the blocks of its
inverse are entries that invert the comparison.

## Main statements

* `Canon.TwoKacMoody.Action.exists_isInverse_of_bijective`: entries of an inverse exist.
-/

noncomputable section

open CategoryTheory
open scoped ModuleCat.Algebra

namespace Canon.TwoKacMoody.Action

open SignedIndex

universe u v w z

variable {k : Type z} [CommRing k] {B : Type v} [Ring B] [Algebra k B] {I : Type u}
  (A : Action k (ModuleCat.{w} B) I)

/-- If the comparison of index `n` at a module is bijective, some entries invert it. -/
theorem exists_isInverse_of_bijective (n : ℤ) (i : I) (M : ModuleCat.{w} B)
    (h : Function.Bijective fun p : (A.G (pos i)).obj ((A.G (neg i)).obj M) ×
        (Fin (-n).toNat → M) =>
      ((A.sigma i i M).hom p.1 + ∑ m : Fin (-n).toNat, (A.dottedUnit i m M).hom (p.2 m),
        fun m : Fin n.toNat => (A.dottedCounit i m M).hom p.1)) :
    ∃ e : A.Entries i M, IsInverse n e := by
  classical
  set a := (-n).toNat with ha
  set b := n.toNat with hb
  let L : (↥((A.G (pos i)).obj ((A.G (neg i)).obj M)) × (Fin a → M)) →ₗ[B]
      ↥((A.G (neg i)).obj ((A.G (pos i)).obj M)) × (Fin b → M) :=
    LinearMap.coprod ((A.sigma i i M).hom.prod (LinearMap.pi fun m => (A.dottedCounit i m M).hom))
      ((∑ m : Fin a, (A.dottedUnit i m M).hom ∘ₗ LinearMap.proj m).prod 0)
  have hL : ∀ p, L p = ((A.sigma i i M).hom p.1 +
      ∑ m : Fin a, (A.dottedUnit i m M).hom (p.2 m),
      fun m : Fin b => (A.dottedCounit i m M).hom p.1) := fun p => by
    ext <;> simp [L]
  let E := LinearEquiv.ofBijective L (by rw [show ⇑L = _ from funext hL]; exact h)
  have hE : ∀ p, E p = L p := fun _ => rfl
  let e : A.Entries i M :=
    { crossInv := ModuleCat.ofHom
        (LinearMap.fst B _ _ ∘ₗ E.symm.toLinearMap ∘ₗ LinearMap.inl B _ _)
      cupInv := fun m => if hm : m < b then ModuleCat.ofHom (LinearMap.fst B _ _ ∘ₗ
          E.symm.toLinearMap ∘ₗ LinearMap.inr B _ _ ∘ₗ LinearMap.single B (fun _ => M) ⟨m, hm⟩)
        else 0
      capInv := fun m => if hm : m < a then ModuleCat.ofHom (LinearMap.proj ⟨m, hm⟩ ∘ₗ
          LinearMap.snd B _ _ ∘ₗ E.symm.toLinearMap ∘ₗ LinearMap.inl B _ _)
        else 0 }
  have hcross : ∀ y, e.crossInv.hom y = (E.symm (y, 0)).1 := fun _ => rfl
  have hcup : ∀ m : Fin b, ∀ w, (e.cupInv m).hom w = (E.symm (0, Pi.single m w)).1 := fun m w => by
    simp [e]
  have hcap : ∀ m : Fin a, ∀ y, (e.capInv m).hom y = (E.symm (y, 0)).2 m := fun m y => by
    simp [e]
  have hright : ∀ y, L (E.symm y) = y := fun y => E.apply_symm_apply y
  have hempty_a : ∀ m : ℕ, (m : ℤ) < n → IsEmpty (Fin a) := fun m hm =>
    ⟨fun c => by have := c.2; omega⟩
  refine ⟨e, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- hom_inv
    refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    have key : x = (E.symm (L (x, 0))).1 := by rw [← hE, E.symm_apply_apply]
    conv_rhs => rw [ModuleCat.hom_id, LinearMap.id_apply, key, hL]
    simp only [ModuleCat.hom_add, ModuleCat.hom_sum, ModuleCat.hom_comp, LinearMap.add_apply,
      LinearMap.sum_apply, LinearMap.comp_apply, Finset.sum_range, map_zero, Pi.zero_apply,
      Finset.sum_const_zero, add_zero, ← hb]
    rw [hcross]
    simp only [hcup]
    rw [← Prod.fst_sum, ← Prod.fst_add, ← map_sum, ← map_add]
    refine congrArg (fun z => (E.symm z).1) ?_
    ext1
    · simp [Prod.fst_sum]
    · simp [Prod.snd_sum, Finset.univ_sum_single]
  · -- inv_hom
    refine ModuleCat.hom_ext (LinearMap.ext fun y => ?_)
    have key := congrArg Prod.fst ((hL (E.symm (y, 0))).symm.trans (hright (y, 0)))
    simp only [ModuleCat.hom_add, ModuleCat.hom_sum, ModuleCat.hom_comp, LinearMap.add_apply,
      LinearMap.sum_apply, LinearMap.comp_apply, Finset.sum_range, ← ha, ModuleCat.hom_id,
      LinearMap.id_apply]
    rw [hcross]
    simp only [hcap]
    exact key
  · intro m hm
    refine ModuleCat.hom_ext (LinearMap.ext fun y => ?_)
    have key := congrArg Prod.snd ((hL (E.symm (y, 0))).symm.trans (hright (y, 0)))
    have := congrFun key ⟨m, by omega⟩
    simpa [hcross] using this
  · intro m hm
    have := hempty_a m hm
    refine ModuleCat.hom_ext (LinearMap.ext fun w => ?_)
    have key := congrArg Prod.fst ((hL (E.symm (0, Pi.single (⟨m, by omega⟩ : Fin b) w))).symm.trans
      (hright _))
    simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero] at key
    rw [ModuleCat.hom_comp, LinearMap.comp_apply,
      show (e.cupInv m).hom w = _ from hcup ⟨m, by omega⟩ w]
    exact key
  · intro m l hm hl
    refine ModuleCat.hom_ext (LinearMap.ext fun w => ?_)
    have key := congrFun (congrArg Prod.snd
      ((hL (E.symm (0, Pi.single (⟨m, by omega⟩ : Fin b) w))).symm.trans (hright _)))
      ⟨l, by omega⟩
    rw [ModuleCat.hom_comp, LinearMap.comp_apply,
      show (e.cupInv m).hom w = _ from hcup ⟨m, by omega⟩ w]
    refine key.trans ?_
    split_ifs with hml
    · subst hml; simp
    · simp [Fin.ext_iff, Ne.symm hml]
  · intro m hm
    refine ModuleCat.hom_ext (LinearMap.ext fun w => ?_)
    have hm' : m < a := by omega
    have : IsEmpty (Fin b) := ⟨fun c => by have := c.2; omega⟩
    have key : E.symm ((A.dottedUnit i m M).hom w, 0) = (0, Pi.single (⟨m, hm'⟩ : Fin a) w) := by
      rw [E.symm_apply_eq, hE, hL]
      refine Prod.ext ?_ (Subsingleton.elim _ _)
      simp [Pi.single_apply, apply_ite]
    simp [hcross, key]
  · intro m hm
    refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    have hm' : m < a := by omega
    have : IsEmpty (Fin b) := ⟨fun c => by have := c.2; omega⟩
    have key : E.symm ((A.sigma i i M).hom x, 0) = (x, 0) := by
      rw [E.symm_apply_eq, hE, hL]
      exact Prod.ext (by simp) (Subsingleton.elim _ _)
    rw [ModuleCat.hom_comp, LinearMap.comp_apply,
      show (e.capInv m).hom _ = _ from hcap ⟨m, hm'⟩ _, key]
    simp
  · intro m l hm hl
    refine ModuleCat.hom_ext (LinearMap.ext fun w => ?_)
    have hm' : m < a := by omega
    have : IsEmpty (Fin b) := ⟨fun c => by have := c.2; omega⟩
    have key : E.symm ((A.dottedUnit i m M).hom w, 0) = (0, Pi.single (⟨m, hm'⟩ : Fin a) w) := by
      rw [E.symm_apply_eq, hE, hL]
      refine Prod.ext ?_ (Subsingleton.elim _ _)
      simp [Pi.single_apply, apply_ite]
    rw [ModuleCat.hom_comp, LinearMap.comp_apply,
      show (e.capInv l).hom _ = _ from hcap ⟨l, by omega⟩ _, key]
    split_ifs with hml
    · subst hml; simp
    · simp [Fin.ext_iff, Ne.symm hml]
  · intro m hm
    exact dif_neg (by omega)
  · intro m hm
    exact dif_neg (by omega)

end Canon.TwoKacMoody.Action

end
