import Canon.Other.Proofs.Lemmas.Combinatorics.SurfaceWord.Standard
import Mathlib.GroupTheory.FreeGroup.IsFreeGroup
import Mathlib.GroupTheory.PresentedGroup
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Surface groups are not free

A free group lifts every homomorphism along a surjection. The relator of a surface group of
positive genus, orientable or not, is nontrivial in a central extension of a quotient that it
satisfies, so such a group is not free.

## Main results

* `Canon.SurfaceWord.eq_zero_of_mulEquiv_orientableWord`
* `Canon.SurfaceWord.not_mulEquiv_squaresWord`
-/

namespace Canon.SurfaceWord

open scoped commutatorElement

variable {G : Type*} [Group G] [IsFreeGroup G]

/-- Values satisfying the relator downstairs have lifts satisfying it upstairs, when the group is
free. -/
private theorem exists_lift {σ P Q : Type*} [Group P] [Group Q] {r : FreeGroup σ}
    (e : G ≃* PresentedGroup {r}) (π : P →* Q) (hπ : Function.Surjective π) (f : σ → Q)
    (hf : FreeGroup.lift f r = 1) :
    ∃ f' : σ → P, (∀ i, π (f' i) = f i) ∧ FreeGroup.lift f' r = 1 := by
  let φ : G →* Q := (PresentedGroup.toGroup (f := f) (rels := {r})
    fun _ h => by rwa [Set.mem_singleton_iff.1 h]).comp e.toMonoidHom
  let ψ : G →* P := IsFreeGroup.lift fun i => Function.surjInv hπ (φ (IsFreeGroup.of i))
  have hψ : π.comp ψ = φ := IsFreeGroup.ext_hom fun i => by
    simp [ψ, Function.surjInv_eq hπ]
  refine ⟨fun i => ψ (e.symm (PresentedGroup.of i)), fun i => ?_, ?_⟩
  · rw [← MonoidHom.comp_apply, hψ]
    simp [φ]
  · have h : FreeGroup.lift (fun i => ψ (e.symm (PresentedGroup.of i))) =
        (ψ.comp e.symm.toMonoidHom).comp (PresentedGroup.mk {r}) :=
      FreeGroup.ext_hom _ _ fun i => by simp [PresentedGroup.of]
    rw [h, MonoidHom.comp_apply, PresentedGroup.mk_eq_one_iff.2
      (Subgroup.subset_normalClosure (Set.mem_singleton r)), map_one]

/-- If the group of a product of `g` commutators is free then `g` is zero. -/
theorem eq_zero_of_mulEquiv_orientableWord {g : ℕ}
    (e : G ≃* PresentedGroup {orientableWord g}) : g = 0 := by
  rcases g with _ | g
  · rfl
  exfalso
  set Z := Subgroup.center (DihedralGroup 4)
  let a : DihedralGroup 4 := .sr 0
  let b : DihedralGroup 4 := .r 1
  let x : Fin (g + 1) × Fin 2 → DihedralGroup 4 := fun p =>
    if p.1 = 0 then ![a, b] p.2 else 1
  have hprod : ∀ {P : Type} [Group P] (f : Fin (g + 1) × Fin 2 → P),
      (∀ i : Fin (g + 1), i ≠ 0 → ⁅f (i, 0), f (i, 1)⁆ = 1) →
        FreeGroup.lift f (orientableWord (g + 1)) = ⁅f (0, 0), f (0, 1)⁆ := by
    intro P _ f hf
    rw [orientableWord, map_list_prod, List.map_ofFn, List.ofFn_succ, List.prod_cons]
    have : (List.ofFn fun i : Fin g => (FreeGroup.lift f ∘ fun i : Fin (g + 1) =>
        ⁅FreeGroup.of (i, (0 : Fin 2)), FreeGroup.of (i, (1 : Fin 2))⁆) i.succ).prod = 1 :=
      List.prod_eq_one fun p hp => by
        obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hp
        simpa [map_commutatorElement] using hf i.succ (Fin.succ_ne_zero i)
    rw [this, mul_one]
    simp [map_commutatorElement]
  have hab : ⁅a, b⁆ ≠ 1 ∧ ⁅a, b⁆ ∈ Z := by
    refine ⟨by decide, Subgroup.mem_center_iff.2 ?_⟩
    decide
  have hx : ∀ i : Fin (g + 1), i ≠ 0 → x (i, 0) = 1 ∧ x (i, 1) = 1 := fun i hi => by simp [x, hi]
  obtain ⟨f', hf', hr⟩ := exists_lift e (QuotientGroup.mk' Z) (QuotientGroup.mk'_surjective Z)
    (fun p => QuotientGroup.mk' Z (x p)) (by
      rw [hprod (fun p => QuotientGroup.mk' Z (x p))
        (fun i hi => by simp [hx i hi])]
      exact (map_commutatorElement _ a b).symm.trans ((QuotientGroup.eq_one_iff _).2 hab.2))
  -- central factors do not change a commutator
  have hcomm : ∀ u v z w : DihedralGroup 4, z ∈ Z → w ∈ Z → ⁅u * z, v * w⁆ = ⁅u, v⁆ := by
    intro u v z w hz hw
    have hz' := Subgroup.mem_center_iff.1 hz
    have hw' := Subgroup.mem_center_iff.1 hw
    revert u v z w
    decide
  have hlift : ∀ i : Fin (g + 1), ⁅f' (i, 0), f' (i, 1)⁆ = ⁅x (i, 0), x (i, 1)⁆ := fun i => by
    have h : ∀ j, ∃ z ∈ Z, f' (i, j) = x (i, j) * z := fun j =>
      ⟨(x (i, j))⁻¹ * f' (i, j), QuotientGroup.eq.1 (hf' (i, j)).symm,
        (mul_inv_cancel_left _ _).symm⟩
    obtain ⟨z, hz, h0⟩ := h 0
    obtain ⟨w, hw, h1⟩ := h 1
    rw [h0, h1, hcomm _ _ _ _ hz hw]
  rw [hprod f' fun i hi => by rw [hlift, (hx i hi).1, (hx i hi).2, commutatorElement_self],
    hlift] at hr
  exact hab.1 hr

/-- The group of a product of `k ≥ 1` squares is not free. -/
theorem not_mulEquiv_squaresWord {k : ℕ} (hk : 1 ≤ k) :
    IsEmpty (G ≃* PresentedGroup {squaresWord k}) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
  refine ⟨fun e => ?_⟩
  let π : Multiplicative (ZMod 4) →* Multiplicative (ZMod 2) :=
    AddMonoidHom.toMultiplicative (ZMod.castHom (show 2 ∣ 4 by norm_num) (ZMod 2)).toAddMonoidHom
  let f : Fin (k + 1) → Multiplicative (ZMod 2) := fun i =>
    if i = 0 then Multiplicative.ofAdd 1 else 1
  have hprod : ∀ {P : Type} [Group P] (u : Fin (k + 1) → P),
      (∀ i : Fin (k + 1), i ≠ 0 → u i ^ 2 = 1) →
        FreeGroup.lift u (squaresWord (k + 1)) = u 0 ^ 2 := by
    intro P _ u hu
    rw [squaresWord, map_list_prod, List.map_ofFn, List.ofFn_succ, List.prod_cons]
    have : (List.ofFn fun i : Fin k => (FreeGroup.lift u ∘ fun i : Fin (k + 1) =>
        FreeGroup.of i ^ 2) i.succ).prod = 1 :=
      List.prod_eq_one fun p hp => by
        obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hp
        simpa using hu i.succ (Fin.succ_ne_zero i)
    rw [this, mul_one]
    simp
  have hsq : ∀ z : Multiplicative (ZMod 2), z ^ 2 = 1 := by decide
  obtain ⟨f', hf', hr⟩ := exists_lift e π (by decide) f
    (by rw [hprod f fun i _ => hsq _]; exact hsq _)
  have hker : ∀ z, π z = 1 → z ^ 2 = 1 := by decide
  have hone : ∀ z, π z = Multiplicative.ofAdd 1 → z ^ 2 ≠ 1 := by decide
  rw [hprod f' fun i hi => hker _ (by simp [hf', f, hi])] at hr
  exact hone _ (by simp [hf', f]) hr

end Canon.SurfaceWord
