/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.NormalSurfaces.SeifertClass.BaseGenus
import Canon.Lemmas.NormalSurfaces.SeifertClass.CommonSign
import Canon.Lemmas.NormalSurfaces.SeifertClass.ConeBijection
import Canon.Lemmas.NormalSurfaces.SeifertClass.Relators
import Mathlib.Data.Fintype.Prod

/-!
# The data of the presentations of Seifert groups

The relators of an orbifold group are cone data for the orientation character, and with the
torsion known they give the data from which the base is found. In the group of a Seifert fibred
manifold the subgroup of the fibre is the kernel of the map to the orbifold group.

## Main results

* `NormalSurfaces.SeifertClass.isConeData_relators`: the cone data.
* `NormalSurfaces.SeifertClass.exists_isBaseGroup`: the data of the base.
* `NormalSurfaces.SeifertClass.ker_toOrbifold`: the kernel.

This file contains lemmas and auxiliary definitions only.
-/

open Finset

namespace NormalSurfaces.SeifertClass

variable {ε : Bool} {g r : ℕ} {α : Fin r → ℕ} {β : Fin r → ℤ} {b : ℤ}

/-- The orientation character on the words in the generators. -/
def wordSign (ε : Bool) (g r : ℕ) : FreeGroup (Gen ε g r) →* ℤˣ := FreeGroup.lift baseSign

/-- The orientation character of a generator. -/
@[simp] theorem wordSign_of (a : Gen ε g r) : wordSign ε g r (FreeGroup.of a) = baseSign a := by
  simp [wordSign]

/-- The orientation character of a word is that of its class. -/
theorem orbifoldSign_mk (W : FreeGroup (Gen ε g r)) :
    orbifoldSign ε g α (PresentedGroup.mk _ W) = wordSign ε g r W := rfl

/-- Conjugation of the fibre by a word is by its orientation character. -/
theorem conj_lift_liftWord {G : Type*} [Group G] (f : Option (Gen ε g r) → G)
    (hf : ∀ a, f (some a) * f none * (f (some a))⁻¹ = f none ^ (baseSign a : ℤ))
    (W : FreeGroup (Gen ε g r)) :
    FreeGroup.lift f (liftWord W) * f none * (FreeGroup.lift f (liftWord W))⁻¹ =
      f none ^ ((wordSign ε g r W : ℤˣ) : ℤ) := by
  induction W using FreeGroup.induction_on with
  | C1 => simp
  | of a => simpa [liftWord] using hf a
  | inv_of a ha =>
    rcases Int.units_eq_one_or (wordSign ε g r (FreeGroup.of a)) with e | e <;>
      simp only [map_inv, e, Int.units_inv_eq_self, Units.val_one, Units.val_neg, zpow_one,
        zpow_neg] at ha ⊢
    · conv_lhs => rw [← ha]
      group
    · have ha' := congrArg (fun z => z⁻¹) ha
      simp only [inv_inv] at ha'
      conv_lhs => rw [← ha']
      group
  | mul u v hu hv =>
    rw [map_mul, map_mul, map_mul, Units.val_mul,
      show FreeGroup.lift f (liftWord u) * FreeGroup.lift f (liftWord v) * f none *
        (FreeGroup.lift f (liftWord u) * FreeGroup.lift f (liftWord v))⁻¹ =
        FreeGroup.lift f (liftWord u) * (FreeGroup.lift f (liftWord v) * f none *
          (FreeGroup.lift f (liftWord v))⁻¹) * (FreeGroup.lift f (liftWord u))⁻¹ by group,
      hv, ← conj_zpow, hu, ← zpow_mul]

namespace IsCrossed

variable {F : Type*} [Group F] {w : F →* ℤˣ} {δ : F → ℚ}

/-- On a product of elements that keep the orientation the values add up. -/
theorem map_list_prod (h : IsCrossed w δ) {l : List F} (hl : ∀ x ∈ l, w x = 1) :
    δ l.prod = (l.map δ).sum := by
  induction l with
  | nil => simp [h.map_one]
  | cons x l ih =>
    rw [List.prod_cons, h, ih fun y hy => hl y (List.mem_cons_of_mem _ hy)]
    simp [charValue, hl x (List.mem_cons_self ..)]

end IsCrossed

/-- **The cone data of the relators.** -/
theorem isConeData_relators (ε : Bool) (g : ℕ) (hα : ∀ i, 0 < α i) :
    IsConeData (wordSign ε g r) (fun i => FreeGroup.of (cone i)) α (baseWord ε g r) where
  pos := hα
  char_cone i := by simp [baseSign]
  char_relator := lift_baseSign_eq_one (α := α) (Set.mem_insert _ _)
  crossed_relator δ hδ := by
    have hsurf : δ (surfaceWord ε g r) = 0 := by
      cases ε <;> rw [surfaceWord, hδ.map_list_prod fun x hx => by
        obtain ⟨j, -, rfl⟩ := List.mem_map.1 hx
        simp [wordSign, baseSign], List.map_map]
      all_goals
        refine List.sum_eq_zero fun x hx => ?_
        obtain ⟨j, -, rfl⟩ := List.mem_map.1 hx
      · show δ (_ ^ 2) = 0
        rw [pow_two, hδ]
        simp [charValue, wordSign, baseSign]
      · show δ (_ * _ * _ * _) = 0
        rw [hδ, hδ, hδ, hδ.map_inv, hδ.map_inv]
        simp [charValue, wordSign, baseSign]
    have hcones : ∀ x ∈ (List.finRange r).map fun i => FreeGroup.of (cone i : Gen ε g r),
        wordSign ε g r x = 1 := fun x hx => by
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
      simp [baseSign]
    rw [baseWord, hδ, hδ.map_list_prod hcones, hsurf, mul_zero, add_zero, Fin.sum_univ_def,
      List.map_map]
    rfl
  exists_crossed j := by
    classical
    obtain ⟨δ, hδ, hv⟩ := exists_isCrossed_freeGroup (wordSign ε g r)
      (fun a => if a = cone j then (1 : ℚ) else 0)
    exact ⟨δ, hδ, by simp [hv], fun i hi => by simp [hv, hi]⟩

/-- A homomorphism into a commutative group kills the relator of an orientable surface. -/
theorem map_surfaceWord_true {A : Type*} [CommGroup A] (f : FreeGroup (Gen true g r) →* A) :
    f (surfaceWord true g r) = 1 := by
  rw [surfaceWord, map_list_prod]
  refine List.prod_eq_one fun x hx => ?_
  rw [List.map_map] at hx
  obtain ⟨j, -, rfl⟩ := List.mem_map.1 hx
  simp

/-- A homomorphism into a commutative group takes the relator of a surface that is not orientable
to the square of the product over its crosscaps. -/
theorem map_surfaceWord_false {A : Type*} [CommGroup A] (f : FreeGroup (Gen false g r) →* A) :
    f (surfaceWord false g r) = (∏ j, f (FreeGroup.of (Sum.inr (j, ())))) ^ 2 := by
  rw [surfaceWord, map_list_prod, ← prod_pow, Fin.prod_univ_def, List.map_map]
  simp only [Function.comp_def, map_pow]

/-- **The data of the base.** -/
theorem exists_isBaseGroup (hg : ε = false → 0 < g)
    (hT : IsConeTorsion (fun i => (PresentedGroup.of (cone i) : OrbifoldGroup ε g α)) α) :
    ∃ e, IsBaseGroup ε g (fun i => (PresentedGroup.of (cone i) : OrbifoldGroup ε g α)) e := by
  obtain ⟨eqv⟩ : Nonempty (Fin (baseRank ε g) ≃ Fin g × cond ε Bool Unit) := by
    cases ε
    · exact ⟨(Equiv.prodPUnit _).symm⟩
    · exact ⟨(Fintype.equivFinOfCardEq (α := Fin g × Bool) (by simp [baseRank, mul_comm])).symm⟩
  refine ⟨fun j => PresentedGroup.of (Sum.inr (eqv j)), hg, ?_, hT.isOfFinOrder, ?_, ?_, ?_⟩
  · rw [eq_top_iff, ← PresentedGroup.closure_range_of]
    refine Subgroup.closure_mono ?_
    rintro _ ⟨i | p, rfl⟩
    · exact Or.inl ⟨i, rfl⟩
    · exact Or.inr ⟨eqv.symm p, by simp⟩
  · intro x hx
    rcases eq_or_ne x 1 with rfl | hne
    · exact one_mem _
    obtain ⟨i, y, k, rfl⟩ := hT.exists_conj x hx hne
    exact Subgroup.normalClosure_normal.conj_mem _
      (Subgroup.zpow_mem _ (Subgroup.subset_normalClosure (Set.mem_range_self i)) k) y
  · rintro m f rfl hf
    set fb := f.comp (PresentedGroup.mk (orbifoldRels false g α)) with hfb
    have h1 : fb (baseWord false g r) = 1 := by
      rw [hfb, MonoidHom.comp_apply,
        PresentedGroup.one_of_mem (rels := orbifoldRels false g α) (Set.mem_insert _ _), map_one]
    rw [baseWord, map_mul, map_surfaceWord_false, map_list_prod, List.prod_eq_one (fun x hx => by
      rw [List.map_map] at hx
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
      exact hf i), one_mul] at h1
    have h2 := congrArg Multiplicative.toAdd h1
    rw [toAdd_pow, toAdd_one, toAdd_prod, nsmul_eq_mul] at h2
    rw [← h2]
    exact congrArg _ (Fintype.sum_equiv (eqv.trans (Equiv.prodPUnit (Fin g))) _
      (fun i => Multiplicative.toAdd (fb (FreeGroup.of (Sum.inr (i, ()))))) fun j => rfl)
  · intro m v hv
    let f : Gen ε g r → Multiplicative (ZMod m) :=
      Sum.elim (fun _ => 1) fun p => Multiplicative.ofAdd (v (eqv.symm p))
    have hrel : ∀ W ∈ orbifoldRels ε g α, FreeGroup.lift f W = 1 := by
      rintro W (rfl | ⟨i, rfl⟩)
      · rw [baseWord, map_mul, map_list_prod, List.prod_eq_one (fun x hx => by
          rw [List.map_map] at hx
          obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
          simp [f]), one_mul]
        cases ε
        · rw [map_surfaceWord_false]
          refine Multiplicative.toAdd.injective ?_
          rw [toAdd_pow, toAdd_one, toAdd_prod, nsmul_eq_mul, ← hv rfl]
          refine congrArg _ (Fintype.sum_equiv (eqv.trans (Equiv.prodPUnit (Fin g))) _ _
            fun j => ?_).symm
          show v j = Multiplicative.toAdd (FreeGroup.lift f (FreeGroup.of (Sum.inr (eqv j))))
          simp [f]
        · exact map_surfaceWord_true _
      · simp [coneWord, f]
    refine ⟨PresentedGroup.toGroup hrel, fun i => ?_, fun j => ?_⟩ <;>
      simp [f]

/-- Conjugation acts on the fibre by the orientation character. -/
theorem conj_fibre (x : SeifertGroup ε g α β b) :
    x * PresentedGroup.of none * x⁻¹ = (PresentedGroup.of none : SeifertGroup ε g α β b) ^
      ((orbifoldSign ε g α (toOrbifold ε g α β b x) : ℤˣ) : ℤ) := by
  have hx : x ∈ Subgroup.closure
      (Set.range (PresentedGroup.of (rels := seifertRels ε g α β b))) := by
    rw [PresentedGroup.closure_range_of]
    trivial
  induction hx using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨_ | a, rfl⟩ := hx
    · rw [show toOrbifold ε g α β b (PresentedGroup.of none) = 1 from PresentedGroup.toGroup.of _]
      simp
    · rw [show toOrbifold ε g α β b (PresentedGroup.of (some a)) = PresentedGroup.of a from
        PresentedGroup.toGroup.of _,
        show orbifoldSign ε g α (PresentedGroup.of a) = baseSign a from PresentedGroup.toGroup.of _,
        ← mul_inv_eq_one, ← zpow_neg]
      have h1 : PresentedGroup.mk (seifertRels ε g α β b) (FreeGroup.of (some a) * fibreGen *
          (FreeGroup.of (some a))⁻¹ * fibreGen ^ (-(baseSign a : ℤ))) = 1 :=
        PresentedGroup.one_of_mem (Or.inl ⟨a, rfl⟩)
      simp only [map_mul, map_inv, map_zpow] at h1
      simpa [PresentedGroup.of, fibreGen] using h1
  | one => simp
  | mul x y _ _ hx hy =>
    rw [show x * y * PresentedGroup.of none * (x * y)⁻¹ =
      x * (y * PresentedGroup.of none * y⁻¹) * x⁻¹ by group, hy, ← conj_zpow, hx, ← zpow_mul,
      map_mul, map_mul, Units.val_mul]
  | inv x _ hx =>
    rcases Int.units_eq_one_or (orbifoldSign ε g α (toOrbifold ε g α β b x)) with e | e <;>
      simp only [map_inv, Int.units_inv_eq_self, e, Units.val_one, Units.val_neg, zpow_one,
        zpow_neg] at hx ⊢
    · conv_lhs => rw [← hx]
      group
    · have hx' := congrArg (fun z => z⁻¹) hx
      simp only [inv_inv] at hx'
      conv_lhs => rw [← hx']
      group

/-- The subgroup of the fibre is normal. -/
theorem normal_zpowers_fibre :
    (Subgroup.zpowers (PresentedGroup.of none : SeifertGroup ε g α β b)).Normal :=
  ⟨fun n hn x => by
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hn
    rw [← conj_zpow, conj_fibre, ← zpow_mul]
    exact Subgroup.zpow_mem _ (Subgroup.mem_zpowers _) _⟩

/-- Forgetting the fibre is onto the orbifold group. -/
theorem toOrbifold_surjective : Function.Surjective (toOrbifold ε g α β b) := by
  rw [← MonoidHom.range_eq_top, eq_top_iff, ← PresentedGroup.closure_range_of,
    Subgroup.closure_le]
  rintro _ ⟨a, rfl⟩
  exact ⟨PresentedGroup.of (some a), PresentedGroup.toGroup.of _⟩

/-- **The kernel of forgetting the fibre is the subgroup of the fibre.** -/
theorem ker_toOrbifold :
    (toOrbifold ε g α β b).ker = Subgroup.zpowers (PresentedGroup.of none) := by
  refine le_antisymm ?_ (Subgroup.zpowers_le.2 (PresentedGroup.toGroup.of _))
  set N : Subgroup (SeifertGroup ε g α β b) := Subgroup.zpowers (PresentedGroup.of none) with hN
  have : N.Normal := normal_zpowers_fibre
  let f : Gen ε g r → SeifertGroup ε g α β b ⧸ N := fun a =>
    QuotientGroup.mk' N (PresentedGroup.of (some a))
  have hlift : ∀ W, FreeGroup.lift f W =
      QuotientGroup.mk' N (PresentedGroup.mk (seifertRels ε g α β b) (liftWord W)) :=
    fun W => DFunLike.congr_fun (FreeGroup.ext_hom (FreeGroup.lift f)
      ((QuotientGroup.mk' N).comp ((PresentedGroup.mk (seifertRels ε g α β b)).comp liftWord))
      fun a => by simp [f, liftWord, PresentedGroup.of]) W
  have hrel : ∀ W ∈ orbifoldRels ε g α, FreeGroup.lift f W = 1 := by
    intro W hW
    rw [hlift, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
    have key : ∀ m : ℤ, liftWord W * fibreGen ^ m ∈ seifertRels ε g α β b →
        PresentedGroup.mk (seifertRels ε g α β b) (liftWord W) ∈ N := fun m hm => by
      have h1 := PresentedGroup.one_of_mem hm
      rw [map_mul, map_zpow, mul_eq_one_iff_eq_inv] at h1
      rw [h1]
      exact N.inv_mem (N.zpow_mem (Subgroup.mem_zpowers _) m)
    rcases hW with rfl | ⟨i, rfl⟩
    · exact key _ (Or.inr (Set.mem_insert _ _))
    · exact key _ (Or.inr (Set.mem_insert_of_mem _ ⟨i, rfl⟩))
  have hcomp : (PresentedGroup.toGroup hrel).comp (toOrbifold ε g α β b) = QuotientGroup.mk' N := by
    refine PresentedGroup.ext fun a => ?_
    cases a with
    | none =>
      simpa [toOrbifold] using
        ((QuotientGroup.eq_one_iff (PresentedGroup.of (rels := seifertRels ε g α β b) none)).2
          (Subgroup.mem_zpowers _)).symm
    | some a => simp [toOrbifold, f]
  intro x hx
  rw [← QuotientGroup.eq_one_iff, ← QuotientGroup.mk'_apply, ← hcomp, MonoidHom.comp_apply,
    MonoidHom.mem_ker.1 hx, map_one]

end NormalSurfaces.SeifertClass
