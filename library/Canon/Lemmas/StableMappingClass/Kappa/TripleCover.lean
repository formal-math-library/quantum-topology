/-
The threefold cover of a surface with one boundary circle.
-/
import Canon.Lemmas.StableMappingClass.FreeModel.RibbonInvariance
import Canon.Lemmas.StableMappingClass.Kappa.PushLift
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Logic.Equiv.Prod

/-!
# The connected threefold cover with one boundary circle

The free group of a surface of genus `n + 1` with one boundary circle acts on three points: the
first pair of generators by two transpositions, the other generators trivially.  The relator acts
by a cycle of length three, so the stabiliser of the middle point is the fundamental group of a
surface of genus `3 n + 2` with one boundary circle, whose relator goes to the cube of the relator.
Culler's identity gives the first two handles of a basis; the others are the old handles moved by
powers of the first commutator.

The inclusion keeps the ribbon order, and the automorphisms fixing the relator and the subgroup
restrict to automorphisms fixing the relator of the cover.

## Main definitions

* `coverHom`: the inclusion of the cover.
* `coverSubgroup`: its image, the stabiliser of a point.
* `coverStabilizer`, `coverRestrict`: the automorphisms that lift and their restriction.

## Main results

* `coverHom_injective`, `range_coverHom`: the inclusion is onto the stabiliser of a point.
* `coverHom_surfaceRelator`: the relator of the cover is the cube of the relator.
* `linking_coverHom`: the inclusion keeps linking numbers.
* `coverRestrict_wordTwist_pow_three`: the cube of the twist restricts to the twist.

## See more

* M. Culler, *Using surfaces to solve equations in free groups*, Topology 20 (1981).
-/

open scoped commutatorElement
open Equiv (Perm)
open Surface (surfaceRelator)
open Surface.Johnson (wordStabilizer genA genB)

noncomputable section

namespace StableMappingClass.Kappa

/-- The genus of the threefold cover of the surface of genus `n + 1`. -/
abbrev coverGenus (n : ℕ) : ℕ := 2 + (n + (n + n))

variable (n : ℕ)

/-- The first commutator of the base. -/
def baseCommutator : FreeGroup (Fin (n + 1) ⊕ Fin (n + 1)) :=
  ⁅genA (g := n + 1) 0, genB 0⁆

/-- The handles of the base other than the first, conjugated by `u`. -/
def conjHandle (u : FreeGroup (Fin (n + 1) ⊕ Fin (n + 1))) (k : Fin n) :
    FreeGroup (Fin (n + 1) ⊕ Fin (n + 1)) × FreeGroup (Fin (n + 1) ⊕ Fin (n + 1)) :=
  (MulAut.conj u (genA k.succ), MulAut.conj u (genB k.succ))

/-- The handles of the cover, as pairs of elements of the base. -/
def coverHandle : Fin (coverGenus n) →
    FreeGroup (Fin (n + 1) ⊕ Fin (n + 1)) × FreeGroup (Fin (n + 1) ⊕ Fin (n + 1)) :=
  Fin.append
    ![(genA 0 * genB 0 * (genA 0)⁻¹, (genB 0)⁻¹ * genA 0 * genB 0 * (genA 0)⁻¹ * (genA 0)⁻¹),
      ((genB 0)⁻¹ * genA 0 * genB 0, genB 0 * genB 0)]
    (Fin.append (conjHandle n (baseCommutator n * baseCommutator n)⁻¹)
      (Fin.append (conjHandle n (baseCommutator n)⁻¹) (conjHandle n 1)))

/-- The inclusion of the free group of the cover. -/
def coverHom : FreeGroup (Fin (coverGenus n) ⊕ Fin (coverGenus n)) →*
    FreeGroup (Fin (n + 1) ⊕ Fin (n + 1)) :=
  FreeGroup.lift (Sum.elim (fun i => (coverHandle n i).1) fun i => (coverHandle n i).2)

/-- The action of the base on the three sheets. -/
def sheetPerm : FreeGroup (Fin (n + 1) ⊕ Fin (n + 1)) →* Perm (Fin 3) :=
  FreeGroup.lift (Sum.elim (Fin.cases (Equiv.swap 0 1) fun _ => 1)
    (Fin.cases (Equiv.swap 1 2) fun _ => 1))

/-- The subgroup of the cover: the elements that fix the middle sheet. -/
def coverSubgroup : Subgroup (FreeGroup (Fin (n + 1) ⊕ Fin (n + 1))) :=
  (MulAction.stabilizer (Perm (Fin 3)) (1 : Fin 3)).comap (sheetPerm n)

variable {n}

/-- Membership in the subgroup of the cover. -/
theorem mem_coverSubgroup {w : FreeGroup (Fin (n + 1) ⊕ Fin (n + 1))} :
    w ∈ coverSubgroup n ↔ sheetPerm n w 1 = 1 := Iff.rfl

/-- A product of conjugates by one element. -/
private theorem prod_conjHandle (u : FreeGroup (Fin (n + 1) ⊕ Fin (n + 1))) :
    (List.ofFn fun k => ⁅(conjHandle n u k).1, (conjHandle n u k).2⁆).prod =
      u * (List.ofFn fun k : Fin n => ⁅genA k.succ, genB k.succ⁆).prod * u⁻¹ := by
  have h := map_list_prod (MulAut.conj u)
    (List.ofFn fun k : Fin n => ⁅genA (g := n + 1) k.succ, genB k.succ⁆)
  simpa [List.map_ofFn, Function.comp_def, conjHandle, map_commutatorElement] using h.symm

/-- A product over an appended tuple. -/
private theorem prod_ofFn_append {α G : Type*} [Monoid G] (F : α → G) {p q : ℕ} (u : Fin p → α)
    (v : Fin q → α) :
    (List.ofFn fun i => F (Fin.append u v i)).prod =
      (List.ofFn fun i => F (u i)).prod * (List.ofFn fun i => F (v i)).prod := by
  rw [← List.prod_append, ← List.ofFn_fin_append]
  congr 2
  funext i
  induction i using Fin.addCases <;> simp

/-- The relator of the cover goes to the cube of the relator. -/
theorem coverHom_surfaceRelator :
    coverHom n (surfaceRelator (coverGenus n)) = surfaceRelator (n + 1) ^ 3 := by
  rw [Surface.surfaceRelator_succ]
  simp only [surfaceRelator, ← commutatorElement_def, map_list_prod, List.map_ofFn,
    Function.comp_def, map_commutatorElement]
  simp only [coverHom, FreeGroup.lift_apply_of, Sum.elim_inl, Sum.elim_inr, coverHandle]
  let comm := fun x : FreeGroup (Fin (n + 1) ⊕ Fin (n + 1)) × FreeGroup (Fin (n + 1) ⊕ Fin (n + 1))
    => ⁅x.1, x.2⁆
  rw [prod_ofFn_append comm, prod_ofFn_append comm, prod_ofFn_append comm]
  simp only [comm, prod_conjHandle, List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_succ, baseCommutator]
  generalize (List.ofFn fun k : Fin n => ⁅genA (g := n + 1) k.succ, genB k.succ⁆).prod = Q
  simp only [commutatorElement_def, pow_succ, pow_zero]
  group

variable (n) in
/-- The conjugating elements of the three copies of the old handles, one for each sheet. -/
def blockShift : Fin 3 → FreeGroup (Fin (n + 1) ⊕ Fin (n + 1)) :=
  ![(baseCommutator n)⁻¹, 1, (baseCommutator n * baseCommutator n)⁻¹]

/-- The place of an old handle in the copy over a sheet. -/
def blockIndex (j : Fin 3) (k : Fin n) : Fin (coverGenus n) :=
  ![Fin.natAdd 2 (Fin.natAdd n (Fin.castAdd n k)), Fin.natAdd 2 (Fin.natAdd n (Fin.natAdd n k)),
    Fin.natAdd 2 (Fin.castAdd (n + n) k)] j

/-- The first two handles of the cover. -/
theorem coverHandle_castAdd (i : Fin 2) : coverHandle n (Fin.castAdd _ i) =
    ![(genA 0 * genB 0 * (genA 0)⁻¹, (genB 0)⁻¹ * genA 0 * genB 0 * (genA 0)⁻¹ * (genA 0)⁻¹),
      ((genB 0)⁻¹ * genA 0 * genB 0, genB 0 * genB 0)] i :=
  Fin.append_left _ _ _

/-- The copies of the old handles. -/
theorem coverHandle_blockIndex (j : Fin 3) (k : Fin n) :
    coverHandle n (blockIndex j k) = conjHandle n (blockShift n j) k := by
  fin_cases j <;>
    simp only [blockIndex, coverHandle, blockShift, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val, Fin.append_left, Fin.append_right]

/-- Every handle of the cover is one of these. -/
theorem exists_coverIndex (i : Fin (coverGenus n)) :
    (∃ j, i = Fin.castAdd _ j) ∨ ∃ j k, i = blockIndex j k := by
  induction i using Fin.addCases with
  | left j => exact .inl ⟨j, rfl⟩
  | right i =>
    induction i using Fin.addCases with
    | left k => exact .inr ⟨2, k, rfl⟩
    | right i =>
      induction i using Fin.addCases with
      | left k => exact .inr ⟨0, k, rfl⟩
      | right k => exact .inr ⟨1, k, rfl⟩

/-- The chosen element carrying the middle sheet to each sheet. -/
def sheetLift (i : Fin 3) : FreeGroup (Fin (n + 1) ⊕ Fin (n + 1)) := ![genA 0, 1, genB 0] i

/-- The square of the first generator, in the basis of the cover. -/
def squareWord : FreeGroup (Fin (coverGenus n) ⊕ Fin (coverGenus n)) :=
  (genB (Fin.castAdd _ 0))⁻¹ * genA (Fin.castAdd _ 1)

/-- For each sheet, its chosen element moved into the cover by the shift, in the basis of the
cover. -/
def sheetWord : Fin 3 → FreeGroup (Fin (coverGenus n) ⊕ Fin (coverGenus n)) :=
  let u := genB (Fin.castAdd _ 1) * genA (Fin.castAdd _ 1) * (genB (Fin.castAdd _ 1))⁻¹
  ![u, 1, u * squareWord⁻¹ * genA (Fin.castAdd _ 0) * squareWord *
    (genA (Fin.castAdd _ 1))⁻¹]

/-- What a generator does along the lift starting on each sheet, in the basis of the cover. -/
def sheetStep : Fin (n + 1) ⊕ Fin (n + 1) → Fin 3 →
    FreeGroup (Fin (coverGenus n) ⊕ Fin (coverGenus n)) :=
  Sum.elim
    (Fin.cases ![squareWord, 1, genA (Fin.castAdd _ 1)] fun k i =>
      (sheetWord i)⁻¹ * genA (blockIndex i k) * sheetWord i)
    (Fin.cases ![squareWord⁻¹ * genA (Fin.castAdd _ 0) * squareWord, 1, genB (Fin.castAdd _ 1)]
      fun k i => (sheetWord i)⁻¹ * genB (blockIndex i k) * sheetWord i)

/-- The words of the sheets in the base. -/
theorem coverHom_sheetWord (i : Fin 3) :
    coverHom n (sheetWord i) = blockShift n i * sheetLift i := by
  fin_cases i <;>
    simp [sheetWord, squareWord, coverHom, coverHandle_castAdd, blockShift, sheetLift,
      baseCommutator, commutatorElement_def] <;> group

/-- The step carries one chosen element to the next. -/
theorem sheetLift_sheetStep (s : Fin (n + 1) ⊕ Fin (n + 1)) (i : Fin 3) :
    sheetLift (sheetPerm n (FreeGroup.of s) i) * coverHom n (sheetStep s i) =
      FreeGroup.of s * sheetLift i := by
  rcases s with k | k <;> induction k using Fin.cases with
  | zero =>
    fin_cases i <;>
      simp [sheetPerm, sheetStep, sheetLift, squareWord, coverHom, coverHandle_castAdd,
        Equiv.swap_apply_def] <;> group
  | succ k =>
    simp only [sheetStep, Sum.elim_inl, Sum.elim_inr, Fin.cases_succ, map_mul, map_inv,
      coverHom_sheetWord]
    simp [sheetPerm, coverHom, coverHandle_blockIndex, conjHandle, mul_assoc]

/-- The action of the base on the cosets, written as sheets with elements of the cover. -/
def coverAct : FreeGroup (Fin (n + 1) ⊕ Fin (n + 1)) →*
    Perm (Fin 3 × FreeGroup (Fin (coverGenus n) ⊕ Fin (coverGenus n))) :=
  FreeGroup.lift fun s =>
    Equiv.prodShear (sheetPerm n (FreeGroup.of s)) fun i => Equiv.mulLeft (sheetStep s i)

/-- A sheet with an element of the cover, as an element of the base. -/
def coverPoint (p : Fin 3 × FreeGroup (Fin (coverGenus n) ⊕ Fin (coverGenus n))) :
    FreeGroup (Fin (n + 1) ⊕ Fin (n + 1)) :=
  sheetLift p.1 * coverHom n p.2

/-- A generator acts by its step. -/
theorem coverAct_of (s : Fin (n + 1) ⊕ Fin (n + 1))
    (p : Fin 3 × FreeGroup (Fin (coverGenus n) ⊕ Fin (coverGenus n))) :
    coverAct (FreeGroup.of s) p = (sheetPerm n (FreeGroup.of s) p.1, sheetStep s p.1 * p.2) := by
  simp [coverAct, Equiv.prodShear]

/-- An inverse generator undoes the step. -/
theorem coverAct_of_symm (s : Fin (n + 1) ⊕ Fin (n + 1))
    (p : Fin 3 × FreeGroup (Fin (coverGenus n) ⊕ Fin (coverGenus n))) :
    (coverAct (FreeGroup.of s)).symm p = ((sheetPerm n (FreeGroup.of s)).symm p.1,
      (sheetStep s ((sheetPerm n (FreeGroup.of s)).symm p.1))⁻¹ * p.2) := by
  rw [Equiv.symm_apply_eq, coverAct_of]
  simp

/-- The action moves the sheets as before. -/
theorem coverAct_fst (w : FreeGroup (Fin (n + 1) ⊕ Fin (n + 1)))
    (p : Fin 3 × FreeGroup (Fin (coverGenus n) ⊕ Fin (coverGenus n))) :
    (coverAct w p).1 = sheetPerm n w p.1 := by
  induction w using FreeGroup.induction_on generalizing p with
  | C1 => simp
  | of s => simp [coverAct_of]
  | inv_of s _ => simp [coverAct_of_symm]
  | mul u v hu hv => simp [hu, hv]

/-- The action is left multiplication. -/
theorem coverPoint_coverAct (w : FreeGroup (Fin (n + 1) ⊕ Fin (n + 1)))
    (p : Fin 3 × FreeGroup (Fin (coverGenus n) ⊕ Fin (coverGenus n))) :
    coverPoint (coverAct w p) = w * coverPoint p := by
  induction w using FreeGroup.induction_on generalizing p with
  | C1 => simp
  | of s => simp [coverAct_of, coverPoint, ← mul_assoc, sheetLift_sheetStep]
  | inv_of s ih =>
    have h := ih ((coverAct (FreeGroup.of s)).symm p)
    rw [Equiv.apply_symm_apply] at h
    rw [h, map_inv]
    simp
  | mul u v hu hv => rw [map_mul, Perm.mul_apply, hu, hv, mul_assoc]

/-- The inverse shifts carry the cover to each sheet. -/
theorem coverAct_blockShift (i : Fin 3)
    (z : FreeGroup (Fin (coverGenus n) ⊕ Fin (coverGenus n))) :
    coverAct (blockShift n i)⁻¹ (1, z) = (i, (sheetWord i)⁻¹ * z) := by
  fin_cases i <;>
    simp [blockShift, baseCommutator, commutatorElement_def, coverAct_of, coverAct_of_symm,
      sheetPerm, sheetStep, sheetWord, squareWord, Equiv.swap_apply_def, mul_assoc]

/-- The action of the cover on its own sheet is left multiplication. -/
theorem coverAct_coverHom (x z : FreeGroup (Fin (coverGenus n) ⊕ Fin (coverGenus n))) :
    coverAct (coverHom n x) (1, z) = (1, x * z) := by
  induction x using FreeGroup.induction_on generalizing z with
  | C1 => simp
  | of s =>
    rcases s with i | i <;> rcases exists_coverIndex i with ⟨j, rfl⟩ | ⟨j, k, rfl⟩
    any_goals
      fin_cases j <;>
        simp [coverHom, coverHandle_castAdd, coverAct_of, coverAct_of_symm, sheetPerm, sheetStep,
          squareWord, Equiv.swap_apply_def, mul_assoc]
      done
    all_goals
      simp only [coverHom, FreeGroup.lift_apply_of, Sum.elim_inl, Sum.elim_inr,
        coverHandle_blockIndex, conjHandle, MulAut.conj_apply]
      rw [map_mul, map_mul, Perm.mul_apply, Perm.mul_apply, coverAct_blockShift, coverAct_of,
        ← Perm.eq_inv_iff_eq, ← map_inv, coverAct_blockShift]
      simp [sheetPerm, sheetStep, mul_assoc]
  | inv_of s ih => rw [map_inv, map_inv, Perm.inv_eq_iff_eq, ih, mul_inv_cancel_left]
  | mul u v hu hv => rw [map_mul, map_mul, Perm.mul_apply, hv, hu, mul_assoc]

/-- The cover lies in its subgroup. -/
theorem coverHom_mem (x : FreeGroup (Fin (coverGenus n) ⊕ Fin (coverGenus n))) :
    coverHom n x ∈ coverSubgroup n := by
  rw [mem_coverSubgroup, ← coverAct_fst (coverHom n x) (1, 1), coverAct_coverHom]

/-- The inclusion of the cover is injective. -/
theorem coverHom_injective : Function.Injective (coverHom n) := fun x y h => by
  have := coverAct_coverHom x 1
  rw [h, coverAct_coverHom] at this
  simpa using this.symm

/-- The image of the inclusion is the subgroup of the cover. -/
theorem range_coverHom : (coverHom n).range = coverSubgroup n := by
  refine le_antisymm (by rintro _ ⟨x, rfl⟩; exact coverHom_mem x)
    fun w hw => ⟨(coverAct w (1, 1)).2, ?_⟩
  have key := coverPoint_coverAct w (1, 1)
  rw [coverPoint, coverAct_fst, mem_coverSubgroup.1 hw] at key
  simpa [coverPoint, sheetLift] using key

/-- The relator moves the middle sheet to the first and the first to the last. -/
theorem sheetPerm_surfaceRelator :
    sheetPerm n (surfaceRelator (n + 1)) 1 = 0 ∧ sheetPerm n (surfaceRelator (n + 1)) 0 = 2 := by
  rw [Surface.surfaceRelator_succ]
  constructor <;>
    simp [sheetPerm, map_list_prod, List.map_ofFn, Function.comp_def, Equiv.swap_apply_def]

/-- The relator is not in the cover. -/
theorem surfaceRelator_notMem : surfaceRelator (n + 1) ∉ coverSubgroup n := by
  simp [mem_coverSubgroup, sheetPerm_surfaceRelator.1]

/-- The square of the relator is not in the cover. -/
theorem surfaceRelator_sq_notMem : surfaceRelator (n + 1) ^ 2 ∉ coverSubgroup n := by
  simp [mem_coverSubgroup, pow_two, sheetPerm_surfaceRelator.1, sheetPerm_surfaceRelator.2]

/-- The inclusion of the cover keeps linking numbers. -/
theorem linking_coverHom (p q r s : FreeGroup (Fin (coverGenus n) ⊕ Fin (coverGenus n))) :
    FreeModel.linking (coverHom n p) (coverHom n q) (coverHom n r) (coverHom n s) =
      FreeModel.linking p q r s := by
  refine sub_eq_zero.1 (FreeModel.eq_zero_of_surfaceRelator
    (fun p q r s => FreeModel.linking (coverHom n p) (coverHom n q) (coverHom n r) (coverHom n s) -
      FreeModel.linking p q r s) ?_ ?_ ?_ ?_ p q r s)
  · intro p q t r s
    simp only [FreeModel.linking]; ring
  · intro u p q r s
    simp only [map_mul, FreeModel.linking_mul_left]
  · intro a b
    refine (((FreeModel.finite_linking (coverHom n a) (coverHom n b)).preimage
      coverHom_injective.injOn).union (FreeModel.finite_linking a b)).subset fun h hh => ?_
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_preimage, map_one, map_mul] at hh ⊢
    omega
  · intro r s
    set R := surfaceRelator (n + 1)
    have step : ∀ u x y, FreeModel.linking u (u * R) x y =
        (if x = u then 1 else 0) - if y = u then 1 else 0 := fun u x y => by
      have := FreeModel.linking_mul_left u 1 R (u⁻¹ * x) (u⁻¹ * y)
      rw [mul_one, mul_inv_cancel_left, mul_inv_cancel_left] at this
      rw [this, FreeModel.linking_one_surfaceRelator]
      simp only [inv_mul_eq_one, @eq_comm _ u]
    have hR : ∀ x, coverHom n x ≠ R := fun x e =>
      surfaceRelator_notMem (e ▸ coverHom_mem x : R ∈ coverSubgroup n)
    have hR2 : ∀ x, coverHom n x ≠ R * R := fun x e => surfaceRelator_sq_notMem
      (pow_two R ▸ e ▸ coverHom_mem x : R ^ 2 ∈ coverSubgroup n)
    have h1 : ∀ x, coverHom n x = 1 ↔ x = 1 := fun x =>
      map_eq_one_iff _ coverHom_injective
    rw [map_one, coverHom_surfaceRelator, FreeModel.linking_one_surfaceRelator,
      ← FreeModel.linking_add_left 1 R (R ^ 3), ← FreeModel.linking_add_left R (R * R) (R ^ 3),
      pow_three', step (R * R), step R]
    rw [show FreeModel.linking 1 R (coverHom n r) (coverHom n s) = _ from
      FreeModel.linking_one_surfaceRelator _ _]
    simp [hR, hR2, h1]

variable (n) in
/-- The automorphisms fixing the relator that keep the cover. -/
def coverStabilizer : Subgroup (wordStabilizer (n + 1)) where
  carrier := {θ | ∀ w, θ.1 w ∈ coverSubgroup n ↔ w ∈ coverSubgroup n}
  one_mem' _ := Iff.rfl
  mul_mem' hθ hη w := (hθ _).trans (hη w)
  inv_mem' {θ} hθ w := by
    have := hθ (θ.1⁻¹ w)
    rw [MulAut.apply_inv_self] at this
    exact this.symm

/-- Only finitely many cosets of the automorphisms that keep the cover. -/
instance : (coverStabilizer n).FiniteIndex := by
  let f : wordStabilizer (n + 1) ⧸ coverStabilizer n → (Fin (n + 1) ⊕ Fin (n + 1)) → Perm (Fin 3) :=
    fun q s => sheetPerm n (q.out.1⁻¹ (FreeGroup.of s))
  have hf : Function.Injective f := fun q q' h => by
    rw [← q.out_eq', ← q'.out_eq', QuotientGroup.eq]
    intro w
    have e : (sheetPerm n).comp q.out.1⁻¹.toMonoidHom = (sheetPerm n).comp q'.out.1⁻¹.toMonoidHom :=
      FreeGroup.ext_hom _ _ (congrFun h)
    have := DFunLike.congr_fun e (q'.out.1 w)
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.inv_apply_self] at this
    rw [mem_coverSubgroup, mem_coverSubgroup, Subgroup.coe_mul, Subgroup.coe_inv, MulAut.mul_apply,
      this]
  have := Finite.of_injective f hf
  exact Subgroup.finiteIndex_of_finite_quotient

/-- The cube of the twist keeps the cover. -/
theorem wordTwist_pow_three_mem : wordTwist (n + 1) ^ 3 ∈ coverStabilizer n := fun w => by
  have h : surfaceRelator (n + 1) ^ 3 ∈ coverSubgroup n :=
    coverHom_surfaceRelator (n := n) ▸ coverHom_mem _
  rw [Subgroup.coe_pow, coe_wordTwist, ← map_pow, MulAut.conj_apply,
    Subgroup.mul_mem_cancel_right _ (inv_mem h), Subgroup.mul_mem_cancel_left _ h]

/-- The twist moves the cover. -/
theorem wordTwist_notMem : wordTwist (n + 1) ∉ coverStabilizer n := fun h => by
  have := h ((genB 0)⁻¹ * genA 0 * genB 0)
  obtain ⟨h1, h2⟩ := sheetPerm_surfaceRelator (n := n)
  have h3 : (sheetPerm n (surfaceRelator (n + 1)))⁻¹ 1 = 2 := by
    rw [Perm.inv_eq_iff_eq]
    have key : ∀ σ : Perm (Fin 3), σ 1 = 0 → σ 0 = 2 → 1 = σ 2 := by decide
    exact key _ h1 h2
  rw [coe_wordTwist, MulAut.conj_apply, mem_coverSubgroup, mem_coverSubgroup, map_mul, map_mul,
    Perm.mul_apply, Perm.mul_apply, map_inv, h3] at this
  have e1 : sheetPerm n ((genB 0)⁻¹ * genA 0 * genB 0) 1 = 1 := by
    simp [sheetPerm, Equiv.swap_apply_def]
  have e2 : sheetPerm n ((genB 0)⁻¹ * genA 0 * genB 0) 2 = 0 := by
    simp [sheetPerm, Equiv.swap_apply_def]
  rw [e1, e2, h2] at this
  simp at this

/-- An automorphism that keeps the cover, read in the cover. -/
theorem exists_coverHom_eq (θ : coverStabilizer n)
    (x : FreeGroup (Fin (coverGenus n) ⊕ Fin (coverGenus n))) :
    ∃ y, coverHom n y = θ.1.1 (coverHom n x) := by
  have := (θ.2 (coverHom n x)).2 (coverHom_mem x)
  rwa [← range_coverHom] at this

/-- The restriction of an automorphism to the cover, as a map. -/
def coverMap (θ : coverStabilizer n) (x : FreeGroup (Fin (coverGenus n) ⊕ Fin (coverGenus n))) :
    FreeGroup (Fin (coverGenus n) ⊕ Fin (coverGenus n)) :=
  (exists_coverHom_eq θ x).choose

/-- The restriction commutes with the inclusion. -/
@[simp] theorem coverHom_coverMap (θ : coverStabilizer n)
    (x : FreeGroup (Fin (coverGenus n) ⊕ Fin (coverGenus n))) :
    coverHom n (coverMap θ x) = θ.1.1 (coverHom n x) :=
  (exists_coverHom_eq θ x).choose_spec

/-- The restriction of an automorphism to the cover. -/
def coverAut (θ : coverStabilizer n) :
    MulAut (FreeGroup (Fin (coverGenus n) ⊕ Fin (coverGenus n))) where
  toFun := coverMap θ
  invFun := coverMap θ⁻¹
  left_inv x := coverHom_injective (by simp)
  right_inv x := coverHom_injective (by simp)
  map_mul' x y := coverHom_injective (by simp)

variable (n) in
/-- Restriction to the cover, a homomorphism to the stabiliser of the relator of the cover. -/
def coverRestrict : coverStabilizer n →* wordStabilizer (coverGenus n) :=
  MonoidHom.mk' (fun θ => ⟨coverAut θ, by
      refine coverHom_injective ?_
      rw [MulAut.smul_def, coverAut, MulEquiv.coe_mk, Equiv.coe_fn_mk, coverHom_coverMap,
        coverHom_surfaceRelator, map_pow]
      exact congrArg (· ^ 3) θ.1.2⟩)
    fun θ η => Subtype.ext (MulEquiv.ext fun x => coverHom_injective (by simp [coverAut]))

/-- The restriction commutes with the inclusion. -/
@[simp] theorem coverHom_coverRestrict (θ : coverStabilizer n)
    (x : FreeGroup (Fin (coverGenus n) ⊕ Fin (coverGenus n))) :
    coverHom n ((coverRestrict n θ).1 x) = θ.1.1 (coverHom n x) :=
  coverHom_coverMap θ x

/-- The cube of the twist restricts to the twist of the cover. -/
theorem coverRestrict_wordTwist_pow_three :
    coverRestrict n ⟨wordTwist (n + 1) ^ 3, wordTwist_pow_three_mem⟩ =
      wordTwist (coverGenus n) := by
  refine Subtype.ext (MulEquiv.ext fun x => coverHom_injective ?_)
  rw [coverHom_coverRestrict, coe_wordTwist, Subgroup.coe_pow, coe_wordTwist, ← map_pow,
    MulAut.conj_apply, MulAut.conj_apply, map_mul, map_mul, map_inv, coverHom_surfaceRelator]

end StableMappingClass.Kappa
