import Canon.Other.Proofs.Lemmas.Combinatorics.SurfaceWord.Abelianization
import Canon.Other.Proofs.Lemmas.GroupTheory.FreeGroupPairs
import Canon.Other.Proofs.Lemmas.GroupTheory.GenusTwoResiduallyFree
import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# Surface groups are residually free

The group of genus `n + 2` is the subgroup of that of genus two of the cyclic cover of degree
`n + 1`: the action of the latter on the sheets of the cover, labelled by the former, undoes the
inclusion. So all orientable surface groups are residually free.

## Main results

* `Canon.SurfaceWord.exists_injective_toGenusTwo`
* `Canon.SurfaceWord.exists_hom_freeGroup_orientableWord`
-/

open scoped commutatorElement

open Canon.CharacterVariety.CharacterRigidity (SurfaceGroup)

namespace Canon.SurfaceWord

variable {n : ℕ}

/-- The relation of the cover, from that of the base. -/
private lemma cover_relation {G : Type*} [Group G] {C α β : G} (h : C * ⁅α, β⁆ = 1) (n : ℕ) :
    C * ⁅α, β ^ (n + 1)⁆ *
      (List.ofFn fun i : Fin n => β ^ (n - i.val) * C * (β ^ (n - i.val))⁻¹).prod = 1 := by
  have hαβ : α * β * α⁻¹ = C⁻¹ * β := by
    rw [inv_eq_of_mul_eq_one_right h, commutatorElement_def, inv_mul_cancel_right]
  have hpow : ⁅α, β ^ (n + 1)⁆ = (C⁻¹ * β) ^ (n + 1) * (β ^ (n + 1))⁻¹ := by
    rw [commutatorElement_def, ← hαβ, conj_pow]
  rw [hpow]
  clear hpow
  induction n with
  | zero => simp
  | succ m ih =>
    rw [List.ofFn_succ, List.prod_cons]
    simp only [Fin.val_zero, Fin.val_succ, Nat.sub_zero, Nat.succ_sub_succ]
    refine Eq.trans ?_ ih
    rw [pow_succ (C⁻¹ * β) (m + 1), pow_succ β (m + 1)]
    group

variable (n) in
/-- The images of the generators in the group of genus two. -/
private def coverGen (x : Fin (n + 2) × Fin 2) : SurfaceGroup 2 :=
  Fin.cases (PresentedGroup.of (0, x.2))
    (Fin.cases (if x.2 = 0 then PresentedGroup.of (1, 0) else PresentedGroup.of (1, 1) ^ (n + 1))
      fun i => PresentedGroup.of (1, 1) ^ (n - i.val) * PresentedGroup.of (0, x.2) *
        (PresentedGroup.of (1, 1) ^ (n - i.val))⁻¹) x.1

/-- The relation of genus `n + 2`. -/
private lemma relation_add_two :
    ⁅(PresentedGroup.of (0, 0) : SurfaceGroup (n + 2)),
        (PresentedGroup.of (0, 1) : SurfaceGroup (n + 2))⁆ *
      (⁅(PresentedGroup.of (1, 0) : SurfaceGroup (n + 2)),
          (PresentedGroup.of (1, 1) : SurfaceGroup (n + 2))⁆ *
        (List.ofFn fun i : Fin n => ⁅(PresentedGroup.of (i.succ.succ, 0) : SurfaceGroup (n + 2)),
          (PresentedGroup.of (i.succ.succ, 1) : SurfaceGroup (n + 2))⁆).prod) = 1 := by
  have e : orientableWord (n + 2) =
      ⁅FreeGroup.of ((0 : Fin (n + 2)), (0 : Fin 2)), FreeGroup.of (0, 1)⁆ *
      (⁅FreeGroup.of ((1 : Fin (n + 2)), (0 : Fin 2)), FreeGroup.of (1, 1)⁆ *
        (List.ofFn fun i : Fin n => ⁅FreeGroup.of (i.succ.succ, (0 : Fin 2)),
          FreeGroup.of (i.succ.succ, 1)⁆).prod) := by
    simp [orientableWord, List.ofFn_succ]
  have h := congrArg (PresentedGroup.mk {orientableWord (n + 2)}) e
  rw [PresentedGroup.one_of_mem (Set.mem_singleton _), map_mul, map_mul, map_commutatorElement,
    map_commutatorElement, map_list_prod, List.map_ofFn] at h
  simp only [Function.comp_def, map_commutatorElement] at h
  exact h.symm

private lemma coverGen_zero (e : Fin 2) : coverGen n (0, e) = PresentedGroup.of (0, e) := rfl

private lemma coverGen_one (e : Fin 2) : coverGen n (1, e) =
    if e = 0 then PresentedGroup.of (1, 0) else PresentedGroup.of (1, 1) ^ (n + 1) := rfl

private lemma coverGen_succ_succ (i : Fin n) (e : Fin 2) : coverGen n (i.succ.succ, e) =
    PresentedGroup.of (1, 1) ^ (n - i.val) * PresentedGroup.of (0, e) *
      (PresentedGroup.of (1, 1) ^ (n - i.val))⁻¹ := rfl

variable (n) in
/-- The inclusion of the cover. -/
private def coverHom : SurfaceGroup (n + 2) →* SurfaceGroup 2 :=
  PresentedGroup.toGroup (f := coverGen n) fun r hr => by
    obtain rfl := Set.mem_singleton_iff.1 hr
    have h := cover_relation CharacterVariety.CharacterRigidity.commutator_mul_commutator n
    rw [mul_assoc] at h
    simp only [conjugate_commutatorElement] at h
    simp [orientableWord, List.ofFn_succ, map_list_prod, List.map_ofFn, Function.comp_def,
      map_commutatorElement, coverGen_zero, coverGen_one, coverGen_succ_succ]
    exact h

variable (n) in
/-- Left multiplication on each sheet. -/
private def sheetwise : (Fin (n + 1) → SurfaceGroup (n + 2)) →*
    Equiv.Perm (Fin (n + 1) × SurfaceGroup (n + 2)) where
  toFun f := Equiv.prodShear (Equiv.refl _) fun j => Equiv.mulLeft (f j)
  map_one' := by ext ⟨j, h⟩ <;> simp
  map_mul' f g := by ext ⟨j, h⟩ <;> simp

variable (n) in
/-- The lifts of the first handle, sheet by sheet. -/
private def lift₀ (e : Fin 2) (j : Fin (n + 1)) : SurfaceGroup (n + 2) :=
  Fin.cases (PresentedGroup.of (0, e))
    (fun i => (PresentedGroup.of (1, 1))⁻¹ * PresentedGroup.of (i.succ.succ, e) *
      PresentedGroup.of (1, 1)) j

variable (n) in
/-- The lifts of the loop of the second handle that stays on its sheet. -/
private def lift₁ (j : Fin (n + 1)) : SurfaceGroup (n + 2) :=
  (PresentedGroup.of (1, 1))⁻¹ *
    ((List.ofFn fun i : Fin n => ⁅(PresentedGroup.of (i.succ.succ, 0) : SurfaceGroup (n + 2)),
      PresentedGroup.of (i.succ.succ, 1)⁆).take j.val).prod⁻¹ *
    PresentedGroup.of (1, 1) * PresentedGroup.of (1, 0)

variable (n) in
/-- The loop that changes sheets. -/
private def turn : Equiv.Perm (Fin (n + 1) × SurfaceGroup (n + 2)) :=
  Equiv.prodShear (finRotate (n + 1)) fun j =>
    Equiv.mulLeft (if j = Fin.last n then PresentedGroup.of (1, 1) else 1)

private lemma turn_castSucc (i : Fin n) (h : SurfaceGroup (n + 2)) :
    turn n (i.castSucc, h) = (i.succ, h) := by
  simp [turn, Fin.ne_of_lt i.castSucc_lt_last]

private lemma turn_last (h : SurfaceGroup (n + 2)) :
    turn n (Fin.last n, h) = (0, PresentedGroup.of (1, 1) * h) := by
  simp [turn]

/-- The generators of genus two act on the sheets as the relation asks. -/
private lemma sheet_relation :
    sheetwise n (lift₁ n) * turn n =
      ⁅sheetwise n (lift₀ n 0), sheetwise n (lift₀ n 1)⁆⁻¹ * turn n * sheetwise n (lift₁ n) := by
  rw [← map_commutatorElement, ← map_inv]
  refine Equiv.ext fun ⟨j, h⟩ => ?_
  simp only [Equiv.Perm.mul_apply]
  induction j using Fin.lastCases with
  | last =>
    show sheetwise n (lift₁ n) (turn n (Fin.last n, h)) =
      sheetwise n _ (turn n (Fin.last n, lift₁ n (Fin.last n) * h))
    rw [turn_last, turn_last]
    refine Prod.ext rfl ?_
    show lift₁ n 0 * _ = ⁅lift₀ n 0, lift₀ n 1⁆⁻¹ 0 * _
    simp only [Pi.inv_apply, lift₁, Fin.val_zero, Fin.val_last, List.take_zero,
      List.prod_nil, inv_one, mul_one, List.take_of_length_le (List.length_ofFn.le)]
    simp only [commutatorElement_def, Pi.mul_apply, Pi.inv_apply, lift₀, Fin.cases_zero]
    have key := relation_add_two (n := n)
    generalize (List.ofFn fun i : Fin n => ⁅(PresentedGroup.of (i.succ.succ, 0) :
      SurfaceGroup (n + 2)), (PresentedGroup.of (i.succ.succ, 1) :
      SurfaceGroup (n + 2))⁆).prod = T at key ⊢
    rw [← mul_assoc] at key
    rw [← inv_eq_of_mul_eq_one_right key, commutatorElement_def, commutatorElement_def]
    group
  | cast i =>
    show sheetwise n (lift₁ n) (turn n (i.castSucc, h)) =
      sheetwise n _ (turn n (i.castSucc, lift₁ n i.castSucc * h))
    rw [turn_castSucc, turn_castSucc]
    refine Prod.ext rfl ?_
    show lift₁ n i.succ * h = ⁅lift₀ n 0, lift₀ n 1⁆⁻¹ i.succ * _
    simp only [lift₁, Fin.val_succ, Fin.val_castSucc, Pi.inv_apply]
    rw [List.prod_take_succ _ _ (by simp), List.getElem_ofFn]
    simp only [commutatorElement_def, Pi.mul_apply, Pi.inv_apply, lift₀, Fin.cases_succ, Fin.eta]
    group

variable (n) in
/-- The action of the group of genus two on the sheets. -/
private def sheetAction : SurfaceGroup 2 →* Equiv.Perm (Fin (n + 1) × SurfaceGroup (n + 2)) :=
  PresentedGroup.toGroup (f := fun x => if x.1 = 0 then sheetwise n (lift₀ n x.2)
      else if x.2 = 0 then sheetwise n (lift₁ n) else turn n) fun r hr => by
    obtain rfl := Set.mem_singleton_iff.1 hr
    have h := sheet_relation (n := n)
    simp only [orientableWord, List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil,
      mul_one, map_mul, map_commutatorElement, FreeGroup.lift_apply_of, Fin.succ_zero_eq_one,
      ↓reduceIte, one_ne_zero]
    rw [commutatorElement_def (sheetwise n (lift₁ n)), h]
    group

private lemma turn_pow (h : SurfaceGroup (n + 2)) :
    ∀ (m : ℕ) (hm : m < n + 1), (turn n ^ m) (0, h) = (⟨m, hm⟩, h)
  | 0, _ => rfl
  | m + 1, hm => by
    rw [pow_succ', Equiv.Perm.mul_apply, turn_pow h m (by omega)]
    exact turn_castSucc ⟨m, by omega⟩ h

private lemma turn_pow_last (h : SurfaceGroup (n + 2)) :
    (turn n ^ (n + 1)) (0, h) = (0, PresentedGroup.of (1, 1) * h) := by
  rw [pow_succ', Equiv.Perm.mul_apply, turn_pow h n n.lt_succ_self]
  exact turn_last h

/-- On the base sheet the action undoes the inclusion. -/
private lemma sheetAction_coverHom (x : SurfaceGroup (n + 2)) (h : SurfaceGroup (n + 2)) :
    sheetAction n (coverHom n x) (0, h) = (0, x * h) := by
  have hx : x ∈ Subgroup.closure (Set.range (PresentedGroup.of :
      Fin (n + 2) × Fin 2 → SurfaceGroup (n + 2))) := by
    rw [PresentedGroup.closure_range_of]; trivial
  induction hx using Subgroup.closure_induction generalizing h with
  | mem y hy =>
    obtain ⟨⟨j, e⟩, rfl⟩ := hy
    rw [coverHom, PresentedGroup.toGroup.of]
    induction j using Fin.cases with
    | zero => simp [coverGen, sheetAction, sheetwise, lift₀]
    | succ j =>
      induction j using Fin.cases with
      | zero =>
        show sheetAction n (if e = 0 then PresentedGroup.of (1, 0) else
          PresentedGroup.of (1, 1) ^ (n + 1)) (0, h) = _
        fin_cases e
        · simp [sheetAction, sheetwise, lift₁, mul_assoc]
        · simp [sheetAction, turn_pow_last]
      | succ i =>
        have hto : ∀ k, (turn n ^ (n - i.val)) (i.succ, k) = (0, PresentedGroup.of (1, 1) * k) :=
          fun k => by
            rw [show i.succ = ⟨i.val + 1, by omega⟩ from rfl, ← turn_pow _ (i.val + 1),
              ← Equiv.Perm.mul_apply, ← pow_add, show n - i.val + (i.val + 1) = n + 1 by omega,
              turn_pow_last]
        have hback : ((turn n ^ (n - i.val))⁻¹) (0, h) =
            (i.succ, (PresentedGroup.of (1, 1))⁻¹ * h) := by
          rw [Equiv.Perm.inv_def, Equiv.symm_apply_eq, hto, mul_inv_cancel_left]
        simp only [coverGen, Fin.cases_succ, map_mul, map_inv, map_pow, Equiv.Perm.mul_apply,
          sheetAction, PresentedGroup.toGroup.of, one_ne_zero, ↓reduceIte, hback]
        show (turn n ^ (n - i.val)) (i.succ, lift₀ n e i.succ * _) = _
        rw [hto]
        simp only [lift₀, Fin.cases_succ]
        group
  | one => simp
  | mul y z _ _ hy hz => rw [map_mul, map_mul, Equiv.Perm.mul_apply, hz, hy, mul_assoc]
  | inv y _ hy =>
    rw [map_inv, map_inv, Equiv.Perm.inv_def, Equiv.symm_apply_eq, hy, mul_inv_cancel_left]

/-- The groups of genus at least two embed in that of genus two. -/
theorem exists_injective_toGenusTwo (n : ℕ) :
    ∃ φ : SurfaceGroup (n + 2) →* SurfaceGroup 2, Function.Injective φ :=
  ⟨coverHom n, fun x y h => by
    have hx := sheetAction_coverHom x 1
    rw [h, sheetAction_coverHom y 1] at hx
    simpa using hx.symm⟩

/-- Every orientable surface group is residually free. -/
theorem exists_hom_freeGroup_orientableWord (g : ℕ) {w : SurfaceGroup g} (hw : w ≠ 1) :
    ∃ f : SurfaceGroup g →* FreeGroup (Fin 2), f w ≠ 1 := by
  by_cases hg : 2 ≤ g
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hg
    obtain ⟨φ, hφ⟩ := exists_injective_toGenusTwo n
    obtain ⟨f, hf⟩ := exists_hom_freeGroup_genusTwo (w := φ w) fun h =>
      hw (hφ (h.trans (map_one φ).symm))
    exact ⟨f.comp φ, hf⟩
  -- genus at most one: the group is abelian and free
  have hgen : ∀ x y : Fin g × Fin 2, Commute (PresentedGroup.of x : SurfaceGroup g)
      (PresentedGroup.of y) := by
    rintro ⟨i, a⟩ ⟨j, b⟩
    obtain rfl : g = 1 := by have := i.isLt; omega
    have h : ⁅(PresentedGroup.of (0, 0) : SurfaceGroup 1),
        (PresentedGroup.of (0, 1) : SurfaceGroup 1)⁆ = 1 := by
      have e : orientableWord 1 = ⁅FreeGroup.of ((0 : Fin 1), (0 : Fin 2)),
          FreeGroup.of (0, 1)⁆ := by simp [orientableWord, List.ofFn_succ]
      have h := congrArg (PresentedGroup.mk {orientableWord 1}) e
      rw [PresentedGroup.one_of_mem (Set.mem_singleton _), map_commutatorElement] at h
      exact h.symm
    rw [commutatorElement_eq_one_iff_commute] at h
    obtain rfl := Fin.eq_zero i
    obtain rfl := Fin.eq_zero j
    fin_cases a <;> fin_cases b
    exacts [Commute.refl _, h, h.symm, Commute.refl _]
  let _ : CommGroup (SurfaceGroup g) :=
    { (inferInstance : Group (SurfaceGroup g)) with
      mul_comm := fun x y => by
        refine PresentedGroup.generated_by _ (Subgroup.centralizer {y}) (fun a => ?_) x |>
          Subgroup.mem_centralizer_singleton_iff.1
        rw [Subgroup.mem_centralizer_singleton_iff]
        exact (Subgroup.mem_centralizer_singleton_iff.1
          (PresentedGroup.generated_by _ (Subgroup.centralizer {PresentedGroup.of a})
            (fun b => Subgroup.mem_centralizer_singleton_iff.2 (hgen b a)) y)).symm }
  obtain ⟨e⟩ := nonempty_addEquiv_abelianization_orientableWord g
  have he : e (Additive.ofMul (Abelianization.of w)) ≠ 0 := fun h => hw (by
    simpa using congrArg (Abelianization.equivOfComm (H := SurfaceGroup g)).symm
      (congrArg Additive.toMul (e.map_eq_zero_iff.1 h)))
  obtain ⟨i, hi⟩ := Function.ne_iff.1 he
  let c : SurfaceGroup g →* Multiplicative ℤ :=
    (AddMonoidHom.toMultiplicativeRight ((Pi.evalAddMonoidHom _ i).comp e.toAddMonoidHom)).comp
      Abelianization.of
  refine ⟨(zpowersHom _ (FreeGroup.of (0 : Fin 2))).comp c, fun h => hi ?_⟩
  have h' := injective_zpow_iff_not_isOfFinOrder.2
    (not_isOfFinOrder_of_isMulTorsionFree (FreeGroup.of_ne_one (0 : Fin 2)))
    (h.trans (zpow_zero (FreeGroup.of (0 : Fin 2))).symm)
  simpa [c] using h'

end Canon.SurfaceWord
