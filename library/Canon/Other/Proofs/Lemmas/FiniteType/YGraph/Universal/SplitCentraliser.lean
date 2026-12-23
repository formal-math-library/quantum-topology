import Canon.Other.Proofs.Lemmas.FiniteType.PureBraid.Linking
import Canon.Other.Proofs.Lemmas.FiniteType.YGraph.Universal.BoxValue
import Canon.Other.Proofs.Lemmas.FiniteType.YGraph.Universal.SplitLift

/-!
# The Borromean braid and a pure braid

The commutator of a pure braid with a conjugate of the Borromean braid, minus one, lifts with
weight two. A band with both ends off the three strands commutes with the Borromean braid, and
moving that braid to a ring takes one end of a band off the three strands.

## Main results

* `Canon.BraidGroup.of_commutator_borromeanBraid_mem_liftable`
-/

noncomputable section

namespace Canon.BraidGroup

open MonoidAlgebra
open scoped commutatorElement

variable {m n N r : ℕ}

/-- A pure braid on the left keeps the lifting weight. -/
theorem of_mul_mem_liftable {p : BraidGroup n} (hp : toPerm p = 1)
    {y : MonoidAlgebra ℚ (BraidGroup n)} (hy : y ∈ liftable n r) :
    of ℚ _ p * y ∈ liftable n r := by
  have := mul_mem_liftable (of_mem_pureInsertionSpan hp) hy
  rwa [zero_add] at this

/-- A pure braid on the right keeps the lifting weight. -/
theorem mul_of_mem_liftable {p : BraidGroup n} (hp : toPerm p = 1)
    {y : MonoidAlgebra ℚ (BraidGroup n)} (hy : y ∈ liftable n r) :
    y * of ℚ _ p ∈ liftable n r := by
  have := mul_mem_liftable_right hy (of_mem_pureInsertionSpan hp)
  rwa [add_zero] at this

/-- One has weight zero. -/
theorem one_mem_pureInsertionSpan (n : ℕ) :
    (1 : MonoidAlgebra ℚ (BraidGroup n)) ∈ pureInsertionSpan n 0 := by
  rw [← map_one (of ℚ (BraidGroup n))]
  exact of_mem_pureInsertionSpan (map_one _)

/-- A greater weight is a lesser one. -/
theorem pureInsertionSpan_antitone (n : ℕ) : Antitone (pureInsertionSpan n) := by
  refine antitone_nat_of_succ_le fun r => Submodule.span_le.2 ?_
  rintro _ ⟨p, g, hp, rfl⟩
  have hk : toPerm (g (Fin.last r) * borromeanBraid n * (g (Fin.last r))⁻¹) = 1 := by
    simp [toPerm_borromeanBraid]
  have hv : insertionProduct p (fun i => g i.castSucc) ∈ pureInsertionSpan n r :=
    Submodule.subset_span ⟨p, _, hp, rfl⟩
  have := mul_mem_pureInsertionSpan hv
    (sub_mem (of_mem_pureInsertionSpan hk) (one_mem_pureInsertionSpan n))
  rw [add_zero] at this
  show insertionProduct p g ∈ pureInsertionSpan n r
  convert this using 1
  simp only [insertionProduct, List.ofFn_succ', List.concat_eq_append, List.prod_append,
    List.prod_singleton, mul_assoc]

/-- A product lifts as soon as both factors do. -/
theorem of_mul_sub_one_mem {x y : BraidGroup n} (hy : toPerm y = 1)
    (hx : of ℚ _ x - 1 ∈ liftable n r) (hy' : of ℚ _ y - 1 ∈ liftable n r) :
    of ℚ _ (x * y) - 1 ∈ liftable n r := by
  rw [map_mul, show of ℚ _ x * of ℚ _ y - 1 =
    (of ℚ _ x - 1) * of ℚ _ y + (of ℚ _ y - 1) by noncomm_ring]
  exact add_mem (mul_of_mem_liftable hy hx) hy'

/-- An inverse lifts with the braid. -/
theorem of_inv_sub_one_mem {x : BraidGroup n} (hx : toPerm x = 1)
    (h : of ℚ _ x - 1 ∈ liftable n r) : of ℚ _ x⁻¹ - 1 ∈ liftable n r := by
  have := neg_mem (of_mul_mem_liftable (p := x⁻¹) (by simp [hx]) h)
  rw [mul_sub, mul_one, ← map_mul, inv_mul_cancel, map_one, neg_sub] at this
  exact this

/-- A conjugate lifts with the braid. -/
theorem of_conj_sub_one_mem (g : BraidGroup n) {x : BraidGroup n}
    (h : of ℚ _ x - 1 ∈ liftable n r) : of ℚ _ (g * x * g⁻¹) - 1 ∈ liftable n r := by
  have := conj_mem_liftable g h
  rwa [mul_sub, sub_mul, mul_one, ← map_mul, ← map_mul, ← map_mul, mul_inv_cancel, map_one] at this

variable (n) in
/-- The pure braids whose commutator with the Borromean braid lifts with weight two. -/
def liftingCentraliser : Subgroup (BraidGroup n) where
  carrier := {A | toPerm A = 1 ∧ of ℚ _ ⁅A, borromeanBraid n⁆ - 1 ∈ liftable n 2}
  one_mem' := ⟨map_one _, by rw [commutatorElement_one_left, map_one, sub_self]; exact zero_mem _⟩
  mul_mem' := fun {A B} hA hB => by
    refine ⟨by rw [map_mul, hA.1, hB.1, mul_one], ?_⟩
    rw [show ⁅A * B, borromeanBraid n⁆ = A * ⁅B, borromeanBraid n⁆ * A⁻¹ * ⁅A, borromeanBraid n⁆ by
      simp only [commutatorElement_def]; group]
    exact of_mul_sub_one_mem (by simp [map_commutatorElement, hA.1]) (of_conj_sub_one_mem A hB.2)
      hA.2
  inv_mem' := fun {A} hA => by
    refine ⟨by rw [map_inv, hA.1, inv_one], ?_⟩
    rw [show ⁅A⁻¹, borromeanBraid n⁆ = A⁻¹ * ⁅A, borromeanBraid n⁆⁻¹ * A⁻¹⁻¹ by
      simp only [commutatorElement_def]; group]
    exact of_conj_sub_one_mem _
      (of_inv_sub_one_mem (by simp [map_commutatorElement, hA.1]) hA.2)

/-- Commutators of pure braids lie in it. -/
theorem commutator_le_liftingCentraliser :
    ⁅pureBraidGroup n, pureBraidGroup n⁆ ≤ liftingCentraliser n := fun A hA => by
  have : (pureBraidGroup n).Normal := MonoidHom.normal_ker _
  have hA1 : toPerm A = 1 := Subgroup.commutator_le_left _ _ hA
  refine ⟨hA1, pureInsertionSpan_le_liftable ?_⟩
  have hb := toPerm_borromeanBraid n
  have ha := of_sub_one_mem_pureInsertionSpan hA
  have hc : of ℚ _ (borromeanBraid n) - 1 ∈ pureInsertionSpan n 1 := by
    simpa using of_conj_borromeanBraid_sub_one_mem (n := n) 1
  have := mul_mem_pureInsertionSpan (sub_mem (mul_mem_pureInsertionSpan ha hc)
    (mul_mem_pureInsertionSpan hc ha))
    (of_mem_pureInsertionSpan (p := A⁻¹ * (borromeanBraid n)⁻¹) (by simp [hA1, hb]))
  convert this using 1
  rw [show (of ℚ _ A - 1) * (of ℚ _ (borromeanBraid n) - 1) -
      (of ℚ _ (borromeanBraid n) - 1) * (of ℚ _ A - 1) =
      of ℚ _ (A * borromeanBraid n) - of ℚ _ (borromeanBraid n * A) by
    rw [map_mul, map_mul]; noncomm_ring, sub_mul, ← map_mul, ← map_mul]
  simp [commutatorElement_def, mul_assoc, ← MonoidAlgebra.one_def]

/-- It only depends on the classes modulo commutators. -/
theorem mem_liftingCentraliser_of_mul_inv {A A' : BraidGroup n} (hA : A ∈ liftingCentraliser n)
    (h : A' * A⁻¹ ∈ ⁅pureBraidGroup n, pureBraidGroup n⁆) : A' ∈ liftingCentraliser n := by
  simpa using mul_mem (commutator_le_liftingCentraliser h) hA

/-- A braid carrying the Borromean braid to a conjugate of its inverse keeps the centraliser. -/
theorem conj_mem_liftingCentraliser {g q A : BraidGroup n} (hq : toPerm q = 1)
    (hg : g⁻¹ * borromeanBraid n * g = q * (borromeanBraid n)⁻¹ * q⁻¹)
    (hA : A ∈ liftingCentraliser n) : g * A * g⁻¹ ∈ liftingCentraliser n := by
  refine ⟨by simp [hA.1], ?_⟩
  set b := borromeanBraid n
  have h : ⁅q⁻¹, A⁆ ∈ ⁅pureBraidGroup n, pureBraidGroup n⁆ :=
    Subgroup.commutator_mem_commutator (inv_mem (show q ∈ pureBraidGroup n from hq))
      (show A ∈ pureBraidGroup n from hA.1)
  have h' : q⁻¹ * A * q ∈ liftingCentraliser n :=
    mem_liftingCentraliser_of_mul_inv hA (by simpa [commutatorElement_def, mul_assoc] using h)
  have e : ⁅g * A * g⁻¹, b⁆ =
      g * q * (b⁻¹ * ⁅q⁻¹ * A * q, b⁆⁻¹ * b⁻¹⁻¹) * (g * q)⁻¹ := by
    have e₂ : ⁅g * A * g⁻¹, b⁆ = g * ⁅A, g⁻¹ * b * g⁆ * g⁻¹ := by
      simp only [commutatorElement_def]; group
    rw [e₂, hg]
    simp only [commutatorElement_def]
    group
  rw [e]
  exact of_conj_sub_one_mem _ (of_conj_sub_one_mem _
    (of_inv_sub_one_mem (by simp [map_commutatorElement, h'.1]) h'.2))

/-- The half twist of the first three strands inverts the Borromean braid. -/
theorem halfTwist_conj_borromeanBraid (hn : 3 ≤ n) :
    (natGen n 0 * natGen n 1 * natGen n 0)⁻¹ * borromeanBraid n *
      (natGen n 0 * natGen n 1 * natGen n 0) = (borromeanBraid n)⁻¹ := by
  have hb : natGen n 0 * natGen n 1 * natGen n 0 = natGen n 1 * natGen n 0 * natGen n 1 :=
    natGen_braid (i := 0) (by omega)
  rw [borromeanBraid, commutatorElement_inv]
  set a := natGen n 0
  set c := natGen n 1
  set D := a * c * a with hD
  have h₁ : D⁻¹ * a * D = c := by
    rw [mul_assoc, inv_mul_eq_iff_eq_mul]
    calc a * D = a * (c * a * c) := by rw [hb]
      _ = D * c := by simp [hD, mul_assoc]
  have h₂ : D⁻¹ * c * D = a := by
    rw [mul_assoc, inv_mul_eq_iff_eq_mul]
    calc c * D = c * a * c * a := by simp [hD, mul_assoc]
      _ = D * a := by rw [← hb]
  have key : D⁻¹ * ⁅a ^ 2, c ^ 2⁆ * D = ⁅(D⁻¹ * a * D) ^ 2, (D⁻¹ * c * D) ^ 2⁆ := by
    simp only [commutatorElement_def, pow_two]; group
  rw [key, h₁, h₂]

/-- The first generator carries the Borromean braid to a conjugate of its inverse. -/
theorem natGen_conj_borromeanBraid (hn : 3 ≤ n) :
    natGen n 0 * borromeanBraid n * (natGen n 0)⁻¹ =
      (natGen n 1 ^ 2)⁻¹ * (borromeanBraid n)⁻¹ * natGen n 1 ^ 2 := by
  have hb : natGen n 0 * natGen n 1 * natGen n 0 = natGen n 1 * natGen n 0 * natGen n 1 :=
    natGen_braid (i := 0) (by omega)
  rw [borromeanBraid]
  set a := natGen n 0
  set c := natGen n 1
  have hJ : Commute (a ^ 2) (c * a ^ 2 * c) := by
    refine Commute.pow_left ?_ 2
    calc a * (c * a ^ 2 * c) = a * c * a * a * c := by simp [pow_two, mul_assoc]
      _ = c * a * (c * a * c) := by rw [hb]; simp [mul_assoc]
      _ = c * a * (a * c * a) := by rw [hb]
      _ = c * a ^ 2 * c * a := by simp [pow_two, mul_assoc]
  have hX : a * c ^ 2 * a⁻¹ = (c ^ 2)⁻¹ * (c * a ^ 2 * c) := by
    have h₁ : a * c * a⁻¹ = c⁻¹ * a * c := by
      rw [mul_inv_eq_iff_eq_mul, mul_assoc, mul_assoc, eq_inv_mul_iff_mul_eq, ← mul_assoc,
        ← mul_assoc, ← hb]
    calc a * c ^ 2 * a⁻¹ = (a * c * a⁻¹) * (a * c * a⁻¹) := by simp [pow_two, mul_assoc]
      _ = _ := by rw [h₁]; simp [pow_two, mul_assoc]
  have e : a * ⁅a ^ 2, c ^ 2⁆ * a⁻¹ = ⁅a ^ 2, a * c ^ 2 * a⁻¹⁆ := by
    simp only [commutatorElement_def]; group
  rw [e, hX, commutatorElement_inv, commutatorElement_def, commutatorElement_def]
  calc a ^ 2 * ((c ^ 2)⁻¹ * (c * a ^ 2 * c)) * (a ^ 2)⁻¹ * ((c ^ 2)⁻¹ * (c * a ^ 2 * c))⁻¹
      = a ^ 2 * (c ^ 2)⁻¹ * ((c * a ^ 2 * c) * (a ^ 2)⁻¹) * (c * a ^ 2 * c)⁻¹ * c ^ 2 := by
        simp [mul_assoc]
    _ = _ := by rw [← hJ.inv_left.eq]; simp [mul_assoc]

/-- A band with both ends off the first three strands lies in the centraliser. -/
theorem exists_band_mem_liftingCentraliser {a x : Fin n} (ha : 3 ≤ (a : ℕ)) (hx : 3 ≤ (x : ℕ))
    (hax : a ≠ x) : ∃ g : pureBraidGroup n, IsBand a x g ∧
      (g : BraidGroup n) ∈ liftingCentraliser n := by
  have hn : 5 ≤ n := by have := a.isLt; have := x.isLt; have := Fin.val_ne_of_ne hax; omega
  let i : Fin (n - 1) := ⟨3, by omega⟩
  set τ := Equiv.swap (left i) a
  have hτ : ∀ y : Fin n, (y : ℕ) < 3 → τ y = y := fun y hy =>
    Equiv.swap_apply_of_ne_of_ne (Fin.ne_of_val_ne (by simp [left, i]; omega))
      (Fin.ne_of_val_ne (by omega))
  have hτ4 : 3 ≤ (τ (right i) : ℕ) := by
    by_contra h
    have := congrArg Fin.val (τ.injective (hτ _ (not_le.1 h)))
    simp only [right, i] at this h
    omega
  obtain ⟨u, hu, hup⟩ := exists_upper_toPerm_eq (d := 3) (Equiv.swap (τ (right i)) x * τ)
    fun y hy => by
      rw [Equiv.Perm.mul_apply, hτ y hy, Equiv.swap_apply_of_ne_of_ne (Fin.ne_of_val_ne (by omega))
        (Fin.ne_of_val_ne (by omega))]
  refine ⟨bandElement u i, ?_, (bandElement u i).2, ?_⟩
  · refine ⟨u, i, rfl, ?_⟩
    rw [hup, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
      show τ (left i) = a from Equiv.swap_apply_left _ _, Equiv.swap_apply_left,
      Equiv.swap_apply_of_ne_of_ne ?_ hax]
    rw [← Equiv.swap_apply_left (left i) a]
    exact τ.injective.ne (left_ne_right i)
  · have key : ∀ j < 2, Commute (bandElement u i : BraidGroup n) (natGen n j) := by
      intro j hj
      have hu' : Commute u (natGen n j) := by
        clear hup
        induction hu using Subgroup.closure_induction with
        | mem y hy =>
          obtain ⟨l, hl, rfl⟩ := hy
          rw [← natGen_val]
          exact commute_natGen (Or.inr (by omega))
        | one => exact Commute.one_left _
        | mul _ _ _ _ h h' => exact h.mul_left h'
        | inv _ _ h => exact h.inv_left
      have hi : Commute (σ i) (natGen n j) := by
        rw [← natGen_val]
        exact commute_natGen (Or.inr (by simp [i]; omega))
      exact (hu'.mul_left (hi.pow_left 2)).mul_left hu'.inv_left
    have hc : Commute (bandElement u i : BraidGroup n) (borromeanBraid n) := by
      have h0 := (key 0 (by omega)).pow_right 2
      have h1 := (key 1 (by omega)).pow_right 2
      exact ((h0.mul_right h1).mul_right h0.inv_right).mul_right h1.inv_right
    rw [commutatorElement_eq_one_iff_commute.2 hc, map_one, sub_self]
    exact zero_mem _

/-- Loops of commutators lie in the commutator subgroup of the pure braids. -/
theorem map_mem_commutator_pureBraidGroup {G : Type*} [Group G] {f : G →* BraidGroup n}
    (hf : ∀ x, toPerm (f x) = 1) {w : G} (hw : w ∈ commutator G) :
    f w ∈ ⁅pureBraidGroup n, pureBraidGroup n⁆ := by
  have h := Subgroup.map_commutator ⊤ ⊤ f
  rw [← commutator_def] at h
  have hle : (⊤ : Subgroup G).map f ≤ pureBraidGroup n := by
    rintro _ ⟨y, -, rfl⟩
    exact hf y
  exact Subgroup.commutator_mono hle hle (h.le (Subgroup.mem_map_of_mem f hw))

/-- The commutator of a pure braid with a loop of commutators lifts when the one with the loop of
the ring does. -/
theorem of_commutator_loop_mem_liftable (A : BraidGroup (m + 1)) (hA : toPerm A = 1)
    {w : FreeGroup (Fin m)} (hw : w ∈ commutator (FreeGroup (Fin m)))
    (h : of ℚ _ ⁅inclusion (Nat.le_add_right (m + 1) 2) A,
      outerLoop (m + 1) (FreeGroup.map Fin.castSucc w)⁆ - 1 ∈ liftable (m + 3) 2) :
    of ℚ _ ⁅A, FreeGroup.lift (lastLoop m) w⁆ - 1 ∈ liftable (m + 1) 2 := by
  set L := FreeGroup.lift (lastLoop m) w with hL
  set W := outerLoop (m + 1) (FreeGroup.map Fin.castSucc w) with hW
  set I := inclusion (Nat.le_add_right (m + 1) 2) with hI
  set G := I A with hG
  set E := (natGen (m + 3) (m + 1) ^ 2)⁻¹ * natGen (m + 3) m ^ 2 with hE
  have hEp : toPerm E = 1 := by
    rw [hE, natGen_of_lt (show m + 1 < m + 3 - 1 by omega),
      natGen_of_lt (show m < m + 3 - 1 by omega),
      map_mul, map_inv, toPerm_sq, toPerm_sq, inv_one, one_mul]
  have hGp : toPerm G = 1 := toPerm_inclusion _ A hA
  have hWK : W ∈ ⁅pureBraidGroup (m + 3), pureBraidGroup (m + 3)⁆ :=
    map_mem_commutator_pureBraidGroup (f := (outerLoop (m + 1)).comp (FreeGroup.map Fin.castSucc))
      (fun x => toPerm_outerLoop _) hw
  have hWp : toPerm W = 1 := toPerm_outerLoop _
  have hD : of ℚ _ (A * L * A⁻¹) - of ℚ _ L ∈ liftable (m + 1) 2 := by
    refine mem_liftable.2 fun φ => ?_
    set ψ : Fin (m + 3) → ℤ := Fin.snoc (Fin.snoc φ 0) 0
    have hring : ∀ β, closureClass (β * L) φ = closureClass (I β * E * W) ψ := fun β => by
      rw [← closureClass_ring β hw φ, inclusion_inclusion]
    have hone : ∀ β, closureClass β φ = closureClass (I β * E) ψ := fun β => by
      have := closureClass_ring β (one_mem (commutator (FreeGroup (Fin m)))) φ
      rw [map_one, map_one, map_one, mul_one, mul_one, inclusion_inclusion] at this
      exact this.symm
    set z : MonoidAlgebra ℚ (BraidGroup (m + 3)) :=
      of ℚ _ (G * E * G⁻¹) * ((of ℚ _ ⁅G, W⁆ - 1) * of ℚ _ W) +
        (of ℚ _ ⁅G, E⁆ - 1) * of ℚ _ E * (of ℚ _ W - 1) with hz
    have hzm : z ∈ liftable (m + 3) 2 := by
      refine add_mem ?_ (pureInsertionSpan_le_liftable ?_)
      · exact of_mul_mem_liftable (by simp [hEp]) (mul_of_mem_liftable hWp h)
      · have hGE : ⁅G, E⁆ ∈ ⁅pureBraidGroup (m + 3), pureBraidGroup (m + 3)⁆ :=
          Subgroup.commutator_mem_commutator hGp hEp
        have := mul_mem_pureInsertionSpan (mul_mem_pureInsertionSpan
          (of_sub_one_mem_pureInsertionSpan hGE) (of_mem_pureInsertionSpan hEp))
            (of_sub_one_mem_pureInsertionSpan hWK)
        exact this
    convert comp_inclusion_mem_liftSpace (Nat.le_add_right (m + 1) 2) (mem_liftable.1 hzm ψ) using 1
    funext β
    have hz' : z = of ℚ _ (G * E * W * G⁻¹) - of ℚ _ (E * W) -
        (of ℚ _ (G * E * G⁻¹) - of ℚ _ E) := by
      simp only [hz, sub_mul, mul_sub, one_mul, mul_one, ← map_mul, commutatorElement_def]
      simp only [mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one]
      abel
    have hconj : ∀ X : BraidGroup (m + 3),
        closureClass (I β * (G * X * G⁻¹)) ψ = closureClass (I (A⁻¹ * β * A) * X) ψ := fun X => by
      rw [← closureClass_conj_of_pure (I β * (G * X * G⁻¹)) hGp]
      congr 1
      simp [hG, mul_assoc]
    simp only [hz', mul_sub, map_sub, ← map_mul, classMap_of]
    rw [hconj E, ← hone, ← hone, ← closureClass_conj_of_pure β hA φ, sub_self, sub_zero,
      show G * E * W * G⁻¹ = G * (E * W) * G⁻¹ by simp [mul_assoc], hconj]
    simp only [← hI, ← mul_assoc]
    rw [← hring, ← hring, ← closureClass_conj_of_pure (β * A * L * A⁻¹) hA]
    congr 2
    simp [mul_assoc]
  have := mul_of_mem_liftable (p := L⁻¹)
    (by rw [map_inv, hL, toPerm_lift_lastLoop, inv_one]) hD
  rwa [sub_mul, ← map_mul, ← map_mul, mul_inv_cancel, map_one] at this

/-- Every band lies in the centraliser, by the number of its ends among the first three strands. -/
private theorem band_mem_liftingCentraliser (c : ℕ) : ∀ {n} (a x : Fin n) (g : pureBraidGroup n),
    IsBand a x g → (if (a : ℕ) < 3 then 1 else 0) + (if (x : ℕ) < 3 then 1 else 0) = c →
      (g : BraidGroup n) ∈ liftingCentraliser n := by
  induction c with
  | zero =>
    intro n a x g hg hc
    obtain ⟨g₀, h₀, hm⟩ := exists_band_mem_liftingCentraliser (a := a) (x := x)
      (by split_ifs at hc <;> omega) (by split_ifs at hc <;> omega) hg.ne
    refine mem_liftingCentraliser_of_mul_inv hm ?_
    rw [commutator_eq_pureSeries]
    exact coe_mem_pureSeries (x := g * g₀⁻¹) (h₀.mul_inv_mem hg)
  | succ c ih =>
    intro n a x g hg hc
    wlog ha : (a : ℕ) < 3 generalizing a x with H
    · refine H x a hg.symm (by omega) ?_
      split_ifs at hc <;> omega
    by_cases hn : n < 3
    · refine ⟨g.2, ?_⟩
      rw [show borromeanBraid n = 1 by simp [borromeanBraid, natGen, show ¬ 1 < n - 1 by omega],
        commutatorElement_one_right, map_one, sub_self]
      exact zero_mem _
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    let two : Fin (m + 1) := ⟨2, by omega⟩
    -- a band at the third strand: move the Borromean braid to a ring
    have base : ∀ (x : Fin (m + 1)) (g : pureBraidGroup (m + 1)), IsBand two x g →
        (if (x : ℕ) < 3 then 1 else 0) = c → (g : BraidGroup (m + 1)) ∈ liftingCentraliser _ := by
      intro x g hg hc
      refine ⟨g.2, ?_⟩
      set T := toLast m 2 with hT
      set w := loopAction (natGen m 0 ^ 2) (FreeGroup.of ⟨1, by omega⟩) *
        (FreeGroup.of (⟨1, by omega⟩ : Fin m))⁻¹ with hw
      have hwc : w ∈ commutator (FreeGroup (Fin m)) := loopAction_mul_inv_mem _ (by
        rw [natGen_of_lt (show 0 < m - 1 by omega)]; exact toPerm_sq _) _
      have hTb : T * borromeanBraid (m + 1) * T⁻¹ = FreeGroup.lift (lastLoop m) w := by
        have h0 : T * natGen (m + 1) 0 ^ 2 * T⁻¹ = inclusion m.le_succ (natGen m 0 ^ 2) := by
          rw [map_pow, inclusion_natGen m.le_succ (by omega),
            ← ((commute_toLast m (show 0 + 1 < 2 by omega)).pow_left 2).eq, mul_inv_cancel_right]
        rw [borromeanBraid, hw, map_mul, map_inv, inclusion_conj, FreeGroup.lift_apply_of,
          ← MulAut.conj_apply, map_commutatorElement, MulAut.conj_apply, MulAut.conj_apply, h0,
          commutatorElement_def]
        rfl
      have key := of_commutator_loop_mem_liftable (T * (g : BraidGroup (m + 1)) * T⁻¹) (by
        simp [show toPerm (g : BraidGroup (m + 1)) = 1 from g.2]) hwc ?_
      · have := of_conj_sub_one_mem T⁻¹ key
        convert this using 3
        rw [← hTb]
        simp [commutatorElement_def, mul_assoc]
      set I := inclusion (Nat.le_add_right (m + 1) 2) with hI
      set s := natGen (m + 3) m with hs
      set t := natGen (m + 3) (m + 1) with ht
      have hW : outerLoop (m + 1) (FreeGroup.map Fin.castSucc w) =
          t * s * I T * borromeanBraid (m + 3) * (t * s * I T)⁻¹ := by
        rw [outerLoop_eq_conj, ← outerLoop_eq_lift, outerLoop_eq_conj, ← hTb,
          ← inclusion_borromeanBraid (Nat.le_add_right (m + 1) 2) (by omega)]
        simp only [map_mul, map_inv, inclusion_inclusion, inclusion_natGen (m + 2).le_succ
          (show m < m + 2 - 1 by omega), hI, hs, ht]
        group
      set K := (I T)⁻¹ * (t * s) * I T with hK
      have hN : (pureBraidGroup (m + 3)).Normal := MonoidHom.normal_ker _
      obtain ⟨g', hg', hgb⟩ : ∃ g' : pureBraidGroup (m + 3), (g' : BraidGroup (m + 3)) = I g ∧
          IsBand two.castSucc.castSucc x.castSucc.castSucc g' :=
        ⟨pureInclusion (m + 2) (pureInclusion (m + 1) g), by
          rw [coe_pureInclusion, coe_pureInclusion, inclusion_inclusion],
          hg.pureInclusion.pureInclusion⟩
      have hk := hgb.conj_of_eq K⁻¹ ⟨_, hN.conj_mem _ g'.2 K⁻¹⟩ rfl
      have hII : ∀ y, inclusion (m + 2).le_succ (inclusion (m + 1).le_succ y) = I y := fun y =>
        inclusion_inclusion _ _ y
      have hIT : ∀ y : Fin (m + 1), toPerm (I T) y.castSucc.castSucc =
          (toPerm T y).castSucc.castSucc := fun y => by
        rw [← hII, toPerm_inclusion_castSucc, toPerm_inclusion_castSucc]
      have hT2 : toPerm T two = Fin.last m := toPerm_toLast m two
      have hp₁ : toPerm s = Equiv.swap (Fin.last m).castSucc.castSucc (Fin.last (m + 1)).castSucc :=
        by
        rw [hs, natGen_of_lt (by omega), toPerm_σ]; rfl
      have hp₂ : toPerm t = Equiv.swap (Fin.last (m + 1)).castSucc (Fin.last (m + 2)) := by
        rw [ht, natGen_of_lt (by omega), toPerm_σ]; rfl
      have hK2 : toPerm K⁻¹ two.castSucc.castSucc = (Fin.last (m + 1)).castSucc := by
        rw [map_inv, Equiv.Perm.inv_def, Equiv.symm_apply_eq, hK]
        have hfix : toPerm (I T) (Fin.last (m + 1)).castSucc = (Fin.last (m + 1)).castSucc := by
          rw [← hII, toPerm_inclusion_castSucc, toPerm_inclusion_last]
        simp only [map_mul, Equiv.Perm.mul_apply, map_inv, hfix, hp₁, Equiv.swap_apply_right, hp₂]
        rw [Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]),
          Equiv.Perm.inv_def, eq_comm, Equiv.symm_apply_eq, hIT, hT2]
      have hKx : toPerm K⁻¹ x.castSucc.castSucc = x.castSucc.castSucc := by
        rw [map_inv, Equiv.Perm.inv_def, Equiv.symm_apply_eq, hK]
        have hne : (toPerm T x : ℕ) ≠ m := fun h => hg.ne.symm
          ((toPerm T).injective ((Fin.ext h : toPerm T x = Fin.last m).trans hT2.symm))
        simp only [map_mul, Equiv.Perm.mul_apply, map_inv, hIT, hp₁, hp₂]
        rw [Equiv.swap_apply_of_ne_of_ne (a := (Fin.last m).castSucc.castSucc)
            (by simp [Fin.ext_iff]; omega) (by simp [Fin.ext_iff]; omega),
          Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff]; omega)
            (by simp [Fin.ext_iff]; omega),
          Equiv.Perm.inv_def, eq_comm, Equiv.symm_apply_eq, hIT]
      rw [hK2, hKx] at hk
      have hmem := ih _ _ _ hk (by simpa [show ¬ m + 1 < 3 by omega] using hc)
      have := of_conj_sub_one_mem (t * s * I T) hmem.2
      convert this using 3
      rw [hW]
      simp only [hg', hK, hI, map_mul, map_inv, commutatorElement_def]
      group
    -- carry the first end to the third strand
    have hnat : ∀ j : ℕ, (hj : j < 2) → toPerm (natGen (m + 1) j) =
        Equiv.swap ⟨j, by omega⟩ ⟨j + 1, by omega⟩ := fun j hj => toPerm_natGen m (by omega)
    set D := natGen (m + 1) 0 * natGen (m + 1) 1 * natGen (m + 1) 0 with hDdef
    have hD : toPerm D = Equiv.swap ⟨0, by omega⟩ two := by
      rw [hDdef, map_mul, map_mul, hnat 0 (by omega), hnat 1 (by omega)]
      exact Equiv.ext fun y => by
        simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_def, Fin.ext_iff, two]
        split_ifs <;> simp_all
    have hP : (pureBraidGroup (m + 1)).Normal := MonoidHom.normal_ker _
    have count : ∀ (p q : Fin (m + 1)), (p : ℕ) < 3 → (q : ℕ) < 3 → ∀ y : Fin (m + 1),
        ((Equiv.swap p q y : Fin (m + 1)) : ℕ) < 3 ↔ (y : ℕ) < 3 := fun p q hp hq y => by
      rw [Equiv.swap_apply_def]
      split_ifs with h h'
      · subst h; exact iff_of_true hq hp
      · subst h'; exact iff_of_true hp hq
      · rfl
    have hc' : (if (x : ℕ) < 3 then 1 else 0) = c := by
      rw [if_pos ha] at hc
      split_ifs at hc ⊢ <;> omega
    have h0 : ∀ (x : Fin (m + 1)) (g : pureBraidGroup (m + 1)), IsBand ⟨0, by omega⟩ x g →
        (if (x : ℕ) < 3 then 1 else 0) = c → (g : BraidGroup (m + 1)) ∈ liftingCentraliser _ := by
      intro x g hg hc
      have h' := hg.conj_of_eq D⁻¹ ⟨_, hP.conj_mem _ g.2 D⁻¹⟩ rfl
      rw [map_inv, hD, Equiv.swap_inv, Equiv.swap_apply_left] at h'
      have := conj_mem_liftingCentraliser (g := D) (q := 1) (map_one _) (by
        rw [one_mul, inv_one, mul_one]
        exact halfTwist_conj_borromeanBraid (by omega))
          (base _ _ h' (by
            simpa only [count ⟨0, by omega⟩ two (show 0 < 3 by omega) (show 2 < 3 by omega) x]
              using hc))
      simpa [mul_assoc] using this
    obtain h | h | h : (a : ℕ) = 0 ∨ (a : ℕ) = 1 ∨ (a : ℕ) = 2 := by omega
    · exact h0 x g ((show a = ⟨0, by omega⟩ from Fin.ext h) ▸ hg) hc'
    · have hg : IsBand ⟨1, by omega⟩ x g := (show a = ⟨1, by omega⟩ from Fin.ext h) ▸ hg
      set s := natGen (m + 1) 0 with hs
      have h' := hg.conj_of_eq s ⟨_, hP.conj_mem _ g.2 s⟩ rfl
      rw [hs, hnat 0 (by omega), Equiv.swap_apply_right] at h'
      have := conj_mem_liftingCentraliser (g := s⁻¹) (q := (natGen (m + 1) 1 ^ 2)⁻¹) (by
        rw [natGen_of_lt (show 1 < m + 1 - 1 by omega), map_inv, toPerm_sq, inv_one]) (by
        rw [inv_inv, inv_inv]; exact natGen_conj_borromeanBraid (by omega))
          (h0 _ _ h' (by
            simpa only [count ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp) (by simp) x] using hc'))
      simpa [hs, mul_assoc] using this
    · exact base x g ((show a = two from Fin.ext h) ▸ hg) hc'

/-- The commutator of a pure braid with the Borromean braid lifts with weight two. -/
theorem of_commutator_borromeanBraid_mem_liftable {A : BraidGroup n} (hA : toPerm A = 1)
    (g : BraidGroup n) :
    of ℚ _ ⁅A, g * borromeanBraid n * g⁻¹⁆ - 1 ∈ liftable n 2 := by
  have htop : ∀ B : pureBraidGroup n, (B : BraidGroup n) ∈ liftingCentraliser n := fun B =>
    ((closure_bands n).ge.trans ((Subgroup.closure_le
      ((liftingCentraliser n).comap (pureBraidGroup n).subtype)).2
        fun _ ⟨a, x, h⟩ => band_mem_liftingCentraliser _ a x _ h rfl)) (Subgroup.mem_top B)
  have h := of_conj_sub_one_mem g
    (htop ⟨g⁻¹ * A * g, show toPerm (g⁻¹ * A * g) = 1 by simp [hA]⟩).2
  convert h using 3
  simp [commutatorElement_def, mul_assoc]

end Canon.BraidGroup
