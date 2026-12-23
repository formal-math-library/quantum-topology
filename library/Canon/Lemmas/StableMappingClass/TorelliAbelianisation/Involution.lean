/-
An automorphism of the surface word that negates homology and inverts the basic bounding pair map.
-/
import Canon.Lemmas.StableMappingClass.Johnson.WordTorelli

/-!
# An automorphism that negates homology

For `g ≥ 2` we give an automorphism `negation` of the free group on `a i`, `b i` that fixes the
surface word and negates every exponent vector.  On each handle after the first two it is the
half twist `a ↦ ⁅a, b⁆ a⁻¹`, `b ↦ a b⁻¹ a⁻¹`; on the first two handles it exchanges the two
curves of the bounding pair of genus one cut off by the first handle.

## Main results

* `StableMappingClass.TorelliAbelianisation.negation_mem_wordStabilizer`
* `StableMappingClass.TorelliAbelianisation.homAction_negation`
* `StableMappingClass.TorelliAbelianisation.negation_conj_eq_inv`: it inverts the bounding pair
  map of genus one on the first two handles.
-/

open scoped commutatorElement
open Surface.Johnson (genA genB autOfImages autOfImages_of wordStabilizer Homology)

noncomputable section

namespace StableMappingClass.TorelliAbelianisation

variable (n : ℕ)

variable {G : Type*} [Group G]

/-- The half twist of a handle keeps its commutator. -/
theorem commutator_halfTwist (a b : G) : ⁅⁅a, b⁆ * a⁻¹, a * b⁻¹ * a⁻¹⁆ = ⁅a, b⁆ := by
  simp [commutatorElement_def, mul_assoc]

/-- The inverse half twist of a handle keeps its commutator. -/
theorem commutator_halfTwistInv (a b : G) :
    ⁅a⁻¹ * ⁅a, b⁆, ⁅a, b⁆⁻¹ * a * b⁻¹ * a⁻¹ * ⁅a, b⁆⁆ = ⁅a, b⁆ := by
  simp [commutatorElement_def, mul_assoc]

variable (n : ℕ)

/-- The second handle is not the first. -/
theorem one_ne_zero_fin : (1 : Fin (n + 2)) ≠ 0 := by simp

/-- The loop `⁅a₀, b₀⁆ a₁ b₁ a₁⁻¹`, the second curve of the basic bounding pair. -/
def pairLoop : FreeGroup (Fin (n + 2) ⊕ Fin (n + 2)) :=
  ⁅genA (0 : Fin (n + 2)), genB (0 : Fin (n + 2))⁆ * genA (1 : Fin (n + 2)) *
    genB (1 : Fin (n + 2)) * (genA (1 : Fin (n + 2)))⁻¹

/-- The element conjugating the first handle under `negation`. -/
def negationConj : FreeGroup (Fin (n + 2) ⊕ Fin (n + 2)) :=
  pairLoop n * (genB (1 : Fin (n + 2)))⁻¹ * (genA (1 : Fin (n + 2)))⁻¹

/-- The element conjugating the first handle under the inverse of `negation`. -/
def negationInvConj : FreeGroup (Fin (n + 2) ⊕ Fin (n + 2)) :=
  genB (1 : Fin (n + 2)) * (genA (1 : Fin (n + 2)))⁻¹ * (pairLoop n)⁻¹

/-- The images of the generators under `negation`. -/
def negationGen : Fin (n + 2) ⊕ Fin (n + 2) → FreeGroup (Fin (n + 2) ⊕ Fin (n + 2)) :=
  Sum.elim
    (fun j => if j = 0 then negationConj n * (⁅genA j, genB j⁆ * (genA j)⁻¹) * (negationConj n)⁻¹
      else if j = 1 then pairLoop n * (genA j)⁻¹ * (pairLoop n)⁻¹
      else ⁅genA j, genB j⁆ * (genA j)⁻¹)
    (fun j => if j = 0 then
        negationConj n * (genA j * (genB j)⁻¹ * (genA j)⁻¹) * (negationConj n)⁻¹
      else if j = 1 then (pairLoop n)⁻¹ else genA j * (genB j)⁻¹ * (genA j)⁻¹)

/-- The images of the generators under the inverse of `negation`. -/
def negationInvGen : Fin (n + 2) ⊕ Fin (n + 2) → FreeGroup (Fin (n + 2) ⊕ Fin (n + 2)) :=
  Sum.elim
    (fun j => if j = 0 then
        negationInvConj n * ((genA j)⁻¹ * ⁅genA j, genB j⁆) * (negationInvConj n)⁻¹
      else if j = 1 then genB j * (genA j)⁻¹ * (genB j)⁻¹
      else (genA j)⁻¹ * ⁅genA j, genB j⁆)
    (fun j => if j = 0 then negationInvConj n *
        (⁅genA j, genB j⁆⁻¹ * genA j * (genB j)⁻¹ * (genA j)⁻¹ * ⁅genA j, genB j⁆) *
        (negationInvConj n)⁻¹
      else if j = 1 then genB j * (pairLoop n)⁻¹ * (genB j)⁻¹
      else ⁅genA j, genB j⁆⁻¹ * genA j * (genB j)⁻¹ * (genA j)⁻¹ * ⁅genA j, genB j⁆)

/-- `negation` moves the loop of the bounding pair to a conjugate of the inverse of the other
curve. -/
theorem lift_negationGen_pairLoop : FreeGroup.lift (negationGen n) (pairLoop n) =
    pairLoop n * (genB (1 : Fin (n + 2)))⁻¹ * (pairLoop n)⁻¹ := by
  conv_lhs => rw [pairLoop]
  simp only [map_mul, map_inv, map_commutatorElement, FreeGroup.lift_apply_of, negationGen,
    Sum.elim_inl, Sum.elim_inr, if_pos, one_ne_zero_fin, if_false, ← conjugate_commutatorElement,
    commutator_halfTwist]
  simp only [negationConj, pairLoop]
  generalize ⁅genA (0 : Fin (n + 2)), genB (0 : Fin (n + 2))⁆ = u
  group

/-- The inverse of `negation` moves the loop of the bounding pair to `b₁⁻¹`. -/
theorem lift_negationInvGen_pairLoop :
    FreeGroup.lift (negationInvGen n) (pairLoop n) = (genB (1 : Fin (n + 2)))⁻¹ := by
  conv_lhs => rw [pairLoop]
  simp only [map_mul, map_inv, map_commutatorElement, FreeGroup.lift_apply_of, negationInvGen,
    Sum.elim_inl, Sum.elim_inr, if_pos, one_ne_zero_fin, if_false, ← conjugate_commutatorElement,
    commutator_halfTwistInv]
  simp only [negationInvConj, pairLoop]
  generalize ⁅genA (0 : Fin (n + 2)), genB (0 : Fin (n + 2))⁆ = u
  group

/-- The inverse of `negation` moves one conjugating element to the inverse of the other. -/
theorem lift_negationInvGen_negationConj :
    FreeGroup.lift (negationInvGen n) (negationConj n) = (negationInvConj n)⁻¹ := by
  rw [negationConj, map_mul, map_mul, map_inv, map_inv, lift_negationInvGen_pairLoop]
  simp [negationInvGen, negationInvConj, mul_assoc]

/-- `negation` moves one conjugating element to the inverse of the other. -/
theorem lift_negationGen_negationInvConj :
    FreeGroup.lift (negationGen n) (negationInvConj n) = (negationConj n)⁻¹ := by
  rw [negationInvConj, map_mul, map_mul, map_inv, map_inv, lift_negationGen_pairLoop]
  simp [negationGen, negationConj, mul_assoc]

/-- The two maps are inverse on the generators. -/
theorem lift_negationInvGen_negationGen (x : Fin (n + 2) ⊕ Fin (n + 2)) :
    FreeGroup.lift (negationInvGen n) (negationGen n x) = FreeGroup.of x := by
  rcases x with j | j
  all_goals
    rcases (by tauto : j = 0 ∨ j = 1 ∨ (j ≠ 0 ∧ j ≠ 1)) with rfl | rfl | ⟨h, h'⟩
  all_goals simp only [negationGen, Sum.elim_inl, Sum.elim_inr, if_pos, one_ne_zero_fin,
    map_mul, map_inv, map_commutatorElement, lift_negationInvGen_negationConj,
    lift_negationInvGen_pairLoop, if_neg, *, not_false_eq_true]
  all_goals try simp only [FreeGroup.lift_apply_of, negationInvGen, Sum.elim_inl, Sum.elim_inr,
    if_pos, one_ne_zero_fin, ← conjugate_commutatorElement, commutator_halfTwistInv,
    if_neg, *, not_false_eq_true]
  all_goals simp [negationInvConj, commutatorElement_def, mul_assoc]

/-- The two maps are inverse on the generators. -/
theorem lift_negationGen_negationInvGen (x : Fin (n + 2) ⊕ Fin (n + 2)) :
    FreeGroup.lift (negationGen n) (negationInvGen n x) = FreeGroup.of x := by
  rcases x with j | j
  all_goals
    rcases (by tauto : j = 0 ∨ j = 1 ∨ (j ≠ 0 ∧ j ≠ 1)) with rfl | rfl | ⟨h, h'⟩
  all_goals simp only [negationInvGen, Sum.elim_inl, Sum.elim_inr, if_pos, one_ne_zero_fin,
    map_mul, map_inv, map_commutatorElement, lift_negationGen_negationInvConj,
    lift_negationGen_pairLoop, if_neg, *, not_false_eq_true]
  all_goals try simp only [FreeGroup.lift_apply_of, negationGen, Sum.elim_inl, Sum.elim_inr,
    if_pos, one_ne_zero_fin, ← conjugate_commutatorElement, commutator_halfTwist,
    if_neg, *, not_false_eq_true]
  all_goals simp [negationConj, commutatorElement_def, mul_assoc]

/-- An automorphism fixing the word that acts as `-1` on homology. -/
def negation : MulAut (FreeGroup (Fin (n + 2) ⊕ Fin (n + 2))) :=
  autOfImages (negationGen n) (negationInvGen n) (lift_negationInvGen_negationGen n)
    (lift_negationGen_negationInvGen n)

/-- `negation` on a generator. -/
@[simp] theorem negation_of (x : Fin (n + 2) ⊕ Fin (n + 2)) :
    negation n (FreeGroup.of x) = negationGen n x :=
  autOfImages_of x

/-- `negation` fixes the commutator of every handle after the first two. -/
theorem negation_comm_of_ne {j : Fin (n + 2)} (h : j ≠ 0) (h' : j ≠ 1) :
    negation n ⁅genA j, genB j⁆ = ⁅genA j, genB j⁆ := by
  rw [map_commutatorElement, negation_of, negation_of]
  simp only [negationGen, Sum.elim_inl, Sum.elim_inr, if_neg h, if_neg h']
  exact commutator_halfTwist _ _

/-- `negation` conjugates the commutator of the first handle. -/
theorem negation_comm_zero :
    negation n ⁅genA (0 : Fin (n + 2)), genB (0 : Fin (n + 2))⁆ =
      negationConj n * ⁅genA (0 : Fin (n + 2)), genB (0 : Fin (n + 2))⁆ *
        (negationConj n)⁻¹ := by
  rw [map_commutatorElement, negation_of, negation_of]
  simp only [negationGen, Sum.elim_inl, Sum.elim_inr, if_pos, ← conjugate_commutatorElement,
    commutator_halfTwist]

/-- `negation` fixes the product of the first two commutators. -/
theorem negation_comm_zero_mul_comm_one :
    negation n (⁅genA (0 : Fin (n + 2)), genB (0 : Fin (n + 2))⁆ *
        ⁅genA (1 : Fin (n + 2)), genB (1 : Fin (n + 2))⁆) =
      ⁅genA (0 : Fin (n + 2)), genB (0 : Fin (n + 2))⁆ *
        ⁅genA (1 : Fin (n + 2)), genB (1 : Fin (n + 2))⁆ := by
  rw [map_mul, negation_comm_zero, map_commutatorElement, negation_of, negation_of]
  simp only [negationGen, Sum.elim_inl, Sum.elim_inr, one_ne_zero_fin, if_false, if_pos]
  rw [negationConj, pairLoop]
  generalize ⁅genA (0 : Fin (n + 2)), genB (0 : Fin (n + 2))⁆ = u
  simp only [commutatorElement_def]
  group

/-- `negation` fixes the surface word. -/
theorem negation_mem_wordStabilizer : negation n ∈ wordStabilizer (n + 2) := by
  refine Surface.Johnson.mem_wordStabilizer ?_
  simp only [← map_commutatorElement]
  rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_succ (f := fun i => ⁅genA i, genB i⁆),
    List.ofFn_succ]
  simp only [List.prod_cons, Fin.succ_zero_eq_one, ← mul_assoc, ← map_mul,
    negation_comm_zero_mul_comm_one]
  congr 3
  funext i
  exact negation_comm_of_ne n (Fin.succ_ne_zero _) fun h =>
    Fin.succ_ne_zero i (Fin.succ_injective _ (h.trans Fin.succ_zero_eq_one.symm))

/-- `negation` acts as `-1` on exponent vectors. -/
theorem homAction_negation (v : Homology (n + 2)) :
    Johnson.homAction (n + 2) (negation n) v = -v := by
  have e : (Johnson.homAction (n + 2) (negation n)).toLinearMap = -LinearMap.id := by
    refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring ?_
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, LinearMap.neg_apply, LinearMap.id_coe,
      id_eq, LinearEquiv.coe_coe]
    rw [← Surface.Johnson.expo_of, Johnson.homAction_expo, negation_of]
    rcases x with j | j
    all_goals
      rcases (by tauto : j = 0 ∨ j = 1 ∨ (j ≠ 0 ∧ j ≠ 1)) with rfl | rfl | ⟨h, h'⟩
    all_goals simp [negationGen, pairLoop, commutatorElement_def, *]
  simpa using LinearMap.congr_fun e v

/-- Conjugation by `negation` inverts the bounding pair map that conjugates the first handle by
`pairLoop` and multiplies `a₁` by `⁅a₀, b₀⁆` on the left. -/
theorem negation_conj_eq_inv {α : MulAut (FreeGroup (Fin (n + 2) ⊕ Fin (n + 2)))}
    (hA : α (genA (0 : Fin (n + 2))) = pairLoop n * genA (0 : Fin (n + 2)) * (pairLoop n)⁻¹)
    (hB : α (genB (0 : Fin (n + 2))) = pairLoop n * genB (0 : Fin (n + 2)) * (pairLoop n)⁻¹)
    (hA' : α (genA (1 : Fin (n + 2))) =
      ⁅genA (0 : Fin (n + 2)), genB (0 : Fin (n + 2))⁆ * genA (1 : Fin (n + 2)))
    (hB' : α (genB (1 : Fin (n + 2))) = genB (1 : Fin (n + 2)))
    (hne : ∀ j, j ≠ 0 → j ≠ 1 → α (genA j) = genA j ∧ α (genB j) = genB j) :
    negation n * α * (negation n)⁻¹ = α⁻¹ := by
  suffices h : α * negation n * α = negation n by
    calc negation n * α * (negation n)⁻¹
        = α⁻¹ * (α * negation n * α) * (negation n)⁻¹ := by group
      _ = α⁻¹ := by rw [h, mul_inv_cancel_right]
  refine MulEquiv.toMonoidHom_injective (FreeGroup.ext_hom _ _ fun x => ?_)
  simp only [MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_coe, MulAut.mul_apply, negation_of]
  have hu : α ⁅genA (0 : Fin (n + 2)), genB (0 : Fin (n + 2))⁆ =
      pairLoop n * ⁅genA (0 : Fin (n + 2)), genB (0 : Fin (n + 2))⁆ * (pairLoop n)⁻¹ := by
    rw [map_commutatorElement, hA, hB, conjugate_commutatorElement]
  have hw : α (pairLoop n) = pairLoop n := by
    simp only [pairLoop, map_mul, map_inv, hu, hA', hB']
    group
  have hr : α (negationConj n) =
      negationConj n * ⁅genA (0 : Fin (n + 2)), genB (0 : Fin (n + 2))⁆⁻¹ := by
    simp only [negationConj, map_mul, map_inv, hw, hA', hB']
    group
  have hι : negation n (pairLoop n) =
      pairLoop n * (genB (1 : Fin (n + 2)))⁻¹ * (pairLoop n)⁻¹ :=
    lift_negationGen_pairLoop n
  rcases x with j | j
  all_goals
    rcases (by tauto : j = 0 ∨ j = 1 ∨ (j ≠ 0 ∧ j ≠ 1)) with rfl | rfl | ⟨h, h'⟩
  all_goals first
    | rw [hA] | rw [hB] | rw [hA'] | rw [hB'] | rw [(hne _ h h').1] | rw [(hne _ h h').2]
  all_goals simp only [map_mul, map_inv, negation_comm_zero, negation_of, negationGen,
    Sum.elim_inl, Sum.elim_inr, if_pos, one_ne_zero_fin, if_neg, not_false_eq_true, *]
  all_goals try simp only [map_commutatorElement, (hne _ _ _).1,
    (hne _ _ _).2, *, ne_eq, not_false_eq_true]
  all_goals try simp only [negationConj, pairLoop]
  all_goals generalize ⁅genA (0 : Fin (n + 2)), genB (0 : Fin (n + 2))⁆ = u
  all_goals group

end StableMappingClass.TorelliAbelianisation
