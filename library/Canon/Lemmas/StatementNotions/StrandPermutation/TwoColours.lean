/-
All permutations of parallels act in the theory of two colours.
-/
import Canon.Lemmas.StatementNotions.CapCup.Colours

/-!
# All permutations of parallels in the theory of two colours

In the lasagna algebra of colourings by the colours `1` and `-1` the torus has the value `2`, as in
`gl₂` homology, so `id - ⌣ ∘ ⌢` is an involution.  We write down an action of all permutations of
the parallels of a cable, whatever their directions: a permutation moves colours, where a parallel
that comes to run the other way gets the other colour, with a sign from the colours of the parallels
against the component.  Braids and the exchange of the last two parallels of opposite directions act
by it.

## Main definitions and results

* `StatementNotions.TwoColours.act`: the action.
* `StatementNotions.TwoColours.act_mul`: it is one.
* `StatementNotions.TwoColours.act_keep`, `StatementNotions.TwoColours.act_exchange_apply`: its values.
-/

open scoped Manifold ContDiff Topology DirectSum
open Metric Set Lasagna FloerLinks.ColouringTheory

noncomputable section

namespace StatementNotions.TwoColours

variable {R : Type} [CommRing R] {m : ℕ}
  {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {c : (Fin m → ℕ) × (Fin m → ℕ)}

/-- The direction of a strand as a sign. -/
def dir (a : Strand c) : ℤˣ := Sum.elim (fun _ => 1) (fun _ => -1) a.2

/-- The colours moved by a permutation of the parallels: each parallel gets the colour of its image,
the other one if the two have opposite directions. -/
def move (σ : ∀ i, Equiv.Perm (Fin (c.1 i) ⊕ Fin (c.2 i))) (χ : Strand c → ℤˣ) (a : Strand c) :
    ℤˣ :=
  dir a * dir ⟨a.1, σ a.1 a.2⟩ * χ ⟨a.1, σ a.1 a.2⟩

theorem move_mul (σ τ : ∀ i, Equiv.Perm (Fin (c.1 i) ⊕ Fin (c.2 i))) (χ : Strand c → ℤˣ) :
    move (σ * τ) χ = move τ (move σ χ) := by
  funext a
  simp only [move, Pi.mul_apply, Equiv.Perm.mul_apply]
  have h := Int.units_mul_self (dir (⟨a.1, τ a.1 a.2⟩ : Strand c))
  calc _ = dir a * (dir ⟨a.1, τ a.1 a.2⟩ * dir ⟨a.1, τ a.1 a.2⟩) * dir ⟨a.1, σ a.1 (τ a.1 a.2)⟩ *
        χ ⟨a.1, σ a.1 (τ a.1 a.2)⟩ := by rw [h, mul_one]
    _ = _ := by simp only [mul_assoc]

/-- The product of the colours of the parallels directed against their components. -/
def backSign (χ : Strand c → ℤˣ) : ℤˣ :=
  ∏ a : Strand c, Sum.elim (fun _ => 1) (fun _ => χ a) a.2

/-- **The action of all permutations of parallels** on the functions on colourings. -/
def act (R : Type) [CommRing R] (T : Knot.Tube L)
    (σ : ∀ i, Equiv.Perm (Fin (c.1 i) ⊕ Fin (c.2 i))) (d : ℤ × ℤ) :
    Module.End R ((colouringTheory ℤˣ R).space (cable T c) d) where
  toFun v e := ((backSign (colours T e) * backSign (move σ (colours T e)) : ℤˣ) : ℤ) •
    v ((colours T).symm (move σ (colours T e)))
  map_add' _ _ := funext fun _ => smul_add _ _ _
  map_smul' r _ := funext fun _ => (smul_comm r _ _).symm

theorem act_apply (T : Knot.Tube L) (σ : ∀ i, Equiv.Perm (Fin (c.1 i) ⊕ Fin (c.2 i))) (d : ℤ × ℤ)
    (v : (colouringTheory ℤˣ R).space (cable T c) d) (e : LocallyConstant (cable T c).carrier ℤˣ) :
    act R T σ d v e = ((backSign (colours T e) * backSign (move σ (colours T e)) : ℤˣ) : ℤ) •
      v ((colours T).symm (move σ (colours T e))) := rfl

/-- It is an action. -/
theorem act_mul (T : Knot.Tube L) (σ τ : ∀ i, Equiv.Perm (Fin (c.1 i) ⊕ Fin (c.2 i))) :
    act R T (σ * τ) = act R T σ * act R T τ := by
  funext d
  refine LinearMap.ext fun v => funext fun e => ?_
  show _ = act R T σ d (act R T τ d v) e
  have h : ∀ a b b' : ℤˣ, a * b' = a * b * (b * b') := fun a b b' => by
    rw [mul_assoc, ← mul_assoc b, Int.units_mul_self, one_mul]
  rw [act_apply, act_apply, act_apply, Equiv.apply_symm_apply, move_mul, smul_smul,
    ← Units.val_mul, ← h]

theorem act_one (T : Knot.Tube L) :
    act R T (1 : ∀ i, Equiv.Perm (Fin (c.1 i) ⊕ Fin (c.2 i))) = 1 := by
  funext d
  refine LinearMap.ext fun v => funext fun e => ?_
  have h : ∀ χ : Strand c → ℤˣ, move 1 χ = χ := fun χ => funext fun a =>
    (congrArg (· * χ a) (Int.units_mul_self (dir a))).trans (one_mul _)
  rw [act_apply, h, Int.units_mul_self, Units.val_one, one_smul, Equiv.symm_apply_apply]
  rfl

/-- **The action is faithful**: no other permutation acts as the identity. -/
theorem act_injective [Nontrivial R] (T : Knot.Tube L) : Function.Injective
    (act R T : (∀ i, Equiv.Perm (Fin (c.1 i) ⊕ Fin (c.2 i))) → _) := by
  classical
  have key : ∀ σ : ∀ i, Equiv.Perm (Fin (c.1 i) ⊕ Fin (c.2 i)), act R T σ = 1 → σ = 1 := by
    intro σ h
    have hmove : ∀ χ : Strand c → ℤˣ, move σ χ = χ := fun χ => by
      by_contra hne
      let v : (colouringTheory ℤˣ R).space (cable T c) 0 := fun e =>
        if e = (colours T).symm χ then ConstantTheory.scalar R 0 1 else 0
      have h1 := congrFun (LinearMap.congr_fun (congrFun h 0) v) ((colours T).symm χ)
      rw [act_apply, Equiv.apply_symm_apply] at h1
      have h2 : v ((colours T).symm (move σ χ)) = 0 :=
        if_neg fun e => hne ((colours T).symm.injective e)
      rw [h2, smul_zero] at h1
      have h3 : v ((colours T).symm χ) = ConstantTheory.scalar R 0 1 := if_pos rfl
      have h4 := congrArg (ConstantTheory.coefficient R 0) (h1.trans h3)
      rw [map_zero, ConstantTheory.coefficient_scalar] at h4
      exact zero_ne_one h4
    funext i
    ext1 x
    by_contra hx
    let a : Strand c := ⟨i, x⟩
    let b : Strand c := ⟨i, σ i x⟩
    have hne : b ≠ a := fun e => hx (eq_of_heq (Sigma.mk.inj e).2)
    let χ : Strand c → ℤˣ := Function.update (fun _ => 1) a (-(dir a * dir b))
    have h1 : dir a * dir b * χ b = χ a := congrFun (hmove χ) a
    rw [show χ a = -(dir a * dir b) from Function.update_self .., show χ b = 1 from
      Function.update_of_ne hne .., mul_one] at h1
    exact (by decide : ∀ u : ℤˣ, u ≠ -u) _ h1
  intro σ τ h
  have h1 : act R T (σ * τ⁻¹) = 1 := by
    rw [act_mul, h, ← act_mul, mul_inv_cancel, act_one]
  exact mul_inv_eq_one.1 (key _ h1)

/-- A permutation that keeps the directions moves colours. -/
theorem move_keep (τ : CablePerm c) (χ : Strand c → ℤˣ) :
    move (fun i => Equiv.sumCongr (τ i).1 (τ i).2) χ = χ ∘ τ.onStrands := by
  funext a
  obtain ⟨i, x | x⟩ := a
  · exact (congrArg (· * _) (one_mul (1 : ℤˣ))).trans (one_mul _)
  · exact (congrArg (· * _) (Int.units_mul_self (-1))).trans (one_mul _)

theorem backSign_keep (τ : CablePerm c) (χ : Strand c → ℤˣ) :
    backSign (χ ∘ τ.onStrands) = backSign χ := by
  refine (Fintype.prod_equiv τ.onStrands _ _ fun a => ?_)
  obtain ⟨i, x | x⟩ := a <;> rfl

/-- **Braids act by the action.** -/
theorem act_keep (T : Knot.Tube L) (τ : CablePerm c) (d : ℤ × ℤ)
    (v : (colouringTheory ℤˣ R).space (cable T c) d) :
    act R T (fun i => Equiv.sumCongr (τ i).1 (τ i).2) d v = permute ℤˣ R T c τ d v := by
  funext e
  rw [act_apply, move_keep, backSign_keep, Int.units_mul_self, Units.val_one, one_smul]
  exact congrArg v ((colours T).symm_apply_eq.2 (funext fun a => (colours_relabel T τ e a).symm))

variable {k : (Fin m → ℕ) × (Fin m → ℕ)} {i : Fin m}

/-- The permutation exchanges the last two parallels of opposite directions of the `i`-th component
and keeps the others. -/
def IsExchange (k : (Fin m → ℕ) × (Fin m → ℕ)) (i : Fin m)
    (ε : ∀ j, Equiv.Perm (Fin ((addPair k i).1 j) ⊕ Fin ((addPair k i).2 j))) : Prop :=
  (∀ a : Strand k, (⟨(Strand.old i a).1, ε _ (Strand.old i a).2⟩ : Strand (addPair k i)) =
      Strand.old i a) ∧
    ∀ b, (⟨(Strand.born k i b).1, ε _ (Strand.born k i b).2⟩ : Strand (addPair k i)) =
      Strand.born k i !b

/-- There is such a permutation. -/
theorem isExchange_mulSingle (k : (Fin m → ℕ) × (Fin m → ℕ)) (i : Fin m) :
    IsExchange k i (Pi.mulSingle i (Equiv.swap (.inl ⟨k.1 i, by simp [addPair]⟩)
      (.inr ⟨k.2 i, by simp [addPair]⟩))) := by
  set ε : ∀ j, Equiv.Perm (Fin ((addPair k i).1 j) ⊕ Fin ((addPair k i).2 j)) :=
    Pi.mulSingle i (Equiv.swap (.inl ⟨k.1 i, by simp [addPair]⟩) (.inr ⟨k.2 i, by simp [addPair]⟩))
  have hi : ε i = Equiv.swap (Strand.born k i true).2 (Strand.born k i false).2 :=
    Pi.mulSingle_eq_same _ _
  refine ⟨fun a => ?_, fun b => ?_⟩
  · rcases eq_or_ne a.1 i with h | h
    · obtain ⟨j, x⟩ := a
      obtain rfl : j = i := h
      refine congrArg (Sigma.mk j) ((congrArg (fun σ => σ (Strand.old j ⟨j, x⟩).2) hi).trans
        (Equiv.swap_apply_of_ne_of_ne (fun e => ?_) fun e => ?_))
      · exact Strand.old_ne_born ⟨j, x⟩ true (congrArg (Sigma.mk j) e)
      · exact Strand.old_ne_born ⟨j, x⟩ false (congrArg (Sigma.mk j) e)
    · have h1 : ε (Strand.old i a).1 = 1 :=
        Pi.mulSingle_eq_of_ne (show (Strand.old i a).1 ≠ i from h) _
      rw [h1]
      rfl
  · cases b
    · exact congrArg (Sigma.mk i) ((congrArg (fun σ => σ (Strand.born k i false).2) hi).trans
        (Equiv.swap_apply_right _ _))
    · exact congrArg (Sigma.mk i) ((congrArg (fun σ => σ (Strand.born k i true).2) hi).trans
        (Equiv.swap_apply_left _ _))

theorem withPairColour_old {C : Type} (χ : Strand (addPair k i) → C) (x : C) (a : Strand k) :
    withPairColour k i χ x (Strand.old i a) = χ (Strand.old i a) := by
  classical
  rw [withPairColour, Function.update_of_ne (Strand.old_ne_born a _),
    Function.update_of_ne (Strand.old_ne_born a _)]

theorem withPairColour_born {C : Type} (χ : Strand (addPair k i) → C) (x : C) (b : Bool) :
    withPairColour k i χ x (Strand.born k i b) = x := by
  classical
  cases b
  · exact Function.update_self ..
  · refine (Function.update_of_ne (fun e => ?_) ..).trans (Function.update_self ..)
    have := congrArg Strand.direction e
    norm_num [Strand.direction_born] at this

variable {ε : ∀ j, Equiv.Perm (Fin ((addPair k i).1 j) ⊕ Fin ((addPair k i).2 j))}
  (hε : IsExchange k i ε)

include hε

/-- The exchange gives each of the two parallels the other colour of the other. -/
theorem move_exchange (χ : Strand (addPair k i) → ℤˣ) :
    (∀ a, move ε χ (Strand.old i a) = χ (Strand.old i a)) ∧
      ∀ b, move ε χ (Strand.born k i b) = -χ (Strand.born k i !b) := by
  refine ⟨fun a => ?_, fun b => ?_⟩
  · rw [move, hε.1, Int.units_mul_self, one_mul]
  · have h : dir (Strand.born k i b) * dir (Strand.born k i !b) = -1 := by
      cases b
      exacts [mul_one _, one_mul _]
    rw [move, hε.2, h, neg_one_mul]

/-- The sign of the exchange: the two parallels change their colours if they have the same one. -/
theorem backSign_exchange (χ : Strand (addPair k i) → ℤˣ) :
    backSign χ * backSign (move ε χ) =
      -(χ (Strand.born k i true) * χ (Strand.born k i false)) := by
  classical
  have h : ∀ ψ : Strand (addPair k i) → ℤˣ, backSign ψ = ψ (Strand.born k i false) *
      ∏ a ∈ Finset.univ.erase (Strand.born k i false), Sum.elim (fun _ => 1) (fun _ => ψ a) a.2 :=
    fun ψ => (Finset.mul_prod_erase Finset.univ
      (fun a : Strand (addPair k i) => Sum.elim (fun _ => (1 : ℤˣ)) (fun _ => ψ a) a.2)
      (Finset.mem_univ (Strand.born k i false))).symm
  have he : ∏ a ∈ Finset.univ.erase (Strand.born k i false),
      Sum.elim (fun _ => 1) (fun _ => move ε χ a) a.2 =
      ∏ a ∈ Finset.univ.erase (Strand.born k i false),
        Sum.elim (fun _ => 1) (fun _ => χ a) a.2 := by
    refine Finset.prod_congr rfl fun a ha => ?_
    rcases Strand.old_or_born a with ⟨a, rfl⟩ | ⟨_ | _, rfl⟩
    · rw [(move_exchange hε χ).1]
    · exact absurd rfl (Finset.ne_of_mem_erase ha)
    · rfl
  rw [h, h (move ε χ), he, (move_exchange hε χ).2]
  simp only [Bool.not_false]
  have hP := Int.units_mul_self (∏ a ∈ Finset.univ.erase (Strand.born k i false),
    Sum.elim (fun _ => 1) (fun _ => χ a) a.2)
  rw [mul_mul_mul_comm, hP, mul_one, mul_neg, mul_comm]

/-- Two parallels of one colour both get the other one. -/
theorem move_exchange_of_eq {χ : Strand (addPair k i) → ℤˣ}
    (h : χ (Strand.born k i true) = χ (Strand.born k i false)) :
    move ε χ = withPairColour k i χ (-χ (Strand.born k i true)) := funext fun a => by
  rcases Strand.old_or_born a with ⟨a, rfl⟩ | ⟨_ | _, rfl⟩
  · exact ((move_exchange hε χ).1 a).trans (withPairColour_old _ _ a).symm
  · exact ((move_exchange hε χ).2 false).trans (withPairColour_born _ _ _).symm
  · exact ((move_exchange hε χ).2 true).trans ((congrArg Neg.neg h.symm).trans
      (withPairColour_born _ _ _).symm)

/-- Two parallels of different colours keep them. -/
theorem move_exchange_of_ne {χ : Strand (addPair k i) → ℤˣ}
    (h : χ (Strand.born k i true) ≠ χ (Strand.born k i false)) : move ε χ = χ := by
  have hne : χ (Strand.born k i false) = -χ (Strand.born k i true) := by
    rcases Int.units_eq_one_or (χ (Strand.born k i true)) with h1 | h1 <;>
      rcases Int.units_eq_one_or (χ (Strand.born k i false)) with h2 | h2 <;> simp_all
  refine funext fun a => ?_
  rcases Strand.old_or_born a with ⟨a, rfl⟩ | ⟨_ | _, rfl⟩
  exacts [(move_exchange hε χ).1 a, ((move_exchange hε χ).2 false).trans hne.symm,
    ((move_exchange hε χ).2 true).trans ((congrArg Neg.neg hne).trans (neg_neg _))]

/-- **The values of the exchange**: a class where the two parallels have one colour `x` goes to
minus that where they have the colour `-x`, and a class where their colours differ is kept. -/
theorem act_exchange_apply (T : Knot.Tube L) (d : ℤ × ℤ)
    (v : (colouringTheory ℤˣ R).space (cable T (addPair k i)) d)
    (e : LocallyConstant (cable T (addPair k i)).carrier ℤˣ) :
    act R T ε d v e =
      if colours T e (Strand.born k i true) = colours T e (Strand.born k i false) then
        -v ((colours T).symm
          (withPairColour k i (colours T e) (-colours T e (Strand.born k i true))))
      else v e := by
  rw [act_apply, backSign_exchange hε]
  by_cases h : colours T e (Strand.born k i true) = colours T e (Strand.born k i false)
  · rw [if_pos h, move_exchange_of_eq hε h, ← h, Int.units_mul_self, Units.val_neg, Units.val_one,
      neg_smul, one_smul]
  · have hne : colours T e (Strand.born k i true) * colours T e (Strand.born k i false) = -1 := by
      rcases Int.units_eq_one_or (colours T e (Strand.born k i true)) with h1 | h1 <;>
        rcases Int.units_eq_one_or (colours T e (Strand.born k i false)) with h2 | h2 <;> simp_all
    rw [if_neg h, move_exchange_of_ne hε h, hne, neg_neg, Units.val_one, one_smul,
      Equiv.symm_apply_apply]

/-- **The exchange of opposite parallels acts by the action**: `⌣ ∘ ⌢` is the difference of the
identity and the exchange. -/
theorem of_evaluate_capCup {T : Knot.Tube L}
    {E : Diagram (fun _ : Unit => cable T (addPair k i)) (cable T (addPair k i))}
    (hE : IsCapCup T i E) (d : ℤ × ℤ) (v : (colouringTheory ℤˣ R).space (cable T (addPair k i)) d) :
    DirectSum.of (fun p => (colouringTheory ℤˣ R).space (cable T (addPair k i)) p)
        (E.surface.degree 1 fun _ => d)
        ((colouringTheory ℤˣ R).evaluate E (fun _ => d) fun _ => v) =
      DirectSum.of (fun p => (colouringTheory ℤˣ R).space (cable T (addPair k i)) p) d
        (v - act R T ε d v) := by
  refine of_eq_of_values_eq (funext fun e => ?_)
  refine (congrFun (values_evaluation E (fun _ => d) fun _ => v) e).trans
    ((stateSum_capCup hE _ e).trans ?_)
  have hact : values ℤˣ R (cable T (addPair k i)) d (v - act R T ε d v) e =
      values ℤˣ R (cable T (addPair k i)) d v e -
        ConstantTheory.coefficient R d (act R T ε d v e) :=
    map_sub (ConstantTheory.coefficient R d) (v e) (act R T ε d v e)
  rw [hact, act_exchange_apply hε]
  by_cases h : colours T e (Strand.born k i true) = colours T e (Strand.born k i false)
  · have hsum : ∀ (x : ℤˣ) (g : ℤˣ → R), ∑ y, g y = g x + g (-x) := fun x g => by
      rw [Fintype.sum_eq_add x (-x) (by rcases Int.units_eq_one_or x with rfl | rfl <;> decide)]
      intro y hy
      rcases Int.units_eq_one_or x with rfl | rfl <;>
        rcases Int.units_eq_one_or y with rfl | rfl <;> simp at hy
    have h1 : withPairColour k i (colours T e) (colours T e (Strand.born k i true)) = colours T e :=
      funext fun a => by
        rcases Strand.old_or_born a with ⟨a, rfl⟩ | ⟨_ | _, rfl⟩
        exacts [withPairColour_old _ _ a, (withPairColour_born _ _ _).trans h,
          withPairColour_born _ _ _]
    rw [if_pos h, if_pos h, hsum (colours T e (Strand.born k i true)), h1, Equiv.symm_apply_apply,
      map_neg, sub_neg_eq_add]
    rfl
  · rw [if_neg h, if_neg h]
    exact (sub_self (values ℤˣ R (cable T (addPair k i)) d v e)).symm

end StatementNotions.TwoColours

end
