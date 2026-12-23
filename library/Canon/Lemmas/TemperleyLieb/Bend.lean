import Canon.TemperleyLieb.Compose
import Canon.Lemmas.TemperleyLieb.ComposeLaws
import Canon.Lemmas.TemperleyLieb.Interchange
import Canon.Lemmas.TemperleyLieb.LinkState
import Canon.Lemmas.TemperleyLieb.Generator

/-!
# Bending a strand of a Temperley–Lieb diagram

Stacking a diagram with `l + 1` bottom points, with one more strand on its right, on top of
`l` strands followed by a cup moves the last bottom point of the diagram to the top: no loop is
closed, and the result is the same pairing read on a strip with `l` bottom points. The proof
compares colourings.

* `stack_eq_of_compat`: a criterion for a stack to be a given pairing with no closed loop;
* `stack_bend`: the stack described above is `bendPartner f` (of
  `Canon.Lemmas.TemperleyLieb.LinkState`);
* `stack_bendPartner_cupCapPartner`: the snake identity, for the last generator with its last
  strand bent up;
* `compose_tensorLin_cup_injective`: the corresponding linear map on combinations of diagrams
  is injective;
* `exists_ne_zero_of_closed`: a family of sets of combinations of diagrams that is closed under
  composition and under adding a strand on the right, and has a nonzero member, has a nonzero
  member without bottom points.
-/

namespace TemperleyLiebB

open Sum

section criterion

variable {l m p : ℕ}

/-- A criterion for stacking: if the colourings of the outer points compatible with a pairing
`g` without fixed points are exactly those that extend to the middle points compatibly with `σ`
and `τ`, and the extension is unique, then `τ` stacked on `σ` is `g`, with no closed loop. -/
theorem stack_eq_of_compat {σ : Fin l ⊕ Fin m → Fin l ⊕ Fin m}
    {τ : Fin m ⊕ Fin p → Fin m ⊕ Fin p} {g : Fin l ⊕ Fin p → Fin l ⊕ Fin p}
    (hσ : IsPairing σ ∅) (hτ : IsPairing τ ∅) (hg : IsPairing g ∅)
    (h₁ : ∀ (X : Fin l → Bool) (Y : Fin m → Bool) (Z : Fin p → Bool),
      Compat σ (Sum.elim X Y) → Compat τ (Sum.elim Y Z) → Compat g (Sum.elim X Z))
    (h₂ : ∀ (X : Fin l → Bool) (Z : Fin p → Bool), Compat g (Sum.elim X Z) →
      ∃ Y : Fin m → Bool, Compat σ (Sum.elim X Y) ∧ Compat τ (Sum.elim Y Z))
    (h₃ : ∀ (X : Fin l → Bool) (Y Y' : Fin m → Bool) (Z : Fin p → Bool),
      Compat σ (Sum.elim X Y) → Compat τ (Sum.elim Y Z) →
      Compat σ (Sum.elim X Y') → Compat τ (Sum.elim Y' Z) → Y = Y') :
    stack σ τ = (g, 0) := by
  classical
  have e1 := colMatrix_mul (C := Bool) hσ hτ
  have e2 : colMatrix Bool σ * colMatrix Bool τ = 2 ^ 0 • colMatrix Bool g := by
    ext X Z
    rw [Matrix.mul_apply, pow_zero, one_smul]
    unfold colMatrix wt
    by_cases hc : Compat g (Sum.elim X Z)
    · obtain ⟨Y, hY1, hY2⟩ := h₂ X Z hc
      rw [if_pos hc, Finset.sum_eq_single Y]
      · rw [if_pos hY1, if_pos hY2]
      · intro Y' _ hne
        by_cases h1 : Compat σ (Sum.elim X Y')
        · by_cases h2 : Compat τ (Sum.elim Y' Z)
          · exact absurd (h₃ X Y' Y Z h1 h2 hY1 hY2) hne
          · rw [if_neg h2, mul_zero]
        · rw [if_neg h1, zero_mul]
      · intro h
        exact absurd (Finset.mem_univ Y) h
    · rw [if_neg hc]
      refine Finset.sum_eq_zero fun Y _ => ?_
      by_cases h1 : Compat σ (Sum.elim X Y)
      · rw [if_neg (fun h2 => hc (h₁ X Y Z h1 h2)), mul_zero]
      · rw [if_neg h1, zero_mul]
  rw [e1, Fintype.card_bool] at e2
  obtain ⟨h0, hg'⟩ := eq_of_pow_smul_colMatrix_eq (isPairing_stack hσ hτ) hg e2
  exact Prod.ext hg' h0

end criterion

section cup

/-- The pairing of the cup: no bottom point, and two top points joined to each other. -/
def cupPartner : Fin 0 ⊕ Fin 2 → Fin 0 ⊕ Fin 2 :=
  Sum.map id Fin.rev

/-- The cup is a crossingless pairing. -/
theorem isDiagram_cupPartner : IsDiagram cupPartner := by
  decide

/-- The cup diagram: no bottom point, and two top points joined to each other. -/
def Diagram.cup : Diagram 0 2 :=
  ⟨cupPartner, isDiagram_cupPartner⟩

/-- A colouring is compatible with the cup when the two top points have one colour. -/
theorem compat_cupPartner_iff {C : Type*} (c : Fin 0 → C) (c' : Fin 2 → C) :
    Compat cupPartner (Sum.elim c c') ↔ c' 0 = c' 1 := by
  constructor
  · intro h
    exact h (inr 1)
  · rintro h (i | i)
    · exact i.elim0
    · fin_cases i
      · exact h.symm
      · exact h

end cup

section bend

variable {l n : ℕ}

/-- A colouring is compatible with the bent pairing exactly when the colouring read on the
original strip is compatible with the original pairing. -/
theorem compat_bendPartner_iff {C : Type*} (f : Fin (l + 1) ⊕ Fin n → Fin (l + 1) ⊕ Fin n)
    (X : Fin l → C) (Z : Fin (n + 1) → C) :
    Compat (bendPartner f) (Sum.elim X Z) ↔
      Compat f (Sum.elim (Fin.snoc X (Z (Fin.last n))) fun j => Z j.castSucc) := by
  have key : ∀ w, Sum.elim X Z (bendEquiv l n w) =
      Sum.elim (Fin.snoc (α := fun _ => C) X (Z (Fin.last n))) (fun j => Z j.castSucc) w := by
    rintro (i | j)
    · induction i using Fin.lastCases with
      | last => rw [bendEquiv_inl_last]; simp
      | cast i => rw [bendEquiv_inl_castSucc]; simp
    · rw [bendEquiv_inr]; simp
  unfold Compat
  constructor
  · intro h w
    rw [← key, ← key]
    simpa [bendPartner] using h (bendEquiv l n w)
  · intro h w
    have := h ((bendEquiv l n).symm w)
    rw [← key, ← key] at this
    simpa [bendPartner] using this

/-- A colouring is compatible with `l` strands followed by a cup when the bottom points have the
colours of the top points above them and the two ends of the cup have one colour. -/
theorem compat_idPartner_tensor_cupPartner_iff {C : Type*} (X : Fin l → C)
    (Y : Fin (l + 2) → C) :
    Compat (tensorPartner (idPartner l) cupPartner) (Sum.elim X Y) ↔
      (∀ i : Fin l, X i = Y i.castSucc.castSucc) ∧
        Y (Fin.last l).castSucc = Y (Fin.last (l + 1)) := by
  unfold Compat
  rw [forall_tensorPartner_elim_iff (idPartner l) cupPartner X Y, forall_idPartner_iff]
  have h := compat_cupPartner_iff (fun i => X (Fin.natAdd l i)) (fun j => Y (Fin.natAdd l j))
  unfold Compat at h
  rw [h]
  exact Iff.rfl

/-- A colouring is compatible with a pairing followed by one strand when its restriction is
compatible with the pairing and the last bottom and top points have one colour. -/
theorem compat_tensor_idPartner_one_iff {C : Type*}
    (f : Fin (l + 1) ⊕ Fin n → Fin (l + 1) ⊕ Fin n) (Y : Fin (l + 2) → C) (Z : Fin (n + 1) → C) :
    Compat (tensorPartner (m := l + 1) (m' := 1) f (idPartner 1)) (Sum.elim Y Z) ↔
      Compat f (Sum.elim (fun i => Y i.castSucc) fun j => Z j.castSucc) ∧
        Y (Fin.last (l + 1)) = Z (Fin.last n) := by
  unfold Compat
  rw [forall_tensorPartner_elim_iff f (idPartner 1) Y Z, forall_idPartner_iff]
  refine and_congr Iff.rfl ⟨fun h => h 0, fun h i => ?_⟩
  obtain rfl : i = 0 := Subsingleton.elim _ _
  exact h

/-- **Bending.** Stacking a pairing with `l + 1` bottom points, with one more strand on its
right, on top of `l` strands followed by a cup closes no loop, and gives the pairing with its
last bottom strand bent up to the top. -/
theorem stack_bend {f : Fin (l + 1) ⊕ Fin n → Fin (l + 1) ⊕ Fin n} (hf : IsPairing f ∅) :
    stack (l := l) (m := l + 2) (p := n + 1) (tensorPartner (idPartner l) cupPartner)
      (tensorPartner (m := l + 1) (m' := 1) f (idPartner 1)) = (bendPartner f, 0) := by
  have hcup : IsPairing cupPartner ∅ :=
    ⟨isDiagram_cupPartner.1, fun w => by simpa using isDiagram_cupPartner.2.1 w⟩
  -- a compatible colouring of the middle points is determined by the outer colours
  have hY : ∀ (X : Fin l → Bool) (Y : Fin (l + 2) → Bool) (Z : Fin (n + 1) → Bool),
      ((∀ i : Fin l, X i = Y i.castSucc.castSucc) ∧
        Y (Fin.last l).castSucc = Y (Fin.last (l + 1))) →
      Y (Fin.last (l + 1)) = Z (Fin.last n) →
      Y = Fin.snoc (α := fun _ => Bool) (Fin.snoc (α := fun _ => Bool) X (Z (Fin.last n)))
        (Z (Fin.last n)) := by
    intro X Y Z h1 h2
    funext j
    induction j using Fin.lastCases with
    | last => rw [Fin.snoc_last, h2]
    | cast j =>
      rw [Fin.snoc_castSucc]
      induction j using Fin.lastCases with
      | last => rw [Fin.snoc_last, h1.2, h2]
      | cast j => rw [Fin.snoc_castSucc, h1.1]
  have hbend : IsPairing (bendPartner f) ∅ := by
    refine ⟨fun w => ?_, fun w => ?_⟩
    · simp [bendPartner, hf.1]
    · simp only [bendPartner, Set.mem_empty_iff_false, iff_false]
      intro h
      have h' : f ((bendEquiv l n).symm w) = (bendEquiv l n).symm w := by
        rw [Equiv.eq_symm_apply]
        exact h
      exact Set.notMem_empty _ ((hf.2 _).1 h')
  refine stack_eq_of_compat (isPairing_tensorPartner (isPairing_idPartner l) hcup)
    (isPairing_tensorPartner hf (isPairing_idPartner 1)) hbend ?_ ?_ ?_
  · intro X Y Z h1 h2
    rw [compat_idPartner_tensor_cupPartner_iff] at h1
    rw [compat_tensor_idPartner_one_iff] at h2
    rw [compat_bendPartner_iff]
    have e := hY X Y Z h1 h2.2
    have h3 := h2.1
    rw [e] at h3
    simpa using h3
  · intro X Z h
    rw [compat_bendPartner_iff] at h
    refine ⟨Fin.snoc (α := fun _ => Bool) (Fin.snoc (α := fun _ => Bool) X (Z (Fin.last n)))
      (Z (Fin.last n)), ?_, ?_⟩
    · rw [compat_idPartner_tensor_cupPartner_iff]
      simp
    · rw [compat_tensor_idPartner_one_iff]
      simpa using h
  · intro X Y Y' Z h1 h2 h1' h2'
    rw [compat_idPartner_tensor_cupPartner_iff] at h1 h1'
    rw [compat_tensor_idPartner_one_iff] at h2 h2'
    rw [hY X Y Z h1 h2.2, hY X Y' Z h1' h2'.2]

end bend

section snake

variable {s : ℕ}

/-- A colouring is compatible with the last generator on `s + 2` strands, with its last bottom
strand bent up, when the last bottom point and the last top point have one colour, the two top
points before the last have one colour, and every other bottom point has the colour of the top
point above it. -/
theorem compat_bendPartner_cupCapPartner_iff {C : Type*} (X : Fin (s + 1) → C)
    (Y : Fin (s + 3) → C) :
    Compat (bendPartner (cupCapPartner s (Nat.lt_succ_self (s + 1)))) (Sum.elim X Y) ↔
      X (Fin.last s) = Y (Fin.last (s + 2)) ∧
        Y (Fin.last s).castSucc.castSucc = Y (Fin.last (s + 1)).castSucc ∧
        ∀ k : Fin s, X k.castSucc = Y k.castSucc.castSucc.castSucc := by
  rw [compat_bendPartner_iff, compat_cupCap_iff (isPairing_cupCapPartner s _)
    (isCupCapAt_cupCapPartner s _)]
  have a1 : ∀ h : s < s + 2, (⟨s, h⟩ : Fin (s + 2)) = (Fin.last s).castSucc := fun _ => rfl
  have a2 : ∀ h : s + 1 < s + 2, (⟨s + 1, h⟩ : Fin (s + 2)) = Fin.last (s + 1) := fun _ => rfl
  constructor
  · rintro ⟨hi, e1, e2, e3⟩
    rw [a1, a2, Fin.snoc_castSucc, Fin.snoc_last] at e1
    rw [a1, a2] at e2
    refine ⟨e1, e2, fun k => ?_⟩
    have h := e3 k.castSucc.castSucc (by simp; omega) (by simp; omega)
    rw [Fin.snoc_castSucc] at h
    exact h
  · rintro ⟨e1, e2, e3⟩
    refine ⟨Nat.lt_succ_self (s + 1), ?_, ?_, fun k hk hk' => ?_⟩
    · rw [a1, a2, Fin.snoc_castSucc, Fin.snoc_last]
      exact e1
    · rw [a1, a2]
      exact e2
    · have hk'' : (k : ℕ) < s := by omega
      have e : k = (⟨k, hk''⟩ : Fin s).castSucc.castSucc := Fin.ext rfl
      rw [e, Fin.snoc_castSucc]
      exact e3 ⟨k, hk''⟩

/-- A colouring is compatible with the reflection of the identity on `s + 2` strands with its
last strand bent up when every top point has the colour of the bottom point below it and the
last two bottom points have one colour. -/
theorem compat_flipPartner_bendPartner_idPartner_iff {C : Type*} (Y : Fin (s + 3) → C)
    (Z : Fin (s + 1) → C) :
    Compat (flipPartner (bendPartner (idPartner (s + 2)))) (Sum.elim Y Z) ↔
      (∀ i : Fin (s + 1), Z i = Y i.castSucc.castSucc) ∧
        Y (Fin.last (s + 2)) = Y (Fin.last (s + 1)).castSucc := by
  have key : ∀ v : Fin (s + 1) ⊕ Fin (s + 3), Sum.elim Y Z (Sum.swap v) = Sum.elim Z Y v := by
    rintro (v | v) <;> rfl
  have h1 : Compat (flipPartner (bendPartner (idPartner (s + 2)))) (Sum.elim Y Z) ↔
      Compat (bendPartner (idPartner (s + 2))) (Sum.elim Z Y) := by
    unfold Compat
    rw [forall_flipPartner_iff]
    exact forall_congr' fun w => by rw [key, key]
  rw [h1, compat_bendPartner_iff]
  unfold Compat
  rw [forall_idPartner_iff, Fin.forall_fin_succ']
  simp only [Sum.elim_inl, Sum.elim_inr, Fin.snoc_castSucc, Fin.snoc_last]

/-- **Snake identity.** The last generator on `s + 2` strands with its last bottom strand bent
up, closed on top by the reflection of the identity with its last strand bent up, is the
identity on `s + 1` strands, and no loop is closed. -/
theorem stack_bendPartner_cupCapPartner (s : ℕ) :
    stack (bendPartner (cupCapPartner s (Nat.lt_succ_self (s + 1))))
      (flipPartner (bendPartner (idPartner (s + 2)))) = (idPartner (s + 1), 0) := by
  -- a compatible colouring of the middle points is determined by the bottom colours
  have hY : ∀ (X : Fin (s + 1) → Bool) (Y : Fin (s + 3) → Bool),
      (X (Fin.last s) = Y (Fin.last (s + 2)) ∧
        Y (Fin.last s).castSucc.castSucc = Y (Fin.last (s + 1)).castSucc ∧
        ∀ k : Fin s, X k.castSucc = Y k.castSucc.castSucc.castSucc) →
      Y (Fin.last (s + 2)) = Y (Fin.last (s + 1)).castSucc →
      Y = Fin.snoc (α := fun _ => Bool) (Fin.snoc (α := fun _ => Bool) X (X (Fin.last s)))
        (X (Fin.last s)) := by
    intro X Y h1 h2
    funext j
    induction j using Fin.lastCases with
    | last => rw [Fin.snoc_last, h1.1]
    | cast j =>
      rw [Fin.snoc_castSucc]
      induction j using Fin.lastCases with
      | last => rw [Fin.snoc_last, ← h2, h1.1]
      | cast j =>
        rw [Fin.snoc_castSucc]
        induction j using Fin.lastCases with
        | last => rw [h1.2.1, ← h2, h1.1]
        | cast k => rw [h1.2.2]
  refine stack_eq_of_compat (Diagram.cupCap s (Nat.lt_succ_self (s + 1))).bend.isPairing
    (Diagram.id (s + 2)).bend.flip.isPairing (isPairing_idPartner (s + 1)) ?_ ?_ ?_
  · intro X Y Z h1 h2
    rw [compat_bendPartner_cupCapPartner_iff] at h1
    rw [compat_flipPartner_bendPartner_idPartner_iff] at h2
    unfold Compat
    rw [forall_idPartner_iff]
    intro i
    simp only [Sum.elim_inl, Sum.elim_inr]
    induction i using Fin.lastCases with
    | last => rw [h1.1, h2.2, ← h1.2.1, h2.1]
    | cast k => rw [h1.2.2, h2.1]
  · intro X Z h
    unfold Compat at h
    rw [forall_idPartner_iff] at h
    simp only [Sum.elim_inl, Sum.elim_inr] at h
    refine ⟨Fin.snoc (α := fun _ => Bool) (Fin.snoc (α := fun _ => Bool) X (X (Fin.last s)))
      (X (Fin.last s)), ?_, ?_⟩
    · rw [compat_bendPartner_cupCapPartner_iff]
      simp
    · rw [compat_flipPartner_bendPartner_idPartner_iff]
      simp [h]
  · intro X Y Y' Z h1 h2 h1' h2'
    rw [compat_bendPartner_cupCapPartner_iff] at h1 h1'
    rw [compat_flipPartner_bendPartner_idPartner_iff] at h2 h2'
    rw [hY X Y h1 h2.2, hY X Y' h1' h2'.2]

/-- The snake identity for diagrams: the pairing. -/
theorem Diagram.bend_cupCap_comp_flip (s : ℕ) :
    (Diagram.cupCap s (Nat.lt_succ_self (s + 1))).bend.comp (Diagram.id (s + 2)).bend.flip =
      Diagram.id (s + 1) :=
  Subtype.ext (congrArg Prod.fst (stack_bendPartner_cupCapPartner s))

/-- The snake identity for diagrams: no loop is closed. -/
theorem Diagram.bend_cupCap_loops_flip (s : ℕ) :
    (Diagram.cupCap s (Nat.lt_succ_self (s + 1))).bend.loops (Diagram.id (s + 2)).bend.flip =
      0 :=
  congrArg Prod.snd (stack_bendPartner_cupCapPartner s)

end snake

section linear

variable {k : Type*} [CommRing k] {l n : ℕ}

/-- Stacking a diagram with one more strand on its right on top of `l` strands followed by a
cup bends the last bottom strand of the diagram. -/
theorem Diagram.comp_tensor_cup (d : Diagram (l + 1) n) :
    Diagram.comp (l := l) (m := l + 2) (p := n + 1) ((Diagram.id l).tensor Diagram.cup)
      (Diagram.tensor (m := l + 1) (m' := 1) d (Diagram.id 1)) = d.bend :=
  Subtype.ext (congrArg Prod.fst (stack_bend d.isPairing))

/-- Bending a strand closes no loop. -/
theorem Diagram.loops_tensor_cup (d : Diagram (l + 1) n) :
    Diagram.loops (l := l) (m := l + 2) (p := n + 1) ((Diagram.id l).tensor Diagram.cup)
      (Diagram.tensor (m := l + 1) (m' := 1) d (Diagram.id 1)) = 0 :=
  congrArg Prod.snd (stack_bend d.isPairing)

/-- Composing a combination of diagrams, with one more strand on its right, with `l` strands
followed by a cup bends the last bottom strand of each diagram. -/
theorem compose_tensorLin_cup (δ : k) (a : Diagram (l + 1) n →₀ k) :
    compose (l := l) (m := l + 2) (p := n + 1) δ
        (tensorLin (Finsupp.single (Diagram.id l) 1) (Finsupp.single Diagram.cup 1))
        (tensorLin (m := l + 1) (m' := 1) a (Finsupp.single (Diagram.id 1) 1)) =
      Finsupp.mapDomain Diagram.bend a := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy, Finsupp.mapDomain_add]
  | single d r =>
    have e1 : tensorLin (m := l) (m' := 0) (Finsupp.single (Diagram.id l) (1 : k))
        (Finsupp.single Diagram.cup 1) =
        Finsupp.single ((Diagram.id l).tensor Diagram.cup) 1 := by
      simp [tensorLin]
    have e2 : tensorLin (m := l + 1) (m' := 1) (Finsupp.single d r)
        (Finsupp.single (Diagram.id 1) 1) =
        Finsupp.single (Diagram.tensor (m := l + 1) (m' := 1) d (Diagram.id 1)) r := by
      simp [tensorLin]
    rw [e1, e2, compose_single_single, Diagram.comp_tensor_cup, Diagram.loops_tensor_cup,
      Finsupp.mapDomain_single, pow_zero, mul_one, one_mul]

/-- Bending the last bottom strand of a combination of diagrams loses no information. -/
theorem compose_tensorLin_cup_injective (δ : k) :
    Function.Injective fun a : Diagram (l + 1) n →₀ k =>
      compose (l := l) (m := l + 2) (p := n + 1) δ
        (tensorLin (Finsupp.single (Diagram.id l) 1) (Finsupp.single Diagram.cup 1))
        (tensorLin (m := l + 1) (m' := 1) a (Finsupp.single (Diagram.id 1) 1)) := by
  intro a b h
  simp only [compose_tensorLin_cup] at h
  exact Finsupp.mapDomain_injective Diagram.bend_injective h

/-- A family of sets of combinations of diagrams that is closed under composition with
arbitrary combinations below and under adding a strand on the right, and that has a nonzero
member, has a nonzero member without bottom points. -/
theorem exists_ne_zero_of_closed (δ : k) (P : ∀ m n : ℕ, (Diagram m n →₀ k) → Prop)
    (hcomp : ∀ (l m n : ℕ) (u : Diagram l m →₀ k) (x : Diagram m n →₀ k),
      P m n x → P l n (compose δ u x))
    (htens : ∀ (m n : ℕ) (x : Diagram m n →₀ k),
      P m n x → P (m + 1) (n + 1) (tensorLin x (Finsupp.single (Diagram.id 1) 1)))
    {m n : ℕ} (a : Diagram m n →₀ k) (ha : P m n a) (ha0 : a ≠ 0) :
    ∃ (N : ℕ) (b : Diagram 0 N →₀ k), P 0 N b ∧ b ≠ 0 := by
  induction m generalizing n with
  | zero => exact ⟨n, a, ha, ha0⟩
  | succ m ih =>
    refine ih (n := n + 1) _ (hcomp m (m + 2) (n + 1)
      (tensorLin (Finsupp.single (Diagram.id m) 1) (Finsupp.single Diagram.cup 1)) _
      (htens (m + 1) n a ha)) fun h0 => ha0 ?_
    apply compose_tensorLin_cup_injective δ
    simp only [h0]
    simp

end linear

end TemperleyLiebB
