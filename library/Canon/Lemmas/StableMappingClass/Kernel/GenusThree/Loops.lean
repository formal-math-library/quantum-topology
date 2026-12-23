/-
The pushes against the third handle and the pushes of the third handle.
-/
import Canon.Lemmas.StableMappingClass.Kernel.GenusThree.Transport

/-!
# The frames of genus three

Modulo the separating twists the stabiliser of the first two handles moves the pushes of these
handles against the third as homology, and it moves the pushes of the third handle round the first
two as homology up to their commutators and the twist of the third handle.  These commutators are
central; together with that twist they are spanned by six bounding pair maps and products of their
conjugates.

## Main results

* `StableMappingClass.Kernel.commute_farPushes`, `farFrame`, `loopFrame`
* `StableMappingClass.Kernel.commute_commutator_loopPushes`: the commutators are central.
* `StableMappingClass.Kernel.commutator_loopPushes`: the six elements.
-/

open scoped commutatorElement
open Surface Surface.Johnson StableMappingClass.WordTable

noncomputable section

namespace StableMappingClass.Kernel

open StableMappingClass.Torelli (HandleFree sepTwist levelTablesTwo)
open StableMappingClass.Johnson (homAction wordTorelli)

variable {Q : Type*} [Group Q] {π : wordStabilizer 3 →* Q}

/-- The homomorphism on a pair of handles. -/
abbrev part (π : wordStabilizer 3 →* Q) (j : Fin 3) : wordStabilizer 2 →* Q := π.comp (pairExt j)

/-- The pushes of the first two handles against the third. -/
def farPushes (π : wordStabilizer 3 →* Q) (n : ℕ) : Q :=
  π (tripleWord (farPushPlaces.getD n []))

/-- The pushes of the third handle round the first two. -/
def loopPushes (π : wordStabilizer 3 →* Q) (n : ℕ) : Q :=
  π (tripleWord (loopPushPlaces.getD n []))

/-- The twist of the third handle. -/
def thirdTwist (π : wordStabilizer 3 →* Q) : Q := part π 1 (pairWord [2])

/-- The twist of the third handle as a program. -/
theorem map_shiftPlaces_twist : π (tripleWord (shiftPlaces 1 [2])) = thirdTwist π :=
  congrArg π (tripleWord_shift (l := [2]) (by decide) 1)

/-- The pushes against the third handle lie on the pairs `02` and `12`. -/
theorem farPushes_eq :
    farPushes π 0 = pushes (part π 1) 0 ∧ farPushes π 1 = pushes (part π 2) 0 ∧
      farPushes π 2 = pushes (part π 1) 2 ∧ farPushes π 3 = pushes (part π 2) 2 := by
  refine ⟨congrArg π ?_, congrArg π ?_, congrArg π ?_, congrArg π ?_⟩
  exacts [tripleWord_shift (l := pushPlaces.getD 0 []) (by decide) 1,
    tripleWord_shift (l := pushPlaces.getD 0 []) (by decide) 2,
    tripleWord_shift (l := pushPlaces.getD 2 []) (by decide) 1,
    tripleWord_shift (l := pushPlaces.getD 2 []) (by decide) 2]

/-- The loop that the third handle is pushed round, in a pair. -/
def loopWord (n : ℕ) : List ℕ :=
  if n < 2 then 1 :: bandPlaces
  else turnPlaces.getD 0 [] ++ (1 :: bandPlaces) ++ invWord (turnPlaces.getD 0 [])

/-- The pushes of the third handle lie on the pairs `02` and `12`. -/
theorem loopPushes_eq {n : ℕ} (hn : n < 4) :
    loopPushes π n = part π (if n % 2 = 0 then 1 else 2) (pairWord (loopWord n)) := by
  have h : ∀ i, i < 4 → (loopWord i).all (· < 16) = true ∧
      programTable (2 * 3) (withInverseTables tripleTables) (loopPushPlaces.getD i []) =
        programTable (2 * 3) (withInverseTables tripleTables)
          (shiftPlaces (if i % 2 = 0 then 1 else 2 : Fin 3) (loopWord i)) := by
    intro i hi
    interval_cases i <;> decide +kernel
  refine (map_tripleWord_eq π (h n hn).2).trans (congrArg π (tripleWord_shift ?_ _))
  exact fun a ha => by simpa using List.all_eq_true.1 (h n hn).1 a ha

/-- The rule of a place and the identity of programs in a group. -/
theorem map_tripleWord_rule {k : ℕ} (hk : k < 10) (x l c : List ℕ)
    (h : tripleWord ([k] ++ x ++ [flip k]) = tripleWord (l ++ c)) :
    part π 0 (pairWord [k]) * π (tripleWord x) * (part π 0 (pairWord [k]))⁻¹ =
      π (tripleWord l) * π (tripleWord c) := by
  have h' := congrArg π h
  rw [tripleWord_append, tripleWord_append, tripleWord_append, map_mul, map_mul, map_mul,
    show [flip k] = invWord [k] from rfl, tripleWord_invWord,
    tripleWord_single (show k < 16 by omega), map_inv] at h'
  exact h'

/-- The pushes against the third handle form a frame. -/
theorem farFrame (hπ : KillsAllSep π) : Frame (part π 0) (farPushes π) ⊥ where
  commute_T τ hτ γ := by rw [Subgroup.mem_bot.1 hτ]; exact Commute.one_left _
  commute_x τ hτ n _ := by rw [Subgroup.mem_bot.1 hτ]; exact Commute.one_left _
  commute_self τ hτ σ _ := by rw [Subgroup.mem_bot.1 hτ]; exact Commute.one_left _
  rule k hk n hn := by
    obtain ⟨hw, he⟩ := rule_word_spec checkExponents_rules.2.1 hk hn
    refine ⟨_, 1, one_mem _, hw, he, ?_⟩
    have hd : ((List.range 40).all fun j => decide ((farRules.getD j ([], [])).2 ∈
        [[], shiftPlaces 1 [10, 14, 11], shiftPlaces 1 [10, 15, 11]])) = true := by decide +kernel
    have hc := of_decide_eq_true (List.all_eq_true.1 hd (4 * k + n) (List.mem_range.2 (by omega)))
    refine (map_tripleWord_rule hk _ _ _ (tripleWord_conj_far hk hn)).trans ?_
    rw [map_tripleWord_expand]
    refine congrArg₂ (· * ·) rfl ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with h | h | h <;> rw [h]
    · exact (congrArg π (Subtype.ext rfl)).trans (map_one π)
    · exact (congrArg π (tripleWord_shift (by decide) 1)).trans
        ((hπ.pair 1).map_correction (by simp))
    · exact (congrArg π (tripleWord_shift (by decide) 1)).trans
        ((hπ.pair 1).map_correction (by simp))

/-- The pushes against the third handle commute. -/
theorem commute_farPushes (hπ : KillsAllSep π) :
    ∀ a ∈ four (farPushes π), ∀ b ∈ four (farPushes π), ⁅a, b⁆ = 1 := by
  obtain ⟨f₀, f₁, f₂, f₃⟩ := farPushes_eq (π := π)
  have cP : ∀ j : Fin 3, Commute (pushes (part π j) 0) (pushes (part π j) 2) := fun j =>
    commutatorElement_eq_one_iff_commute.1
      (commute_pushes (hπ.pair j) _ ⟨0, by simp, rfl⟩ _ ⟨2, by simp, rfl⟩)
  have h02 : Commute (farPushes π 0) (farPushes π 2) := by rw [f₀, f₂]; exact cP 1
  have h13 : Commute (farPushes π 1) (farPushes π 3) := by rw [f₁, f₃]; exact cP 2
  let p := fun n => farPushPlaces.getD n []
  let D := bandPlaces
  let R := turnPlaces.getD 0 []
  let R' := turnPlaces.getD 1 []
  have cT : π (tripleWord (shiftPlaces 1 [10, 14, 11])) = 1 :=
    (congrArg π (tripleWord_shift (by decide) 1)).trans ((hπ.pair 1).map_correction (by simp))
  have hD₁ := map_tripleWord_eq π (l := D ++ p 1 ++ invWord D) (l' := p 1) (by decide +kernel)
  have hD₃ := map_tripleWord_eq π (l := D ++ p 3 ++ invWord D)
    (l' := p 3 ++ invWord (p 1) ++ invWord (p 3) ++ p 0 ++ p 3 ++ shiftPlaces 1 [10, 14, 11])
    (by decide +kernel)
  have hR₀ := map_tripleWord_eq π (l := R ++ p 0 ++ invWord R)
    (l' := p 0 ++ p 2 ++ invWord (p 0)) (by decide +kernel)
  have hR₁ := map_tripleWord_eq π (l := R ++ p 1 ++ invWord R) (l' := p 1) (by decide +kernel)
  have hS₁ := map_tripleWord_eq π (l := R' ++ p 1 ++ invWord R')
    (l' := p 1 ++ p 3 ++ invWord (p 1)) (by decide +kernel)
  have hS₀ := map_tripleWord_eq π (l := R' ++ p 0 ++ invWord R') (l' := p 0) (by decide +kernel)
  have hS₂ := map_tripleWord_eq π (l := R' ++ p 2 ++ invWord R') (l' := p 2) (by decide +kernel)
  simp only [tripleWord_append, tripleWord_invWord, map_mul, map_inv, cT, mul_one, p]
    at hD₁ hD₃ hR₀ hR₁ hS₁ hS₀ hS₂
  change _ * farPushes π 1 * _ = farPushes π 1 at hD₁
  change _ * farPushes π 3 * _ = farPushes π 3 * (farPushes π 1)⁻¹ * (farPushes π 3)⁻¹ *
    farPushes π 0 * farPushes π 3 at hD₃
  change _ * farPushes π 0 * _ = farPushes π 0 * farPushes π 2 * (farPushes π 0)⁻¹ at hR₀
  change _ * farPushes π 1 * _ = farPushes π 1 * farPushes π 3 * (farPushes π 1)⁻¹ at hS₁
  rw [h02.eq, mul_inv_cancel_right] at hR₀
  rw [h13.eq, mul_inv_cancel_right] at hS₁
  rw [h13.symm.inv_right.eq, mul_inv_cancel_right] at hD₃
  have hD := (Commute.conj_iff (π (tripleWord D))).2 h13
  rw [hD₁, hD₃] at hD
  have h10 : Commute (farPushes π 1) (farPushes π 0) := by
    have := ((Commute.refl (farPushes π 1)).mul_right hD).mul_right h13.inv_right
    simpa [mul_assoc] using this
  intro a ha b hb
  have h := commutator_mem_four (Z := (⊥ : Subgroup Q)) (x := farPushes π)
    (r₀ := π (tripleWord R)) (r₁ := π (tripleWord R'))
    (fun z hz => by simp [Subgroup.mem_bot.1 hz])
    (fun z hz => by simp [Subgroup.mem_bot.1 hz]) ⟨hR₀, hR₁⟩ ⟨hS₁, hS₀, hS₂⟩
    (by simpa [commutatorElement_eq_one_iff_commute] using h02)
    (by simpa [commutatorElement_eq_one_iff_commute] using h13)
    (by simpa [commutatorElement_eq_one_iff_commute] using h10.symm) a ha b hb
  exact Subgroup.mem_bot.1 h

/-- The twist of the third handle commutes with the stabiliser of the first two. -/
theorem commute_thirdTwist (γ : wordStabilizer 2) : Commute (thirdTwist π) (part π 0 γ) := by
  induction γ using forall_of_places with
  | one => rw [map_one]; exact Commute.one_right _
  | mul γ δ hγ hδ => rw [map_mul]; exact hγ.mul_right hδ
  | gen k hk =>
    have h : ((List.range 10).all fun k =>
        programTable (2 * 3) (withInverseTables tripleTables) (shiftPlaces 1 [2] ++ [k]) ==
          programTable (2 * 3) (withInverseTables tripleTables) ([k] ++ shiftPlaces 1 [2])) =
        true := by decide +kernel
    have h' := map_tripleWord_eq π (eq_of_beq (List.all_eq_true.1 h k (List.mem_range.2 hk)))
    rw [tripleWord_append, tripleWord_append, map_mul, map_mul,
      tripleWord_single (show k < 16 by omega)] at h'
    rw [map_shiftPlaces_twist] at h'
    exact h'

/-- The pushes of the third handle form a frame over its twist. -/
theorem loopFrame : Frame (part π 0) (loopPushes π) (Subgroup.zpowers (thirdTwist π)) where
  commute_T τ hτ γ := by
    obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.1 hτ
    exact (commute_thirdTwist γ).zpow_left m
  commute_x τ hτ n hn := by
    obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.1 hτ
    have h : ∀ i, i < 4 → programTable (2 * 3) (withInverseTables tripleTables)
        (shiftPlaces 1 [2] ++ loopPushPlaces.getD i []) =
        programTable (2 * 3) (withInverseTables tripleTables)
          (loopPushPlaces.getD i [] ++ shiftPlaces 1 [2]) := by
      intro i hi
      interval_cases i <;> decide +kernel
    have h' := map_tripleWord_eq π (h n hn)
    rw [tripleWord_append, tripleWord_append, map_mul, map_mul] at h'
    rw [map_shiftPlaces_twist] at h'
    exact (show Commute (thirdTwist π) (loopPushes π n) from h').zpow_left m
  commute_self τ hτ σ hσ := by
    obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.1 hτ
    obtain ⟨l, rfl⟩ := Subgroup.mem_zpowers_iff.1 hσ
    exact (Commute.refl _).zpow_zpow m l
  rule k hk n hn := by
    obtain ⟨hw, he⟩ := rule_word_spec checkExponents_rules.2.2 hk hn
    refine ⟨_, π (tripleWord (loopRules.getD (4 * k + n) ([], [])).2), ?_, hw, he,
      (map_tripleWord_rule hk _ _ _ (tripleWord_conj hk hn)).trans ?_⟩
    · have hd : ((List.range 40).all fun j => decide ((loopRules.getD j ([], [])).2 ∈
          [[], shiftPlaces 1 [2], invWord (shiftPlaces 1 [2])])) = true := by decide +kernel
      have hc := of_decide_eq_true
        (List.all_eq_true.1 hd (4 * k + n) (List.mem_range.2 (by omega)))
      have e : π (tripleWord (shiftPlaces 1 [2])) = thirdTwist π := map_shiftPlaces_twist
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with h | h | h <;> rw [h]
      · rw [show tripleWord [] = 1 from rfl, map_one]; exact one_mem _
      · rw [e]; exact Subgroup.mem_zpowers _
      · rw [tripleWord_invWord, map_inv, e]; exact inv_mem (Subgroup.mem_zpowers _)
    · rw [map_tripleWord_expand]
      rfl

/-- The push against the third handle that is central among the pushes of that handle. -/
abbrev seatPush (π : wordStabilizer 3 →* Q) (j : Fin 3) : Q := pushes (part π j) 1

/-- A word in one letter. -/
theorem eval_singleton {G : Type*} [Group G] (x : ℕ → G) (n : ℕ) : eval x [2 * n] = x n := by
  simp [eval, letter]

/-- The two seat pushes commute with the pushes of the third handle and with its twist. -/
theorem commute_seatPush (hπ : KillsAllSep π) {j : Fin 3} (hj : j = 1 ∨ j = 2) :
    (∀ n < 4, Commute (seatPush π j) (loopPushes π n)) ∧
      Commute (seatPush π j) (thirdTwist π) := by
  have hfix : ∀ (i : Fin 3) (l : List ℕ), ((List.range 4).all fun m => decide (netExponent
      ((programTable (2 * 2) (withInverseTables levelTablesTwo) l).getD 1 []) m =
        netExponent [2 * 1] m)) = true → Commute (seatPush π i) (part π i (pairWord l)) := by
    intro i l hl
    have h := (pairFrame (hπ.pair i)).conj_eq_of_expo (commute_pushes (hπ.pair i))
      (show 1 < 4 by omega) (by simp) (expo_pairWord hl)
    rw [eval_singleton] at h
    exact (mul_inv_eq_iff_eq_mul.1 h).symm
  have htw : part π 2 (pairWord [2]) = thirdTwist π := by
    refine (congrArg π (tripleWord_shift (l := [2]) (by decide) 2)).symm.trans ?_
    refine (map_tripleWord_eq π (l' := shiftPlaces 1 [2]) (by decide +kernel)).trans ?_
    exact congrArg π (tripleWord_shift (by decide) 1)
  refine ⟨fun n hn => ?_, ?_⟩
  · rw [loopPushes_eq hn]
    have hl : ∀ i, i < 4 → ((List.range 4).all fun m => decide (netExponent
        ((programTable (2 * 2) (withInverseTables levelTablesTwo) (loopWord i)).getD 1 []) m =
          netExponent [2 * 1] m)) = true := by
      intro i hi
      interval_cases i <;> decide +kernel
    rcases hj with rfl | rfl <;> by_cases hp : n % 2 = 0 <;> simp only [hp, if_true, if_false]
    · exact hfix 1 _ (hl n hn)
    · have h : ∀ i, i < 4 → i % 2 ≠ 0 →
          programTable (2 * 3) (withInverseTables tripleTables)
            (shiftPlaces 1 (pushPlaces.getD 1 []) ++ shiftPlaces 2 (loopWord i)) =
          programTable (2 * 3) (withInverseTables tripleTables)
            (shiftPlaces 2 (loopWord i) ++ shiftPlaces 1 (pushPlaces.getD 1 [])) ∧
          (loopWord i).all (· < 16) = true := by
        intro i hi hi'
        interval_cases i <;> first
          | exact absurd rfl hi'
          | decide +kernel
      have h' := map_tripleWord_eq π (h n hn hp).1
      rw [tripleWord_append, tripleWord_append, map_mul, map_mul] at h'
      have e₁ : π (tripleWord (shiftPlaces 1 (pushPlaces.getD 1 []))) = seatPush π 1 :=
        congrArg π (tripleWord_shift (by decide) 1)
      have e₂ : π (tripleWord (shiftPlaces 2 (loopWord n))) = part π 2 (pairWord (loopWord n)) :=
        congrArg π (tripleWord_shift
          (fun a ha => by simpa using List.all_eq_true.1 (h n hn hp).2 a ha) 2)
      rw [e₁, e₂] at h'
      exact h'
    · -- carried to the frame of the pushes against the third handle
      let E : Q := part π 2 (pairWord [10])
      have hE : ∀ γ, E * part π 0 γ * E⁻¹ = part π 1 γ := fun γ => by
        simpa [E] using congrArg π (pairExt_conj γ).1
      have hm : E * farPushes π 1 * E⁻¹ = seatPush π 2 := by
        rw [farPushes_eq.2.1]
        have h := (pairFrame (hπ.pair 2)).conj_eq_of_expo (commute_pushes (hπ.pair 2))
          (γ := pairWord [10]) (n := 0) (by omega) (w := [2 * 1]) (by simp)
          (expo_pairWord (by decide +kernel))
        rw [eval_singleton] at h
        exact h
      have h := (farFrame hπ).conj_eq_of_expo (commute_farPushes hπ)
        (γ := pairWord (loopWord n)) (n := 1) (by omega) (w := [2 * 1]) (by simp)
        (expo_pairWord (hl n hn))
      rw [eval_singleton] at h
      rw [← hE, ← hm]
      exact (Commute.conj_iff E).2 (mul_inv_eq_iff_eq_mul.1 h).symm
    · exact hfix 2 _ (hl n hn)
  · rcases hj with rfl | rfl
    · exact hfix 1 [2] (by decide +kernel)
    · exact htw ▸ hfix 2 [2] (by decide +kernel)

/-- The commutator of the two pushes of a handle. -/
theorem commutator_loopPushes (hπ : KillsAllSep π) :
    ⁅loopPushes π 0, loopPushes π 2⁆ = (seatPush π 1)⁻¹ * (thirdTwist π)⁻¹ * (thirdTwist π)⁻¹ ∧
      ⁅loopPushes π 1, loopPushes π 3⁆ =
        (seatPush π 2)⁻¹ * (thirdTwist π)⁻¹ * (thirdTwist π)⁻¹ := by
  let p := fun n => loopPushPlaces.getD n []
  let v := pushPlaces.getD 3 [] ++ pushPlaces.getD 1 [] ++ invWord (pushPlaces.getD 3 [])
  have hv : ∀ j : Fin 3, π (tripleWord (shiftPlaces j v)) = seatPush π j := by
    intro j
    refine (congrArg π (tripleWord_shift (by decide) j)).trans ?_
    change part π j (pairWord v) = _
    rw [pairWord_append, pairWord_append, pairWord_invWord, map_mul, map_mul, map_inv]
    change pushes (part π j) 3 * pushes (part π j) 1 * (pushes (part π j) 3)⁻¹ = _
    rw [(commutatorElement_eq_one_iff_commute.1 (commute_pushes (hπ.pair j) (pushes (part π j) 3)
      ⟨3, by simp, rfl⟩ (pushes (part π j) 1) ⟨1, by simp, rfl⟩)).eq, mul_inv_cancel_right]
  have ht : π (tripleWord (shiftPlaces 1 [2])) = thirdTwist π := map_shiftPlaces_twist
  have hs₀ : π (tripleWord [14]) = 1 :=
    (congrArg π (tripleWord_single (by omega))).trans ((hπ.pair 0).map_correction (by simp))
  have hs₁ : π (tripleWord (shiftPlaces 2 [14])) = 1 :=
    (congrArg π (tripleWord_shift (by decide) 2)).trans ((hπ.pair 2).map_correction (by simp))
  have h₀ := map_tripleWord_eq π (l := p 0 ++ p 2 ++ invWord (p 0) ++ invWord (p 2))
    (l' := p 2 ++ (invWord (shiftPlaces 1 v) ++ invWord (shiftPlaces 1 [2]) ++
      invWord (shiftPlaces 1 [2]) ++ [14]) ++ invWord (p 2)) (by decide +kernel)
  have h₁ := map_tripleWord_eq π (l := p 1 ++ p 3 ++ invWord (p 1) ++ invWord (p 3))
    (l' := p 3 ++ (invWord (shiftPlaces 2 v) ++ invWord (shiftPlaces 1 [2]) ++
      invWord (shiftPlaces 1 [2]) ++ shiftPlaces 2 [14]) ++ invWord (p 3)) (by decide +kernel)
  have hv₁ := hv 1
  have hv₂ := hv 2
  simp only [Fin.val_one, Fin.val_two] at hv₁ hv₂
  simp only [tripleWord_append, tripleWord_invWord, map_mul, map_inv, hv₁, hv₂, ht, hs₀, hs₁,
    mul_one, p] at h₀ h₁
  have fT : Commute (loopPushes π 2) (thirdTwist π) ∧ Commute (loopPushes π 3) (thirdTwist π) :=
    ⟨((loopFrame (π := π)).commute_x _ (Subgroup.mem_zpowers _) 2 (by omega)).symm,
      ((loopFrame (π := π)).commute_x _ (Subgroup.mem_zpowers _) 3 (by omega)).symm⟩
  constructor
  · have c : Commute (loopPushes π 2)
        ((seatPush π 1)⁻¹ * (thirdTwist π)⁻¹ * (thirdTwist π)⁻¹) :=
      (((commute_seatPush hπ (Or.inl rfl)).1 2 (by omega)).symm.inv_right.mul_right
        fT.1.inv_right).mul_right fT.1.inv_right
    rw [← mul_inv_cancel_right ((seatPush π 1)⁻¹ * (thirdTwist π)⁻¹ * (thirdTwist π)⁻¹)
      (loopPushes π 2), ← c.eq]
    exact h₀
  · have c : Commute (loopPushes π 3)
        ((seatPush π 2)⁻¹ * (thirdTwist π)⁻¹ * (thirdTwist π)⁻¹) :=
      (((commute_seatPush hπ (Or.inr rfl)).1 3 (by omega)).symm.inv_right.mul_right
        fT.2.inv_right).mul_right fT.2.inv_right
    rw [← mul_inv_cancel_right ((seatPush π 2)⁻¹ * (thirdTwist π)⁻¹ * (thirdTwist π)⁻¹)
      (loopPushes π 3), ← c.eq]
    exact h₁

/-- The generators of the group of the pushes of the third handle and its twist. -/
abbrev loopGens (π : wordStabilizer 3 →* Q) : Set Q :=
  four (loopPushes π) ∪ (Subgroup.zpowers (thirdTwist π) : Set Q)

/-- The turns and the band twist move the pushes of the third handle. -/
theorem conj_loopPushes :
    let r := part π 0 (pairWord (turnPlaces.getD 0 []))
    let r' := part π 0 (pairWord (turnPlaces.getD 1 []))
    let d := part π 0 (pairWord bandPlaces)
    (r * loopPushes π 0 * r⁻¹ = loopPushes π 2 ∧ r * loopPushes π 1 * r⁻¹ = loopPushes π 1) ∧
      (r' * loopPushes π 1 * r'⁻¹ = loopPushes π 3 ∧ r' * loopPushes π 0 * r'⁻¹ = loopPushes π 0 ∧
        r' * loopPushes π 2 * r'⁻¹ = loopPushes π 2) ∧
      d * loopPushes π 1 * d⁻¹ = loopPushes π 1 ∧
      d * loopPushes π 3 * d⁻¹ = loopPushes π 3 * (loopPushes π 1)⁻¹ * loopPushes π 0 *
        loopPushes π 1 * (loopPushes π 3)⁻¹ * (loopPushes π 1)⁻¹ * loopPushes π 3 *
        (thirdTwist π)⁻¹ := by
  let p := fun n => loopPushPlaces.getD n []
  have e : ∀ l, (∀ i ∈ l, i < 16) → π (tripleWord l) = part π 0 (pairWord l) := fun l hl => by
    refine (congrArg π (Subtype.ext ?_)).trans (congrArg π (tripleWord_shift hl 0))
    simp [shiftPlaces]
  let R := turnPlaces.getD 0 []
  let R' := turnPlaces.getD 1 []
  let D := bandPlaces
  have h1 := map_tripleWord_eq π (l := R ++ p 0 ++ invWord R) (l' := p 2) (by decide +kernel)
  have h2 := map_tripleWord_eq π (l := R ++ p 1 ++ invWord R) (l' := p 1) (by decide +kernel)
  have h3 := map_tripleWord_eq π (l := R' ++ p 1 ++ invWord R') (l' := p 3) (by decide +kernel)
  have h4 := map_tripleWord_eq π (l := R' ++ p 0 ++ invWord R') (l' := p 0) (by decide +kernel)
  have h5 := map_tripleWord_eq π (l := R' ++ p 2 ++ invWord R') (l' := p 2) (by decide +kernel)
  have h6 := map_tripleWord_eq π (l := D ++ p 1 ++ invWord D) (l' := p 1) (by decide +kernel)
  have h7 := map_tripleWord_eq π (l := D ++ p 3 ++ invWord D)
    (l' := p 3 ++ invWord (p 1) ++ p 0 ++ p 1 ++ invWord (p 3) ++ invWord (p 1) ++ p 3 ++
      invWord (shiftPlaces 1 [2])) (by decide +kernel)
  simp only [tripleWord_append, tripleWord_invWord, map_mul, map_inv, p, e R (by decide),
    e R' (by decide), e D (by decide), map_shiftPlaces_twist] at h1 h2 h3 h4 h5 h6 h7
  exact ⟨⟨h1, h2⟩, ⟨h3, h4, h5⟩, h6, h7⟩

/-- The commutators of the pushes of the third handle are central among them. -/
theorem commute_commutator_loopPushes (hπ : KillsAllSep π) :
    ∀ a ∈ four (loopPushes π), ∀ b ∈ four (loopPushes π), ∀ c ∈ four (loopPushes π),
      Commute ⁅a, b⁆ c := by
  have hF := loopFrame (π := π)
  let C : Subgroup Q := Subgroup.centralizer (Subgroup.closure (loopGens π) : Set Q)
  have hCs : ∀ z ∈ C, ∀ a ∈ loopGens π, Commute z a := fun z hz a ha =>
    (hz a (Subgroup.subset_closure ha)).symm
  have hC : ∀ γ, ∀ z ∈ C, part π 0 γ * z * (part π 0 γ)⁻¹ ∈ C := by
    intro γ z hz b hb
    have hb' := hF.conj_mem_span γ⁻¹ b hb
    rw [map_inv, inv_inv] at hb'
    have e := (Commute.conj_iff (part π 0 γ)).2
      (show Commute ((part π 0 γ)⁻¹ * b * part π 0 γ) z from hz _ hb')
    simpa [mul_assoc] using e.eq
  obtain ⟨hc₀, hc₁⟩ := commutator_loopPushes hπ
  have hseat : ∀ j : Fin 3, j = 1 ∨ j = 2 →
      (seatPush π j)⁻¹ * (thirdTwist π)⁻¹ * (thirdTwist π)⁻¹ ∈ C := fun j hj b hb => by
    refine ((commute_of_mem_closure (fun a ha => ?_) hb).symm).eq
    have ht : Commute (thirdTwist π) a := by
      rcases ha with ⟨i, hi, rfl⟩ | ha
      exacts [hF.commute_x _ (Subgroup.mem_zpowers _) i hi,
        hF.commute_self _ (Subgroup.mem_zpowers _) a ha]
    have hu : Commute (seatPush π j) a := by
      rcases ha with ⟨i, hi, rfl⟩ | ha
      · exact (commute_seatPush hπ hj).1 i hi
      · obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.1 ha
        exact (commute_seatPush hπ hj).2.zpow_right m
    exact (hu.inv_left.mul_left ht.inv_left).mul_left ht.inv_left
  have h02 : ⁅loopPushes π 0, loopPushes π 2⁆ ∈ C := hc₀ ▸ hseat 1 (Or.inl rfl)
  have h13 : ⁅loopPushes π 1, loopPushes π 3⁆ ∈ C := hc₁ ▸ hseat 2 (Or.inr rfl)
  obtain ⟨⟨r0, r1⟩, ⟨s1, s0, s2⟩, d1, d3⟩ := conj_loopPushes (π := π)
  let w := part π 0 (pairWord bandPlaces) * loopPushes π 3 * (part π 0 (pairWord bandPlaces))⁻¹
  have hw : ⁅loopPushes π 1, w⁆ ∈ C := by
    have := commutator_conj_mem (hC (pairWord bandPlaces)) h13
    rwa [d1] at this
  let u : Set Q := {loopPushes π 1, loopPushes π 3, thirdTwist π, w}
  have hmem : ∀ i < 4, loopPushes π i ∈ Subgroup.closure (loopGens π) := fun i hi =>
    Subgroup.subset_closure (Or.inl ⟨i, hi, rfl⟩)
  have htm : thirdTwist π ∈ Subgroup.closure (loopGens π) :=
    Subgroup.subset_closure (Or.inr (Subgroup.mem_zpowers _))
  have hu : u ⊆ Subgroup.closure (loopGens π) := by
    rintro a (rfl | rfl | rfl | rfl)
    exacts [hmem 1 (by omega), hmem 3 (by omega), htm,
      hF.conj_mem_span _ _ (hmem 3 (by omega))]
  have h0 : loopPushes π 0 ∈ Subgroup.closure u := by
    have m1 : loopPushes π 1 ∈ Subgroup.closure u := Subgroup.subset_closure (Or.inl rfl)
    have m3 : loopPushes π 3 ∈ Subgroup.closure u :=
      Subgroup.subset_closure (Or.inr (Or.inl rfl))
    have mt : thirdTwist π ∈ Subgroup.closure u :=
      Subgroup.subset_closure (Or.inr (Or.inr (Or.inl rfl)))
    have mw : w ∈ Subgroup.closure u := Subgroup.subset_closure (Or.inr (Or.inr (Or.inr rfl)))
    have e : loopPushes π 0 = (loopPushes π 3 * (loopPushes π 1)⁻¹)⁻¹ * w * thirdTwist π *
        (loopPushes π 1 * (loopPushes π 3)⁻¹ * (loopPushes π 1)⁻¹ * loopPushes π 3)⁻¹ := by
      simp only [w, d3]
      group
    rw [e]
    exact mul_mem (mul_mem (mul_mem (inv_mem (mul_mem m3 (inv_mem m1))) mw) mt)
      (inv_mem (mul_mem (mul_mem (mul_mem m1 (inv_mem m3)) (inv_mem m1)) m3))
  have h01 : ⁅loopPushes π 0, loopPushes π 1⁆ ∈ C := by
    refine commutator_symm_mem (commutator_right_mem hCs hu (fun b hb => ?_) h0)
    rcases hb with rfl | rfl | rfl | rfl
    · simp
    · exact h13
    · rw [commutatorElement_eq_one_iff_commute.2
        ((hF.commute_x _ (Subgroup.mem_zpowers _) 1 (by omega)).symm)]
      exact one_mem _
    · exact hw
  intro a ha b hb c hc
  exact hCs _ (commutator_mem_four (hC _) (hC _) ⟨r0, r1⟩ ⟨s1, s0, s2⟩ h02 h13 h01 a ha b hb)
    c (Or.inl hc)

end StableMappingClass.Kernel
