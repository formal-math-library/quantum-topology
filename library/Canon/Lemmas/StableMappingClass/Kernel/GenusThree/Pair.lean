/-
The four pushes of genus two modulo the separating twists.
-/
import Canon.Lemmas.StableMappingClass.Kernel.GenusThree.Frame

/-!
# The pushes in genus two

A homomorphism of the stabiliser of genus two that kills the two separating twists sends the four
pushes to commuting elements, on which the stabiliser acts as on homology.

## Main results

* `StableMappingClass.Kernel.commute_pushes`: they commute.
* `StableMappingClass.Kernel.Frame.conj_eq_of_expo`: the action.
-/

open scoped commutatorElement
open Surface Surface.Johnson StableMappingClass.WordTable

noncomputable section

namespace StableMappingClass.Kernel

open StableMappingClass.Torelli (levelTablesTwo HandleFree sepTwist)
open StableMappingClass.Johnson (homAction)

variable {Q : Type*} [Group Q]

/-- The exponents of an image under a program, from the tables. -/
theorem expo_pairWord {l : List ℕ} {n : ℕ} {w : List ℕ}
    (h : ((List.range 4).all fun i => decide (netExponent
      ((programTable (2 * 2) (withInverseTables levelTablesTwo) l).getD n []) i =
        netExponent w i)) = true) :
    expo ((pairWord l : MulAut (HandleFree 2)) (gen 2 n)) = expo (eval (gen 2) w) := by
  have hr := represents_programTable (x := gen 2) (fun _ hi => gen_eq_one hi)
    (represents_getD Torelli.tabled_levelAutsTwo.forall₂_withInverses) l n
  rw [show (pairWord l : MulAut (HandleFree 2)) (gen 2 n) = _ from hr]
  exact expo_eval_eq_of_net fun i hi =>
    of_decide_eq_true (List.all_eq_true.1 h i (List.mem_range.2 hi))

/-- The table of the twist about the boundary. -/
def boundaryTwistTable : List (List ℕ) :=
  [[0, 4, 1, 5, 2, 6, 3, 7, 0, 6, 2, 7, 3, 4, 0, 5, 1],
    [0, 4, 1, 5, 2, 6, 3, 7, 2, 6, 2, 7, 3, 4, 0, 5, 1],
    [0, 4, 1, 5, 2, 6, 3, 7, 4, 6, 2, 7, 3, 4, 0, 5, 1],
    [0, 4, 1, 5, 2, 6, 3, 6, 2, 7, 3, 4, 0, 5, 1]]

/-- The separating twists as programs. -/
theorem pairWord_sepTwist :
    pairWord [14] = sepTwist 0 1 one_le_two ∧
      pairWord [10, 10, 14, 10, 14, 11] = sepTwist 0 2 le_rfl := by
  refine ⟨Subtype.ext (mul_one _), Subtype.ext ?_⟩
  have e : programTable (2 * 2) (withInverseTables levelTablesTwo) [10, 10, 14, 10, 14, 11] =
      boundaryTwistTable := by decide +kernel
  have hr := represents_programTable (x := gen 2) (fun _ hi => gen_eq_one hi)
    (represents_getD Torelli.tabled_levelAutsTwo.forall₂_withInverses) [10, 10, 14, 10, 14, 11]
  rw [e] at hr
  refine Represents.eq closure_range_gen hr (represents_of_forall le_rfl fun y => ?_)
  obtain ⟨⟨a₀, b₀⟩, -⟩ := Torelli.sepTwist_mem (g := 2) (p := 0) (q := 2) (hq := le_rfl)
    (i := 0) le_rfl zero_lt_two
  obtain ⟨⟨a₁, b₁⟩, -⟩ := Torelli.sepTwist_mem (g := 2) (p := 0) (q := 2) (hq := le_rfl)
    (i := 1) zero_le_one one_lt_two
  rcases y with i | i <;> fin_cases i
  all_goals first
    | simpa [Torelli.handleA, Torelli.handleB, Torelli.seg, List.range', boundaryTwistTable, eval,
        letter, gen, index, commutatorElement_def, mul_assoc] using a₀
    | simpa [Torelli.handleA, Torelli.handleB, Torelli.seg, List.range', boundaryTwistTable, eval,
        letter, gen, index, commutatorElement_def, mul_assoc] using a₁
    | simpa [Torelli.handleA, Torelli.handleB, Torelli.seg, List.range', boundaryTwistTable, eval,
        letter, gen, index, commutatorElement_def, mul_assoc] using b₀
    | simpa [Torelli.handleA, Torelli.handleB, Torelli.seg, List.range', boundaryTwistTable, eval,
        letter, gen, index, commutatorElement_def, mul_assoc] using b₁

/-- A homomorphism that kills the two separating twists. -/
structure KillsSep (f : wordStabilizer 2 →* Q) : Prop where
  /-- It kills the twist about the first handle. -/
  first : f (sepTwist 0 1 one_le_two) = 1
  /-- It kills the twist about both handles. -/
  boundary : f (sepTwist 0 2 le_rfl) = 1

/-- The exchange becomes an involution. -/
theorem KillsSep.swap_sq {f : wordStabilizer 2 →* Q} (hf : KillsSep f) :
    f (pairWord [10]) * f (pairWord [10]) = 1 := by
  have h₁ : f (pairWord [14]) = 1 := by rw [pairWord_sepTwist.1, hf.first]
  have h₂ : f (pairWord [10, 10, 14, 10, 14, 11]) = 1 := by
    rw [pairWord_sepTwist.2, hf.boundary]
  have h₃ : f (pairWord [11]) = (f (pairWord [10]))⁻¹ := by
    rw [← map_inv, ← pairWord_invWord]; rfl
  rw [show [10, 10, 14, 10, 14, 11] = [10] ++ [10] ++ [14] ++ [10] ++ [14] ++ [11] from rfl] at h₂
  simp only [pairWord_append, map_mul, h₁, h₃, mul_one, mul_inv_cancel_right] at h₂
  exact h₂

/-- The twist about the second handle and all corrections are killed. -/
theorem KillsSep.map_correction {f : wordStabilizer 2 →* Q} (hf : KillsSep f) {l : List ℕ}
    (hl : l ∈ [[], [14], [15], [10, 14, 11], [10, 15, 11], [10, 10, 14, 10, 14, 11],
      [10, 15, 11, 15, 11, 11]]) : f (pairWord l) = 1 := by
  have h₁ : f (pairWord [14]) = 1 := by rw [pairWord_sepTwist.1, hf.first]
  have h₂ : f (pairWord [15]) = 1 := by
    rw [show [15] = invWord [14] from rfl, pairWord_invWord, map_inv, h₁, inv_one]
  have h₃ : f (pairWord [11]) = (f (pairWord [10]))⁻¹ := by
    rw [← map_inv, ← pairWord_invWord]; rfl
  have h₄ : f (pairWord [10, 10, 14, 10, 14, 11]) = 1 := by
    rw [pairWord_sepTwist.2, hf.boundary]
  have h₅ : f (pairWord [10, 15, 11, 15, 11, 11]) = 1 := by
    rw [show [10, 15, 11, 15, 11, 11] = invWord [10, 10, 14, 10, 14, 11] from rfl,
      pairWord_invWord, map_inv, h₄, inv_one]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact map_one f
  · exact h₁
  · exact h₂
  · rw [show [10, 14, 11] = [10] ++ [14] ++ [11] from rfl, pairWord_append, pairWord_append,
      map_mul, map_mul, h₁, h₃, mul_one, mul_inv_cancel]
  · rw [show [10, 15, 11] = [10] ++ [15] ++ [11] from rfl, pairWord_append, pairWord_append,
      map_mul, map_mul, h₂, h₃, mul_one, mul_inv_cancel]
  · exact h₄
  · exact h₅

/-- The images of the four pushes. -/
def pushes (f : wordStabilizer 2 →* Q) (n : ℕ) : Q := f (pairWord (pushPlaces.getD n []))

/-- The pushes form a frame. -/
theorem pairFrame {f : wordStabilizer 2 →* Q} (hf : KillsSep f) : Frame f (pushes f) ⊥ where
  commute_T τ hτ γ := by rw [Subgroup.mem_bot.1 hτ]; exact Commute.one_left _
  commute_x τ hτ n _ := by rw [Subgroup.mem_bot.1 hτ]; exact Commute.one_left _
  commute_self τ hτ σ _ := by rw [Subgroup.mem_bot.1 hτ]; exact Commute.one_left _
  rule k hk n hn := by
    obtain ⟨hw, he⟩ := rule_word_spec checkExponents_rules.1 hk hn
    refine ⟨_, 1, one_mem _, hw, he, ?_⟩
    have hd : ((List.range 40).all fun j => decide ((pairRules.getD j ([], [])).2 ∈
        [[], [14], [15], [10, 14, 11], [10, 15, 11], [10, 10, 14, 10, 14, 11],
          [10, 15, 11, 15, 11, 11]])) = true := by decide +kernel
    have hc := of_decide_eq_true (List.all_eq_true.1 hd (4 * k + n) (List.mem_range.2 (by omega)))
    have h := congrArg f (pairWord_conj hk hn)
    rw [pairWord_append, pairWord_append, pairWord_append, map_mul, map_mul, map_mul,
      hf.map_correction hc, map_pairWord_expand, show [flip k] = invWord [k] from rfl,
      pairWord_invWord, map_inv] at h
    exact h

/-- An identity of programs in a group. -/
theorem map_pairWord_eq (f : wordStabilizer 2 →* Q) {l l' : List ℕ}
    (he : programTable (2 * 2) (withInverseTables levelTablesTwo) l =
      programTable (2 * 2) (withInverseTables levelTablesTwo) l') :
    f (pairWord l) = f (pairWord l') :=
  congrArg f (pairWord_eq he)

/-- The pushes commute. -/
theorem commute_pushes {f : wordStabilizer 2 →* Q} (hf : KillsSep f) :
    ∀ a ∈ four (pushes f), ∀ b ∈ four (pushes f), ⁅a, b⁆ = 1 := by
  have cD : f (pairWord [10, 15, 11, 15, 11, 11]) = 1 := hf.map_correction (by simp)
  have cD' : f (pairWord [10, 10, 14, 10, 14, 11]) = 1 := hf.map_correction (by simp)
  have cS : f (pairWord [15]) = 1 := hf.map_correction (by simp)
  have cS' : f (pairWord [14]) = 1 := hf.map_correction (by simp)
  have cT : f (pairWord [10, 14, 11]) = 1 := hf.map_correction (by simp)
  have cT' : f (pairWord [10, 15, 11]) = 1 := hf.map_correction (by simp)
  let p := fun n => pushPlaces.getD n []
  let D := bandPlaces
  let R := turnPlaces.getD 0 []
  let R' := turnPlaces.getD 1 []
  have h02' := map_pairWord_eq f (l := p 0 ++ p 2 ++ invWord (p 0) ++ invWord (p 2))
    (l' := invWord ([10, 10, 14, 10, 14, 11] ++ [15] ++ [10, 14, 11])) (by decide +kernel)
  have h13 := map_pairWord_eq f (l := p 1 ++ p 3 ++ invWord (p 1) ++ invWord (p 3))
    (l' := invWord ([10, 10, 14, 10, 14, 11] ++ [14] ++ [10, 15, 11])) (by decide +kernel)
  have hD₀ := map_pairWord_eq f (l := D ++ p 0 ++ invWord D) (l' := p 0) (by decide +kernel)
  have hD₂ := map_pairWord_eq f (l := D ++ p 2 ++ invWord D)
    (l' := invWord (p 0) ++ p 3 ++ p 1 ++ invWord (p 3) ++ p 2 ++
      [10, 15, 11, 15, 11, 11]) (by decide +kernel)
  have hR₀ := map_pairWord_eq f (l := R ++ p 0 ++ invWord R)
    (l' := p 0 ++ p 2 ++ invWord (p 0)) (by decide +kernel)
  have hR₁ := map_pairWord_eq f (l := R ++ p 1 ++ invWord R) (l' := p 1) (by decide +kernel)
  have hS₁ := map_pairWord_eq f (l := R' ++ p 1 ++ invWord R')
    (l' := p 1 ++ p 3 ++ invWord (p 1)) (by decide +kernel)
  have hS₀ := map_pairWord_eq f (l := R' ++ p 0 ++ invWord R') (l' := p 0) (by decide +kernel)
  have hS₂ := map_pairWord_eq f (l := R' ++ p 2 ++ invWord R') (l' := p 2) (by decide +kernel)
  simp only [pairWord_append, pairWord_invWord, map_mul, map_inv, cD, cD', cS, cS', cT, cT',
    inv_one, mul_one, p] at h02' h13 hD₀ hD₂ hR₀ hR₁ hS₁ hS₀ hS₂
  change ⁅pushes f 0, pushes f 2⁆ = 1 at h02'
  change ⁅pushes f 1, pushes f 3⁆ = 1 at h13
  change _ * pushes f 0 * _ = pushes f 0 at hD₀
  change _ * pushes f 2 * _ = (pushes f 0)⁻¹ * pushes f 3 * pushes f 1 * (pushes f 3)⁻¹ *
    pushes f 2 at hD₂
  change _ * pushes f 0 * _ = pushes f 0 * pushes f 2 * (pushes f 0)⁻¹ at hR₀
  change _ * pushes f 1 * _ = pushes f 1 * pushes f 3 * (pushes f 1)⁻¹ at hS₁
  rw [commutatorElement_eq_one_iff_commute] at h02' h13
  rw [h02'.eq, mul_inv_cancel_right] at hR₀
  rw [h13.eq, mul_inv_cancel_right] at hS₁
  rw [mul_assoc _ (pushes f 3) (pushes f 1), ← h13.eq, ← mul_assoc (pushes f 0)⁻¹,
    mul_inv_cancel_right] at hD₂
  have hD := (Commute.conj_iff (f (pairWord D))).2 h02'
  rw [hD₀, hD₂] at hD
  have h01 : Commute (pushes f 0) (pushes f 1) := by
    have := ((Commute.refl (pushes f 0)).mul_right hD).mul_right h02'.inv_right
    simpa [mul_assoc] using this
  intro a ha b hb
  have h := commutator_mem_four (Z := (⊥ : Subgroup Q)) (x := pushes f)
    (r₀ := f (pairWord R)) (r₁ := f (pairWord R')) (fun z hz => by simp [Subgroup.mem_bot.1 hz])
    (fun z hz => by simp [Subgroup.mem_bot.1 hz]) ⟨hR₀, hR₁⟩ ⟨hS₁, hS₀, hS₂⟩
    (by simpa [commutatorElement_eq_one_iff_commute] using h02')
    (by simpa [commutatorElement_eq_one_iff_commute] using h13)
    (by simpa [commutatorElement_eq_one_iff_commute] using h01) a ha b hb
  exact Subgroup.mem_bot.1 h

namespace Frame

variable {ψ : wordStabilizer 2 →* Q} {x : ℕ → Q} (h : Frame ψ x ⊥)
  (hx : ∀ a ∈ four x, ∀ b ∈ four x, ⁅a, b⁆ = 1)
include h hx

omit h in
/-- Commuting elements have trivial commutators. -/
theorem commute_commutator_of_bot :
    ∀ a ∈ four x, ∀ b ∈ four x, ∀ c ∈ four x, Commute ⁅a, b⁆ c := fun a ha b hb c _ => by
  rw [hx a ha b hb]
  exact Commute.one_left c

omit h in
/-- The span of their commutators is trivial. -/
theorem commutatorSpan_eq_bot : commutatorSpan x (⊥ : Subgroup Q) = ⊥ := by
  rw [commutatorSpan, sup_bot_eq, eq_bot_iff, Subgroup.closure_le]
  rintro _ ⟨a, ha, b, hb, rfl⟩
  exact hx a ha b hb

/-- A commuting frame is moved as homology. -/
theorem conj_eq_of_expo {γ : wordStabilizer 2} {n : ℕ} (hn : n < 4) {w : List ℕ}
    (hw : ∀ c ∈ w, c < 8)
    (he : expo ((γ : MulAut (HandleFree 2)) (gen 2 n)) = expo (eval (gen 2) w)) :
    ψ γ * x n * (ψ γ)⁻¹ = eval x w := by
  have h₁ := h.conj_wordHom_mem (commute_commutator_of_bot hx) γ (gen 2 n)
  have h₂ := mul_mem h₁ (wordHom_div_mem (x := x) (Z := commutatorSpan x ⊥)
    (fun z hz a ha => h.commute_commutatorSpan (commute_commutator_of_bot hx) hz (Or.inl ha))
    (fun a ha b hb => commutator_mem_commutatorSpan ha hb) he)
  rw [commutatorSpan_eq_bot hx, wordHom_gen hn, wordHom_eval hw, Subgroup.mem_bot] at h₂
  exact mul_inv_eq_one.1 (by simpa [mul_assoc] using h₂)

/-- An element with trivial action on homology fixes a commuting frame. -/
theorem commute_torelli {γ : wordStabilizer 2}
    (hγ : homAction 2 (γ : MulAut (HandleFree 2)) = 1) {a : Q} (ha : a ∈ four x) :
    Commute (ψ γ) a := by
  obtain ⟨n, hn, rfl⟩ := ha
  have h₁ := h.conj_commutator_mem (commute_commutator_of_bot hx) hγ hn
  rw [commutatorSpan_eq_bot hx, Subgroup.mem_bot] at h₁
  exact commutatorElement_eq_one_iff_commute.1 h₁

omit hx in
/-- The span of a commuting frame is preserved. -/
theorem conj_mem_closure (γ : wordStabilizer 2) {a : Q} (ha : a ∈ Subgroup.closure (four x)) :
    ψ γ * a * (ψ γ)⁻¹ ∈ Subgroup.closure (four x) := by
  have h₁ := h.conj_mem_span γ a (Subgroup.closure_mono Set.subset_union_left ha)
  rwa [Subgroup.closure_union, Subgroup.closure_eq, sup_bot_eq] at h₁

end Frame

end StableMappingClass.Kernel
