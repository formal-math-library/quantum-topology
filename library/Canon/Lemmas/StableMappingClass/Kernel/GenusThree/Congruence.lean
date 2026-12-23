/-
Words in elements whose commutators lie in a subgroup centralised by them.
-/
import Canon.Lemmas.StableMappingClass.Johnson.WordTorelli
import Canon.Lemmas.StableMappingClass.Torelli.WordTable

/-!
# Congruences modulo central commutators

Let `Z` be a subgroup of a group, centralised by a set `s` and holding the commutators of `s`.
Then it holds all commutators of the generated group, and a word in four such elements is fixed
modulo `Z` by its exponents.

## Main results

* `StableMappingClass.Kernel.commutator_mem_of_mem_closure`
* `StableMappingClass.Kernel.commutator_mem_four`: from one mixed pair to all.
* `StableMappingClass.Kernel.wordHom_div_mem`: words with equal exponents are congruent.
-/

open scoped commutatorElement
open Surface Surface.Johnson

noncomputable section

namespace StableMappingClass.Kernel

variable {G : Type*} [Group G] {s : Set G} {Z : Subgroup G}

/-- What commutes with the generators commutes with the group they generate. -/
theorem commute_of_mem_closure {z b : G} (h : ∀ a ∈ s, Commute z a)
    (hb : b ∈ Subgroup.closure s) : Commute z b := by
  induction hb using Subgroup.closure_induction with
  | mem a ha => exact h a ha
  | one => exact Commute.one_right z
  | mul a b _ _ ha hb => exact ha.mul_right hb
  | inv a _ ha => exact ha.inv_right

/-- The elements with commutator in `Z` against a fixed one form a subgroup. -/
theorem commutator_right_mem (hc : ∀ z ∈ Z, ∀ a ∈ s, Commute z a) {a : G} {u : Set G}
    (hu : u ⊆ Subgroup.closure s) (h : ∀ b ∈ u, ⁅a, b⁆ ∈ Z) {b : G}
    (hb : b ∈ Subgroup.closure u) : ⁅a, b⁆ ∈ Z := by
  have hle : Subgroup.closure u ≤ Subgroup.closure s := (Subgroup.closure_le _).2 hu
  induction hb using Subgroup.closure_induction with
  | mem b hb => exact h b hb
  | one => simp
  | mul b c hbu _ hb hc' =>
    have e := commute_of_mem_closure (hc _ hc') (hle hbu)
    rw [show ⁅a, b * c⁆ = ⁅a, b⁆ * (b * ⁅a, c⁆ * b⁻¹) by
      simp [commutatorElement_def, mul_assoc], ← e.eq, mul_inv_cancel_right]
    exact mul_mem hb hc'
  | inv b hbu hb =>
    have e := (commute_of_mem_closure (hc _ hb) (hle hbu)).inv_left
    rw [show ⁅a, b⁻¹⁆ = b⁻¹ * (⁅a, b⁆⁻¹ * b) by simp [commutatorElement_def, mul_assoc],
      e.eq, inv_mul_cancel_left]
    exact inv_mem hb

/-- The order in a commutator does not matter for membership. -/
theorem commutator_symm_mem {a b : G} (h : ⁅a, b⁆ ∈ Z) : ⁅b, a⁆ ∈ Z := by
  rw [← commutatorElement_inv a b]
  exact inv_mem h

/-- If the commutators of the generators lie in `Z`, so do all. -/
theorem commutator_mem_of_mem_closure (hc : ∀ z ∈ Z, ∀ a ∈ s, Commute z a)
    (h : ∀ a ∈ s, ∀ b ∈ s, ⁅a, b⁆ ∈ Z) {a b : G} (ha : a ∈ Subgroup.closure s)
    (hb : b ∈ Subgroup.closure s) : ⁅a, b⁆ ∈ Z :=
  commutator_right_mem hc Subgroup.subset_closure
    (fun c hc' => commutator_symm_mem
      (commutator_right_mem hc Subgroup.subset_closure (h c hc') ha)) hb

/-- An automorphism that preserves `Z` moves a pair with commutator in `Z` to such a pair. -/
theorem commutator_conj_mem {r a b : G} (hr : ∀ z ∈ Z, r * z * r⁻¹ ∈ Z) (h : ⁅a, b⁆ ∈ Z) :
    ⁅r * a * r⁻¹, r * b * r⁻¹⁆ ∈ Z := by
  rw [← conjugate_commutatorElement]
  exact hr _ h

/-- For four elements, two handles `0 2` and `1 3`, one mixed pair spreads to all pairs under
elements that carry `0` to `2` and `1` to `3`. -/
theorem commutator_mem_four {x : ℕ → G} {r₀ r₁ : G} (hr₀ : ∀ z ∈ Z, r₀ * z * r₀⁻¹ ∈ Z)
    (hr₁ : ∀ z ∈ Z, r₁ * z * r₁⁻¹ ∈ Z) (e₀ : r₀ * x 0 * r₀⁻¹ = x 2 ∧ r₀ * x 1 * r₀⁻¹ = x 1)
    (e₁ : r₁ * x 1 * r₁⁻¹ = x 3 ∧ r₁ * x 0 * r₁⁻¹ = x 0 ∧ r₁ * x 2 * r₁⁻¹ = x 2)
    (h₀₂ : ⁅x 0, x 2⁆ ∈ Z) (h₁₃ : ⁅x 1, x 3⁆ ∈ Z) (h₀₁ : ⁅x 0, x 1⁆ ∈ Z) :
    ∀ a ∈ x '' {i | i < 4}, ∀ b ∈ x '' {i | i < 4}, ⁅a, b⁆ ∈ Z := by
  have h₂₁ := commutator_conj_mem hr₀ h₀₁
  rw [e₀.1, e₀.2] at h₂₁
  have h₀₃ := commutator_conj_mem hr₁ h₀₁
  rw [e₁.1, e₁.2.1] at h₀₃
  have h₂₃ := commutator_conj_mem hr₁ h₂₁
  rw [e₁.1, e₁.2.2] at h₂₃
  rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩
  simp only [Set.mem_ofPred_eq] at hi hj
  interval_cases i <;> interval_cases j <;>
    first
    | simp only [commutatorElement_self, one_mem]
    | assumption
    | exact commutator_symm_mem ‹_›

/-- The homomorphism from the free group on two handles sending the generators to the `x i`. -/
def wordHom (x : ℕ → G) : FreeGroup (Fin 2 ⊕ Fin 2) →* G :=
  FreeGroup.lift fun y => x (WordTable.index 2 y)

/-- The homomorphism on a letter. -/
theorem wordHom_of (x : ℕ → G) (y : Fin 2 ⊕ Fin 2) :
    wordHom x (FreeGroup.of y) = x (WordTable.index 2 y) :=
  FreeGroup.lift_apply_of

/-- The homomorphism lands in the generated group. -/
theorem wordHom_mem (x : ℕ → G) (f : FreeGroup (Fin 2 ⊕ Fin 2)) :
    wordHom x f ∈ Subgroup.closure (x '' {i | i < 4}) := by
  induction f using FreeGroup.induction_on with
  | C1 => simp
  | of y =>
    rw [wordHom_of]
    refine Subgroup.subset_closure ⟨_, ?_, rfl⟩
    rcases y with i | i <;> simp [WordTable.index] <;> omega
  | inv_of y ih => simpa using inv_mem ih
  | mul a b ha hb => rw [map_mul]; exact mul_mem ha hb

/-- The homomorphism on a listed generator. -/
theorem wordHom_gen {x : ℕ → G} {i : ℕ} (hi : i < 4) : wordHom x (WordTable.gen 2 i) = x i := by
  obtain ⟨y, rfl⟩ := WordTable.exists_index (k := 2) hi
  rw [WordTable.gen_index, wordHom_of]

/-- The homomorphism computes words in letters below `8`. -/
theorem wordHom_eval {x : ℕ → G} {w : List ℕ} (hw : ∀ c ∈ w, c < 8) :
    wordHom x (WordTable.eval (WordTable.gen 2) w) = WordTable.eval x w := by
  induction w with
  | nil => simp
  | cons c w ih =>
    have hc : c / 2 < 4 := by have := hw c List.mem_cons_self; omega
    simp only [WordTable.eval_cons, map_mul, ih fun d hd => hw d (List.mem_cons_of_mem _ hd)]
    congr 1
    unfold WordTable.letter
    split_ifs <;> simp [wordHom_gen hc]

/-- Words with equal exponents are congruent modulo `Z`. -/
theorem wordHom_div_mem {x : ℕ → G} (hc : ∀ z ∈ Z, ∀ a ∈ x '' {i | i < 4}, Commute z a)
    (h : ∀ a ∈ x '' {i | i < 4}, ∀ b ∈ x '' {i | i < 4}, ⁅a, b⁆ ∈ Z)
    {f f' : FreeGroup (Fin 2 ⊕ Fin 2)} (he : expo f = expo f') :
    wordHom x f * (wordHom x f')⁻¹ ∈ Z := by
  let L := Subgroup.closure (x '' {i | i < 4})
  let W : Subgroup L := Z.subgroupOf L
  have : W.Normal := ⟨fun z hz b => by
    have e : Commute (z : G) b := commute_of_mem_closure (hc _ hz) b.2
    rwa [show b * z * b⁻¹ = z from Subtype.ext (by
      simp [← e.eq])]⟩
  have hcomm : ∀ a b : L ⧸ W, a * b = b * a := by
    intro a b
    induction a using QuotientGroup.induction_on with | _ a =>
    induction b using QuotientGroup.induction_on with | _ b =>
    rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq]
    have hm := commutator_mem_of_mem_closure hc h (inv_mem b.2) (inv_mem a.2)
    simpa [W, Subgroup.mem_subgroupOf, commutatorElement_def, mul_assoc] using hm
  let : CommGroup (L ⧸ W) := { (inferInstance : Group (L ⧸ W)) with mul_comm := hcomm }
  let q : FreeGroup (Fin 2 ⊕ Fin 2) →* L ⧸ W :=
    (QuotientGroup.mk' W).comp ((wordHom x).codRestrict L (wordHom_mem x))
  let ψ : Homology 2 →+ Additive (L ⧸ W) :=
    Finsupp.liftAddHom fun y => zmultiplesHom _ (Additive.ofMul (q (FreeGroup.of y)))
  have hψ : ∀ f, ψ (expo f) = Additive.ofMul (q f) := by
    intro f
    induction f using FreeGroup.induction_on with
    | C1 => simp
    | of y => simp [ψ, expo_of]
    | inv_of y ih => simp only [expo_inv, map_neg, ih, map_inv, ofMul_inv]
    | mul a b ha hb => simp only [expo_mul, map_add, ha, hb, map_mul, ofMul_mul]
  have hq : q f' = q f := Additive.ofMul.injective (by rw [← hψ, ← hψ, he])
  have hm : ((wordHom x).codRestrict L (wordHom_mem x) f *
      ((wordHom x).codRestrict L (wordHom_mem x) f')⁻¹ : L) ∈ W := by
    rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_inv, mul_inv_eq_one]
    exact hq.symm
  simpa [W, Subgroup.mem_subgroupOf] using hm

/-- Words whose exponents agree at the four places have equal exponent vectors. -/
theorem expo_eval_eq_of_net {w w' : List ℕ}
    (h : ∀ i < 4, WordTable.netExponent w i = WordTable.netExponent w' i) :
    expo (WordTable.eval (WordTable.gen 2) w) = expo (WordTable.eval (WordTable.gen 2) w') := by
  ext y
  rw [WordTable.expo_eval_apply, WordTable.expo_eval_apply]
  exact h _ (by rcases y with i | i <;> simp [WordTable.index] <;> omega)

end StableMappingClass.Kernel
