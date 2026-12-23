/-
Four elements moved linearly by the twists of genus two, up to central commutators.
-/
import Canon.Lemmas.StableMappingClass.Kernel.GenusThree.Congruence
import Canon.Lemmas.StableMappingClass.Kernel.GenusThree.Programs
import Canon.Lemmas.StableMappingClass.Torelli.PushRelations

/-!
# Frames

A frame is a homomorphism of the stabiliser of genus two, four elements `x n` and a subgroup `T`
that both centralise, such that the five twists and their inverses conjugate the elements into
words with the exponents of their action on homology, times elements of `T`.  Once the commutators
of the four commute with the four, the whole stabiliser acts in this way modulo the subgroup of
these commutators and `T`.

## Main results

* `StableMappingClass.Kernel.forall_of_places`: induction on the five twists and their inverses.
* `StableMappingClass.Kernel.Frame.conj_mem_span`, `conj_mem_commutatorSpan`,
  `conj_commutator_mem`, `commute_of_homAction_eq_one`.
-/

open scoped commutatorElement
open Surface Surface.Johnson StableMappingClass.WordTable

noncomputable section

namespace StableMappingClass.Kernel

open StableMappingClass.Torelli (levelAutsTwo levelTablesTwo levelA levelB levelC HandleFree)
open StableMappingClass.Johnson (homAction homAction_expo)

/-- The five twists and their inverses generate as a monoid. -/
theorem forall_of_places {p : wordStabilizer 2 → Prop} (one : p 1)
    (mul : ∀ γ δ, p γ → p δ → p (γ * δ)) (gen : ∀ k < 10, p (pairWord [k]))
    (γ : wordStabilizer 2) : p γ := by
  have hmem : γ ∈ Subgroup.closure ({x : wordStabilizer 2 |
      (∃ k < 2, x = levelA 2 k ∨ x = levelB 2 k) ∨ ∃ k, k + 1 < 2 ∧ x = levelC 2 k}) := by
    change γ ∈ Subgroup.closure (Torelli.levelTwists 2)
    exact (Torelli.closure_levelTwists 2).symm ▸ Subgroup.mem_top γ
  rw [← Subgroup.mem_toSubmonoid, Subgroup.closure_toSubmonoid] at hmem
  induction hmem using Submonoid.closure_induction with
  | one => exact one
  | mul a b _ _ ha hb => exact mul a b ha hb
  | mem a ha =>
    suffices ∃ k < 10, a = pairWord [k] by
      obtain ⟨k, hk, rfl⟩ := this
      exact gen k hk
    have e : ∀ k < 10, (pairWord [k] : MulAut (HandleFree 2)) =
        (withInverses levelAutsTwo).getD k 1 := fun k _ => mul_one _
    have key : ∀ b : wordStabilizer 2,
        ((∃ k < 2, b = levelA 2 k ∨ b = levelB 2 k) ∨ ∃ k, k + 1 < 2 ∧ b = levelC 2 k) →
        ∃ k < 5, b = pairWord [2 * k] ∧ b⁻¹ = pairWord [2 * k + 1] := by
      rintro b (⟨k, hk, rfl | rfl⟩ | ⟨k, hk, rfl⟩)
      · interval_cases k
        · exact ⟨0, by omega, Subtype.ext (e 0 (by omega)).symm,
            Subtype.ext (e 1 (by omega)).symm⟩
        · exact ⟨1, by omega, Subtype.ext (e 2 (by omega)).symm,
            Subtype.ext (e 3 (by omega)).symm⟩
      · interval_cases k
        · exact ⟨2, by omega, Subtype.ext (e 4 (by omega)).symm,
            Subtype.ext (e 5 (by omega)).symm⟩
        · exact ⟨3, by omega, Subtype.ext (e 6 (by omega)).symm,
            Subtype.ext (e 7 (by omega)).symm⟩
      · obtain rfl : k = 0 := by omega
        exact ⟨4, by omega, Subtype.ext (e 8 (by omega)).symm,
          Subtype.ext (e 9 (by omega)).symm⟩
    rcases ha with ha | ha
    · obtain ⟨k, hk, h, -⟩ := key a ha
      exact ⟨2 * k, by omega, h⟩
    · obtain ⟨k, hk, -, h⟩ := key a⁻¹ ha
      exact ⟨2 * k + 1, by omega, by rwa [inv_inv] at h⟩

variable {Q : Type*} [Group Q]

/-- A list of programs read in a group. -/
theorem map_pairWord_expand (f : wordStabilizer 2 →* Q) (x : List (List ℕ)) (w : List ℕ) :
    f (pairWord (expand x w)) = eval (fun i => f (pairWord (x.getD i []))) w := by
  induction w with
  | nil => rw [show expand x [] = [] from rfl, pairWord_nil, map_one, eval_nil]
  | cons c w ih =>
    rw [show expand x (c :: w) = (if c % 2 = 0 then x.getD (c / 2) [] else
      invWord (x.getD (c / 2) [])) ++ expand x w from List.flatMap_cons,
      pairWord_append, map_mul, ih, eval_cons]
    congr 1
    unfold letter
    split_ifs
    · rfl
    · rw [pairWord_invWord, map_inv]

/-- A list of programs of genus three read in a group. -/
theorem map_tripleWord_expand (f : wordStabilizer 3 →* Q) (x : List (List ℕ)) (w : List ℕ) :
    f (tripleWord (expand x w)) = eval (fun i => f (tripleWord (x.getD i []))) w := by
  induction w with
  | nil => exact (congrArg f (Subtype.ext rfl)).trans ((map_one f).trans (eval_nil _).symm)
  | cons c w ih =>
    rw [show expand x (c :: w) = (if c % 2 = 0 then x.getD (c / 2) [] else
      invWord (x.getD (c / 2) [])) ++ expand x w from List.flatMap_cons,
      tripleWord_append, map_mul, ih, eval_cons]
    congr 1
    unfold letter
    split_ifs
    · rfl
    · rw [tripleWord_invWord, map_inv]

/-- What the check of exponents says. -/
theorem rule_word_spec {R : List (List ℕ × List ℕ)} (h : checkExponents R = true) {k n : ℕ}
    (hk : k < 10) (hn : n < 4) :
    (∀ c ∈ (R.getD (4 * k + n) ([], [])).1, c < 8) ∧
      expo (eval (gen 2) (R.getD (4 * k + n) ([], [])).1) =
        expo ((pairWord [k] : MulAut (HandleFree 2)) (gen 2 n)) := by
  have h' := fun i (hi : i < 4) => List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 h k
    (List.mem_range.2 hk)) n (List.mem_range.2 hn)) i (List.mem_range.2 hi)
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.decide_eq_true] at h'
  refine ⟨fun c hc => by simpa using List.all_eq_true.1 (h' 0 (by omega)).1 c hc, ?_⟩
  have e : (pairWord [k] : MulAut (HandleFree 2)) (gen 2 n) =
      eval (gen 2) (((withInverseTables levelTablesTwo).getD k (idTable (2 * 2))).getD n []) := by
    rw [show (pairWord [k] : MulAut (HandleFree 2)) = (withInverses levelAutsTwo).getD k 1 from
      mul_one _]
    exact (represents_getD Torelli.tabled_levelAutsTwo.forall₂_withInverses k) n
  rw [e]
  refine expo_eval_eq_of_net fun i hi => ?_
  have := (h' i hi).2
  unfold netExponent
  omega

/-- The conjugate of each `x n` by each of the five twists and their inverses is a word with the
exponents of the action on homology, times an element of `T`. -/
structure Frame (ψ : wordStabilizer 2 →* Q) (x : ℕ → Q) (T : Subgroup Q) : Prop where
  /-- The stabiliser centralises `T`. -/
  commute_T : ∀ τ ∈ T, ∀ γ, Commute τ (ψ γ)
  /-- The four elements centralise `T`. -/
  commute_x : ∀ τ ∈ T, ∀ n < 4, Commute τ (x n)
  /-- The subgroup is abelian. -/
  commute_self : ∀ τ ∈ T, ∀ σ ∈ T, Commute τ σ
  /-- The rules. -/
  rule : ∀ k < 10, ∀ n < 4, ∃ w : List ℕ, ∃ τ ∈ T, (∀ c ∈ w, c < 8) ∧
    expo (eval (gen 2) w) = expo ((pairWord [k] : MulAut (HandleFree 2)) (gen 2 n)) ∧
    ψ (pairWord [k]) * x n * (ψ (pairWord [k]))⁻¹ = eval x w * τ

/-- Congruences modulo central elements multiply. -/
theorem congr_mul {H : Subgroup Q} {A B A' B' : Q} (hB : Commute (A' * B'⁻¹) B)
    (h₁ : A * B⁻¹ ∈ H) (h₂ : A' * B'⁻¹ ∈ H) : A * A' * (B * B')⁻¹ ∈ H := by
  rw [show A * A' * (B * B')⁻¹ = A * ((A' * B'⁻¹) * B⁻¹) by simp [mul_assoc], hB.inv_right.eq,
    ← mul_assoc]
  exact mul_mem h₁ h₂

/-- Congruences modulo central elements invert. -/
theorem congr_inv {H : Subgroup Q} {A B : Q} (hB : Commute (A * B⁻¹) B) (h : A * B⁻¹ ∈ H) :
    A⁻¹ * B ∈ H := by
  have e : A = B * (A * B⁻¹) := by rw [← hB.eq]; simp
  rw [e, mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
  exact inv_mem h

/-- Central factors do not change a commutator. -/
theorem commutator_mul_central {u v a b : Q} (hua : Commute u a) (hub : Commute u b)
    (hva : Commute v a) (hvb : Commute v b) (huv : Commute u v) :
    ⁅u * a, v * b⁆ = ⁅a, b⁆ := by
  rw [commutatorElement_def, commutatorElement_def, hua.eq, hvb.eq, mul_inv_rev, mul_inv_rev]
  calc a * u * (b * v) * (u⁻¹ * a⁻¹) * (v⁻¹ * b⁻¹)
      = a * (u * b) * (v * u⁻¹) * (a⁻¹ * v⁻¹) * b⁻¹ := by simp [mul_assoc]
    _ = a * b * (u * v * u⁻¹ * v⁻¹) * a⁻¹ * b⁻¹ := by
        rw [hub.eq, hva.symm.inv_inv.eq]; simp [mul_assoc]
    _ = a * b * a⁻¹ * b⁻¹ := by rw [huv.eq]; simp

/-- The four elements. -/
abbrev four (x : ℕ → Q) : Set Q := x '' {i | i < 4}

/-- The commutators of the four and `T`. -/
def commutatorSpan (x : ℕ → Q) (T : Subgroup Q) : Subgroup Q :=
  Subgroup.closure (Set.image2 (fun a b => ⁅a, b⁆) (four x) (four x)) ⊔ T

/-- The span of the commutators lies in the group generated by the four and `T`. -/
theorem commutatorSpan_le_closure {x : ℕ → Q} {T : Subgroup Q} :
    commutatorSpan x T ≤ Subgroup.closure (four x ∪ T) :=
  sup_le ((Subgroup.closure_le _).2 (by
    rintro _ ⟨a, ha, b, hb, rfl⟩
    have ha' := Subgroup.subset_closure (k := four x ∪ (T : Set Q)) (Or.inl ha)
    have hb' := Subgroup.subset_closure (k := four x ∪ (T : Set Q)) (Or.inl hb)
    exact mul_mem (mul_mem (mul_mem ha' hb') (inv_mem ha')) (inv_mem hb')))
    fun _ hτ => Subgroup.subset_closure (Or.inr hτ)

namespace Frame

variable {ψ : wordStabilizer 2 →* Q} {x : ℕ → Q} {T : Subgroup Q}

/-- The group generated by the four and `T` is preserved. -/
theorem conj_mem_span (h : Frame ψ x T) (γ : wordStabilizer 2) :
    ∀ a ∈ Subgroup.closure (four x ∪ T), ψ γ * a * (ψ γ)⁻¹ ∈ Subgroup.closure (four x ∪ T) := by
  induction γ using forall_of_places with
  | one => simp
  | mul γ δ hγ hδ =>
    intro a ha
    rw [map_mul, mul_inv_rev, show ψ γ * ψ δ * a * ((ψ δ)⁻¹ * (ψ γ)⁻¹) =
      ψ γ * (ψ δ * a * (ψ δ)⁻¹) * (ψ γ)⁻¹ by simp [mul_assoc]]
    exact hγ _ (hδ a ha)
  | gen k hk =>
    intro a ha
    refine WordTable.conj_mem_closure (fun b hb => ?_) ha
    rcases hb with ⟨n, hn, rfl⟩ | hb
    · obtain ⟨w, τ, hτ, hw, -, e⟩ := h.rule k hk n hn
      rw [e, ← wordHom_eval hw]
      exact mul_mem (Subgroup.closure_mono Set.subset_union_left (wordHom_mem x _))
        (Subgroup.subset_closure (Or.inr hτ))
    · rw [← (h.commute_T b hb _).eq, mul_inv_cancel_right]
      exact Subgroup.subset_closure (Or.inr hb)

variable (h : Frame ψ x T) (hc : ∀ a ∈ four x, ∀ b ∈ four x, ∀ c ∈ four x, Commute ⁅a, b⁆ c)
include h hc

/-- The span of the commutators centralises the four and `T`. -/
theorem commute_commutatorSpan {z : Q} (hz : z ∈ commutatorSpan x T) {a : Q}
    (ha : a ∈ four x ∪ (T : Set Q)) : Commute z a := by
  have h₁ : ∀ u ∈ Set.image2 (fun a b => ⁅a, b⁆) (four x) (four x), Commute u a := by
    rintro _ ⟨b, hb, c, hc', rfl⟩
    rcases ha with ha | ha
    · exact hc b hb c hc' a ha
    · obtain ⟨i, hi, rfl⟩ := hb
      obtain ⟨j, hj, rfl⟩ := hc'
      have ei := (h.commute_x a ha i hi).symm
      have ej := (h.commute_x a ha j hj).symm
      simp only [commutatorElement_def]
      exact ((ei.mul_left ej).mul_left ei.inv_left).mul_left ej.inv_left
  have h₂ : ∀ u ∈ T, Commute u a := by
    intro u hu
    rcases ha with ⟨i, hi, rfl⟩ | ha
    exacts [h.commute_x u hu i hi, h.commute_self u hu a ha]
  refine (show commutatorSpan x T ≤ Subgroup.centralizer {a} from
    sup_le ((Subgroup.closure_le _).2 fun u hu => ?_) fun u hu => ?_) hz a rfl |>.symm
  · exact fun b hb => (Set.mem_singleton_iff.1 hb) ▸ (h₁ u hu).eq.symm
  · exact fun b hb => (Set.mem_singleton_iff.1 hb) ▸ (h₂ u hu).eq.symm

omit h hc in
/-- The commutators of the four lie in their span. -/
theorem commutator_mem_commutatorSpan {a b : Q} (ha : a ∈ four x) (hb : b ∈ four x) :
    ⁅a, b⁆ ∈ commutatorSpan x T :=
  Subgroup.mem_sup_left (Subgroup.subset_closure (Set.mem_image2_of_mem ha hb))

/-- The commutator of two elements of the span is one of the commutators. -/
theorem commutator_span_mem {a b : Q} (ha : a ∈ Subgroup.closure (four x ∪ T))
    (hb : b ∈ Subgroup.closure (four x ∪ T)) : ⁅a, b⁆ ∈ commutatorSpan x T := by
  refine commutator_mem_of_mem_closure (fun z hz c hc' => h.commute_commutatorSpan hc hz hc')
    ?_ ha hb
  have key : ∀ c ∈ four x ∪ (T : Set Q), ∀ τ ∈ T, ⁅c, τ⁆ = 1 := by
    rintro c (⟨i, hi, rfl⟩ | hc') τ hτ
    exacts [commutatorElement_eq_one_iff_commute.2 (h.commute_x τ hτ i hi).symm,
      commutatorElement_eq_one_iff_commute.2 (h.commute_self c hc' τ hτ)]
  intro c hc' d hd
  rcases hd with hd | hd
  · rcases hc' with hc' | hc'
    · exact commutator_mem_commutatorSpan hc' hd
    · rw [← commutatorElement_inv, key d (Or.inl hd) c hc', inv_one]
      exact one_mem _
  · rw [key c hc' d hd]
    exact one_mem _

/-- The span of the commutators is preserved. -/
theorem conj_mem_commutatorSpan (γ : wordStabilizer 2) {z : Q}
    (hz : z ∈ commutatorSpan x T) : ψ γ * z * (ψ γ)⁻¹ ∈ commutatorSpan x T := by
  suffices (commutatorSpan x T).map (MulAut.conj (ψ γ)).toMonoidHom ≤ commutatorSpan x T from
    this ⟨z, hz, rfl⟩
  rw [commutatorSpan, Subgroup.map_sup, MonoidHom.map_closure, sup_le_iff, Subgroup.closure_le]
  refine ⟨?_, ?_⟩
  · rintro _ ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
    simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, conjugate_commutatorElement]
    exact h.commutator_span_mem hc
      (h.conj_mem_span γ a (Subgroup.subset_closure (Or.inl ha)))
      (h.conj_mem_span γ b (Subgroup.subset_closure (Or.inl hb)))
  · rintro _ ⟨τ, hτ, rfl⟩
    simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, ← (h.commute_T τ hτ γ).eq,
      mul_inv_cancel_right]
    exact Subgroup.mem_sup_right hτ

/-- The stabiliser acts on the four as on homology, modulo the span of the commutators. -/
theorem conj_wordHom_mem (γ : wordStabilizer 2) (f : HandleFree 2) :
    ψ γ * wordHom x f * (ψ γ)⁻¹ * (wordHom x ((γ : MulAut (HandleFree 2)) f))⁻¹ ∈
      commutatorSpan x T := by
  have hcm : ∀ {z : Q}, z ∈ commutatorSpan x T → ∀ f, Commute z (wordHom x f) :=
    fun hz f => commute_of_mem_closure (s := four x)
      (fun a ha => h.commute_commutatorSpan hc hz (Or.inl ha)) (wordHom_mem x f)
  induction γ using forall_of_places generalizing f with
  | one => simp
  | mul γ δ hγ hδ =>
    have h₁ := h.conj_mem_commutatorSpan hc γ (hδ f)
    have h₂ := mul_mem h₁ (hγ ((δ : MulAut (HandleFree 2)) f))
    simpa [mul_assoc] using h₂
  | gen k hk =>
    induction f using FreeGroup.induction_on with
    | C1 => simp
    | of y =>
      have hlt : WordTable.index 2 y < 4 := by
        rcases y with i | i <;> simp [WordTable.index] <;> omega
      obtain ⟨w, τ, hτ, hw, he, e⟩ := h.rule k hk _ hlt
      rw [WordTable.gen_index] at he
      have hm := wordHom_div_mem (x := x) (Z := commutatorSpan x T)
        (fun z hz a ha => h.commute_commutatorSpan hc hz (Or.inl ha))
        (fun a ha b hb => commutator_mem_commutatorSpan ha hb) he
      rw [wordHom_eval hw] at hm
      rw [wordHom_of, e]
      have hτf := hcm (Subgroup.mem_sup_right hτ) ((pairWord [k] : MulAut (HandleFree 2))
        (FreeGroup.of y))
      rw [mul_assoc, hτf.inv_right.eq, ← mul_assoc]
      exact mul_mem hm (Subgroup.mem_sup_right hτ)
    | inv_of y ih =>
      simpa [mul_assoc] using congr_inv (hcm ih _) ih
    | mul a b ha hb =>
      simpa [mul_assoc] using congr_mul (hcm hb _) ha hb

/-- An element with trivial action on homology fixes the four modulo the span of the
commutators. -/
theorem conj_commutator_mem {γ : wordStabilizer 2}
    (hγ : homAction 2 (γ : MulAut (HandleFree 2)) = 1) {n : ℕ} (hn : n < 4) :
    ⁅ψ γ, x n⁆ ∈ commutatorSpan x T := by
  have h₁ := h.conj_wordHom_mem hc γ (gen 2 n)
  have he : expo ((γ : MulAut (HandleFree 2)) (gen 2 n)) = expo (gen 2 n) := by
    rw [← homAction_expo, hγ]
    rfl
  have h₂ := mul_mem h₁ (wordHom_div_mem (x := x) (Z := commutatorSpan x T)
    (fun z hz a ha => h.commute_commutatorSpan hc hz (Or.inl ha))
    (fun a ha b hb => commutator_mem_commutatorSpan ha hb) he)
  rw [wordHom_gen hn] at h₂
  simpa [commutatorElement_def, mul_assoc] using h₂

/-- An element with trivial action on homology centralises the span of the commutators. -/
theorem commute_of_homAction_eq_one {γ : wordStabilizer 2}
    (hγ : homAction 2 (γ : MulAut (HandleFree 2)) = 1) {z : Q}
    (hz : z ∈ commutatorSpan x T) : Commute (ψ γ) z := by
  have hfix : ∀ a ∈ four x, ∀ b ∈ four x, ψ γ * ⁅a, b⁆ * (ψ γ)⁻¹ = ⁅a, b⁆ := by
    rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩
    have hu := h.conj_commutator_mem hc hγ hi
    have hv := h.conj_commutator_mem hc hγ hj
    have hS : ∀ {z : Q}, z ∈ commutatorSpan x T → ∀ l < 4, Commute z (x l) := fun hz l hl =>
      h.commute_commutatorSpan hc hz (Or.inl ⟨l, hl, rfl⟩)
    have huv : Commute ⁅ψ γ, x i⁆ ⁅ψ γ, x j⁆ :=
      commute_of_mem_closure (fun a ha => h.commute_commutatorSpan hc hu ha)
        (commutatorSpan_le_closure hv)
    rw [conjugate_commutatorElement,
      show ψ γ * x i * (ψ γ)⁻¹ = ⁅ψ γ, x i⁆ * x i by simp [commutatorElement_def],
      show ψ γ * x j * (ψ γ)⁻¹ = ⁅ψ γ, x j⁆ * x j by simp [commutatorElement_def]]
    exact commutator_mul_central (hS hu i hi) (hS hu j hj) (hS hv i hi) (hS hv j hj) huv
  have hle : commutatorSpan x T ≤ Subgroup.centralizer {ψ γ} :=
    sup_le ((Subgroup.closure_le _).2 (by
      rintro _ ⟨a, ha, b, hb, rfl⟩ c hc'
      rw [Set.mem_singleton_iff.1 hc']
      exact mul_inv_eq_iff_eq_mul.1 (hfix a ha b hb)))
      fun τ hτ c hc' => (Set.mem_singleton_iff.1 hc') ▸ (h.commute_T τ hτ γ).eq.symm
  exact hle hz _ rfl

end Frame

end StableMappingClass.Kernel
