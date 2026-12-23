import Canon.Lemmas.CategoryTheory.StandardSimples
import Canon.Lemmas.ShortProofs.HigherFusion.TwoVertex.Lines
import Canon.Lemmas.SemisimpleAbelian.Fusion
import Mathlib.Logic.Encodable.Basic
import Mathlib.Logic.Equiv.List

/-!
# The categories of words are finite semisimple

A finite family of words is summed by one atom with all their lines.  Up to the flip a line has a
source, a target, a flux and a parity, and a sign when both ends have no bits; these finitely
many keys give simple words, and when two is invertible every word is a direct sum of them.

## Main results

* `ShortProofs.HigherFusion.TwoVertex.isStandardFamily_simpleArrow`: the standard family.
* `ShortProofs.HigherFusion.TwoVertex.isSemisimpleCategory`: semisimplicity.
-/

universe u

open CategoryTheory Limits

namespace ShortProofs.HigherFusion.TwoVertex

variable {k : Type u} [Field k] {i j : Fin 2} {x y : Obj k i j}

/-- The lines of a word, each with its state. -/
def lineSet (V : Arrow x y) : Finset (Σ _ : State, List ℕ) :=
  (states x.bits).sigma fun z => basis V.word z

omit [Field k] in
theorem mem_lineSet {V : Arrow x y} {t : Σ _ : State, List ℕ} :
    t ∈ lineSet V ↔ t.1 ∈ states x.bits ∧ t.2 ∈ basis V.word t.1 :=
  Finset.mem_sigma

omit [Field k] in
theorem mem_states_shift {n : ℕ} {z : State} (c : ZMod 2) (hz : z ∈ states n) :
    shift c z ∈ states n := by
  rw [mem_states] at *; rw [length_shift, hz]

section Sum

variable {r : ℕ} (F : Fin r → Arrow x y)

/-- The lines of a finite family of words. -/
@[reducible]
def sumLines : Lines x.bits y.bits where
  T := Σ J : Fin r, {t // t ∈ lineSet (F J)}
  start t := t.2.1.1
  stop t := endState (F t.1).word t.2.1.1 t.2.1.2
  flux t := flux (F t.1).word t.2.1.2
  parity t := parity (F t.1).word t.2.1.2
  sign t := sign (F t.1).word t.2.1.2
  flip t := ⟨t.1, ⟨⟨shift 1 t.2.1.1, flip (F t.1).word t.2.1.2⟩, mem_lineSet.2
    ⟨mem_states_shift 1 (mem_lineSet.1 t.2.2).1, flip_mem (mem_lineSet.1 t.2.2).2⟩⟩⟩
  length_start t := mem_states.1 (mem_lineSet.1 t.2.2).1
  length_stop t := length_endState (F t.1).typed (mem_states.1 (mem_lineSet.1 t.2.2).1)
    (mem_lineSet.1 t.2.2).2
  flip_flip := by
    rintro ⟨J, ⟨z, a⟩, h⟩
    simp [CharTwo.add_self_eq_zero, flip_flip (mem_lineSet.1 h).2]
  start_flip _ := rfl
  stop_flip t := endState_flip (mem_lineSet.1 t.2.2).2
  flux_flip t := flux_flip (mem_lineSet.1 t.2.2).2
  parity_flip t := parity_flip (mem_lineSet.1 t.2.2).2
  sign_flip t := sign_flip (mem_lineSet.1 t.2.2).2

omit [Field k] in
theorem sumLines_respects : (sumLines F).Respects i j := fun t =>
  (F t.1).respects _ (mem_lineSet.1 t.2.2).1 _ (mem_lineSet.1 t.2.2).2

/-- The sum of a finite family of words. -/
noncomputable def sumArrow : Arrow x y := (sumLines F).arrow (sumLines_respects F)

/-- The line of the sum at a line of a member. -/
noncomputable def sumLine (J : Fin r) (z : State) (a : List ℕ) : List ℕ :=
  if h : ⟨z, a⟩ ∈ lineSet (F J) then [(sumLines F).code ⟨J, ⟨⟨z, a⟩, h⟩⟩] else []

omit [Field k] in
theorem sumLine_eq {J : Fin r} {z : State} {a : List ℕ} (h : ⟨z, a⟩ ∈ lineSet (F J)) :
    sumLine F J z a = [(sumLines F).code ⟨J, ⟨⟨z, a⟩, h⟩⟩] :=
  dif_pos h

omit [Field k] in
theorem sumLine_injective {J J' : Fin r} {z : State} {a a' : List ℕ}
    (h : ⟨z, a⟩ ∈ lineSet (F J)) (h' : ⟨z, a'⟩ ∈ lineSet (F J'))
    (e : sumLine F J z a = sumLine F J' z a') : J = J' ∧ a = a' := by
  rw [sumLine_eq F h, sumLine_eq F h'] at e
  have e' := (sumLines F).code_injective (List.cons.inj e).1
  obtain ⟨rfl, e''⟩ := Sigma.mk.inj_iff.1 e'
  exact ⟨rfl, (Sigma.mk.inj_iff.1 (Subtype.ext_iff.1 (eq_of_heq e''))).2.eq⟩

/-- The inclusion of a member in the sum. -/
noncomputable def sumι (J : Fin r) : F J ⟶ sumArrow F :=
  monomial (sumLine F J) (fun _ _ => 1)
    (fun z hz a ha => by
      have h : (⟨z, a⟩ : Σ _ : State, List ℕ) ∈ lineSet (F J) := mem_lineSet.2 ⟨hz, ha⟩
      rw [sumLine_eq F h]
      refine ⟨hz, ha, (sumLines F).code_mem_basis ⟨J, ⟨⟨z, a⟩, h⟩⟩, ?_, ?_, ?_⟩
      · exact ((sumLines F).endState_atom (mem_states.1 hz) ⟨J, ⟨⟨z, a⟩, h⟩⟩).symm
      · exact ((sumLines F).flux_atom ⟨J, ⟨⟨z, a⟩, h⟩⟩).symm
      · exact ((sumLines F).parity_atom ⟨J, ⟨⟨z, a⟩, h⟩⟩).symm)
    (fun z hz a ha => by
      have h : (⟨z, a⟩ : Σ _ : State, List ℕ) ∈ lineSet (F J) := mem_lineSet.2 ⟨hz, ha⟩
      have h' : (⟨shift 1 z, flip (F J).word a⟩ : Σ _ : State, List ℕ) ∈ lineSet (F J) :=
        mem_lineSet.2 ⟨mem_states_shift 1 hz, flip_mem ha⟩
      rw [sumLine_eq F h, sumLine_eq F h']
      exact ((sumLines F).flip_atom ⟨J, ⟨⟨z, a⟩, h⟩⟩).symm)
    fun z hz a ha => by
      have h : (⟨z, a⟩ : Σ _ : State, List ℕ) ∈ lineSet (F J) := mem_lineSet.2 ⟨hz, ha⟩
      rw [sumLine_eq F h, show sign (sumArrow F).word [(sumLines F).code ⟨J, ⟨⟨z, a⟩, h⟩⟩] =
        sign (F J).word a from (sumLines F).sign_atom _, CharTwo.add_self_eq_zero, unitSign_zero,
        mul_one]

theorem toFun_sumι (J : Fin r) (z : State) (a p : List ℕ) :
    Mat.toFun (sumι (k := k) F J) z a p =
      if z ∈ states x.bits ∧ a ∈ basis (F J).word z ∧ sumLine F J z a = p then 1 else 0 :=
  rfl

theorem sumι_comp_transpose (J J' : Fin r) :
    sumι F J ≫ transpose (sumι (k := k) F J') =
      if h : J = J' then eqToHom (congrArg F h) else 0 := by
  refine hom_ext' fun z a b h => ?_
  refine (monomial_comp (he := _) (hflip := _) (hc := _) _ z a b).trans ?_
  rw [if_pos ⟨h.1, h.2.1⟩, one_mul, toFun_transpose, toFun_sumι]
  have ha : (⟨z, a⟩ : Σ _ : State, List ℕ) ∈ lineSet (F J) := mem_lineSet.2 ⟨h.1, h.2.1⟩
  have hb : (⟨z, b⟩ : Σ _ : State, List ℕ) ∈ lineSet (F J') := mem_lineSet.2 ⟨h.1, h.2.2.1⟩
  by_cases hJ : J = J'
  · subst hJ
    rw [dif_pos rfl, eqToHom_refl, toFun_id]
    refine if_congr ?_ rfl rfl
    refine ⟨fun e => ⟨h.1, h.2.1, ?_⟩, fun e => ⟨h.1, h.2.2.1, by rw [e.2.2]⟩⟩
    exact (sumLine_injective F hb ha e.2.2).2.symm
  · rw [dif_neg hJ, toFun_zero, if_neg]
    exact fun e => hJ (sumLine_injective F hb ha e.2.2).1.symm

theorem sum_transpose_comp_sumι :
    ∑ J, transpose (sumι (k := k) F J) ≫ sumι F J = 𝟙 (sumArrow F) := by
  refine hom_ext' fun z p q h => ?_
  obtain ⟨⟨J₀, ⟨⟨z', a₀⟩, ht⟩⟩, hz', rfl⟩ :=
    ((sumLines F).mem_basis_atom (mem_states.1 h.1)).1 h.2.1
  change z' = z at hz'
  subst hz'
  have ha₀ := (mem_lineSet.1 ht).2
  rw [toFun_sum, toFun_id, Finset.sum_eq_single J₀]
  · rw [toFun_comp, Finset.sum_eq_single a₀]
    · rw [toFun_transpose, toFun_sumι, toFun_sumι, if_pos ⟨h.1, ha₀, sumLine_eq F ht⟩, one_mul]
      refine if_congr ?_ rfl rfl
      rw [← sumLine_eq F ht]
      exact ⟨fun e => ⟨h.1, by rw [sumLine_eq F ht]; exact h.2.1, e.2.2⟩,
        fun e => ⟨h.1, ha₀, e.2.2⟩⟩
    · intro a ha hne
      rw [toFun_transpose, toFun_sumι, if_neg, zero_mul]
      rw [← sumLine_eq F ht]
      exact fun e => hne (sumLine_injective F (mem_lineSet.2 ⟨h.1, ha⟩) ht e.2.2).2
    · exact fun hn => absurd ha₀ hn
  · intro J _ hJ
    rw [toFun_comp]
    refine Finset.sum_eq_zero fun a ha => ?_
    rw [toFun_transpose, toFun_sumι, if_neg, zero_mul]
    rw [← sumLine_eq F ht]
    exact fun e => hJ (sumLine_injective F (mem_lineSet.2 ⟨h.1, ha⟩) ht e.2.2).1
  · exact fun hn => absurd (Finset.mem_univ J₀) hn

end Sum

instance hasFiniteBiproducts : HasFiniteBiproducts (Arrow x y) :=
  ⟨fun _ => ⟨fun F => ⟨⟨⟨{ pt := sumArrow F
                           π := fun J => transpose (sumι F J)
                           ι := sumι F
                           ι_π := fun J J' => by convert sumι_comp_transpose F J J' },
    isBilimitOfTotal _ (sum_transpose_comp_sumι F)⟩⟩⟩⟩⟩

/-- The keys of simple words: a source, a target, a flux, a parity and a sign, with the first
bit zero, and the sign zero unless both ends have no bits. -/
def keys (x y : Obj k i j) : Finset (State × State × ZMod 2 × ZMod 2 × ZMod 2) :=
  (states x.bits ×ˢ states y.bits ×ˢ Finset.univ).filter fun q =>
    q.2.1.take i.val = q.1.take i.val ∧
      q.2.1.drop (y.bits - j.val) = shift q.2.2.1 (q.1.drop (x.bits - j.val)) ∧
      (q.1 ++ q.2.1).headD 0 = 0 ∧ (x.bits + y.bits ≠ 0 → q.2.2.2.2 = 0)

/-- The type of keys. -/
abbrev Key (x y : Obj k i j) : Type := {q // q ∈ keys x y}

namespace Key

variable (q : Key x y)

omit [Field k] in
theorem mem :
    q.1.1.length = x.bits ∧ q.1.2.1.length = y.bits ∧ q.1.2.1.take i.val = q.1.1.take i.val ∧
      q.1.2.1.drop (y.bits - j.val) = shift q.1.2.2.1 (q.1.1.drop (x.bits - j.val)) ∧
      (q.1.1 ++ q.1.2.1).headD 0 = 0 ∧ (x.bits + y.bits ≠ 0 → q.1.2.2.2.2 = 0) := by
  obtain ⟨h₁, h₂⟩ := Finset.mem_filter.1 q.2
  exact ⟨mem_states.1 (Finset.mem_product.1 h₁).1,
    mem_states.1 (Finset.mem_product.1 (Finset.mem_product.1 h₁).2).1, h₂⟩

end Key

theorem headD_shift {c : ZMod 2} {z : State} (h : z ≠ []) :
    (shift c z).headD 0 = z.headD 0 + c := by
  cases z with
  | nil => exact absurd rfl h
  | cons b z => rfl

/-- The lines of a simple word: the orbit of its key. -/
@[reducible]
def keyLines (q : Key x y) : Lines x.bits y.bits where
  T := {c : ZMod 2 // c = 0 ∨ x.bits + y.bits ≠ 0}
  start c := shift c.1 q.1.1
  stop c := shift c.1 q.1.2.1
  flux _ := q.1.2.2.1
  parity _ := q.1.2.2.2.1
  sign _ := q.1.2.2.2.2
  flip c := if h : x.bits + y.bits ≠ 0 then ⟨c.1 + 1, Or.inr h⟩ else c
  length_start c := by rw [length_shift]; exact q.mem.1
  length_stop c := by rw [length_shift]; exact q.mem.2.1
  flip_flip c := by
    by_cases h : x.bits + y.bits ≠ 0
    · rw [dif_pos h, dif_pos h]
      exact Subtype.ext (by simp [add_assoc, CharTwo.add_self_eq_zero])
    · rw [dif_neg h, dif_neg h]
  start_flip c := by
    by_cases h : x.bits + y.bits ≠ 0
    · rw [dif_pos h, shift_shift]
    · have : q.1.1 = [] := List.eq_nil_of_length_eq_zero (by have := q.mem.1; omega)
      simp [this]
  stop_flip c := by
    by_cases h : x.bits + y.bits ≠ 0
    · rw [dif_pos h, shift_shift]
    · have : q.1.2.1 = [] := List.eq_nil_of_length_eq_zero (by have := q.mem.2.1; omega)
      simp [this]
  flux_flip _ := rfl
  parity_flip _ := rfl
  sign_flip _ := rfl

omit [Field k] in
theorem keyLines_flip_of_ne (h : x.bits + y.bits ≠ 0) (q : Key x y) (c) :
    (keyLines q).flip c = ⟨c.1 + 1, Or.inr h⟩ :=
  dif_pos h

omit [Field k] in
theorem keyLines_flip_of_eq (h : x.bits + y.bits = 0) (q : Key x y) (c) :
    (keyLines q).flip c = c :=
  dif_neg (not_not.2 h)

omit [Field k] in
theorem keyLines_respects (q : Key x y) : (keyLines q).Respects i j := fun c => by
  obtain ⟨-, -, h₁, h₂, -⟩ := q.mem
  refine ⟨?_, ?_⟩ <;> simp only
  · rw [← shift_take, ← shift_take, h₁]
  · rw [← shift_drop, ← shift_drop, h₂, shift_shift, shift_shift, add_comm]

/-- The simple word of a key. -/
noncomputable def simpleArrow (q : Key x y) : Arrow x y :=
  (keyLines q).arrow (keyLines_respects q)

/-- The line at the source of the key. -/
noncomputable def gen (q : Key x y) : List ℕ := [(keyLines q).code ⟨0, Or.inl rfl⟩]

variable {q : Key x y} {V : Arrow x y}

omit [Field k] in
theorem gen_mem (q : Key x y) : gen q ∈ basis (simpleArrow q).word q.1.1 := by
  have h : gen q ∈ basis (simpleArrow q).word (shift 0 q.1.1) :=
    (keyLines q).code_mem_basis ⟨0, Or.inl rfl⟩
  rwa [shift_zero] at h

omit [Field k] in
theorem eq_gen_or_flip_gen {s : State} {p : List ℕ} (hs : s ∈ states x.bits)
    (hp : p ∈ basis (simpleArrow q).word s) :
    (s = q.1.1 ∧ p = gen q) ∨
      (x.bits + y.bits ≠ 0 ∧ s = shift 1 q.1.1 ∧ p = flip (simpleArrow q).word (gen q)) := by
  obtain ⟨⟨c, hc⟩, rfl, rfl⟩ := ((keyLines q).mem_basis_atom (mem_states.1 hs)).1 hp
  rcases eq_zero_or_one c with rfl | rfl
  · exact Or.inl ⟨shift_zero _, rfl⟩
  · have hD := hc.resolve_left one_ne_zero
    refine Or.inr ⟨hD, rfl, ?_⟩
    rw [gen, show (simpleArrow q).word = [(keyLines q).atom] from rfl, (keyLines q).flip_atom]
    congr 2
    rw [keyLines_flip_of_ne hD]
    exact Subtype.ext (zero_add 1).symm

omit [Field k] in
theorem endState_gen (q : Key x y) :
    endState (simpleArrow q).word q.1.1 (gen q) = q.1.2.1 ∧
      flux (simpleArrow q).word (gen q) = q.1.2.2.1 ∧
      parity (simpleArrow q).word (gen q) = q.1.2.2.2.1 ∧
      sign (simpleArrow q).word (gen q) = q.1.2.2.2.2 := by
  refine ⟨?_, (keyLines q).flux_atom _, (keyLines q).parity_atom _, (keyLines q).sign_atom _⟩
  exact ((keyLines q).endState_atom q.mem.1 _).trans (shift_zero _)

/-- A 2-morphism out of a simple word is determined by its entries at the source of the key. -/
theorem hom_ext_gen {f g : simpleArrow q ⟶ V}
    (h : ∀ b, Mat.toFun f q.1.1 (gen q) b = Mat.toFun g q.1.1 (gen q) b) : f = g := by
  refine hom_ext' fun s p b hc => ?_
  rcases eq_gen_or_flip_gen hc.1 hc.2.1 with ⟨rfl, rfl⟩ | ⟨-, rfl, rfl⟩
  · exact h b
  · have hb := hc.2.2.1
    have hfb : flip V.word b ∈ basis V.word q.1.1 := by
      simpa [CharTwo.add_self_eq_zero] using flip_mem hb
    have hc' := Mat.compatible_flip hc
    rw [shift_shift, CharTwo.add_self_eq_zero, shift_zero, flip_flip (gen_mem q)] at hc'
    rw [← flip_flip hb, f.equivariant _ _ _ hc', g.equivariant _ _ _ hc', h]

omit [Field k] in
/-- Between simple words the lines at the sources of the keys correspond. -/
theorem eq_gen_of_compatible {q' : Key x y} {b : List ℕ}
    (hc : Compatible (simpleArrow q).word (simpleArrow q').word x.bits q.1.1 (gen q) b) :
    b = gen q' ∧ q.1.1 = q'.1.1 ∧ q.1.2.1 = q'.1.2.1 ∧ q.1.2.2.1 = q'.1.2.2.1 ∧
      q.1.2.2.2.1 = q'.1.2.2.2.1 := by
  obtain ⟨he₁, hf₁, hp₁, -⟩ := endState_gen q
  obtain ⟨he₂, hf₂, hp₂, -⟩ := endState_gen q'
  obtain ⟨hs, -, hb, he, hf, hp⟩ := hc
  rcases eq_gen_or_flip_gen hs hb with ⟨hz, rfl⟩ | ⟨hD, hz, rfl⟩
  · rw [he₁, hz, he₂] at he
    rw [hf₁, hf₂] at hf
    rw [hp₁, hp₂] at hp
    exact ⟨rfl, hz, he, hf, hp⟩
  · exfalso
    rw [he₁, hz, endState_flip (gen_mem q'), he₂] at he
    have h₁ := q.mem.2.2.2.2.1
    have hne : q'.1.1 ++ q'.1.2.1 ≠ [] := fun h0 => hD (by
      rw [← q'.mem.1, ← q'.mem.2.1, ← List.length_append, h0, List.length_nil])
    rw [hz, he, ← shift_append, headD_shift hne, q'.mem.2.2.2.2.1, zero_add] at h₁
    exact one_ne_zero h₁

theorem exists_eq_smul_id (φ : simpleArrow q ⟶ simpleArrow q) :
    ∃ c : k, φ = c • 𝟙 (simpleArrow q) := by
  refine ⟨Mat.toFun φ q.1.1 (gen q) (gen q), hom_ext_gen fun b => ?_⟩
  rw [toFun_smul, toFun_id]
  by_cases hb : b = gen q
  · subst hb
    rw [if_pos ⟨mem_states.2 q.mem.1, gen_mem q, rfl⟩, mul_one]
  · rw [if_neg (fun h => hb h.2.2.symm), mul_zero]
    exact Mat.eq_zero φ fun hc => hb (eq_gen_of_compatible hc).1

theorem eq_zero_of_ne (h2 : (2 : k) ≠ 0) {q' : Key x y} (hne : q ≠ q')
    (φ : simpleArrow q ⟶ simpleArrow q') : φ = 0 := by
  refine hom_ext_gen fun b => ?_
  rw [toFun_zero]
  by_contra hb
  have hc := φ.supp _ _ _ hb
  obtain ⟨rfl, h₁, h₂, h₃, h₄⟩ := eq_gen_of_compatible hc
  have h₅ : q.1.2.2.2.2 ≠ q'.1.2.2.2.2 := fun h₅ => hne (Subtype.ext
    (Prod.ext h₁ (Prod.ext h₂ (Prod.ext h₃ (Prod.ext h₄ h₅)))))
  have hD : x.bits + y.bits = 0 := not_not.1 fun hD =>
    h₅ ((q.mem.2.2.2.2.2 hD).trans (q'.mem.2.2.2.2.2 hD).symm)
  have hfix : ∀ r : Key x y, flip (simpleArrow r).word (gen r) = gen r := fun r => by
    rw [gen, show (simpleArrow r).word = [(keyLines r).atom] from rfl, (keyLines r).flip_atom]
    congr 2
    exact keyLines_flip_of_eq hD r _
  have he := φ.equivariant _ _ _ hc
  rw [hfix, hfix, List.eq_nil_of_length_eq_zero (show q.1.1.length = 0 by
      have := q.mem.1; omega), shift_nil] at he
  rw [List.eq_nil_of_length_eq_zero (show q.1.1.length = 0 by have := q.mem.1; omega)] at hb
  rw [(endState_gen q).2.2.2, (endState_gen q').2.2.2] at he
  have hs : q.1.2.2.2.2 + q'.1.2.2.2.2 = 1 := by
    revert h₅; generalize q.1.2.2.2.2 = u; generalize q'.1.2.2.2.2 = v; revert u v; decide
  rw [hs, unitSign, if_neg one_ne_zero, neg_one_mul, eq_neg_iff_add_eq_zero, ← two_mul,
    mul_eq_zero] at he
  exact hb (he.resolve_left h2)

/-- The entries at the source of the key of the 2-morphism of a line. -/
theorem toFun_entry_gen {a b : List ℕ}
    (h : Compatible (simpleArrow q).word V.word x.bits q.1.1 (gen q) a) :
    Mat.toFun (entry (k := k) h) q.1.1 (gen q) b =
      (if b = a then 1 else 0) +
        if x.bits + y.bits = 0 ∧ b = flip V.word a then
          unitSign k (q.1.2.2.2.2 + sign V.word a) else 0 := by
  rw [toFun_entry, (endState_gen q).2.2.2]
  congr 1
  · exact if_congr (by simp) rfl rfl
  · refine if_congr ⟨fun e => ⟨?_, e.2.2⟩, fun e => ?_⟩ rfl rfl
    · by_contra hD
      obtain ⟨h₁, h₂, -⟩ := e
      rw [gen, show (simpleArrow q).word = [(keyLines q).atom] from rfl,
        (keyLines q).flip_atom] at h₂
      rw [keyLines_flip_of_ne hD] at h₂
      have h₃ := Subtype.ext_iff.1 ((keyLines q).code_injective (List.cons.inj h₂).1)
      exact zero_ne_one (h₃.trans (zero_add 1))
    · refine ⟨?_, ?_, e.2⟩
      · rw [List.eq_nil_of_length_eq_zero (show q.1.1.length = 0 by
          have := q.mem.1; have := e.1; omega), shift_nil]
      · rw [gen, show (simpleArrow q).word = [(keyLines q).atom] from rfl, (keyLines q).flip_atom]
        congr 2
        exact (keyLines_flip_of_eq e.1 q _).symm

variable (V) in
/-- Whether a line with a sign stands for a summand: it is the first of its orbit, and the sign is
zero unless both ends have no bits, and that of the line when it is fixed by the flip. -/
def IsRep (t : (Σ _ : State, List ℕ) × ZMod 2) : Prop :=
  (t.1.1 ++ endState V.word t.1.1 t.1.2).headD 0 = 0 ∧
    if x.bits + y.bits = 0 then
      Encodable.encode t.1.2 ≤ Encodable.encode (flip V.word t.1.2) ∧
        (flip V.word t.1.2 = t.1.2 → t.2 = sign V.word t.1.2)
    else t.2 = 0

instance (V : Arrow x y) : DecidablePred (IsRep V) := fun t => by
  unfold IsRep; infer_instance

/-- The type of summands of a word. -/
abbrev Summand (V : Arrow x y) : Type :=
  {t : (Σ _ : State, List ℕ) × ZMod 2 // t ∈ (lineSet V ×ˢ Finset.univ).filter (IsRep V)}

namespace Summand

variable (t : Summand V)

omit [Field k] in
theorem mem : t.1.1.1 ∈ states x.bits ∧ t.1.1.2 ∈ basis V.word t.1.1.1 ∧ IsRep V t.1 :=
  let h := Finset.mem_filter.1 t.2
  ⟨(mem_lineSet.1 (Finset.mem_product.1 h.1).1).1,
    (mem_lineSet.1 (Finset.mem_product.1 h.1).1).2, h.2⟩

/-- The key of a summand. -/
def key : Key x y :=
  ⟨(t.1.1.1, endState V.word t.1.1.1 t.1.1.2, flux V.word t.1.1.2, parity V.word t.1.1.2, t.1.2),
    Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨t.mem.1, Finset.mem_product.2
      ⟨endState_mem_states V t.mem.1 t.mem.2.1, Finset.mem_univ _⟩⟩,
      (V.respects _ t.mem.1 _ t.mem.2.1).1, (V.respects _ t.mem.1 _ t.mem.2.1).2, t.mem.2.2.1,
      fun hD => by have := t.mem.2.2.2; rwa [if_neg hD] at this⟩⟩

omit [Field k] in
theorem compatible :
    Compatible (simpleArrow t.key).word V.word x.bits t.key.1.1 (gen t.key) t.1.1.2 :=
  ⟨t.mem.1, gen_mem _, t.mem.2.1, (endState_gen t.key).1, (endState_gen t.key).2.1,
    (endState_gen t.key).2.2.1⟩

/-- The inclusion of a summand. -/
noncomputable def inj : simpleArrow t.key ⟶ V := entry t.compatible

/-- The square of the length of the inclusion of a summand. -/
def weight : k :=
  if x.bits + y.bits ≠ 0 then 1 else if flip V.word t.1.1.2 = t.1.1.2 then 2 * 2 else 2

theorem weight_ne_zero (h2 : (2 : k) ≠ 0) : t.weight (k := k) ≠ 0 := by
  unfold weight; split_ifs <;> simp [h2]

/-- The projection to a summand. -/
noncomputable def prj : V ⟶ simpleArrow t.key := (t.weight (k := k))⁻¹ • transpose t.inj

theorem inj_comp_transpose_toFun (t' : Summand V) (hk : t.key = t'.key) :
    ∑ b ∈ basis V.word t.key.1.1, Mat.toFun (t.inj (k := k)) t.key.1.1 (gen t.key) b *
        Mat.toFun t'.inj t'.key.1.1 (gen t'.key) b =
      if t = t' then t.weight else 0 := by
  have hz : t.1.1.1 = t'.1.1.1 := congrArg (fun q => q.1.1) hk
  have hσ : t.1.2 = t'.1.2 := congrArg (fun q => q.1.2.2.2.2) hk
  have hext : t = t' ↔ t.1.1.2 = t'.1.1.2 :=
    ⟨fun h => by rw [h], fun h => Subtype.ext (Prod.ext (Sigma.ext hz (heq_of_eq h)) hσ)⟩
  have ha : t.1.1.2 ∈ basis V.word t.key.1.1 := t.mem.2.1
  simp only [inj, toFun_entry_gen]
  rw [show t.key.1.2.2.2.2 = t.1.2 from rfl, show t'.key.1.2.2.2.2 = t'.1.2 from rfl,
    if_congr hext rfl rfl, weight]
  by_cases hD : x.bits + y.bits = 0
  · have hsh : shift 1 t.key.1.1 = t.key.1.1 := by
      rw [List.eq_nil_of_length_eq_zero (show t.key.1.1.length = 0 by
        have := t.key.mem.1; omega), shift_nil]
    have hfa : flip V.word t.1.1.2 ∈ basis V.word t.key.1.1 := hsh ▸ flip_mem ha
    obtain ⟨-, hr⟩ := t.mem.2.2
    obtain ⟨-, hr'⟩ := t'.mem.2.2
    rw [if_pos hD] at hr hr'
    rw [if_neg (not_not.2 hD)]
    simp only [hD, true_and, add_mul, ite_mul, one_mul, zero_mul, Finset.sum_add_distrib,
      Finset.sum_ite_eq', ha, hfa, if_true]
    by_cases he : t.1.1.2 = t'.1.1.2
    · rw [← he, if_pos rfl, ← hσ]
      by_cases hfix : flip V.word t.1.1.2 = t.1.1.2
      · simp only [hfix, hr.2 hfix, if_true, CharTwo.add_self_eq_zero, unitSign_zero]
        ring
      · simp only [hfix, Ne.symm hfix, if_true, if_false, zero_add, add_zero, unitSign_mul_self]
        ring
    · rw [if_neg he]
      have h₁ : t.1.1.2 ≠ flip V.word t'.1.1.2 := fun e => he (Encodable.encode_injective (by
        have e' : flip V.word t.1.1.2 = t'.1.1.2 := by rw [e, flip_flip t'.mem.2.1]
        have := hr.1; have := hr'.1
        rw [e'] at *; rw [← e] at *; omega))
      have h₂ : flip V.word t.1.1.2 ≠ t'.1.1.2 := fun e => h₁ (by rw [← e, flip_flip ha])
      have h₃ : flip V.word t.1.1.2 ≠ flip V.word t'.1.1.2 := fun e =>
        he ((flip_flip ha).symm.trans ((congrArg _ e).trans (flip_flip t'.mem.2.1)))
      simp [he, h₁, h₂, h₃]
  · simp only [hD, false_and, if_false, add_zero, ne_eq, not_false_eq_true, if_true, ite_mul,
      one_mul, zero_mul, Finset.sum_ite_eq', ha]

theorem inj_comp_prj (h2 : (2 : k) ≠ 0) (t' : Summand V) :
    t.inj ≫ t'.prj (k := k) =
      if h : t = t' then eqToHom (congrArg (fun r => simpleArrow r.key) h) else 0 := by
  by_cases hk : t.key = t'.key
  · refine hom_ext_gen fun b => ?_
    rw [prj, Linear.comp_smul, toFun_smul]
    by_cases hb : b = gen t'.key
    · subst hb
      rw [toFun_comp]
      have hs : t.key.1.1 = t'.key.1.1 := congrArg (fun q => q.1.1) hk
      rw [Finset.sum_congr rfl fun c _ => congrArg _
        (show Mat.toFun (transpose (t'.inj (k := k))) t.key.1.1 c (gen t'.key) =
          Mat.toFun t'.inj t'.key.1.1 (gen t'.key) c by rw [toFun_transpose, hs]),
        inj_comp_transpose_toFun t t' hk]
      by_cases he : t = t'
      · subst he
        rw [if_pos rfl, dif_pos rfl, eqToHom_refl, toFun_id,
          if_pos ⟨mem_states.2 t.key.mem.1, gen_mem _, rfl⟩,
          inv_mul_cancel₀ (t.weight_ne_zero h2)]
      · rw [if_neg he, dif_neg he, mul_zero, toFun_zero]
    · rw [Mat.eq_zero (t.inj ≫ transpose t'.inj) fun hc => hb (eq_gen_of_compatible hc).1,
        mul_zero]
      by_cases he : t = t'
      · subst he
        rw [dif_pos rfl, eqToHom_refl, toFun_id, if_neg fun hc => hb hc.2.2.symm]
      · rw [dif_neg he, toFun_zero]
  · rw [eq_zero_of_ne h2 hk (t.inj ≫ t'.prj), dif_neg fun h => hk (congrArg key h)]

end Summand

/-- A 2-morphism that vanishes on every summand is zero. -/
theorem eq_zero_of_inj_comp (h2 : (2 : k) ≠ 0) {W : Arrow x y} (g : V ⟶ W)
    (h : ∀ t : Summand V, t.inj ≫ g = 0) : g = 0 := by
  have hrep : ∀ z a b, Compatible V.word W.word x.bits z a b →
      (z ++ endState V.word z a).headD 0 = 0 →
      (x.bits + y.bits = 0 → Encodable.encode a ≤ Encodable.encode (flip V.word a)) →
      Mat.toFun g z a b = 0 := by
    intro z a b hc hhead henc
    obtain ⟨hz, ha, -⟩ := hc
    have hmem : ∀ σ, IsRep V (⟨z, a⟩, σ) →
        ((⟨z, a⟩, σ) : (Σ _ : State, List ℕ) × ZMod 2) ∈
          (lineSet V ×ˢ Finset.univ).filter (IsRep V) := fun σ hσ => Finset.mem_filter.2
      ⟨Finset.mem_product.2 ⟨mem_lineSet.2 ⟨hz, ha⟩, Finset.mem_univ _⟩, hσ⟩
    have hcomp : ∀ σ (hσ : IsRep V (⟨z, a⟩, σ)),
        Mat.toFun g z a b + (if x.bits + y.bits = 0 then
          unitSign k (σ + sign V.word a) * Mat.toFun g z (flip V.word a) b else 0) = 0 := by
      intro σ hσ
      have := congrArg (fun f => Mat.toFun f z (gen (Summand.key ⟨_, hmem σ hσ⟩)) b)
        (h ⟨_, hmem σ hσ⟩)
      simp only [toFun_comp, toFun_zero] at this
      change ∑ c ∈ basis V.word z, Mat.toFun (entry (Summand.compatible ⟨_, hmem σ hσ⟩))
        (Summand.key ⟨_, hmem σ hσ⟩).1.1 (gen (Summand.key ⟨_, hmem σ hσ⟩)) c * _ = _ at this
      simp only [toFun_entry_gen] at this
      simp only [add_mul, ite_mul, one_mul, zero_mul, Finset.sum_add_distrib,
        Finset.sum_ite_eq', ha, if_true] at this
      by_cases hD : x.bits + y.bits = 0
      · have hsh : shift 1 z = z := by
          rw [List.eq_nil_of_length_eq_zero (show z.length = 0 by
            have := mem_states.1 hz; omega), shift_nil]
        have hfa : flip V.word a ∈ basis V.word z := hsh ▸ flip_mem ha
        simp only [hD, true_and, Finset.sum_ite_eq', hfa, if_true] at this ⊢
        exact this
      · simp only [hD, false_and, if_false, Finset.sum_const_zero, add_zero] at this ⊢
        exact this
    by_cases hD : x.bits + y.bits = 0
    · have he := henc hD
      by_cases hfix : flip V.word a = a
      · have := hcomp (sign V.word a) ⟨hhead, by rw [if_pos hD]; exact ⟨he, fun _ => rfl⟩⟩
        rw [if_pos hD, hfix, CharTwo.add_self_eq_zero, unitSign_zero, one_mul, ← two_mul,
          mul_eq_zero] at this
        exact this.resolve_left h2
      · have hr : ∀ σ, IsRep V (⟨z, a⟩, σ) := fun σ =>
          ⟨hhead, by rw [if_pos hD]; exact ⟨he, fun hf => absurd hf hfix⟩⟩
        have h₀ := hcomp (sign V.word a) (hr _)
        have h₁ := hcomp (1 + sign V.word a) (hr _)
        rw [if_pos hD, CharTwo.add_self_eq_zero, unitSign_zero, one_mul] at h₀
        rw [if_pos hD, add_assoc, CharTwo.add_self_eq_zero, add_zero,
          show unitSign k 1 = -1 from if_neg one_ne_zero, neg_one_mul] at h₁
        have : (2 : k) * Mat.toFun g z a b = 0 := by linear_combination h₀ + h₁
        exact (mul_eq_zero.1 this).resolve_left h2
    · simpa only [if_neg hD, add_zero] using hcomp 0 ⟨hhead, by rw [if_neg hD]⟩
  refine hom_ext' fun z a b hc => ?_
  rw [toFun_zero]
  have hsl : (z ++ endState V.word z a).length = x.bits + y.bits := by
    rw [List.length_append, mem_states.1 hc.1, length_endState V.typed (mem_states.1 hc.1) hc.2.1]
  have hflip : Mat.toFun g (shift 1 z) (flip V.word a) (flip W.word b) = 0 →
      Mat.toFun g z a b = 0 := fun h0 => by
    have := g.equivariant z a b hc
    rw [h0] at this
    exact (mul_eq_zero.1 this.symm).resolve_left
      (left_ne_zero_of_mul_eq_one (unitSign_mul_self k _))
  by_cases hD : x.bits + y.bits = 0
  · have hnil := List.eq_nil_of_length_eq_zero (hsl.trans hD)
    by_cases he : Encodable.encode a ≤ Encodable.encode (flip V.word a)
    · exact hrep z a b hc (by rw [hnil]; rfl) fun _ => he
    · refine hflip (hrep _ _ _ (Mat.compatible_flip hc) ?_ fun _ => ?_)
      · rw [endState_flip hc.2.1, ← shift_append, hnil]; rfl
      · rw [flip_flip hc.2.1]; omega
  · have hne : z ++ endState V.word z a ≠ [] := fun h0 => hD (by rw [← hsl, h0, List.length_nil])
    rcases eq_zero_or_one ((z ++ endState V.word z a).headD 0) with h0 | h1
    · exact hrep z a b hc h0 fun hD' => absurd hD' hD
    · refine hflip (hrep _ _ _ (Mat.compatible_flip hc) ?_ fun hD' => absurd hD' hD)
      rw [endState_flip hc.2.1, ← shift_append, headD_shift hne, h1, CharTwo.add_self_eq_zero]

theorem sum_prj_comp_inj (h2 : (2 : k) ≠ 0) (V : Arrow x y) :
    ∑ t : Summand V, t.prj (k := k) ≫ t.inj = 𝟙 V := by
  rw [← sub_eq_zero]
  refine eq_zero_of_inj_comp h2 _ fun t => ?_
  rw [Preadditive.comp_sub, Preadditive.comp_sum, Category.comp_id, Finset.sum_eq_single t]
  · rw [← Category.assoc, t.inj_comp_prj h2, dif_pos rfl, eqToHom_refl, Category.id_comp,
      sub_self]
  · intro t' _ hne
    rw [← Category.assoc, t.inj_comp_prj h2, dif_neg hne.symm, zero_comp]
  · exact fun hn => absurd (Finset.mem_univ t) hn

/-- The simple words form a standard family. -/
theorem isStandardFamily_simpleArrow (h2 : (2 : k) ≠ 0) :
    IsStandardFamily k (simpleArrow (x := x) (y := y)) where
  id_ne_zero q h := by
    have := congrArg (fun f => Mat.toFun f q.1.1 (gen q) (gen q)) h
    simp only [toFun_id, toFun_zero] at this
    rw [if_pos ⟨mem_states.2 q.mem.1, gen_mem q, trivial⟩] at this
    exact one_ne_zero this
  exists_eq_smul_id _ φ := exists_eq_smul_id φ
  eq_zero_of_ne h φ := eq_zero_of_ne h2 h φ
  exists_decomposition V :=
    IsStandardFamily.exists_decomposition_of_fintype (fun t : Summand V => t.key)
      (fun t => t.inj) (fun t => t.prj)
      (fun t => by rw [t.inj_comp_prj h2, dif_pos rfl, eqToHom_refl])
      (fun t t' hne => by rw [t.inj_comp_prj h2, dif_neg hne]) (sum_prj_comp_inj h2 V)

/-- Every word is a biproduct of simple words. -/
theorem exists_bicone (h2 : (2 : k) ≠ 0) (V : Arrow x y) :
    ∃ (n : ℕ) (c : Fin n → Key x y) (b : Bicone fun a => simpleArrow (c a)),
      Nonempty b.IsBilimit ∧ Nonempty (V ≅ b.pt) := by
  obtain ⟨n, t, inj, prj, h₁, h₀, h₃⟩ := (isStandardFamily_simpleArrow h2).exists_decomposition V
  refine ⟨n, t, { pt := V, π := prj, ι := inj, ι_π := fun a b => ?_ },
    ⟨isBilimitOfTotal _ h₃⟩, ⟨Iso.refl _⟩⟩
  by_cases hab : a = b
  · subst hab; rw [dif_pos rfl, eqToHom_refl]; exact h₁ a
  · rw [dif_neg hab]; exact h₀ a b hab

/-- The categories of words are semisimple. -/
theorem isSemisimpleCategory (h2 : (2 : k) ≠ 0) : IsSemisimpleCategory (Arrow x y) :=
  have := (isStandardFamily_simpleArrow h2).isPresemisimple (C := Arrow x y)
  have : HasZeroObject (Arrow x y) := hasZeroObject_of_hasFiniteBiproducts _
  have : HasBinaryBiproducts (Arrow x y) := hasBinaryBiproducts_of_finite_biproducts _
  have : IsIdempotentComplete (Arrow x y) := by
    refine SemisimpleAbelian.isIdempotentComplete_of_schur _ (· ∈ Set.range simpleArrow) ?_ ?_
    · rintro S T ⟨q, rfl⟩ ⟨q', rfl⟩ f hf
      exact (SemisimpleAbelian.eq_zero_or_isIso_of_split k simpleArrow
        (fun _ φ => exists_eq_smul_id φ) (fun _ _ h φ => eq_zero_of_ne h2 h φ) q q' f).resolve_left
          hf
    · intro V
      obtain ⟨n, t, inj, prj, -, -, h₃⟩ := (isStandardFamily_simpleArrow h2).exists_decomposition V
      exact ⟨n, _, inj, prj, fun a => ⟨t a, rfl⟩, h₃⟩
  { }

/-- The categories of words have finitely many simple objects. -/
theorem exists_simples (h2 : (2 : k) ≠ 0) :
    ∃ s : Finset (Arrow x y), ∀ T : Arrow x y, Simple T → ∃ S ∈ s, Nonempty (T ≅ S) := by
  classical
  refine ⟨Finset.univ.image simpleArrow, fun T hT => ?_⟩
  obtain ⟨q, hq⟩ := (isStandardFamily_simpleArrow h2).exists_iso_of_simple T
  exact ⟨_, Finset.mem_image.2 ⟨q, Finset.mem_univ _, rfl⟩, hq⟩

end ShortProofs.HigherFusion.TwoVertex
