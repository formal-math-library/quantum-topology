import Canon.WFoam.ArrowFoam
import Canon.Lemmas.WFoam.ArrowValid
import Canon.Lemmas.WFoam.ArrowAugmentation

/-!
# Flows on foam skeleta and the weights of arrow diagrams

A pair of functions `θ` on the ends of the edges of a foam skeleton is a *flow* when, along
every edge, its second component is constant and its first component is constant up to the
sign of the edge (`ArrowFlow.SFlow`), and when the values at the three legs of every vertex
satisfy the law of Kirchhoff (`ArrowFlow.KirL`). The *weight* `ArrowFlow.Vc θ d` of an arrow
diagram `d` is zero unless `d` is valid, has no closed component, the second component of
`θ` vanishes at the caps of `d` (`ArrowFlow.CapL`) and `θ` is a flow on its skeleton; then
it is the product, over the arrow ends of `d`, of the first component of `θ` at a tail and
of the second component at a head, read at the edge that carries the arrow end. The weight
`ArrowFlow.V θ d` is the same, except that it is zero on every diagram with a cap.

The weights, taken class by class (`ArrowFlow.cls`: the numbers of tangle ends, vertices
and caps, and the edges with their signs), cut out subspaces `ArrowFlow.Nc K` and
`ArrowFlow.N K` of the formal combinations of arrow diagrams, the first inside the second
(`ArrowFlow.Nc_le_N`). This file shows that the subspace `ArrowFlow.Nc K` is preserved by
gluing two tangle ends, by disjoint union with a valid diagram on either side and by the
action of wiring diagrams. The auxiliary operations are treated in `ArrowFlowOps`,
`ArrowFlowUnzip` and `ArrowFlowDisc`, and the relations of arrow diagrams in
`ArrowFlowRel`, where the weights `ArrowFlow.V` descend to the space of arrow diagrams: a
diagram with a non-zero weight, such as a single arrow, has a non-zero class.
-/

namespace WFoamB

open Diagram

namespace ArrowFlow

variable {K : Type*} [Field K]

/-! ### The weight of a word -/

/-- The sign of the type of the vertex at an end: `-1` at a leg of a vertex of the second
type, `1` elsewhere. -/
def tau (K : Type*) [Field K] (vs : List Bool) : End → K
  | End.leg v _ => if vs.getD v true then 1 else -1
  | _ => 1

/-- The sign of the type of a vertex squares to `1`. -/
theorem tau_mul_self (vs : List Bool) (e : End) : tau K vs e * tau K vs e = 1 := by
  rcases e with i | ⟨v, l⟩ | c
  · simp [tau]
  · change (if vs.getD v true then (1 : K) else -1) * (if vs.getD v true then (1 : K) else -1) = 1
    split_ifs <;> simp
  · simp [tau]

/-- The sign of the type of the vertex at a tangle end is `1`. -/
@[simp] theorem tau_tangle (vs : List Bool) (i : ℕ) : tau K vs (End.tangle i) = 1 := rfl

/-- The sign of the type of the vertex at a cap is `1`. -/
@[simp] theorem tau_cap (vs : List Bool) (c : ℕ) : tau K vs (End.cap c) = 1 := rfl

/-- At a leg of the vertex `v` the sign is `1` if `v` is of the first type and `-1` otherwise. -/
theorem tau_leg (vs : List Bool) (v : ℕ) (l : Leg) :
    tau K vs (End.leg v l) = if vs.getD v true then 1 else -1 := rfl

/-- The weight of a word of marks for the values `Φ` (of tails) and `Γ` (of heads) at its
beginning: a tail contributes the current value of `Φ`, a head contributes `Γ`, and a wen
changes the sign of `Φ` for the marks after it. -/
def wordWt (Φ Γ : K) : List Mark → K
  | [] => 1
  | (Sum.inl (Sum.inl _)) :: t => Φ * wordWt Φ Γ t
  | (Sum.inl (Sum.inr _)) :: t => Γ * wordWt Φ Γ t
  | (Sum.inr _) :: t => wordWt (-Φ) Γ t

/-- The empty word has weight `1`. -/
@[simp] theorem wordWt_nil (Φ Γ : K) : wordWt Φ Γ [] = 1 := rfl

/-- A tail at the beginning of a word contributes the value `Φ`. -/
@[simp] theorem wordWt_over (Φ Γ : K) (c : ℕ) (t : List Mark) :
    wordWt Φ Γ (Mark.over c :: t) = Φ * wordWt Φ Γ t := rfl

/-- A head at the beginning of a word contributes the value `Γ`. -/
@[simp] theorem wordWt_under (Φ Γ : K) (c : ℕ) (t : List Mark) :
    wordWt Φ Γ (Mark.under c :: t) = Γ * wordWt Φ Γ t := rfl

/-- A wen at the beginning of a word changes the sign of `Φ` for the rest of the word. -/
@[simp] theorem wordWt_wen (Φ Γ : K) (t : List Mark) :
    wordWt Φ Γ (Mark.wen :: t) = wordWt (-Φ) Γ t := rfl

/-- A mark is the tail of an arrow, the head of an arrow, or a wen. -/
theorem mark_cases (m : Mark) :
    (∃ c, m = Mark.over c) ∨ (∃ c, m = Mark.under c) ∨ m = Mark.wen := by
  rcases m with (c | c) | u
  · exact Or.inl ⟨c, rfl⟩
  · exact Or.inr (Or.inl ⟨c, rfl⟩)
  · exact Or.inr (Or.inr rfl)

/-- The empty word has no wen. -/
@[simp] theorem wenCount_nil : wenCount ([] : List Mark) = 0 := rfl

/-- A tail at the beginning of a word does not change its number of wens. -/
@[simp] theorem wenCount_over (c : ℕ) (t : List Mark) :
    wenCount (Mark.over c :: t) = wenCount t := by
  unfold wenCount
  rw [List.count_cons_of_ne]
  intro h; cases h

/-- A head at the beginning of a word does not change its number of wens. -/
@[simp] theorem wenCount_under (c : ℕ) (t : List Mark) :
    wenCount (Mark.under c :: t) = wenCount t := by
  unfold wenCount
  rw [List.count_cons_of_ne]
  intro h; cases h

/-- A wen at the beginning of a word adds one to its number of wens. -/
@[simp] theorem wenCount_wen (t : List Mark) :
    wenCount (Mark.wen :: t) = wenCount t + 1 := by
  unfold wenCount
  rw [List.count_cons_self]

/-- The number of wens of a concatenation is the sum of the numbers of wens. -/
theorem wenCount_append (w₁ w₂ : List Mark) :
    wenCount (w₁ ++ w₂) = wenCount w₁ + wenCount w₂ := by
  unfold wenCount
  rw [List.count_append]

/-- Reversing a word does not change its number of wens. -/
theorem wenCount_reverse (w : List Mark) : wenCount w.reverse = wenCount w := by
  unfold wenCount
  rw [List.count_reverse]

/-- A power of `-1` squares to `1`. -/
theorem neg_one_pow_mul_self (K : Type*) [Field K] (k : ℕ) : (-1 : K) ^ k * (-1) ^ k = 1 := by
  rw [← mul_pow]
  simp

/-- The weight of a concatenation: the second word is weighed with the sign of `Φ` changed once
for every wen of the first. -/
theorem wordWt_append (Φ Γ : K) (w₁ w₂ : List Mark) :
    wordWt Φ Γ (w₁ ++ w₂) = wordWt Φ Γ w₁ * wordWt ((-1) ^ wenCount w₁ * Φ) Γ w₂ := by
  induction w₁ generalizing Φ with
  | nil => simp
  | cons m t ih =>
    rcases mark_cases m with ⟨c, rfl⟩ | ⟨c, rfl⟩ | rfl
    · simp [ih, mul_assoc]
    · simp [ih, mul_assoc]
    · simp only [List.cons_append, wordWt_wen, ih, wenCount_wen, pow_succ]
      congr 2
      ring

/-- The weight of the reversed word, started from the value of `Φ` at the end of the word, is the
weight of the word. -/
theorem wordWt_reverse (Φ Γ : K) (w : List Mark) :
    wordWt ((-1) ^ wenCount w * Φ) Γ w.reverse = wordWt Φ Γ w := by
  induction w generalizing Φ with
  | nil => simp
  | cons m t ih =>
    rw [List.reverse_cons, wordWt_append, wenCount_reverse]
    rcases mark_cases m with ⟨c, rfl⟩ | ⟨c, rfl⟩ | rfl
    · simp only [wenCount_over, ih, wordWt_over, wordWt_nil, mul_one]
      have := neg_one_pow_mul_self K (wenCount t)
      linear_combination (wordWt Φ Γ t * Φ) * this
    · simp only [wenCount_under, ih, wordWt_under, wordWt_nil, mul_one]
      exact mul_comm _ _
    · simp only [wenCount_wen, wordWt_wen, wordWt_nil, mul_one]
      have : (-1 : K) ^ (wenCount t + 1) * Φ = (-1) ^ wenCount t * (-Φ) := by ring
      rw [this, ih]

/-- Changing the signs of both `Φ` and `Γ` multiplies the weight of a word by `-1` for every mark
that is not a wen. -/
theorem wordWt_neg_neg (Φ Γ : K) (w : List Mark) :
    wordWt (-Φ) (-Γ) w = (-1) ^ (w.length - wenCount w) * wordWt Φ Γ w := by
  induction w generalizing Φ with
  | nil => simp
  | cons m t ih =>
    have hle : wenCount t ≤ t.length := List.count_le_length
    rcases mark_cases m with ⟨c, rfl⟩ | ⟨c, rfl⟩ | rfl
    · simp only [wordWt_over, ih, List.length_cons, wenCount_over]
      rw [Nat.succ_sub hle, pow_succ]
      ring
    · simp only [wordWt_under, ih, List.length_cons, wenCount_under]
      rw [Nat.succ_sub hle, pow_succ]
      ring
    · simp only [wordWt_wen, ih, List.length_cons, wenCount_wen, Nat.add_sub_add_right]

/-- Changing the sign of `Φ` multiplies the weight of a word by `-1` for every tail in it. -/
theorem wordWt_neg_left (Φ Γ : K) (w : List Mark) :
    wordWt (-Φ) Γ w = (-1) ^ (w.countP ArrowOp.isTail) * wordWt Φ Γ w := by
  induction w generalizing Φ with
  | nil => simp
  | cons m t ih =>
    rcases mark_cases m with ⟨c, rfl⟩ | ⟨c, rfl⟩ | rfl
    · have : ArrowOp.isTail (Mark.over c) = true := rfl
      simp only [wordWt_over, ih, List.countP_cons_of_pos this, pow_succ]
      ring
    · have : ¬ ArrowOp.isTail (Mark.under c) = true := by simp [ArrowOp.isTail]
      simp only [wordWt_under, ih, List.countP_cons_of_neg this]
      ring
    · have : ¬ ArrowOp.isTail Mark.wen = true := by simp [ArrowOp.isTail]
      simp only [wordWt_wen, ih, List.countP_cons_of_neg this, neg_neg]
      have := neg_one_pow_mul_self K (List.countP ArrowOp.isTail t)
      linear_combination (-(wordWt Φ Γ t)) * this

/-- Renaming the chords does not change the weight of a word. -/
theorem wordWt_map (Φ Γ : K) (f : ℕ → ℕ) (w : List Mark) :
    wordWt Φ Γ (w.map (Mark.map f)) = wordWt Φ Γ w := by
  induction w generalizing Φ with
  | nil => rfl
  | cons m t ih =>
    rcases mark_cases m with ⟨c, rfl⟩ | ⟨c, rfl⟩ | rfl
    · change Φ * _ = Φ * _
      rw [ih]
    · change Γ * _ = Γ * _
      rw [ih]
    · change wordWt (-Φ) Γ _ = wordWt (-Φ) Γ _
      rw [ih]

/-- Renaming the chords does not change the number of wens of a word. -/
theorem wenCount_map (f : ℕ → ℕ) (w : List Mark) : wenCount (w.map (Mark.map f)) = wenCount w := by
  induction w with
  | nil => rfl
  | cons m t ih =>
    rcases mark_cases m with ⟨c, rfl⟩ | ⟨c, rfl⟩ | rfl
    · change wenCount (Mark.over (f c) :: _) = _
      simp [ih]
    · change wenCount (Mark.under (f c) :: _) = _
      simp [ih]
    · change wenCount (Mark.wen :: _) = _
      simp [ih]

/-! ### Flows and weights on a list of strands -/

/-- The sign of a strand: the product of the signs of the vertices at its two ends and of a
factor `-1` for every wen on it. -/
def chi (K : Type*) [Field K] (vs : List Bool) (s : Strand) : K :=
  tau K vs s.1 * (-1) ^ wenCount s.2.1 * tau K vs s.2.2

/-- What a flow sees of a strand: its two ends and its sign. -/
def key (K : Type*) [Field K] (vs : List Bool) (s : Strand) : End × K × End :=
  (s.1, chi K vs s, s.2.2)

/-- A pair of functions on the ends is a flow along the strands of a list: the second
component takes the same value at the two ends of every strand, and the first component
takes the same value up to the sign of the strand. -/
def SFlow (θ : End → K × K) (vs : List Bool) (L : List Strand) : Prop :=
  ∀ s ∈ L, (θ s.2.2).1 = chi K vs s * (θ s.1).1 ∧ (θ s.2.2).2 = (θ s.1).2

/-- The weight of a list of strands. -/
def SWt (θ : End → K × K) (vs : List Bool) (L : List Strand) : K :=
  (L.map fun s => wordWt ((θ s.1).1 * tau K vs s.1) (θ s.1).2 s.2.1).prod

/-- The law of Kirchhoff at the first `n` vertices, for the strands of a list: the signed
sum of the values at the three legs vanishes, the sign being `1` at a leg where a strand
stops and `-1` at the others. -/
def KirL (θ : End → K × K) (n : ℕ) (L : List Strand) : Prop :=
  ∀ v < n, ∑ l : Fin 3,
    (if End.leg v l ∈ L.map (fun s => s.2.2) then (1 : K) else -1) • θ (End.leg v l) = 0

/-- The second component vanishes at the first `n` caps: an arrow head has the value zero
on a capped edge. -/
def CapL (θ : End → K × K) (n : ℕ) : Prop :=
  ∀ c < n, (θ (End.cap c)).2 = 0

/-- The condition at the caps only depends on the values at the caps. -/
theorem capL_congr {θ θ' : End → K × K} {n : ℕ} (h : ∀ c < n, θ (End.cap c) = θ' (End.cap c)) :
    CapL θ n ↔ CapL θ' n := by
  unfold CapL
  refine forall₂_congr fun c hc => ?_
  rw [h c hc]

/-- Without caps the condition at the caps is empty. -/
theorem capL_zero (θ : End → K × K) : CapL θ 0 :=
  fun c hc => absurd hc (Nat.not_lt_zero c)

/-- The condition at the caps of a disjoint union is the condition at the caps of each of the
two diagrams, the caps of the second being renumbered by `ρ`. -/
theorem capL_add (θ : End → K × K) (n m : ℕ) {ρ : End → End}
    (hρ : ∀ c, ρ (End.cap c) = End.cap (c + n)) :
    CapL θ (n + m) ↔ CapL θ n ∧ CapL (θ ∘ ρ) m := by
  unfold CapL
  constructor
  · intro H
    refine ⟨fun c hc => H c (by omega), fun c hc => ?_⟩
    rw [Function.comp_apply, hρ]
    exact H _ (by omega)
  · rintro ⟨H1, H2⟩ c hc
    by_cases hcn : c < n
    · exact H1 c hcn
    · have h := H2 (c - n) (by omega)
      rw [Function.comp_apply, hρ] at h
      have e : c - n + n = c := by omega
      rwa [e] at h

/-- Being a flow along the strands of a list does not depend on the order of the list. -/
theorem SFlow.perm {θ : End → K × K} {vs : List Bool} {L L' : List Strand} (h : L.Perm L') :
    SFlow θ vs L ↔ SFlow θ vs L' :=
  ⟨fun H s hs => H s (h.mem_iff.2 hs), fun H s hs => H s (h.mem_iff.1 hs)⟩

/-- The weight of a list of strands does not depend on the order of the list. -/
theorem SWt.perm (θ : End → K × K) (vs : List Bool) {L L' : List Strand} (h : L.Perm L') :
    SWt θ vs L = SWt θ vs L' :=
  (h.map _).prod_eq

/-- The law of Kirchhoff for the strands of a list does not depend on the order of the list. -/
theorem KirL.perm {θ : End → K × K} {n : ℕ} {L L' : List Strand} (h : L.Perm L') :
    KirL θ n L ↔ KirL θ n L' := by
  have : ∀ e : End, e ∈ L.map (fun s => s.2.2) ↔ e ∈ L'.map (fun s => s.2.2) :=
    fun e => (h.map _).mem_iff
  unfold KirL
  simp only [this]

/-- A flow along `s :: L` is a flow along `L` that satisfies the two conditions at the strand `s`.
-/
theorem sflow_cons {θ : End → K × K} {vs : List Bool} {s : Strand} {L : List Strand} :
    SFlow θ vs (s :: L) ↔
      ((θ s.2.2).1 = chi K vs s * (θ s.1).1 ∧ (θ s.2.2).2 = (θ s.1).2) ∧ SFlow θ vs L := by
  unfold SFlow
  simp only [List.forall_mem_cons]

/-- The weight of `s :: L` is the weight of the word of `s` times the weight of `L`. -/
theorem swt_cons (θ : End → K × K) (vs : List Bool) (s : Strand) (L : List Strand) :
    SWt θ vs (s :: L) = wordWt ((θ s.1).1 * tau K vs s.1) (θ s.1).2 s.2.1 * SWt θ vs L := by
  unfold SWt
  rw [List.map_cons, List.prod_cons]

/-- The value of a flow and of the weights depends only on the values at the ends of the
strands. -/
theorem sflow_congr {θ θ' : End → K × K} {vs : List Bool} {L : List Strand}
    (h : ∀ s ∈ L, θ s.1 = θ' s.1 ∧ θ s.2.2 = θ' s.2.2) : SFlow θ vs L ↔ SFlow θ' vs L := by
  unfold SFlow
  refine forall₂_congr fun s hs => ?_
  rw [(h s hs).1, (h s hs).2]

/-- The weight of a list of strands only depends on the values of `θ` at the starts of the
strands. -/
theorem swt_congr {θ θ' : End → K × K} {vs : List Bool} {L : List Strand}
    (h : ∀ s ∈ L, θ s.1 = θ' s.1) : SWt θ vs L = SWt θ' vs L := by
  unfold SWt
  congr 1
  refine List.map_congr_left fun s hs => ?_
  rw [h s hs]

/-! ### The weight of a diagram and the subspace it defines -/

/-- The type of the classes of diagrams. -/
abbrev Cls (K : Type*) [Field K] : Type _ := ℕ × ℕ × ℕ × Multiset (End × K × End)

/-- The class of a diagram: the numbers of its tangle ends, of its vertices and of its caps,
and its strands as seen by flows. -/
def cls (K : Type*) [Field K] (d : Diagram Unit) : Cls K :=
  (d.ends, d.vertices.length, d.caps, ((d.strands.map (key K d.vertices) : List _) : Multiset _))

open Classical in
/-- The weight of an arrow diagram for a pair of functions `θ` on the ends, caps allowed:
zero unless the diagram is valid, has no closed component, the second component of `θ`
vanishes at its caps and `θ` is a flow on its skeleton, the caps being ends like the
others; then the product of the weights of its strands. -/
noncomputable def Vc (θ : End → K × K) (d : Diagram Unit) : K :=
  if d.Valid ∧ CapL θ d.caps ∧ d.loops = [] ∧ KirL θ d.vertices.length d.strands ∧
      SFlow θ d.vertices d.strands then SWt θ d.vertices d.strands else 0

/-- A diagram that is not valid has weight zero. -/
theorem Vc_of_not_valid (θ : End → K × K) {d : Diagram Unit} (h : ¬ d.Valid) : Vc θ d = 0 := by
  unfold Vc
  rw [if_neg]
  exact fun H => h H.1

/-- A diagram has weight zero for a pair of functions whose second component does not vanish
at one of its caps. -/
theorem Vc_of_not_capL {θ : End → K × K} {d : Diagram Unit} (h : ¬ CapL θ d.caps) :
    Vc θ d = 0 := by
  unfold Vc
  rw [if_neg]
  exact fun H => h H.2.1

/-- A diagram with a closed component has weight zero. -/
theorem Vc_of_loops (θ : End → K × K) {d : Diagram Unit} (h : d.loops ≠ []) : Vc θ d = 0 := by
  unfold Vc
  rw [if_neg]
  exact fun H => h H.2.2.1

open Classical in
/-- The weight, restricted to a class of diagrams, as a linear form. -/
noncomputable def fnc (θ : End → K × K) (C : Cls K) :
    (Diagram Unit →₀ K) →ₗ[K] K :=
  Finsupp.linearCombination K fun d => if cls K d = C then Vc θ d else 0

open Classical in
/-- The linear form of a class on a multiple of a diagram: the multiple of its weight if the
diagram is in the class, and zero otherwise. -/
theorem fnc_single (θ : End → K × K) (C : Cls K) (d : Diagram Unit)
    (c : K) : fnc θ C (Finsupp.single d c) = c * (if cls K d = C then Vc θ d else 0) := by
  unfold fnc
  rw [Finsupp.linearCombination_single, smul_eq_mul]

open Classical in
/-- The linear form of a class on a formal sum of diagrams with integer coefficients. -/
theorem fnc_formalSum (θ : End → K × K) (C : Cls K)
    (ts : List (ℤ × Diagram Unit)) :
    fnc θ C (ArrowRel.formalSum K ts) =
      (ts.map fun t => (t.1 : K) * (if cls K t.2 = C then Vc θ t.2 else 0)).sum := by
  unfold ArrowRel.formalSum
  induction ts with
  | nil => simp
  | cons t ts ih =>
    rw [List.map_cons, List.sum_cons, map_add, ih, fnc_single, List.map_cons, List.sum_cons]

/-- The combinations of arrow diagrams whose part in every class has weight zero for every
pair of functions on the ends. -/
noncomputable def Nc (K : Type*) [Field K] : Submodule K (Diagram Unit →₀ K) :=
  ⨅ θ : End → K × K, ⨅ C : Cls K, LinearMap.ker (fnc θ C)

/-- A combination of diagrams is in `Nc` if and only if every linear form of a class vanishes
on it. -/
theorem mem_Nc {x : Diagram Unit →₀ K} : x ∈ Nc K ↔ ∀ θ C, fnc θ C x = 0 := by
  unfold Nc
  simp only [Submodule.mem_iInf, LinearMap.mem_ker]

/-! ### The weights that vanish on the diagrams with caps -/

open Classical in
/-- The weight of an arrow diagram for a pair of functions `θ` on the ends: zero unless the
diagram is valid, has no cap and no closed component and `θ` is a flow on its skeleton; then
the product of the weights of its strands. -/
noncomputable def V (θ : End → K × K) (d : Diagram Unit) : K :=
  if d.Valid ∧ d.caps = 0 ∧ d.loops = [] ∧ KirL θ d.vertices.length d.strands ∧
      SFlow θ d.vertices d.strands then SWt θ d.vertices d.strands else 0

/-- A diagram with a cap has weight zero. -/
theorem V_of_caps (θ : End → K × K) {d : Diagram Unit} (h : d.caps ≠ 0) : V θ d = 0 := by
  unfold V
  rw [if_neg]
  exact fun H => h H.2.1

open Classical in
/-- On a diagram without caps the weight is the weight that allows caps. -/
theorem V_of_caps_eq_zero (θ : End → K × K) {d : Diagram Unit} (h : d.caps = 0) :
    V θ d = Vc θ d := by
  have hc : CapL θ d.caps := by
    rw [h]
    exact capL_zero θ
  unfold V Vc
  exact if_congr (and_congr Iff.rfl (and_congr (iff_of_true h hc) Iff.rfl)) rfl rfl

open Classical in
/-- The weight, restricted to a class of diagrams, as a linear form. -/
noncomputable def fn (θ : End → K × K) (C : Cls K) :
    (Diagram Unit →₀ K) →ₗ[K] K :=
  Finsupp.linearCombination K fun d => if cls K d = C then V θ d else 0

open Classical in
/-- The linear form of a class on a multiple of a diagram: the multiple of its weight if the
diagram is in the class, and zero otherwise. -/
theorem fn_single (θ : End → K × K) (C : Cls K) (d : Diagram Unit)
    (c : K) : fn θ C (Finsupp.single d c) = c * (if cls K d = C then V θ d else 0) := by
  unfold fn
  rw [Finsupp.linearCombination_single, smul_eq_mul]

open Classical in
/-- The linear form of a class of diagrams without caps is the linear form of the weight that
allows caps; the linear form of a class of diagrams with caps is zero. -/
theorem fn_eq (θ : End → K × K) (C : Cls K) :
    fn θ C = if C.2.2.1 = 0 then fnc θ C else 0 := by
  refine Finsupp.lhom_ext' fun d => LinearMap.ext_ring ?_
  rw [LinearMap.comp_apply, Finsupp.lsingle_apply, fn_single, one_mul]
  by_cases hC : C.2.2.1 = 0
  · rw [if_pos hC, LinearMap.comp_apply, Finsupp.lsingle_apply, fnc_single, one_mul]
    by_cases hd : cls K d = C
    · rw [if_pos hd, if_pos hd]
      exact V_of_caps_eq_zero θ (by rw [← hC, ← hd]; rfl)
    · rw [if_neg hd, if_neg hd]
  · rw [if_neg hC, LinearMap.zero_comp, LinearMap.zero_apply]
    by_cases hd : cls K d = C
    · rw [if_pos hd]
      exact V_of_caps θ (by rw [← hd] at hC; exact hC)
    · rw [if_neg hd]

/-- The combinations of arrow diagrams whose part in every class has weight zero for every
pair of functions on the ends, for the weights that vanish on the diagrams with caps. -/
noncomputable def N (K : Type*) [Field K] : Submodule K (Diagram Unit →₀ K) :=
  ⨅ θ : End → K × K, ⨅ C : Cls K, LinearMap.ker (fn θ C)

/-- A combination of diagrams is in `N` if and only if every linear form of a class vanishes on
it. -/
theorem mem_N {x : Diagram Unit →₀ K} : x ∈ N K ↔ ∀ θ C, fn θ C x = 0 := by
  unfold N
  simp only [Submodule.mem_iInf, LinearMap.mem_ker]

/-- The combinations on which the weights that allow caps vanish are among those on which the
weights that vanish on the diagrams with caps vanish. -/
theorem Nc_le_N (K : Type*) [Field K] : Nc K ≤ N K := by
  intro x hx
  rw [mem_N]
  intro θ C
  rw [fn_eq]
  split_ifs
  · exact mem_Nc.1 hx θ C
  · rfl

/-- A diagram with a cap, with any coefficient, lies in the subspace `N`. -/
theorem single_mem_N_of_caps {d : Diagram Unit} (h : d.caps ≠ 0) (c : K) :
    Finsupp.single d c ∈ N K := by
  rw [mem_N]
  intro θ C
  rw [fn_single, V_of_caps θ h, ite_self, mul_zero]

open Classical in
/-- A linear map on combinations of diagrams preserves `N` when, on every diagram and for
every weight, its composite with the weight is a weight of the diagram, chosen according to
the class of the diagram, or zero. -/
theorem transfer (T : (Diagram Unit →₀ K) →ₗ[K] (Diagram Unit →₀ K))
    (hT : ∀ θ C, ∃ (P : Cls K → Prop) (κ : Cls K → K) (Ψ : Cls K → End → K × K),
      ∀ d, fnc θ C (T (Finsupp.single d 1)) =
        if P (cls K d) then κ (cls K d) * Vc (Ψ (cls K d)) d else 0)
    {x : Diagram Unit →₀ K} (hx : x ∈ Nc K) : T x ∈ Nc K := by
  rw [mem_Nc] at hx ⊢
  intro θ C
  obtain ⟨P, κ, Ψ, h⟩ := hT θ C
  have h1 : fnc θ C (T x) =
      ∑ d ∈ x.support, x d * (if P (cls K d) then κ (cls K d) * Vc (Ψ (cls K d)) d else 0) := by
    conv_lhs => rw [← Finsupp.sum_single x]
    rw [Finsupp.sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    have : Finsupp.single d (x d) = x d • Finsupp.single d (1 : K) := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [this, map_smul, map_smul, smul_eq_mul, h]
  rw [h1, ← Finset.sum_fiberwise_of_maps_to (g := cls K) (t := x.support.image (cls K))
    (fun d hd => Finset.mem_image_of_mem _ hd)]
  refine Finset.sum_eq_zero fun c _ => ?_
  by_cases hc : P c
  · have h2 := hx (Ψ c) c
    unfold fnc at h2
    rw [Finsupp.linearCombination_apply, Finsupp.sum] at h2
    rw [← mul_zero (κ c), ← h2, Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    by_cases hd : cls K d = c
    · rw [if_pos hd, if_pos hd, hd, if_pos hc, smul_eq_mul]
      ring
    · rw [if_neg hd, if_neg hd, smul_zero, mul_zero]
  · refine Finset.sum_eq_zero fun d hd => ?_
    rw [(Finset.mem_filter.1 hd).2, if_neg hc, mul_zero]


open Classical in
/-- The form of `transfer` used for the operations: the operation sends a valid diagram `d`
to a signed sum of diagrams of one class `F d` whose weights add up to a weight of `d` for a
pair of functions `pb θ d`, or (case `Z d`) to diagrams of weight zero; the class `F d`, the
case and the pair `pb θ d` depend on the class of `d` only. -/
theorem transfer_terms (T : (Diagram Unit →₀ K) →ₗ[K] (Diagram Unit →₀ K))
    (ts : Diagram Unit → List (ℤ × Diagram Unit))
    (hT : ∀ d, T (Finsupp.single d 1) = ArrowRel.formalSum K (ts d))
    (hinv : ∀ d, ¬ d.Valid → ts d = [])
    (Z : Diagram Unit → Prop) (F : Diagram Unit → Cls K)
    (pb : (End → K × K) → Diagram Unit → End → K × K)
    (h1 : ∀ d, d.Valid → ¬ Z d → ∀ t ∈ ts d, cls K t.2 = F d)
    (h2 : ∀ (θ : End → K × K) d, d.Valid → ¬ Z d →
      ((ts d).map fun t => (t.1 : K) * Vc θ t.2).sum = Vc (pb θ d) d)
    (h2' : ∀ (θ : End → K × K) d, d.Valid → Z d → ∀ t ∈ ts d, Vc θ t.2 = 0)
    (h3 : ∀ d d', d.Valid → d'.Valid → cls K d = cls K d' →
      (Z d ↔ Z d') ∧ (¬ Z d → F d = F d' ∧ ∀ θ, pb θ d = pb θ d'))
    {x : Diagram Unit →₀ K} (hx : x ∈ Nc K) : T x ∈ Nc K := by
  refine transfer T (fun θ C => ?_) hx
  refine ⟨fun c => ∃ d, d.Valid ∧ cls K d = c ∧ ¬ Z d ∧ F d = C, fun _ => 1,
    fun c => if h : ∃ d, d.Valid ∧ cls K d = c ∧ ¬ Z d then pb θ (Classical.choose h) else θ,
    fun d => ?_⟩
  rw [hT, fnc_formalSum]
  dsimp only
  rw [one_mul]
  by_cases hd : d.Valid
  · by_cases hz : Z d
    · rw [if_neg]
      · refine List.sum_eq_zero fun y hy => ?_
        obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hy
        rw [h2' θ d hd hz t ht]
        simp
      · rintro ⟨d', hd', hc, hz', -⟩
        exact hz' ((h3 d' d hd' hd hc).1.2 hz)
    · by_cases hF : F d = C
      · have hP : ∃ d', d'.Valid ∧ cls K d' = cls K d ∧ ¬ Z d' ∧ F d' = C := ⟨d, hd, rfl, hz, hF⟩
        have hE : ∃ d', d'.Valid ∧ cls K d' = cls K d ∧ ¬ Z d' := ⟨d, hd, rfl, hz⟩
        rw [if_pos hP, dif_pos hE]
        obtain ⟨hv', hc', hz'⟩ := Classical.choose_spec hE
        rw [((h3 _ d hv' hd hc').2 hz').2 θ, ← h2 θ d hd hz]
        congr 1
        refine List.map_congr_left fun t ht => ?_
        rw [if_pos ((h1 d hd hz t ht).trans hF)]
      · rw [if_neg]
        · refine List.sum_eq_zero fun y hy => ?_
          obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hy
          rw [if_neg (fun h => hF ((h1 d hd hz t ht).symm.trans h)), mul_zero]
        · rintro ⟨d', hd', hc, hz', hF'⟩
          exact hF ((((h3 d' d hd' hd hc).2 hz').1).symm.trans hF')
  · rw [hinv d hd]
    rw [Vc_of_not_valid _ hd, ite_self]
    rfl

/-! ### Lists of strands with different starts and different stops -/

/-- The strands of a list start at different ends and stop at different ends. -/
def Sep2 (L : List Strand) : Prop :=
  (L.map fun s => s.1).Nodup ∧ (L.map fun s => s.2.2).Nodup

/-- Having different starts and different stops does not depend on the order of the list. -/
theorem Sep2.perm {L L' : List Strand} (h : L.Perm L') : Sep2 L ↔ Sep2 L' :=
  and_congr (h.map _).nodup_iff (h.map _).nodup_iff

/-- Two strands of a list with different starts and different stops that start at the same end are
equal. -/
theorem Sep2.eq_of_start {L : List Strand} (h : Sep2 L) {s s' : Strand} (hs : s ∈ L)
    (hs' : s' ∈ L) (he : s.1 = s'.1) : s = s' :=
  List.inj_on_of_nodup_map h.1 hs hs' he

/-- Two strands of a list with different starts and different stops that stop at the same end are
equal. -/
theorem Sep2.eq_of_stop {L : List Strand} (h : Sep2 L) {s s' : Strand} (hs : s ∈ L)
    (hs' : s' ∈ L) (he : s.2.2 = s'.2.2) : s = s' :=
  List.inj_on_of_nodup_map h.2 hs hs' he

/-- `List.find?` returns the only element of the list that satisfies the predicate. -/
theorem find?_eq_some_of_unique {α : Type*} {p : α → Bool} {l : List α} {x : α} (hx : x ∈ l)
    (hp : p x = true) (hu : ∀ y ∈ l, p y = true → y = x) : l.find? p = some x := by
  cases h : l.find? p with
  | none =>
    have := List.find?_eq_none.1 h x hx
    exact absurd hp this
  | some y => rw [hu y (List.mem_of_find?_eq_some h) (List.find?_some h)]

/-- If the strands have different stops, the strand into an end is the strand that stops there. -/
theorem strandInto_eq_some {σ : Type} {d : Diagram σ} (h : Sep2 d.strands) {x : Strand}
    {ε : End} (hx : x ∈ d.strands) (hε : x.2.2 = ε) : d.strandInto ε = some x := by
  unfold strandInto
  refine find?_eq_some_of_unique hx (by simpa using hε) fun y hy hp => ?_
  exact h.eq_of_stop hy hx ((by simpa using hp : y.2.2 = ε).trans hε.symm)

/-- If the strands have different starts, the strand from an end is the strand that starts there.
-/
theorem strandFrom_eq_some {σ : Type} {d : Diagram σ} (h : Sep2 d.strands) {x : Strand}
    {ε : End} (hx : x ∈ d.strands) (hε : x.1 = ε) : d.strandFrom ε = some x := by
  unfold strandFrom
  refine find?_eq_some_of_unique hx (by simpa using hε) fun y hy hp => ?_
  exact h.eq_of_start hy hx ((by simpa using hp : y.1 = ε).trans hε.symm)

/-- The strand into an end is a strand of the diagram and stops at that end. -/
theorem strandInto_some {σ : Type} {d : Diagram σ} {x : Strand} {ε : End}
    (h : d.strandInto ε = some x) : x ∈ d.strands ∧ x.2.2 = ε :=
  ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩

/-- The strand from an end is a strand of the diagram and starts at that end. -/
theorem strandFrom_some {σ : Type} {d : Diagram σ} {x : Strand} {ε : End}
    (h : d.strandFrom ε = some x) : x ∈ d.strands ∧ x.1 = ε :=
  ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩

/-- Joining two different strands at an end. -/
theorem fuse_of_ne {σ : Type} {d : Diagram σ} (h : Sep2 d.strands) {x y : Strand} {ε : End}
    (hx : x ∈ d.strands) (hxε : x.2.2 = ε) (hy : y ∈ d.strands) (hyε : y.1 = ε) (hne : x ≠ y) :
    fuse ε d = d.setStrands ((x.1, x.2.1 ++ y.2.1, y.2.2) :: (d.strands.erase x).erase y) := by
  unfold fuse
  rw [strandInto_eq_some h hx hxε, strandFrom_eq_some h hy hyε]
  simp only [if_neg hne]

/-- Joining a strand to itself gives a closed component. -/
theorem fuse_of_eq {σ : Type} {d : Diagram σ} (h : Sep2 d.strands) {x : Strand} {ε : End}
    (hx : x ∈ d.strands) (hxε : x.2.2 = ε) (hx1 : x.1 = ε) :
    fuse ε d = (d.setStrands (d.strands.erase x)).setLoops (x.2.1 :: d.loops) := by
  unfold fuse
  rw [strandInto_eq_some h hx hxε, strandFrom_eq_some h hx hx1]
  simp only [if_true]

/-- Two different elements of a list can be moved to its front. -/
theorem perm_cons_cons_erase {L : List Strand} {x y : Strand} (hx : x ∈ L) (hy : y ∈ L)
    (hne : x ≠ y) : L.Perm (x :: y :: (L.erase x).erase y) :=
  (List.perm_cons_erase hx).trans
    ((List.perm_cons_erase ((List.mem_erase_of_ne (Ne.symm hne)).2 hy)).cons x)

/-- The sign of the strand made of two strands that meet at an end is the product of their signs.
-/
theorem chi_merge (vs : List Bool) {x y : Strand} (h : x.2.2 = y.1) :
    chi K vs (x.1, x.2.1 ++ y.2.1, y.2.2) = chi K vs x * chi K vs y := by
  unfold chi
  simp only [wenCount_append, pow_add]
  rw [h]
  have := tau_mul_self (K := K) vs y.1
  linear_combination (-(tau K vs x.1 * (-1) ^ wenCount x.2.1 * (-1) ^ wenCount y.2.1 *
    tau K vs y.2.2)) * this

/-- The step of joining two strands `x` and `y` at the end `ε`: a pair of functions is a
flow on the list with the joined strand exactly when its modification at `ε`, by the value
that the flow along `x` prescribes, is a flow on the list with `x` and `y`, and the weights
agree. -/
theorem sflow_fuse (θ : End → K × K) (vs : List Bool) {x y : Strand} {rest : List Strand}
    {ε : End} (hxε : x.2.2 = ε) (hyε : y.1 = ε) (hx1 : x.1 ≠ ε) (hy2 : y.2.2 ≠ ε)
    (hrest : ∀ s ∈ rest, s.1 ≠ ε ∧ s.2.2 ≠ ε) :
    (SFlow θ vs ((x.1, x.2.1 ++ y.2.1, y.2.2) :: rest) ↔
        SFlow (Function.update θ ε (chi K vs x * (θ x.1).1, (θ x.1).2)) vs (x :: y :: rest)) ∧
      SWt θ vs ((x.1, x.2.1 ++ y.2.1, y.2.2) :: rest) =
        SWt (Function.update θ ε (chi K vs x * (θ x.1).1, (θ x.1).2)) vs (x :: y :: rest) := by
  set θ' := Function.update θ ε (chi K vs x * (θ x.1).1, (θ x.1).2) with hθ'
  have hne : ∀ e, e ≠ ε → θ' e = θ e := fun e he => Function.update_of_ne he _ _
  have hε : θ' ε = (chi K vs x * (θ x.1).1, (θ x.1).2) := Function.update_self _ _ _
  have hr1 : SFlow θ' vs rest ↔ SFlow θ vs rest :=
    sflow_congr fun s hs => ⟨hne _ (hrest s hs).1, hne _ (hrest s hs).2⟩
  have hr2 : SWt θ' vs rest = SWt θ vs rest := swt_congr fun s hs => hne _ (hrest s hs).1
  refine ⟨?_, ?_⟩
  · rw [sflow_cons, sflow_cons, sflow_cons, hr1]
    simp only [hxε, hyε, hε, hne _ hx1, hne _ hy2, chi_merge (K := K) vs (hxε.trans hyε.symm)]
    rw [true_and, true_and, mul_comm (chi K vs x) (chi K vs y), mul_assoc]
  · rw [swt_cons, swt_cons, swt_cons, hr2]
    simp only [hyε, hε, hne _ hx1, wordWt_append]
    have : chi K vs x * (θ x.1).1 * tau K vs ε =
        (-1) ^ wenCount x.2.1 * ((θ x.1).1 * tau K vs x.1) := by
      unfold chi
      rw [hxε]
      have := tau_mul_self (K := K) vs ε
      linear_combination (tau K vs x.1 * (-1) ^ wenCount x.2.1 * (θ x.1).1) * this
    rw [this, mul_assoc]


/-! ### Valid diagrams -/

/-- In a valid diagram an end is the start or the stop of at most one strand, and not both. -/
theorem count_le_of_valid {σ : Type} {d : Diagram σ} (h : d.Valid) (e : End) :
    d.starts.count e + d.stops.count e ≤ 1 := by
  rw [← count_strandEnds]
  exact List.nodup_iff_count_le_one.1 ((h.1.nodup_iff).2 (nodup_skeletonEnds d)) e

/-- The strands of a valid diagram start at different ends and stop at different ends. -/
theorem sep2_of_valid {σ : Type} {d : Diagram σ} (h : d.Valid) : Sep2 d.strands := by
  constructor
  · refine List.nodup_iff_count_le_one.2 fun e => ?_
    have := count_le_of_valid h e
    unfold starts at this
    omega
  · refine List.nodup_iff_count_le_one.2 fun e => ?_
    have := count_le_of_valid h e
    unfold stops at this
    omega

/-- In a valid diagram no strand starts at an end where a strand stops. -/
theorem start_ne_stop_of_valid {σ : Type} {d : Diagram σ} (h : d.Valid) {s s' : Strand}
    (hs : s ∈ d.strands) (hs' : s' ∈ d.strands) : s.1 ≠ s'.2.2 := by
  intro he
  have := count_le_of_valid h s.1
  have h1 : 0 < d.starts.count s.1 :=
    List.count_pos_iff.2 (List.mem_map.2 ⟨s, hs, rfl⟩)
  have h2 : 0 < d.stops.count s.1 :=
    List.count_pos_iff.2 (List.mem_map.2 ⟨s', hs', he.symm⟩)
  omega

/-- The ends of the strands of a diagram are the starts and the stops of its strands. -/
theorem mem_strandEnds {σ : Type} {d : Diagram σ} {e : End} :
    e ∈ d.strandEnds ↔ ∃ s ∈ d.strands, s.1 = e ∨ s.2.2 = e := by
  unfold strandEnds
  simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
  exact exists_congr fun s => and_congr_right fun _ => or_congr eq_comm eq_comm

/-- In a valid diagram every tangle end is the start or the stop of a strand. -/
theorem exists_strand_tangle {σ : Type} {d : Diagram σ} (h : d.Valid) {k : ℕ} (hk : k < d.ends) :
    ∃ s ∈ d.strands, s.1 = End.tangle k ∨ s.2.2 = End.tangle k :=
  mem_strandEnds.1 ((h.1.mem_iff).2 (mem_skeletonEnds_tangle hk))

/-! ### Diagrams of one class -/

/-- If two diagrams are in the same class, every strand of one has the key of a strand of the
other. -/
theorem exists_of_cls {d d' : Diagram Unit} (h : cls K d = cls K d') {x : Strand}
    (hx : x ∈ d.strands) : ∃ x' ∈ d'.strands, key K d'.vertices x' = key K d.vertices x := by
  have h1 : key K d.vertices x ∈ ((d.strands.map (key K d.vertices) : List _) : Multiset _) :=
    Multiset.mem_coe.2 (List.mem_map.2 ⟨x, hx, rfl⟩)
  have h2 : ((d.strands.map (key K d.vertices) : List _) : Multiset (End × K × End)) =
      ((d'.strands.map (key K d'.vertices) : List _) : Multiset _) :=
    congrArg (fun c : Cls K => c.2.2.2) h
  rw [h2] at h1
  obtain ⟨x', hx', he⟩ := List.mem_map.1 (Multiset.mem_coe.1 h1)
  exact ⟨x', hx', he⟩

/-- If two diagrams are in the same class and one has a strand into an end, the other, if valid,
has a strand into that end with the same key. -/
theorem strandInto_of_cls {d d' : Diagram Unit} (hd' : d'.Valid) (h : cls K d = cls K d')
    {ε : End} {x : Strand} (hx : d.strandInto ε = some x) :
    ∃ x', d'.strandInto ε = some x' ∧ key K d'.vertices x' = key K d.vertices x := by
  obtain ⟨hm, he⟩ := strandInto_some hx
  obtain ⟨x', hx', hk⟩ := exists_of_cls h hm
  refine ⟨x', strandInto_eq_some (sep2_of_valid hd') hx' ?_, hk⟩
  have := congrArg (fun k => k.2.2) hk
  exact this.trans he

/-- If two diagrams are in the same class and one has a strand from an end, the other, if valid,
has a strand from that end with the same key. -/
theorem strandFrom_of_cls {d d' : Diagram Unit} (hd' : d'.Valid) (h : cls K d = cls K d')
    {ε : End} {x : Strand} (hx : d.strandFrom ε = some x) :
    ∃ x', d'.strandFrom ε = some x' ∧ key K d'.vertices x' = key K d.vertices x := by
  obtain ⟨hm, he⟩ := strandFrom_some hx
  obtain ⟨x', hx', hk⟩ := exists_of_cls h hm
  refine ⟨x', strandFrom_eq_some (sep2_of_valid hd') hx' ?_, hk⟩
  have := congrArg (fun k => k.1) hk
  exact this.trans he

/-- In two valid diagrams of the same class the strands into an end have the same key. -/
theorem strandInto_key_congr {d d' : Diagram Unit} (hd : d.Valid) (hd' : d'.Valid)
    (h : cls K d = cls K d') (ε : End) :
    (d.strandInto ε).map (key K d.vertices) = (d'.strandInto ε).map (key K d'.vertices) := by
  cases hx : d.strandInto ε with
  | none =>
    cases hx' : d'.strandInto ε with
    | none => rfl
    | some x' =>
      obtain ⟨x, hx2, -⟩ := strandInto_of_cls hd h.symm hx'
      rw [hx] at hx2
      cases hx2
  | some x =>
    obtain ⟨x', hx', hk⟩ := strandInto_of_cls hd' h hx
    rw [hx', Option.map_some, Option.map_some, hk]

/-- In two valid diagrams of the same class the strands from an end have the same key. -/
theorem strandFrom_key_congr {d d' : Diagram Unit} (hd : d.Valid) (hd' : d'.Valid)
    (h : cls K d = cls K d') (ε : End) :
    (d.strandFrom ε).map (key K d.vertices) = (d'.strandFrom ε).map (key K d'.vertices) := by
  cases hx : d.strandFrom ε with
  | none =>
    cases hx' : d'.strandFrom ε with
    | none => rfl
    | some x' =>
      obtain ⟨x, hx2, -⟩ := strandFrom_of_cls hd h.symm hx'
      rw [hx] at hx2
      cases hx2
  | some x =>
    obtain ⟨x', hx', hk⟩ := strandFrom_of_cls hd' h hx
    rw [hx', Option.map_some, Option.map_some, hk]

/-- In two valid diagrams of the same class the same ends are stops of strands. -/
theorem isOut_congr {d d' : Diagram Unit} (hd : d.Valid) (hd' : d'.Valid)
    (h : cls K d = cls K d') (ε : End) : d.isOut ε = d'.isOut ε := by
  have := congrArg Option.isSome (strandInto_key_congr hd hd' h ε)
  simpa [isOut] using this

/-- Two diagrams of the same class have the same number of tangle ends. -/
theorem ends_congr {d d' : Diagram Unit} (h : cls K d = cls K d') : d.ends = d'.ends :=
  congrArg (fun c : Cls K => c.1) h

/-- Two diagrams of the same class have the same number of vertices. -/
theorem nv_congr {d d' : Diagram Unit} (h : cls K d = cls K d') :
    d.vertices.length = d'.vertices.length :=
  congrArg (fun c : Cls K => c.2.1) h

/-- Two diagrams of the same class have the same number of caps. -/
theorem caps_congr {d d' : Diagram Unit} (h : cls K d = cls K d') : d.caps = d'.caps :=
  congrArg (fun c : Cls K => c.2.2.1) h

/-- Two diagrams of the same class have the same multiset of keys of strands. -/
theorem keys_congr {d d' : Diagram Unit} (h : cls K d = cls K d') :
    ((d.strands.map (key K d.vertices) : List _) : Multiset (End × K × End)) =
      ((d'.strands.map (key K d'.vertices) : List _) : Multiset _) :=
  congrArg (fun c : Cls K => c.2.2.2) h

/-! ### Renaming the ends -/

/-- Rename the ends of a strand. -/
def smap (ρ : End → End) (s : Strand) : Strand := (ρ s.1, s.2.1, ρ s.2.2)

/-- Rename the ends of a key. -/
def kmap (ρ : End → End) (k : End × K × End) : End × K × End := (ρ k.1, k.2.1, ρ k.2.2)

/-- A renaming of the ends that keeps the signs at the two ends of a strand keeps the sign of the
strand. -/
theorem chi_smap {vs vs' : List Bool} {ρ : End → End} {s : Strand}
    (h1 : tau K vs' (ρ s.1) = tau K vs s.1) (h2 : tau K vs' (ρ s.2.2) = tau K vs s.2.2) :
    chi K vs' (smap ρ s) = chi K vs s := by
  unfold chi smap
  rw [h1, h2]

/-- A renaming of the ends that keeps the signs at the two ends of a strand renames the ends of
its key. -/
theorem key_smap {vs vs' : List Bool} {ρ : End → End} {s : Strand}
    (h1 : tau K vs' (ρ s.1) = tau K vs s.1) (h2 : tau K vs' (ρ s.2.2) = tau K vs s.2.2) :
    key K vs' (smap ρ s) = kmap ρ (key K vs s) := by
  unfold key kmap
  rw [chi_smap h1 h2]
  rfl

/-- `θ` is a flow along the renamed strands if and only if `θ ∘ ρ` is a flow along the strands,
for a renaming `ρ` of the ends that keeps the signs at the ends. -/
theorem sflow_map {θ : End → K × K} {vs vs' : List Bool} {ρ : End → End} {L : List Strand}
    (h : ∀ s ∈ L, tau K vs' (ρ s.1) = tau K vs s.1 ∧ tau K vs' (ρ s.2.2) = tau K vs s.2.2) :
    SFlow θ vs' (L.map (smap ρ)) ↔ SFlow (θ ∘ ρ) vs L := by
  unfold SFlow
  rw [List.forall_mem_map]
  refine forall₂_congr fun s hs => ?_
  rw [chi_smap (h s hs).1 (h s hs).2]
  rfl

/-- The weight of the renamed strands for `θ` is the weight of the strands for `θ ∘ ρ`, for a
renaming `ρ` of the ends that keeps the signs at the starts. -/
theorem swt_map {θ : End → K × K} {vs vs' : List Bool} {ρ : End → End} {L : List Strand}
    (h : ∀ s ∈ L, tau K vs' (ρ s.1) = tau K vs s.1) :
    SWt θ vs' (L.map (smap ρ)) = SWt (θ ∘ ρ) vs L := by
  unfold SWt
  rw [List.map_map]
  congr 1
  refine List.map_congr_left fun s hs => ?_
  simp only [Function.comp_apply, smap, h s hs]

/-- Renumbering the tangle ends and the caps does not change the sign at an end. -/
theorem tau_map (vs : List Bool) (f h : ℕ → ℕ) (e : End) :
    tau K vs (End.map f id h e) = tau K vs e := by
  rcases e with i | ⟨v, l⟩ | c <;> rfl

/-! ### The law of Kirchhoff -/

/-- The law of Kirchhoff at the vertex `v`. -/
def KirAt (θ : End → K × K) (L : List Strand) (v : ℕ) : Prop :=
  ∑ l : Fin 3, (if End.leg v l ∈ L.map (fun s => s.2.2) then (1 : K) else -1) •
    θ (End.leg v l) = 0

/-- The law of Kirchhoff at two vertices is the same condition if the corresponding legs carry the
same values and strands stop at the same legs. -/
theorem kirAt_congr {θ θ' : End → K × K} {L L' : List Strand} {v v' : ℕ}
    (h : ∀ l : Fin 3, (End.leg v l ∈ L.map (fun s => s.2.2) ↔
      End.leg v' l ∈ L'.map (fun s => s.2.2)) ∧ θ (End.leg v l) = θ' (End.leg v' l)) :
    KirAt θ L v ↔ KirAt θ' L' v' := by
  unfold KirAt
  have : ∀ l : Fin 3, (if End.leg v l ∈ L.map (fun s => s.2.2) then (1 : K) else -1) •
      θ (End.leg v l) = (if End.leg v' l ∈ L'.map (fun s => s.2.2) then (1 : K) else -1) •
      θ' (End.leg v' l) := by
    intro l
    rw [(h l).2]
    by_cases hm : End.leg v l ∈ L.map (fun s => s.2.2)
    · rw [if_pos hm, if_pos ((h l).1.1 hm)]
    · rw [if_neg hm, if_neg (fun h' => hm ((h l).1.2 h'))]
  simp only [this]


open Classical in
/-- Two diagrams have the same weight, for two pairs of functions, if all the conditions in the
definition of the weight agree and the weights of their strands are equal. -/
theorem Vc_congr {θ θ' : End → K × K} {d d' : Diagram Unit} (hv : d.Valid ↔ d'.Valid)
    (hc : CapL θ d.caps ↔ CapL θ' d'.caps) (hl : d.loops = [] ↔ d'.loops = [])
    (hk : KirL θ d.vertices.length d.strands ↔ KirL θ' d'.vertices.length d'.strands)
    (hf : SFlow θ d.vertices d.strands ↔ SFlow θ' d'.vertices d'.strands)
    (hw : SWt θ d.vertices d.strands = SWt θ' d'.vertices d'.strands) : Vc θ d = Vc θ' d' := by
  unfold Vc
  rw [hw]
  exact if_congr (and_congr hv (and_congr hc (and_congr hl (and_congr hk hf)))) rfl rfl

/-- If the first strand of a list with different starts and different stops stops where the second
starts, then no other start or stop of the list is that end. -/
theorem sep2_cons_cons {x y : Strand} {rest : List Strand} {ε : End} (h : Sep2 (x :: y :: rest))
    (hxε : x.2.2 = ε) (hyε : y.1 = ε) :
    x.1 ≠ ε ∧ y.2.2 ≠ ε ∧ ∀ s ∈ rest, s.1 ≠ ε ∧ s.2.2 ≠ ε := by
  obtain ⟨h1, h2⟩ := h
  simp only [List.map_cons, List.nodup_cons, List.mem_cons, List.mem_map, not_or, not_exists,
    not_and] at h1 h2
  refine ⟨fun h => h1.1.1 (h.trans hyε.symm), fun h => h2.1.1 (hxε.trans h.symm), fun s hs => ?_⟩
  exact ⟨fun h => h1.2.1 s hs (h.trans hyε.symm), fun h => h2.1.2 s hs (h.trans hxε.symm)⟩

/-- A renumbering of the tangle ends and of the caps does not change which legs occur in a list of
ends. -/
theorem mem_map_endMap_leg (f h : ℕ → ℕ) (l : List End) (v : ℕ) (k : Leg) :
    End.leg v k ∈ l.map (End.map f id h) ↔ End.leg v k ∈ l := by
  rw [List.mem_map]
  constructor
  · rintro ⟨e, he, h'⟩
    rcases e with i | ⟨v', l'⟩ | c
    · cases h'
    · have he' : End.leg v' l' ∈ l := he
      have : End.leg v' l' = End.leg v k := h'
      rwa [this] at he'
    · cases h'
  · exact fun h' => ⟨_, h', rfl⟩

/-! ### Gluing two tangle ends -/

section Contract

variable (i j : ℕ)

/-- The renaming of the ends that identifies the tangle end `j` with the tangle end `i`. -/
def cRen : End → End := End.map (fun k => if k = j then i else k) id id

/-- The renumbering of the tangle ends after the removal of `i` and `j`. -/
def cSh : End → End := End.map (shiftDown [i, j]) id id

/-- The condition under which two tangle ends can be glued. -/
def cApp (d : Diagram Unit) : Prop :=
  i < d.ends ∧ j < d.ends ∧ i ≠ j ∧ d.isOut (End.tangle i) ≠ d.isOut (End.tangle j)

/-- Whether two tangle ends can be glued is decidable. -/
instance (d : Diagram Unit) : Decidable (cApp i j d) := by
  unfold cApp
  infer_instance

/-- Of the two tangle ends, the one where a strand stops. -/
def cP (d : Diagram Unit) : ℕ := if d.isOut (End.tangle i) then i else j

/-- Of the two tangle ends, the one where a strand starts. -/
def cQ (d : Diagram Unit) : ℕ := if d.isOut (End.tangle i) then j else i

/-- The key of the strand made of two strands with the given keys. -/
def kmerge (k k' : End × K × End) : End × K × End := (k.1, k.2.1 * k'.2.1, k'.2.2)

/-- The pair of functions on the ends of a diagram that induces `θ` on the diagram with the
tangle ends `i` and `j` glued, when `kx` is the key of the strand that stops at one of
them. -/
def cPb (θ : End → K × K) (kx : End × K × End) : End → K × K :=
  Function.update (θ ∘ cSh i j) (End.tangle i)
    (kx.2.1 * (θ (cSh i j (cRen i j kx.1))).1, (θ (cSh i j (cRen i j kx.1))).2) ∘ cRen i j

open Classical in
/-- The keys of the strands after gluing, from the keys before and the keys of the two
strands that are joined. -/
noncomputable def cG (M : Multiset (End × K × End)) (kx ky : End × K × End) :
    Multiset (End × K × End) :=
  Multiset.map (kmap (cSh i j)) (kmerge (kmap (cRen i j) kx) (kmap (cRen i j) ky) ::ₘ
    ((M.map (kmap (cRen i j))).erase (kmap (cRen i j) kx)).erase (kmap (cRen i j) ky))

/-- When two tangle ends can be glued, gluing them identifies the two ends, joins the two strands
there and renumbers the remaining tangle ends. -/
theorem contract_of_app {d : Diagram Unit} (h : cApp i j d) :
    contract i j d = ((fuse (End.tangle i) (d.mapEnds (cRen i j))).mapEnds (cSh i j)).setEnds
      (d.ends - 2) := by
  have h' : i < d.ends ∧ j < d.ends ∧ i ≠ j ∧
      d.isOut (End.tangle i) ≠ d.isOut (End.tangle j) := h
  unfold contract
  rw [if_pos h']
  rfl

/-- When two tangle ends cannot be glued, gluing them does not change the diagram. -/
theorem contract_of_not_app {d : Diagram Unit} (h : ¬ cApp i j d) : contract i j d = d := by
  have h' : ¬ (i < d.ends ∧ j < d.ends ∧ i ≠ j ∧
      d.isOut (End.tangle i) ≠ d.isOut (End.tangle j)) := h
  unfold contract
  rw [if_neg h']

/-- The renaming that identifies the tangle ends `i` and `j` only identifies these two ends. -/
theorem cRen_eq {e e' : End} (h : cRen i j e = cRen i j e') :
    e = e' ∨ (e = End.tangle i ∧ e' = End.tangle j) ∨ (e = End.tangle j ∧ e' = End.tangle i) := by
  rcases e with a | ⟨v, l⟩ | c <;> rcases e' with a' | ⟨v', l'⟩ | c'
  · have h' : (if a = j then i else a) = (if a' = j then i else a') := Sum.inl.inj h
    by_cases ha : a = j <;> by_cases ha' : a' = j
    · left; rw [ha, ha']
    · rw [if_pos ha, if_neg ha'] at h'
      right; right
      exact ⟨by rw [ha]; rfl, by rw [← h']; rfl⟩
    · rw [if_neg ha, if_pos ha'] at h'
      right; left
      exact ⟨by rw [h']; rfl, by rw [ha']; rfl⟩
    · rw [if_neg ha, if_neg ha'] at h'
      left; rw [h']
  all_goals first | (left; exact h) | cases h

/-- The renaming that identifies the tangle ends `i` and `j` fixes the tangle end `i`. -/
theorem cRen_tangle_i : cRen i j (End.tangle i) = End.tangle i := by
  change End.tangle (if i = j then i else i) = _
  rw [ite_self]

/-- The renaming that identifies the tangle ends `i` and `j` sends the tangle end `j` to `i`. -/
theorem cRen_tangle_j : cRen i j (End.tangle j) = End.tangle i := by
  change End.tangle (if j = j then i else j) = _
  rw [if_pos rfl]

/-- Only the tangle ends `i` and `j` are sent to the tangle end `i`. -/
theorem cRen_eq_tangle {e : End} (h : cRen i j e = End.tangle i) :
    e = End.tangle i ∨ e = End.tangle j := by
  rcases cRen_eq i j (h.trans (cRen_tangle_i i j).symm) with h | h | h
  · exact Or.inl h
  · exact Or.inl h.1
  · exact Or.inr h.1


/-- Identifying two tangle ends does not change the sign at an end. -/
theorem tau_cRen (vs : List Bool) (e : End) : tau K vs (cRen i j e) = tau K vs e :=
  tau_map vs _ _ e

/-- Renumbering the tangle ends does not change the sign at an end. -/
theorem tau_cSh (vs : List Bool) (e : End) : tau K vs (cSh i j e) = tau K vs e :=
  tau_map vs _ _ e

/-- The stops of the renamed strands are the renamed stops. -/
theorem stops_smap (ρ : End → End) (L : List Strand) :
    (L.map (smap ρ)).map (fun s => s.2.2) = (L.map (fun s => s.2.2)).map ρ := by
  rw [List.map_map, List.map_map]
  rfl

/-- The starts of the renamed strands are the renamed starts. -/
theorem starts_smap (ρ : End → End) (L : List Strand) :
    (L.map (smap ρ)).map (fun s => s.1) = (L.map (fun s => s.1)).map ρ := by
  rw [List.map_map, List.map_map]
  rfl

/-- When two tangle ends can be glued, a strand stops at one of them and none at the other, and
the two are the tangle ends `i` and `j` in some order. -/
theorem cP_spec {d : Diagram Unit} (h : cApp i j d) :
    d.isOut (End.tangle (cP i j d)) = true ∧ d.isOut (End.tangle (cQ i j d)) = false ∧
      cRen i j (End.tangle (cP i j d)) = End.tangle i ∧
      cRen i j (End.tangle (cQ i j d)) = End.tangle i ∧ cQ i j d < d.ends ∧
      ((cP i j d = i ∧ cQ i j d = j) ∨ (cP i j d = j ∧ cQ i j d = i)) := by
  obtain ⟨hi, hj, -, hne⟩ := h
  unfold cP cQ
  cases hb : d.isOut (End.tangle i)
  · have hj' : d.isOut (End.tangle j) = true := by
      cases hb' : d.isOut (End.tangle j)
      · rw [hb, hb'] at hne
        exact absurd rfl hne
      · rfl
    simp only [Bool.false_eq_true, if_false]
    exact ⟨hj', hb, cRen_tangle_j i j, cRen_tangle_i i j, hi, by simp⟩
  · have hj' : d.isOut (End.tangle j) = false := by
      cases hb' : d.isOut (End.tangle j)
      · rfl
      · rw [hb, hb'] at hne
        exact absurd rfl hne
    simp only [if_true]
    exact ⟨hb, hj', cRen_tangle_i i j, cRen_tangle_j i j, hj, by simp⟩

open Classical in
/-- Gluing two tangle ends of a valid diagram: the two strands concerned; when they are one
strand, the result has a closed component; otherwise its weights are weights of the diagram
and its class is given by the class of the diagram. -/
theorem contract_spec {d : Diagram Unit} (hd : d.Valid) (h : cApp i j d) :
    ∃ x y, d.strandInto (End.tangle (cP i j d)) = some x ∧
      d.strandFrom (End.tangle (cQ i j d)) = some y ∧
      (x = y → (contract i j d).loops ≠ []) ∧
      (x ≠ y → (∀ θ : End → K × K,
          Vc θ (contract i j d) = Vc (cPb i j θ (key K d.vertices x)) d) ∧
        cls K (contract i j d) = (d.ends - 2, d.vertices.length, d.caps,
          cG i j ((d.strands.map (key K d.vertices) : List _) : Multiset _)
            (key K d.vertices x) (key K d.vertices y))) := by
  obtain ⟨hp, hq, hrp, hrq, hqlt, hpq⟩ := cP_spec i j h
  have hpij : cP i j d = i ∨ cP i j d = j := hpq.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)
  have hqij : cQ i j d = i ∨ cQ i j d = j := hpq.elim (fun h => Or.inr h.2) (fun h => Or.inl h.2)
  have hsep := sep2_of_valid hd
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hp
  obtain ⟨hxm, hxε⟩ := strandInto_some hx
  obtain ⟨y, hym, hy⟩ := exists_strand_tangle hd hqlt
  have hyε : y.1 = End.tangle (cQ i j d) := by
    rcases hy with hy | hy
    · exact hy
    · exfalso
      have : d.isOut (End.tangle (cQ i j d)) = true := isOut_iff.2 (List.mem_map.2 ⟨y, hym, hy⟩)
      rw [hq] at this
      cases this
  refine ⟨x, y, hx, strandFrom_eq_some hsep hym hyε, ?_, ?_⟩
  all_goals
    have hx'm : smap (cRen i j) x ∈ d.strands.map (smap (cRen i j)) := List.mem_map.2 ⟨x, hxm, rfl⟩
    have hy'm : smap (cRen i j) y ∈ d.strands.map (smap (cRen i j)) := List.mem_map.2 ⟨y, hym, rfl⟩
    have hx'ε : (smap (cRen i j) x).2.2 = End.tangle i := by
      change cRen i j x.2.2 = _
      rw [hxε, hrp]
    have hy'ε : (smap (cRen i j) y).1 = End.tangle i := by
      change cRen i j y.1 = _
      rw [hyε, hrq]
    have hsep' : Sep2 (d.strands.map (smap (cRen i j))) := by
      constructor
      · rw [starts_smap]
        refine List.Nodup.map_on ?_ hsep.1
        intro a ha b hb hab
        obtain ⟨sa, hsa, rfl⟩ := List.mem_map.1 ha
        obtain ⟨sb, hsb, rfl⟩ := List.mem_map.1 hb
        rcases cRen_eq i j hab with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact h
        · exfalso
          rcases hpij with hpi | hpj
          · exact start_ne_stop_of_valid hd hsa hxm (by rw [h1, hxε, hpi])
          · exact start_ne_stop_of_valid hd hsb hxm (by rw [h2, hxε, hpj])
        · exfalso
          rcases hpij with hpi | hpj
          · exact start_ne_stop_of_valid hd hsb hxm (by rw [h2, hxε, hpi])
          · exact start_ne_stop_of_valid hd hsa hxm (by rw [h1, hxε, hpj])
      · rw [stops_smap]
        refine List.Nodup.map_on ?_ hsep.2
        intro a ha b hb hab
        obtain ⟨sa, hsa, rfl⟩ := List.mem_map.1 ha
        obtain ⟨sb, hsb, rfl⟩ := List.mem_map.1 hb
        rcases cRen_eq i j hab with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact h
        · exfalso
          rcases hqij with hqi | hqj
          · exact start_ne_stop_of_valid hd hym hsa (by rw [h1, hyε, hqi])
          · exact start_ne_stop_of_valid hd hym hsb (by rw [h2, hyε, hqj])
        · exfalso
          rcases hqij with hqi | hqj
          · exact start_ne_stop_of_valid hd hym hsb (by rw [h2, hyε, hqi])
          · exact start_ne_stop_of_valid hd hym hsa (by rw [h1, hyε, hqj])
  · -- one strand: a closed component
    intro hxy
    have hx'1 : (smap (cRen i j) x).1 = End.tangle i := by rw [hxy]; exact hy'ε
    rw [contract_of_app i j h, fuse_of_eq (d := d.mapEnds (cRen i j)) hsep' hx'm hx'ε hx'1]
    exact List.cons_ne_nil _ _
  · intro hne
    have hne' : smap (cRen i j) x ≠ smap (cRen i j) y := by
      intro he
      have h1 : cRen i j x.1 = End.tangle i := (congrArg (fun s : Strand => s.1) he).trans hy'ε
      have h2 : x.1 = y.1 := by
        rcases hpq with ⟨hpi, hqj⟩ | ⟨hpj, hqi⟩ <;> rcases cRen_eq_tangle i j h1 with h1 | h1
        · exact absurd (by rw [h1, hxε, hpi]) (start_ne_stop_of_valid hd hxm hxm)
        · rw [h1, hyε, hqj]
        · rw [h1, hyε, hqi]
        · exact absurd (by rw [h1, hxε, hpj]) (start_ne_stop_of_valid hd hxm hxm)
      exact hne (hsep.eq_of_start hxm hym h2)
    have hfuse := fuse_of_ne (d := d.mapEnds (cRen i j)) hsep' hx'm hx'ε hy'm hy'ε hne'
    have hperm := perm_cons_cons_erase hx'm hy'm hne'
    obtain ⟨hx1, hy2, hrest⟩ := sep2_cons_cons ((Sep2.perm hperm).1 hsep') hx'ε hy'ε
    have hcd : contract i j d = Diagram.mk (d.ends - 2) d.vertices d.caps
        ((((smap (cRen i j) x).1, (smap (cRen i j) x).2.1 ++ (smap (cRen i j) y).2.1,
          (smap (cRen i j) y).2.2) :: ((d.strands.map (smap (cRen i j))).erase
            (smap (cRen i j) x)).erase (smap (cRen i j) y)).map (smap (cSh i j)))
        d.loops d.chords := by
      rw [contract_of_app i j h, hfuse]
      rfl
    have hfs := fun θ : End → K × K =>
      sflow_fuse (θ ∘ cSh i j) d.vertices hx'ε hy'ε hx1 hy2 hrest
    have e1 : ∀ s, key K d.vertices (smap (cSh i j) s) = kmap (cSh i j) (key K d.vertices s) :=
      fun s => key_smap (tau_cSh i j _ _) (tau_cSh i j _ _)
    have e2 : ∀ s, key K d.vertices (smap (cRen i j) s) = kmap (cRen i j) (key K d.vertices s) :=
      fun s => key_smap (tau_cRen i j _ _) (tau_cRen i j _ _)
    constructor
    · intro θ
      have hpb : cPb i j θ (key K d.vertices x) =
          Function.update (θ ∘ cSh i j) (End.tangle i)
            (chi K d.vertices (smap (cRen i j) x) * ((θ ∘ cSh i j) (smap (cRen i j) x).1).1,
              ((θ ∘ cSh i j) (smap (cRen i j) x).1).2) ∘ cRen i j := by
        unfold cPb
        rw [chi_smap (tau_cRen i j _ _) (tau_cRen i j _ _)]
        rfl
      rw [hpb, hcd]
      refine Vc_congr (iff_of_true (by rw [← hcd]; exact Valid.contract hd i j) hd)
        (capL_congr fun c _ => ?_) Iff.rfl ?_ ?_ ?_
      · change θ (End.cap c) = Function.update (θ ∘ cSh i j) (End.tangle i) _ (End.cap c)
        rw [Function.update_of_ne (by intro h; cases h)]
        rfl
      · refine forall₂_congr fun v _ => kirAt_congr fun l => ⟨?_, ?_⟩
        · change End.leg v l ∈ (List.map (smap (cSh i j)) _).map (fun s => s.2.2) ↔ _
          rw [stops_smap]
          unfold cSh
          rw [mem_map_endMap_leg, ← mem_map_endMap_leg (fun k => if k = j then i else k) id
            (d.strands.map fun s => s.2.2), ← cRen, ← stops_smap, (hperm.map _).mem_iff]
          simp only [List.map_cons, List.mem_cons, hx'ε]
          constructor
          · exact fun h => Or.inr h
          · rintro (h | h)
            · cases h
            · exact h
        · change θ (End.leg v l) = Function.update (θ ∘ cSh i j) (End.tangle i) _ (End.leg v l)
          rw [Function.update_of_ne (by intro h; cases h)]
          rfl
      · change SFlow θ d.vertices (List.map (smap (cSh i j)) _) ↔ _
        rw [sflow_map (fun s _ => ⟨tau_cSh i j _ _, tau_cSh i j _ _⟩), (hfs θ).1,
          ← SFlow.perm hperm, sflow_map (fun s _ => ⟨tau_cRen i j _ _, tau_cRen i j _ _⟩)]
      · change SWt θ d.vertices (List.map (smap (cSh i j)) _) = _
        rw [swt_map (fun s _ => tau_cSh i j _ _), (hfs θ).2, ← SWt.perm _ _ hperm,
          swt_map (fun s _ => tau_cRen i j _ _)]
    · rw [hcd]
      refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_))
      dsimp only [cls, Diagram.vertices_mk, Diagram.strands_mk]
      have hR' : ((((d.strands.map (smap (cRen i j))).erase (smap (cRen i j) x)).erase
            (smap (cRen i j) y)).map (key K d.vertices) : Multiset (End × K × End)) =
          ((Multiset.map (kmap (cRen i j))
            ((d.strands.map (key K d.vertices) : List _) : Multiset (End × K × End))).erase
              (kmap (cRen i j) (key K d.vertices x))).erase
                (kmap (cRen i j) (key K d.vertices y)) := by
        have : (Multiset.map (kmap (cRen i j))
            ((d.strands.map (key K d.vertices) : List _) : Multiset (End × K × End))) =
            key K d.vertices (smap (cRen i j) x) ::ₘ key K d.vertices (smap (cRen i j) y) ::ₘ
              ((((d.strands.map (smap (cRen i j))).erase (smap (cRen i j) x)).erase
                (smap (cRen i j) y)).map (key K d.vertices) : Multiset (End × K × End)) := by
          rw [Multiset.map_coe, List.map_map, Multiset.cons_coe, Multiset.cons_coe,
            Multiset.coe_eq_coe]
          have : (kmap (cRen i j) ∘ key K d.vertices) = key K d.vertices ∘ smap (cRen i j) :=
            funext fun s => (e2 s).symm
          rw [this, ← List.map_map]
          exact hperm.map _
        rw [this, ← e2 x, ← e2 y, Multiset.erase_cons_head, Multiset.erase_cons_head]
      unfold cG
      rw [← hR', ← e2 x, ← e2 y, List.map_map]
      have : (key K d.vertices ∘ smap (cSh i j)) = kmap (cSh i j) ∘ key K d.vertices :=
        funext e1
      rw [this, ← List.map_map, ← Multiset.map_coe, List.map_cons, ← Multiset.cons_coe]
      congr 2
      unfold key kmerge
      rw [chi_merge (K := K) d.vertices (hx'ε.trans hy'ε.symm)]


end Contract

/-! ### Linear maps given by terms -/

/-- The linear map that sends every diagram to the formal combination of its listed terms. -/
noncomputable def termLin (K : Type*) [Field K] (ts : Diagram Unit → List (ℤ × Diagram Unit)) :
    (Diagram Unit →₀ K) →ₗ[K] (Diagram Unit →₀ K) :=
  Finsupp.linearCombination K fun d => ArrowRel.formalSum K (ts d)

/-- The linear map given by terms sends a diagram to the formal sum of its terms. -/
theorem termLin_single (ts : Diagram Unit → List (ℤ × Diagram Unit)) (d : Diagram Unit) :
    termLin K ts (Finsupp.single d 1) = ArrowRel.formalSum K (ts d) := by
  unfold termLin
  rw [Finsupp.linearCombination_single, one_smul]

/-- The linear map of an operation on diagrams, taken on valid diagrams. -/
noncomputable def opLin (K : Type*) [Field K] (f : Diagram Unit → Diagram Unit) :
    (Diagram Unit →₀ K) →ₗ[K] (Diagram Unit →₀ K) :=
  termLin K fun d => if d.Valid then [(1, f d)] else []

/-- The formal sum of a single diagram with coefficient `1` is that diagram. -/
theorem formalSum_one (d : Diagram Unit) :
    ArrowRel.formalSum K [((1 : ℤ), d)] = Finsupp.single d 1 := by
  unfold ArrowRel.formalSum
  simp

/-- The linear map of an operation sends a valid diagram to its image and any other diagram to
zero. -/
theorem opLin_single (f : Diagram Unit → Diagram Unit) (d : Diagram Unit) :
    opLin K f (Finsupp.single d 1) = if d.Valid then Finsupp.single (f d) 1 else 0 := by
  unfold opLin
  rw [termLin_single]
  split_ifs
  · exact formalSum_one _
  · rfl

/-- An operation on diagrams preserves the subspace `N`. -/
def NPres (K : Type*) [Field K] (f : Diagram Unit → Diagram Unit) : Prop :=
  ∀ x ∈ Nc K, opLin K f x ∈ Nc K

/-- The linear map of a composition of operations is the composition of their linear maps, if the
first operation keeps diagrams valid. -/
theorem opLin_comp {f g : Diagram Unit → Diagram Unit} (hf : ∀ d, d.Valid → (f d).Valid) :
    opLin K (g ∘ f) = (opLin K g).comp (opLin K f) := by
  refine Finsupp.lhom_ext' fun d => LinearMap.ext_ring ?_
  simp only [LinearMap.coe_comp, Function.comp_apply, Finsupp.lsingle_apply, opLin_single]
  by_cases hd : d.Valid
  · rw [if_pos hd, if_pos hd, opLin_single, if_pos (hf d hd)]
  · rw [if_neg hd, if_neg hd, map_zero]

/-- The composition of two operations that preserve `N` preserves `N`, if the first keeps diagrams
valid. -/
theorem NPres.comp {f g : Diagram Unit → Diagram Unit} (hf : NPres K f) (hg : NPres K g)
    (hv : ∀ d, d.Valid → (f d).Valid) : NPres K (g ∘ f) := by
  intro x hx
  rw [opLin_comp hv]
  exact hg _ (hf x hx)

section Contract

variable (i j : ℕ)

/-- Gluing two tangle ends preserves `N`. -/
theorem npres_contract : NPres K (contract i j) := by
  intro x hx
  refine transfer_terms (opLin K (contract i j))
    (fun d => if d.Valid then [(1, contract i j d)] else []) (fun d => termLin_single _ d)
    (fun d hd => if_neg hd)
    (fun d => cApp i j d ∧ ((d.strandInto (End.tangle (cP i j d))).map (key K d.vertices)).map
      (fun k => k.1) = some (End.tangle (cQ i j d)))
    (fun d => cls K (contract i j d))
    (fun θ d => if cApp i j d then
      (match (d.strandInto (End.tangle (cP i j d))).map (key K d.vertices) with
        | some kx => cPb i j θ kx
        | none => θ) else θ)
    ?_ ?_ ?_ ?_ hx
  · intro d hd _ t ht
    rw [if_pos hd, List.mem_singleton] at ht
    rw [ht]
  · intro θ d hd hz
    rw [if_pos hd]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Int.cast_one, one_mul,
      add_zero]
    by_cases happ : cApp i j d
    · obtain ⟨x, y, hx, hy, -, hgen⟩ := contract_spec (K := K) i j hd happ
      have hne : x ≠ y := by
        intro hxy
        refine hz ⟨happ, ?_⟩
        rw [hx, Option.map_some, Option.map_some, hxy]
        exact congrArg some (strandFrom_some hy).2
      rw [if_pos happ, hx, (hgen hne).1 θ]
      rfl
    · rw [if_neg happ, contract_of_not_app i j happ]
  · intro θ d hd hz t ht
    rw [if_pos hd, List.mem_singleton] at ht
    rw [ht]
    obtain ⟨happ, hz⟩ := hz
    obtain ⟨x, y, hx, hy, hloop, -⟩ := contract_spec (K := K) i j hd happ
    rw [hx, Option.map_some, Option.map_some] at hz
    have hxy : x = y := (sep2_of_valid hd).eq_of_start (strandInto_some hx).1 (strandFrom_some hy).1
      ((Option.some.inj hz).trans (strandFrom_some hy).2.symm)
    exact Vc_of_loops θ (hloop hxy)
  · intro d d' hd hd' hc
    have happ : cApp i j d ↔ cApp i j d' := by
      unfold cApp
      rw [ends_congr hc, isOut_congr hd hd' hc, isOut_congr hd hd' hc]
    have hP : cP i j d = cP i j d' := by
      unfold cP
      rw [isOut_congr hd hd' hc]
    have hQ : cQ i j d = cQ i j d' := by
      unfold cQ
      rw [isOut_congr hd hd' hc]
    have hZ : (cApp i j d ∧ ((d.strandInto (End.tangle (cP i j d))).map (key K d.vertices)).map
        (fun k => k.1) = some (End.tangle (cQ i j d))) ↔
        (cApp i j d' ∧ ((d'.strandInto (End.tangle (cP i j d'))).map (key K d'.vertices)).map
        (fun k => k.1) = some (End.tangle (cQ i j d'))) := by
      rw [happ, hP, hQ, strandInto_key_congr hd hd' hc]
    refine ⟨hZ, fun hz => ⟨?_, fun θ => ?_⟩⟩
    · by_cases ha : cApp i j d
      · have ha' := happ.1 ha
        have hz' := fun h => hz (hZ.2 h)
        obtain ⟨x, y, hx, hy, -, hgen⟩ := contract_spec (K := K) i j hd ha
        obtain ⟨x', y', hx', hy', -, hgen'⟩ := contract_spec (K := K) i j hd' ha'
        have hne : x ≠ y := by
          intro hxy
          refine hz ⟨ha, ?_⟩
          rw [hx, Option.map_some, Option.map_some, hxy]
          exact congrArg some (strandFrom_some hy).2
        have hne' : x' ≠ y' := by
          intro hxy
          refine hz' ⟨ha', ?_⟩
          rw [hx', Option.map_some, Option.map_some, hxy]
          exact congrArg some (strandFrom_some hy').2
        have hkx : key K d.vertices x = key K d'.vertices x' := by
          have := strandInto_key_congr hd hd' hc (End.tangle (cP i j d))
          rw [hx, hP, hx'] at this
          exact Option.some.inj this
        have hky : key K d.vertices y = key K d'.vertices y' := by
          have := strandFrom_key_congr hd hd' hc (End.tangle (cQ i j d))
          rw [hy, hQ, hy'] at this
          exact Option.some.inj this
        rw [(hgen hne).2, (hgen' hne').2, ends_congr hc, nv_congr hc, caps_congr hc,
          keys_congr hc, hkx, hky]
      · rw [contract_of_not_app i j ha, contract_of_not_app i j (fun h => ha (happ.2 h))]
        exact hc
    · by_cases ha : cApp i j d
      · rw [if_pos ha, if_pos (happ.1 ha), hP, strandInto_key_congr hd hd' hc]
      · rw [if_neg ha, if_neg (fun h => ha (happ.2 h))]

/-- Gluing `m` pairs of tangle ends, one after the other, preserves `N`. -/
theorem npres_contractLast (n : ℕ) : ∀ m, NPres K (contractLast n m)
  | 0 => by
    have : (contractLast n 0 : Diagram Unit → Diagram Unit) = contract 0 0 := by
      funext d
      exact (contract_of_not_app 0 0 (fun h => h.2.2.1 rfl)).symm
    rw [this]
    exact npres_contract 0 0
  | m + 1 => by
    have : (contractLast n (m + 1) : Diagram Unit → Diagram Unit) =
        contractLast n m ∘ contract (n + m) (n + 2 * m + 1) := rfl
    rw [this]
    exact (npres_contract _ _).comp (npres_contractLast n m) fun d hd => Valid.contract hd _ _

end Contract


/-! ### Disjoint unions -/

section Juxt

/-- The renaming of the ends of the second diagram of a disjoint union. -/
def jSh (n v c : ℕ) : End → End := End.map (· + n) (· + v) (· + c)

/-- The renaming of a strand of the second diagram of a disjoint union. -/
def jmap (n v c m : ℕ) (s : Strand) : Strand :=
  (jSh n v c s.1, s.2.1.map (Mark.map (· + m)), jSh n v c s.2.2)

/-- The strands of a disjoint union are the strands of the first diagram and the renamed strands
of the second. -/
theorem strands_juxt (a b : Diagram Unit) : (juxt a b).strands =
    a.strands ++ b.strands.map (jmap a.ends a.vertices.length a.caps a.chords.length) := rfl

/-- Appending vertices does not change the sign at an end that is not a leg of a new vertex. -/
theorem tau_append_left (va vb : List Bool) {e : End}
    (h : ∀ v l, e = End.leg v l → v < va.length) : tau K (va ++ vb) e = tau K va e := by
  rcases e with i | ⟨v, l⟩ | c
  · rfl
  · change (if (va ++ vb).getD v true then (1 : K) else -1) = if va.getD v true then 1 else -1
    rw [List.getD_append _ _ _ _ (h v l rfl)]
  · rfl

/-- The sign at a renamed end of the second diagram of a disjoint union is its sign in the second
diagram. -/
theorem tau_append_right (va vb : List Bool) (n c : ℕ) (e : End) :
    tau K (va ++ vb) (jSh n va.length c e) = tau K vb e := by
  rcases e with i | ⟨v, l⟩ | c'
  · rfl
  · change (if (va ++ vb).getD (v + va.length) true then (1 : K) else -1) =
      if vb.getD v true then 1 else -1
    rw [List.getD_append_right _ _ _ _ (Nat.le_add_left _ _), Nat.add_sub_cancel]
  · rfl

/-- In a valid diagram the legs at which strands start or stop belong to vertices of the diagram.
-/
theorem leg_lt_of_valid {σ : Type} {d : Diagram σ} (h : d.Valid) {s : Strand} (hs : s ∈ d.strands) :
    (∀ v l, s.1 = End.leg v l → v < d.vertices.length) ∧
      (∀ v l, s.2.2 = End.leg v l → v < d.vertices.length) := by
  constructor
  · intro v l he
    refine lt_of_leg_mem_skeletonEnds (l := l)
      ((h.1.mem_iff).1 (mem_strandEnds.2 ⟨s, hs, Or.inl he⟩))
  · intro v l he
    refine lt_of_leg_mem_skeletonEnds (l := l)
      ((h.1.mem_iff).1 (mem_strandEnds.2 ⟨s, hs, Or.inr he⟩))

/-- The sign of a renamed strand of the second diagram of a disjoint union is its sign in the
second diagram. -/
theorem chi_jmap (va vb : List Bool) (n c m : ℕ) (s : Strand) :
    chi K (va ++ vb) (jmap n va.length c m s) = chi K vb s := by
  unfold chi jmap
  rw [tau_append_right, tau_append_right, wenCount_map]

/-- The key of a renamed strand of the second diagram of a disjoint union is its key in the second
diagram with the ends renamed. -/
theorem key_jmap (va vb : List Bool) (n c m : ℕ) (s : Strand) :
    key K (va ++ vb) (jmap n va.length c m s) = kmap (jSh n va.length c) (key K vb s) := by
  unfold key kmap
  rw [chi_jmap]
  rfl

/-- Appending vertices does not change the sign of a strand whose ends are not legs of the new
vertices. -/
theorem chi_append_left (va vb : List Bool) {s : Strand}
    (h1 : ∀ v l, s.1 = End.leg v l → v < va.length)
    (h2 : ∀ v l, s.2.2 = End.leg v l → v < va.length) :
    chi K (va ++ vb) s = chi K va s := by
  unfold chi
  rw [tau_append_left va vb h1, tau_append_left va vb h2]

/-- A flow along a concatenation of two lists of strands is a flow along both. -/
theorem sflow_append {θ : End → K × K} {vs : List Bool} {L L' : List Strand} :
    SFlow θ vs (L ++ L') ↔ SFlow θ vs L ∧ SFlow θ vs L' :=
  List.forall_mem_append

/-- The weight of a concatenation of two lists of strands is the product of their weights. -/
theorem swt_append (θ : End → K × K) (vs : List Bool) (L L' : List Strand) :
    SWt θ vs (L ++ L') = SWt θ vs L * SWt θ vs L' := by
  unfold SWt
  rw [List.map_append, List.prod_append]

/-- `θ` is a flow along the renamed strands of the second diagram of a disjoint union if and only
if `θ` composed with the renaming is a flow along its strands. -/
theorem sflow_jmap {θ : End → K × K} (va vb : List Bool) (n c m : ℕ) (L : List Strand) :
    SFlow θ (va ++ vb) (L.map (jmap n va.length c m)) ↔ SFlow (θ ∘ jSh n va.length c) vb L := by
  unfold SFlow
  rw [List.forall_mem_map]
  refine forall₂_congr fun s _ => ?_
  rw [chi_jmap]
  rfl

/-- The weight for `θ` of the renamed strands of the second diagram of a disjoint union is their
weight for `θ` composed with the renaming. -/
theorem swt_jmap (θ : End → K × K) (va vb : List Bool) (n c m : ℕ) (L : List Strand) :
    SWt θ (va ++ vb) (L.map (jmap n va.length c m)) = SWt (θ ∘ jSh n va.length c) vb L := by
  unfold SWt
  rw [List.map_map]
  congr 1
  refine List.map_congr_left fun s _ => ?_
  simp only [Function.comp_apply, jmap, tau_append_right, wordWt_map]

/-- The renaming of the ends of the second diagram of a disjoint union sends only legs to legs,
and shifts their vertices. -/
theorem jSh_eq_leg {n v₀ c : ℕ} {e : End} {w : ℕ} {l : Leg} (h : jSh n v₀ c e = End.leg w l) :
    ∃ v', e = End.leg v' l ∧ v' + v₀ = w := by
  rcases e with i | ⟨v', l'⟩ | c'
  · cases h
  · have h' : End.leg (v' + v₀) l' = End.leg w l := h
    obtain ⟨h1, h2⟩ := leg_inj.1 h'
    exact ⟨v', by rw [h2]; rfl, h1⟩
  · cases h

/-- The stops of the renamed strands of the second diagram of a disjoint union are the renamed
stops. -/
theorem stops_jmap (n v c m : ℕ) (L : List Strand) :
    (L.map (jmap n v c m)).map (fun s => s.2.2) = (L.map (fun s => s.2.2)).map (jSh n v c) := by
  rw [List.map_map, List.map_map]
  rfl

/-- The law of Kirchhoff on a disjoint union is the law of Kirchhoff on each of the two diagrams.
-/
theorem kirL_juxt {θ : End → K × K} {a b : Diagram Unit} (ha : a.Valid) :
    KirL θ (a.vertices.length + b.vertices.length)
        (a.strands ++ b.strands.map (jmap a.ends a.vertices.length a.caps a.chords.length)) ↔
      KirL θ a.vertices.length a.strands ∧
        KirL (θ ∘ jSh a.ends a.vertices.length a.caps) b.vertices.length b.strands := by
  have C1 : ∀ v < a.vertices.length,
      (KirAt θ
          (a.strands ++ b.strands.map (jmap a.ends a.vertices.length a.caps a.chords.length)) v ↔
        KirAt θ a.strands v) := by
    intro v hv
    refine kirAt_congr fun l => ⟨?_, rfl⟩
    rw [List.map_append, List.mem_append, stops_jmap]
    constructor
    · rintro (h | h)
      · exact h
      · obtain ⟨e, -, he⟩ := List.mem_map.1 h
        obtain ⟨v', -, hv'⟩ := jSh_eq_leg he
        omega
    · exact fun h => Or.inl h
  have C2 : ∀ v',
      (KirAt θ (a.strands ++ b.strands.map (jmap a.ends a.vertices.length a.caps a.chords.length))
          (v' + a.vertices.length) ↔
        KirAt (θ ∘ jSh a.ends a.vertices.length a.caps) b.strands v') := by
    intro v'
    refine kirAt_congr fun l => ⟨?_, rfl⟩
    rw [List.map_append, List.mem_append, stops_jmap]
    constructor
    · rintro (h | h)
      · obtain ⟨s, hs, he⟩ := List.mem_map.1 h
        have := (leg_lt_of_valid ha hs).2 _ _ he
        omega
      · obtain ⟨e, hem, he⟩ := List.mem_map.1 h
        obtain ⟨v'', rfl, hv''⟩ := jSh_eq_leg he
        have : v'' = v' := by omega
        rwa [this] at hem
    · exact fun h => Or.inr (List.mem_map.2 ⟨_, h, rfl⟩)
  constructor
  · intro H
    exact ⟨fun v hv => (C1 v hv).1 (H v (by omega)), fun v' hv' => (C2 v').1 (H _ (by omega))⟩
  · rintro ⟨H1, H2⟩ v hv
    by_cases hva : v < a.vertices.length
    · exact (C1 v hva).2 (H1 v hva)
    · have : v = (v - a.vertices.length) + a.vertices.length := by omega
      rw [this]
      exact (C2 _).2 (H2 _ (by omega))

open Classical in
/-- The weight of a disjoint union of two valid diagrams is the product of their weights. -/
theorem Vc_juxt (θ : End → K × K) {a b : Diagram Unit} (ha : a.Valid) (hb : b.Valid) :
    Vc θ (juxt a b) = Vc θ a * Vc (θ ∘ jSh a.ends a.vertices.length a.caps) b := by
  have hsa : ∀ s ∈ a.strands, chi K (a.vertices ++ b.vertices) s = chi K a.vertices s :=
    fun s hs => chi_append_left _ _ (leg_lt_of_valid ha hs).1 (leg_lt_of_valid ha hs).2
  have hf : SFlow θ (a.vertices ++ b.vertices) a.strands ↔ SFlow θ a.vertices a.strands := by
    unfold SFlow
    refine forall₂_congr fun s hs => ?_
    rw [hsa s hs]
  have hw : SWt θ (a.vertices ++ b.vertices) a.strands = SWt θ a.vertices a.strands := by
    unfold SWt
    congr 1
    refine List.map_congr_left fun s hs => ?_
    rw [tau_append_left _ _ (leg_lt_of_valid ha hs).1]
  have hiff : ((juxt a b).Valid ∧ CapL θ (juxt a b).caps ∧ (juxt a b).loops = [] ∧
      KirL θ (juxt a b).vertices.length (juxt a b).strands ∧
      SFlow θ (juxt a b).vertices (juxt a b).strands) ↔
      (a.Valid ∧ CapL θ a.caps ∧ a.loops = [] ∧ KirL θ a.vertices.length a.strands ∧
        SFlow θ a.vertices a.strands) ∧
      (b.Valid ∧ CapL (θ ∘ jSh a.ends a.vertices.length a.caps) b.caps ∧ b.loops = [] ∧
        KirL (θ ∘ jSh a.ends a.vertices.length a.caps) b.vertices.length b.strands ∧
        SFlow (θ ∘ jSh a.ends a.vertices.length a.caps) b.vertices b.strands) := by
    have h1 : CapL θ (juxt a b).caps ↔
        CapL θ a.caps ∧ CapL (θ ∘ jSh a.ends a.vertices.length a.caps) b.caps :=
      capL_add θ a.caps b.caps fun _ => rfl
    have h2 : (juxt a b).loops = [] ↔ a.loops = [] ∧ b.loops = [] := by
      change a.loops ++ b.loops.map _ = [] ↔ _
      rw [List.append_eq_nil_iff, List.map_eq_nil_iff]
    have h3 : (juxt a b).vertices.length = a.vertices.length + b.vertices.length :=
      List.length_append
    have h4 : (juxt a b).vertices = a.vertices ++ b.vertices := rfl
    rw [h1, h2, h3, h4, strands_juxt, kirL_juxt ha, sflow_append, hf, sflow_jmap]
    simp only [iff_true_intro (Valid.juxt ha hb), iff_true_intro ha, iff_true_intro hb, true_and]
    tauto
  have hwt : SWt θ (juxt a b).vertices (juxt a b).strands =
      SWt θ a.vertices a.strands *
        SWt (θ ∘ jSh a.ends a.vertices.length a.caps) b.vertices b.strands := by
    have h4 : (juxt a b).vertices = a.vertices ++ b.vertices := rfl
    rw [h4, strands_juxt, swt_append, hw, swt_jmap]
  unfold Vc
  rw [hwt]
  by_cases hA : a.Valid ∧ CapL θ a.caps ∧ a.loops = [] ∧ KirL θ a.vertices.length a.strands ∧
      SFlow θ a.vertices a.strands
  · by_cases hB : b.Valid ∧ CapL (θ ∘ jSh a.ends a.vertices.length a.caps) b.caps ∧
        b.loops = [] ∧
        KirL (θ ∘ jSh a.ends a.vertices.length a.caps) b.vertices.length b.strands ∧
        SFlow (θ ∘ jSh a.ends a.vertices.length a.caps) b.vertices b.strands
    · rw [if_pos (hiff.2 ⟨hA, hB⟩), if_pos hA, if_pos hB]
    · rw [if_neg (fun h => hB (hiff.1 h).2), if_neg hB, mul_zero]
  · rw [if_neg (fun h => hA (hiff.1 h).1), if_neg hA, zero_mul]

/-- The class of a disjoint union. -/
theorem cls_juxt {a b : Diagram Unit} (ha : a.Valid) :
    cls K (juxt a b) = (a.ends + b.ends, a.vertices.length + b.vertices.length, a.caps + b.caps,
      ((a.strands.map (key K a.vertices) : List _) : Multiset (End × K × End)) +
        Multiset.map (kmap (jSh a.ends a.vertices.length a.caps))
          ((b.strands.map (key K b.vertices) : List _) : Multiset (End × K × End))) := by
  refine Prod.ext rfl (Prod.ext List.length_append (Prod.ext rfl ?_))
  have h4 : (juxt a b).vertices = a.vertices ++ b.vertices := rfl
  dsimp only [cls]
  rw [h4, strands_juxt, List.map_append, ← Multiset.coe_add, Multiset.map_coe, List.map_map,
    List.map_map]
  congr 2
  · refine List.map_congr_left fun s hs => ?_
    unfold key
    rw [chi_append_left _ _ (leg_lt_of_valid ha hs).1 (leg_lt_of_valid ha hs).2]
  · refine List.map_congr_left fun s _ => ?_
    exact key_jmap _ _ _ _ _ _


/-- The linear map given by terms is zero if no diagram has a term. -/
theorem termLin_eq_zero {ts : Diagram Unit → List (ℤ × Diagram Unit)} (h : ∀ d, ts d = []) :
    termLin K ts = 0 := by
  refine Finsupp.lhom_ext' fun d => LinearMap.ext_ring ?_
  simp only [LinearMap.coe_comp, Function.comp_apply, Finsupp.lsingle_apply, termLin_single,
    LinearMap.zero_apply, h d]
  rfl

open Classical in
/-- The disjoint union with a diagram on the left preserves `N`. -/
theorem juxt_left_mem (a : Diagram Unit) {x : Diagram Unit →₀ K} (hx : x ∈ Nc K) :
    termLin K (fun b => if a.Valid ∧ b.Valid then [(1, juxt a b)] else []) x ∈ Nc K := by
  by_cases ha : a.Valid
  · refine transfer _ (fun θ C => ?_) hx
    refine ⟨fun c => ((a.ends + c.1, a.vertices.length + c.2.1, a.caps + c.2.2.1,
        ((a.strands.map (key K a.vertices) : List _) : Multiset (End × K × End)) +
          Multiset.map (kmap (jSh a.ends a.vertices.length a.caps)) c.2.2.2) : Cls K) = C,
      fun _ => Vc θ a, fun _ => θ ∘ jSh a.ends a.vertices.length a.caps, fun d => ?_⟩
    rw [termLin_single, fnc_formalSum]
    by_cases hd : d.Valid
    · rw [if_pos ⟨ha, hd⟩]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Int.cast_one, one_mul,
        add_zero]
      rw [cls_juxt ha, Vc_juxt θ ha hd]
      rfl
    · rw [if_neg (fun h => hd h.2), Vc_of_not_valid _ hd, mul_zero, ite_self]
      rfl
  · rw [termLin_eq_zero (fun d => if_neg (fun h => ha h.1))]
    exact Submodule.zero_mem _

open Classical in
/-- The disjoint union with a diagram on the right preserves `N`. -/
theorem juxt_right_mem (a : Diagram Unit) {x : Diagram Unit →₀ K} (hx : x ∈ Nc K) :
    termLin K (fun d => if d.Valid ∧ a.Valid then [(1, juxt d a)] else []) x ∈ Nc K := by
  by_cases ha : a.Valid
  · refine transfer _ (fun θ C => ?_) hx
    refine ⟨fun c => ((c.1 + a.ends, c.2.1 + a.vertices.length, c.2.2.1 + a.caps,
        c.2.2.2 + Multiset.map (kmap (jSh c.1 c.2.1 c.2.2.1))
          ((a.strands.map (key K a.vertices) : List _) : Multiset (End × K × End))) : Cls K) = C,
      fun c => Vc (θ ∘ jSh c.1 c.2.1 c.2.2.1) a, fun _ => θ, fun d => ?_⟩
    rw [termLin_single, fnc_formalSum]
    by_cases hd : d.Valid
    · rw [if_pos ⟨hd, ha⟩]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Int.cast_one, one_mul,
        add_zero]
      rw [cls_juxt hd, Vc_juxt θ hd ha, mul_comm]
      rfl
    · rw [if_neg (fun h => hd h.1), Vc_of_not_valid _ hd, mul_zero, ite_self]
      rfl
  · rw [termLin_eq_zero (fun d => if_neg (fun h => ha h.2))]
    exact Submodule.zero_mem _

/-- The empty formal sum is zero. -/
theorem formalSum_nil : ArrowRel.formalSum K [] = 0 := rfl

open Classical in
/-- The part of a combination on the diagrams with a property that depends on the class
only. -/
theorem restrict_mem (B : Diagram Unit → Prop) [DecidablePred B]
    (hB : ∀ d d', d.Valid → d'.Valid → cls K d = cls K d' → (B d ↔ B d'))
    {x : Diagram Unit →₀ K} (hx : x ∈ Nc K) :
    termLin K (fun d => if d.Valid ∧ B d then [(1, d)] else []) x ∈ Nc K := by
  refine transfer _ (fun θ C => ?_) hx
  refine ⟨fun c => c = C ∧ ∃ d, d.Valid ∧ cls K d = c ∧ B d, fun _ => 1, fun _ => θ,
    fun d => ?_⟩
  rw [termLin_single, fnc_formalSum]
  by_cases hd : d.Valid
  · by_cases hb : B d
    · rw [if_pos ⟨hd, hb⟩]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Int.cast_one, one_mul,
        add_zero]
      by_cases hc : cls K d = C
      · rw [if_pos hc, if_pos ⟨hc, d, hd, rfl, hb⟩]
      · rw [if_neg hc, if_neg (fun h => hc h.1)]
    · rw [if_neg (fun h => hb h.2), if_neg]
      · rfl
      · rintro ⟨-, d', hd', hc', hb'⟩
        exact hb ((hB d' d hd' hd hc').1 hb')
  · rw [if_neg (fun h => hd h.1), Vc_of_not_valid _ hd, mul_zero, ite_self]
    rfl

/-- If an operation preserves `N`, so does the operation applied only to the diagrams with a
property that depends on the class alone. -/
theorem NPres.ite {f : Diagram Unit → Diagram Unit} (hf : NPres K f) (B : Diagram Unit → Prop)
    [DecidablePred B]
    (hB : ∀ d d', d.Valid → d'.Valid → cls K d = cls K d' → (B d ↔ B d')) :
    NPres K (fun d => if B d then f d else d) := by
  intro x hx
  have : opLin K (fun d => if B d then f d else d) =
      (opLin K f).comp (termLin K (fun d => if d.Valid ∧ B d then [(1, d)] else [])) +
        termLin K (fun d => if d.Valid ∧ ¬ B d then [(1, d)] else []) := by
    refine Finsupp.lhom_ext' fun d => LinearMap.ext_ring ?_
    change opLin K _ (Finsupp.single d 1) =
      opLin K f (termLin K _ (Finsupp.single d 1)) + termLin K _ (Finsupp.single d 1)
    rw [opLin_single, termLin_single, termLin_single]
    by_cases hd : d.Valid
    · by_cases hb : B d
      · rw [if_pos hd, if_pos hb, if_pos ⟨hd, hb⟩, if_neg (fun h => h.2 hb), formalSum_one,
          opLin_single, if_pos hd, formalSum_nil, add_zero]
      · rw [if_pos hd, if_neg hb, if_neg (fun h => hb h.2), if_pos ⟨hd, hb⟩, formalSum_one,
          formalSum_nil, map_zero, zero_add]
    · rw [if_neg hd, if_neg (fun h => hd h.1), if_neg (fun h => hd h.1), formalSum_nil,
        map_zero, add_zero]
  rw [this]
  refine Submodule.add_mem _ (hf _ (restrict_mem B hB hx)) (restrict_mem (fun d => ¬ B d) ?_ hx)
  intro d d' hd hd' hc
  exact not_congr (hB d d' hd hd' hc)

/-- The disjoint union with a valid diagram on the left preserves `N`. -/
theorem npres_juxt {a : Diagram Unit} (ha : a.Valid) : NPres K (juxt a) := by
  intro x hx
  have : opLin K (juxt a) =
      termLin K (fun b => if a.Valid ∧ b.Valid then [(1, juxt a b)] else []) := by
    unfold opLin
    congr 1
    funext b
    by_cases hb : b.Valid
    · rw [if_pos hb, if_pos ⟨ha, hb⟩]
    · rw [if_neg hb, if_neg (fun h => hb h.2)]
  rw [this]
  exact juxt_left_mem a hx

/-- The action of a wiring diagram preserves `N`. -/
theorem npres_rewire {ins : List (List Bool)} {out : List Bool} (D : WiringDiagram ins out) :
    NPres K (rewire D) := by
  have hv : (ofWiring D : Diagram Unit).Valid := valid_ofWiring D
  have h1 : NPres K (contractLast out.length ins.flatten.length ∘ juxt (ofWiring D)) :=
    (npres_juxt hv).comp (npres_contractLast _ _) fun d hd => Valid.juxt hv hd
  have h2 := h1.ite (fun d => d.boundary = ins.flatten) (by
    intro d d' hd hd' hc
    unfold boundary
    rw [ends_congr hc]
    have : ∀ i, d.isOut (End.tangle i) = d'.isOut (End.tangle i) :=
      fun i => isOut_congr hd hd' hc _
    simp only [this])
  exact h2

end Juxt


/-! ### Further tools -/

/-- The law of Kirchhoff at two vertices is the same condition if the signed values at the
corresponding legs agree. -/
theorem kirAt_congr' {θ θ' : End → K × K} {L L' : List Strand} {v v' : ℕ}
    (h : ∀ l : Fin 3, (if End.leg v l ∈ L.map (fun s => s.2.2) then (1 : K) else -1) •
      θ (End.leg v l) = (if End.leg v' l ∈ L'.map (fun s => s.2.2) then (1 : K) else -1) •
      θ' (End.leg v' l)) :
    KirAt θ L v ↔ KirAt θ' L' v' := by
  unfold KirAt
  simp only [h]

open Classical in
/-- The weights of two diagrams, for two pairs of functions, differ by the factor `c` if all the
conditions in the definition of the weight agree and the weights of their strands differ by the
factor `c`. -/
theorem Vc_congr_mul {θ θ' : End → K × K} {d d' : Diagram Unit} (c : K) (hv : d.Valid ↔ d'.Valid)
    (hc : CapL θ d.caps ↔ CapL θ' d'.caps) (hl : d.loops = [] ↔ d'.loops = [])
    (hk : KirL θ d.vertices.length d.strands ↔ KirL θ' d'.vertices.length d'.strands)
    (hf : SFlow θ d.vertices d.strands ↔ SFlow θ' d'.vertices d'.strands)
    (hw : d'.loops = [] → SFlow θ' d'.vertices d'.strands →
      SWt θ d.vertices d.strands = c * SWt θ' d'.vertices d'.strands) :
    Vc θ d = c * Vc θ' d' := by
  unfold Vc
  have hiff := and_congr hv (and_congr hc (and_congr hl (and_congr hk hf)))
  by_cases h : d'.Valid ∧ CapL θ' d'.caps ∧ d'.loops = [] ∧
      KirL θ' d'.vertices.length d'.strands ∧ SFlow θ' d'.vertices d'.strands
  · rw [if_pos h, if_pos (hiff.2 h), hw h.2.2.1 h.2.2.2.2]
  · rw [if_neg h, if_neg (fun h' => h (hiff.1 h')), mul_zero]

/-- The sign of a strand squares to `1`. -/
theorem chi_mul_self (vs : List Bool) (s : Strand) : chi K vs s * chi K vs s = 1 := by
  unfold chi
  have h1 := tau_mul_self (K := K) vs s.1
  have h2 := tau_mul_self (K := K) vs s.2.2
  have h3 := neg_one_pow_mul_self K (wenCount s.2.1)
  linear_combination ((-1) ^ wenCount s.2.1 * (-1) ^ wenCount s.2.1 * tau K vs s.2.2 *
    tau K vs s.2.2) * h1 + ((-1) ^ wenCount s.2.1 * (-1) ^ wenCount s.2.1) * h2 + h3

/-- In a valid diagram the strand at an end is the strand that starts or stops there. -/
theorem strandAt_eq_some {σ : Type} {d : Diagram σ} (hd : d.Valid) {x : Strand} {ε : End}
    (hx : x ∈ d.strands) (h : x.1 = ε ∨ x.2.2 = ε) : d.strandAt ε = some x := by
  unfold strandAt
  refine find?_eq_some_of_unique hx (by simpa using h) fun y hy hp => ?_
  have hp' : y.1 = ε ∨ y.2.2 = ε := by simpa using hp
  rcases hp' with hp' | hp' <;> rcases h with h | h
  · exact (sep2_of_valid hd).eq_of_start hy hx (hp'.trans h.symm)
  · exact absurd (hp'.trans h.symm) (start_ne_stop_of_valid hd hy hx)
  · exact absurd (h.trans hp'.symm) (start_ne_stop_of_valid hd hx hy)
  · exact (sep2_of_valid hd).eq_of_stop hy hx (hp'.trans h.symm)

/-- The strand at an end is a strand of the diagram and starts or stops at that end. -/
theorem strandAt_some {σ : Type} {d : Diagram σ} {x : Strand} {ε : End}
    (h : d.strandAt ε = some x) : x ∈ d.strands ∧ (x.1 = ε ∨ x.2.2 = ε) :=
  ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩

/-- If two diagrams are in the same class and one has a strand at an end, the other, if valid, has
a strand at that end with the same key. -/
theorem strandAt_of_cls {d d' : Diagram Unit} (hd' : d'.Valid) (h : cls K d = cls K d')
    {ε : End} {x : Strand} (hx : d.strandAt ε = some x) :
    ∃ x', d'.strandAt ε = some x' ∧ key K d'.vertices x' = key K d.vertices x := by
  obtain ⟨hm, he⟩ := strandAt_some hx
  obtain ⟨x', hx', hk⟩ := exists_of_cls h hm
  refine ⟨x', strandAt_eq_some hd' hx' ?_, hk⟩
  have h1 : x'.1 = x.1 := congrArg (fun k => k.1) hk
  have h2 : x'.2.2 = x.2.2 := congrArg (fun k => k.2.2) hk
  rw [h1, h2]
  exact he

/-- In two valid diagrams of the same class the strands at an end have the same key. -/
theorem strandAt_key_congr {d d' : Diagram Unit} (hd : d.Valid) (hd' : d'.Valid)
    (h : cls K d = cls K d') (ε : End) :
    (d.strandAt ε).map (key K d.vertices) = (d'.strandAt ε).map (key K d'.vertices) := by
  cases hx : d.strandAt ε with
  | none =>
    cases hx' : d'.strandAt ε with
    | none => rfl
    | some x' =>
      obtain ⟨x, hx2, -⟩ := strandAt_of_cls hd h.symm hx'
      rw [hx] at hx2
      cases hx2
  | some x =>
    obtain ⟨x', hx', hk⟩ := strandAt_of_cls hd' h hx
    rw [hx', Option.map_some, Option.map_some, hk]

/-- The strands of a valid diagram are pairwise different. -/
theorem nodup_strands_of_valid {σ : Type} {d : Diagram σ} (hd : d.Valid) : d.strands.Nodup :=
  List.Nodup.of_map _ (sep2_of_valid hd).1

/-- In a valid diagram the ends of a strand are not ends of the other strands. -/
theorem ends_erase_of_valid {σ : Type} {d : Diagram σ} (hd : d.Valid) {s : Strand}
    (hs : s ∈ d.strands) :
    s.1 ≠ s.2.2 ∧ ∀ t ∈ d.strands.erase s,
      t.1 ≠ s.1 ∧ t.1 ≠ s.2.2 ∧ t.2.2 ≠ s.1 ∧ t.2.2 ≠ s.2.2 := by
  refine ⟨start_ne_stop_of_valid hd hs hs, fun t ht => ?_⟩
  obtain ⟨hne, htm⟩ := (List.Nodup.mem_erase_iff (nodup_strands_of_valid hd)).1 ht
  refine ⟨fun h => hne ((sep2_of_valid hd).eq_of_start htm hs h),
    start_ne_stop_of_valid hd htm hs, fun h => start_ne_stop_of_valid hd hs htm h.symm,
    fun h => hne ((sep2_of_valid hd).eq_of_stop htm hs h)⟩

open Classical in
/-- Removing a strand of a list removes its key from the multiset of the keys. -/
theorem keys_erase {vs : List Bool} {L : List Strand} {s : Strand} (hs : s ∈ L) :
    (((L.erase s).map (key K vs) : List _) : Multiset (End × K × End)) =
      ((L.map (key K vs) : List _) : Multiset (End × K × End)).erase (key K vs s) := by
  have : ((L.map (key K vs) : List _) : Multiset (End × K × End)) =
      key K vs s ::ₘ (((L.erase s).map (key K vs) : List _) : Multiset (End × K × End)) := by
    rw [Multiset.cons_coe, Multiset.coe_eq_coe]
    exact (List.perm_cons_erase hs).map _
  rw [this, Multiset.erase_cons_head]

end ArrowFlow

end WFoamB
