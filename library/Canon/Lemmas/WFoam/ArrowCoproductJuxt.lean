import Canon.Lemmas.WFoam.ArrowCoproductOps

/-!
# The coproduct of arrow diagrams and disjoint unions

The coproduct of the disjoint union of two arrow diagrams is the product of their coproducts:
a set of arrows of the disjoint union is a set of arrows of the first diagram together with a
set of arrows of the second. Hence the formal combinations of arrow diagrams on which every
part of the coproduct vanishes form a subspace that is stable under disjoint union with valid
diagrams, under the wiring diagrams and under the auxiliary operations
(`WFoamB.ArrowSpace.stable_iInf_ker_splitLin`).
-/

namespace WFoamB

open Diagram TensorProduct

namespace Mark

/-- On a word all of whose arrow ends belong to arrows with numbers below `n`, the restriction
depends only on the part of the list of removed arrows and of the renaming below `n`. -/
theorem restrict_congr_of_lt {n : ℕ} {cs cs₁ : List ℕ} {g f : ℕ → ℕ}
    (hcs : ∀ c < n, (c ∈ cs ↔ c ∈ cs₁)) (hg : ∀ c < n, g c = f c) {w : List Mark}
    (hw : ∀ x ∈ w, ∀ c, x.chord = some c → c < n) :
    Mark.restrict cs g w = Mark.restrict cs₁ f w := by
  unfold Mark.restrict
  have h1 : w.filter (Mark.survives cs) = w.filter (Mark.survives cs₁) := by
    refine List.filter_congr fun x hx => ?_
    rcases ArrowFlow.mark_cases x with ⟨c, rfl⟩ | ⟨c, rfl⟩ | rfl
    · have hc := hw _ hx c rfl
      simp [hcs c hc]
    · have hc := hw _ hx c rfl
      simp [hcs c hc]
    · simp
  rw [h1]
  refine List.map_congr_left fun x hx => ?_
  have hx' := (List.mem_filter.1 hx).1
  rcases ArrowFlow.mark_cases x with ⟨c, rfl⟩ | ⟨c, rfl⟩ | rfl
  · exact congrArg Mark.over (hg c (hw _ hx' c rfl))
  · exact congrArg Mark.under (hg c (hw _ hx' c rfl))
  · rfl

/-- On a word all of whose arrow ends belong to arrows with numbers below `n`, shifted by `m`,
the restriction is the shifted restriction for the shifted list of removed arrows. -/
theorem restrict_map_add {n m k : ℕ} {cs cs₂ : List ℕ} {g f : ℕ → ℕ}
    (hcs : ∀ c < n, (c + m ∈ cs ↔ c ∈ cs₂)) (hg : ∀ c < n, g (c + m) = f c + k) {w : List Mark}
    (hw : ∀ x ∈ w, ∀ c, x.chord = some c → c < n) :
    Mark.restrict cs g (w.map (Mark.map (· + m))) =
      (Mark.restrict cs₂ f w).map (Mark.map (· + k)) := by
  unfold Mark.restrict
  rw [List.filter_map, List.map_map, List.map_map]
  have h1 : w.filter (Mark.survives cs ∘ Mark.map (· + m)) = w.filter (Mark.survives cs₂) := by
    refine List.filter_congr fun x hx => ?_
    rcases ArrowFlow.mark_cases x with ⟨c, rfl⟩ | ⟨c, rfl⟩ | rfl
    · have hc := hw _ hx c rfl
      simp only [Function.comp_apply]
      show Mark.survives cs (Mark.over (c + m)) = _
      simp [hcs c hc]
    · have hc := hw _ hx c rfl
      simp only [Function.comp_apply]
      show Mark.survives cs (Mark.under (c + m)) = _
      simp [hcs c hc]
    · simp only [Function.comp_apply]
      show Mark.survives cs Mark.wen = _
      simp
  rw [h1]
  refine List.map_congr_left fun x hx => ?_
  have hx' := (List.mem_filter.1 hx).1
  rcases ArrowFlow.mark_cases x with ⟨c, rfl⟩ | ⟨c, rfl⟩ | rfl
  · exact congrArg Mark.over (hg c (hw _ hx' c rfl))
  · exact congrArg Mark.under (hg c (hw _ hx' c rfl))
  · rfl

end Mark

namespace ArrowSpace

variable (K : Type*) [Field K] (o : Bool)

/-- The disjoint union of two valid diagrams, as a formal combination. -/
theorem juxtLin_single_single_of_valid {a b : Diagram Unit} (ha : a.Valid) (hb : b.Valid)
    (c c' : K) : juxtLin K (Finsupp.single a c) (Finsupp.single b c') =
      Finsupp.single (Diagram.juxt a b) (c * c') := by
  unfold juxtLin
  rw [Finsupp.linearCombination_single, LinearMap.smul_apply, Finsupp.linearCombination_single]
  unfold juxtTerms
  rw [if_pos ⟨ha, hb⟩, formalSum_singleton, Int.cast_one, smul_smul, Finsupp.smul_single,
    smul_eq_mul, mul_one]

/-- The disjoint union with a diagram that is not valid on the left is zero. -/
theorem juxtLin_single_of_not_valid_left {a : Diagram Unit} (ha : ¬ a.Valid) (c : K)
    (y : Diagram Unit →₀ K) : juxtLin K (Finsupp.single a c) y = 0 := by
  unfold juxtLin
  rw [Finsupp.linearCombination_single, LinearMap.smul_apply]
  have h : (Finsupp.linearCombination K fun b => ArrowRel.formalSum K (juxtTerms a b)) = 0 := by
    refine Finsupp.lhom_ext fun b k => ?_
    rw [Finsupp.linearCombination_single]
    unfold juxtTerms
    rw [if_neg fun h => ha h.1, ArrowFlow.formalSum_nil, smul_zero, LinearMap.zero_apply]
  rw [h, LinearMap.zero_apply, smul_zero]

/-- The disjoint union with a diagram that is not valid on the right is zero. -/
theorem juxtLin_single_of_not_valid_right {b : Diagram Unit} (hb : ¬ b.Valid) (c : K)
    (x : Diagram Unit →₀ K) : juxtLin K x (Finsupp.single b c) = 0 := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, LinearMap.add_apply, hf, hg, add_zero]
  | single a k =>
    unfold juxtLin
    rw [Finsupp.linearCombination_single, LinearMap.smul_apply,
      Finsupp.linearCombination_single]
    unfold juxtTerms
    rw [if_neg fun h => hb h.2, ArrowFlow.formalSum_nil, smul_zero, smul_zero]

/-- The disjoint union of the classes of two valid diagrams. -/
theorem juxt_of {a b : Diagram Unit} (ha : a.Valid) (hb : b.Valid) :
    juxt K o (of K o a) (of K o b) = of K o (Diagram.juxt a b) := by
  unfold of
  rw [juxt_mk, juxtLin_single_single_of_valid K ha hb, mul_one]

/-- Removing arrows from the disjoint union of two valid diagrams gives, in the space of arrow
diagrams, the disjoint union of the two diagrams with the corresponding arrows removed. -/
theorem of_removeChords_juxt {a b : Diagram Unit} (ha : a.Valid) (hb : b.Valid)
    (cs cs₁ cs₂ : List ℕ) (h1 : ∀ c < a.chords.length, (c ∈ cs ↔ c ∈ cs₁))
    (h2 : ∀ c < b.chords.length, (c + a.chords.length ∈ cs ↔ c ∈ cs₂)) :
    of K o (removeChords cs (Diagram.juxt a b)) =
      of K o (Diagram.juxt (removeChords cs₁ a) (removeChords cs₂ b)) := by
  obtain ⟨f₁, hf₁⟩ := removeChords_eq cs₁ a
  obtain ⟨f₂, hf₂⟩ := removeChords_eq cs₂ b
  have hva := ArrowFlow.valid_removeChords ha cs₁
  have hvb := ArrowFlow.valid_removeChords hb cs₂
  have hv : (Diagram.juxt (removeChords cs₁ a) (removeChords cs₂ b)).Valid :=
    (valid_juxt_iff_right hva _).2 hvb
  have hab : (Diagram.juxt a b).Valid := (valid_juxt_iff_right ha _).2 hb
  have key : ∀ ca cb : List Unit,
      Diagram.juxt ((a.mapWords (Mark.restrict cs₁ f₁)).setChords ca)
        ((b.mapWords (Mark.restrict cs₂ f₂)).setChords cb) =
      ((Diagram.juxt a b).mapWords (Mark.restrict cs (fun c =>
        if c < a.chords.length then f₁ c else f₂ (c - a.chords.length) + ca.length))).setChords
        (ca ++ cb) := by
    intro ca cb
    have hwa : ∀ w ∈ a.words, ∀ x ∈ w, ∀ c, x.chord = some c → c < a.chords.length :=
      fun w hw x hx c hc => ha.chord_lt (mem_marks_of_mem_words hw hx) hc
    have hwb : ∀ w ∈ b.words, ∀ x ∈ w, ∀ c, x.chord = some c → c < b.chords.length :=
      fun w hw x hx c hc => hb.chord_lt (mem_marks_of_mem_words hw hx) hc
    have W1 : ∀ w ∈ a.words, Mark.restrict cs₁ f₁ w = Mark.restrict cs (fun c =>
        if c < a.chords.length then f₁ c else f₂ (c - a.chords.length) + ca.length) w :=
      fun w hw => (Mark.restrict_congr_of_lt h1 (fun c hc => if_pos hc) (hwa w hw)).symm
    have W2 : ∀ w ∈ b.words, (Mark.restrict cs₂ f₂ w).map (Mark.map (· + ca.length)) =
        Mark.restrict cs (fun c =>
          if c < a.chords.length then f₁ c else f₂ (c - a.chords.length) + ca.length)
          (w.map (Mark.map (· + a.chords.length))) :=
      fun w hw => (Mark.restrict_map_add h2 (fun c _ => by
        rw [if_neg (by omega), Nat.add_sub_cancel]) (hwb w hw)).symm
    have hS : (a.strands.map fun s : Strand => (s.1, Mark.restrict cs₁ f₁ s.2.1, s.2.2)) ++
        (b.strands.map fun s : Strand => (s.1, Mark.restrict cs₂ f₂ s.2.1, s.2.2)).map
          (fun s : Strand => (End.map (· + a.ends) (· + a.vertices.length) (· + a.caps) s.1,
            s.2.1.map (Mark.map (· + ca.length)),
            End.map (· + a.ends) (· + a.vertices.length) (· + a.caps) s.2.2)) =
        (a.strands ++ b.strands.map fun s : Strand =>
          (End.map (· + a.ends) (· + a.vertices.length) (· + a.caps) s.1,
            s.2.1.map (Mark.map (· + a.chords.length)),
            End.map (· + a.ends) (· + a.vertices.length) (· + a.caps) s.2.2)).map
          (fun s : Strand => (s.1, Mark.restrict cs (fun c =>
            if c < a.chords.length then f₁ c else f₂ (c - a.chords.length) + ca.length) s.2.1,
            s.2.2)) := by
      rw [List.map_append, List.map_map, List.map_map]
      congr 1
      · exact List.map_congr_left fun s hs => by
          rw [W1 s.2.1 (List.mem_append_left _ (List.mem_map.2 ⟨s, hs, rfl⟩))]
      · exact List.map_congr_left fun s hs => by
          simp only [Function.comp_apply]
          rw [W2 s.2.1 (List.mem_append_left _ (List.mem_map.2 ⟨s, hs, rfl⟩))]
    have hL : a.loops.map (Mark.restrict cs₁ f₁) ++
        (b.loops.map (Mark.restrict cs₂ f₂)).map (fun w => w.map (Mark.map (· + ca.length))) =
        (a.loops ++ b.loops.map fun w => w.map (Mark.map (· + a.chords.length))).map
          (Mark.restrict cs (fun c =>
            if c < a.chords.length then f₁ c else f₂ (c - a.chords.length) + ca.length)) := by
      rw [List.map_append, List.map_map, List.map_map]
      congr 1
      · exact List.map_congr_left fun w hw => W1 w (List.mem_append_right _ hw)
      · exact List.map_congr_left fun w hw => by
          simp only [Function.comp_apply]
          rw [W2 w (List.mem_append_right _ hw)]
    unfold Diagram.juxt mapWords setChords setStrands setLoops
    simp only [strands_mk, loops_mk, ends_mk, vertices_mk, caps_mk, chords_mk]
    rw [hS, hL]
  have e := key (removeChords cs₁ a).chords (removeChords cs₂ b).chords
  rw [← hf₁, ← hf₂] at e
  exact (of_eq_of_restrict o hab hv cs _ e).symm

/-- The term of the coproduct of the disjoint union of two valid diagrams for the set of arrows
made of a set `S₁` of arrows of the first diagram and a set `S₂` of arrows of the second. -/
theorem splitTerm_juxt {a b : Diagram Unit} (ha : a.Valid) (hb : b.Valid) {S₁ S₂ : Finset ℕ}
    (hS₁ : S₁ ⊆ Finset.range a.chords.length) :
    splitTerm K o (Diagram.juxt a b) (S₁ ∪ S₂.image (· + a.chords.length)) =
      juxt K o (of K o (a.removeChords ((List.range a.chords.length).filter fun c => c ∉ S₁)))
          (of K o (b.removeChords ((List.range b.chords.length).filter fun c => c ∉ S₂))) ⊗ₜ[K]
        juxt K o (of K o (a.removeChords ((List.range a.chords.length).filter fun c => c ∈ S₁)))
          (of K o (b.removeChords ((List.range b.chords.length).filter fun c => c ∈ S₂))) := by
  have mem1 : ∀ c < a.chords.length,
      (c ∈ S₁ ∪ S₂.image (· + a.chords.length) ↔ c ∈ S₁) := by
    intro c hc
    rw [Finset.mem_union, Finset.mem_image]
    exact ⟨fun h => h.elim id fun ⟨y, _, hy⟩ => absurd hy (by omega), Or.inl⟩
  have mem2 : ∀ c, (c + a.chords.length ∈ S₁ ∪ S₂.image (· + a.chords.length) ↔ c ∈ S₂) := by
    intro c
    rw [Finset.mem_union, Finset.mem_image]
    constructor
    · rintro (h | ⟨y, hy, e⟩)
      · exact absurd (Finset.mem_range.1 (hS₁ h)) (by omega)
      · have : y = c := by omega
        rwa [this] at hy
    · exact fun h => Or.inr ⟨c, h, rfl⟩
  unfold splitTerm
  rw [juxt_of K o (ArrowFlow.valid_removeChords ha _) (ArrowFlow.valid_removeChords hb _),
    juxt_of K o (ArrowFlow.valid_removeChords ha _) (ArrowFlow.valid_removeChords hb _)]
  congr 1
  · refine of_removeChords_juxt K o ha hb _ _ _ (fun c hc => ?_) (fun c hc => ?_)
    · simp only [List.mem_filter, List.mem_range, decide_eq_true_eq, chords_juxt,
        List.length_append, mem1 c hc]
      exact ⟨fun h => ⟨hc, h.2⟩, fun h => ⟨by omega, h.2⟩⟩
    · simp only [List.mem_filter, List.mem_range, decide_eq_true_eq, chords_juxt,
        List.length_append, mem2 c]
      exact ⟨fun h => ⟨hc, h.2⟩, fun h => ⟨by omega, h.2⟩⟩
  · refine of_removeChords_juxt K o ha hb _ _ _ (fun c hc => ?_) (fun c hc => ?_)
    · simp only [List.mem_filter, List.mem_range, decide_eq_true_eq, chords_juxt,
        List.length_append, mem1 c hc]
      exact ⟨fun h => ⟨hc, h.2⟩, fun h => ⟨by omega, h.2⟩⟩
    · simp only [List.mem_filter, List.mem_range, decide_eq_true_eq, chords_juxt,
        List.length_append, mem2 c]
      exact ⟨fun h => ⟨hc, h.2⟩, fun h => ⟨by omega, h.2⟩⟩

/-- A sum over the sets of `p` numbers below `n + m` is a sum over the pairs of a set of numbers
below `n` and a set of numbers below `m` with `p` elements in all. -/
theorem sum_powersetCard_range_add {M : Type*} [AddCommMonoid M] (n m p : ℕ)
    (F : Finset ℕ → M) :
    ∑ S ∈ (Finset.range (n + m)).powersetCard p, F S =
      ∑ S₁ ∈ (Finset.range n).powerset, ∑ S₂ ∈ (Finset.range m).powerset,
        if S₁.card + S₂.card = p then F (S₁ ∪ S₂.image (· + n)) else 0 := by
  rw [Finset.powersetCard_eq_filter, Finset.sum_filter, ← Finset.sum_product']
  symm
  refine Finset.sum_nbij' (fun q : Finset ℕ × Finset ℕ => q.1 ∪ q.2.image (· + n))
    (fun S => (S.filter (· < n), (S.filter (n ≤ ·)).image (· - n))) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨S₁, S₂⟩ hq
    rw [Finset.mem_product, Finset.mem_powerset, Finset.mem_powerset] at hq
    rw [Finset.mem_powerset]
    intro x hx
    rw [Finset.mem_union, Finset.mem_image] at hx
    rw [Finset.mem_range]
    rcases hx with hx | ⟨y, hy, rfl⟩
    · have := Finset.mem_range.1 (hq.1 hx)
      omega
    · have := Finset.mem_range.1 (hq.2 hy)
      omega
  · intro S hS
    rw [Finset.mem_powerset] at hS
    rw [Finset.mem_product, Finset.mem_powerset, Finset.mem_powerset]
    constructor
    · intro x hx
      exact Finset.mem_range.2 (Finset.mem_filter.1 hx).2
    · intro x hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
      have h1 := Finset.mem_filter.1 hy
      have := Finset.mem_range.1 (hS h1.1)
      exact Finset.mem_range.2 (by omega)
  · rintro ⟨S₁, S₂⟩ hq
    rw [Finset.mem_product, Finset.mem_powerset, Finset.mem_powerset] at hq
    refine Prod.ext ?_ ?_
    · ext x
      simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_image]
      constructor
      · rintro ⟨h | ⟨y, _, rfl⟩, hx⟩
        · exact h
        · omega
      · exact fun h => ⟨Or.inl h, Finset.mem_range.1 (hq.1 h)⟩
    · ext x
      simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_image]
      constructor
      · rintro ⟨z, ⟨h | ⟨y, hy, rfl⟩, hz⟩, rfl⟩
        · have := Finset.mem_range.1 (hq.1 h)
          omega
        · rwa [Nat.add_sub_cancel]
      · exact fun h => ⟨x + n, ⟨Or.inr ⟨x, h, rfl⟩, by omega⟩, by omega⟩
  · intro S _
    ext x
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro (h | ⟨y, ⟨z, ⟨hz, hnz⟩, rfl⟩, rfl⟩)
      · exact h.1
      · rwa [Nat.sub_add_cancel hnz]
    · intro hx
      by_cases hxn : x < n
      · exact Or.inl ⟨hx, hxn⟩
      · exact Or.inr ⟨x - n, ⟨x, ⟨hx, by omega⟩, rfl⟩, by omega⟩
  · rintro ⟨S₁, S₂⟩ hq
    rw [Finset.mem_product, Finset.mem_powerset, Finset.mem_powerset] at hq
    have hdisj : Disjoint S₁ (S₂.image (· + n)) := by
      rw [Finset.disjoint_left]
      intro x hx hx'
      obtain ⟨y, _, rfl⟩ := Finset.mem_image.1 hx'
      have := Finset.mem_range.1 (hq.1 hx)
      omega
    have hcard : (S₁ ∪ S₂.image (· + n)).card = S₁.card + S₂.card := by
      rw [Finset.card_union_of_disjoint hdisj,
        Finset.card_image_of_injective _ (add_left_injective n)]
    simp only [hcard]

/-- The coproduct of the disjoint union of a valid diagram `a` with a formal combination `y`:
the sum over the sets `S₁` of arrows of `a` of the coproduct of `y` with the remaining number of
arrows in the first factor, multiplied on the left by `a` with only the arrows of `S₁` kept in
the first factor and by `a` with the arrows of `S₁` removed in the second. -/
theorem splitLin_juxtLin_left {a : Diagram Unit} (ha : a.Valid) (p : ℕ) (y : Diagram Unit →₀ K) :
    splitLin K o p (juxtLin K (Finsupp.single a 1) y) =
      ∑ S₁ ∈ (Finset.range a.chords.length).powerset,
        if S₁.card ≤ p then
          TensorProduct.map
            (juxt K o (of K o
              (a.removeChords ((List.range a.chords.length).filter fun c => c ∉ S₁))))
            (juxt K o (of K o
              (a.removeChords ((List.range a.chords.length).filter fun c => c ∈ S₁))))
            (splitLin K o (p - S₁.card) y)
        else 0 := by
  induction y using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg =>
    rw [map_add, map_add, hf, hg, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun S₁ _ => ?_
    split_ifs
    · rw [map_add, map_add]
    · rw [add_zero]
  | single b c =>
    by_cases hb : b.Valid
    · rw [juxtLin_single_single_of_valid K ha hb, one_mul, splitLin_single,
        if_pos ((valid_juxt_iff_right ha _).2 hb), chords_juxt, List.length_append,
        sum_powersetCard_range_add, Finset.smul_sum]
      refine Finset.sum_congr rfl fun S₁ hS₁ => ?_
      rw [Finset.mem_powerset] at hS₁
      by_cases h : S₁.card ≤ p
      · rw [if_pos h, splitLin_single, if_pos hb, map_smul, map_sum,
          Finset.powersetCard_eq_filter, Finset.sum_filter]
        congr 1
        refine Finset.sum_congr rfl fun S₂ _ => ?_
        by_cases h2 : S₁.card + S₂.card = p
        · rw [if_pos h2, if_pos (by omega), splitTerm_juxt K o ha hb hS₁]
          unfold splitTerm
          rw [TensorProduct.map_tmul]
        · rw [if_neg h2, if_neg (by omega)]
      · rw [if_neg h, Finset.sum_eq_zero (fun S₂ _ => if_neg (by omega)), smul_zero]
    · rw [juxtLin_single_of_not_valid_right K hb, map_zero]
      symm
      refine Finset.sum_eq_zero fun S₁ _ => ?_
      rw [splitLin_single, if_neg hb, smul_zero, map_zero, ite_self]

/-- The coproduct of the disjoint union of a formal combination `x` with a valid diagram `b`:
the sum over the sets `S₂` of arrows of `b` of the coproduct of `x` with the remaining number of
arrows in the first factor, multiplied on the right by `b` with only the arrows of `S₂` kept in
the first factor and by `b` with the arrows of `S₂` removed in the second. -/
theorem splitLin_juxtLin_right {b : Diagram Unit} (hb : b.Valid) (p : ℕ)
    (x : Diagram Unit →₀ K) :
    splitLin K o p (juxtLin K x (Finsupp.single b 1)) =
      ∑ S₂ ∈ (Finset.range b.chords.length).powerset,
        if S₂.card ≤ p then
          TensorProduct.map
            ((juxt K o).flip (of K o
              (b.removeChords ((List.range b.chords.length).filter fun c => c ∉ S₂))))
            ((juxt K o).flip (of K o
              (b.removeChords ((List.range b.chords.length).filter fun c => c ∈ S₂))))
            (splitLin K o (p - S₂.card) x)
        else 0 := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg =>
    rw [map_add, LinearMap.add_apply, map_add, hf, hg, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun S₂ _ => ?_
    split_ifs
    · rw [map_add, map_add]
    · rw [add_zero]
  | single a c =>
    by_cases ha : a.Valid
    · rw [juxtLin_single_single_of_valid K ha hb, mul_one, splitLin_single,
        if_pos ((valid_juxt_iff_right ha _).2 hb), chords_juxt, List.length_append,
        sum_powersetCard_range_add, Finset.sum_comm, Finset.smul_sum]
      refine Finset.sum_congr rfl fun S₂ _ => ?_
      by_cases h : S₂.card ≤ p
      · rw [if_pos h, splitLin_single, if_pos ha, map_smul, map_sum,
          Finset.powersetCard_eq_filter, Finset.sum_filter]
        congr 1
        refine Finset.sum_congr rfl fun S₁ hS₁ => ?_
        rw [Finset.mem_powerset] at hS₁
        by_cases h2 : S₁.card + S₂.card = p
        · rw [if_pos h2, if_pos (by omega), splitTerm_juxt K o ha hb hS₁]
          unfold splitTerm
          rw [TensorProduct.map_tmul, LinearMap.flip_apply, LinearMap.flip_apply]
        · rw [if_neg h2, if_neg (by omega)]
      · rw [if_neg h, Finset.sum_eq_zero (fun S₁ _ => if_neg (by omega)), smul_zero]
    · rw [juxtLin_single_of_not_valid_left K ha, map_zero]
      symm
      refine Finset.sum_eq_zero fun S₂ _ => ?_
      rw [splitLin_single, if_neg ha, smul_zero, map_zero, ite_self]

/-- The formal combinations of arrow diagrams on which every part of the coproduct vanishes
form a subspace that is stable under disjoint union with any valid diagram on either side,
under the action of every wiring diagram and under every auxiliary operation. -/
theorem stable_iInf_ker_splitLin : Stable K (⨅ p, LinearMap.ker (splitLin K o p)) := by
  have mem : ∀ x : Diagram Unit →₀ K,
      x ∈ (⨅ p, LinearMap.ker (splitLin K o p)) ↔ ∀ p, splitLin K o p x = 0 := fun x => by
    rw [Submodule.mem_iInf]
    exact forall_congr' fun p => LinearMap.mem_ker
  refine ⟨fun a x hx => ?_, fun a x hx => ?_, fun ins out W x hx => ?_, fun i x hx => ?_⟩
  · rw [mem] at hx ⊢
    intro p
    by_cases ha : a.Valid
    · rw [splitLin_juxtLin_left K o ha]
      refine Finset.sum_eq_zero fun S₁ _ => ?_
      rw [hx, map_zero, ite_self]
    · rw [juxtLin_single_of_not_valid_left K ha, map_zero]
  · rw [mem] at hx ⊢
    intro p
    by_cases ha : a.Valid
    · rw [splitLin_juxtLin_right K o ha]
      refine Finset.sum_eq_zero fun S₂ _ => ?_
      rw [hx, map_zero, ite_self]
    · rw [juxtLin_single_of_not_valid_right K ha, map_zero]
  · rw [mem] at hx ⊢
    intro p
    rw [splitLin_rewireLin, hx, map_zero]
  · rw [mem] at hx ⊢
    intro p
    rw [splitLin_auxLin, hx, map_zero]

end ArrowSpace

end WFoamB
