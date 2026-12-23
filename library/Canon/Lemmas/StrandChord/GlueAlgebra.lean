/-
Rules for gluing strands end to end, in the algebras of chord diagrams.
-/
import Canon.Lemmas.StrandChord.GlueLinear
import Canon.Lemmas.StrandChord.GlueRules
import Canon.Lemmas.StrandChord.PullComp

/-!
# Rules for gluing strands, in the algebras of chord diagrams

The rules of `Canon.Lemmas.StrandChord.GlueRules` for the linear maps `ChordAlgebra.glue` and
`CompletedChordAlgebra.glue`.

* `ChordAlgebra.supportedOn R S`: the span of the classes of the diagrams all of whose end points
  lie on strands of the set `S`; `CompletedChordAlgebra.SupportedOn R S y` says that every term
  of the formal sum `y` lies in it.  An element cabled along `e` is supported on the strands
  where `e` is defined.
* `glue_glue`: gluing twice is gluing once.
* A factor of a product comes out of a gluing when it is supported on strands that are the first
  pieces, or the last pieces, of their glued strands: as a factor on the same side when these
  pieces are not turned (`glue_mul_of_first`, `glue_mul_of_last`); a lower factor supported on
  last pieces that are turned comes out as an upper factor (`glue_mul_of_last_turned`).
-/

namespace StrandChord

namespace ChordAlgebra

open Diagram

variable (R : Type*) [CommRing R] {ι κ μ ι₀ : Type*} [DecidableEq ι] [DecidableEq κ]
  [DecidableEq μ] [DecidableEq ι₀]

/-- The elements of the algebra of chord diagrams supported on a set `S` of strands: the span of
the classes of the diagrams all of whose end points lie on strands of `S`. -/
noncomputable def supportedOn (S : Set ι) : Submodule R (ChordAlgebra R ι) :=
  Submodule.span R (of R ι '' {D | ∀ a, D.count a ≠ 0 → a ∈ S})

variable {R}

/-- The class of a diagram all of whose end points lie on strands of `S` is supported on `S`. -/
theorem of_mem_supportedOn {S : Set ι} {D : Diagram ι} (h : ∀ a, D.count a ≠ 0 → a ∈ S) :
    of R ι D ∈ supportedOn R S :=
  Submodule.subset_span ⟨D, h, rfl⟩

/-- An element supported on a set of strands is supported on every larger set. -/
theorem supportedOn_mono {S T : Set ι} (h : S ⊆ T) : supportedOn R S ≤ supportedOn R T :=
  Submodule.span_mono (Set.image_mono fun _ hD a ha => h (hD a ha))

/-- Every element is supported on the set of all strands. -/
theorem mem_supportedOn_univ (x : ChordAlgebra R ι) : x ∈ supportedOn R (Set.univ : Set ι) := by
  have h : supportedOn R (Set.univ : Set ι) = ⊤ := by
    rw [← span_range_of R]
    unfold supportedOn
    congr 1
    ext x
    simp
  rw [h]
  exact Submodule.mem_top

/-- A strand on which a diagram has an end point carries one of its end points. -/
theorem _root_.StrandChord.Diagram.exists_mem_points_of_count_ne_zero {D : Diagram ι} {a : ι}
    (h : D.count a ≠ 0) : ∃ x ∈ Raw.points D.chords, x.1 = a := by
  unfold Diagram.count at h
  obtain ⟨x, hx⟩ := Finset.card_ne_zero.mp h
  rw [Finset.mem_filter] at hx
  exact ⟨x, hx.1, hx.2⟩

/-- An element cabled along `e` is supported on the strands on which `e` is defined. -/
theorem pull_mem_supportedOn [Fintype ι] (e : ι → Option ι₀) (y : ChordAlgebra R ι₀) :
    pull R e y ∈ supportedOn R {a | e a ≠ none} := by
  have hy : y ∈ Submodule.span R (Set.range (of R ι₀)) := by
    rw [span_range_of]
    exact Submodule.mem_top
  induction hy using Submodule.span_induction with
  | zero => rw [map_zero]; exact zero_mem _
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | smul c a _ ha => rw [map_smul]; exact Submodule.smul_mem _ c ha
  | mem _ h =>
    obtain ⟨T, rfl⟩ := h
    rw [pull_of, sum_map_lifts]
    refine Submodule.sum_mem _ fun S' hS' => ?_
    refine of_mem_supportedOn fun a ha => ?_
    obtain ⟨x, hx, rfl⟩ := exists_mem_points_of_count_ne_zero ha
    rw [points_ofRaw (isValid_of_mem_rawLifts e T.isValid_chords hS')] at hx
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨i, hi, -⟩ := exists_of_mem_points_rawLifts e hS' hw
    show e (Raw.rank _ w).1 ≠ none
    rw [Raw.rank_fst, hi]
    exact Option.some_ne_none i

variable (R)

/-- Gluing twice is gluing once: the pieces of the pieces of a strand are its pieces, in the
order of the outer pieces and, on each of these, in the order of the inner pieces, reversed when
the outer piece is turned; a strand is turned when exactly one of the two gluings turns it. -/
theorem glue_glue {p : ι → κ × ℕ} (hp : Function.Injective p) {p' : κ → μ × ℕ}
    (hp' : Function.Injective p') (r : ι → Bool) (r' : κ → Bool) {q : ι → μ × ℕ}
    (hq : Function.Injective q) {t : ι → Bool} (h1 : ∀ a, (q a).1 = (p' (p a).1).1)
    (h2 : ∀ a b, (q a).1 = (q b).1 → (q a).2 < (q b).2 →
      (p' (p a).1).2 < (p' (p b).1).2 ∨
        ((p a).1 = (p b).1 ∧ if r' (p a).1 then (p b).2 < (p a).2 else (p a).2 < (p b).2))
    (ht : ∀ a, t a = xor (r a) (r' (p a).1)) (x : ChordAlgebra R ι) :
    glue R p' r' (glue R p r x) = glue R q t x := by
  have key : (glue R p' r').comp (glue R p r) = glue R q t := by
    refine LinearMap.ext_on (span_range_of R) ?_
    rintro _ ⟨D, rfl⟩
    rw [LinearMap.comp_apply, glue_of R hp, map_zsmul, glue_of R hp', glue_of R hq, smul_smul,
      Diagram.glue_glue hp hp' r r' hq D h1 h2 ht, mul_comm, Diagram.glueSign_glue hp r r' D ht]
  exact DFunLike.congr_fun key x

variable {R}

/-- If gluing is multiplicative on the classes of the diagrams of two sets, it is multiplicative
on the spans of these classes. -/
theorem glue_mul_of_forall {p : ι → κ × ℕ} {r : ι → Bool} {S T : Set (Diagram ι)}
    (h : ∀ D ∈ S, ∀ E ∈ T, glue R p r (of R ι D * of R ι E) =
      glue R p r (of R ι D) * glue R p r (of R ι E))
    {x y : ChordAlgebra R ι} (hx : x ∈ Submodule.span R (of R ι '' S))
    (hy : y ∈ Submodule.span R (of R ι '' T)) :
    glue R p r (x * y) = glue R p r x * glue R p r y := by
  induction hx, hy using Submodule.span_induction₂ with
  | mem_mem x y hx hy =>
    obtain ⟨D, hD, rfl⟩ := hx
    obtain ⟨E, hE, rfl⟩ := hy
    exact h D hD E hE
  | zero_left y hy => rw [zero_mul, map_zero, zero_mul]
  | zero_right x hx => rw [mul_zero, map_zero, mul_zero]
  | add_left x y z _ _ _ h1 h2 => rw [add_mul, map_add, h1, h2, map_add, add_mul]
  | add_right x y z _ _ _ h1 h2 => rw [mul_add, map_add, h1, h2, map_add, mul_add]
  | smul_left c x y _ _ h1 => rw [smul_mul_assoc, map_smul, h1, map_smul, smul_mul_assoc]
  | smul_right c x y _ _ h1 => rw [mul_smul_comm, map_smul, h1, map_smul, mul_smul_comm]

/-- If gluing exchanges the factors of the products of the classes of the diagrams of two sets,
it does so on the spans of these classes. -/
theorem glue_mul_of_forall' {p : ι → κ × ℕ} {r : ι → Bool} {S T : Set (Diagram ι)}
    (h : ∀ D ∈ S, ∀ E ∈ T, glue R p r (of R ι D * of R ι E) =
      glue R p r (of R ι E) * glue R p r (of R ι D))
    {x y : ChordAlgebra R ι} (hx : x ∈ Submodule.span R (of R ι '' S))
    (hy : y ∈ Submodule.span R (of R ι '' T)) :
    glue R p r (x * y) = glue R p r y * glue R p r x := by
  induction hx, hy using Submodule.span_induction₂ with
  | mem_mem x y hx hy =>
    obtain ⟨D, hD, rfl⟩ := hx
    obtain ⟨E, hE, rfl⟩ := hy
    exact h D hD E hE
  | zero_left y hy => rw [zero_mul, map_zero, mul_zero]
  | zero_right x hx => rw [mul_zero, map_zero, zero_mul]
  | add_left x y z _ _ _ h1 h2 => rw [add_mul, map_add, h1, h2, map_add, mul_add]
  | add_right x y z _ _ _ h1 h2 => rw [mul_add, map_add, h1, h2, map_add, add_mul]
  | smul_left c x y _ _ h1 => rw [smul_mul_assoc, map_smul, h1, map_smul, mul_smul_comm]
  | smul_right c x y _ _ h1 => rw [mul_smul_comm, map_smul, h1, map_smul, smul_mul_assoc]

/-- Gluing is multiplicative on the classes of two diagrams when the lower one ends up below the
upper one on every glued strand. -/
theorem glue_of_mul_of_of_below {p : ι → κ × ℕ} (hp : Function.Injective p) (r : ι → Bool)
    {D E : Diagram ι}
    (h : ∀ a b, D.count a ≠ 0 → E.count b ≠ 0 → (p a).1 = (p b).1 →
      (p b).2 < (p a).2 ∨ (a = b ∧ r a = false)) :
    glue R p r (of R ι D * of R ι E) = glue R p r (of R ι D) * glue R p r (of R ι E) := by
  rw [← map_mul, glue_of R hp, glue_of R hp, glue_of R hp, glueSign_mul,
    Diagram.glue_mul_of_below hp r h, map_mul, smul_mul_smul_comm]

/-- Gluing exchanges the classes of two diagrams when the lower one ends up above the upper one
on every glued strand. -/
theorem glue_of_mul_of_of_above {p : ι → κ × ℕ} (hp : Function.Injective p) (r : ι → Bool)
    {D E : Diagram ι}
    (h : ∀ a b, D.count a ≠ 0 → E.count b ≠ 0 → (p a).1 = (p b).1 →
      (p a).2 < (p b).2 ∨ (a = b ∧ r a = true)) :
    glue R p r (of R ι D * of R ι E) = glue R p r (of R ι E) * glue R p r (of R ι D) := by
  rw [← map_mul, glue_of R hp, glue_of R hp, glue_of R hp, glueSign_mul,
    Diagram.glue_mul_of_above hp r h, map_mul, smul_mul_smul_comm, mul_comm (glueSign r E)]

/-- A lower factor supported on first pieces that are not turned comes out of a gluing as a lower
factor. -/
theorem glue_mul_of_first {p : ι → κ × ℕ} (hp : Function.Injective p) {r : ι → Bool}
    {S : Set ι} (hS : ∀ b ∈ S, r b = false ∧ ∀ a, a ≠ b → (p a).1 = (p b).1 → (p b).2 < (p a).2)
    (x : ChordAlgebra R ι) {y : ChordAlgebra R ι} (hy : y ∈ supportedOn R S) :
    glue R p r (x * y) = glue R p r x * glue R p r y := by
  refine glue_mul_of_forall (fun D _ E hE => ?_) (mem_supportedOn_univ x) hy
  refine glue_of_mul_of_of_below hp r fun a b _ hb hab => ?_
  obtain ⟨h1, h2⟩ := hS b (hE b hb)
  by_cases e : a = b
  · exact Or.inr ⟨e, e ▸ h1⟩
  · exact Or.inl (h2 a e hab)

/-- An upper factor supported on last pieces that are not turned comes out of a gluing as an
upper factor. -/
theorem glue_mul_of_last {p : ι → κ × ℕ} (hp : Function.Injective p) {r : ι → Bool}
    {S : Set ι} (hS : ∀ b ∈ S, r b = false ∧ ∀ a, a ≠ b → (p a).1 = (p b).1 → (p a).2 < (p b).2)
    {y : ChordAlgebra R ι} (hy : y ∈ supportedOn R S) (x : ChordAlgebra R ι) :
    glue R p r (y * x) = glue R p r y * glue R p r x := by
  refine glue_mul_of_forall (fun D hD E _ => ?_) hy (mem_supportedOn_univ x)
  refine glue_of_mul_of_of_below hp r fun a b ha _ hab => ?_
  obtain ⟨h1, h2⟩ := hS a (hD a ha)
  by_cases e : b = a
  · exact Or.inr ⟨e.symm, h1⟩
  · exact Or.inl (h2 b e hab.symm)

/-- A lower factor supported on last pieces that are turned comes out of a gluing as an upper
factor. -/
theorem glue_mul_of_last_turned {p : ι → κ × ℕ} (hp : Function.Injective p) {r : ι → Bool}
    {S : Set ι} (hS : ∀ b ∈ S, r b = true ∧ ∀ a, a ≠ b → (p a).1 = (p b).1 → (p a).2 < (p b).2)
    (x : ChordAlgebra R ι) {y : ChordAlgebra R ι} (hy : y ∈ supportedOn R S) :
    glue R p r (x * y) = glue R p r y * glue R p r x := by
  refine glue_mul_of_forall' (fun D _ E hE => ?_) (mem_supportedOn_univ x) hy
  refine glue_of_mul_of_of_above hp r fun a b _ hb hab => ?_
  obtain ⟨h1, h2⟩ := hS b (hE b hb)
  by_cases e : a = b
  · exact Or.inr ⟨e, e ▸ h1⟩
  · exact Or.inl (h2 a e hab)

/-- The gluing of the diagram without chords is the diagram without chords. -/
theorem _root_.StrandChord.Diagram.glue_one (p : ι → κ × ℕ) (r : ι → Bool) :
    (1 : Diagram ι).glue p r = 1 := by
  unfold Diagram.glue
  rw [chords_one, Finset.image_empty]
  rfl

/-- The sign under gluing of the diagram without chords is `1`. -/
theorem _root_.StrandChord.Diagram.glueSign_one (r : ι → Bool) :
    glueSign r (1 : Diagram ι) = 1 := by
  unfold Diagram.glueSign
  rw [chords_one, Raw.points_empty, Finset.filter_empty, Finset.card_empty, pow_zero]

/-- Gluing sends the unit to the unit. -/
theorem glue_one {p : ι → κ × ℕ} (hp : Function.Injective p) (r : ι → Bool) :
    glue R p r (1 : ChordAlgebra R ι) = 1 := by
  rw [← map_one (of R ι), glue_of R hp, Diagram.glue_one, Diagram.glueSign_one, one_smul, map_one]

end ChordAlgebra

namespace CompletedChordAlgebra

variable (R : Type*) [CommRing R] {ι κ μ ι₀ : Type*} [DecidableEq ι] [DecidableEq κ]
  [DecidableEq μ] [DecidableEq ι₀]

/-- A formal sum of chord diagrams is supported on a set `S` of strands when each of its terms
is. -/
def SupportedOn (S : Set ι) (y : CompletedChordAlgebra R ι) : Prop :=
  ∀ d, GradedCompletion.component (ChordAlgebra.degreePart R ι) d y ∈
    ChordAlgebra.supportedOn R S

variable {R}

/-- A formal sum supported on a set of strands is supported on every larger set. -/
theorem SupportedOn.mono {S T : Set ι} (h : S ⊆ T) {y : CompletedChordAlgebra R ι}
    (hy : SupportedOn R S y) : SupportedOn R T y :=
  fun d => ChordAlgebra.supportedOn_mono h (hy d)

/-- A formal sum cabled along `e` is supported on the strands on which `e` is defined. -/
theorem supportedOn_pull [Fintype ι] (e : ι → Option ι₀) (y : CompletedChordAlgebra R ι₀) :
    SupportedOn R {a | e a ≠ none} (pull R e y) := fun d => by
  rw [component_pull]
  exact ChordAlgebra.pull_mem_supportedOn e _

variable (R)

/-- Gluing twice is gluing once, on the completed algebras. -/
theorem glue_glue {p : ι → κ × ℕ} (hp : Function.Injective p) {p' : κ → μ × ℕ}
    (hp' : Function.Injective p') (r : ι → Bool) (r' : κ → Bool) {q : ι → μ × ℕ}
    (hq : Function.Injective q) {t : ι → Bool} (h1 : ∀ a, (q a).1 = (p' (p a).1).1)
    (h2 : ∀ a b, (q a).1 = (q b).1 → (q a).2 < (q b).2 →
      (p' (p a).1).2 < (p' (p b).1).2 ∨
        ((p a).1 = (p b).1 ∧ if r' (p a).1 then (p b).2 < (p a).2 else (p a).2 < (p b).2))
    (ht : ∀ a, t a = xor (r a) (r' (p a).1)) (x : CompletedChordAlgebra R ι) :
    glue R p' r' (glue R p r x) = glue R q t x := by
  apply GradedCompletion.ext
  intro d
  rw [component_glue, component_glue, component_glue,
    ChordAlgebra.glue_glue R hp hp' r r' hq h1 h2 ht]

variable {R}

/-- Gluing sends the unit to the unit, on the completed algebras. -/
theorem glue_one {p : ι → κ × ℕ} (hp : Function.Injective p) (r : ι → Bool) :
    glue R p r (1 : CompletedChordAlgebra R ι) = 1 := by
  apply GradedCompletion.ext
  intro d
  rw [component_glue, GradedCompletion.component_one, GradedCompletion.component_one]
  split_ifs
  · exact ChordAlgebra.glue_one hp r
  · exact map_zero _

/-- A lower factor supported on first pieces that are not turned comes out of a gluing as a lower
factor. -/
theorem glue_mul_of_first {p : ι → κ × ℕ} (hp : Function.Injective p) {r : ι → Bool}
    {S : Set ι} (hS : ∀ b ∈ S, r b = false ∧ ∀ a, a ≠ b → (p a).1 = (p b).1 → (p b).2 < (p a).2)
    (x : CompletedChordAlgebra R ι) {y : CompletedChordAlgebra R ι} (hy : SupportedOn R S y) :
    glue R p r (x * y) = glue R p r x * glue R p r y := by
  apply GradedCompletion.ext
  intro d
  rw [component_glue, GradedCompletion.component_mul, GradedCompletion.component_mul, map_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [component_glue, component_glue]
  exact ChordAlgebra.glue_mul_of_first hp hS _ (hy q.2)

/-- An upper factor supported on last pieces that are not turned comes out of a gluing as an
upper factor. -/
theorem glue_mul_of_last {p : ι → κ × ℕ} (hp : Function.Injective p) {r : ι → Bool}
    {S : Set ι} (hS : ∀ b ∈ S, r b = false ∧ ∀ a, a ≠ b → (p a).1 = (p b).1 → (p a).2 < (p b).2)
    {y : CompletedChordAlgebra R ι} (hy : SupportedOn R S y) (x : CompletedChordAlgebra R ι) :
    glue R p r (y * x) = glue R p r y * glue R p r x := by
  apply GradedCompletion.ext
  intro d
  rw [component_glue, GradedCompletion.component_mul, GradedCompletion.component_mul, map_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [component_glue, component_glue]
  exact ChordAlgebra.glue_mul_of_last hp hS (hy q.1) _

/-- A lower factor supported on last pieces that are turned comes out of a gluing as an upper
factor. -/
theorem glue_mul_of_last_turned {p : ι → κ × ℕ} (hp : Function.Injective p) {r : ι → Bool}
    {S : Set ι} (hS : ∀ b ∈ S, r b = true ∧ ∀ a, a ≠ b → (p a).1 = (p b).1 → (p a).2 < (p b).2)
    (x : CompletedChordAlgebra R ι) {y : CompletedChordAlgebra R ι} (hy : SupportedOn R S y) :
    glue R p r (x * y) = glue R p r y * glue R p r x := by
  apply GradedCompletion.ext
  intro d
  rw [component_glue, GradedCompletion.component_mul, GradedCompletion.component_mul, map_sum,
    ← Finset.Nat.sum_antidiagonal_swap]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [component_glue, component_glue, Prod.fst_swap, Prod.snd_swap]
  exact ChordAlgebra.glue_mul_of_last_turned hp hS _ (hy q.1)

end CompletedChordAlgebra

end StrandChord
