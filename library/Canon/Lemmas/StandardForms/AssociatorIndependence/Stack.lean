/-
An element stacked at end pieces of a gluing is an outer factor.
-/
import Canon.Lemmas.StrandChord.GluePull
import Canon.Lemmas.StrandChord.GlueSupport

/-!
# Stacking at the ends of glued strands

Let short strands `ι` be glued into lines `κ` and let `e m` be end pieces of lines.  Stacking an
element `x` on the strands `μ` at these ends adds to every line one piece for each end on it,
turned as the end piece is.  Stacked where the glued strands come out at the top, `x` is an upper
factor on the strands `e m`; stacked at the bottom, it is a lower factor.

* `StandardForms.AssociatorIndependence.glue_stack_top`,
  `StandardForms.AssociatorIndependence.glue_stack_bottom`.
-/

namespace StandardForms.AssociatorIndependence

open StrandChord StrandChord.Diagram

variable {R : Type*} [CommRing R] {ι κ μ : Type*} [DecidableEq ι] [DecidableEq κ] [DecidableEq μ]

/-- The common gluing behind stacking.  With `hi m` true the new piece `m` comes after its line,
whose last piece is `e m`, with `hi m` false before it, whose first piece is `e m`.  Stacking is
then gluing the two factors placed apart on `ι ⊕ μ` first onto `ι`, `m` going to height `d` and
the strands `ι` to height `c`, and then onto the lines, provided `d` is on the outer side. -/
theorem glue_stack_chordAlgebra [Fintype ι] [Fintype κ] [Fintype μ] {p : ι → κ × ℕ}
    (hp : Function.Injective p) {r : ι → Bool} {e : μ → ι} (he : Function.Injective e)
    {p₂ : μ ⊕ κ → κ × ℕ} (hp₂ : Function.Injective p₂) (hline : ∀ l, (p₂ (.inr l)).1 = l)
    (hpoint : ∀ m, (p₂ (.inl m)).1 = (p (e m)).1) (hi : μ → Bool)
    (hhigh : ∀ m, hi m = true → (∀ s, (p s).1 = (p (e m)).1 → (p s).2 ≤ (p (e m)).2) ∧
      (p₂ (.inr (p (e m)).1)).2 < (p₂ (.inl m)).2)
    (hlow : ∀ m, hi m = false → (∀ s, (p s).1 = (p (e m)).1 → (p (e m)).2 ≤ (p s).2) ∧
      (p₂ (.inl m)).2 < (p₂ (.inr (p (e m)).1)).2)
    {c d : ℕ} (hcd : c ≠ d) (horder : ∀ m, decide (c < d) = xor (r (e m)) (hi m))
    (X : ChordAlgebra R ι) (x : ChordAlgebra R μ) :
    ChordAlgebra.glue R p₂ (Sum.elim (r ∘ e) fun _ => false)
        (ChordAlgebra.pull R Sum.getLeft? x *
          ChordAlgebra.pull R Sum.getRight? (ChordAlgebra.glue R p r X)) =
      ChordAlgebra.glue R p r
        (ChordAlgebra.glue R (Sum.elim (fun s => (s, c)) fun m => (e m, d)) (fun _ => false)
          (ChordAlgebra.glue R (fun m => ((Sum.inr m : ι ⊕ μ), 0)) (fun _ => false) x *
            ChordAlgebra.glue R (fun s => ((Sum.inl s : ι ⊕ μ), 0)) (fun _ => false) X)) := by
  let j : ι ⊕ μ → ι × ℕ := Sum.elim (fun s => (s, c)) fun m => (e m, d)
  let φ : ι ⊕ μ → (μ ⊕ κ) × ℕ :=
    Sum.elim (fun s => (Sum.inr (p s).1, (p s).2)) fun m => (Sum.inl m, 0)
  let q : ι ⊕ μ → κ × ℕ := Sum.elim (fun s => ((p s).1, 3 * (p s).2 + 1))
    (fun m => ((p (e m)).1, 3 * (p (e m)).2 + if hi m then 2 else 0))
  let t : ι ⊕ μ → Bool := Sum.elim r (r ∘ e)
  have hj : Function.Injective j := by
    rintro (a | a) (b | b) h
    · rw [(Prod.mk.inj h).1]
    · exact absurd (Prod.mk.inj h).2 hcd
    · exact absurd (Prod.mk.inj h).2 hcd.symm
    · rw [he (Prod.mk.inj h).1]
  have hφ : Function.Injective φ := by
    rintro (a | a) (b | b) h
    · rw [hp (Prod.ext (Sum.inr_injective (Prod.mk.inj h).1) (Prod.mk.inj h).2)]
    · exact absurd (Prod.mk.inj h).1 (by simp)
    · exact absurd (Prod.mk.inj h).1 (by simp)
    · rw [Sum.inl_injective (Prod.mk.inj h).1]
  have hq : Function.Injective q := by
    rintro (a | a) (b | b) h
    all_goals
      obtain ⟨h1, h2⟩ := Prod.mk.inj h
    · rw [hp (Prod.ext h1 (by omega : (p a).2 = (p b).2))]
    · exfalso
      split_ifs at h2 <;> omega
    · exfalso
      split_ifs at h2 <;> omega
    · have h3 : (p (e a)).2 = (p (e b)).2 := by split_ifs at h2 <;> omega
      rw [he (hp (Prod.ext h1 h3))]
  have hinl : Function.Injective (fun s : ι => ((Sum.inl s : ι ⊕ μ), 0)) := fun a b h =>
    Sum.inl_injective (Prod.mk.inj h).1
  have hinr : Function.Injective (fun m : μ => ((Sum.inr m : ι ⊕ μ), 0)) := fun a b h =>
    Sum.inr_injective (Prod.mk.inj h).1
  set X' := ChordAlgebra.glue R (fun s => ((Sum.inl s : ι ⊕ μ), 0)) (fun _ => false) X
  set x' := ChordAlgebra.glue R (fun m => ((Sum.inr m : ι ⊕ μ), 0)) (fun _ => false) x
  have hX : X' ∈ ChordAlgebra.supportedOn R (Set.range (Sum.inl : ι → ι ⊕ μ)) := by
    refine ChordAlgebra.supportedOn_mono ?_
      (ChordAlgebra.glue_mem_supportedOn hinl _ (ChordAlgebra.mem_supportedOn_univ X))
    rintro _ ⟨a, -, rfl⟩
    exact ⟨a, rfl⟩
  have hx : x' ∈ ChordAlgebra.supportedOn R (Set.range (Sum.inr : μ → ι ⊕ μ)) := by
    refine ChordAlgebra.supportedOn_mono ?_
      (ChordAlgebra.glue_mem_supportedOn hinr _ (ChordAlgebra.mem_supportedOn_univ x))
    rintro _ ⟨a, -, rfl⟩
    exact ⟨a, rfl⟩
  have esplit : ChordAlgebra.pull R (Sum.getLeft? : μ ⊕ κ → Option μ) x *
      ChordAlgebra.pull R (Sum.getRight? : μ ⊕ κ → Option κ) (ChordAlgebra.glue R p r X) =
        ChordAlgebra.glue R φ (Sum.elim r fun _ => false) (x' * X') := by
    rw [ChordAlgebra.glue_mul_of_supportedOn hφ ?_ hx hX]
    · congr 1
      · have hf : ∀ a i, (Sum.getLeft? : μ ⊕ κ → Option μ) a = some i ↔
            (Sum.inl i : μ ⊕ κ) = a := by rintro (a | a) i <;> simp [eq_comm]
        rw [ChordAlgebra.pull_eq_glue_of_injective hf]
        exact (ChordAlgebra.glue_glue R hinr hφ (fun _ => false) (Sum.elim r fun _ => false)
          (q := fun m => ((Sum.inl m : μ ⊕ κ), 0)) (t := fun _ => false)
          (fun a b h => Sum.inl_injective (Prod.mk.inj h).1) (fun _ => rfl)
          (fun a b _ h => absurd h (lt_irrefl _)) (fun _ => rfl) x).symm
      · have hf : ∀ a i, (Sum.getRight? : μ ⊕ κ → Option κ) a = some i ↔
            (Sum.inr i : μ ⊕ κ) = a := by rintro (a | a) i <;> simp [eq_comm]
        rw [ChordAlgebra.pull_glue_of_injective hf hp]
        exact (ChordAlgebra.glue_glue R hinl hφ (fun _ => false) (Sum.elim r fun _ => false)
          (q := fun s => ((Sum.inr (p s).1 : μ ⊕ κ), (p s).2)) (t := r)
          (fun a b h => hp (Prod.ext (Sum.inr_injective (Prod.mk.inj h).1) (Prod.mk.inj h).2))
          (fun _ => rfl) (fun a b _ h => Or.inl h) (fun _ => (Bool.false_xor _).symm) X).symm
    · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ h
      exact absurd h (by simp [φ])
  rw [esplit]
  refine (ChordAlgebra.glue_glue R hφ hp₂ _ _ hq (t := t) ?_ ?_ ?_ _).trans
    (ChordAlgebra.glue_glue R hj hp (fun _ => false) r hq (t := t) ?_ ?_ ?_ _).symm
  · rintro (a | a)
    · exact (hline _).symm
    · exact (hpoint a).symm
  · rintro (a | a) (b | b) hab hlt <;>
      simp only [q, φ, Sum.elim_inl, Sum.elim_inr] at hab hlt ⊢
    · right
      exact ⟨by rw [hab], by simp; omega⟩
    · left
      cases h : hi b with
      | true => exact hab ▸ (hhigh b h).2
      | false =>
        have := (hlow b h).1 a hab
        simp [h] at hlt
        omega
    · left
      cases h : hi a with
      | true =>
        have := (hhigh a h).1 b hab.symm
        simp [h] at hlt
        omega
      | false => exact hab ▸ (hlow a h).2
    · left
      have n : (p (e a)).2 ≠ (p (e b)).2 := fun h3 => by
        obtain rfl := he (hp (Prod.ext hab h3))
        exact lt_irrefl _ hlt
      cases ha : hi a with
      | true =>
        have := (hhigh a ha).1 (e b) hab.symm
        simp only [ha, if_true] at hlt
        split_ifs at hlt <;> omega
      | false =>
        cases hb : hi b with
        | false =>
          have := (hlow b hb).1 (e a) hab
          simp [ha, hb] at hlt
          omega
        | true =>
          have h1 := (hlow a ha).2
          have h2 := (hhigh b hb).2
          rw [hab] at h1
          exact h1.trans h2
  · rintro (a | a)
    · exact (Bool.xor_false _).symm
    · exact (Bool.false_xor _).symm
  · rintro (a | a) <;> rfl
  · rintro (a | a) (b | b) hab hlt <;>
      simp only [q, j, Sum.elim_inl, Sum.elim_inr] at hab hlt ⊢
    · left; omega
    · by_cases hc : a = e b
      · subst hc
        right
        refine ⟨rfl, ?_⟩
        have ho := horder b
        by_cases hr : r (e b) = true <;> by_cases hh : hi b = true <;> simp_all; omega
      · left
        have : (p a).2 ≠ (p (e b)).2 := fun h3 => hc (hp (Prod.ext hab h3))
        split_ifs at hlt <;> omega
    · by_cases hc : b = e a
      · subst hc
        right
        refine ⟨rfl, ?_⟩
        have ho := horder a
        by_cases hr : r (e a) = true <;> by_cases hh : hi a = true <;> simp_all; omega
      · left
        have : (p b).2 ≠ (p (e a)).2 := fun h3 => hc (hp (Prod.ext hab.symm h3))
        split_ifs at hlt <;> omega
    · left
      have : (p (e a)).2 ≠ (p (e b)).2 := fun h3 => by
        obtain rfl := he (hp (Prod.ext hab h3))
        exact lt_irrefl _ hlt
      split_ifs at hlt <;> omega
  · rintro (a | a) <;> exact (Bool.false_xor _).symm

/-- The two factors on the strands `ι` and `μ`, placed apart and glued back onto `ι`, give the
product with the factor on `μ` above when its pieces come last, below when they come first. -/
theorem glue_apart_chordAlgebra [Fintype ι] {e : μ → ι} {ρ : ι → Option μ}
    (hρ : ∀ a m, ρ a = some m ↔ e m = a) (X : ChordAlgebra R ι) (x : ChordAlgebra R μ) :
    ChordAlgebra.glue R (Sum.elim (fun s => (s, 0)) fun m => (e m, 1)) (fun _ => false)
        (ChordAlgebra.glue R (fun m => ((Sum.inr m : ι ⊕ μ), 0)) (fun _ => false) x *
          ChordAlgebra.glue R (fun s => ((Sum.inl s : ι ⊕ μ), 0)) (fun _ => false) X) =
        ChordAlgebra.pull R ρ x * X ∧
      ChordAlgebra.glue R (Sum.elim (fun s => (s, 1)) fun m => (e m, 0)) (fun _ => false)
        (ChordAlgebra.glue R (fun m => ((Sum.inr m : ι ⊕ μ), 0)) (fun _ => false) x *
          ChordAlgebra.glue R (fun s => ((Sum.inl s : ι ⊕ μ), 0)) (fun _ => false) X) =
        X * ChordAlgebra.pull R ρ x := by
  have he : Function.Injective e := fun i k h =>
    Option.some_injective _ (((hρ (e k) i).mpr h).symm.trans ((hρ (e k) k).mpr rfl))
  have hinl : Function.Injective (fun s : ι => ((Sum.inl s : ι ⊕ μ), 0)) := fun a b h =>
    Sum.inl_injective (Prod.mk.inj h).1
  have hinr : Function.Injective (fun m : μ => ((Sum.inr m : ι ⊕ μ), 0)) := fun a b h =>
    Sum.inr_injective (Prod.mk.inj h).1
  set X' := ChordAlgebra.glue R (fun s => ((Sum.inl s : ι ⊕ μ), 0)) (fun _ => false) X
  set x' := ChordAlgebra.glue R (fun m => ((Sum.inr m : ι ⊕ μ), 0)) (fun _ => false) x
  have hx : x' ∈ ChordAlgebra.supportedOn R (Set.range (Sum.inr : μ → ι ⊕ μ)) := by
    refine ChordAlgebra.supportedOn_mono ?_
      (ChordAlgebra.glue_mem_supportedOn hinr _ (ChordAlgebra.mem_supportedOn_univ x))
    rintro _ ⟨a, -, rfl⟩
    exact ⟨a, rfl⟩
  have hX : X' ∈ ChordAlgebra.supportedOn R (Set.range (Sum.inl : ι → ι ⊕ μ)) := by
    refine ChordAlgebra.supportedOn_mono ?_
      (ChordAlgebra.glue_mem_supportedOn hinl _ (ChordAlgebra.mem_supportedOn_univ X))
    rintro _ ⟨a, -, rfl⟩
    exact ⟨a, rfl⟩
  have place : ∀ c d : ℕ, c ≠ d →
      ∀ φ : ι ⊕ μ → ι × ℕ, φ = Sum.elim (fun s => (s, c)) (fun m => (e m, d)) →
        Function.Injective φ ∧
          ChordAlgebra.glue R φ (fun _ => false) x' = ChordAlgebra.pull R ρ x ∧
          ChordAlgebra.glue R φ (fun _ => false) X' = X := by
    rintro c d hcd _ rfl
    have hφ : Function.Injective
        (Sum.elim (fun s : ι => (s, c)) fun m : μ => (e m, d)) := by
      rintro (a | a) (b | b) h
      · rw [(Prod.mk.inj h).1]
      · exact absurd (Prod.mk.inj h).2 hcd
      · exact absurd (Prod.mk.inj h).2 hcd.symm
      · rw [he (Prod.mk.inj h).1]
    refine ⟨hφ, ?_, ?_⟩
    · rw [ChordAlgebra.pull_eq_glue_of_injective hρ]
      exact ChordAlgebra.glue_glue R hinr hφ (fun _ => false) (fun _ => false)
        (q := fun m => (e m, 0)) (t := fun _ => false) (fun a b h => he (Prod.mk.inj h).1)
        (fun _ => rfl) (fun a b _ h => absurd h (lt_irrefl _)) (fun _ => rfl) x
    · refine (ChordAlgebra.glue_glue R hinl hφ (fun _ => false) (fun _ => false)
        (q := fun s => (s, 0))
        (fun a b h => (Prod.mk.inj h).1) (t := fun _ => false) (fun _ => rfl)
        (fun a b _ h => absurd h (lt_irrefl _)) (fun _ => rfl) X).trans ?_
      exact ChordAlgebra.glue_self R (fun _ => 0) X
  constructor
  · obtain ⟨hφ, h1, h2⟩ := place 0 1 Nat.zero_ne_one _ rfl
    rw [ChordAlgebra.glue_mul_of_last hφ (S := Set.range (Sum.inr : μ → ι ⊕ μ)) ?_ hx, h1, h2]
    rintro _ ⟨b, rfl⟩
    refine ⟨rfl, ?_⟩
    rintro (a | a) hab h
    · exact Nat.zero_lt_one
    · exact absurd (congrArg Sum.inr (he h)) hab
  · obtain ⟨hφ, h1, h2⟩ := place 1 0 Nat.one_ne_zero _ rfl
    rw [(ChordAlgebra.commute_of_supportedOn_of_disjoint ?_ hx hX).eq,
      ChordAlgebra.glue_mul_of_first hφ (S := Set.range (Sum.inr : μ → ι ⊕ μ)) ?_ _ hx, h1, h2]
    · rintro _ ⟨b, rfl⟩
      refine ⟨rfl, ?_⟩
      rintro (a | a) hab h
      · exact Nat.zero_lt_one
      · exact absurd (congrArg Sum.inr (he h)) hab
    · rw [Set.disjoint_left]
      rintro _ ⟨a, rfl⟩ ⟨b, hb⟩
      exact absurd hb (by simp)

/-- **Stacking on top is an upper factor**: an element stacked at end pieces of glued strands,
after the line at a last piece that is not turned and before it at a first piece that is turned,
is that element as an upper factor on these pieces. -/
theorem glue_stack_top [Fintype ι] [Fintype κ] [Fintype μ] {p : ι → κ × ℕ}
    (hp : Function.Injective p) {r : ι → Bool} {e : μ → ι} {ρ : ι → Option μ}
    (hρ : ∀ a m, ρ a = some m ↔ e m = a) {p₂ : μ ⊕ κ → κ × ℕ} (hp₂ : Function.Injective p₂)
    (hline : ∀ l, (p₂ (.inr l)).1 = l) (hpoint : ∀ m, (p₂ (.inl m)).1 = (p (e m)).1)
    (hup : ∀ m, r (e m) = false → (∀ s, (p s).1 = (p (e m)).1 → (p s).2 ≤ (p (e m)).2) ∧
      (p₂ (.inr (p (e m)).1)).2 < (p₂ (.inl m)).2)
    (hdown : ∀ m, r (e m) = true → (∀ s, (p s).1 = (p (e m)).1 → (p (e m)).2 ≤ (p s).2) ∧
      (p₂ (.inl m)).2 < (p₂ (.inr (p (e m)).1)).2)
    (X : CompletedChordAlgebra R ι) (x : CompletedChordAlgebra R μ) :
    CompletedChordAlgebra.glue R p₂ (Sum.elim (r ∘ e) fun _ => false)
        (CompletedChordAlgebra.pull R Sum.getLeft? x *
          CompletedChordAlgebra.pull R Sum.getRight?
            (CompletedChordAlgebra.glue R p r X)) =
      CompletedChordAlgebra.glue R p r (CompletedChordAlgebra.pull R ρ x * X) := by
  have he : Function.Injective e := fun i k h =>
    Option.some_injective _ (((hρ (e k) i).mpr h).symm.trans ((hρ (e k) k).mpr rfl))
  apply GradedCompletion.ext
  intro d
  rw [CompletedChordAlgebra.component_glue, CompletedChordAlgebra.component_glue,
    GradedCompletion.component_mul, GradedCompletion.component_mul, map_sum, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [CompletedChordAlgebra.component_pull, CompletedChordAlgebra.component_pull,
    CompletedChordAlgebra.component_pull, CompletedChordAlgebra.component_glue,
    ← (glue_apart_chordAlgebra hρ _ _).1]
  exact glue_stack_chordAlgebra hp he hp₂ hline hpoint (fun m => !r (e m))
    (fun m h => hup m (by simpa using h)) (fun m h => hdown m (by simpa using h))
    Nat.zero_ne_one (fun m => by simp) _ _

/-- **Stacking at the bottom is a lower factor**: an element stacked at end pieces of glued
strands, before the line at a first piece that is not turned and after it at a last piece that is
turned, is that element as a lower factor on these pieces. -/
theorem glue_stack_bottom [Fintype ι] [Fintype κ] [Fintype μ] {p : ι → κ × ℕ}
    (hp : Function.Injective p) {r : ι → Bool} {e : μ → ι} {ρ : ι → Option μ}
    (hρ : ∀ a m, ρ a = some m ↔ e m = a) {p₂ : μ ⊕ κ → κ × ℕ} (hp₂ : Function.Injective p₂)
    (hline : ∀ l, (p₂ (.inr l)).1 = l) (hpoint : ∀ m, (p₂ (.inl m)).1 = (p (e m)).1)
    (hup : ∀ m, r (e m) = false → (∀ s, (p s).1 = (p (e m)).1 → (p (e m)).2 ≤ (p s).2) ∧
      (p₂ (.inl m)).2 < (p₂ (.inr (p (e m)).1)).2)
    (hdown : ∀ m, r (e m) = true → (∀ s, (p s).1 = (p (e m)).1 → (p s).2 ≤ (p (e m)).2) ∧
      (p₂ (.inr (p (e m)).1)).2 < (p₂ (.inl m)).2)
    (X : CompletedChordAlgebra R ι) (x : CompletedChordAlgebra R μ) :
    CompletedChordAlgebra.glue R p₂ (Sum.elim (r ∘ e) fun _ => false)
        (CompletedChordAlgebra.pull R Sum.getLeft? x *
          CompletedChordAlgebra.pull R Sum.getRight?
            (CompletedChordAlgebra.glue R p r X)) =
      CompletedChordAlgebra.glue R p r (X * CompletedChordAlgebra.pull R ρ x) := by
  have he : Function.Injective e := fun i k h =>
    Option.some_injective _ (((hρ (e k) i).mpr h).symm.trans ((hρ (e k) k).mpr rfl))
  apply GradedCompletion.ext
  intro d
  rw [CompletedChordAlgebra.component_glue, CompletedChordAlgebra.component_glue,
    GradedCompletion.component_mul, GradedCompletion.component_mul, map_sum, map_sum]
  conv_rhs => rw [← Finset.Nat.sum_antidiagonal_swap]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Prod.fst_swap, Prod.snd_swap, CompletedChordAlgebra.component_pull,
    CompletedChordAlgebra.component_pull, CompletedChordAlgebra.component_pull,
    CompletedChordAlgebra.component_glue, ← (glue_apart_chordAlgebra hρ _ _).2]
  exact glue_stack_chordAlgebra hp he hp₂ hline hpoint (fun m => r (e m))
    hdown hup Nat.one_ne_zero (fun m => by simp) _ _

end StandardForms.AssociatorIndependence
