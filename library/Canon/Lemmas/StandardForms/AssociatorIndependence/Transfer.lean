/-
Moving a factor from the bottom of short strands to the top of the strands that continue them.
-/
import Canon.Lemmas.StrandChord.GlueSlide
import Canon.Lemmas.StrandChord.GluePull
import Canon.Lemmas.StrandChord.GlueSupport

/-!
# A factor passes a joint between two pieces

Let strands be glued end to end, and let the pieces `e' m` continue the pieces `e m` downwards:
the same glued strand, turned in the same way, with no piece between them.  A lower factor on
the strands `e m` is then the same as an upper factor on the strands `e' m`.

* `StandardForms.AssociatorIndependence.glue_mul_pull_eq_pull_mul`.
-/

namespace StandardForms.AssociatorIndependence

open StrandChord StrandChord.Diagram

variable {R : Type*} [CommRing R] {ι κ μ : Type*} [DecidableEq ι] [DecidableEq κ] [DecidableEq μ]

/-- The piece `b` continues the piece `a` downwards: they are neighbours on one glued strand and
turned in the same way, `b` below `a` when they are not turned and above it when they are. -/
structure Joined (p : ι → κ × ℕ) (r : ι → Bool) (a b : ι) : Prop where
  /-- The pieces lie on one glued strand. -/
  line : (p b).1 = (p a).1
  /-- They are turned in the same way. -/
  turn : r b = r a
  /-- They come in the order of their direction. -/
  order : if r a then (p a).2 < (p b).2 else (p b).2 < (p a).2
  /-- No piece lies between them. -/
  between : ∀ c, (p c).1 = (p a).1 →
    ((p c).2 ≤ (p a).2 ∧ (p c).2 ≤ (p b).2) ∨ ((p a).2 ≤ (p c).2 ∧ (p b).2 ≤ (p c).2)

/-- A lower factor on some pieces of a gluing is the same upper factor on the pieces that
continue them, for a single element. -/
theorem glue_mul_pull_eq_pull_mul_chordAlgebra [Fintype ι] {p : ι → κ × ℕ}
    (hp : Function.Injective p) {r : ι → Bool} {e e' : μ → ι} {ρ ρ' : ι → Option μ}
    (hρ : ∀ a m, ρ a = some m ↔ e m = a) (hρ' : ∀ a m, ρ' a = some m ↔ e' m = a)
    (hne : ∀ m n, e m ≠ e' n) (hj : ∀ m, Joined p r (e m) (e' m))
    (X : ChordAlgebra R ι) (z : ChordAlgebra R μ) :
    ChordAlgebra.glue R p r (X * ChordAlgebra.pull R ρ z) =
      ChordAlgebra.glue R p r (ChordAlgebra.pull R ρ' z * X) := by
  have he : Function.Injective e := fun i j h =>
    Option.some_injective _ (((hρ (e j) i).mpr h).symm.trans ((hρ (e j) j).mpr rfl))
  have he' : Function.Injective e' := fun i j h =>
    Option.some_injective _ (((hρ' (e' j) i).mpr h).symm.trans ((hρ' (e' j) j).mpr rfl))
  let q : ι ⊕ μ → κ × ℕ := Sum.elim (fun s => ((p s).1, 3 * (p s).2 + 1))
    (fun m => ((p (e m)).1, 3 * (p (e m)).2 + if r (e m) then 2 else 0))
  let t : ι ⊕ μ → Bool := Sum.elim r (r ∘ e)
  let low : ι ⊕ μ → ι × ℕ := Sum.elim (fun s => (s, 1)) (fun m => (e m, 0))
  let high : ι ⊕ μ → ι × ℕ := Sum.elim (fun s => (s, 0)) (fun m => (e' m, 1))
  have hlow : Function.Injective low := by
    rintro (a | a) (b | b) h
    · rw [(Prod.mk.inj h).1]
    · exact absurd (Prod.mk.inj h).2 (by decide)
    · exact absurd (Prod.mk.inj h).2 (by decide)
    · rw [he (Prod.mk.inj h).1]
  have hhigh : Function.Injective high := by
    rintro (a | a) (b | b) h
    · rw [(Prod.mk.inj h).1]
    · exact absurd (Prod.mk.inj h).2 (by decide)
    · exact absurd (Prod.mk.inj h).2 (by decide)
    · rw [he' (Prod.mk.inj h).1]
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
  set z' := ChordAlgebra.glue R (fun m => ((Sum.inr m : ι ⊕ μ), 0)) (fun _ => false) z
  have hX : X' ∈ ChordAlgebra.supportedOn R (Set.range (Sum.inl : ι → ι ⊕ μ)) := by
    refine ChordAlgebra.supportedOn_mono ?_
      (ChordAlgebra.glue_mem_supportedOn hinl _ (ChordAlgebra.mem_supportedOn_univ X))
    rintro _ ⟨a, -, rfl⟩
    exact ⟨a, rfl⟩
  have hz : z' ∈ ChordAlgebra.supportedOn R (Set.range (Sum.inr : μ → ι ⊕ μ)) := by
    refine ChordAlgebra.supportedOn_mono ?_
      (ChordAlgebra.glue_mem_supportedOn hinr _ (ChordAlgebra.mem_supportedOn_univ z))
    rintro _ ⟨a, -, rfl⟩
    exact ⟨a, rfl⟩
  have place : ∀ (c : ℕ) (f : μ → ι) (σ : ι → Option μ), (∀ a m, σ a = some m ↔ f m = a) →
      ∀ (φ : ι ⊕ μ → ι × ℕ), Function.Injective φ → (∀ m, φ (Sum.inr m) = (f m, c)) →
        ChordAlgebra.glue R φ (fun _ => false) z' = ChordAlgebra.pull R σ z := by
    intro c f σ hσ φ hφ hφr
    have hf : Function.Injective f := fun i j h =>
      Option.some_injective _ (((hσ (f j) i).mpr h).symm.trans ((hσ (f j) j).mpr rfl))
    rw [ChordAlgebra.pull_eq_glue_of_injective hσ]
    exact ChordAlgebra.glue_glue R hinr hφ (fun _ => false) (fun _ => false)
      (fun a b h => hf (Prod.mk.inj h).1) (fun m => by rw [hφr])
      (fun a b _ h => absurd h (lt_irrefl _)) (fun _ => rfl) z
  have placeX : ∀ (c : ℕ) (φ : ι ⊕ μ → ι × ℕ), Function.Injective φ →
      (∀ s, φ (Sum.inl s) = (s, c)) → ChordAlgebra.glue R φ (fun _ => false) X' = X := by
    intro c φ hφ hφl
    have h0 : Function.Injective (fun s : ι => (s, 0)) := fun a b h => (Prod.mk.inj h).1
    refine (ChordAlgebra.glue_glue R hinl hφ (fun _ => false) (fun _ => false) h0
      (t := fun _ => false) (fun m => by rw [hφl]) (fun a b _ h => absurd h (lt_irrefl _))
      (fun _ => rfl) X).trans ?_
    exact ChordAlgebra.glue_eq_self_of_mem_supportedOn h0 (fun a _ => ⟨rfl, rfl⟩)
      (ChordAlgebra.mem_supportedOn_univ X)
  have eLow : X * ChordAlgebra.pull R ρ z = ChordAlgebra.glue R low (fun _ => false) (X' * z') := by
    rw [ChordAlgebra.glue_mul_of_first hlow (S := Set.range (Sum.inr : μ → ι ⊕ μ)) ?_ _ hz,
      place 0 e ρ hρ low hlow (fun _ => rfl), placeX 1 low hlow (fun _ => rfl)]
    rintro _ ⟨b, rfl⟩
    refine ⟨rfl, ?_⟩
    rintro (a | a) hab h
    · exact Nat.zero_lt_one
    · exact absurd (congrArg Sum.inr (he h)) hab
  have eHigh : ChordAlgebra.pull R ρ' z * X =
      ChordAlgebra.glue R high (fun _ => false) (X' * z') := by
    rw [(ChordAlgebra.commute_of_supportedOn_of_disjoint (S := Set.range (Sum.inl : ι → ι ⊕ μ))
        (S' := Set.range (Sum.inr : μ → ι ⊕ μ)) ?_ hX hz).eq,
      ChordAlgebra.glue_mul_of_last hhigh (S := Set.range (Sum.inr : μ → ι ⊕ μ)) ?_ hz,
      place 1 e' ρ' hρ' high hhigh (fun _ => rfl), placeX 0 high hhigh (fun _ => rfl)]
    · rintro _ ⟨b, rfl⟩
      refine ⟨rfl, ?_⟩
      rintro (a | a) hab h
      · exact Nat.zero_lt_one
      · exact absurd (congrArg Sum.inr (he' h)) hab
    · rw [Set.disjoint_left]
      rintro _ ⟨a, rfl⟩ ⟨b, hb⟩
      exact absurd hb (by simp)
  rw [eLow, eHigh]
  have hb : ∀ c m, (p c).1 = (p (e m)).1 → c ≠ e m → (p c).2 ≠ (p (e m)).2 := fun c m h1 h2 h3 =>
    h2 (hp (Prod.ext h1 h3))
  refine (ChordAlgebra.glue_glue R hlow hp (fun _ => false) r hq (t := t) ?_ ?_ ?_ _).trans
    (ChordAlgebra.glue_glue R hhigh hp (fun _ => false) r hq (t := t) ?_ ?_ ?_ _).symm
  · rintro (a | a) <;> rfl
  · rintro (a | a) (b | b) hab hlt <;>
      simp only [q, low, Sum.elim_inl, Sum.elim_inr] at hab hlt ⊢
    · left; omega
    · by_cases hc : a = e b
      · subst hc
        right
        refine ⟨rfl, ?_⟩
        by_cases hr : r (e b) = true <;> simp_all
      · left
        have := hb a b hab hc
        split_ifs at hlt <;> omega
    · by_cases hc : b = e a
      · subst hc
        right
        refine ⟨rfl, ?_⟩
        by_cases hr : r (e a) = true <;> simp_all
      · left
        have := hb b a hab.symm hc
        split_ifs at hlt <;> omega
    · left
      have n3 : (p (e a)).2 ≠ (p (e b)).2 := fun h3 => by
        obtain rfl := he (hp (Prod.ext hab h3))
        exact lt_irrefl _ hlt
      split_ifs at hlt <;> omega
  · rintro (a | a) <;> exact (Bool.false_xor _).symm
  · rintro (a | a)
    · rfl
    · exact (hj a).line.symm
  · rintro (a | a) (b | b) hab hlt <;>
      simp only [q, high, Sum.elim_inl, Sum.elim_inr] at hab hlt ⊢
    · left; omega
    · have hjb := hj b
      by_cases hc : a = e' b
      · subst hc
        right
        refine ⟨rfl, ?_⟩
        have ho := hjb.order
        have htu := hjb.turn
        by_cases hr : r (e b) = true <;> simp_all
        omega
      · left
        have hne' : (p a).2 ≠ (p (e' b)).2 := fun h3 =>
          hc (hp (Prod.ext (hab.trans hjb.line.symm) h3))
        have ho := hjb.order
        rcases hjb.between a hab with h | h <;> split_ifs at hlt ho <;> omega
    · have hja := hj a
      by_cases hc : b = e' a
      · subst hc
        right
        refine ⟨rfl, ?_⟩
        have ho := hja.order
        have htu := hja.turn
        by_cases hr : r (e a) = true <;> simp_all
        omega
      · left
        have hne' : (p b).2 ≠ (p (e' a)).2 := fun h3 =>
          hc (hp (Prod.ext (hab.symm.trans hja.line.symm) h3))
        have ho := hja.order
        rcases hja.between b hab.symm with h | h <;> split_ifs at hlt ho <;> omega
    · left
      have hja := hj a
      have hjb := hj b
      have n1 : (p (e a)).2 ≠ (p (e' b)).2 := fun h3 =>
        hne a b (hp (Prod.ext (hab.trans hjb.line.symm) h3))
      have n2 : (p (e b)).2 ≠ (p (e' a)).2 := fun h3 =>
        hne b a (hp (Prod.ext (hab.symm.trans hja.line.symm) h3))
      have n3 : (p (e a)).2 ≠ (p (e b)).2 := fun h3 => by
        obtain rfl := he (hp (Prod.ext hab h3))
        exact lt_irrefl _ hlt
      have n4 : (p (e' a)).2 ≠ (p (e' b)).2 := fun h3 => by
        obtain rfl := he' (hp (Prod.ext (hja.line.trans (hab.trans hjb.line.symm)) h3))
        exact n3 rfl
      have ha := hja.order
      have hb' := hjb.order
      have k1 := hja.between (e b) hab.symm
      have k2 := hjb.between (e a) hab
      have k3 := hja.between (e' b) (hjb.line.trans hab.symm)
      have k4 := hjb.between (e' a) (hja.line.trans hab)
      split_ifs at hlt ha hb' <;> omega
  · rintro (a | a)
    · exact (Bool.false_xor _).symm
    · show r (e a) = xor false (r (e' a))
      rw [(hj a).turn, Bool.false_xor]

/-- **A factor passes a joint**: under a gluing a lower factor on some pieces is the same upper
factor on the pieces that continue them, on formal sums. -/
theorem glue_mul_pull_eq_pull_mul [Fintype ι] {p : ι → κ × ℕ} (hp : Function.Injective p)
    {r : ι → Bool} {e e' : μ → ι} {ρ ρ' : ι → Option μ}
    (hρ : ∀ a m, ρ a = some m ↔ e m = a) (hρ' : ∀ a m, ρ' a = some m ↔ e' m = a)
    (hne : ∀ m n, e m ≠ e' n) (hj : ∀ m, Joined p r (e m) (e' m))
    (X : CompletedChordAlgebra R ι) (z : CompletedChordAlgebra R μ) :
    CompletedChordAlgebra.glue R p r (X * CompletedChordAlgebra.pull R ρ z) =
      CompletedChordAlgebra.glue R p r (CompletedChordAlgebra.pull R ρ' z * X) := by
  apply GradedCompletion.ext
  intro d
  rw [CompletedChordAlgebra.component_glue, CompletedChordAlgebra.component_glue,
    GradedCompletion.component_mul, GradedCompletion.component_mul, map_sum, map_sum,
    ← Finset.Nat.sum_antidiagonal_swap]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [CompletedChordAlgebra.component_pull, CompletedChordAlgebra.component_pull, Prod.fst_swap,
    Prod.snd_swap]
  exact glue_mul_pull_eq_pull_mul_chordAlgebra hp hρ hρ' hne hj _ _

end StandardForms.AssociatorIndependence
