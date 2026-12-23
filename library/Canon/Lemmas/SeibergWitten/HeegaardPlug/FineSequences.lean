/-
Sequences of aligned fields with long handles, high barriers and thin strips.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FineFields

/-!
# Sequences of fine fields

A property holds for all fine fields if it holds for some field of each sequence whose fields are
finer and finer. Countably many properties of fine fields may be imposed on the sequence, each of
them on almost all of its fields. The property may depend on the number of the field: then it holds
for all fine fields for one of the numbers.

## Main results

* `SeibergWitten.HeegaardPlug.HoldsForFineFields.of_eventually`: properties of all fields `F n`.
* `SeibergWitten.HeegaardPlug.exists_holds_of_sequence`: sequences are enough.
* `SeibergWitten.HeegaardPlug.exists_holds_of_sequence_closure`: properties of points.
-/

open Filter Manifold Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : ℕ → Set (S × ℝ)} {T L : ℝ}

/-- An aligned field for the field `F n` of a plug, with its handles, their size, the size of the
balls, and the width of the strips in which the field moves. -/
structure FineField (F : ∀ n, PlugField o ι a b c (thin n) T L) (w : ℝ) (A : ℕ → Set M)
    (P : Fin g ⊕ Fin g → ℂ → S) (ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ) (ε δ : ℕ → ℝ) (n : ℕ) where
  /-- The length of the necks of the handles. -/
  neck : ℝ
  /-- The handles. -/
  handle : Handle w neck
  /-- The size of the handles. -/
  size : ℝ
  /-- The size of the balls that contain the handles. -/
  radius : ℝ
  /-- The width of the strips. -/
  width : ℝ
  /-- The aligned field. -/
  field : AlignedField (F n) (A n) handle P ν (ε n) (δ n) size radius

variable {F : ∀ n, PlugField o ι a b c (thin n) T L} {w : ℝ} {A : ℕ → Set M}
  {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ : ℕ → ℝ}
  {Q : ℕ → ∀ {n : ℕ} {d : ℝ} {H : Handle w d} {μ B : ℝ}, ℝ →
    AlignedField (F n) (A n) H P ν (ε n) (δ n) μ B → Prop}

/-- Properties of all aligned fields for almost all fields of the plug. -/
theorem HoldsForFineFields.of_eventually {Q : ∀ {n : ℕ} {d : ℝ} {H : Handle w d} {μ B : ℝ}, ℝ →
      AlignedField (F n) (A n) H P ν (ε n) (δ n) μ B → Prop}
    (h : ∀ᶠ n in atTop, ∀ N : FineField F w A P ν ε δ n, Q N.width N.field) :
    HoldsForFineFields F w A P ν ε δ Q :=
  .of_isFlat ⟨0, 0, 1, one_pos, fun _ _ _ _ _ _ _ _ _ _ _ => h.mono fun _ h => .of_forall
    fun _ H' _ _ => .of_forall fun B => .of_forall fun η => .of_forall fun μ N _ =>
      h ⟨_, H', μ, B, η, N⟩⟩

/-- **Sequences of fine fields** are enough to find a property that holds for all fine fields. -/
theorem exists_holds_of_sequence {J : Type*} [Countable J]
    {q : J → ∀ {n : ℕ} {d : ℝ} {H : Handle w d} {μ B : ℝ}, ℝ →
      AlignedField (F n) (A n) H P ν (ε n) (δ n) μ B → Prop}
    (hq : ∀ k, HoldsForFineFields F w A P ν ε δ (q k))
    (h : ∀ φ : ℕ → ℕ, StrictMono φ → ∀ N : ∀ j, FineField F w A P ν ε δ (φ j),
      (∀ k, ∀ᶠ j in atTop, q k (N j).width (N j).field) → ∃ j, Q j (N j).width (N j).field) :
    ∃ j, HoldsForFineFields F w A P ν ε δ (Q j) := by
  by_contra! h0
  obtain ⟨f, hf⟩ := exists_injective_nat J
  have h1 (m : ℕ) : ∃ᶠ n in atTop, ∃ N : FineField F w A P ν ε δ n,
      ¬Q m N.width N.field ∧ ∀ k : f ⁻¹' Iic m, q k N.width N.field := by
    by_contra h1
    have : Finite (f ⁻¹' Iic m) := (finite_Iic m).preimage hf.injOn
    have h2 : HoldsForFineFields F w A P ν ε δ fun η N =>
        (∀ k : f ⁻¹' Iic m, q k η N) → Q m η N :=
      .of_eventually ((not_frequently.1 h1).mono fun n hn N hN =>
        by_contra fun h => hn ⟨N, h, hN⟩)
    exact h0 m ((h2.and (.finite_forall fun k : f ⁻¹' Iic m => hq k)).mono
      fun _ _ _ h => h.1 h.2)
  obtain ⟨φ, hφ, h2⟩ := extraction_forall_of_frequently h1
  choose N hN hNq using h2
  obtain ⟨j, hj⟩ := h φ hφ N fun k => (eventually_ge_atTop (f k)).mono fun j hj => hNq j ⟨k, hj⟩
  exact hN j hj

/-- **Sequences of fine fields** are enough to find a property that holds for all fine fields. If
the points of a space have some properties for all fine fields, these hold for many of them on the
sequence. -/
theorem exists_holds_of_sequence_closure {J X : Type*} [Countable J] [TopologicalSpace X]
    [SecondCountableTopology X] {R : ∀ {n : ℕ} {d : ℝ} {H : Handle w d} {μ B : ℝ}, ℝ →
      AlignedField (F n) (A n) H P ν (ε n) (δ n) μ B → Prop}
    (hR : HoldsForFineFields F w A P ν ε δ R)
    {q : J → X → ∀ {n : ℕ} {d : ℝ} {H : Handle w d} {μ B : ℝ}, ℝ →
      AlignedField (F n) (A n) H P ν (ε n) (δ n) μ B → Prop}
    (h : ∀ φ : ℕ → ℕ, StrictMono φ → ∀ N : ∀ j, FineField F w A P ν ε δ (φ j),
      (∀ j, R (N j).width (N j).field) → (∀ k, {x | HoldsForFineFields F w A P ν ε δ (q k x)} ⊆
        closure {x | ∀ᶠ j in atTop, q k x (N j).width (N j).field}) →
          ∃ j, Q j (N j).width (N j).field) :
    ∃ j, HoldsForFineFields F w A P ν ε δ (Q j) := by
  choose t ht htd using fun k => TopologicalSpace.exists_countable_dense
    {x | HoldsForFineFields F w A P ν ε δ (q k x)}
  have h1 (k : J) : Countable (t k) := (ht k).to_subtype
  obtain ⟨j, hj⟩ := exists_holds_of_sequence (Q := fun j {_ _ _ _ _} η N => R η N → Q j η N)
    (J := Σ k, t k) (q := fun k => q k.1 k.2.1) (fun k => k.2.1.2) fun φ hφ N hN => by
      by_contra! h3
      obtain ⟨j, hj⟩ := h φ hφ N (fun j => (h3 j).1) fun k =>
        (Subtype.dense_iff.1 (htd k)).trans (closure_mono (by
          rintro _ ⟨x, hx, rfl⟩
          exact hN ⟨k, x, hx⟩))
      exact (h3 j).2 hj
  exact ⟨j, (hR.and hj).mono fun _ _ _ h => h.2 h.1⟩

end SeibergWitten.HeegaardPlug
