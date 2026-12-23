import Mathlib.Algebra.Module.Torsion.Free
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.Tactic.Module

/-!
# Cyclic vectors over two charts

Let `N` and `e` be operators on a module over derivations `Δ` and `D` of a domain `B`, and let `y`
be a vector killed by `N`, so that the commutator of `N` and `e` is multiplication by `f` on the
vectors `y, e y, e² y, …`. If these are not independent, the first relation between them has a
coefficient `τ` with `Δ τ = r f`. So `τ` is regular on each chart where `f` is, if `Δ` has no stable
ideals there.

* `Derivation.IsCyclic`: the operators.
* `Derivation.IsCyclic.exists_add_eq_nsmul`: if `f` is regular on one chart and `f - Δ g` on
  another, a multiple of `g` is a sum of functions on the charts.
-/

open Submodule

namespace Derivation

variable {k B V : Type*} [CommRing k] [CommRing B] [Algebra k B] [AddCommGroup V] [Module B V]

/-- Operators `N` and `e` over derivations `Δ` and `D`, and the vectors `y j` obtained by `e` from a
vector killed by `N`; their commutator on them is the multiplication by `f`. -/
structure IsCyclic (Δ D : Derivation k B B) (N e : V →+ V) (f : B) (y : ℕ → V) : Prop where
  apply_smul : ∀ b v, N (b • v) = Δ b • v + b • N v
  apply_smul' : ∀ b v, e (b • v) = D b • v + b • e v
  apply_zero : N (y 0) = 0
  apply_eq : ∀ j, e (y j) = y (j + 1)
  apply_succ : ∀ j, N (y (j + 1)) = e (N (y j)) + f • y j

namespace IsCyclic

variable {Δ D : Derivation k B B} {N e : V →+ V} {f : B} {y : ℕ → V} (h : IsCyclic Δ D N e f y)

private theorem span_le_span {i j : ℕ} (h : i ≤ j) :
    span B (y '' Set.Iio i) ≤ span B (y '' Set.Iio j) :=
  span_mono (Set.image_mono (Set.Iio_subset_Iio h))

private theorem mem_span {i j : ℕ} (h : i < j) : y i ∈ span B (y '' Set.Iio j) :=
  subset_span ⟨i, h, rfl⟩

include h

private theorem apply_succ_sub_mem (j : ℕ) :
    N (y (j + 1)) - ((j + 1 : ℕ) * f) • y j ∈ span B (y '' Set.Iio j) := by
  have hF {j : ℕ} {v : V} (hv : v ∈ span B (y '' Set.Iio j)) :
      e v ∈ span B (y '' Set.Iio (j + 1)) := by
    induction hv using span_induction with
    | mem v hv =>
      obtain ⟨i, hi, rfl⟩ := hv
      exact h.apply_eq i ▸ mem_span (Nat.succ_lt_succ hi)
    | zero => simp
    | add v w _ _ hv hw => simpa using add_mem hv hw
    | smul b v hv' hv =>
      rw [h.apply_smul']
      exact add_mem (smul_mem _ _ (span_le_span j.le_succ hv')) (smul_mem _ _ hv)
  induction j with
  | zero => simp [h.apply_succ, h.apply_zero]
  | succ j ih =>
    have h₁ := add_mem (hF ih) (smul_mem _ (D ((j + 1 : ℕ) * f)) (mem_span j.lt_succ_self))
    rw [map_sub, h.apply_smul', h.apply_eq] at h₁
    convert h₁ using 1
    rw [h.apply_succ]
    push_cast
    module

private theorem apply_self_mem (j : ℕ) : N (y j) ∈ span B (y '' Set.Iio j) := by
  rcases j with _ | j
  · simp [h.apply_zero]
  · simpa using add_mem (span_le_span j.le_succ (h.apply_succ_sub_mem j))
      (smul_mem _ ((j + 1 : ℕ) * f) (mem_span j.lt_succ_self))

private theorem apply_mem {j : ℕ} {v : V} (hv : v ∈ span B (y '' Set.Iio j)) :
    N v ∈ span B (y '' Set.Iio j) := by
  induction hv using span_induction with
  | mem v hv =>
    obtain ⟨i, hi, rfl⟩ := hv
    exact span_le_span (le_of_lt hi) (h.apply_self_mem i)
  | zero => simp
  | add v w _ _ hv hw => simpa using add_mem hv hw
  | smul b v hv' hv =>
    rw [h.apply_smul]
    exact add_mem (smul_mem _ _ hv') (smul_mem _ _ hv)

variable [IsDomain B]

/-- The coefficient of the first relation is regular on a chart. -/
private theorem exists_chart {A : Type*} [CommRing A] {i : A →+* B} {d : A → A}
    (hd : ∀ a, Δ (i a) = i (d a)) (hA : ∀ I : Ideal A, (∀ a ∈ I, d a ∈ I) → I ≠ ⊥ → I = ⊤)
    (hi : ∀ b, ∃ a, i a ≠ 0 ∧ i a * b ∈ i.range) {g : B} (hf : f - Δ g ∈ i.range) {q : ℕ}
    (hq : ∃ s ≠ (0 : B), s • y (q + 1) ∈ span B (y '' Set.Iio (q + 1))) :
    ∃ t, y (q + 1) - (i t + (q + 1 : ℕ) * g) • y q ∈ span B (y '' Set.Iio q) := by
  let F := span B (y '' Set.Iio q)
  let I : Ideal A :=
    { carrier := {s | ∃ t, i s • y (q + 1) - (i t + (q + 1 : ℕ) * (i s * g)) • y q ∈ F}
      add_mem' := by
        rintro s s' ⟨t, ht⟩ ⟨t', ht'⟩
        refine ⟨t + t', ?_⟩
        convert add_mem ht ht' using 1
        simp only [map_add]
        module
      zero_mem' := ⟨0, by simp⟩
      smul_mem' := by
        rintro a s ⟨t, ht⟩
        refine ⟨a * t, ?_⟩
        convert smul_mem F (i a) ht using 1
        simp only [smul_eq_mul, map_mul]
        module }
  have hI : I = ⊤ := by
    refine hA I (fun s ⟨t, ht⟩ ↦ ?_) ?_
    · obtain ⟨c, hc⟩ := hf
      refine ⟨d t - (q + 1 : ℕ) * (s * c), ?_⟩
      have h₁ := h.apply_mem ht
      have h₂ := smul_mem F (i s) (h.apply_succ_sub_mem q)
      have h₃ := smul_mem F (i t + (q + 1 : ℕ) * (i s * g)) (h.apply_self_mem q)
      convert add_mem (sub_mem h₁ h₂) h₃ using 1
      simp only [map_sub, h.apply_smul, map_add, map_mul, hc, leibniz, hd, smul_eq_mul, map_natCast,
        _root_.map_natCast]
      module
    · obtain ⟨s, hs, hs'⟩ := hq
      rw [← Order.succ_eq_add_one q, Order.Iio_succ_eq_insert, Set.image_insert_eq,
        mem_span_insert] at hs'
      obtain ⟨b, w, hw, hs'⟩ := hs'
      obtain ⟨a, ha, a', ha'⟩ := hi s
      obtain ⟨c, hc, c', hc'⟩ := hi (b - (q + 1 : ℕ) * (s * g))
      refine (Submodule.ne_bot_iff I).2 ⟨c * a', ⟨a * c', ?_⟩, fun h0 ↦ ?_⟩
      · convert smul_mem F (i c * i a) hw using 1
        have : w = s • y (q + 1) - b • y q := eq_sub_of_add_eq' hs'.symm
        simp only [map_mul, ha', hc', this]
        module
      · have := congrArg i h0
        rw [map_mul, map_zero, ha'] at this
        exact mul_ne_zero hc (mul_ne_zero ha hs) this
  obtain ⟨t, ht⟩ : (1 : A) ∈ I := hI ▸ mem_top
  exact ⟨t, by simpa using ht⟩

/-- **Cyclic vectors over two charts.** If `f` is regular on one chart and `f - Δ g` on another, a
multiple of `g` is a sum of functions on the charts. -/
theorem exists_add_eq_nsmul [Module.IsTorsionFree B V] [IsNoetherianRing B] (hy : y 0 ≠ 0)
    {M : Submodule B V} (hM : M.FG) (hyM : ∀ j, y j ∈ M) {A₀ A₁ : Type*} [CommRing A₀] [CommRing A₁]
    {i₀ : A₀ →+* B} {i₁ : A₁ →+* B} {d₀ : A₀ → A₀} {d₁ : A₁ → A₁} (hd₀ : ∀ a, Δ (i₀ a) = i₀ (d₀ a))
    (hd₁ : ∀ a, Δ (i₁ a) = i₁ (d₁ a))
    (h₀ : ∀ I : Ideal A₀, (∀ a ∈ I, d₀ a ∈ I) → I ≠ ⊥ → I = ⊤)
    (h₁ : ∀ I : Ideal A₁, (∀ a ∈ I, d₁ a ∈ I) → I ≠ ⊥ → I = ⊤)
    (hi₀ : ∀ b, ∃ a, i₀ a ≠ 0 ∧ i₀ a * b ∈ i₀.range)
    (hi₁ : ∀ b, ∃ a, i₁ a ≠ 0 ∧ i₁ a * b ∈ i₁.range) {g : B} (hf₀ : f ∈ i₀.range)
    (hf₁ : f - Δ g ∈ i₁.range) : ∃ q : ℕ, ∃ a₀ a₁, (q + 1) • g = i₀ a₀ + i₁ a₁ := by
  classical
  have hex : ∃ j, ∃ s ≠ (0 : B), s • y j ∈ span B (y '' Set.Iio j) := by
    have := isNoetherian_of_fg_of_noetherian M hM
    obtain ⟨j, hj⟩ := monotone_stabilizes_iff_noetherian.2 this
      ⟨fun j ↦ (span B (y '' Set.Iio j)).comap M.subtype, fun _ _ h ↦ comap_mono (span_le_span h)⟩
    have : (⟨y j, hyM j⟩ : M) ∈ (span B (y '' Set.Iio (j + 1))).comap M.subtype :=
      mem_span j.lt_succ_self
    exact ⟨j, 1, one_ne_zero, (one_smul B (y j)).symm ▸ (hj _ j.le_succ).ge this⟩
  obtain ⟨q, hq⟩ : ∃ q, Nat.find hex = q + 1 := Nat.exists_eq_succ_of_ne_zero fun h0 ↦ by
    obtain ⟨s, hs, hs'⟩ := h0 ▸ Nat.find_spec hex
    have : s • y 0 = 0 := by simpa using hs'
    exact (smul_ne_zero hs hy) this
  have hmin (s : B) (hs : s • y q ∈ span B (y '' Set.Iio q)) : s = 0 := by
    by_contra hne
    exact Nat.find_min hex (hq ▸ q.lt_succ_self) ⟨s, hne, hs⟩
  have hdep := hq ▸ Nat.find_spec hex
  obtain ⟨t₀, ht₀⟩ := h.exists_chart hd₀ h₀ hi₀ (g := 0) (by simpa using hf₀) hdep
  obtain ⟨t₁, ht₁⟩ := h.exists_chart hd₁ h₁ hi₁ hf₁ hdep
  refine ⟨q, t₀, -t₁, ?_⟩
  have := hmin (i₀ t₀ - i₁ t₁ - (q + 1 : ℕ) * g) (by
    convert sub_mem ht₁ ht₀ using 1
    module)
  rw [map_neg, nsmul_eq_mul, ← sub_eq_add_neg]
  exact (sub_eq_zero.1 this).symm

end IsCyclic

end Derivation
