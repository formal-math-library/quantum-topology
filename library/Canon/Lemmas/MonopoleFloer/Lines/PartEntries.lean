/-
Entries of normal maps along ways that are cut into parts.
-/
import Canon.Lemmas.MonopoleFloer.Lines.SquareEntries

/-!
# Ways that are cut into parts

A way is cut into parts, and each part is a path of data of its own. If late data at the cuts have
one generator with the label, then the entry of the normal maps along the way is the product of the
entries along the parts.

## Main result

* `FurtherProofs.MonopoleKnot.DataPath.HasEntry.of_parts`
-/

open Manifold MonopoleFloer Set
open scoped ContDiff Manifold

noncomputable section

namespace FurtherProofs.MonopoleKnot.DataPath

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] {V : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V] {Λ : Type*} {A : Λ → ℝ}
  {lab : GradedLabel A → Set (MonopoleFloer.Field Y)} {a h : ℝ} {l : Λ} {σ : SignSystem A a}
  {P : DataPath Y V} {C : Set V}

/-- **Many ways, one after the other.** -/
theorem HasEntry.prod (hl : A l ≤ a) {M : ℕ} (hM : 0 < M) {p : ℕ → V} {c : Fin M → ℤ}
    (h1 : ∀ i : Fin M, P.HasEntry C h lab l σ (p i) (p (i + 1)) (c i))
    (h2 : ∀ i < M, P.HasOnly lab l σ (p i)) : P.HasEntry C h lab l σ (p 0) (p M) (∏ i, c i) := by
  induction M, hM using Nat.le_induction with
  | base => simpa using h1 0
  | succ M _ ih =>
    rw [Fin.prod_univ_castSucc]
    exact (ih (fun i => h1 i.castSucc) fun i hi => h2 i (by omega)).trans hl (h1 (Fin.last M))
      (h2 M M.lt_succ_self)

/-- **A way that is cut into parts.** Each part is a path of data of its own. -/
theorem HasEntry.of_parts (hl : A l ≤ a) {τ : ℝ → V} (hτ : ContDiff ℝ ∞ τ)
    (hτC : MapsTo τ (Icc 0 1) C) {M : ℕ} (hM : 0 < M) {t : ℕ → ℝ}
    (ht : ∀ i ≤ M, t i ∈ Icc (0 : ℝ) 1) {Q : Fin M → DataPath Y}
    (hd : ∀ i, (Q i).direction = P.direction)
    (he : ∀ i : Fin M, ∀ u ∈ Icc (0 : ℝ) 1, let p := τ (t i + u * (t (i + 1) - t i))
      (Q i).frame u = P.frame p ∧ (Q i).form u = P.form p)
    (hQ : ∀ i, (Q i).HasPathWays (Icc 0 1) h lab a) {c : Fin M → ℤ}
    (h1 : ∀ i, (Q i).HasEntry (Icc 0 1) h lab l σ 0 1 (c i))
    (h2 : ∀ i < M, P.HasOnly lab l σ (τ (t i))) :
    P.HasEntry C h lab l σ (τ (t 0)) (τ (t M)) (∏ i, c i) := by
  refine .prod (p := fun i => τ (t i)) hl hM (fun i => ?_) h2
  let q := Real.smoothTransition
  have hq (u : ℝ) : q u ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  have h3 := HasEntry.of_eq (P' := P) (C' := C) (σ := σ) (c := c i) (hQ i)
    Real.smoothTransition.contDiff (fun u _ => hq u)
    (τ' := fun u => τ (t i + q u * (t (i + 1) - t i))) (by fun_prop)
    (fun u _ => hτC ((convex_Icc (0 : ℝ) 1).add_smul_sub_mem (ht i i.2.le) (ht (i + 1) i.2) (hq u)))
    (hd i) (fun u => he i _ (hq u)) hl
  simp only [q, Real.smoothTransition.zero, Real.smoothTransition.one, zero_mul, add_zero, one_mul,
    add_sub_cancel] at h3
  exact h3 (h1 i)

end FurtherProofs.MonopoleKnot.DataPath
