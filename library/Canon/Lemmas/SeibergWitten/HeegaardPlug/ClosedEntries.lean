/-
The entries of the closed way.
-/
import Canon.Lemmas.MonopoleFloer.Lines.SquareEntries
import Canon.Lemmas.SeibergWitten.HeegaardPlug.CopyWay
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StraightWay

/-!
# The entries of the closed way

A closed way of fields leads from a still field to one whose lines run once more around a handle.
The normal maps along its seven parts have entries between the generators with one label.  Their
product is the entry of the way through the field of the plug.

## Main result

* `SeibergWitten.HeegaardPlug.IsCopyWay.hasEntry`
-/

open Manifold MonopoleFloer FurtherProofs.MonopoleKnot Set
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y]
  {o : Manifold.Orientation (𝓡 3) Y} {Λ : Type*} {A : Λ → ℝ}
  {lab : GradedLabel A → Set (MonopoleFloer.Field Y)} {a h : ℝ} {l : Λ} {σ : SignSystem A a}

/-- **The closed way and the way through the field of the plug** have the same entry: the product of
the entries of the seven parts of the closed way. -/
theorem IsCopyWay.hasEntry {G G₀ G₁ : ExactField o} {L L' : Set Y} {Φ Θ Θ' : ℝ → Y ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y}
    {K K' : ℝ × ℝ → ExactField o} (hK : IsCopyWay G₁ L Φ Θ Θ' K)
    (hK' : IsStraightWay G G₀ G₁ L' K K') {r : ℝ} {P P' : DataPath Y (ℝ × ℝ)}
    (hP : ∀ p, P.frame p = (fun k y => -(K p).frame k y) ∧ P.form p = r • (K p).field)
    (hP' : ∀ p, P'.frame p = (fun k y => -(K' p).frame k y) ∧ P'.form p = r • (K' p).field)
    (hd : P.direction = P'.direction) (hC : P.HasPathWays (Icc 0 6 ×ˢ Icc 0 1) h lab a)
    (hC' : P'.HasPathWays (Icc 0 7 ×ˢ Icc 0 1) h lab a) (hl : A l ≤ a) {c : Fin 7 → ℤ}
    (h1 : ∀ k : Fin 6, P.HasEntry (Icc 0 6 ×ˢ Icc 0 1) h lab l σ (k, 0) (k + 1, 0) (c k.castSucc))
    (h2 : P'.HasEntry (Icc 0 7 ×ˢ Icc 0 1) h lab l σ (6, 1) (7, 1) (c (Fin.last 6)))
    (h3 : ∀ k : Fin 6, P.HasOnly lab l σ (k + 1, 0)) :
    P'.HasEntry (Icc 0 7 ×ˢ Icc 0 1) h lab l σ (0, 0) (7, 0) (∏ k, c k) := by
  have h4 (k : ℕ) (hk : k < 6) : P.HasEntry (Icc 0 6 ×ˢ Icc 0 1) h lab l σ ((k : ℝ), 0)
      (((k + 1 : ℕ) : ℝ), 0) (c ⟨k, by omega⟩) := by
    push_cast
    exact h1 ⟨k, hk⟩
  have h5 (k : ℕ) (hk : k < 6) : P.HasOnly lab l σ (((k + 1 : ℕ) : ℝ), 0) := by
    push_cast
    exact h3 ⟨k, hk⟩
  have h6 := (((((h4 0 (by norm_num)).trans hl (h4 1 (by norm_num)) (h5 0 (by norm_num))).trans hl
    (h4 2 (by norm_num)) (h5 1 (by norm_num))).trans hl (h4 3 (by norm_num))
    (h5 2 (by norm_num))).trans hl (h4 4 (by norm_num)) (h5 3 (by norm_num))).trans hl
    (h4 5 (by norm_num)) (h5 4 (by norm_num))
  have h7 := h5 5 (by norm_num)
  simp only [Nat.cast_zero, Nat.reduceAdd, Nat.cast_ofNat] at h6 h7
  have h8 := DataPath.HasEntry.of_squares (by norm_num) (by norm_num) hC hC' hd ?_ ?_ ?_ hl h6 h2 h7
  · rw [Fin.prod_univ_seven]
    exact h8
  · rintro u (rfl | rfl) v v'
    · rw [(hP _).1, (hP _).1, (hP _).2, (hP _).2, (hK.start v).1, (hK.start v').1, (hK.start v).2,
        (hK.start v').2]
      exact ⟨rfl, rfl⟩
    · rw [(hP _).1, (hP _).1, (hP _).2, (hP _).2, (hK.finish v).1, (hK.finish v').1,
        (hK.finish v).2, (hK.finish v').2]
      exact ⟨rfl, rfl⟩
  · rintro u (rfl | rfl) v v'
    · rw [(hP' _).1, (hP' _).1, (hP' _).2, (hP' _).2, hK'.frame_eq, hK'.frame_eq, hK'.field_start,
        hK'.field_start]
      exact ⟨rfl, rfl⟩
    · rw [(hP' _).1, (hP' _).1, (hP' _).2, (hP' _).2, hK'.frame_eq, hK'.frame_eq, hK'.field_finish,
        hK'.field_finish]
      exact ⟨rfl, rfl⟩
  · intro u hu
    rw [(hP _).1, (hP' _).1, (hP _).2, (hP' _).2, hK'.frame_eq, hK.frame_middle,
      hK'.field_eq u hu.2]
    exact ⟨rfl, rfl⟩

end SeibergWitten.HeegaardPlug
