/-
The points near which a still field does not change when its lines are wound.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.TurnedHandle

/-!
# Calm points

A winding of a handle carries a still field to another one, up to a change off the lines of the
latter, the inner part of the handle, and all points off this handle.

* `SeibergWitten.HeegaardPlug.AlignedField.calm`: these points.
* `SeibergWitten.HeegaardPlug.AlignedField.eventually_field_eq`: the two fields agree near them.
-/

open Filter HeegaardFloer Manifold Metric Set SymmetricProductSpace Topology
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d}
  {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ}

/-- The points near which nothing changes, if the lines lead the points `x j` to the handles: these
lines, a ball of the handle `j`, and all points off this handle. -/
def AlignedField.calm (N : AlignedField F A H P ν ε δ μ B) (y : SymmetricProductSpace S g)
    (x : Fin g ⊕ Fin g → ℝ) (j : Fin g ⊕ Fin g) : Set M :=
  N.stillLines y x ∪ N.handle j '' closedBall 0 (H.radius 0) ∪ (N.handle j).targetᶜ

variable {N : AlignedField F A H P ν ε δ μ B} {y : SymmetricProductSpace S g}
  {x : Fin g ⊕ Fin g → ℝ} {j : Fin g ⊕ Fin g}

/-- **The wound still field is the other still field** near the calm points of the latter. -/
theorem AlignedField.eventually_field_eq [T2Space M] (hδ : 0 < δ) (hB : H.radius 0 < B)
    (hε : ε ∈ Ioo 0 (1 / 2))
    (hF : ∀ x ∈ F.page.source, x.2 ∈ Ioo (1 + ε) (2 - ε) → F.page x ∉ A)
    (hline : ∀ p ∈ ball 0 B, ∀ r : ℝ, ∀ t ∈ Ico 0 (N.delay j),
      N.line j (r, t) = N.handle j p → p 2 = 0) {G G' : ExactField o} (hG : G.frame = G'.frame)
    {l : ℝ} (hl : H.radius 0 < 2 * l) (h : ∃ K ⊆ ball 0 B, IsCompact K ∧
      (∀ p ∈ K, p 2 ≠ 0 ∧ (H.radius 1 ≤ √(p 0 ^ 2 + p 1 ^ 2) ∨ 2 * l ≤ |p 2|)) ∧
      ∀ x ∉ N.handle j '' K, extDeriv (𝓡 3) G.form x = extDeriv (𝓡 3) G'.form x) :
    ∀ᶠ z in 𝓝ˢ (N.calm y x j), G.field z = G'.field z := by
  obtain ⟨K, hKB, hK, hK', h⟩ := h
  have hs : ball 0 B ⊆ (N.handle j).source := (N.isScaled j).source_eq.ge
  have h1 : IsClosed (N.handle j '' K) :=
    (hK.image_of_continuousOn ((N.handle j).continuousOn.mono (hKB.trans hs))).isClosed
  refine mem_of_superset (h1.isOpen_compl.mem_nhdsSet.2 ?_) fun z hz => funext fun k => ?_
  · rintro _ hz ⟨p, hp, rfl⟩
    rcases hz with (hz | ⟨q, hq, hqp⟩) | hz
    · refine (hK' p hp).1 ?_
      obtain ⟨r, -, rfl⟩ | ⟨r, t, ht, -, h2⟩ := exists_eq_of_mem_stillLines hδ hB hε hF (hKB hp) hz
      exacts [rfl, hline p (hKB hp) r t ht h2]
    · have hq := mem_closedBall_zero_iff.1 hq
      obtain rfl := (N.handle j).injOn (hs (mem_ball_zero_iff.2 (hq.trans_lt hB))) (hs (hKB hp)) hqp
      refine (hK' q hp).2.elim (fun h2 => ?_) fun h2 => ?_
      · refine (h2.trans (le_trans ?_ hq)).not_gt (H.strictMono_radius one_pos)
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
        exact Real.sqrt_le_sqrt (by simp [sq_nonneg])
      · linarith [PiLp.norm_apply_le q 2, Real.norm_eq_abs (q 2)]
    · exact hz ((N.handle j).map_source (hs (hKB hp)))
  · rw [G.field_apply, G'.field_apply, h z hz, hG]

end SeibergWitten.HeegaardPlug
