/-
The turn of a handle from the square between the two ways.
-/
import Canon.Lemmas.MonopoleFloer.Lines.NormalTurns
import Canon.Lemmas.MonopoleFloer.Lines.SquareEntries
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StraightWay

/-!
# Turns from straight ways

The straight way leads from one still field through the field of the plug to another one.  Its two
halves are segments.  So the normal maps along the segments have the same entries as those over the
square which joins the straight way with the closed one.

## Main result

* `SeibergWitten.HeegaardPlug.IsStraightWay.hasTurn`
-/

open Filter Finsupp Manifold MonopoleFloer Set
open FurtherProofs.MonopoleKnot
open scoped ContDiff Manifold Topology

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y]
  {o : Manifold.Orientation (𝓡 3) Y} {Λ : Type*} {A : Λ → ℝ}
  {lab : GradedLabel A → Set (MonopoleFloer.Field Y)} {a : ℝ}

/-- **The straight way gives the turn.** The normal maps from data near `G₁` to data near `G₀`,
through data near the field `G` of the plug, have the entry of the normal maps over the square. -/
theorem IsStraightWay.hasTurn {G G₀ G₁ : ExactField o} {L : Set Y} {K K' : ℝ × ℝ → ExactField o}
    (hK : IsStraightWay G G₀ G₁ L K K') {r h : ℝ} {Q : DataPath Y} {P : DataPath Y (ℝ × ℝ)}
    (hP : ∀ p, P.frame p = Q.frame r ∧ P.form p = r • (K' p).field) (hd : P.direction = Q.direction)
    (hC : P.HasPathWays (Icc 0 7 ×ˢ Icc 0 1) h lab a)
    (h0 : Q.HasSegment r h (r • G.field) (r • G₀.field) lab a)
    (h1 : Q.HasSegment r h (r • G.field) (r • G₁.field) lab a) {l : Λ} (hl : A l ≤ a)
    {σ : SignSystem A a} {σ' : (Y → Fin 3 → ℝ) → GeneratorSigns (Q.datum r) lab a}
    (hσ : ∀ {w : ℝ × ℝ → Y → Fin 3 → ℝ} (hw : Q.AreForms r w) p X g μ, σ' (w p) X g μ →
      σ _ _ (X.on hw p) g μ) {c : ℤ}
    (hc : P.HasEntry (Icc 0 7 ×ˢ Icc 0 1) h lab l σ (0, 0) (7, 0) c) :
    Q.HasTurn r h (r • G.field) (r • G₁.field) (r • G₀.field) l σ' c := by
  obtain ⟨z, hw, rfl⟩ := DataPath.exists_eq_toPath (fun p => (hP p).1) hd
  set q := Real.smoothTransition with hq
  have q0 : q 0 = 0 := Real.smoothTransition.zero
  have q1 : q 1 = 1 := Real.smoothTransition.one
  have qI (t : ℝ) : q t ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩
  have qc : ContDiff ℝ ∞ q := Real.smoothTransition.contDiff
  have hf (u : ℝ) : z (u, 0) = r • ((1 - q (u - 6)) • ((1 - q u) • G₁.field + q u • G.field) +
      q (u - 6) • G₀.field) := by
    exact ((hP _).2.trans (congrArg (r • ·) (hK.field_official u)))
  have s1 : hw.IsSegment (Icc 0 7 ×ˢ Icc 0 1) h lab a (r • G.field) (r • G₁.field) (1, 0) (0, 0)
      (fun u => (1 - q u, 0)) fun u => 1 - q (1 - q u) := by
    have h2 : ContDiff ℝ ∞ fun u => (1 - q u, (0 : ℝ)) :=
      (contDiff_const.sub qc).prodMk contDiff_const
    have h3 : MapsTo (fun u => (1 - q u, (0 : ℝ))) (Icc 0 1) (Icc 0 7 ×ˢ Icc 0 1) := fun u _ =>
      ⟨⟨by linarith [(qI u).2], by linarith [(qI u).1]⟩, le_rfl, zero_le_one⟩
    refine ⟨h2, h3, by simp [q0], by simp [q1],
      contDiff_const.sub (qc.comp (contDiff_const.sub qc)),
      fun u _ => ⟨by linarith [(qI (1 - q u)).2], by linarith [(qI (1 - q u)).1]⟩, by simp [q0, q1],
      by simp [q0, q1], fun u => ?_, hC.hasWays_comp h2 h3, h1⟩
    have h4 : q (1 - q u - 6) = 0 :=
      Real.smoothTransition.zero_of_nonpos (by linarith [(qI u).1])
    rw [hf, h4]
    module
  have s2 : hw.IsSegment (Icc 0 7 ×ˢ Icc 0 1) h lab a (r • G.field) (r • G₀.field) (1, 0) (7, 0)
      (fun u => (1 + 6 * q u, 0)) fun u => q (6 * q u - 5) := by
    have h2 : ContDiff ℝ ∞ fun u => (1 + 6 * q u, (0 : ℝ)) :=
      (contDiff_const.add (contDiff_const.mul qc)).prodMk contDiff_const
    have h3 : MapsTo (fun u => (1 + 6 * q u, (0 : ℝ))) (Icc 0 1) (Icc 0 7 ×ˢ Icc 0 1) := fun u _ =>
      ⟨⟨by linarith [(qI u).1], by linarith [(qI u).2]⟩, le_rfl, zero_le_one⟩
    refine ⟨h2, h3, by simp [q0], by norm_num [q1],
      qc.comp ((contDiff_const.mul qc).sub contDiff_const), fun u _ => qI _, ?_, by norm_num [q1],
      fun u => ?_, hC.hasWays_comp h2 h3, h0⟩
    · exact Real.smoothTransition.zero_of_nonpos (by norm_num [q0])
    · have h4 : q (1 + 6 * q u) = 1 :=
        Real.smoothTransition.one_of_one_le (by linarith [(qI u).1])
      rw [hf, h4, show 1 + 6 * q u - 6 = 6 * q u - 5 by ring]
      module
  refine DataPath.AreForms.hasTurn hC.hasWays s1 s2 hl hc (fun X g μ hμ => hσ hw _ _ _ _ ?_)
    fun X g μ hμ => hσ hw _ _ _ _ ?_
  · have h5 : z (0, 0) = r • G₁.field := (hP _).2.trans (congrArg (r • ·) (hK.field_start 0))
    rwa [h5]
  · have h5 : z (7, 0) = r • G₀.field := (hP _).2.trans (congrArg (r • ·) (hK.field_finish 0))
    rwa [h5]

end SeibergWitten.HeegaardPlug
