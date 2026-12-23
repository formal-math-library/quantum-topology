/-
Normal maps between still fields agree with those through the field of the plug.
-/
import Canon.Lemmas.MonopoleFloer.Lines.NormalTurns
import Canon.Lemmas.MonopoleFloer.Lines.SquareEntries
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StraightWay

/-!
# Normal maps between still fields

The segment between two still fields is one side of a square, and the other sides lead through the
field of the plug.  So the normal maps along the segment agree with those through the field of the
plug.

## Main result

* `SeibergWitten.HeegaardPlug.IsStraightWay.exists_isNormalMap`
-/

open Filter Manifold MonopoleFloer FurtherProofs.MonopoleKnot Set
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y]
  {o : Manifold.Orientation (𝓡 3) Y} {Λ : Type*} {A : Λ → ℝ}
  {lab : GradedLabel A → Set (MonopoleFloer.Field Y)} {a : ℝ}

/-- **Normal maps along the segment** between two fields agree with those through the field `G`. -/
theorem IsStraightWay.exists_isNormalMap {G G₀ G₁ : ExactField o} {L : Set Y}
    {K K' : ℝ × ℝ → ExactField o} (hK : IsStraightWay G G₀ G₁ L K K')
    (hK1 : ∀ p, (K p).field = AffineMap.lineMap G₁.field G₀.field (Real.smoothTransition p.1))
    {r h : ℝ} {Q : DataPath Y} {P : DataPath Y (ℝ × ℝ)}
    (hP : ∀ p, P.frame p = Q.frame r ∧ P.form p = r • (K' p).field) (hd : P.direction = Q.direction)
    (hC : P.HasPathWays (Icc 0 7 ×ˢ Icc 0 1) h lab a)
    (h0 : Q.HasSegment r h (r • G.field) (r • G₀.field) lab a)
    (h1 : Q.HasSegment r h (r • G.field) (r • G₁.field) lab a)
    (hb : Q.AreForms r fun t => r • AffineMap.lineMap G₁.field G₀.field (Real.smoothTransition t)) :
    ∃ (N : Q.Nets r) (N₁ : hb.toPath.Net (Icc 0 1)), ∀ {q₀ q q'},
      (Q.datum r).TendsTo q₀ (r • G.field) → (Q.datum r).TendsTo q (r • G₁.field) →
      (Q.datum r).TendsTo q' (r • G₀.field) → ∀ᶠ k in atTop,
        ∀ {X X' : (Q.datum r).LabelledDatum lab a} {F}, X.perturbation = q k →
          X'.perturbation = q' k → X.IsEquiv X' F →
          DataPath.IsNormalWay N₁ h (X.on hb 0) (X'.on hb 1) F →
          Q.IsNormalMap r h (r • G.field) (r • G₁.field) (r • G₀.field) N (q₀ k) X X' F := by
  obtain ⟨z, hw, rfl⟩ := DataPath.exists_eq_toPath (fun p => (hP p).1) hd
  set q := Real.smoothTransition with hq
  have q0 {t : ℝ} (ht : t ≤ 0) : q t = 0 := Real.smoothTransition.zero_of_nonpos ht
  have q1 {t : ℝ} (ht : 1 ≤ t) : q t = 1 := Real.smoothTransition.one_of_one_le ht
  have qI (t : ℝ) : q t ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩
  have qc : ContDiff ℝ ∞ q := Real.smoothTransition.contDiff
  have hf (u : ℝ) : z (u, 0) = r • ((1 - q (u - 6)) • ((1 - q u) • G₁.field + q u • G.field) +
      q (u - 6) • G₀.field) := (hP _).2.trans (congrArg (r • ·) (hK.field_official u))
  have hf0 (v : ℝ) : z (0, v) = r • G₁.field := (hP _).2.trans (congrArg (r • ·) (hK.field_start v))
  have hf7 (v : ℝ) : z (7, v) = r • G₀.field :=
    (hP _).2.trans (congrArg (r • ·) (hK.field_finish v))
  have hf1 (u : ℝ) : z (u, 1) = r • AffineMap.lineMap G₁.field G₀.field (q u) := by
    refine (hP _).2.trans (congrArg (r • ·) ?_)
    obtain hu | hu := le_total u 6
    · rw [hK.field_eq u hu, hK1]
    · rw [hK.field_last u hu, hK1, q1 (by norm_num), q1 (by linarith),
        AffineMap.lineMap_apply_one]
      module
  have s1 : hw.IsSegment (Icc 0 7 ×ˢ Icc 0 1) h lab a (r • G.field) (r • G₁.field) (1, 0) (0, 1)
      (fun u => (1 - q (2 * u), q (2 * u - 1))) fun u => 1 - q (1 - q (2 * u)) := by
    have h2 : ContDiff ℝ ∞ fun u => (1 - q (2 * u), q (2 * u - 1)) := by fun_prop
    have h3 : MapsTo (fun u => (1 - q (2 * u), q (2 * u - 1))) (Icc 0 1) (Icc 0 7 ×ˢ Icc 0 1) :=
      fun u _ => ⟨⟨by linarith [(qI (2 * u)).2], by linarith [(qI (2 * u)).1]⟩, qI _⟩
    refine ⟨h2, h3, ?_, ?_, by fun_prop, fun u _ => ?_, ?_, ?_, fun u => ?_, hC.hasWays_comp h2 h3,
      h1⟩
    · rw [q0 (by norm_num), q0 (by norm_num), sub_zero]
    · rw [q1 (by norm_num), q1 (by norm_num), sub_self]
    · exact ⟨by linarith [(qI (1 - q (2 * u))).2], by linarith [(qI (1 - q (2 * u))).1]⟩
    · rw [q0 (by norm_num : (2 : ℝ) * 0 ≤ 0), q1 (by norm_num), sub_self]
    · rw [q1 (by norm_num : (1 : ℝ) ≤ 2 * 1), q0 (by norm_num), sub_zero]
    · obtain hu | hu := le_total (2 * u) 1
      · rw [q0 (by linarith : 2 * u - 1 ≤ 0), hf, q0 (by linarith [(qI (2 * u)).1])]
        module
      · rw [q1 hu, sub_self, hf0, q0 le_rfl]
        module
  have s2 : hw.IsSegment (Icc 0 7 ×ˢ Icc 0 1) h lab a (r • G.field) (r • G₀.field) (1, 0) (1, 1)
      (fun u => (1 + 6 * (q (3 * u) * (1 - q (3 * u - 2))), q (3 * u - 1)))
      fun u => q (6 * q (3 * u) - 5) := by
    have h2 : ContDiff ℝ ∞ fun u => (1 + 6 * (q (3 * u) * (1 - q (3 * u - 2))), q (3 * u - 1)) := by
      fun_prop
    have h3 : MapsTo (fun u => (1 + 6 * (q (3 * u) * (1 - q (3 * u - 2))), q (3 * u - 1))) (Icc 0 1)
        (Icc 0 7 ×ˢ Icc 0 1) := fun u _ => by
      have h4 := qI (3 * u)
      have h5 := qI (3 * u - 2)
      have h6 : 0 ≤ q (3 * u) * (1 - q (3 * u - 2)) := mul_nonneg h4.1 (sub_nonneg.2 h5.2)
      have h7 : q (3 * u) * (1 - q (3 * u - 2)) ≤ 1 :=
        mul_le_one₀ h4.2 (sub_nonneg.2 h5.2) (by linarith [h5.1])
      exact ⟨⟨by linarith, by linarith⟩, qI _⟩
    refine ⟨h2, h3, ?_, ?_, by fun_prop, fun u _ => qI _, ?_, ?_, fun u => ?_,
      hC.hasWays_comp h2 h3, h0⟩
    · rw [q0 (by norm_num : (3 : ℝ) * 0 ≤ 0), q0 (by norm_num : (3 : ℝ) * 0 - 1 ≤ 0)]
      simp
    · rw [q1 (by norm_num : (1 : ℝ) ≤ 3 * 1 - 2), q1 (by norm_num : (1 : ℝ) ≤ 3 * 1 - 1)]
      simp
    · rw [q0 (by norm_num : (3 : ℝ) * 0 ≤ 0), q0 (by norm_num)]
    · rw [q1 (by norm_num : (1 : ℝ) ≤ 3 * 1), q1 (by norm_num)]
    · obtain hu | hu := le_total (3 * u) 1
      · have h4 : q (1 + 6 * q (3 * u)) = 1 := q1 (by linarith [(qI (3 * u)).1])
        rw [q0 (by linarith : 3 * u - 1 ≤ 0), q0 (by linarith : 3 * u - 2 ≤ 0), sub_zero, mul_one,
          hf, h4, show 1 + 6 * q (3 * u) - 6 = 6 * q (3 * u) - 5 by ring]
        module
      · rw [q1 hu, q1 (by norm_num : (1 : ℝ) ≤ 6 * 1 - 5)]
        obtain hu' | hu' := le_total (3 * u) 2
        · rw [q0 (by linarith : 3 * u - 2 ≤ 0),
            show 1 + 6 * (1 * (1 - 0)) = (7 : ℝ) by norm_num, hf7]
          module
        · rw [q1 (by linarith : 1 ≤ 3 * u - 1), hf1, q1 (by linarith [(qI (3 * u - 2)).2]),
            AffineMap.lineMap_apply_one]
          module
  exact DataPath.AreForms.exists_isNormalMap hC.hasWays s1 s2 hb (β := fun t => (t, 1))
    (by fun_prop) (fun t ht => ⟨⟨ht.1, ht.2.trans (by norm_num)⟩, zero_le_one, le_rfl⟩) rfl rfl
    fun u => (hf1 u).symm

end SeibergWitten.HeegaardPlug
