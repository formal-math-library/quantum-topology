/-
A Morse function on the four-sphere that closes up the open ball.
-/
import Canon.Lemmas.Manifold.HandleOrderModels
import Canon.Lemmas.Manifold.Orientation.CollarTwist
import Canon.Models.Published5.OpenHandlebody.Examples
import Canon.Published5.ClosingFunction

/-!
# The four-sphere closes up the open ball

* `Published5.StandardDiagram.isClosingFunction_sphere`: a Morse function on the four-sphere with a
  minimum and a maximum closes up the handlebody of a diagram without components.
-/

open Metric Set Topology
open scoped Manifold ContDiff

noncomputable section

namespace Published5.StandardDiagram

open Manifold.HandleModels

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

/-- The critical points of the function. -/
theorem isCriticalPoint_sphereFun_iff (v : S4) {x : S4} :
    Manifold.IsCriticalPoint (𝓡 4) (sphereFun v 30) x ↔ x = v ∨ x = -v := by
  obtain ⟨h1, h2, -⟩ := sphere_pseudoGradient v
  have h3 : x ∈ {p | sphereField v p = 0} ↔ x = v ∨ x = -v := by rw [h2]; rfl
  rw [← h3]
  refine ⟨h1.eq_zero x, fun h => by_contra fun hc => ?_⟩
  have h4 := h1.pos x hc
  rw [show sphereField v x = 0 from h, map_zero] at h4
  exact lt_irrefl _ h4

/-- The sublevel set of the function. -/
theorem sphereFun_lt_one_iff (v : S4) {x : S4} :
    sphereFun v 30 x < 1 ↔ x ≠ v ∧ ‖stereo v x‖ < 1 := by
  by_cases hx : x = v
  · subst hx
    simp
  rw [sphereFun, if_neg hx, ← sq_lt_one_iff₀ (norm_nonneg (stereo v x))]
  simp only [ne_eq, hx, not_false_eq_true, true_and]
  rcases le_or_gt (‖stereo v x‖ ^ 2) 1 with h | h
  · rw [profile_of_le_one 30 h]
  · have hm : StrictMonoOn (profile 30) (Ici 1) := strictMonoOn_of_deriv_pos (convex_Ici 1)
      (contDiff_profile 30).continuous.continuousOn fun r hr => deriv_profile_pos (by norm_num)
        (one_pos.trans (by simpa using hr))
    have h1 := hm self_mem_Ici h.le h
    rw [profile_of_le_one 30 le_rfl] at h1
    exact ⟨fun h2 => absurd h2 h1.not_gt, fun h2 => absurd h2 h.not_gt⟩

/-- The inverse of the stereographic chart is smooth. -/
theorem contMDiff_stereo_symm (v : S4) : ContMDiff (𝓡 4) (𝓡 4) ∞ (stereo v).symm :=
  contMDiffOn_univ.1 ((contMDiffOn_symm_of_mem_maximalAtlas (stereo_mem v)).mono fun y _ => by
    simp [stereo])

/-- The stereographic chart is smooth away from the pole. -/
theorem contMDiffAt_stereo {v x : S4} (hx : x ≠ v) : ContMDiffAt (𝓡 4) (𝓡 4) ∞ (stereo v) x :=
  contMDiffAt_of_mem_maximalAtlas (stereo_mem v) (mem_stereo_source.2 hx)

/-- An orientation of the four-sphere that the inverse of the stereographic chart preserves. -/
theorem exists_orientation_sphere (v : S4) : ∃ o : Manifold.Orientation (𝓡 4) S4,
    ∀ p, (Manifold.Orientation.euclidean 4).PreservesAt o (stereo v).symm p := by
  have hb : ∀ p, Function.Bijective (mfderiv (𝓡 4) (𝓡 4) (stereo v).symm p) := fun p =>
    Manifold.bijective_mfderiv_of_leftInverse
      ((contMDiff_stereo_symm v p).mdifferentiableAt (by simp))
      ((contMDiffAt_stereo (stereo_symm_ne v p)).mdifferentiableAt (by simp))
      (Filter.Eventually.of_forall fun q => stereo_right_inv v q) rfl
  have key : ∀ o : Manifold.Orientation (𝓡 4) S4,
      (Manifold.Orientation.euclidean 4).PreservesAt o (stereo v).symm 0 →
        ∀ p, (Manifold.Orientation.euclidean 4).PreservesAt o (stereo v).symm p := fun o h p =>
    Manifold.Orientation.PreservesAt.of_isPreconnected isPreconnected_univ
      (fun q _ => (contMDiff_stereo_symm v q).of_le (by simp)) (fun q _ => hb q) (mem_univ 0) h
      (mem_univ p)
  rcases Manifold.Orientation.preservesAt_or_neg (Manifold.Orientation.euclidean 4)
    (Manifold.sphereOrientation 4) (hb 0) with h | h
  · exact ⟨_, key _ h⟩
  · exact ⟨_, key _ h⟩

/-- A Morse function on the four-sphere closes up the open ball. -/
theorem isClosingFunction_sphere {X : StandardDiagram} (h0 : X.numHandles = 0) (hd : X.dotted = ∅)
    (v : S4) (η : Fin X.numHandles → ℂ × ℂ → S4) : ∃ o : Manifold.Orientation (𝓡 4) S4,
      X.IsClosingFunction o (stereo v).symm η (sphereFun v 30) 1 := by
  obtain ⟨o, ho⟩ := exists_orientation_sphere v
  obtain ⟨h1, -, h4, h5⟩ := sphere_pseudoGradient v
  have he : IsEmpty (Fin X.numHandles) := h0 ▸ Fin.isEmpty'
  have hX : ∀ p, p ∈ X.openBall ↔ ‖p‖ < 1 := fun p => by simp [openBall, hd]
  have hV : IsOpen {x | sphereFun v 30 x < 1} :=
    isOpen_lt (contMDiff_sphereFun v 30).continuous continuous_const
  obtain ⟨h2, h3⟩ := isHandlebodyEmbedding_of_numHandles_eq_zero h0 hV (o := o)
    (g := (stereo v).symm) (G := stereo v) (fun p _ => contMDiff_stereo_symm v p)
    (fun x hx => (contMDiffAt_stereo
      ((sphereFun_lt_one_iff v).1 hx).1).continuousAt.continuousWithinAt)
    (fun p hp => ⟨(sphereFun_lt_one_iff v).2 ⟨stereo_symm_ne v p, by
      rw [stereo_right_inv]; exact (hX p).1 hp⟩, stereo_right_inv v p⟩)
    (fun x hx => ⟨(hX _).2 ((sphereFun_lt_one_iff v).1 hx).2,
      stereo_left_inv ((sphereFun_lt_one_iff v).1 hx).1⟩) (fun p _ => ho p) η
  have hi : ∀ x, Manifold.IsCriticalPoint (𝓡 4) (sphereFun v 30) x →
      x = v ∧ Manifold.morseIndexB (𝓡 4) (sphereFun v 30) x = 4 ∧ sphereFun v 30 x = 30 ∨
      x = -v ∧ Manifold.morseIndexB (𝓡 4) (sphereFun v 30) x = 0 ∧ sphereFun v 30 x = 0 := by
    intro x hx
    rcases (isCriticalPoint_sphereFun_iff v).1 hx with rfl | rfl
    · exact Or.inl ⟨rfl, h4, sphereFun_self _ _⟩
    · exact Or.inr ⟨rfl, h5, sphereFun_neg _ _⟩
  have hne : ∀ k : ℕ, k ≠ 0 → k ≠ 4 → {x | Manifold.IsCriticalPoint (𝓡 4) (sphereFun v 30) x ∧
      Manifold.morseIndexB (𝓡 4) (sphereFun v 30) x = k} = ∅ := fun k hk hk' => by
    refine eq_empty_of_forall_notMem fun x ⟨hx, h⟩ => ?_
    rcases hi x hx with ⟨-, h6, -⟩ | ⟨-, h6, -⟩
    · exact hk' (h.symm.trans h6)
    · exact hk (h.symm.trans h6)
  exact ⟨o,
    { isHandlebodyEmbedding := h2
      contMDiff := h1.isMorseFunction.contMDiff
      nondegenerate := h1.isMorseFunction.nondegenerate
      setOf_lt := h3.symm
      lt_of_index_lt := fun x y hx hy h => by
        rcases hi x hx with ⟨-, h6, h7⟩ | ⟨-, h6, h7⟩ <;>
          rcases hi y hy with ⟨-, h8, h9⟩ | ⟨-, h8, h9⟩ <;> rw [h6, h8] at h <;> norm_num at h
        rw [h7, h9]
        norm_num
      lt_of_three_le := fun x hx h => by
        rcases hi x hx with ⟨-, h6, h7⟩ | ⟨-, h6, h7⟩
        · rw [h7]
          norm_num
        · rw [h6] at h
          norm_num at h
      encard_zero := by
        refine encard_eq_one.2 ⟨-v, ext fun x => ⟨fun ⟨hx, h⟩ => ?_, ?_⟩⟩
        · rcases hi x hx with ⟨-, h6, -⟩ | ⟨h6, -⟩
          · exact absurd (h.symm.trans h6) (by norm_num)
          · exact h6
        · rintro rfl
          exact ⟨(isCriticalPoint_sphereFun_iff v).2 (Or.inr rfl), h5⟩
      encard_one := by rw [hne 1 (by norm_num) (by norm_num), hd, encard_empty, encard_empty]
      mem_ball := fun x hx h => by
        rcases hi x hx with ⟨-, h6, -⟩ | ⟨rfl, -⟩
        · rw [h6] at h
          norm_num at h
        · refine ⟨⟨0, mem_closedBall_self zero_le_one⟩, by simp,
            (ball_mem_openHandlebody_iff_of_numHandles_eq_zero h0 _).2 ((hX 0).2 (by simp)), ?_⟩
          rw [← stereo_neg_self v, stereo_left_inv (self_ne_neg v).symm]
      setOf_two := by rw [hne 2 (by norm_num) (by norm_num), range_eq_empty]
      strictAntiOn := fun j => he.elim j
      strictMonoOn := fun j => he.elim j
      encard_four := by
        refine encard_eq_one.2 ⟨v, ext fun x => ⟨fun ⟨hx, h⟩ => ?_, ?_⟩⟩
        · rcases hi x hx with ⟨h6, -⟩ | ⟨-, h6, -⟩
          · exact h6
          · exact absurd (h.symm.trans h6) (by norm_num)
        · rintro rfl
          exact ⟨(isCriticalPoint_sphereFun_iff x).2 (Or.inl rfl), h4⟩ }⟩

end Published5.StandardDiagram

end
