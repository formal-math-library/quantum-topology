/-
Parities of fields on closed pieces read in scaled frames.
-/
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Signs.ParityNatural

/-!
# Parities in scaled frames

The parity of a field is read as well in a frame scaled by positive factors from the components of
the field in the frame: the factors are joined to one by a segment.

## Main results

* `SeibergWitten.TorsionSide.TorusManifold.closedParity_eq_turnParity_of_scaled`: the rule.
-/

open scoped Manifold ContDiff Matrix
open Set Manifold Module

noncomputable section

namespace SeibergWitten.TorsionSide.TorusManifold

private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)

variable {Y : TorusManifold} [CompactSpace Y.carrier] {e e' : Fin 3 → Y.Field}

/-- Frames which are equal give one parity. -/
private theorem turnParity_congr_frame {f f' : Fin 3 → Y.Field}
    (hf : IsLocalFrameOn (𝓡 3) E₃ ∞ f univ) (hf' : IsLocalFrameOn (𝓡 3) E₃ ∞ f' univ) (h : f = f')
    {u : Y.Field}
    (hu : ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y.carrier)) ∧ ∀ x, u x ≠ 0)
    {q : Y.carrier → Fin 3 → ℝ} (hq : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ q) :
    turnParity finrank_euclideanSpace_fin hf hu hq =
      turnParity finrank_euclideanSpace_fin hf' hu hq := by
  subst h
  rfl

/-- **The parity of a field in a scaled frame**, with the components in the frame itself. -/
theorem closedParity_eq_turnParity_of_scaled (he : IsLocalFrameOn (𝓡 3) E₃ ∞ e univ)
    (hpos : ∀ x, ((he.toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = Y.orientation.toFun x)
    (he' : IsLocalFrameOn (𝓡 3) E₃ ∞ e' univ) {s : Fin 3 → Y.carrier → ℝ}
    (hs : ∀ i, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ (s i)) (hs0 : ∀ i x, 0 < s i x)
    (he'e : ∀ i x, e' i x = s i x • e i x) {u : Y.Field}
    (hu : ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y.carrier)) ∧ ∀ x, u x ≠ 0)
    {X : Y.Field}
    (hX : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle (𝓡 3) Y.carrier))
    (hX0 : ∀ x, X x ≠ 0) :
    Y.closedParity X = turnParity finrank_euclideanSpace_fin he' hu (q := direction he X)
      (contMDiff_direction he X hX hX0) := by
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ → ℝ, σ = Real.smoothTransition := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : ℝ → Fin 3 → Y.carrier → ℝ,
      ∀ t i x, c t i x = (1 - σ t) + σ t * s i x := ⟨_, fun _ _ _ => rfl⟩
  have hcpos : ∀ t i x, 0 < c t i x := fun t i x => by
    rw [hc, hσ]
    rcases (Real.smoothTransition.le_one t).eq_or_lt with h | h
    · simpa [h] using hs0 i x
    · exact add_pos_of_pos_of_nonneg (sub_pos.2 h)
        (mul_nonneg (Real.smoothTransition.nonneg t) (hs0 i x).le)
  have hcs : ∀ i, ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞ fun p : ℝ × Y.carrier => c p.1 i p.2 :=
    fun i => by
    simp only [hc]
    have h : ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞ fun p : ℝ × Y.carrier => σ p.1 := by
      rw [hσ]
      exact Real.smoothTransition.contDiff.contMDiff.comp contMDiff_fst
    exact (contMDiff_const.sub h).add (h.mul ((hs i).comp contMDiff_snd))
  obtain ⟨f, hf⟩ : ∃ f : ℝ → Fin 3 → Y.Field,
      f = fun t i x => ∑ j, Matrix.diagonal (fun i => c t i x) i j • e j x := ⟨_, rfl⟩
  have hfs : ∀ i j, ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞
      fun p : ℝ × Y.carrier => Matrix.diagonal (fun i => c p.1 i p.2) i j := fun i j => by
    rcases eq_or_ne i j with rfl | h
    · simpa using hcs i
    · simpa [Matrix.diagonal_apply_ne _ h] using contMDiff_const
  have hdet : ∀ t x, 0 < (Matrix.diagonal fun i => c t i x).det := fun t x => by
    rw [Matrix.det_diagonal]
    exact Finset.prod_pos fun i _ => hcpos t i x
  have hfr : ∀ t, IsLocalFrameOn (𝓡 3) E₃ ∞ (f t) univ := fun t => by
    rw [hf]
    exact isLocalFrameOn_sum_smul he
      (fun i j => (hfs i j).comp (contMDiff_const.prodMk contMDiff_id))
      fun x => (hdet t x).ne'.isUnit
  have hM : ∀ t x, frameMatrix he (f t) x = Matrix.diagonal fun i => c t i x := fun t x =>
    frameMatrix_eq_of_forall_eq_sum_smul he fun i => by rw [hf]
  have hf0 : f 0 = e := by
    funext i x
    simp [hf, hc, hσ, Matrix.diagonal_apply]
  have hf1 : f 1 = e' := by
    funext i x
    simp [hf, hc, hσ, Matrix.diagonal_apply, he'e]
  have hq := contMDiff_direction he X hX hX0
  rw [closedParity_eq_turnParity he hpos hu hX hX0,
    ← turnParity_congr_frame (hfr 0) he hf0 hu hq, ← turnParity_congr_frame (hfr 1) he' hf1 hu hq]
  exact turnParity_eq_of_framePath finrank_euclideanSpace_fin he hfr
    (fun t x => by rw [hM]; exact hdet t x) (fun i j => by simpa only [hM] using hfs i j) hu hu
    (Q := fun _ => direction he X) (hq.comp contMDiff_snd)
    (fun _ x => dotProduct_direction_self he X (hX0 x)) hq hq

end SeibergWitten.TorsionSide.TorusManifold

end
