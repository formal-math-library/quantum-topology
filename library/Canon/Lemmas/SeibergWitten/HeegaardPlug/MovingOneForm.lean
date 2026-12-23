/-
One-forms along the lines of an exact field, with a part in the direction of the time.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Tame.LocalAverage
import Canon.Lemmas.SeibergWitten.HeegaardPlug.MovingForm

/-!
# Moving one-forms along lines

A one-form `f dt + α` on the product of the line with a three-manifold may be given in coordinates
along the lines of an exact field, if it has compact support there.

## Main results

* `SeibergWitten.HeegaardPlug.exists_movingForm`: one-forms along lines that change in time.
-/

open Manifold FurtherProofs.MonopoleKnot SeibergWitten.VortexSurface Set
open scoped ContDiff Matrix

namespace SeibergWitten.HeegaardPlug

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {N : ExactField o}

/-- **Moving one-forms** that are given along the lines of an exact field. -/
theorem exists_movingForm [T2Space M] {J : Type*} [Finite J] {τ : J → ℝ} {w : ℝ}
    {D C : J → Set (ℂ × ℝ)} {n : J → ℂ × ℝ → M} (hτ : ∀ j, τ j = 1 ∨ τ j = -1)
    (hn : ∀ j, N.IsLineStrip (τ j) w (D j) (n j))
    (hd : Pairwise fun i j => Disjoint (n i '' D i) (n j '' D j)) (hCD : ∀ j, C j ⊆ D j)
    (hC : ∀ j, IsCompact (n j '' C j)) {f : J → ℝ × ℂ × ℝ → (ℝ × ℝ) × ℝ}
    (hf : ∀ j, ContDiffOn ℝ ∞ (f j) (univ ×ˢ D j)) (hf0 : ∀ j s, ∀ p ∈ D j \ C j, f j (s, p) = 0)
    (hfn : ∀ j s, ∀ p ∈ D j, ∀ q ∈ D j, n j p = n j q → f j (s, p) = f j (s, q)) :
    ∃ (φ : ℝ → M → ℝ) (α : ℝ → (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ),
      IsSmoothFunctionFamily φ ∧ (IsSmoothFunctionFamily fun s => formField N.frame (α s)) ∧
      (∀ s, ∀ x ∉ ⋃ j, n j '' C j, φ s x = 0 ∧ α s x = 0) ∧
      ∀ j s, ∀ p ∈ D j, φ s (n j p) = (f j (s, p)).2 ∧ ∀ u : ℂ × ℝ,
        α s (n j p) (fun _ => mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (n j) p u) =
          (f j (s, p)).1.1 * u.1.re + (f j (s, p)).1.2 * u.2 := by
  have hτ0 (j : J) : τ j ≠ 0 := by rcases hτ j with h | h <;> simp [h]
  have hn' (j : J) (p : ℂ × ℝ) (hp : p ∈ D j) := (hn j).isLocalDiffeomorphAt (hτ0 j) hp
  choose A hA hAn hAu _ using fun j => exists_formField_eq (hτ0 j) (hn j)
  obtain ⟨φ, hφ, hφn, hφ0⟩ := exists_contMDiff_comp_eq hn' (fun j => (hn j).isOpen) hd hCD hC
    (g := fun j q => (f j q).2) (fun j => (hf j).snd)
    (fun j s p hp => by rw [hf0 j s p hp, Prod.snd_zero])
    fun j s p hp q hq h => by rw [hfn j s p hp q hq h]
  obtain ⟨c, hc, hcn, hc0⟩ := exists_contMDiff_comp_eq hn' (fun j => (hn j).isOpen) hd hCD hC
    (g := fun j q => A j q.2 (f j q).1)
    (fun j => ((hA j).comp contDiffOn_snd fun q hq => hq.2).clm_apply (hf j).fst)
    (fun j s p hp => by rw [hf0 j s p hp, Prod.fst_zero, map_zero])
    fun j s p hp q hq h => by rw [hfn j s p hp q hq h, hAn j p hp q hq h]
  let α (s : ℝ) := ofFrame N.isFrame fun k x => c s x k
  have hα (s : ℝ) (x : M) (v : TangentSpace (𝓡 3) x) :
      α s x (fun _ => v) = c s x ⬝ᵥ N.coord x v := by
    refine (congrArg (α s x) (Matrix.vec_single_eq_const v).symm).trans ?_
    refine (ofFrame_apply N.isFrame _ x v).trans (Finset.sum_congr rfl fun k _ => ?_)
    rw [N.isFrame.coeff_apply_of_mem (mem_univ x) (fun _ => v) k, smul_eq_mul, mul_comm]
    rfl
  refine ⟨φ, α, hφ, ?_, fun s x hx => ⟨hφ0 s x hx, ?_⟩, fun j s p hp => ⟨hφn j s p hp, fun u => ?_⟩⟩
  · refine hc.congr fun q => funext fun k => ?_
    exact (congrArg (α q.1 q.2) (Matrix.vec_single_eq_const _).symm).trans
      (ofFrame_apply_frame N.isFrame (fun k x => c q.1 x k) k q.2)
  · refine ContinuousAlternatingMap.ext_fin_one (E := EuclideanSpace ℝ (Fin 3)) fun v => ?_
    rw [Matrix.vec_single_eq_const]
    refine (hα s x v).trans ?_
    rw [hc0 s x hx, zero_dotProduct]
    rfl
  · rw [hα, hcn j s p hp]
    exact hAu j p hp _ u

end SeibergWitten.HeegaardPlug
