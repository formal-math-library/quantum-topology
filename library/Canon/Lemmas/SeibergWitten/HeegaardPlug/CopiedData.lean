/-
The data of isometric copies of an exact field.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.CopiedLabels
import Canon.Lemmas.SeibergWitten.HeegaardPlug.VariantData

/-!
# The data of isometric copies

A copy of a copy of an exact field is a copy. So an isotopy leads from each copy to the others, and
their data are copied along.

## Main results

* `SeibergWitten.HeegaardPlug.ExactField.IsCopy.symm`, `ExactField.IsCopy.trans`
* `SeibergWitten.HeegaardPlug.IsCopyWay.exists_isCopied`: **the copies** in the way of a line about
  a handle, from the first one on.
-/

open Manifold Set
open FurtherProofs.MonopoleKnot (DataPath)
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug

section

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {G G' G'' : ExactField o}
  {Φ Ψ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M}

omit [IsManifold (𝓡 3) ∞ M] in
/-- The differential of the inverse. -/
private theorem mfderiv_apply_symm (y : M) (v : TangentSpace (𝓡 3) y) :
    mfderiv (𝓡 3) (𝓡 3) Φ (Φ.symm y) (mfderiv (𝓡 3) (𝓡 3) Φ.symm y v) = v := by
  have h1 := mfderiv_comp y (Φ.contMDiff.mdifferentiable (by simp) _)
    (Φ.symm.contMDiff.mdifferentiable (by simp) y)
  have h2 : Φ ∘ Φ.symm = id := funext Φ.apply_symm_apply
  rw [h2, mfderiv_id] at h1
  exact (DFunLike.congr_fun h1 v).symm

/-- **The inverse map** carries a copy back. -/
theorem ExactField.IsCopy.symm (h : G.IsCopy G' Φ) : G'.IsCopy G Φ.symm where
  dotProduct_eq y v u huv := by
    refine (h.dotProduct_eq (Φ.symm y) u v ?_).symm
    rw [← huv]
    exact (mfderiv_apply_symm y _).trans (congrArg (fun z => (G'.vector v z :
      EuclideanSpace ℝ (Fin 3))) (Φ.apply_symm_apply y)).symm
  form_apply y v := by
    have h1 := h.form_apply (Φ.symm y) (mfderiv (𝓡 3) (𝓡 3) Φ.symm y v)
    rw [mfderiv_apply_symm] at h1
    exact h1.symm.trans (congrArg (fun z => (G'.form z : EuclideanSpace ℝ (Fin 3) [⋀^Fin 1]→L[ℝ] ℝ)
      fun _ => v) (Φ.apply_symm_apply y))
  mfderiv_field y := by
    refine (Φ.mfderivToContinuousLinearEquiv (by simp) (Φ.symm y)).injective ?_
    refine (mfderiv_apply_symm y _).trans (Eq.trans ?_ (h.mfderiv_field (Φ.symm y)).symm)
    exact congrArg (fun z => (G'.vector (G'.field z) z : EuclideanSpace ℝ (Fin 3)))
      (Φ.apply_symm_apply y).symm

/-- **A copy of a copy.** -/
theorem ExactField.IsCopy.trans (h : G.IsCopy G' Φ) (h' : G'.IsCopy G'' Ψ) :
    G.IsCopy G'' (Φ.trans Ψ) := by
  have h0 (x : M) (u : TangentSpace (𝓡 3) x) : mfderiv (𝓡 3) (𝓡 3) (Φ.trans Ψ) x u =
      mfderiv (𝓡 3) (𝓡 3) Ψ (Φ x) (mfderiv (𝓡 3) (𝓡 3) Φ x u) :=
    DFunLike.congr_fun (mfderiv_comp x (Ψ.contMDiff.mdifferentiable (by simp) _)
      (Φ.contMDiff.mdifferentiable (by simp) x)) u
  refine ⟨fun x u w huw => ?_, fun x u => ?_, fun x => ?_⟩
  · have h1 := G'.isFrame.coeff_sum_eq (fun _ => mfderiv (𝓡 3) (𝓡 3) Φ x (G.vector u x))
      (mem_univ (Φ x))
    refine (h.dotProduct_eq x u _ h1).trans (h'.dotProduct_eq (Φ x) _ w ?_)
    rw [h0] at huw
    exact (congrArg _ h1.symm).trans huw
  · rw [← h.form_apply, ← h'.form_apply]
    exact congrArg (G''.form _) (funext fun _ => h0 x u)
  · rw [h0, h.mfderiv_field]
    exact h'.mfderiv_field (Φ x)

end

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] {S : Type*} [TopologicalSpace S]
  [ChartedSpace ℂ S] {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M}
  {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M}

/-- **The data of the copies** in the way of a line about a handle, from the first copy on. -/
theorem IsCopyWay.exists_isCopied {G : ExactField o} {N : Set M} {Φ Θ Θ' : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M}
    {K : ℝ × ℝ → ExactField o} (hK : IsCopyWay G N Φ Θ Θ' K) {E μ : ℝ}
    (hK' : F.IsVariantFamily A E μ K) {m : M → Fin 3 → ℝ} (hm : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ m)
    (hm0 : ∀ y, m y ≠ 0) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψ0 : ψ 0 = 0)
    (hψ1 : ∀ v, ψ v ∈ Icc (0 : ℝ) 1) (r : ℝ) :
    ∃ X : DataPath M, X.direction = m ∧ (∀ v, (X.frame v = fun k y => -(K (3 + ψ v, 0)).frame k y) ∧
      X.form v = r • (K (3 + ψ v, 0)).field) ∧
        X.IsCopied fun v => (Φ 1).symm.trans (Φ (1 - ψ v)) := by
  obtain ⟨X, h1, h2, h3⟩ := (hK'.comp (m := fun v => (3 + ψ v, 0))
    ((contDiff_const.add hψ).prodMk contDiff_const)).exists_dataPath hm hm0 r
  refine ⟨X, h2, fun v => ⟨h1 v, h3 v⟩, isCopied_of_isCopy ?_ (fun v => ?_) h1 h3⟩
  · obtain ⟨h4, h5, C, hC, h6⟩ := hK.isIsotopy Φ (.inl rfl)
    refine ⟨?_, ?_, C, hC, fun v x hx => ?_⟩
    · have h7 : ContMDiff (𝓘(ℝ).prod (𝓡 3)) (𝓘(ℝ).prod (𝓡 3)) ∞ fun p : ℝ × M =>
          (1 - ψ p.1, (Φ 1).symm p.2) :=
        ((contDiff_const.sub hψ).contMDiff.comp contMDiff_fst).prodMk
          ((Φ 1).symm.contMDiff.comp contMDiff_snd)
      exact h4.comp h7
    · ext x
      simp [hψ0]
    · have h7 : (Φ 1).symm x = x :=
        (Φ 1).injective (((Φ 1).apply_symm_apply x).trans (h6 1 x hx).symm)
      exact (congrArg (Φ (1 - ψ v)) h7).trans (h6 _ x hx)
  · have h4 (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) : (K (4, 0)).IsCopy (K (3 + u, 0)) (Φ (1 - u)) := by
      convert hK.isCopy (3 + u) ⟨by linarith [hu.1], by linarith [hu.2]⟩ using 2
      ring
    have h5 := (h4 0 (by simp)).symm.trans (h4 (ψ v) (hψ1 v))
    simpa only [hψ0, sub_zero] using h5

end SeibergWitten.HeegaardPlug
