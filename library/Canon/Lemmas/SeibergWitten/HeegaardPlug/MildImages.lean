/-
Images of mild paths of exact fields under smooth families of diffeomorphisms.
-/
import Canon.Lemmas.Manifold.DifferentialForm.DiffeomorphDeriv
import Canon.Lemmas.SeibergWitten.HeegaardPlug.CarriedFrame
import Canon.Lemmas.SeibergWitten.HeegaardPlug.MildFrames
import Canon.Lemmas.SeibergWitten.HeegaardPlug.MildPath

/-!
# Images of mild paths

We carry the one-forms of a mild path by a smooth family of diffeomorphisms. They form a mild path
again, in all smooth families of frames.

## Main result

* `SeibergWitten.HeegaardPlug.IsMildPath.of_pullback_eq`
-/

open Manifold Set
open SeibergWitten.LargeField
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] {o : Manifold.Orientation (𝓡 3) M}
  {G K : ℝ → ExactField o} {Φ : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M}

/-- **Images of mild paths** under smooth families of diffeomorphisms are mild, in all frames. -/
theorem IsMildPath.of_pullback_eq [T2Space M] (hG : IsMildPath G)
    (hΦ : ContMDiff (𝓘(ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun p : ℝ × M => Φ p.1 p.2)
    (ho : ∀ s, o.Preserves o (Φ s)) (hK : IsFrameFamily fun s => (K s).frame)
    (h : ∀ s, pullback (𝓡 3) (𝓡 3) (Φ s) (K s).form = (G s).form) : IsMildPath K := by
  have he := (G 0).isPositiveFrame
  obtain ⟨f, hf, hfp, hfk⟩ := he.exists_carriedFrame hΦ ho
  -- the one-forms of `G` in one frame, and their copies
  choose G' hG' hGG' using fun s => exists_exactField he (G s).isSmoothForm
  choose K' hK' hKK' using fun s => exists_exactField (hfp s) (K s).isSmoothForm
  have h1 : IsMildPath G' := hG.of_form_eq (by
    simp only [hG']
    exact isFrameFamily_const he.isFrame) hGG'
  have h2 : IsFrameFamily fun s => (K' s).frame := by
    simp only [hK']
    exact ⟨_, he.isFrame, hf⟩
  have h3 (s y) (u : Fin 3 → ℝ) :
      mfderiv (𝓡 3) (𝓡 3) (Φ s) y ((G' s).vector u y) = (K' s).vector u (Φ s y) := by
    refine (map_sum (mfderiv (𝓡 3) (𝓡 3) (Φ s) y) _ _).trans (Finset.sum_congr rfl fun k _ => ?_)
    refine (map_smul _ _ _).trans ?_
    rw [hG', hfk, hK']
  have h4 (s) (y : M) (u : TangentSpace (𝓡 3) y) :
      (K' s).form (Φ s y) (fun _ => mfderiv (𝓡 3) (𝓡 3) (Φ s) y u) = (G' s).form y fun _ => u := by
    rw [hKK', hGG', ← h]
    rfl
  have h5 (s) : (G' s).IsCopy (K' s) (Φ s) := by
    refine ⟨fun x u v huv => ?_, h4 s, fun y => ?_⟩
    · rw [← (K' s).coord_vector (Φ s x) u, ← h3, huv, (K' s).coord_vector]
    · have h6 : (G' s).field y = (K' s).field (Φ s y) := funext fun k => by
        rw [(G' s).field_apply, (K' s).field_apply, hGG', ← h, extDeriv_pullback_diffeomorph,
          pullback_apply, hKK', hG', hK', ← hfk, ← hfk]
        exact congrArg _ (funext fun i => by fin_cases i <;> rfl)
      rw [h3, h6]
  have hΦ' : ContMDiff (𝓘(ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun p : ℝ × M => (Φ p.1).symm p.2 := fun p =>
    contMDiffAt_symm_family hΦ BoundarylessManifold.isInteriorPoint
  refine IsMildPath.of_form_eq (h1.of_isCopy h5 h2 ?_) hK fun s => (hKK' s).symm
  refine (h1.isSmoothFunctionFamily_form.comp (contMDiff_fst.prodMk hΦ')).congr fun p =>
    funext fun k => ?_
  obtain ⟨s, x⟩ := p
  obtain ⟨y, rfl⟩ : ∃ y, Φ s y = x := (Φ s).surjective x
  have h6 : (K' s).frame k (Φ s y) = mfderiv (𝓡 3) (𝓡 3) (Φ s) y ((G' s).frame k y) := by
    rw [hK', hG', hfk]
  refine Eq.trans ?_ (congrArg (fun z => (G' s).form z fun _ => (G' s).frame k z)
    ((Φ s).symm_apply_apply y)).symm
  exact (congrArg (fun u => (K' s).form (Φ s y) fun _ => u) h6).trans (h4 s y _)

end SeibergWitten.HeegaardPlug
