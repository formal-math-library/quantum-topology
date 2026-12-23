/-
Relative framed links lifted through an embedding of a part.
-/
import Canon.Lemmas.Skein.Relative.EndCollar
import Canon.Lemmas.Skein.Relative.PartsMap

/-!
# Lifted relative framed links

A map may embed a manifold as a part of another one and be a local diffeomorphism over an open set.
The relative framed links in this set are the images of relative framed links of the part.

## Main results

* `Skein.IsRelLinkParam.exists_lift`
-/

open Set Function Filter Manifold
open scoped Manifold ContDiff Topology

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W] [T2Space W]
  [IsManifold I ∞ W] {W' : Type*} [TopologicalSpace W'] [ChartedSpace H W'] [T2Space W']
  [IsManifold I ∞ W'] {k n m : ℕ} {ξ : Fin k → ℝ → W} {ξ' : Fin k → ℝ → W'}
  {b : Fin n → ℝ × ℝ → W'} {a : Fin m → ℝ × ℝ → W'}

/-- **Lifting a relative framed link** in an open set over which an injective map is a local
diffeomorphism. -/
theorem IsRelLinkParam.exists_lift (h : IsRelLinkParam I univ ξ' b a) {i : W → W'}
    (hi : Injective i) {K : Set W'} (hK : IsOpen K) (hKi : K ⊆ range i)
    (hloc : ∀ w, i w ∈ K → IsLocalDiffeomorphAt I I ∞ i w) (hsub : bandSet b ∪ arcSet a ⊆ K)
    (hξ : ∀ j, ∀ t ∈ Icc (-1 : ℝ) 1, i (ξ j t) = ξ' j t) :
    ∃ (b' : Fin n → ℝ × ℝ → W) (a' : Fin m → ℝ × ℝ → W), IsRelLinkParam I univ ξ b' a' ∧
      bandSet b' ∪ arcSet a' = i ⁻¹' (bandSet b ∪ arcSet a) ∧
      (∀ j s t, |t| ≤ 1 → i (b' j (s, t)) = b j (s, t)) ∧
      ∀ j, ∀ q ∈ bandRect, i (a' j q) = a j q := by
  classical
  rcases isEmpty_or_nonempty W with hW | hW
  · have : IsEmpty (Fin n) :=
      ⟨fun j => hW.elim (hKi (hsub (Or.inl ⟨j, 0, 0, by simp, rfl⟩))).choose⟩
    have : IsEmpty (Fin m) :=
      ⟨fun j => hW.elim (hKi (hsub (Or.inr ⟨j, 0, 0, le_rfl, zero_le_one, by simp, rfl⟩))).choose⟩
    exact ⟨isEmptyElim, isEmptyElim, ⟨⟨isEmptyElim, isEmptyElim, isEmptyElim, isEmptyElim,
      isEmptyElim⟩, isEmptyElim, isEmptyElim, isEmptyElim, isEmptyElim, isEmptyElim, isEmptyElim,
      isEmptyElim, fun j => isEmptyElim (ξ j 0)⟩, Subsingleton.elim _ _, isEmptyElim, isEmptyElim⟩
  obtain ⟨f, hf⟩ : ∃ f : W' → W, f = invFun i := ⟨_, rfl⟩
  have hfi : ∀ x, f (i x) = x := hf ▸ leftInverse_invFun hi
  have hif : ∀ z ∈ K, i (f z) = z := fun z hz => hf ▸ invFun_eq (hKi hz)
  have hgerm : ∀ z ∈ K, IsLocalDiffeomorphAt I I ∞ f z := fun z hz => by
    obtain ⟨w, rfl⟩ := hKi hz
    have h1 := hloc w hz
    refine ⟨h1.localInverse, h1.localInverse_mem_source, fun y hy => ?_⟩
    rw [← hfi (h1.localInverse y), h1.localInverse_right_inv hy]
  obtain ⟨b', hb', hval, hset⟩ := h.exists_map_on (N' := univ) (f := f) (ξ' := ξ) hsub
    (fun x hx => hK.interior_eq.symm ▸ hsub (Or.inl hx))
    (fun z hz => (hgerm z hz).contMDiffAt.contMDiffWithinAt)
    (fun z hz => by
      rw [mfderivWithin_of_isOpen hK (hsub hz)]
      exact ((hgerm z (hsub hz)).mfderivToContinuousLinearEquiv (by simp)).injective)
    (fun z hz z' hz' e => by rw [← hif z (hsub hz), e, hif z' (hsub hz')])
    (fun z hz => ⟨mem_univ _, by
      rw [regionBoundary_univ_eq_boundary, regionBoundary_univ_eq_boundary]
      exact ((hgerm z (hsub hz)).isBoundaryPoint_iff (by simp)).symm⟩)
    fun j t ht => by rw [← hξ j t ht, hfi]
  refine ⟨b', _, hb', hset.trans (Subset.antisymm ?_ fun x hx => ⟨i x, hx, hfi x⟩),
    fun j s t ht => ?_, fun j q hq => ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    rwa [mem_preimage, hif z (hsub hz)]
  · rw [hval j s t ht, hif _ (hsub (Or.inl ⟨j, s, t, ht, rfl⟩))]
  · exact hif _ (hsub (Or.inr ⟨j, q.1, q.2, hq.1.1, hq.1.2, abs_le.2 hq.2, rfl⟩))

end Skein

end
