/-
Products of differentiable triangulations.
-/
import Canon.Lemmas.Triangulation.Amalgam
import Canon.Lemmas.Triangulation.ProductTriangulation

/-!
# Products of differentiable triangulations

The product of two `C¹` triangulations of manifolds is a `C¹` triangulation of the product.

## Main results

* `TriangulationB.IsOfClass.prod`
-/

open AbstractSimplicialComplex
open scoped Manifold

namespace TriangulationB

section Weights

variable {n m : ℕ}

/-- The weights of the first vertices as a continuous linear map. -/
noncomputable def fstWeightsL (n m : ℕ) : (Fin (n * m) → ℝ) →L[ℝ] (Fin n → ℝ) :=
  ContinuousLinearMap.pi fun i => ∑ j, ContinuousLinearMap.proj (finProdFinEquiv (i, j))

/-- The weights of the second vertices as a continuous linear map. -/
noncomputable def sndWeightsL (n m : ℕ) : (Fin (n * m) → ℝ) →L[ℝ] (Fin m → ℝ) :=
  ContinuousLinearMap.pi fun j => ∑ i, ContinuousLinearMap.proj (finProdFinEquiv (i, j))

theorem fstWeightsL_apply (z : Fin (n * m) → ℝ) : fstWeightsL n m z = fstWeights z :=
  funext fun i => by simp [fstWeightsL, fstWeights]

theorem sndWeightsL_apply (z : Fin (n * m) → ℝ) : sndWeightsL n m z = sndWeights z :=
  funext fun i => by simp [sndWeightsL, sndWeights]

/-- On a chain of pairs only zero has zero sums. -/
theorem eq_zero_of_weights_eq_zero {v : Fin (n * m) → ℝ}
    (hc : ∀ k l, v k ≠ 0 → v l ≠ 0 → k.divNat < l.divNat → k.modNat ≤ l.modNat)
    (h₁ : fstWeights v = 0) (h₂ : sndWeights v = 0) : v = 0 := by
  by_contra hv
  obtain ⟨k₀, hk₀⟩ := Function.ne_iff.1 hv
  obtain ⟨k, hk, hmin⟩ := (Finset.univ.filter (v · ≠ 0)).exists_min_image id
    ⟨k₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, hk₀⟩⟩
  replace hk := (Finset.mem_filter.1 hk).2
  replace hmin : ∀ l, v l ≠ 0 → k ≤ l := fun l hl =>
    hmin l (Finset.mem_filter.2 ⟨Finset.mem_univ l, hl⟩)
  obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective k
  obtain ⟨j', hj', hv'⟩ : ∃ j' ≠ j, v (finProdFinEquiv (i, j')) ≠ 0 := by
    by_contra! h
    exact hk ((Finset.sum_eq_single j (fun j' _ hj' => h j' hj')
      fun h => absurd (Finset.mem_univ j) h).symm.trans (congrFun h₁ i))
  obtain ⟨i', hi', hv''⟩ : ∃ i' ≠ i, v (finProdFinEquiv (i', j)) ≠ 0 := by
    by_contra! h
    exact hk ((Finset.sum_eq_single i (fun i' _ hi' => h i' hi')
      fun h => absurd (Finset.mem_univ i) h).symm.trans (congrFun h₂ j))
  have hjj : j < j' := by
    have h : (j : ℕ) + m * i ≤ j' + m * i := hmin _ hv'
    exact lt_of_le_of_ne (Fin.le_def.2 (by omega)) hj'.symm
  have hii : i < i' := by
    have h : (j : ℕ) + m * i ≤ j + m * i' := hmin _ hv''
    have : (i : ℕ) ≤ i' := Nat.le_of_mul_le_mul_left (by omega : m * (i : ℕ) ≤ m * i') (j.pos)
    exact lt_of_le_of_ne this hi'.symm
  have h := hc _ _ hv' hv''
  rw [divNat_finProdFinEquiv, divNat_finProdFinEquiv, modNat_finProdFinEquiv,
    modNat_finProdFinEquiv] at h
  exact absurd (h hii) (not_le.2 hjj)

end Weights

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold J 1 N]

/-- **The product of two `C¹` triangulations** is a `C¹` triangulation of the product. -/
theorem IsOfClass.prod {S : TriangulationB M} {T : TriangulationB N} (hS : S.IsOfClass I 1)
    (hT : T.IsOfClass J 1) : (S.prod T).IsOfClass (I.prod J) 1 := by
  classical
  show (TriangulationB.ofHomeomorph (S.prodComplex T) ((S.prodHomeomorph T).trans
    (S.toHomeomorph.prodCongr T.toHomeomorph))).IsOfClass (I.prod J) 1
  refine ⟨le_rfl, fun s hs => ?_⟩
  obtain ⟨f, hf, hfc, hfi⟩ := hS.2 _ hs.1
  obtain ⟨g, hg, hgc, hgi⟩ := hT.2 _ hs.2.1
  set P := fstWeightsL S.numVertices T.numVertices
  set Q := sndWeightsL S.numVertices T.numVertices
  have hP : ∀ z ∈ closedFace s, P z ∈ closedFace (s.image Fin.divNat) := fun z hz => by
    rw [fstWeightsL_apply]
    exact fstWeights_mem_closedFace hz
  have hQ : ∀ z ∈ closedFace s, Q z ∈ closedFace (s.image Fin.modNat) := fun z hz => by
    rw [sndWeightsL_apply]
    exact sndWeights_mem_closedFace hz
  refine ⟨fun z => (f (P z), g (Q z)), fun z hz => Prod.ext ?_ ?_, ?_, ?_⟩
  · exact (congrArg f (fstWeightsL_apply z.1)).trans
      (hf (S.prodHomeomorph T z).1 (fstWeights_mem_closedFace hz))
  · exact (congrArg g (sndWeightsL_apply z.1)).trans
      (hg (S.prodHomeomorph T z).2 (sndWeights_mem_closedFace hz))
  · exact (hfc.comp P.contMDiff.contMDiffOn fun z hz => hP z hz).prodMk
      (hgc.comp Q.contMDiff.contMDiffOn fun z hz => hQ z hz)
  intro z hz L hL v hv hsum hLv
  have hf' := ((hfc _ (hP z hz)).mdifferentiableWithinAt one_ne_zero).hasMFDerivWithinAt
  have hg' := ((hgc _ (hQ z hz)).mdifferentiableWithinAt one_ne_zero).hasMFDerivWithinAt
  have h₁ := mfderivWithin_eq_on_directions hz hv hsum (HasMFDerivWithinAt.comp
    (f := fun w => P w) z hf' P.hasFDerivWithinAt.hasMFDerivWithinAt fun w hw => hP w hw)
    ((hasMFDerivAt_fst _).comp_hasMFDerivWithinAt z hL)
  have h₂ := mfderivWithin_eq_on_directions hz hv hsum (HasMFDerivWithinAt.comp
    (f := fun w => Q w) z hg' Q.hasFDerivWithinAt.hasMFDerivWithinAt fun w hw => hQ w hw)
    ((hasMFDerivAt_snd _).comp_hasMFDerivWithinAt z hL)
  refine eq_zero_of_weights_eq_zero (fun k l hk hl => hs.2.2 k (not_imp_comm.1 (hv k) hk) l
    (not_imp_comm.1 (hv l) hl)) ?_ ?_
  · rw [← fstWeightsL_apply]
    refine hfi _ (hP z hz) _ hf' _ (fun i hi => ?_) ?_ (h₁.trans (congrArg Prod.fst hLv))
    · rw [fstWeightsL_apply]
      exact Finset.sum_eq_zero fun j _ => hv _ fun h =>
        hi (Finset.mem_image.2 ⟨_, h, divNat_finProdFinEquiv (i, j)⟩)
    · rw [fstWeightsL_apply, sum_fstWeights, hsum]
  · rw [← sndWeightsL_apply]
    refine hgi _ (hQ z hz) _ hg' _ (fun j hj => ?_) ?_ (h₂.trans (congrArg Prod.snd hLv))
    · rw [sndWeightsL_apply]
      exact Finset.sum_eq_zero fun i _ => hv _ fun h =>
        hj (Finset.mem_image.2 ⟨_, h, modNat_finProdFinEquiv (i, j)⟩)
    · rw [sndWeightsL_apply, sum_sndWeights, hsum]

end TriangulationB
