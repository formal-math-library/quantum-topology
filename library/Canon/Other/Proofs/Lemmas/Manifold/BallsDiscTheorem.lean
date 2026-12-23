import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.Germs
import Canon.Other.Proofs.Manifold.Oriented
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The disc theorem for finitely many balls

Two families of disjoint balls in a connected closed oriented three-manifold are carried to one
another by an orientation-preserving diffeomorphism, parameters kept.

## Main results

* `Canon.exists_isIsotopicToIdIn_shrink`
* `Canon.exists_diffeomorph_eqOn_balls`
-/

noncomputable section

open Set Function Filter Topology Metric Module
open scoped Manifold ContDiff

namespace Canon

variable {n : ℕ} {F : Type*} [TopologicalSpace F] [T2Space F]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) F]

/-- Inside disjoint copies of the model space finitely many closed balls are shrunk at once by an
isotopy of the manifold. -/
theorem exists_isIsotopicToIdIn_shrink {ι : Type*} [Finite ι]
    {e : ι → EuclideanSpace ℝ (Fin n) → F} (he : ∀ i, IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ (e i))
    (hinj : ∀ i, Injective (e i)) (hd : Pairwise (Disjoint on fun i => range (e i)))
    {δ : ℝ} (hδ : 0 < δ) (R : ℝ) :
    ∃ H, IsIsotopicToIdIn (𝓡 n) univ H ∧
      ∀ i, ∀ u ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) R, H (e i u) = e i (δ • u) := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨L, hL, hLe⟩ := LocalDiffeotopy.mem_extendableMaps_of_det_pos
    (A := δ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) (by
      rw [show (δ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))).toLinearMap =
        δ • LinearMap.id from rfl, LinearMap.det_smul, LinearMap.det_id, mul_one]
      exact pow_pos hδ _) R
  suffices h : ∀ s : Finset ι, ∃ H, IsIsotopicToIdIn (𝓡 n) univ H ∧
      (∀ i ∈ s, ∀ u, H (e i u) = e i (L u)) ∧ ∀ i ∉ s, ∀ u, H (e i u) = e i u by
    obtain ⟨H, hH, hs, -⟩ := h Finset.univ
    exact ⟨H, hH, fun i u hu => by rw [hs i (Finset.mem_univ i) u, hLe u hu]; rfl⟩
  intro s
  induction s using Finset.induction with
  | empty => exact ⟨id, .id, by simp, fun i _ u => rfl⟩
  | insert j s hj ih =>
    obtain ⟨H, hH, hs, hns⟩ := ih
    refine ⟨extendById (e j) L ∘ H,
      ((isIsotopicToIdIn_extendById_of_supported (he j) (hinj j) Subset.rfl hL).mono
        (subset_univ _)).comp hH, fun i hi u => ?_, fun i hi u => ?_⟩
    · rcases Finset.mem_insert.1 hi with rfl | hi
      · rw [comp_apply, hns i hj, extendById_apply (hinj i)]
      · rw [comp_apply, hs i hi]
        exact extend_apply' _ _ _ fun ⟨v, hv⟩ =>
          disjoint_left.1 (hd (fun h : i = j => hj (h ▸ hi))) ⟨L u, rfl⟩ ⟨v, hv⟩
    · rw [Finset.mem_insert, not_or] at hi
      rw [comp_apply, hns i hi.2]
      exact extend_apply' _ _ _ fun ⟨v, hv⟩ => disjoint_left.1 (hd hi.1) ⟨u, rfl⟩ ⟨v, hv⟩

/-- Two families of disjoint parametrised balls of a connected closed oriented three-manifold are
carried to one another, parameters kept, by an orientation-preserving diffeomorphism. -/
theorem exists_diffeomorph_eqOn_balls {C : ClosedOrientedManifold 3} [ConnectedSpace C.carrier]
    {l : ℕ} {g g' : Fin l → EuclideanSpace ℝ (Fin 3) → C.carrier}
    (hg : ∀ k, InjOn (g k) (ball 0 2) ∧ ∀ v ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) 2,
      IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (g k) v ∧
        PreservesOrientationAt (standardOrientation 3) C.orientation (g k) v)
    (hg' : ∀ k, InjOn (g' k) (ball 0 2) ∧ ∀ v ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) 2,
      IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (g' k) v ∧
        PreservesOrientationAt (standardOrientation 3) C.orientation (g' k) v)
    (hd : Pairwise (Disjoint on fun k => g k '' ball 0 2))
    (hd' : Pairwise (Disjoint on fun k => g' k '' ball 0 2)) :
    ∃ Φ : C.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ C.carrier,
      IsOrientationPreserving C.orientation C.orientation Φ ∧
      ∀ k, ∀ v ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) 1, Φ (g k v) = g' k v := by
  set U := OpenPartialHomeomorph.univBall (0 : EuclideanSpace ℝ (Fin 3)) 2 with hU
  have hUt : U.target = ball 0 2 := OpenPartialHomeomorph.univBall_target _ two_pos
  have hUs : U.source = univ := OpenPartialHomeomorph.univBall_source _ _
  have hUm : ∀ u, U u ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) 2 := fun u =>
    hUt ▸ U.map_source (hUs ▸ mem_univ u)
  have hUd : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ U := fun u =>
    ⟨{ toPartialEquiv := U.toPartialEquiv
       open_source := U.open_source
       open_target := U.open_target
       contMDiffOn_toFun := (OpenPartialHomeomorph.contDiff_univBall).contMDiff.contMDiffOn
       contMDiffOn_invFun := by
        have := (OpenPartialHomeomorph.contDiffOn_univBall_symm
          (c := (0 : EuclideanSpace ℝ (Fin 3))) (r := 2) (n := ⊤)).contMDiffOn
        rwa [← hUt] at this },
      hUs ▸ mem_univ u, fun _ _ => rfl⟩
  have hU0 : U 0 = 0 := OpenPartialHomeomorph.univBall_apply_zero _ _
  have hUi : Injective U := fun a b h => U.injOn (hUs ▸ mem_univ a) (hUs ▸ mem_univ b) h
  -- the copies of space
  have hcopy : ∀ {f : Fin l → EuclideanSpace ℝ (Fin 3) → C.carrier},
      (∀ k, InjOn (f k) (ball 0 2) ∧ ∀ v ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) 2,
        IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (f k) v ∧
          PreservesOrientationAt (standardOrientation 3) C.orientation (f k) v) →
      Pairwise (Disjoint on fun k => f k '' ball 0 2) →
      (∀ k, IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (f k ∘ U)) ∧ (∀ k, Injective (f k ∘ U)) ∧
        Pairwise (Disjoint on fun k => range (f k ∘ U)) ∧ Injective fun k => f k 0 := by
    intro f hf hfd
    refine ⟨fun k u => (hUd u).comp (g := f k) (hg := ((hf k).2 _ (hUm u)).1),
      fun k a b h => hUi ((hf k).1 (hUm a) (hUm b) h), fun i j hij => ?_, fun i j h => ?_⟩
    · exact Disjoint.mono
        (range_subset_iff.2 fun u => mem_image_of_mem (f i) (hUm u))
        (range_subset_iff.2 fun u => mem_image_of_mem (f j) (hUm u)) (hfd hij)
    · by_contra hne
      exact disjoint_left.1 (hfd hne) (mem_image_of_mem _ (mem_ball_self two_pos))
        ⟨0, mem_ball_self two_pos, h.symm⟩
  obtain ⟨hel, hei, hed, h0⟩ := hcopy hg hd
  obtain ⟨hel', hei', hed', h0'⟩ := hcopy hg' hd'
  -- the germs at the centres
  obtain ⟨h, hh, hgerm⟩ := exists_isCompactlyIsotopicToId_germs (n := 3) (F := C.carrier)
    (o := C.orientation) (p := euclideanOrientation 3) (j := g) (j' := g') (by norm_num)
    (fun k => ((hg k).2 0 (mem_ball_self two_pos)).1)
    (fun k => ((hg' k).2 0 (mem_ball_self two_pos)).1)
    (fun k => ((hg k).2 0 (mem_ball_self two_pos)).2)
    (fun k => ((hg' k).2 0 (mem_ball_self two_pos)).2) h0 h0'
  -- the parameters in play, and how far to shrink them
  have hsub : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 ⊆ U.target :=
    hUt ▸ closedBall_subset_ball one_lt_two
  obtain ⟨R, hR⟩ := (((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1).image_of_continuousOn
    (U.continuousOn_symm.mono hsub)).isBounded).subset_closedBall 0
  obtain ⟨ε, hε, hεg⟩ : ∃ ε, 0 < ε ∧ ∀ k, ∀ u ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) ε,
      h (g k (U u)) = g' k (U u) := by
    have ht : Tendsto U (𝓝 0) (𝓝 0) := by
      simpa [hU0] using (hUd 0).contMDiffAt.continuousAt.tendsto
    have := eventually_all.2 fun k => ht.eventually (hgerm k)
    obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff_ball.1 this
    exact ⟨ε, hε, fun k u hu => hb u hu k⟩
  have hδ : 0 < ε / (|R| + 1) := div_pos hε (by positivity)
  obtain ⟨H, hH, hHe⟩ := exists_isIsotopicToIdIn_shrink hel hei hed hδ R
  obtain ⟨H', hH', hHe'⟩ := exists_isIsotopicToIdIn_shrink hel' hei' hed' hδ R
  obtain ⟨G, hG, hGl, -⟩ := hH'.exists_inverse
  have hall := hG.comp (hh.isIsotopicToIdIn_univ.comp hH)
  obtain ⟨Φ, hΦ⟩ := hall.exists_diffeomorph
  refine ⟨Φ, ?_, fun k v hv => ?_⟩
  · rw [hΦ]
    exact hall.isCompactlyIsotopicToId.isOrientationPreserving
  · set u := U.symm v
    have hvt : v ∈ U.target := hsub (ball_subset_closedBall hv)
    have hu : u ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) R :=
      hR (mem_image_of_mem _ (ball_subset_closedBall hv))
    have hsmall : (ε / (|R| + 1)) • u ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) ε := by
      rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hδ.le, div_mul_eq_mul_div,
        div_lt_iff₀ (by positivity)]
      have := mem_closedBall_zero_iff.1 hu
      exact mul_lt_mul_of_pos_left (by linarith [le_abs_self R]) hε
    have hv' : U u = v := U.right_inv hvt
    have e1 := hHe k u hu
    have e2 := hHe' k u hu
    simp only [comp_apply, hv'] at e1 e2
    rw [hΦ, comp_apply, comp_apply, e1, hεg k _ hsmall, ← e2, hGl]

end Canon
