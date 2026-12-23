import Canon.Other.Proofs.Lemmas.Manifold.CompactInverseFunction
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.CutEuler.AdaptedFlows
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Pullback.SheetDisc

/-!
# Tubes about a disc in a regular level

A disc in a regular level of a function is thickened along a flow that raises the function at unit
speed and keeps given functions on given sets.

## Main results

* `Canon.Sutured.exists_levelTube`
-/

noncomputable section

open Set Metric Filter Function Topology
open scoped Manifold ContDiff

namespace Canon.Sutured

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N]

/-- A function of constant speed in an open set is linear on the short orbits near a point of
it. -/
private theorem eventually_apply_eq_add_mul {Φ : ℝ → N → N} {X : N → EuclideanSpace ℝ (Fin 3)}
    (hΦ : IsFlowOf Φ X) {f : N → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) {c : ℝ} {W : Set N}
    (hW : IsOpen W) (hX : ∀ y ∈ W, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f y (X y) = c) {x : N} (hx : x ∈ W) :
    ∀ᶠ p : ℝ × N in 𝓝 (0, x), f (Φ p.1 p.2) = f p.2 + c * p.1 := by
  obtain ⟨I, hI, U, hU, hIU⟩ := mem_nhds_prod_iff.1
    (hΦ.contMDiff.continuous.continuousAt.preimage_mem_nhds (x := ((0 : ℝ), x))
      (hW.mem_nhds (by rwa [hΦ.map_zero])))
  obtain ⟨e, he, heI⟩ := Metric.mem_nhds_iff.1 hI
  filter_upwards [prod_mem_nhds (ball_mem_nhds (0 : ℝ) he) hU] with p hp
  refine hΦ.apply_eq_add_mul hf fun r hr =>
    hX _ (hIU ⟨heI (mem_ball_zero_iff.2 ?_), hp.2⟩ : (r, p.2) ∈ _)
  refine lt_of_le_of_lt ?_ (mem_ball_zero_iff.1 hp.1)
  simpa [Real.norm_eq_abs] using abs_sub_left_of_mem_uIcc hr

variable [T2Space N] [SigmaCompactSpace N]

/-- A disc in a regular level of `G` lies in a plane in it, which has smooth left inverses, and has
coordinates `(w, s)` in which `G` is `s` and each of given functions does not depend on `s` near
the points of the disc inside the set given with it, provided that near each point of the disc some
field raises `G` at unit speed and keeps each function on its set. -/
theorem exists_levelTube {O : Set N} (hO : IsOpen O) {G : N → ℝ}
    (hG : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ G)
    (hdG : ∀ x ∈ O, G x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) G x ≠ 0)
    {g : ℂ → N} (hg : IsDiscMap g) (hgO : ∀ z ∈ closedBall (0 : ℂ) 1, g z ∈ O ∧ G (g z) = 0)
    {ι : Type} {h : ι → N → ℝ} (hh : ∀ j, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (h j)) (C : ι → Set N)
    (hloc : ∀ x ∈ g '' closedBall 0 1, ∃ (U : Set N) (Y : (y : N) → TangentSpace (𝓡 3) y),
      IsOpen U ∧ x ∈ U ∧
      ContMDiffOn (𝓡 3) (𝓡 3).tangent ∞ (fun y ↦ (⟨y, Y y⟩ : TangentBundle (𝓡 3) N)) U ∧
      ∀ y ∈ U, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) G y (Y y) = (1 : ℝ) ∧
        ∀ j, y ∈ C j → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (h j) y (Y y) = (0 : ℝ)) :
    ∃ (k₀ : ℂ → N) (d : ℂ → ℂ) (Θ : OpenPartialHomeomorph (ℂ × ℝ) N),
      ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ k₀ ∧ Injective k₀ ∧ (∀ w, k₀ w ∈ O ∧ G (k₀ w) = 0) ∧
      (∀ w, ∃ L : N → ℂ, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ L (k₀ w) ∧ ∀ᶠ v in 𝓝 w, L (k₀ v) = v) ∧
      IsDiscMap d ∧ (∀ z ∈ closedBall (0 : ℂ) 1, k₀ (d z) = g z) ∧
      (d '' closedBall 0 1) ×ˢ {(0 : ℝ)} ⊆ Θ.source ∧
      ContMDiffOn 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ Θ Θ.source ∧
      ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ × ℝ) ∞ Θ.symm Θ.target ∧ Θ.target ⊆ O ∧
      (∀ p ∈ Θ.source, G (Θ p) = p.2) ∧ (∀ w, (w, (0 : ℝ)) ∈ Θ.source → Θ (w, 0) = k₀ w) ∧
      ∀ w₀ ∈ d '' closedBall 0 1, ∀ j, k₀ w₀ ∈ interior (C j) →
        ∀ᶠ p in 𝓝 (w₀, (0 : ℝ)), h j (Θ p) = h j (k₀ p.1) := by
  have : SecondCountableTopology N :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) N
  obtain ⟨k₀, d, hk₀, hk₀i, hk₀O, hleft, hd, hdk⟩ :=
    Chartwise.exists_plane_of_levelDisc hO hG hdG hg hgO
  -- the flow
  set Q : (y : N) → Set (TangentSpace (𝓡 3) y) := fun y =>
    {v | mvfderiv (𝓡 3) G y v = 1 ∧ ∀ j, y ∈ C j → mvfderiv (𝓡 3) (h j) y v = 0}
  have hQ : ∀ y, Convex ℝ (Q y) := fun y a ha b hb s t _ _ hst => by
    simp only [Q, mem_ofPred_eq, map_add, map_smul, smul_eq_mul] at ha hb ⊢
    exact ⟨by rw [ha.1, hb.1, mul_one, mul_one, hst],
      fun j hj => by rw [ha.2 j hj, hb.2 j hj, mul_zero, mul_zero, add_zero]⟩
  obtain ⟨Φ, X, V, hΦ, hV, hgV, hX⟩ := exists_flow_mem_of_local
    ((isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn hg.continuousOn) Q hQ hloc
  set F : ℂ × ℝ → N := fun p => Φ p.2 (k₀ p.1)
  have hF : ContMDiff 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ F :=
    hΦ.contMDiff.comp (contDiff_snd.contMDiff.prodMk (hk₀.comp contDiff_fst.contMDiff))
  have hF0 : ∀ w, F (w, 0) = k₀ w := fun w => hΦ.map_zero _
  have hlim : ∀ w, Tendsto (fun p : ℂ × ℝ => (p.2, k₀ p.1)) (𝓝 (w, 0)) (𝓝 ((0 : ℝ), k₀ w)) :=
    fun w => (continuous_snd.prodMk (hk₀.continuous.comp continuous_fst)).tendsto _
  have hgood : ∀ w ∈ d '' closedBall 0 1, ∀ᶠ p : ℂ × ℝ in 𝓝 (w, 0),
      F p ∈ O ∧ G (F p) = p.2 := by
    rintro _ ⟨z, hz, rfl⟩
    have hzV : k₀ (d z) ∈ V := hdk z hz ▸ hgV (mem_image_of_mem g hz)
    filter_upwards [(hF.continuous.tendsto _).eventually_mem (hO.mem_nhds (hF0 (d z) ▸
        (hk₀O _).1)), (hlim _).eventually (eventually_apply_eq_add_mul hΦ hG (c := 1) hV
        (fun y hy => (hX y hy).1) hzV)] with p hp hpG
    simpa [F, (hk₀O p.1).2] using And.intro hp hpG
  obtain ⟨Θ, hKΘ, hΘU, hΘF, hΘs, hΘs'⟩ := exists_openPartialHomeomorph_of_leftInverse
    (I := 𝓘(ℝ, ℂ × ℝ)) (J := 𝓡 3) (by simp [Complex.finrank_real_complex]) (f := F)
    (hd.isCompact_image.prod (isCompact_singleton (x := (0 : ℝ))))
    (isOpen_interior (s := {p : ℂ × ℝ | F p ∈ O ∧ G (F p) = p.2}))
    (fun ⟨w, s⟩ ⟨hw, (hs : s = 0)⟩ => mem_interior_iff_mem_nhds.2 (hs ▸ hgood w hw))
    hF.contMDiffOn
    (fun ⟨w, s⟩ ⟨_, (hs : s = 0)⟩ ⟨w', s'⟩ ⟨_, (hs' : s' = 0)⟩ h => by
      subst hs hs'
      rw [hF0, hF0] at h
      rw [hk₀i h])
    fun ⟨w, s⟩ ⟨hw, (hs : s = 0)⟩ => by
      subst hs
      obtain ⟨P, hP, hPk⟩ := hleft w
      refine ⟨fun y => (P (Φ (-G y) y), G y), ?_, ?_⟩
      · refine ContMDiffAt.prodMk_space (hP.comp_of_eq ?_ ?_) hG.contMDiffAt
        · exact (hΦ.contMDiff.comp (hG.neg.prodMk contMDiff_id)).contMDiffAt
        · simp [hF0, (hk₀O w).2, hΦ.map_zero]
      · filter_upwards [hgood w hw, (continuous_fst.tendsto (w, (0 : ℝ))).eventually hPk]
          with p hp hpP
        rw [hp.2, show Φ (-p.2) (F p) = k₀ p.1 by
          simp only [F]; rw [← hΦ.map_add, neg_add_cancel, hΦ.map_zero], hpP]
  refine ⟨k₀, d, Θ, hk₀, hk₀i, hk₀O, hleft, hd, hdk, hKΘ, hΘs, hΘs', fun y hy => ?_,
    fun p hp => ?_,
    fun w _ => hΘF ▸ hF0 w, ?_⟩
  · rw [← Θ.right_inv hy, hΘF]
    exact (interior_subset (hΘU (Θ.map_target hy))).1
  · rw [hΘF]
    exact (interior_subset (hΘU hp)).2
  · rintro _ ⟨z, hz, rfl⟩ j hj
    rw [hΘF]
    filter_upwards [(hlim _).eventually (eventually_apply_eq_add_mul hΦ (hh j) (c := 0)
      (hV.inter isOpen_interior) (fun y hy => (hX y hy.1).2 j (interior_subset hy.2))
      ⟨hdk z hz ▸ hgV (mem_image_of_mem g hz), hj⟩)] with p hp
    simpa [F] using hp

end Canon.Sutured

end
