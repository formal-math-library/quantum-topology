import Canon.Other.Proofs.Lemmas.Manifold.FollowPoints

/-!
# A family of diffeomorphisms that moves each point in every direction

Around a compact set in an open set of a manifold there is a smooth family of diffeomorphisms with
finitely many parameters, the identity at the origin and outside the open set, whose derivative in
the parameter at the origin is onto at every point of the compact set: in finitely many balls a
bump times a short vector is added.

## Main results

* `Canon.exists_spanning_family`
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

/-- Around a point of an open set there is a family of diffeomorphisms supported in the open set
whose derivative in the parameter is onto at all nearby points. -/
private theorem exists_spanning_family_point {U : Set M} (hU : IsOpen U) {x : M} (hx : x ∈ U) :
    ∃ (W : Set M) (Φ : E → M ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M), W ∈ 𝓝 x ∧
      ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ (fun p : E × M => Φ p.1 p.2) ∧
      (∀ y, Φ 0 y = y) ∧ (∀ v, ∀ y ∉ U, Φ v y = y) ∧
      ∀ y ∈ W, Surjective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun v => Φ v y) 0) := by
  obtain ⟨κ, g, hκ, hg, hgb, hgd, hgz, hg0, hgC⟩ := exists_push_origin (E := E)
  obtain ⟨e, heo, hes, hed, he0, her⟩ := exists_ball_embedding (E := E) hU hx
  obtain ⟨Φ, hΦ, hΦe, hΦid, hΦout⟩ := exists_diffeomorph_extend (P := E) heo hes hed
    (show ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ fun q : E × E => g q.1 q.2 from
      hg.contMDiff.comp (contMDiff_fst.prodMk_space contMDiff_snd))
    hgb (fun s q => by rw [mfderiv_eq_fderiv]; exact hgd s q)
    (isCompact_closedBall (0 : E) 2) hgC
  -- the derivative in the parameter at the origin, the identity at the centre
  let L : E → E →L[ℝ] E := fun q => fderiv ℝ (fun v => g v q) 0
  have hgq : ∀ q, ContDiff ℝ ∞ fun v => g v q := fun q =>
    hg.comp (contDiff_id.prodMk contDiff_const)
  have hLeq : ∀ q, L q = (fderiv ℝ (uncurry g) (0, q)).comp (.inl ℝ E E) := fun q => by
    rw [show L q = fderiv ℝ (uncurry g ∘ fun v => (v, q)) 0 from rfl,
      fderiv_comp 0 (hg.differentiable (by simp) _)
        (hasFDerivAt_prodMk_left (0 : E) q).differentiableAt,
      (hasFDerivAt_prodMk_left (0 : E) q).fderiv]
  have hLc : Continuous L := by
    simp only [show L = fun q => _ from funext hLeq]
    exact ((hg.continuous_fderiv (by simp)).comp (continuous_const.prodMk continuous_id)).clm_comp
      continuous_const
  have hL0 : L 0 = ContinuousLinearMap.id ℝ E := by
    refine (Filter.EventuallyEq.fderiv_eq ?_).trans fderiv_id
    filter_upwards [Metric.closedBall_mem_nhds (0 : E) hκ] with v hv
    exact hg0 v (mem_closedBall_zero_iff.1 hv)
  have hopen : IsOpen {A : E →L[ℝ] E | Injective A} := ContinuousLinearMap.isOpen_injective
  refine ⟨e '' (L ⁻¹' {A | Injective A}), Φ, ?_, hΦ,
    fun y => hΦid 0 (funext hgz) y, fun v y hy => hΦout v y fun h =>
      hy (her (image_subset_range _ _ h)), ?_⟩
  · rw [← he0]
    exact (heo.isOpenMap _ (hopen.preimage hLc)).mem_nhds
      ⟨0, by simp only [mem_preimage, hL0, mem_ofPred_eq]; exact injective_id, rfl⟩
  · rintro _ ⟨q, hq, rfl⟩
    rw [show (fun v => Φ v (e q)) = e ∘ fun v => g v q from funext fun v => hΦe v q,
      mfderiv_comp 0 (hes.mdifferentiableAt (by simp))
        ((hgq q).contMDiff.mdifferentiableAt (by simp)), mfderiv_eq_fderiv]
    exact (hed _).2.comp (LinearMap.surjective_of_injective (f := (L q).toLinearMap) hq)

/-- Around a compact set in an open set there is a smooth family of diffeomorphisms with finitely
many parameters, the identity at the origin and outside the open set, whose derivative in the
parameter at the origin is onto at every point of the compact set. -/
theorem exists_spanning_family {C U : Set M} (hC : IsCompact C) (hU : IsOpen U) (hCU : C ⊆ U) :
    ∃ (k : ℕ) (Φ : (Fin k → E) → M ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M),
      ContMDiff (𝓘(ℝ, Fin k → E).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ (fun p : (Fin k → E) × M => Φ p.1 p.2) ∧
      (∀ y, Φ 0 y = y) ∧ (∀ v, ∀ y ∉ U, Φ v y = y) ∧
      ∀ y ∈ C, Surjective (mfderiv 𝓘(ℝ, Fin k → E) 𝓘(ℝ, E) (fun v => Φ v y) 0) := by
  classical
  choose W Φ hW hΦ hΦ0 hΦU hΦs using fun x : C =>
    exists_spanning_family_point (E := E) hU (hCU x.2)
  obtain ⟨t, ht⟩ := hC.elim_nhds_subcover' (fun x hx => W ⟨x, hx⟩) fun x hx => hW ⟨x, hx⟩
  let c : Fin t.card → C := fun i => t.equivFin.symm i
  suffices h : ∀ s : Finset (Fin t.card),
      ∃ Ψ : (Fin t.card → E) → M ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M,
        ContMDiff (𝓘(ℝ, Fin t.card → E).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞
          (fun p : (Fin t.card → E) × M => Ψ p.1 p.2) ∧
        (∀ y, Ψ 0 y = y) ∧ (∀ v, ∀ y ∉ U, Ψ v y = y) ∧
        (∀ i ∈ s, ∀ w y, Ψ (Pi.single i w) y = Φ (c i) w y) ∧
        ∀ i ∉ s, ∀ w y, Ψ (Pi.single i w) y = y by
    obtain ⟨Ψ, hΨ, h0, hout, hin, -⟩ := h Finset.univ
    refine ⟨t.card, Ψ, hΨ, h0, hout, fun y hy => ?_⟩
    obtain ⟨x, hxt, hyW⟩ := mem_iUnion₂.1 (ht hy)
    set i := t.equivFin ⟨x, hxt⟩
    have hci : c i = x := by simp [c, i]
    have hΨy : ContMDiff 𝓘(ℝ, Fin t.card → E) 𝓘(ℝ, E) ∞ fun v => Ψ v y :=
      hΨ.comp (contMDiff_id.prodMk contMDiff_const)
    let ι : E →L[ℝ] Fin t.card → E := ContinuousLinearMap.single ℝ (fun _ => E) i
    have e : (fun w => Φ (c i) w y) = (fun v => Ψ v y) ∘ ι := funext fun w =>
      (hin i (Finset.mem_univ i) w y).symm
    have hs := hΦs (c i) y (by rw [hci]; exact hyW)
    rw [e, mfderiv_comp 0 (hΨy.mdifferentiableAt (by simp))
      ι.differentiableAt.mdifferentiableAt, map_zero] at hs
    exact Surjective.of_comp (g := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin t.card → E) ι 0) hs
  intro s
  induction s using Finset.induction with
  | empty =>
    exact ⟨fun _ => .refl _ _ _, contMDiff_snd, fun _ => rfl, fun _ _ _ => rfl,
      fun i hi => absurd hi (Finset.notMem_empty i), fun _ _ _ _ => rfl⟩
  | @insert j s hj ih =>
    obtain ⟨Ψ, hΨ, h0, hout, hin, hid⟩ := ih
    refine ⟨fun v => (Ψ v).trans (Φ (c j) (v j)), ?_, fun y => ?_, fun v y hy => ?_,
      fun i hi w y => ?_, fun i hi w y => ?_⟩
    · exact (hΦ (c j)).comp
        (((contDiff_apply ℝ E j).contMDiff.comp contMDiff_fst).prodMk hΨ)
    · show Φ (c j) 0 (Ψ 0 y) = y
      rw [h0, hΦ0]
    · show Φ (c j) (v j) (Ψ v y) = y
      rw [hout v y hy, hΦU (c j) _ y hy]
    · show Φ (c j) ((Pi.single i w : Fin t.card → E) j) (Ψ (Pi.single i w) y) = _
      rcases Finset.mem_insert.1 hi with rfl | hi'
      · rw [Pi.single_eq_same, hid i hj]
      · rw [Pi.single_eq_of_ne (fun h => hj (by rwa [h])), hin i hi', hΦ0]
    · rw [Finset.mem_insert, not_or] at hi
      show Φ (c j) ((Pi.single i w : Fin t.card → E) j) (Ψ (Pi.single i w) y) = y
      rw [Pi.single_eq_of_ne (Ne.symm hi.1), hid i hi.2, hΦ0]

end Canon

end
