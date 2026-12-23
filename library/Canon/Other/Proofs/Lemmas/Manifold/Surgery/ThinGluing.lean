import Canon.Other.Proofs.Lemmas.Manifold.Surgery.SlamDunk

/-!
# Thin tubes with the same gluing map

The squeeze of the disc commutes with the exchange of circles, so the tubes of a surgery may be
squeezed into given neighbourhoods of their cores without changing the gluing map.

## Main results

* `Canon.IsFramedSurgeryGluing.exists_thin`
-/

noncomputable section

open Topology Set Function
open scoped Manifold ContDiff

attribute [local instance] finrank_real_complex_fact'

namespace Canon

open UnknotTube (V)
open BorromeanTubes (squeeze squeezeCoord)

/-- The squeeze carries real numbers to real numbers. -/
theorem exists_squeeze_ofReal (δ : ℝ) (t : ℝ) : ∃ s : ℝ, squeeze δ (t : ℂ) = (s : ℂ) :=
  ⟨δ * ((√(1 + t ^ 2))⁻¹ * t), by
    simp [squeeze, OpenPartialHomeomorph.univUnitBall_apply, Complex.real_smul, Complex.norm_real]⟩

/-- The squeeze of the disc factor in coordinates. -/
theorem solidTorusCoord_squeezeCoord (δ : ℝ) (v : V) :
    ((solidTorusCoord v).1, squeeze δ (solidTorusCoord v).2) =
      solidTorusCoord (squeezeCoord δ v) := by
  refine Prod.ext (by simp [solidTorusCoord, squeezeCoord]) ?_
  apply Complex.ext <;>
    simp [solidTorusCoord, squeeze, squeezeCoord, OpenPartialHomeomorph.univUnitBall_apply,
      Complex.sq_norm, Complex.normSq_apply, ← pow_two] <;> field_simp <;> tauto

variable {M N : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold (𝓡 3) ∞ M]
  [TopologicalSpace N] [ChartedSpace V N] [IsManifold (𝓡 3) ∞ N]
  {o : ManifoldOrientation (𝓡 3) M} {o₁ : ManifoldOrientation (𝓡 3) N} {ι : Type*}
  {τ : ι → Circle × ℂ → M} {σ : ι → Circle × ℂ → N} {ψ : M → N}

/-- The tubes of a link may be squeezed into given neighbourhoods of their cores. -/
theorem IsFramedLinkTubes.exists_squeeze (hl : IsFramedLinkTubes o τ) {W : ι → Set M}
    (hW : ∀ i, IsOpen (W i)) (hsub : ∀ i, coreCircle (τ i) ⊆ W i) :
    ∃ ε : ι → ℝ, (∀ i, 0 < ε i) ∧
      IsFramedLinkTubes o (fun i => τ i ∘ fun q : Circle × ℂ => (q.1, squeeze (ε i) q.2)) ∧
      (∀ i, range (τ i ∘ fun q : Circle × ℂ => (q.1, squeeze (ε i) q.2)) ⊆ W i) ∧
      ∀ i, coreCircle (τ i ∘ fun q : Circle × ℂ => (q.1,
        squeeze (ε i) q.2)) = coreCircle (τ i) := by
  have key : ∀ i, ∃ ε > 0, ∀ z : Circle, ∀ w : ℂ, ‖w‖ < ε → τ i (z, w) ∈ W i := fun i => by
    obtain ⟨u, v, -, hv, hu, hv', huv⟩ := generalized_tube_lemma
      (isCompact_univ (X := Circle)) (isCompact_singleton (x := (0 : ℂ)))
      ((hW i).preimage (hl.tube i).isOpenEmbedding.continuous)
      fun q hq => hsub i ⟨q.1, congrArg (τ i) (Prod.ext rfl hq.2.symm)⟩
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hv 0 (hv' rfl)
    exact ⟨ε, hε, fun z w hw => huv (mk_mem_prod (hu (mem_univ z))
      (hball (mem_ball_zero_iff.2 hw)))⟩
  choose ε hε hεW using key
  let S : ι → Circle × ℂ → Circle × ℂ := fun i q => (q.1, squeeze (ε i) q.2)
  have hS : ∀ i, IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ (S i) := fun i q =>
    SlamDunk.isLocalDiffeomorphAt_prod (SlamDunk.isLocalDiffeomorphAt_circle_id _)
      (BorromeanTubes.isLocalDiffeomorph_squeeze (hε i).ne' _)
  have hinj : ∀ i, Injective (S i) := fun i p q e =>
    Prod.ext (congrArg Prod.fst e :)
      (BorromeanTubes.injective_squeeze (hε i).ne' (congrArg Prod.snd e :))
  refine ⟨ε, hε,
    { tube := fun i => SlamDunk.isOrientedTube_comp (hl.tube i) (hS i) (hinj i)
        (solidTorusCoord_squeezeCoord (ε i)) (BorromeanTubes.hasFDerivAt_squeezeCoord _)
        (by rw [BorromeanTubes.det_diagonal]; exact sq_pos_of_pos (hε i))
      disjoint := fun i j hij =>
        (hl.disjoint hij).mono (range_comp_subset_range _ _) (range_comp_subset_range _ _)
      finite := hl.finite },
    fun i => range_subset_iff.2 fun q => hεW i _ _ (BorromeanTubes.norm_squeeze_lt (hε i) q.2),
    fun i => ?_⟩
  simp only [coreCircle, comp_apply, BorromeanTubes.squeeze_zero]

/-- Surgery is unchanged when the tubes of both sides are squeezed alike. -/
theorem IsFramedSurgeryGluing.comp_squeeze (h : IsFramedSurgeryGluing o o₁ τ σ ψ) {ε : ι → ℝ}
    (hε : ∀ i, 0 < ε i)
    (hlS : IsFramedLinkTubes o fun i => τ i ∘ fun q : Circle × ℂ => (q.1, squeeze (ε i) q.2)) :
    IsFramedSurgeryGluing o o₁ (fun i => τ i ∘ fun q : Circle × ℂ => (q.1, squeeze (ε i) q.2))
      (fun i => σ i ∘ fun q : Circle × ℂ => (q.1, squeeze (ε i) q.2)) ψ := by
  let S : ι → Circle × ℂ → Circle × ℂ := fun i q => (q.1, squeeze (ε i) q.2)
  have hS0 : ∀ i z, S i (z, 0) = (z, 0) := fun i z => by simp [S, BorromeanTubes.squeeze_zero]
  have hl : ∀ i, IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ (S i) :=
    fun i q => SlamDunk.isLocalDiffeomorphAt_prod (SlamDunk.isLocalDiffeomorphAt_circle_id _)
      (BorromeanTubes.isLocalDiffeomorph_squeeze (hε i).ne' _)
  have hinj : ∀ i, Injective (S i) := fun i p q e =>
    Prod.ext (congrArg Prod.fst e :)
      (BorromeanTubes.injective_squeeze (hε i).ne' (congrArg Prod.snd e :))
  have hne : ∀ i {w : ℂ}, w ≠ 0 → squeeze (ε i) w ≠ 0 := fun i w hw e =>
    hw (BorromeanTubes.injective_squeeze (hε i).ne' (e.trans (BorromeanTubes.squeeze_zero _).symm))
  have hc : ∀ i, coreCircle (τ i ∘ S i) = coreCircle (τ i) := fun i => by
    simp only [coreCircle, comp_apply, hS0]
  have hc' : ∀ i, coreCircle (σ i ∘ S i) = coreCircle (σ i) := fun i => by
    simp only [coreCircle, comp_apply, hS0]
  exact
    { link := hlS
      newTube_isOpenEmbedding := fun i => (h.newTube_isOpenEmbedding i).comp
        (IsLocalHomeomorph.isOpenEmbedding_of_injective (hl i).isLocalHomeomorph (hinj i))
      newTube_isLocalDiffeomorph := fun i q =>
        (hl i q).comp _ _ (h.newTube_isLocalDiffeomorph i _)
      newTube_disjoint := fun i j hij => by simpa [hc', S] using h.newTube_disjoint hij
      contMDiffOn := by simpa only [hc, S] using h.contMDiffOn
      injOn := by simpa only [hc, S] using h.injOn
      image_compl := by simpa only [hc, hc', S] using h.image_compl
      orientation := fun p hp => h.orientation p fun i hi => hp i ((hc i).symm ▸ hi)
      gluing := fun i z x hx => by
        simp only [comp_apply, h.gluing i z _ (hne i hx), exchangeCircles_squeeze (hε i)] }

/-- The tubes of a surgery may be squeezed into given neighbourhoods of their cores, with the
same gluing map, the real annuli staying in the old ones. -/
theorem IsFramedSurgeryGluing.exists_thin (h : IsFramedSurgeryGluing o o₁ τ σ ψ)
    {W : ι → Set M} (hW : ∀ i, IsOpen (W i)) (hsub : ∀ i, coreCircle (τ i) ⊆ W i) :
    ∃ (τ' : ι → Circle × ℂ → M) (σ' : ι → Circle × ℂ → N),
      IsFramedSurgeryGluing o o₁ τ' σ' ψ ∧ (∀ i, range (τ' i) ⊆ W i ∩ range (τ i)) ∧
      (∀ i, coreCircle (τ' i) = coreCircle (τ i)) ∧
      ∀ i z (t : ℝ), ∃ s : ℝ, τ' i (z, (t : ℂ)) = τ i (z, (s : ℂ)) := by
  obtain ⟨ε, hε, hlS, hεW, hc⟩ := h.link.exists_squeeze hW hsub
  refine ⟨_, _, h.comp_squeeze hε hlS, fun i => ?_, hc, fun i z t => ?_⟩
  · rintro _ ⟨q, rfl⟩
    exact ⟨hεW i (mem_range_self q), mem_range_self _⟩
  · obtain ⟨s, hs⟩ := exists_squeeze_ofReal (ε i) t
    exact ⟨s, by simp [hs]⟩

end Canon
