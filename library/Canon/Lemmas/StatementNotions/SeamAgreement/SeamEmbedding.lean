/-
Embeddings of product shape at a seam.
-/
import Canon.Lemmas.Manifold.SphereTangent
import Canon.Lemmas.QuantisationTheory.BVBFV.ImageCharge.SeamFrame
import Canon.StatementNotions.SeamAgreement

/-!
# Embeddings of product shape at a seam

A glued manifold has an embedding into a Euclidean space which has product shape at the seam.

## Main results

* `StatementNotions.exists_hasProductShape`
-/

open Set Filter Function Module
open scoped Manifold ContDiff Topology RealInnerProductSpace
open BVBFV QuantisationTheory.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace StatementNotions

/-- A vector space with a distinguished coordinate, as a Euclidean space in which that coordinate is
the first one. -/
theorem exists_euclidean_fst (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] :
    ∃ (N : ℕ) (K : (ℝ × F) ≃L[ℝ] EuclideanSpace ℝ (Fin N)) (ν : EuclideanSpace ℝ (Fin N)),
      ‖ν‖ = 1 ∧ K (1, 0) = ν ∧ ∀ a, ⟪ν, K a⟫ = a.1 := by
  let K : (ℝ × F) ≃L[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ F + 1)) :=
    (((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr
      (toEuclidean.trans (EuclideanSpace.equiv (Fin (finrank ℝ F)) ℝ))).trans
        (Fin.consEquivL ℝ fun _ => ℝ)).trans (EuclideanSpace.equiv (Fin (finrank ℝ F + 1)) ℝ).symm
  refine ⟨finrank ℝ F + 1, K, EuclideanSpace.single 0 1, by simp, ?_, fun a => ?_⟩
  · ext i
    refine Fin.cases ?_ (fun j => ?_) i
    · show (1 : ℝ) = _
      simp
    · show (toEuclidean (0 : F)) j = _
      simp
  · rw [EuclideanSpace.inner_single_left, map_one, one_mul]
    rfl

variable {n : ℕ} {P₁ P₂ P : PolarisedManifold n}

/-- **A glued manifold has an embedding of product shape at the seam.** -/
theorem exists_hasProductShape (G : BoundaryGluing P₁ P₂ P) :
    ∃ (N : ℕ) (e : P.M → EuclideanSpace ℝ (Fin N)) (r : P.M → P.M), HasProductShape G e r := by
  set I := 𝓡∂ (n + 1)
  obtain ⟨m, es, t, r, U, ⟨hUo, hsU, -⟩, hes, hts, ⟨hrs, hr⟩, ⟨hinj, hUd⟩, ht0, hretr, hp, -⟩ :=
    exists_seamFrame G.isCutAlong
  have hcut := G.isCutAlong
  obtain ⟨-, ⟨hseam, -, -, -⟩, -, -, -, ⟨hπ, -, -, -⟩, ⟨hjp, -, -, -⟩, -⟩ := G.isCutAlong
  obtain ⟨χ, hχ0, hχ1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed I (n := (⊤ : ℕ∞))
    hUo.isClosed_compl (isCompact_range hseam.continuous).isClosed
    (disjoint_compl_left_iff_subset.2 hsU)
  obtain ⟨N', ι, hι, hιe, hdι⟩ := exists_embedding_euclidean_of_compact (I := I) (M := P.M)
  have hχU : ∀ x, χ x = 1 → x ∈ U := fun x hx => by_contra fun h =>
    one_ne_zero (hx.symm.trans (hχ0.filter_mono (nhds_le_nhdsSet h)).self_of_nhds)
  obtain ⟨N, K, ν, hν, hKν, hνK⟩ := exists_euclidean_fst
    (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin N') × ℝ)
  let q : P.M → ℝ × EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin N') × ℝ := fun x =>
    (t x, es x, (1 - χ x) • ι x, 1 - χ x)
  have hχs : ContMDiff I 𝓘(ℝ) ∞ fun x => 1 - χ x := contMDiff_const.sub χ.contMDiff
  have hq : ContMDiff I 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin N') × ℝ) ∞ q :=
    hts.prodMk_space (hes.prodMk_space ((hχs.smul hι).prodMk_space hχs))
  have hνe : ∀ x, ⟪ν, K (q x)⟫ = t x := fun x => hνK _
  -- the values near the seam
  have hq1 : ∀ x, χ x = 1 → q x = (t x, es x, 0, 0) := fun x hx => by simp [q, hx]
  have hs1 : ∀ s, χ (G.seam s) = 1 := fun s =>
    (hχ1.filter_mono (nhds_le_nhdsSet (mem_range_self s))).self_of_nhds
  have hrseam : ∀ s, r (G.seam s) = G.seam s := fun s => by
    have h := hsU (mem_range_self s)
    obtain ⟨h1, -, h3, h4⟩ := hr _ h
    refine hinj h1 h (Prod.ext h3 ?_)
    show t _ = t _
    rw [h4, (ht0 _ h).2 (mem_range_self s), neg_zero]
  refine ⟨N, K ∘ q, r, K.toContinuousLinearMap.contMDiff.comp hq,
    K.injective.comp fun x y hxy => ?_, fun x => ?_, ν, hν,
    fun s => (hνe _).trans ((ht0 _ (hsU (mem_range_self s))).2 (mem_range_self s)), ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hxy
    obtain ⟨h2, h3⟩ := Prod.ext_iff.1 h2
    obtain ⟨h3, h4⟩ := Prod.ext_iff.1 h3
    have hχ : χ x = χ y := sub_right_injective h4
    by_cases hx : χ x = 1
    · exact hinj (hχU x hx) (hχU y (hχ.symm.trans hx)) (Prod.ext h2 h1)
    · have h3 : (1 - χ x) • ι x = (1 - χ y) • ι y := h3
      rw [← hχ] at h3
      exact hιe.injective (smul_right_injective _ (sub_ne_zero.2 (Ne.symm hx)) h3)
  · refine (injective_iff_map_eq_zero (differentialAt (K ∘ q) x)).2 fun v hv => ?_
    have hqd : MDifferentiableAt I
        𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin N') × ℝ) q x :=
      hq.mdifferentiableAt (by simp)
    have h0 : mvfderiv I q x v = 0 := (map_eq_zero_iff _ K.injective).1
      ((DFunLike.congr_fun (Manifold.mvfderiv_clm_comp K.toContinuousLinearMap hqd) v).symm.trans
        hv)
    have hL : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
        (L : ℝ × EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin N') × ℝ →L[ℝ] V),
        mvfderiv I (fun y => L (q y)) x v = 0 := fun {V} _ _ L =>
      (DFunLike.congr_fun (Manifold.mvfderiv_clm_comp L hqd) v).trans
        ((congrArg L h0).trans (map_zero L))
    by_cases hx : χ x = 1
    · exact (hUd x (hχU x hx)).1 ((hL (((ContinuousLinearMap.fst ℝ _ _).comp
        (ContinuousLinearMap.snd ℝ _ _)).prod (ContinuousLinearMap.fst ℝ _ _))).trans
          (map_zero _).symm)
    · have h1 : mvfderiv I (fun y => (1 - χ y) • ι y) x v = 0 :=
        hL ((ContinuousLinearMap.fst ℝ _ _).comp
          ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)))
      have h2 : mvfderiv I (fun y => 1 - χ y) x v = 0 :=
        hL ((ContinuousLinearMap.snd ℝ _ _).comp
          ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)))
      have h3 : (1 - χ x) • mvfderiv I ι x v + mvfderiv I (fun y => 1 - χ y) x v • ι x = 0 :=
        (DFunLike.congr_fun (mvfderiv_smul (hχs.mdifferentiableAt (by simp))
          (hι.mdifferentiableAt (by simp))) v).symm.trans h1
      rw [h2, zero_smul, add_zero] at h3
      exact hdι x (((smul_eq_zero.1 h3).resolve_left (sub_ne_zero.2 (Ne.symm hx))).trans
        (map_zero (mfderiv I (𝓡 N') ι x)).symm)
  · have hχr : ∀ᶠ x in 𝓝ˢ (range G.seam), x ∈ U ∧ χ x = 1 ∧ χ (r x) = 1 ∧
        ∃ s, es x = es (G.seam s) := by
      refine eventually_nhdsSet_iff_forall.2 ?_
      rintro _ ⟨s, rfl⟩
      obtain ⟨p, -, -, hpe⟩ := hretr ⟨s⟩
      have h1 : ∀ᶠ x in 𝓝 (G.seam s), χ x = 1 :=
        hχ1.filter_mono (nhds_le_nhdsSet (mem_range_self s))
      have hU := hUo.mem_nhds (hsU (mem_range_self s))
      have hc : Tendsto r (𝓝 (G.seam s)) (𝓝 (G.seam s)) := by
        have h := (hrs.continuousOn.continuousAt hU).tendsto
        rwa [hrseam] at h
      filter_upwards [hU, h1, hc.eventually h1] with x h2 h3 h4 using ⟨h2, h3, h4, p x, hpe x h2⟩
    filter_upwards [hχr] with x ⟨hxU, hx, hrx, s, hs⟩
    obtain ⟨-, -, h3, h4⟩ := hr x hxU
    have hKt : ∀ a b : ℝ, ∀ c, K (a, c) - b • ν = K (a - b, c) := fun a b c => by
      rw [← hKν, ← map_smul, ← map_sub]
      simp
    simp only [comp_apply, hνe]
    refine ⟨⟨s, ?_⟩, ?_⟩
    · rw [comp_apply, comp_apply, hq1 _ (hs1 s), hq1 x hx, hKt, sub_self, hs,
        (ht0 _ (hsU (mem_range_self s))).2 (mem_range_self s)]
    · rw [hq1 _ hrx, hq1 x hx, hKt, h3, h4]
      ring_nf
  · refine eventually_nhdsSet_iff_forall.2 ?_
    rintro _ ⟨s, rfl⟩
    set z : P₁.M ⊕ P₂.M := Sum.inl (P₁.incl (G.seam₁ s))
    obtain ⟨hzb, hz0⟩ := eventually_mem_range_of_copy hcut (z := z) (Or.inl ⟨s, rfl⟩)
    have h := eventually_nonneg_of_mfderiv_pos (hts.comp hπ) hzb (hz0.mono fun y hy hyb =>
      (ht0 _ (hsU (hy hyb))).2 (hy hyb)) (hp s)
    rw [← Topology.IsOpenEmbedding.inl.map_nhds_eq, eventually_map] at h
    exact h.mono fun y hy => hy.1.trans_eq (hνe _).symm

end StatementNotions
