/-
Bands across framed arcs of a thickened surface.
-/
import Canon.Lemmas.Links5.Proofs.StatedTangle.Side

/-!
# Bands across framed arcs

A smooth family of framed arcs of `F × ℝ`, whose inner points are in the interior, is followed by a
smooth family of bands with these arcs as cores.  The widths of the bands are the framings, made
upright near the ends of the arcs; so the ends of the bands are vertical.

## Main result

* `Links5.exists_arcBand`: the family of bands.
-/

noncomputable section

open Set Function Filter Skein
open Canon (curveVelocity)
open Canon.Skein (FramedPoint thickeningModel)
open Skein.OtherBridge (squash squash_zero contDiff_squash abs_squash_le hasDerivAt_squash_zero
  exists_embedding_retraction mfderiv_leftInverse_apply)
open scoped Manifold ContDiff Topology

namespace Links5

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]

/-- The width of a band with the transversals `s ↦ (X s, z + s * k)`. -/
theorem bandWidth_of_fst {b : ℝ × ℝ → F × ℝ} {t : ℝ} {X : ℝ → F} {z k : ℝ}
    (hb : ∀ s, b (t, s) = (X s, z + s * k)) {L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2)}
    (hX : HasMFDerivAt 𝓘(ℝ) (𝓡∂ 2) X 0 L) : bandWidth b t = (L 1, k) := by
  have hd : HasDerivAt (fun s : ℝ => z + s * k) k 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const k).const_add z
  have h := hX.prodMk hd.hasFDerivAt.hasMFDerivAt
  rw [show (fun s => (X s, z + s * k)) = fun s => b (t, s) from funext fun s => (hb s).symm] at h
  exact (DFunLike.congr_fun h.mfderiv (1 : ℝ)).trans (Prod.ext rfl (one_smul ℝ k))

variable [IsManifold (𝓡∂ 2) ∞ F]

/-- **Bands across a family of framed arcs.**  A smooth family of framed arcs, whose inner points
are in the interior, is followed by a smooth family of bands.  The cores are the arcs and the
widths are the framings, made upright near the ends; the ends are vertical lines. -/
theorem exists_arcBand [T2Space F] {A : ℝ × ℝ → FramedPoint F}
    (hA : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) thickeningModel.tangent ∞ A (univ ×ˢ Icc 0 1))
    (hint : ∀ v ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) 1, (𝓡∂ 2).IsInteriorPoint (A (v, t)).proj.1)
    {η : ℝ} (hη : 0 < η) :
    ∃ B : ℝ → ℝ × ℝ → F × ℝ,
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) thickeningModel ∞ (fun q : ℝ × ℝ × ℝ => B q.1 q.2)
        (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ univ)) ∧
      ∀ u, ∀ t ∈ Icc (0 : ℝ) 1,
        coreFrame (B u) t = tilt (endCut η t) (A (Real.smoothTransition u, t)) ∧
        (t ∈ Ioo (0 : ℝ) 1 → ∀ s, (𝓡∂ 2).IsInteriorPoint (B u (t, s)).1) ∧
        (t = 0 ∨ t = 1 → ∀ s, B u (t, s) = ((A (Real.smoothTransition u, t)).proj.1,
          (A (Real.smoothTransition u, t)).proj.2 +
            s * (A (Real.smoothTransition u, t)).vector.2)) := by
  have : Nonempty F := ⟨(A (0, 0)).proj.1⟩
  set D : Set (ℝ × ℝ) := univ ×ˢ Icc 0 1 with hD
  -- the points and the vectors of the arcs
  have hp : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) thickeningModel ∞ (fun p => (A p).proj) D :=
    (Bundle.contMDiff_proj _).comp_contMDiffOn hA
  have hx : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ (fun p => (A p).proj.1) D :=
    contMDiff_fst.comp_contMDiffOn hp
  have hh : ContDiffOn ℝ ∞ (fun p => (A p).proj.2) D :=
    (contMDiff_snd.comp_contMDiffOn hp).contDiffOn
  have hE : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).tangent.prod 𝓘(ℝ).tangent) ∞
      (fun p => equivTangentBundleProd (𝓡∂ 2) F 𝓘(ℝ) ℝ (A p)) D :=
    contMDiff_equivTangentBundleProd.comp_contMDiffOn hA
  have hk : ContDiffOn ℝ ∞ (fun p => (A p).vector.2) D :=
    ((contMDiff_snd_tangentBundle_modelSpace ℝ 𝓘(ℝ)).comp_contMDiffOn
      (contMDiff_snd.comp_contMDiffOn hE)).contDiffOn
  -- the middle of the arcs, in a normed space
  set M : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Icc (η / 4) (1 - η / 4) with hM
  have hMc : IsCompact M := isCompact_Icc.prod isCompact_Icc
  have hMD : M ⊆ D := fun p hp => ⟨mem_univ _, by linarith [hp.2.1], by linarith [hp.2.2]⟩
  obtain ⟨N, j, π, W, U, hj, hU, hKU, hW, hjW, -, -, hπ, hπj⟩ := exists_embedding_retraction
    (I := 𝓡∂ 2) (hMc.image_of_continuousOn (hx.continuousOn.mono hMD)) (by
      rintro _ ⟨⟨v, t⟩, ⟨hv, ht⟩, rfl⟩
      exact hint v hv t ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  have hxU : ∀ p ∈ M, (A p).proj.1 ∈ U := fun p hp => hKU ⟨p, hp, rfl⟩
  set W' : Set (Fin N → EuclideanSpace ℝ (Fin 2) × ℝ) := W ∩ π ⁻¹' (𝓡∂ 2).interior F with hW'
  have hW'o : IsOpen W' := hπ.continuousOn.isOpen_inter_preimage hW
    ((𝓡∂ 2).isOpen_interior (n := ∞) (by simp))
  let g : ℝ × ℝ → Fin N → EuclideanSpace ℝ (Fin 2) × ℝ := fun p =>
    (tangentMap (𝓡∂ 2) 𝓘(ℝ, Fin N → EuclideanSpace ℝ (Fin 2) × ℝ) j
      (equivTangentBundleProd (𝓡∂ 2) F 𝓘(ℝ) ℝ (A p)).1).2
  have hg : ContDiffOn ℝ ∞ g D :=
    ((contMDiff_snd_tangentBundle_modelSpace (Fin N → EuclideanSpace ℝ (Fin 2) × ℝ)
      𝓘(ℝ, Fin N → EuclideanSpace ℝ (Fin 2) × ℝ)).comp_contMDiffOn
      ((hj.contMDiff_tangentMap (m := ∞) (by simp)).comp_contMDiffOn
        (contMDiff_fst.comp_contMDiffOn hE))).contDiffOn
  let G : ℝ × ℝ × ℝ → Fin N → EuclideanSpace ℝ (Fin 2) × ℝ := fun q =>
    j (A (q.1, q.2.1)).proj.1 + (q.2.2 * endCut η q.2.1) • g (q.1, q.2.1)
  have hpt : MapsTo (fun q : ℝ × ℝ × ℝ => (q.1, q.2.1)) (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ univ)) D :=
    fun q hq => ⟨mem_univ _, hq.2.1⟩
  have hG : ContDiffOn ℝ ∞ G (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ univ)) := by
    have h1 : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => (q.1, q.2.1) := by fun_prop
    have h2 : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => q.2.2 * endCut η q.2.1 :=
      contDiff_snd.snd.mul ((contDiff_endCut η).comp contDiff_snd.fst)
    exact ((hj.comp_contMDiffOn hx).contDiffOn.comp h1.contDiffOn hpt).add
      (h2.contDiffOn.smul (hg.comp h1.contDiffOn hpt))
  have hG0 : ∀ p ∈ M, ∀ s, s * endCut η p.2 = 0 → π (G (p.1, p.2, s)) = (A p).proj.1 :=
    fun p hp s hs => by
      show π (j (A p).proj.1 + (s * endCut η p.2) • g p) = _
      rw [hs, zero_smul, add_zero, hπj _ (hxU p hp)]
  obtain ⟨δ, hδ, hGδ⟩ : ∃ δ > 0, ∀ s : ℝ, |s| ≤ δ → ∀ p ∈ M, G (p.1, p.2, s) ∈ W' := by
    have h : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ p ∈ M, p ∈ M → G (p.1, p.2, s) ∈ W' := by
      refine hMc.eventually_forall_of_forall_eventually fun p hp => ?_
      have hc : ContinuousWithinAt (fun z : ℝ × ℝ × ℝ => G (z.2.1, z.2.2, z.1)) {z | z.2 ∈ M}
          (0, p) := by
        refine (hG.continuousOn.comp (f := fun z : ℝ × ℝ × ℝ => (z.2.1, z.2.2, z.1))
          (by fun_prop) fun z hz => ⟨mem_univ _, (hMD hz).2, mem_univ _⟩) _ ?_
        exact hp
      refine eventually_nhdsWithin_iff.1 (hc.eventually_mem (hW'o.mem_nhds ?_))
      show G (p.1, p.2, 0) ∈ W'
      have e : G (p.1, p.2, 0) = j (A p).proj.1 := by simp [G]
      refine ⟨e ▸ hjW ⟨_, hxU p hp, rfl⟩, ?_⟩
      show π (G (p.1, p.2, 0)) ∈ (𝓡∂ 2).interior F
      rw [hG0 p hp 0 (zero_mul _)]
      exact hint p.1 hp.1 p.2 ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩
    obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.1 h
    refine ⟨δ / 2, half_pos hδ, fun s hs p hp => h ?_ p hp hp⟩
    rw [Real.dist_eq, sub_zero]
    linarith
  -- the bands
  let σ : ℝ → ℝ := Real.smoothTransition
  have hσ : ∀ u, σ u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  let X : ℝ × ℝ × ℝ → F := fun q => if q.2.1 ∈ Ioo (η / 4) (1 - η / 4) then
    π (G (σ q.1, q.2.1, squash δ q.2.2)) else (A (σ q.1, q.2.1)).proj.1
  have hXm : ∀ q : ℝ × ℝ × ℝ, q.2.1 ∈ Ioo (η / 4) (1 - η / 4) →
      X q = π (G (σ q.1, q.2.1, squash δ q.2.2)) := fun q hq => if_pos hq
  have hXe : ∀ q : ℝ × ℝ × ℝ, endCut η q.2.1 = 0 → X q = (A (σ q.1, q.2.1)).proj.1 := by
    intro q hq
    by_cases h : q.2.1 ∈ Ioo (η / 4) (1 - η / 4)
    · rw [hXm q h]
      exact hG0 (σ q.1, q.2.1) ⟨hσ _, Ioo_subset_Icc_self h⟩ _ (by rw [hq, mul_zero])
    · exact if_neg h
  have hσs : ContDiff ℝ ∞ σ := Real.smoothTransition.contDiff
  have hm : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => (σ q.1, q.2.1) :=
    (hσs.comp contDiff_fst).prodMk contDiff_snd.fst
  have hmD : MapsTo (fun q : ℝ × ℝ × ℝ => (σ q.1, q.2.1)) (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ univ)) D :=
    fun q hq => ⟨mem_univ _, hq.2.1⟩
  have hXs : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ 2) ∞ X (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ univ)) := by
    intro q hq
    by_cases h : q.2.1 ∈ Ioo (η / 4) (1 - η / 4)
    · have ho : {q : ℝ × ℝ × ℝ | q.2.1 ∈ Ioo (η / 4) (1 - η / 4)} ∈ 𝓝 q :=
        (isOpen_Ioo.preimage (continuous_snd.fst)).mem_nhds h
      have h1 : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => (σ q.1, q.2.1, squash δ q.2.2) :=
        (hσs.comp contDiff_fst).prodMk (contDiff_snd.fst.prodMk
          ((contDiff_squash δ).comp contDiff_snd.snd))
      have h2 : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ 2) ∞
          (fun q => π (G (σ q.1, q.2.1, squash δ q.2.2))) ((univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ univ)) ∩
            {q : ℝ × ℝ × ℝ | q.2.1 ∈ Ioo (η / 4) (1 - η / 4)}) :=
        hπ.comp ((hG.comp h1.contDiffOn fun q hq => ⟨mem_univ _, hq.2.1, mem_univ _⟩).mono
          inter_subset_left).contMDiffOn fun q hq => (hGδ _ (abs_squash_le hδ q.2.2) (σ q.1, q.2.1)
            ⟨hσ _, Ioo_subset_Icc_self hq.2⟩).1
      exact ((h2.congr fun q hq => hXm q hq.2) q ⟨hq, h⟩).mono_of_mem_nhdsWithin
        (inter_mem_nhdsWithin _ ho)
    · have ho : {q : ℝ × ℝ × ℝ | q.2.1 < η / 2 ∨ 1 - η / 2 < q.2.1} ∈ 𝓝 q := by
        refine ((isOpen_lt continuous_snd.fst continuous_const).union
          (isOpen_lt continuous_const continuous_snd.fst)).mem_nhds ?_
        show q.2.1 < η / 2 ∨ 1 - η / 2 < q.2.1
        by_contra! hc
        exact h ⟨by linarith [hc.1], by linarith [hc.2]⟩
      have h2 := hx.comp hm.contMDiff.contMDiffOn hmD
      refine ((h2.mono inter_subset_left).congr (s := _ ∩ {q : ℝ × ℝ × ℝ | q.2.1 < η / 2 ∨
        1 - η / 2 < q.2.1}) (fun q hq => hXe q (endCut_eq_zero hη (hq.2.imp le_of_lt le_of_lt))) q
        ⟨hq, mem_of_mem_nhds ho⟩).mono_of_mem_nhdsWithin (inter_mem_nhdsWithin _ ho)
  refine ⟨fun u p => (X (u, p), (A (σ u, p.1)).proj.2 + p.2 * (A (σ u, p.1)).vector.2), ?_,
    fun u t ht => ⟨?_, fun hti s => ?_, fun hte s => ?_⟩⟩
  · exact hXs.prodMk (((hh.comp hm.contDiffOn hmD).add (contDiff_snd.snd.contDiffOn.mul
      (hk.comp hm.contDiffOn hmD))).contMDiffOn)
  · have hX0 : X (u, t, 0) = (A (σ u, t)).proj.1 := by
      by_cases h : t ∈ Ioo (η / 4) (1 - η / 4)
      · rw [hXm _ h]
        exact hG0 (σ u, t) ⟨hσ _, Ioo_subset_Icc_self h⟩ _ (by simp)
      · exact if_neg h
    have hd : ∃ L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2),
        HasMFDerivAt 𝓘(ℝ) (𝓡∂ 2) (fun s => X (u, t, s)) 0 L ∧
          L 1 = endCut η t • (A (σ u, t)).vector.1 := by
      by_cases h : t ∈ Ioo (η / 4) (1 - η / 4)
      · have hxt := hxU (σ u, t) ⟨hσ _, Ioo_subset_Icc_self h⟩
        have h1 : HasDerivAt (fun s => G (σ u, t, squash δ s)) ((1 * endCut η t) • g (σ u, t)) 0 :=
          (((hasDerivAt_squash_zero δ).mul_const (endCut η t)).smul_const
            (g (σ u, t))).const_add (j (A (σ u, t)).proj.1)
        have e : G (σ u, t, squash δ 0) = j (A (σ u, t)).proj.1 := by simp [G]
        let P : (Fin N → EuclideanSpace ℝ (Fin 2) × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
          mfderiv 𝓘(ℝ, Fin N → EuclideanSpace ℝ (Fin 2) × ℝ) (𝓡∂ 2) π (j (A (σ u, t)).proj.1)
        have h2 : HasMFDerivAt 𝓘(ℝ, Fin N → EuclideanSpace ℝ (Fin 2) × ℝ) (𝓡∂ 2) π
            (G (σ u, t, squash δ 0)) P := by
          rw [e]
          exact ((hπ.contMDiffAt (hW.mem_nhds (hjW ⟨_, hxt, rfl⟩))).mdifferentiableAt
            (by simp)).hasMFDerivAt
        refine ⟨P.comp ((ContinuousLinearMap.id ℝ ℝ).smulRight ((1 * endCut η t) • g (σ u, t))),
          (HasMFDerivAt.comp (g := π) (0 : ℝ) h2 h1.hasFDerivAt.hasMFDerivAt).congr_of_eventuallyEq
            (Eventually.of_forall fun s => hXm _ h), ?_⟩
        show P ((1 : ℝ) • (1 * endCut η t) • g (σ u, t)) = _
        rw [one_smul, one_mul, map_smul]
        exact congrArg (endCut η t • ·)
          (mfderiv_leftInverse_apply hj hU hW hπ hjW hπj hxt (A (σ u, t)).vector.1)
      · refine ⟨0, (hasMFDerivAt_const (A (σ u, t)).proj.1 (0 : ℝ)).congr_of_eventuallyEq
          (Eventually.of_forall fun s => if_neg h), ?_⟩
        rw [endCut_eq_zero hη, zero_smul]
        · rfl
        · by_contra! hc
          exact h ⟨by linarith [hc.1], by linarith [hc.2]⟩
    obtain ⟨L, hL, hL1⟩ := hd
    refine Bundle.TotalSpace.ext ?_ (heq_of_eq ?_)
    · refine Prod.ext hX0 ?_
      show (A (σ u, t)).proj.2 + 0 * (A (σ u, t)).vector.2 = (A (σ u, t)).proj.2
      rw [zero_mul, add_zero]
    · have hw := bandWidth_of_fst (t := t) (b := fun p => (X (u, p), (A (σ u, p.1)).proj.2 +
        p.2 * (A (σ u, p.1)).vector.2)) (z := (A (σ u, t)).proj.2)
        (k := (A (σ u, t)).vector.2) (fun s => rfl) hL
      rwa [hL1] at hw
  · by_cases h : t ∈ Ioo (η / 4) (1 - η / 4)
    · have := (hGδ _ (abs_squash_le hδ s) (σ u, t) ⟨hσ _, Ioo_subset_Icc_self h⟩).2
      show (𝓡∂ 2).IsInteriorPoint (X (u, t, s))
      rw [hXm _ h]
      exact this
    · show (𝓡∂ 2).IsInteriorPoint (X (u, t, s))
      rw [show X (u, t, s) = _ from if_neg h]
      exact hint _ (hσ u) t hti
  · refine Prod.ext (hXe _ (endCut_eq_zero hη ?_)) rfl
    rcases hte with rfl | rfl
    · exact .inl (half_pos hη).le
    · exact .inr (by linarith)

end Links5
