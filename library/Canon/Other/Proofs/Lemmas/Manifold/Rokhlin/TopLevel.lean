import Canon.Other.Proofs.Lemmas.Manifold.InverseFunction
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.FramePath
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.Interior
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.LevelSpin
import Canon.Other.Proofs.Lemmas.TQFT.Surface.StraightenEnds

/-!
# The levels next to the boundary of a filling

Below the value one, and close to it, the levels of an adapted function on a filling are graphs
over the boundary in the collar. So the boundary manifold is such a level, and a spin structure of
the filling restricts to a spin structure on it exactly if it extends it.

## Main results

* `Canon.IsPositiveFrame.update_of_apply_neg`;
* `Canon.Bordism.exists_topLevel`.
-/

noncomputable section

open Module Set Filter Function Bundle Canon.Manifold
open scoped Manifold ContDiff Topology

namespace Canon

/-- A positive frame of which all vectors but one are killed by a functional stays positive if
that one is replaced by another with a value of the same sign. -/
theorem IsPositiveFrame.update_of_apply_neg {E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι] [DecidableEq ι] {o : Orientation ℝ E ι}
    (hι : Fintype.card ι = finrank ℝ E) {v : ι → E} (hv : IsPositiveFrame o v) {φ : E →ₗ[ℝ] ℝ}
    {j : ι} (hφ : ∀ i, i ≠ j → φ (v i) = 0) (hj : φ (v j) < 0) {w : E} (hw : φ w < 0) :
    IsPositiveFrame o (update v j w) := by
  obtain ⟨f, hf, hfo, hpos⟩ := hv
  refine ⟨f, hf, hfo, ?_⟩
  set u := w - (φ w / φ (v j)) • v j
  have hu : φ u = 0 := by
    simp only [u, map_sub, map_smul, smul_eq_mul]
    field_simp [hj.ne]
    ring
  have hzero : f (update v j u) = 0 := by
    refine f.map_linearDependent _ fun hli => ?_
    have hmem : ∀ i, update v j u i ∈ φ.ker := fun i => by
      rcases eq_or_ne i j with rfl | h
      · rw [update_self]; exact hu
      · rw [update_of_ne h]; exact hφ i h
    have h1 : LinearIndependent ℝ fun i => (⟨_, hmem i⟩ : φ.ker) :=
      LinearIndependent.of_comp φ.ker.subtype hli
    have h2 := h1.fintype_card_le_finrank
    have h3 : finrank ℝ φ.ker < finrank ℝ E :=
      Submodule.finrank_lt fun h => hj.ne (LinearMap.mem_ker.1 (h ▸ Submodule.mem_top))
    omega
  rw [show w = u + (φ w / φ (v j)) • v j by simp [u], f.map_update_add, hzero, f.map_update_smul,
    update_eq_self, zero_add, smul_eq_mul]
  exact mul_pos (div_pos_of_neg_of_neg hw hj) hpos

namespace Bordism

variable {M : ClosedOrientedManifold 3} (W : Bordism M (ClosedOrientedManifold.empty 3))
  {f : W.carrier → ℝ}

/-- The differential of the function read in the collar. -/
theorem differential_comp_inCollar (hf : ContMDiff (collarModel 3) 𝓘(ℝ, ℝ) ∞ f) (p : M.Collar)
    (v : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 1)) :
    differential (collarModel 3) 𝓘(ℝ, ℝ) f (W.inCollar p)
        (differential (collarModel 3) (collarModel 3) W.inCollar p v) =
      differential (collarModel 3) 𝓘(ℝ, ℝ) (f ∘ W.inCollar) p v := by
  show _ = mfderiv _ _ _ _ v
  rw [mfderiv_comp p (hf.mdifferentiableAt (by simp))
    (W.isLocalDiffeomorph_inCollar.contMDiff.mdifferentiableAt (by simp))]
  rfl

/-- The levels close below one are graphs over the boundary in the collar, oriented as levels,
and restricting to one of them is extending from the boundary. -/
theorem exists_topLevel (hf : IsAdaptedMorseFunction (collarModel 3) f ∅ W.inBoundary) :
    ∃ ε > 0, ∀ c ∈ Ioo (1 - ε) 1, ∃ T : M.carrier → ℝ,
      ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ T ∧ (∀ x, 0 < T x) ∧
      W.IsRegularLevel f c (fun x => W.inCollar (x, halfLineMk (T x))) ∧
      ∀ (τ : ManifoldSpinStructure W.orientation 4) (σ : ManifoldSpinStructure M.orientation 3),
        W.RestrictsTo τ f (fun x => W.inCollar (x, halfLineMk (T x))) σ ↔
          W.IsSpinExtension τ σ := by
  have hfs := hf.isMorse.1
  have hC := W.isLocalDiffeomorph_inCollar.contMDiff
  set g : M.Collar → ℝ := f ∘ W.inCollar
  have hg : ContMDiff (collarModel 3) 𝓘(ℝ, ℝ) ∞ g := hfs.comp hC
  have hgd : ∀ p, MDifferentiableAt (collarModel 3) 𝓘(ℝ, ℝ) g p := fun p =>
    hg.mdifferentiableAt (by simp)
  have hg1 : ∀ x : M.carrier, g (x, 0) = 1 := fun x => by
    have : W.inCollar (x, 0) ∈ f ⁻¹' {1} := hf.preimage_one.symm ▸ ⟨x, rfl⟩
    exact this
  have hd0 : ∀ x, collarDeriv g ((x, 0) : M.Collar) < 0 := fun x => by
    set h : M.Collar → ℝ := fun p => 1 - g p
    have hh : ContMDiff (collarModel 3) 𝓘(ℝ, ℝ) ∞ h := contMDiff_const.sub hg
    have hneg : collarDeriv h (x, 0) = -collarDeriv g (x, 0) :=
      collarDeriv_comp₂ (hgd _) (hasFDerivAt_snd.const_sub (1 : ℝ))
    have := collarDeriv_pos hh (fun x => by simp [h, hg1]) (fun p => sub_nonneg.2 (hf.mem_Icc _).2)
      (x := x) fun hc => by
        have h1 : IsCriticalPoint (collarModel 3) g (x, 0) := by
          refine ⟨hgd _, ?_⟩
          rw [show g = (fun y : ℝ => 1 - y) ∘ h by funext p; simp [h],
            mfderiv_comp (g := fun y : ℝ => 1 - y) _ (((contDiff_const (c := (1 : ℝ))).sub
              contDiff_id).contMDiff.mdifferentiableAt (n := ∞) (by simp)) hc.1, hc.2]
          exact ContinuousLinearMap.comp_zero _
        have := hf.criticalValue_mem_Ioo ((isCriticalPoint_comp_isLocalDiffeomorphAt_iff
          (W.isLocalDiffeomorph_inCollar _) (hfs.mdifferentiableAt (by simp))).1 h1)
        exact this.2.ne (hg1 x)
    linarith
  obtain ⟨η, hη, hstrip⟩ := exists_strip_subset
    (isOpen_lt (continuous_collarDeriv hg) continuous_const) hd0
  have hregp : ∀ p : M.Collar, halfLineCoord p.2 ≤ η →
      ¬ IsCriticalPoint (collarModel 3) f (W.inCollar p) := fun p hp hc =>
    LT.lt.ne (show collarDeriv g p < 0 from hstrip p hp) (DFunLike.congr_fun
      ((isCriticalPoint_comp_isLocalDiffeomorphAt_iff (W.isLocalDiffeomorph_inCollar _)
        (hfs.mdifferentiableAt (by simp))).2 hc).2 _)
  -- away from the strip the function stays below one
  set O := W.inCollar '' {p | halfLineCoord p.2 < η}
  have hO : IsOpen O := W.isOpenEmbedding_inCollar.isOpenMap _
    (isOpen_Iio.preimage (continuous_halfLineCoord.comp continuous_snd))
  obtain ⟨ε, hε, hεO⟩ := Metric.isOpen_iff.1
    ((hO.isClosed_compl.isCompact.image hfs.continuous).isClosed.isOpen_compl) 1 (by
      rintro ⟨w, hw, hw1⟩
      obtain ⟨x, rfl⟩ := hf.preimage_one.le hw1
      exact hw ⟨(x, 0), by simpa using hη, rfl⟩)
  have hout : ∀ w, f w ∈ Ioc (1 - ε) 1 → w ∈ O := fun w hw => not_not.1 fun h =>
    hεO (a := f w) (by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hw.1, hw.2]) ⟨w, h, rfl⟩
  refine ⟨ε, hε, fun c hc => ?_⟩
  -- along each line of the collar the function falls from one through `c`
  set k : M.carrier × ℝ → M.Collar := fun q => (q.1, halfLineMk q.2)
  have hkc : Continuous k := continuous_fst.prodMk (continuous_halfLineMk.comp continuous_snd)
  have hline : ∀ x, ∀ r > (0 : ℝ),
      HasDerivAt (fun r => g (k (x, r))) (collarDeriv g (k (x, r))) r := fun x r hr => by
    set A : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) := mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 1) halfLineMk r
    have hA : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡∂ 1) halfLineMk r A :=
      ((isLocalDiffeomorphAt_halfLineMk (n := ∞) hr).mdifferentiableAt (by simp)).hasMFDerivAt
    have hA1 : A 1 = EuclideanSpace.single 0 1 := by
      have h1 := (((EuclideanSpace.proj (0 : Fin 1) :
        EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).hasFDerivAt.hasMFDerivAt).comp (halfLineMk r)
          (𝓡∂ 1).hasMFDerivAt).comp r hA
      have h2 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ => s) r
          ((EuclideanSpace.proj (0 : Fin 1)).comp A) :=
        h1.congr_of_eventuallyEq (eventually_of_mem (Ioi_mem_nhds hr)
          fun s (hs : 0 < s) => (max_eq_left hs.le).symm)
      have h3 := h2.mfderiv
      rw [show (fun s : ℝ => s) = id from rfl, mfderiv_id] at h3
      have h5 : (A 1) 0 = (1 : ℝ) := (DFunLike.congr_fun h3 (1 : ℝ)).symm
      refine PiLp.ext fun i => ?_
      rw [Subsingleton.elim i 0]
      simpa using h5
    let L : ℝ →L[ℝ] ℝ := (differential (collarModel 3) 𝓘(ℝ, ℝ) g (k (x, r))).comp
      ((0 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3)).prod A)
    have h4 : HasFDerivAt (fun r => g (k (x, r))) L r := hasMFDerivAt_iff_hasFDerivAt.1
      (HasMFDerivAt.comp (g := g) (f := fun s => (x, halfLineMk s)) r
        (hgd (x, halfLineMk r)).hasMFDerivAt ((hasMFDerivAt_const x r).prodMk hA))
    refine h4.hasDerivAt.congr_deriv ?_
    show differential (collarModel 3) 𝓘(ℝ, ℝ) g (k (x, r)) ((0 : EuclideanSpace ℝ (Fin 3)), A 1) =
      collarDeriv g (k (x, r))
    rw [hA1]
    rfl
  have hcoord : ∀ x, ∀ r ≥ (0 : ℝ), halfLineCoord (k (x, r)).2 = r := fun x r hr =>
    max_eq_left hr
  have hanti : ∀ x, StrictAntiOn (fun r => g (k (x, r))) (Icc 0 η) := fun x =>
    strictAntiOn_of_deriv_neg (convex_Icc 0 η)
      (hg.continuous.comp (hkc.comp (continuous_const.prodMk continuous_id))).continuousOn
      fun r hr => by
        rw [interior_Icc] at hr
        rw [(hline x r hr.1).deriv]
        exact hstrip _ ((hcoord x r hr.1.le).trans_le hr.2.le)
  have hroot : ∀ x, ∃ r ∈ Ioo 0 η, g (k (x, r)) = c := fun x => by
    have h0 : g (k (x, 0)) = 1 := by
      show g (x, halfLineMk 0) = 1
      rw [halfLineMk_of_nonpos le_rfl, hg1]
    have hlow : g (k (x, η)) < c := by
      by_contra hle
      obtain ⟨p, hp, he⟩ := hout (W.inCollar (k (x, η)))
        ⟨hc.1.trans_le (not_lt.1 hle), (hf.mem_Icc _).2⟩
      rw [W.isOpenEmbedding_inCollar.injective he] at hp
      have : halfLineCoord (k (x, η)).2 < η := hp
      rw [hcoord x η hη.le] at this
      exact lt_irrefl _ this
    obtain ⟨r, hr, hre⟩ := intermediate_value_Ioo' hη.le
      (hg.continuous.comp (hkc.comp (continuous_const.prodMk continuous_id))).continuousOn
      (show c ∈ Ioo (g (k (x, η))) (g (k (x, 0))) from ⟨hlow, h0 ▸ hc.2⟩)
    exact ⟨r, hr, hre⟩
  choose T hT hTc using hroot
  -- the implicit function is smooth
  set U : Set (M.carrier × ℝ) := univ ×ˢ Ioo 0 η
  have hU : IsOpen U := isOpen_univ.prod isOpen_Ioo
  set G : M.carrier × ℝ → M.carrier × ℝ := fun q => (q.1, g (k q))
  have hG : ContMDiffOn ((𝓡 3).prod 𝓘(ℝ, ℝ)) ((𝓡 3).prod 𝓘(ℝ, ℝ)) ∞ G U :=
    contMDiffOn_fst.prodMk (hg.comp_contMDiffOn (contMDiffOn_fst.prodMk
      (contMDiffOn_halfLineMk.comp contMDiffOn_snd fun q hq => hq.2.1.le)))
  have hGinj : InjOn G U := fun q hq q' hq' e => by
    have e1 : q.1 = q'.1 := (Prod.ext_iff.1 e).1
    have e2 : g (k q) = g (k q') := (Prod.ext_iff.1 e).2
    refine Prod.ext e1 ((hanti q.1).injOn (Ioo_subset_Icc_self hq.2) (Ioo_subset_Icc_self hq'.2) ?_)
    show g (k (q.1, q.2)) = g (k (q.1, q'.2))
    rw [e2, e1]
  have hGb : ∀ q ∈ U, Bijective (mfderiv ((𝓡 3).prod 𝓘(ℝ, ℝ)) ((𝓡 3).prod 𝓘(ℝ, ℝ)) G q) := by
    intro q hq
    let D : EuclideanSpace ℝ (Fin 3) × ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) × ℝ :=
      (differential ((𝓡 3).prod 𝓘(ℝ, ℝ)) ((𝓡 3).prod 𝓘(ℝ, ℝ)) G q).toLinearMap
    have hD := hG.contMDiffAt (hU.mem_nhds hq)
    have hinj : ∀ v, D v = 0 → v = 0 := fun v hv => by
      have hfst : (D v).1 = v.1 := by
        have h1 := (hasMFDerivAt_fst (I := 𝓡 3) (I' := 𝓘(ℝ, ℝ)) (G q)).comp q
          (hD.mdifferentiableAt (by simp)).hasMFDerivAt
        exact DFunLike.congr_fun
          (h1.mfderiv.symm.trans (hasMFDerivAt_fst (I := 𝓡 3) (I' := 𝓘(ℝ, ℝ)) q).mfderiv) v
      have hv1 : v.1 = 0 := by rw [← hfst, hv]; rfl
      have hsnd : (D (0, v.2)).2 = v.2 * collarDeriv g (k q) := by
        have h1 := ((hasMFDerivAt_snd (I := 𝓡 3) (I' := 𝓘(ℝ, ℝ)) (G q)).comp q
          (hD.mdifferentiableAt (by simp)).hasMFDerivAt).comp q.2
            ((hasMFDerivAt_const q.1 q.2).prodMk (hasMFDerivAt_id q.2))
        let L : ℝ →L[ℝ] ℝ := (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 3)) ℝ).comp
          ((differential ((𝓡 3).prod 𝓘(ℝ, ℝ)) ((𝓡 3).prod 𝓘(ℝ, ℝ)) G q).comp
            ((0 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3)).prod (ContinuousLinearMap.id ℝ ℝ)))
        have h4 : HasFDerivAt (fun r => g (k (q.1, r))) L q.2 :=
          hasMFDerivAt_iff_hasFDerivAt.1 h1
        have h2 := h4.hasDerivAt.unique (hline q.1 q.2 hq.2.1)
        have h3 : D ((0 : EuclideanSpace ℝ (Fin 3)), v.2) =
            v.2 • D ((0 : EuclideanSpace ℝ (Fin 3)), (1 : ℝ)) := by
          rw [← map_smul]; simp
        rw [h3, Prod.smul_snd, smul_eq_mul]
        exact congrArg (v.2 * ·) h2
      rw [show v = (0, v.2) from Prod.ext hv1 rfl] at hv
      rw [hv] at hsnd
      have := (mul_eq_zero.1 hsnd.symm).resolve_right
        (hstrip (k q) ((hcoord q.1 q.2 hq.2.1.le).trans_le hq.2.2.le)).ne
      exact Prod.ext hv1 this
    have hi : Injective D := (injective_iff_map_eq_zero D).2 hinj
    exact ⟨hi, (LinearMap.injective_iff_surjective (f := D)).1 hi⟩
  have hTs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ T := fun x => by
    have : Nonempty (M.carrier × ℝ) := ⟨(x, 0)⟩
    have hGT : ∀ y, G (y, T y) = (y, c) := fun y => Prod.ext rfl (hTc y)
    have h1 := (map_nhds_and_contMDiffAt_invFunOn hU hG hGinj
      (show (x, T x) ∈ U from ⟨mem_univ _, hT x⟩) (hGb _ ⟨mem_univ _, hT x⟩)).2
    rw [hGT] at h1
    refine (contMDiffAt_snd.comp x (h1.comp x
      (contMDiffAt_id.prodMk contMDiffAt_const))).congr_of_eventuallyEq (.of_forall fun y => ?_)
    show T y = (invFunOn G U (y, c)).2
    rw [← hGT y, hGinj.leftInvOn_invFunOn ⟨mem_univ _, hT y⟩]
  -- the family of graphs from the boundary to the level
  set Ψ : M.Collar → M.Collar := fun p => (p.1, halfLineMk (halfLineCoord p.2 * T p.1))
  have hΨ : ContMDiff (collarModel 3) (collarModel 3) ∞ Ψ :=
    contMDiff_fst.prodMk (contMDiffOn_halfLineMk.comp_contMDiff
      ((contDiff_fst.mul contDiff_snd : ContDiff ℝ ∞ fun z : ℝ × ℝ => z.1 * z.2).contMDiff.comp
        ((contMDiff_halfLineCoord.comp contMDiff_snd).prodMk_space (hTs.comp contMDiff_fst)))
      fun p => mul_nonneg (halfLineCoord_nonneg _) (hT p.1).1.le)
  set κ : ℝ → M.carrier → M.Collar := fun u x => Ψ (x, halfLineMk u)
  have hκ : ∀ u, ContMDiff (𝓡 3) (collarModel 3) ∞ (κ u) := fun u =>
    hΨ.comp (contMDiff_id.prodMk contMDiff_const)
  set j : ℝ → M.carrier → W.carrier := fun u => W.inCollar ∘ κ u
  have hκ0 : ∀ x, κ 0 x = (x, 0) := fun x => by
    simp [κ, Ψ, halfLineMk_of_nonpos le_rfl]
  have hκ1 : ∀ x, κ 1 x = (x, halfLineMk (T x)) := fun x => by
    simp [κ, Ψ]
  have hκη : ∀ u ∈ Icc (0 : ℝ) 1, ∀ x, halfLineCoord (κ u x).2 ≤ η := fun u hu x => by
    show max (max u 0 * T x) 0 ≤ η
    rw [max_eq_left hu.1]
    exact max_le ((mul_le_of_le_one_left (hT x).1.le hu.2).trans (hT x).2.le) hη.le
  have hj1 : j 1 = fun x => W.inCollar (x, halfLineMk (T x)) := funext fun x =>
    congrArg W.inCollar (hκ1 x)
  have hdj : ∀ u x v, differential (𝓡 3) (collarModel 3) (j u) x v =
      differential (collarModel 3) (collarModel 3) W.inCollar (κ u x)
        (differential (𝓡 3) (collarModel 3) (κ u) x v) := fun u x v => by
    show mfderiv _ _ _ _ _ = _
    rw [mfderiv_comp x (hC.mdifferentiableAt (by simp)) ((hκ u).mdifferentiableAt (by simp))]
    rfl
  have hfst : ∀ u x (v : EuclideanSpace ℝ (Fin 3)),
      (differential (𝓡 3) (collarModel 3) (κ u) x v).1 = v := fun u x v => by
    have h1 := (hasMFDerivAt_fst (I := 𝓡 3) (I' := 𝓡∂ 1) (κ u x)).comp x
      ((hκ u).mdifferentiableAt (x := x) (by simp)).hasMFDerivAt
    exact DFunLike.congr_fun (h1.mfderiv.symm.trans (hasMFDerivAt_id x).mfderiv) v
  -- the completed frames
  set d : ℝ → M.carrier → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 1) := fun u x =>
    differential (collarModel 3) (collarModel 3) W.inCollar (κ u x) (0, halfLineUnit)
  have hdneg : ∀ u ∈ Icc (0 : ℝ) 1, ∀ x,
      differential (collarModel 3) 𝓘(ℝ, ℝ) f (j u x) (d u x) < 0 := fun u hu x =>
    (W.differential_comp_inCollar hfs (κ u x) _).trans_lt (hstrip _ (hκη u hu x))
  have hjc : Continuous fun q : ℝ × TangentBundle (𝓡 3) M.carrier =>
      tangentMap (𝓡 3) (collarModel 3) (j q.1) q.2 := by
    have hs : Continuous fun u : ℝ =>
        (⟨halfLineMk u, 0⟩ : TangentBundle (𝓡∂ 1) (EuclideanHalfSpace 1)) :=
      (Bundle.contMDiff_zeroSection ℝ (TangentSpace (𝓡∂ 1) : EuclideanHalfSpace 1 → Type _)
        (n := 0) (IB := 𝓡∂ 1)).continuous.comp continuous_halfLineMk
    refine (((hC.comp hΨ).continuous_tangentMap (by simp)).comp
      ((contMDiff_equivTangentBundleProd_symm (n := 0) (I := 𝓡 3) (M := M.carrier)
        (I' := 𝓡∂ 1) (M' := EuclideanHalfSpace 1)).continuous.comp
          (continuous_snd.prodMk (hs.comp continuous_fst)))).congr fun q => ?_
    refine TotalSpace.ext rfl (heq_of_eq ?_)
    show mfderiv (collarModel 3) (collarModel 3) (W.inCollar ∘ Ψ) (q.2.proj, halfLineMk q.1)
        ((show EuclideanSpace ℝ (Fin 3) from q.2.2), (0 : EuclideanSpace ℝ (Fin 1))) =
      mfderiv (𝓡 3) (collarModel 3) ((W.inCollar ∘ Ψ) ∘ fun x => (x, halfLineMk q.1))
        q.2.proj q.2.2
    erw [mfderiv_comp q.2.proj ((hC.comp hΨ).mdifferentiableAt (by simp))
      (mdifferentiableAt_id.prodMk mdifferentiableAt_const), mfderiv_prod_left]
    rfl
  have hdc : Continuous fun q : ℝ × M.carrier =>
      (⟨j q.1 q.2, d q.1 q.2⟩ : TangentBundle (collarModel 3) W.carrier) := by
    have hz : Continuous (Bundle.zeroSection (EuclideanSpace ℝ (Fin 3))
        (TangentSpace (𝓡 3) : M.carrier → Type _)) :=
      (Bundle.contMDiff_zeroSection ℝ (TangentSpace (𝓡 3) : M.carrier → Type _) (IB := 𝓡 3)
        (n := 0)).continuous
    have he : Continuous fun s : EuclideanHalfSpace 1 =>
        (⟨s, halfLineUnit⟩ : TangentBundle (𝓡∂ 1) (EuclideanHalfSpace 1)) :=
      (tangentBundleModelSpaceHomeomorph (𝓡∂ 1)).symm.continuous.comp
        (f := fun s => ((s, halfLineUnit) : ModelProd (EuclideanHalfSpace 1) _))
        (continuous_id.prodMk continuous_const)
    have hκc : Continuous fun q : ℝ × M.carrier => κ q.1 q.2 :=
      hΨ.continuous.comp (continuous_snd.prodMk (continuous_halfLineMk.comp continuous_fst))
    exact (hC.continuous_tangentMap (by simp)).comp
      ((contMDiff_equivTangentBundleProd_symm (n := 0) (I := 𝓡 3) (M := M.carrier)
        (I' := 𝓡∂ 1) (M' := EuclideanHalfSpace 1)).continuous.comp
          (((hz.comp continuous_fst).prodMk (he.comp continuous_snd)).comp hκc))
  have h44 : finrank ℝ (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 1)) = 4 := by simp
  have hpos : ∀ (u : unitInterval) {e : Fin 3 → TangentBundle (𝓡 3) M.carrier} {x : M.carrier},
      (∀ i, (e i).proj = x) → IsPositiveTangentFrame M.orientation e →
      IsPositiveTangentFrame W.orientation (Fin.snoc
        (fun i => tangentMap (𝓡 3) (collarModel 3) (j u) (e i)) ⟨j u x, d u x⟩) := by
    intro u e x hx he
    let v : Fin 3 → EuclideanSpace ℝ (Fin 3) := fun i => (e i).2
    have hv : LinearIndependent ℝ v := by
      obtain ⟨y, h3, hy, f', hf', -, hpos⟩ := he
      have := fun hd => hpos.ne' (f'.map_linearDependent _ hd)
      exact (linearIndependent_equiv (finCongr h3)).1 (not_not.1 this)
    set w : unitInterval → Fin 4 → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 1) := fun s =>
      Fin.snoc (fun i => differential (𝓡 3) (collarModel 3) (j s) x (v i)) (d s x)
    have heq : ∀ s : unitInterval, (Fin.snoc (fun i => tangentMap (𝓡 3) (collarModel 3) (j s) (e i))
        ⟨j s x, d s x⟩ : Fin 4 → TangentBundle (collarModel 3) W.carrier) =
        fun i => ⟨j s x, w s i⟩ := fun s => funext fun i => by
      induction i using Fin.lastCases with
      | last => simp only [w, Fin.snoc_last]
      | cast a =>
        rw [Fin.snoc_castSucc]
        refine TotalSpace.ext (congrArg (j s) (hx a)) (heq_of_eq ?_)
        simp only [w, Fin.snoc_castSucc]
        show mfderiv _ _ (j s) (e a).proj (e a).2 = _
        rw [hx a]
        rfl
    have hcont : ∀ i, Continuous fun s : unitInterval =>
        (⟨j s x, w s i⟩ : TangentBundle (collarModel 3) W.carrier) := fun i => by
      refine (Fin.lastCases ?_ (fun a => ?_) i : Continuous fun s : unitInterval =>
        (Fin.snoc (fun i => tangentMap (𝓡 3) (collarModel 3) (j s) (e i)) ⟨j s x, d s x⟩ :
          Fin 4 → TangentBundle (collarModel 3) W.carrier) i).congr fun s => congrFun (heq s) i
      · simp only [Fin.snoc_last]
        exact hdc.comp (continuous_subtype_val.prodMk continuous_const)
      · simp only [Fin.snoc_castSucc]
        exact hjc.comp (continuous_subtype_val.prodMk continuous_const)
    have hli : ∀ s : unitInterval, LinearIndependent ℝ (w s) := fun s => by
      have hb := bijective_differential (W.isLocalDiffeomorph_inCollar (κ s x)) (by simp)
      let D : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 1) →ₗ[ℝ]
          EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 1) :=
        (differential (collarModel 3) (collarModel 3) W.inCollar (κ s x)).toLinearMap
      have hw : w s = D ∘ Fin.snoc (fun i => differential (𝓡 3) (collarModel 3) (κ s) x (v i))
          (0, halfLineUnit) := funext fun i => by
        induction i using Fin.lastCases with
        | last => simp only [w, D, d, comp_apply, Fin.snoc_last]; rfl
        | cast a => simp [w, D]; exact hdj _ _ _
      rw [hw]
      refine LinearIndependent.map' ?_ D (LinearMap.ker_eq_bot.2 hb.1)
      refine linearIndependent_finSnoc.2 ⟨?_, fun hmem => ?_⟩
      · refine LinearIndependent.of_comp
          (LinearMap.fst ℝ (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 1))) ?_
        rw [show (LinearMap.fst ℝ (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 1)) ∘
          fun i => differential (𝓡 3) (collarModel 3) (κ s) x (v i)) = v from
            funext fun i => hfst _ _ _]
        exact hv
      · obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hmem
        have h1 : ∑ i, a i • v i = 0 := by
          have := congrArg Prod.fst ha
          simpa [Prod.fst_sum, hfst] using this
        have h2 : ∀ i, a i = 0 := Fintype.linearIndependent_iff.1 hv a h1
        simp only [h2, zero_smul, Finset.sum_const_zero, halfLineUnit] at ha
        exact zero_ne_one (α := ℝ) (by simpa using congrArg (fun z => z.2 0) ha)
    have h0 : IsPositiveTangentFrame W.orientation fun i =>
        (⟨j (0 : unitInterval) x, w 0 i⟩ : TangentBundle (collarModel 3) W.carrier) := by
      rw [← heq]
      convert W.isPositiveTangentFrame_boundaryTuple he using 1
      refine funext fun i => ?_
      have hj0 : j (0 : unitInterval) = fun x => W.inCollar (x, 0) := funext fun x =>
        congrArg W.inCollar (hκ0 x)
      induction i using Fin.lastCases with
      | last =>
        rw [Fin.snoc_last, boundaryTuple, Fin.snoc_last]
        refine TotalSpace.ext (by rw [hj0, collarTangent_proj, hx 0]) (heq_of_eq ?_)
        rw [collarTangent_snd W (x := x) (by simp [hx]), one_smul]
        show differential (collarModel 3) (collarModel 3) W.inCollar (κ 0 x) _ = _
        rw [hκ0]
        rfl
      | cast a =>
        rw [Fin.snoc_castSucc, boundaryTuple, Fin.snoc_castSucc, hj0, tangentMap_inCollar_zero]
    rw [heq]
    exact IsPositiveTangentFrame.of_path h44 hcont hli h0 u
  refine ⟨T, hTs, fun x => (hT x).1, ?_, fun τ σ => ?_⟩
  · rw [← hj1]
    have hd1 : ∀ x, f (j 1 x) = c := fun x => (congrArg g (hκ1 x)).trans (hTc x)
    refine ⟨fun x hx => isInteriorPoint_of_lt_one hf (hx.trans_lt hc.2), fun x hx => ?_,
      hC.comp (hκ 1), ?_, ?_, fun x v w h => ?_, fun x e w hx he hw hneg => ?_⟩
    · obtain ⟨p, hp, rfl⟩ := hout x ⟨hx.symm ▸ hc.1, (hf.mem_Icc x).2⟩
      exact hregp p (le_of_lt hp)
    · refine ((hC.comp (hκ 1)).continuous.isClosedEmbedding fun x y h => ?_).isEmbedding
      exact congrArg Prod.fst (W.isOpenEmbedding_inCollar.injective h)
    · refine Subset.antisymm (range_subset_iff.2 hd1) fun w hw => ?_
      obtain ⟨⟨x, s⟩, hs, rfl⟩ := hout w ⟨hw.symm ▸ hc.1, (hf.mem_Icc w).2⟩
      refine ⟨x, congrArg W.inCollar ((hκ1 x).trans (Prod.ext rfl ?_))⟩
      show halfLineMk (T x) = s
      rw [← (hanti x).injOn ⟨halfLineCoord_nonneg s, le_of_lt hs⟩ (Ioo_subset_Icc_self (hT x))
        (show g (k (x, halfLineCoord s)) = g (k (x, T x)) by
          rw [hTc]
          show g (x, halfLineMk (halfLineCoord s)) = c
          rw [halfLineMk_coord]
          exact hw), halfLineMk_coord]
    · rw [hdj, hdj] at h
      have := (bijective_differential (W.isLocalDiffeomorph_inCollar _) (by simp)).1 h
      exact (hfst 1 x v).symm.trans ((congrArg Prod.fst this).trans (hfst 1 x w))
    obtain ⟨y, h4, hy, hp⟩ := hpos 1 hx he
    obtain rfl : j 1 x = y :=
      (congrArg TotalSpace.proj (Fin.snoc_last ..)).symm.trans (hy (Fin.last 3))
    refine ⟨j 1 x, h4, fun i => ?_, ?_⟩
    · induction i using Fin.lastCases with
      | last => rw [Fin.snoc_last]; exact hw
      | cast a => rw [Fin.snoc_castSucc]; exact congrArg (j 1) (hx a)
    let φ : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] ℝ :=
      (differential (collarModel 3) 𝓘(ℝ, ℝ) f (j 1 x)).toLinearMap
    set k₀ := Fin.cast h4.symm (Fin.last 3)
    have hne : ∀ i, i ≠ k₀ → ∃ a : Fin 3, Fin.cast h4 i = a.castSucc := fun i hi => by
      obtain ⟨a, ha⟩ := Fin.exists_castSucc_eq.2 (fun e : Fin.cast h4 i = Fin.last 3 => hi (by
        simp [k₀, ← e]))
      exact ⟨a, ha.symm⟩
    have hlevel : ∀ v, φ (differential (𝓡 3) (collarModel 3) (j 1) x v) = 0 := fun v => by
      have h1 : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (f ∘ j 1) x = 0 := by
        rw [show f ∘ j 1 = fun _ => c from funext hd1, mfderiv_const]
      rw [mfderiv_comp x (hfs.mdifferentiableAt (by simp))
        ((hC.comp (hκ 1)).mdifferentiableAt (by simp))] at h1
      exact DFunLike.congr_fun h1 v
    refine (iff_of_eq (congrArg _ (funext fun i => ?_))).2
      (hp.update_of_apply_neg (φ := φ) (j := k₀) (w := w.2) (Fintype.card_fin _) (fun i hi => ?_)
        ?_ ?_)
    · symm
      rcases eq_or_ne i k₀ with rfl | hi
      · refine (update_self _ _ _).trans ?_
        simp only [k₀, Fin.cast_cast, Fin.cast_eq_self]
        erw [Fin.snoc_last]
      · refine (update_of_ne hi _ _).trans ?_
        obtain ⟨a, ha⟩ := hne i hi
        rw [ha]
        erw [Fin.snoc_castSucc, Fin.snoc_castSucc]
        rfl
    · obtain ⟨a, ha⟩ := hne i hi
      rw [ha]
      erw [Fin.snoc_castSucc]
      show φ (mfderiv _ _ (j 1) (e a).proj (e a).2) = 0
      rw [hx a]
      exact hlevel _
    · simp only [k₀, Fin.cast_cast, Fin.cast_eq_self]
      erw [Fin.snoc_last]
      exact hdneg 1 ⟨zero_le_one, le_rfl⟩ x
    · rw [hw] at hneg
      exact hneg
  · let F : C(unitInterval × PositiveFrames M.orientation 3, PositiveFrames W.orientation 4) :=
      ⟨fun q => ⟨_, hpos q.1 (x := PositiveFrames.foot M.orientation 3 q.2) (fun i => by
          obtain ⟨y, -, hy, -⟩ := q.2.2
          exact (hy i).trans (hy 0).symm) q.2.2⟩,
        Continuous.subtype_mk (continuous_pi fun i => Fin.lastCases (by
          simp only [Fin.snoc_last]
          exact hdc.comp ((continuous_subtype_val.comp continuous_fst).prodMk
            ((PositiveFrames.foot _ 3).continuous.comp continuous_snd))) (fun a => by
          simp only [Fin.snoc_castSucc]
          exact hjc.comp ((continuous_subtype_val.comp continuous_fst).prodMk
            ((continuous_apply a).comp (continuous_subtype_val.comp continuous_snd)))) i) _⟩
    have hFc : ∀ (u : unitInterval) (e : PositiveFrames M.orientation 3) (i : Fin 3),
        (F (u, e)).1 i.castSucc = tangentMap (𝓡 3) (collarModel 3) (j u) (e.1 i) := fun u e i => by
      show Fin.snoc (α := fun _ : Fin 4 => TangentBundle (collarModel 3) W.carrier)
        (fun i => tangentMap (𝓡 3) (collarModel 3) (j u) (e.1 i)) _ i.castSucc = _
      simp
    have hFd : ∀ (u : unitInterval) (e : PositiveFrames M.orientation 3),
        differential (collarModel 3) 𝓘(ℝ, ℝ) f ((F (u, e)).1 (Fin.last 3)).proj
          ((F (u, e)).1 (Fin.last 3)).2 < 0 := fun u e => by
      show differential (collarModel 3) 𝓘(ℝ, ℝ) f
        (Fin.snoc (α := fun _ : Fin 4 => TangentBundle (collarModel 3) W.carrier)
          (fun i => tangentMap (𝓡 3) (collarModel 3) (j u) (e.1 i))
          ⟨_, d u (PositiveFrames.foot M.orientation 3 e)⟩ (Fin.last 3)).proj _ < 0
      erw [Fin.snoc_last]
      exact hdneg u u.2 _
    have h0 := restrictsTo_iff_of_frameFamily (τ := τ) (s := σ) F (hFc 0) (hFd 0) (hFc 1) (hFd 1)
    rw [show j ((0 : unitInterval) : ℝ) = fun x => W.inCollar (x, 0) from funext fun x =>
      congrArg W.inCollar (hκ0 x), show j ((1 : unitInterval) : ℝ) = _ from hj1] at h0
    rw [← h0, restrictsTo_inCollar_iff fun x => ?_]
    rw [collarTangent_snd W (x := x) rfl, one_smul]
    exact (W.differential_comp_inCollar hfs (x, 0) _).trans_lt (hd0 x)

end Bordism

end Canon

end
