import Canon.Other.Proofs.Lemmas.Analysis.SmallDisplacement
import Canon.Other.Proofs.Lemmas.Manifold.Link.Motion
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.LocallyConvex.SeparatingDual
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Moving curves in a vector space are carried along by motions with compact support

A smooth family of finitely many disjoint closed curves and proper lines in a finite-dimensional
space, which moves only in a compact set, is the effect of a motion of the space that is the
identity outside any larger compact neighbourhood of this set.
-/

noncomputable section

open Set Filter Function Metric
open scoped Manifold ContDiff Topology

namespace Canon

variable {ι : Type*} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Immersed curves without common or double points, each closed of period `p i` or, for `p i = 0`,
a line, that meet a compact set only at compactly many parameters modulo the periods. -/
structure IsCurveSystem (p : ι → ℝ) (c : ι → ℝ → F) : Prop where
  contDiff : ∀ i, ContDiff ℝ ∞ (c i)
  periodic : ∀ i, Function.Periodic (c i) (p i)
  deriv_ne : ∀ i t, deriv (c i) t ≠ 0
  inj : ∀ i j s t, c i s = c j t → i = j ∧ ∃ k : ℤ, t = s + k * p i
  proper : ∀ i C, IsCompact C → ∃ S, IsCompact S ∧ ∀ s, c i s ∈ C → ∃ k : ℤ, s + k * p i ∈ S

variable [FiniteDimensional ℝ F]

/-- Near a point that the curve does not reach off an open set of parameters, the curve passes
only with a parameter in that set, modulo the period. -/
lemma IsCurveSystem.eventually_mem {p : ι → ℝ} {c : ι → ℝ → F} (h : IsCurveSystem p c) (j : ι)
    {V : Set ℝ} (hV : IsOpen V) {z₀ : F}
    (hz : ∀ s, c j s = z₀ → ∃ k : ℤ, s + k * p j ∈ V) :
    ∀ᶠ z in 𝓝 z₀, ∀ s, c j s = z → ∃ k : ℤ, s + k * p j ∈ V := by
  obtain ⟨S, hS, hSp⟩ := h.proper j (closedBall z₀ 1) (isCompact_closedBall z₀ 1)
  set V' : Set ℝ := ⋃ k : ℤ, (fun s => s + k * p j) ⁻¹' V
  have hV' : IsOpen V' := isOpen_iUnion fun k => hV.preimage (by fun_prop)
  have hc : IsCompact (c j '' (S \ V')) :=
    (hS.diff hV').image (h.contDiff j).continuous
  have hz₀ : z₀ ∈ (c j '' (S \ V'))ᶜ := by
    rintro ⟨s, ⟨-, hs⟩, e⟩
    obtain ⟨k, hk⟩ := hz s e
    exact hs (mem_iUnion.2 ⟨k, hk⟩)
  filter_upwards [hc.isClosed.isOpen_compl.mem_nhds hz₀, closedBall_mem_nhds z₀ one_pos]
    with z hz1 hz2 s hs
  obtain ⟨k, hk⟩ := hSp s (hs ▸ hz2)
  have he : c j (s + k * p j) = z := by
    rw [(h.periodic j).int_mul k s, hs]
  by_contra hno
  refine hz1 ⟨_, ⟨hk, fun hmem => ?_⟩, he⟩
  obtain ⟨l, hl⟩ := mem_iUnion.1 hmem
  exact hno ⟨k + l, by push_cast; rwa [add_mul, ← add_assoc]⟩

variable [Finite ι]

/-- Curves close to a given system are the effect of a motion supported in a compact set around
the points that move. -/
lemma IsCurveSystem.eventually_exists_motion {p : ι → ℝ} {c : ι → ℝ → ℝ → F}
    (hc : ∀ i, ContDiff ℝ ∞ (uncurry (c i))) (hsys : ∀ u, IsCurveSystem p fun i => c i u)
    {K₀ K : Set F} (hK₀ : IsClosed K₀) (hK : IsCompact K) (hsub : K₀ ⊆ interior K)
    (hmove : ∀ i u v t, c i u t ∉ K₀ → c i v t = c i u t) (u₀ : ℝ) :
    ∀ᶠ u in 𝓝 u₀, ∃ T : LinkMotion 𝓘(ℝ, F) F,
      (∀ τ, ∀ x ∉ K, T.toFun τ x = x) ∧ ∀ i t, T.toFun 1 (c i u₀ t) = c i u t := by
  set D : ι → ℝ → ℝ → F := fun i u t => c i u t - c i u₀ t with hD
  have hDs : ∀ i, ContDiff ℝ ∞ (uncurry (D i)) := fun i =>
    (hc i).sub ((hc i).comp (contDiff_const.prodMk contDiff_snd))
  have hDp : ∀ i u t (k : ℤ), D i u (t + k * p i) = D i u t := fun i u t k => by
    simp only [hD, ((hsys u).periodic i).int_mul k t, ((hsys u₀).periodic i).int_mul k t]
  obtain ⟨G, hG⟩ := exists_contMDiffMap_forall_mem_convex_of_local (n := (⊤ : ℕ∞)) 𝓘(ℝ, ℝ × F)
    (t := fun q : ℝ × F => {v : F | (∀ i s, c i u₀ s = q.2 → v = D i q.1 s) ∧ (q.2 ∉ K → v = 0)})
    (fun q v hv w hw a b _ _ hab => ⟨fun i s hs => by
        rw [hv.1 i s hs, hw.1 i s hs, ← add_smul, hab, one_smul], fun hq => by
        rw [hv.2 hq, hw.2 hq, smul_zero, smul_zero, add_zero]⟩)
    (fun ⟨u₁, z₀⟩ => by
      by_cases hon : ∃ i t, c i u₀ t = z₀
      swap
      · push Not at hon
        refine ⟨univ ×ˢ {z | ∀ j s, c j u₀ s = z → False},
          prod_mem_nhds univ_mem ?_, fun _ => 0, contMDiffOn_const,
          fun y hy => ⟨fun i s hs => (hy.2 i s hs).elim, fun _ => rfl⟩⟩
        have := fun j => (hsys u₀).eventually_mem j (V := ∅) isOpen_empty (z₀ := z₀)
          fun s hs => absurd hs (hon j s)
        filter_upwards [eventually_all.2 this] with z hz j s hs
        obtain ⟨k, hk⟩ := hz j s hs
        exact hk
      obtain ⟨i, t, rfl⟩ := hon
      -- the only parameters near the point
      have hnear : ∀ V : Set ℝ, IsOpen V → t ∈ V → ∀ᶠ z in 𝓝 (c i u₀ t), ∀ j s, c j u₀ s = z →
          j = i ∧ ∃ k : ℤ, s + k * p i ∈ V := by
        intro V hV htV
        have : ∀ j, ∀ᶠ z in 𝓝 (c i u₀ t), ∀ s, c j u₀ s = z →
            j = i ∧ ∃ k : ℤ, s + k * p i ∈ V := fun j => by
          rcases eq_or_ne j i with rfl | hji
          · refine ((hsys u₀).eventually_mem j hV (z₀ := c j u₀ t) fun s hs => ?_).mono
              fun z hz s hs => ⟨rfl, hz s hs⟩
            obtain ⟨-, k, hk⟩ := (hsys u₀).inj j j s t hs
            exact ⟨k, hk ▸ htV⟩
          · refine ((hsys u₀).eventually_mem j (V := ∅) isOpen_empty (z₀ := c i u₀ t)
              fun s hs => absurd ((hsys u₀).inj j i s t hs).1 hji).mono fun z hz s hs => ?_
            obtain ⟨k, hk⟩ := hz s hs
            exact hk.elim
        exact eventually_all.2 this
      by_cases hint : c i u₀ t ∈ interior K
      swap
      · set V := c i u₀ ⁻¹' K₀ᶜ
        refine ⟨univ ×ˢ {z | ∀ j s, c j u₀ s = z → j = i ∧ ∃ k : ℤ, s + k * p i ∈ V},
          prod_mem_nhds univ_mem (hnear V
            (hK₀.isOpen_compl.preimage ((hsys u₀).contDiff i).continuous)
            (fun h => hint (hsub h))), fun _ => 0, contMDiffOn_const,
          fun y hy => ⟨fun j s hs => ?_, fun _ => rfl⟩⟩
        obtain ⟨rfl, k, hk⟩ := hy.2 j s hs
        rw [← hDp j y.1 s k]
        exact (sub_eq_zero.2 (hmove j u₀ y.1 _ hk)).symm
      -- a smooth left inverse of the curve near the point
      obtain ⟨ℓ, hℓ⟩ := SeparatingDual.exists_eq_one (R := ℝ) ((hsys u₀).deriv_ne i t)
      set h : ℝ → ℝ := fun s => ℓ (c i u₀ s) with hh
      have hhs : ContDiff ℝ ∞ h := ℓ.contDiff.comp ((hsys u₀).contDiff i)
      have hhd : ∀ s, HasDerivAt h (ℓ (deriv (c i u₀) s)) s := fun s =>
        ℓ.hasFDerivAt.comp_hasDerivAt s
          (((hsys u₀).contDiff i).differentiable (by simp) s).hasDerivAt
      have hd1 : HasFDerivAt h
          ((ContinuousLinearEquiv.refl ℝ ℝ : ℝ ≃L[ℝ] ℝ) : ℝ →L[ℝ] ℝ) t := by
        have := (hhd t).hasFDerivAt
        rw [hℓ] at this
        exact this.congr_fderiv (ContinuousLinearMap.ext fun v => by simp)
      set e := hhs.contDiffAt.toOpenPartialHomeomorph h hd1 (by simp) with he
      have hne : IsOpen {s | ℓ (deriv (c i u₀) s) ≠ 0} := isOpen_ne.preimage
        (ℓ.continuous.comp (((hsys u₀).contDiff i).continuous_deriv (by simp)))
      set V := e.source ∩ {s | ℓ (deriv (c i u₀) s) ≠ 0} with hV
      have htV : t ∈ V := ⟨ContDiffAt.mem_toOpenPartialHomeomorph_source _ hd1 (by simp),
        by simp [hℓ]⟩
      have hVo : IsOpen V := e.open_source.inter hne
      have hVsub : V ⊆ e.source := inter_subset_left
      set W := e '' V with hW
      have hWo : IsOpen W := e.isOpen_image_of_subset_source hVo hVsub
      have hπ : ContDiffOn ℝ ∞ e.symm W := by
        rintro _ ⟨s, hs, rfl⟩
        refine (e.contDiffAt_symm_deriv (f₀' := ℓ (deriv (c i u₀) s)) hs.2 (e.map_source hs.1) ?_
          ?_).contDiffWithinAt
        · rw [e.left_inv hs.1]
          exact hhd s
        · exact hhs.contDiffAt
      refine ⟨univ ×ˢ ({z | ∀ j s, c j u₀ s = z → j = i ∧ ∃ k : ℤ, s + k * p i ∈ V} ∩
        (interior K ∩ ℓ ⁻¹' W)), prod_mem_nhds univ_mem (inter_mem (hnear V hVo htV)
          ((isOpen_interior.inter (hWo.preimage ℓ.continuous)).mem_nhds
            ⟨hint, ⟨t, htV, rfl⟩⟩)),
        fun q => D i q.1 (e.symm (ℓ q.2)), ?_, fun y hy => ⟨fun j s hs => ?_, fun hn =>
          absurd (interior_subset hy.2.2.1) hn⟩⟩
      · refine contMDiffOn_iff_contDiffOn.2 ((hDs i).comp_contDiffOn
          (contDiffOn_fst.prodMk ((hπ.comp (ℓ.contDiff.comp contDiff_snd).contDiffOn ?_))))
        exact fun q hq => hq.2.2.2
      · obtain ⟨rfl, k, hk⟩ := hy.2.1 j s hs
        have : e.symm (ℓ y.2) = s + k * p j := by
          rw [← hs, ← ((hsys u₀).periodic j).int_mul k s]
          exact e.left_inv (hVsub hk)
        show D j y.1 (e.symm (ℓ y.2)) = _
        rw [this, hDp])
  have hGs : ContDiff ℝ ∞ fun q : ℝ × F => G q := G.contMDiff.contDiff
  set Y : ℝ → F → F := fun u z => G (u, z) - G (u₀, z) with hY
  have hYs : ∀ u, ContDiff ℝ ∞ (Y u) := fun u =>
    (hGs.comp (contDiff_const.prodMk contDiff_id)).sub
      (hGs.comp (contDiff_const.prodMk contDiff_id))
  have hYd : ∀ u z, fderiv ℝ (Y u) z =
      (fderiv ℝ (fun q => G q) (u, z)).comp (ContinuousLinearMap.inr ℝ ℝ F) -
        (fderiv ℝ (fun q => G q) (u₀, z)).comp (ContinuousLinearMap.inr ℝ ℝ F) := fun u z => by
    have d : ∀ v, HasFDerivAt (fun z => G (v, z))
        ((fderiv ℝ (fun q => G q) (v, z)).comp (ContinuousLinearMap.inr ℝ ℝ F)) z := fun v =>
      ((hGs.differentiable (by simp) (v, z)).hasFDerivAt).comp z
        ((hasFDerivAt_const v z).prodMk (hasFDerivAt_id z))
    exact ((d u).sub (d u₀)).fderiv
  have hY0 : ∀ u z, z ∉ K → Y u z = 0 := fun u z hz => by
    simp only [hY, (hG (u, z)).2 hz, (hG (u₀, z)).2 hz, sub_zero]
  have hev : ∀ᶠ u in 𝓝 u₀, ∀ z ∈ K, ‖fderiv ℝ (Y u) z‖ < 1 / 2 := by
    simp only [hYd]
    refine hK.eventually_forall_of_forall_eventually fun z _ => ?_
    have hcF : Continuous (fderiv ℝ fun q => G q) := hGs.continuous_fderiv (by simp)
    refine ContinuousAt.eventually_lt (Continuous.continuousAt ?_) continuousAt_const ?_
    · exact (((hcF.comp continuous_id).clm_comp continuous_const).sub
        ((hcF.comp (continuous_const.prodMk continuous_snd)).clm_comp continuous_const)).norm
    · simp
  filter_upwards [hev] with u hu
  obtain ⟨T, U, hT, hU, hUT, hTU, hT0, hT1, hfix⟩ := exists_isotopy_of_small (hYs u) fun z => by
    rw [← NNReal.coe_le_coe, coe_nnnorm]
    push_cast
    by_cases hz : z ∈ K
    · exact (hu z hz).le
    · have h0 : Y u =ᶠ[𝓝 z] fun _ => 0 :=
        Filter.eventually_of_mem (hK.isClosed.isOpen_compl.mem_nhds hz) (hY0 u)
      rw [h0.fderiv_eq, fderiv_fun_const]
      simp
  refine ⟨⟨T, U, ?_, ?_, hUT, hTU, hT0, fun s x hx => absurd hx
    (𝓘(ℝ, F).isInteriorPoint_iff_not_isBoundaryPoint x |>.1
      BoundarylessManifold.isInteriorPoint)⟩, fun τ x hx => hfix τ x (hY0 u x hx), fun i t => ?_⟩
  · rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact hT.contMDiff
  · rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact hU.contMDiff
  · show T 1 _ = _
    rw [hT1]
    simp only [hY, (hG (u, c i u₀ t)).1 i t rfl, (hG (u₀, c i u₀ t)).1 i t rfl]
    simp [hD]

/-- A family of curve systems is carried along by motions supported in a compact set around the
points that move. -/
theorem IsCurveSystem.exists_motion {p : ι → ℝ} {c : ι → ℝ → ℝ → F}
    (hc : ∀ i, ContDiff ℝ ∞ (uncurry (c i))) (hsys : ∀ u, IsCurveSystem p fun i => c i u)
    {K₀ K : Set F} (hK₀ : IsClosed K₀) (hK : IsCompact K) (hsub : K₀ ⊆ interior K)
    (hmove : ∀ i u v t, c i u t ∉ K₀ → c i v t = c i u t) (u v : ℝ) :
    ∃ T : LinkMotion 𝓘(ℝ, F) F,
      (∀ τ, ∀ x ∉ K, T.toFun τ x = x) ∧ ∀ i t, T.toFun 1 (c i u t) = c i v t := by
  refine isPreconnected_univ.induction₂ (fun u v => ∃ T : LinkMotion 𝓘(ℝ, F) F,
    (∀ τ, ∀ x ∉ K, T.toFun τ x = x) ∧ ∀ i t, T.toFun 1 (c i u t) = c i v t)
    (fun w _ => ?_) ?_ ?_ (mem_univ u) (mem_univ v)
  · rw [nhdsWithin_univ]
    exact eventually_exists_motion hc hsys hK₀ hK hsub hmove w
  · rintro x y z - - - ⟨T, hT, hT'⟩ ⟨S, hS, hS'⟩
    refine ⟨T.trans S, fun τ a ha => ?_, fun i t => ?_⟩
    · show S.toFun τ (T.toFun τ a) = a
      rw [hT τ a ha, hS τ a ha]
    · show S.toFun 1 (T.toFun 1 (c i x t)) = _
      rw [hT', hS']
  · rintro x y - - ⟨T, hT, hT'⟩
    refine ⟨T.symm, fun τ a ha => ?_, fun i t => ?_⟩
    · show T.invFun τ a = a
      conv_lhs => rw [← hT τ a ha]
      exact T.left_inv τ a
    · show T.invFun 1 (c i y t) = _
      rw [← hT' i t]
      exact T.left_inv 1 _

end Canon

end
