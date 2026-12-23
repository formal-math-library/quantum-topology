import Canon.Other.Proofs.Lemmas.Analysis.MonotoneExtension
import Canon.Other.Proofs.Lemmas.Manifold.RibbonGraph.Carried
import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.PictureParameter
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Carrying a ribbon graph by its cores

When each of two ribbon graphs has its cores among those of the other, ends of arcs lie at ends of
arcs. So a diffeomorphism that takes cores to cores carries the one graph to the other as soon as
it takes coupons to coupons and the pushed framing is deformed to the given one point by point.

## Main results

* `Canon.EmbeddedRibbonGraph.CoresLie.exists_end`;
* `Canon.EmbeddedRibbonGraph.IsCarriedBy.of_cores`.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon.EmbeddedRibbonGraph

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

omit [FiniteDimensional ℝ E] in
/-- An end of an arc on a strand of a graph whose cores lie in those of the arc's graph is an end
of an arc of that graph. -/
theorem CoresLie.exists_end {T T' : EmbeddedRibbonGraph κ Coupon I M} (h' : CoresLie T' T)
    {i : Fin T.numEdges} {b : Fin 2} {e : T'.Strand} {t : ℝ}
    (ht : t ∈ T'.domain e) (hc : T'.curve e t = T.curve (Sum.inr i) ((b : ℕ) : ℝ)) :
    ∃ j, e = Sum.inr j ∧ (t = 0 ∨ t = 1) := by
  have hb : ((b : ℕ) : ℝ) ∈ Icc (0 : ℝ) 1 := arcEnd_mem_Icc b
  by_contra hcon
  have hnhds : T'.domain e ∈ 𝓝 t := by
    rcases e with k | j
    · exact univ_mem
    · exact Icc_mem_nhds
        (lt_of_le_of_ne ht.1 fun h0 ↦ hcon ⟨j, rfl, Or.inl h0.symm⟩)
        (lt_of_le_of_ne ht.2 fun h1 ↦ hcon ⟨j, rfl, Or.inr h1⟩)
  obtain ⟨L, N, hN, hbN, hLs, hLc, honly⟩ := T.exists_localParameter (Sum.inr i) hb
  have hct : ContinuousAt (T'.curve e) t :=
    ((T'.contMDiffOn_curve e).continuousOn t ht).continuousAt hnhds
  have hrange : ∀ᶠ u in 𝓝 t, L (T'.curve e u) ∈ Icc (0 : ℝ) 1 := by
    filter_upwards [hnhds, hct.preimage_mem_nhds (hN.mem_nhds (hc ▸ hbN))] with u hu huN
    obtain ⟨e₁, t₁, ht₁, hc₁, -⟩ := h' e u hu
    have := (honly e₁ t₁ ht₁ (hc₁ ▸ huN)).2.1
    rwa [hc₁] at this
  have hLb : L (T'.curve e t) = ((b : ℕ) : ℝ) := by
    rw [hc]
    exact hLc.self_of_nhdsWithin hb
  have hext : IsLocalExtr (fun u ↦ L (T'.curve e u)) t := by
    fin_cases b
    · refine Or.inl ?_
      filter_upwards [hrange] with u hu
      rw [hLb]
      simpa using hu.1
    · refine Or.inr ?_
      filter_upwards [hrange] with u hu
      rw [hLb]
      simpa using hu.2
  obtain ⟨r, hr, hv⟩ := exists_velocity_eq_smul h' (e := e) (e' := Sum.inr i) ht hb hc.symm
  have hLd : MDifferentiableAt I 𝓘(ℝ) L (T'.curve e t) := by
    rw [hc]
    exact (hLs.contMDiffAt (hN.mem_nhds hbN)).mdifferentiableAt (by simp)
  have hγ : MDifferentiableAt 𝓘(ℝ) I (T'.curve e) t :=
    ((T'.contMDiffOn_curve e).contMDiffAt hnhds).mdifferentiableAt (by simp)
  have hd0 : (mfderiv 𝓘(ℝ) 𝓘(ℝ) (L ∘ T'.curve e) t (1 : ℝ) : ℝ) = 0 := by
    rw [mfderiv_eq_fderiv]
    exact hext.deriv_eq_zero
  set D : E →L[ℝ] ℝ := mfderiv I 𝓘(ℝ) L (T'.curve e t)
  have hv' : (T'.velocity e t : E) = mfderiv 𝓘(ℝ) I (T'.curve e) t (1 : ℝ) := by
    rw [velocity, mfderivWithin_of_mem_nhds hnhds]
  have h0 : D (T'.velocity e t) = 0 := by
    rw [hv']
    exact (DFunLike.congr_fun (mfderiv_comp t hLd hγ) (1 : ℝ)).symm.trans hd0
  have h1 : D (T.velocity (Sum.inr i) ((b : ℕ) : ℝ)) = 1 := by
    have hu : UniqueMDiffWithinAt 𝓘(ℝ) (T.domain (Sum.inr i)) ((b : ℕ) : ℝ) :=
      (uniqueDiffOn_Icc zero_lt_one _ hb).uniqueMDiffWithinAt
    have hLd' : MDifferentiableAt I 𝓘(ℝ) L (T.curve (Sum.inr i) ((b : ℕ) : ℝ)) := hc ▸ hLd
    have e₁ := mfderiv_comp_mfderivWithin ((b : ℕ) : ℝ) hLd'
      (((T.contMDiffOn_curve (Sum.inr i)) _ hb).mdifferentiableWithinAt (by simp)) hu
    have hev : L ∘ T.curve (Sum.inr i) =ᶠ[𝓝[T.domain (Sum.inr i)] ((b : ℕ) : ℝ)]
        id := hLc
    rw [hev.mfderivWithin_eq (hev.self_of_nhdsWithin hb), mfderivWithin_id hu] at e₁
    show (mfderiv I 𝓘(ℝ) L (T'.curve e t) : E →L[ℝ] ℝ) _ = 1
    rw [hc]
    exact (DFunLike.congr_fun e₁ (1 : ℝ)).symm
  rw [hv, map_smul, h1, smul_eq_mul, mul_one] at h0
  exact hr.ne' h0

omit [FiniteDimensional ℝ E] in
/-- An end of an arc at an end of an arc of a graph containing its core is the same end. -/
theorem CoresLie.end_eq {T T' : EmbeddedRibbonGraph κ Coupon I M} (h' : CoresLie T' T)
    {i : Fin T.numEdges} {b : Fin 2} {j : Fin T'.numEdges} {b' : Fin 2}
    (hc : T'.curve (Sum.inr j) ((b' : ℕ) : ℝ) = T.curve (Sum.inr i) ((b : ℕ) : ℝ)) : b' = b := by
  have hb : ((b : ℕ) : ℝ) ∈ Icc (0 : ℝ) 1 := arcEnd_mem_Icc b
  have hb' : ((b' : ℕ) : ℝ) ∈ Icc (0 : ℝ) 1 := arcEnd_mem_Icc b'
  obtain ⟨L, N, hN, hbN, hLs, hLc, honly⟩ := T.exists_localParameter (Sum.inr i) hb
  obtain ⟨r, hr, hv⟩ :=
    exists_velocity_eq_smul h' (e := Sum.inr j) (e' := Sum.inr i) hb' hb hc.symm
  set h : ℝ → ℝ := fun u ↦ L (T'.curve (Sum.inr j) u)
  have hu : UniqueMDiffWithinAt 𝓘(ℝ) (Icc (0 : ℝ) 1) ((b' : ℕ) : ℝ) :=
    (uniqueDiffOn_Icc zero_lt_one _ hb').uniqueMDiffWithinAt
  have hu₀ : UniqueMDiffWithinAt 𝓘(ℝ) (Icc (0 : ℝ) 1) ((b : ℕ) : ℝ) :=
    (uniqueDiffOn_Icc zero_lt_one _ hb).uniqueMDiffWithinAt
  have hγ : MDifferentiableWithinAt 𝓘(ℝ) I (T'.curve (Sum.inr j)) (Icc 0 1) ((b' : ℕ) : ℝ) :=
    ((T'.contMDiffOn_curve (Sum.inr j)) _ hb').mdifferentiableWithinAt (by simp)
  have hLd : MDifferentiableAt I 𝓘(ℝ) L (T'.curve (Sum.inr j) ((b' : ℕ) : ℝ)) := by
    rw [hc]
    exact (hLs.contMDiffAt (hN.mem_nhds hbN)).mdifferentiableAt (by simp)
  set D : E →L[ℝ] ℝ := mfderiv I 𝓘(ℝ) L (T'.curve (Sum.inr j) ((b' : ℕ) : ℝ))
  have h1 : D (T.velocity (Sum.inr i) ((b : ℕ) : ℝ)) = 1 := by
    have hLd' : MDifferentiableAt I 𝓘(ℝ) L (T.curve (Sum.inr i) ((b : ℕ) : ℝ)) := hc ▸ hLd
    have e₁ := mfderiv_comp_mfderivWithin ((b : ℕ) : ℝ) hLd'
      (((T.contMDiffOn_curve (Sum.inr i)) _ hb).mdifferentiableWithinAt (by simp)) hu₀
    have hev : L ∘ T.curve (Sum.inr i) =ᶠ[𝓝[T.domain (Sum.inr i)] ((b : ℕ) : ℝ)] id := hLc
    rw [hev.mfderivWithin_eq (hev.self_of_nhdsWithin hb)] at e₁
    have e₂ := (mfderivWithin_id hu₀).symm.trans e₁
    show (mfderiv I 𝓘(ℝ) L (T'.curve (Sum.inr j) ((b' : ℕ) : ℝ)) : E →L[ℝ] ℝ) _ = 1
    rw [hc]
    exact (DFunLike.congr_fun e₂ (1 : ℝ)).symm
  have hd : HasDerivWithinAt h r (Icc 0 1) ((b' : ℕ) : ℝ) := by
    have hh : MDifferentiableWithinAt 𝓘(ℝ) 𝓘(ℝ) h (Icc 0 1) ((b' : ℕ) : ℝ) :=
      hLd.comp_mdifferentiableWithinAt _ hγ
    have e₁ := mfderiv_comp_mfderivWithin ((b' : ℕ) : ℝ) hLd hγ hu
    rw [mfderivWithin_eq_fderivWithin] at e₁
    have e₂ : derivWithin h (Icc 0 1) ((b' : ℕ) : ℝ) = r := by
      rw [← fderivWithin_derivWithin]
      refine (DFunLike.congr_fun e₁ (1 : ℝ)).trans ?_
      show D (T'.velocity (Sum.inr j) ((b' : ℕ) : ℝ)) = r
      rw [hv, map_smul, h1, smul_eq_mul, mul_one]
    exact e₂ ▸ hh.differentiableWithinAt.hasDerivWithinAt
  have hrange : ∀ᶠ u in 𝓝[Icc (0 : ℝ) 1] ((b' : ℕ) : ℝ), h u ∈ Icc (0 : ℝ) 1 := by
    filter_upwards [self_mem_nhdsWithin,
      ((T'.contMDiffOn_curve (Sum.inr j)).continuousOn _ hb').preimage_mem_nhdsWithin
        (hN.mem_nhds (hc.symm ▸ hbN))] with u hu huN
    obtain ⟨e₁, t₁, ht₁, hc₁, -⟩ := h' (Sum.inr j) u hu
    have := (honly e₁ t₁ ht₁ (hc₁ ▸ huN)).2.1
    rwa [hc₁] at this
  have hval : h ((b' : ℕ) : ℝ) = ((b : ℕ) : ℝ) := by
    show L (T'.curve (Sum.inr j) ((b' : ℕ) : ℝ)) = _
    rw [hc]
    exact hLc.self_of_nhdsWithin hb
  by_contra hne
  have hslope := hasDerivWithinAt_iff_tendsto_slope.1 hd
  have hneBot : (𝓝[Icc (0 : ℝ) 1 \ {((b' : ℕ) : ℝ)}] ((b' : ℕ) : ℝ)).NeBot := by
    fin_cases b'
    · simpa [Icc_sdiff_left] using left_nhdsWithin_Ioc_neBot (zero_lt_one' ℝ)
    · simpa [Icc_sdiff_right] using right_nhdsWithin_Ico_neBot (zero_lt_one' ℝ)
  refine hr.not_ge (le_of_tendsto hslope ?_)
  filter_upwards [self_mem_nhdsWithin, hrange.filter_mono (nhdsWithin_mono _ sdiff_subset)]
    with u hu hu'
  rw [slope_def_field, hval]
  obtain ⟨⟨hu0, hu1⟩, hne'⟩ := hu
  fin_cases b <;> fin_cases b' <;> simp at hne hu' ⊢
  · exact div_nonpos_of_nonneg_of_nonpos hu'.1 (by linarith)
  · exact div_nonpos_of_nonpos_of_nonneg (by linarith) hu0

omit [FiniteDimensional ℝ E] in
/-- The initial ends of arcs lie off the closed strands of a graph with the same cores. -/
theorem CoresLie.loop_ne_edge_zero {T T' : EmbeddedRibbonGraph κ Coupon I M}
    (h' : CoresLie T' T) (i : Fin T.numEdges) (k : Fin T'.numLoops) (s : ℝ) :
    (T'.loop k s).proj ≠ (T.edge i 0).proj := fun hc ↦ by
  obtain ⟨j, hj, -⟩ := h'.exists_end (i := i) (b := 0) (e := Sum.inl k) (t := s) (mem_univ s)
    (hc.trans (congrArg (fun u ↦ (T.edge i u).proj) Nat.cast_zero.symm))
  exact Sum.inl_ne_inr hj

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [T2Space N]

omit [T2Space M] [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] in
/-- A smooth injective immersion carries a graph to one with the same cores as its image, when
coupons go to coupons and a family of nowhere tangent fields along each image strand joins the
pushed framing to the framing there, scaled only at the ends. -/
theorem IsCarriedBy.of_cores {f : M → N} {T : EmbeddedRibbonGraph κ Coupon I M}
    {T' : EmbeddedRibbonGraph κ Coupon J N} (hf : ContMDiff I J ∞ f) (hinj : Injective f)
    (himm : ∀ x, Injective (mfderiv I J f x))
    (h₁ : ∀ e, ∀ t ∈ T.domain e, ∃ e' t', t' ∈ T'.domain e' ∧
      T'.curve e' t' = f (T.curve e t) ∧ T'.strandColour e' = T.strandColour e ∧
      ∃ r : ℝ, 0 < r ∧
        (differential I J f (T.curve e t) (T.velocity e t) : E') = r • T'.velocity e' t')
    (h₂ : ∀ e', ∀ t' ∈ T'.domain e', ∃ e t, t ∈ T.domain e ∧ f (T.curve e t) = T'.curve e' t')
    (eC : Fin T.numCoupons ≃ Fin T'.numCoupons) (hCl : ∀ c, T'.label (eC c) = T.label c)
    (hC : ∀ c, ∃ ρ : ℝ × ℝ → ℝ × ℝ, ContDiff ℝ ∞ ρ ∧
      BijOn ρ (Icc (0 : ℝ × ℝ) 1) (Icc (0 : ℝ × ℝ) 1) ∧
      EqOn ρ id ({(0, 0), (1, 0), (0, 1), (1, 1)} ∪ range (T.label c).portPoint) ∧
      ∀ p ∈ Icc (0 : ℝ × ℝ) 1, f (T.coupon c p) = T'.coupon (eC c) (ρ p))
    (F : T.Strand → ℝ × ℝ → TangentBundle J N)
    (hFs : ∀ e, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) J.tangent ∞ (F e) (Icc 0 1 ×ˢ T.domain e))
    (hFi : ∀ e, ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ T.domain e,
      (F e (u, t)).proj = f (T.curve e t) ∧ LinearIndependent ℝ
        ![(differential I J f (T.curve e t) (T.velocity e t) : E'), ((F e (u, t)).2 : E')])
    (hF0 : ∀ e, ∀ t ∈ T.domain e,
      ((F e (0, t)).2 : E') = differential I J f (T.curve e t) (T.band e t).2)
    (hF1 : ∀ e, ∀ t ∈ T.domain e, ∀ e' t', t' ∈ T'.domain e' →
      T'.curve e' t' = f (T.curve e t) → ((F e (1, t)).2 : E') = (T'.band e' t').2)
    (hFa : ∀ i, ∀ u ∈ Icc (0 : ℝ) 1, ∀ b ∈ ({0, 1} : Set ℝ),
      ∃ a : ℝ, 0 < a ∧ ((F (Sum.inr i) (u, b)).2 : E') = a • ((F (Sum.inr i) (0, b)).2 : E'))
    (hFp : ∀ i u t, F (Sum.inl i) (u, t + 1) = F (Sum.inl i) (u, t)) :
    IsCarriedBy f T T' := by
  set Q := T.map hf hinj himm
  have hdom : ∀ e, Q.domain e = T.domain e := fun e ↦ by rcases e with i | i <;> rfl
  have hcol : ∀ e, Q.strandColour e = T.strandColour e := fun e ↦ by rcases e with i | i <;> rfl
  have hcur : ∀ e t, Q.curve e t = f (T.curve e t) := fun e t ↦ T.curve_map hf hinj himm e t
  have hvel : ∀ e, ∀ t ∈ T.domain e,
      (Q.velocity e t : E') = differential I J f (T.curve e t) (T.velocity e t) := fun e t ht ↦
    T.velocity_map hf hinj himm e ht
  have hQ : CoresLie Q T' := fun e t ht ↦ by
    obtain ⟨e', t', ht', hc, hcl, r, hr, hv⟩ := h₁ e t (hdom e ▸ ht)
    exact ⟨e', t', ht', hc.trans (hcur e t).symm, hcl.trans (hcol e).symm, r, hr,
      (hvel e t (hdom e ▸ ht)).trans hv⟩
  have hQ' : CoresLie T' Q := fun e' t' ht' ↦ by
    obtain ⟨e, t, ht, hc⟩ := h₂ e' t' ht'
    obtain ⟨e₁, t₁, ht₁, hc₁, hcl, r, hr, hv⟩ := h₁ e t ht
    obtain ⟨rfl, -⟩ := T'.exists_shift_of_curve_eq ht₁ ht' (hc₁.trans hc)
    refine ⟨e, t, (hdom e).symm ▸ ht, (hcur e t).trans hc, (hcol e).trans hcl.symm, r⁻¹,
      inv_pos.2 hr, ?_⟩
    rw [hvel e t ht, hv, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
    exact T'.velocity_eq_of_curve_eq ht' ht₁ (hc₁.trans hc).symm
  obtain ⟨eL, eE, φ, ψ, hLc, hEc, hφ, hψ, hψm, hφb, hψb⟩ :=
    exists_strandParameters hQ hQ' hQ'.loop_ne_edge_zero hQ.loop_ne_edge_zero
  have hbase : ∀ (e : T.Strand) (e' : T'.Strand) (t t' : ℝ), t ∈ T.domain e →
      t' ∈ T'.domain e' → T'.curve e' t' = Q.curve e t →
      f (T.curve e t) = T'.curve e' t' ∧ (F e (1, t)).2 = (T'.band e' t').2 ∧
        ∀ u ∈ Icc (0 : ℝ) 1, (F e (u, t)).proj = T'.curve e' t' ∧
          LinearIndependent ℝ ![(T'.velocity e' t' : E'), ((F e (u, t)).2 : E')] := by
    intro e e' t t' ht ht' hc
    have hc' : T'.curve e' t' = f (T.curve e t) := hc.trans (hcur e t)
    refine ⟨hc'.symm, hF1 e t ht e' t' ht' hc', fun u hu ↦
      ⟨(hFi e u hu t ht).1.trans hc'.symm, ?_⟩⟩
    obtain ⟨r, hr, hv⟩ := exists_velocity_eq_smul hQ ((hdom e).symm ▸ ht) ht' hc
    have hi := (hFi e u hu t ht).2
    rw [← hvel e t ht, hv] at hi
    refine LinearIndependent.pair_iff.2 fun a c hac ↦ ?_
    have := LinearIndependent.pair_iff.1 hi (a / r) c
      (by rw [smul_smul, div_mul_cancel₀ _ hr.ne']; exact hac)
    exact ⟨(div_eq_zero_iff.1 this.1).resolve_right hr.ne', this.2⟩
  refine ⟨eL, eE, eC, hLc, hEc, hCl, hC, fun i ↦ ?_, fun i ↦ ?_⟩
  · obtain ⟨hs, hsh, hd⟩ := hφ i
    have hb := fun t ↦ hbase (Sum.inl i) (Sum.inl (eL i)) t (φ i t) (mem_univ _) (mem_univ _)
      (hφb i t)
    exact ⟨⟨φ i, hs, hd, hsh⟩, F (Sum.inl i), ⟨fun t _ ↦ (hb t).1, hFs _,
      fun u hu t _ ↦ (hb t).2.2 u hu, fun t ht ↦ ⟨hF0 _ t ht, (hb t).2.1⟩,
      fun u _ t h ↦ h.elim⟩, hFp i⟩
  · obtain ⟨hs, ⟨h0, h1⟩, hd⟩ := hψ i
    obtain ⟨Ψ, hΨ, hΨeq⟩ := exists_contDiff_eqOn_Icc zero_lt_one hs
    have hΨd : ∀ t ∈ Icc (0 : ℝ) 1, 0 < deriv Ψ t := fun t ht ↦ by
      have hu := uniqueDiffOn_Icc zero_lt_one t ht
      rw [← (hΨ.differentiable (by simp) t).derivWithin hu, derivWithin_congr hΨeq (hΨeq ht)]
      exact hd t ht
    obtain ⟨G, hG, hGd, hGs, hGeq⟩ := exists_extension_deriv_pos isOpen_univ zero_le_one
      (subset_univ _) hΨ.contDiffOn hΨd
    have hGψ : ∀ t ∈ Icc (0 : ℝ) 1, G t = ψ i t := fun t ht ↦ (hGeq ht).trans (hΨeq ht)
    let ρ : IntervalReparam := ⟨G, hG, hGd, (hGψ 0 (left_mem_Icc.2 zero_le_one)).trans h0,
      (hGψ 1 (right_mem_Icc.2 zero_le_one)).trans h1, hGs⟩
    have hb : ∀ t ∈ Icc (0 : ℝ) 1, _ := fun t ht ↦
      hbase (Sum.inr i) (Sum.inr (eE i)) t (G t) ht ((hGψ t ht).symm ▸ hψm i ht)
        (by rw [hGψ t ht]; exact hψb i t ht)
    exact ⟨ρ, F (Sum.inr i), fun t ht ↦ (hb t ht).1, hFs _, fun u hu t ht ↦ (hb t ht).2.2 u hu,
      fun t ht ↦ ⟨hF0 _ t ht, (hb t ht).2.1⟩, hFa i⟩

end Canon.EmbeddedRibbonGraph

end
