import Canon.Other.Proofs.Lemmas.Manifold.RibbonGraph.CarriedIsotopy
import Canon.Other.Proofs.Lemmas.Manifold.RibbonGraph.CoverPicture
import Canon.Other.Proofs.Lemmas.Manifold.RibbonGraph.Reparameter
import Canon.Other.Proofs.Lemmas.Manifold.RibbonGraph.Transfer

/-!
# Splitting the deformation of a carried ribbon graph

When the identity carries one ribbon graph onto another, the deformation of the framings may be
run in part from the one graph and in part from the other: for every weight on the strands the two
partial deformations end in the same fields.

## Main definitions

* `Canon.EmbeddedRibbonGraph.IsFramingDeformation`

## Main results

* `Canon.EmbeddedRibbonGraph.IsCarriedBy.exists_splitDeformation`
* `Canon.EmbeddedRibbonGraph.IsCarriedBy.exists_couponParameters`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.EmbeddedRibbonGraph

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- A deformation of the framings of a graph through fields nowhere tangent to the strands, scaled
only at the ends of the edges. -/
structure IsFramingDeformation (T : EmbeddedRibbonGraph κ Coupon I M)
    (Φ : T.Strand → ℝ × ℝ → TangentBundle I M) : Prop where
  /-- It is smooth. -/
  smooth : ∀ e, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I.tangent ∞ (Φ e) (Icc 0 1 ×ˢ T.domain e)
  /-- It stays over the strands and nowhere tangent to them. -/
  independent : ∀ e, ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ T.domain e, (Φ e (u, t)).proj = T.curve e t ∧
    LinearIndependent ℝ ![(T.velocity e t : E), ((Φ e (u, t)).2 : E)]
  /-- It starts at the framing. -/
  zero : ∀ e, ∀ t ∈ T.domain e, Φ e (0, t) = T.band e t
  /-- It is periodic on the circles. -/
  periodic : ∀ i u t, Φ (Sum.inl i) (u, t + 1) = Φ (Sum.inl i) (u, t)
  /-- At the ends of the edges it only scales. -/
  ends : ∀ i (b : Fin 2), ∀ u ∈ Icc (0 : ℝ) 1, ∃ a : ℝ, 0 < a ∧
    ((Φ (Sum.inr i) (u, ((b : ℕ) : ℝ))).2 : E) = a • ((T.edge i ((b : ℕ) : ℝ)).2 : E)

variable {T T' : EmbeddedRibbonGraph κ Coupon I M}

omit [FiniteDimensional ℝ E] in
/-- The strands of a carried graph with changes of parameter and a deformation of framings. -/
private lemma exists_strands (h : IsCarriedBy id T T') :
    ∃ (ee : T.Strand ≃ T'.Strand) (k kk : T.Strand → ℝ → ℝ)
      (F : T.Strand → ℝ × ℝ → TangentBundle I M),
      (∀ e, T'.strandColour (ee e) = T.strandColour e) ∧
      (∀ e, T'.domain (ee e) = T.domain e) ∧
      (∀ e, ContDiff ℝ ∞ (kk e) ∧ (∀ s, k e (kk e s) = s) ∧
        MapsTo (kk e) (T.domain e) (T.domain e) ∧ MapsTo (k e) (T.domain e) (T.domain e) ∧
        ∀ t, kk e (k e t) = t) ∧
      (∀ i s, kk (Sum.inl i) (s + 1) = kk (Sum.inl i) s + 1) ∧
      (∀ i (b : Fin 2), kk (Sum.inr i) ((b : ℕ) : ℝ) = ((b : ℕ) : ℝ)) ∧
      (∀ i, ∃ j, ee (Sum.inl i) = Sum.inl j) ∧ (∀ i, ∃ j, ee (Sum.inr i) = Sum.inr j) ∧
      (∀ e, ∀ t ∈ T.domain e, T'.curve (ee e) (k e t) = T.curve e t ∧
        ∃ a : ℝ, 0 < a ∧ (T.velocity e t : E) = a • (T'.velocity (ee e) (k e t) : E)) ∧
      T.IsFramingDeformation F ∧
      ∀ e, ∀ t ∈ T.domain e, F e (1, t) = T'.band (ee e) (k e t) := by
  obtain ⟨eL, eE, -, hLc, hEc, -, -, hl, he⟩ := h
  choose hC FL HL hperL using hl
  choose hI FE HE using he
  have hid : ∀ (x : M) (w : E), (differential I I id x w : E) = w := fun x w ↦ by
    rw [differential, mfderiv_id]
    rfl
  have hinvL : ∀ i t, (hC i).symm.toFun ((hC i).toFun t) = t := fun i t ↦
    (hC i).strictMono.injective ((hC i).toFun_symm _)
  have hinvE : ∀ i t, (hI i).symm.toFun ((hI i).toFun t) = t := fun i t ↦
    (hI i).strictMono.injective ((hI i).toFun_symm _)
  refine ⟨Equiv.sumCongr eL eE, Sum.elim (fun i ↦ (hC i).toFun) fun i ↦ (hI i).toFun,
    Sum.elim (fun i ↦ (hC i).symm.toFun) fun i ↦ (hI i).symm.toFun, Sum.elim FL FE,
    ?_, ?_, ?_, fun i s ↦ (hC i).symm.map_add_one s, fun i b ↦ ?_, fun i ↦ ⟨_, rfl⟩,
    fun i ↦ ⟨_, rfl⟩, ?_, ⟨?_, ?_, ?_, fun i u t ↦ hperL i u t, fun i b u hu ↦ ?_⟩, ?_⟩
  · rintro (i | i)
    exacts [hLc i, hEc i]
  · rintro (i | i) <;> rfl
  · rintro (i | i)
    · exact ⟨(hC i).symm.smooth, (hC i).toFun_symm, mapsTo_univ _ _, mapsTo_univ _ _, hinvL i⟩
    · exact ⟨(hI i).symm.smooth, (hI i).toFun_symm, fun s hs ↦ (hI i).symm.mem_Icc hs,
        fun s hs ↦ (hI i).mem_Icc hs, hinvE i⟩
  · fin_cases b <;> simp [(hI i).symm.map_zero, (hI i).symm.map_one]
  · rintro (i | i) t ht
    · refine ⟨((HL i).1 t ht).symm, _, (hC i).deriv_pos t, ?_⟩
      exact T'.velocity_reparameter (.inl (eL i)) (hC i).differentiable (mapsTo_univ _ _)
        (fun u _ ↦ (HL i).1 u trivial) ht
    · refine ⟨((HE i).1 t ht).symm, _, (hI i).deriv_pos t, ?_⟩
      exact T'.velocity_reparameter (.inr (eE i)) (hI i).differentiable
        (fun u hu ↦ (hI i).mem_Icc hu) (fun u hu ↦ (HE i).1 u hu) ht
  · rintro (i | i)
    exacts [(HL i).2.1, (HE i).2.1]
  · rintro (i | i) u hu t ht
    · obtain ⟨hp, hv⟩ := (HL i).2.2.1 u hu t ht
      refine ⟨hp.trans ((HL i).1 t ht).symm, LinearIndependent.pair_iff.2 fun x y hxy ↦ ?_⟩
      rw [show (T.velocity (.inl i) t : E) = _ from T'.velocity_reparameter (.inl (eL i))
        (hC i).differentiable (mapsTo_univ _ _) (fun u _ ↦ (HL i).1 u trivial) ht,
        smul_smul] at hxy
      obtain ⟨hx, hy⟩ := LinearIndependent.pair_iff.1 hv _ _ hxy
      exact ⟨(mul_eq_zero.1 hx).resolve_right ((hC i).deriv_pos t).ne', hy⟩
    · obtain ⟨hp, hv⟩ := (HE i).2.2.1 u hu t ht
      refine ⟨hp.trans ((HE i).1 t ht).symm, LinearIndependent.pair_iff.2 fun x y hxy ↦ ?_⟩
      rw [show (T.velocity (.inr i) t : E) = _ from T'.velocity_reparameter (.inr (eE i))
        (hI i).differentiable (fun u hu ↦ (hI i).mem_Icc hu) (fun u hu ↦ (HE i).1 u hu) ht,
        smul_smul] at hxy
      obtain ⟨hx, hy⟩ := LinearIndependent.pair_iff.1 hv _ _ hxy
      exact ⟨(mul_eq_zero.1 hx).resolve_right ((hI i).deriv_pos t).ne', hy⟩
  · rintro (i | i) t ht
    · exact Bundle.TotalSpace.ext (((HL i).2.2.1 0 (left_mem_Icc.2 zero_le_one) t ht).1.trans
        ((HL i).1 t ht).symm) (heq_of_eq (((HL i).2.2.2.1 t ht).1.trans (hid _ _)))
    · exact Bundle.TotalSpace.ext (((HE i).2.2.1 0 (left_mem_Icc.2 zero_le_one) t ht).1.trans
        ((HE i).1 t ht).symm) (heq_of_eq (((HE i).2.2.2.1 t ht).1.trans (hid _ _)))
  · have hb : ((b : ℕ) : ℝ) ∈ ({0, 1} : Set ℝ) := by fin_cases b <;> simp
    obtain ⟨a, ha, hae⟩ := (HE i).2.2.2.2 u hu _ hb
    refine ⟨a, ha, hae.trans (congrArg (fun v : E ↦ a • v) ?_)⟩
    exact ((HE i).2.2.2.1 _ (arcEnd_mem_Icc b)).1.trans (hid _ _)
  · rintro (i | i) t ht
    · exact Bundle.TotalSpace.ext ((HL i).2.2.1 1 (right_mem_Icc.2 zero_le_one) t ht).1
        (heq_of_eq ((HL i).2.2.2.1 t ht).2)
    · exact Bundle.TotalSpace.ext ((HE i).2.2.1 1 (right_mem_Icc.2 zero_le_one) t ht).1
        (heq_of_eq ((HE i).2.2.2.1 t ht).2)

omit [FiniteDimensional ℝ E] in
/-- For a periodic weight on the strands of the first of two graphs, one carried onto the other by
the identity, deformations of the framings of both end in the same fields: the first runs as far
as the weight, the second back from the other end. -/
theorem IsCarriedBy.exists_splitDeformation (h : IsCarriedBy id T T')
    (χ : T.Strand → ℝ → ℝ) (hχ : ∀ e, ContDiff ℝ ∞ (χ e))
    (hχI : ∀ e t, χ e t ∈ Icc (0 : ℝ) 1) (hχp : ∀ i t, χ (Sum.inl i) (t + 1) = χ (Sum.inl i) t) :
    ∃ (Ψ : T.Strand → ℝ × ℝ → TangentBundle I M) (Ψ' : T'.Strand → ℝ × ℝ → TangentBundle I M),
      T.IsFramingDeformation Ψ ∧ T'.IsFramingDeformation Ψ' ∧
      (∀ e, ∀ t ∈ T.domain e, χ e t = 0 → ∀ u : ℝ, Ψ e (u, t) = T.band e t) ∧
      (∀ e', ∀ s ∈ T'.domain e',
        (∀ e, ∀ t ∈ T.domain e, T.curve e t = T'.curve e' s → χ e t = 1) →
          ∀ u : ℝ, Ψ' e' (u, s) = T'.band e' s) ∧
      ∀ U : Set M,
        {q : κ × TangentBundle I M × Set E | ∃ e, ∃ t ∈ T.domain e, T.curve e t ∈ U ∧
          q = (T.strandColour e, Ψ e (1, t),
            (fun a : ℝ ↦ a • (T.velocity e t : E)) '' Ioi 0)} =
        {q | ∃ e', ∃ s ∈ T'.domain e', T'.curve e' s ∈ U ∧
          q = (T'.strandColour e', Ψ' e' (1, s),
            (fun a : ℝ ↦ a • (T'.velocity e' s : E)) '' Ioi 0)} := by
  obtain ⟨ee, k, kk, F, hcol, hdom, hk, hkkp, hkkb, heL, heE, hcv, hF, hF1⟩ := exists_strands h
  have h01 : ∀ {u}, u ∈ Icc (0 : ℝ) 1 → ∀ e t, u * χ e t ∈ Icc (0 : ℝ) 1 ∧
      1 - u * (1 - χ e t) ∈ Icc (0 : ℝ) 1 := fun {u} hu e t ↦ by
    obtain ⟨h0, h1⟩ := hχI e t
    obtain ⟨u0, u1⟩ := hu
    refine ⟨⟨mul_nonneg u0 h0, by nlinarith⟩, ⟨by nlinarith, ?_⟩⟩
    nlinarith
  set Ψ : T.Strand → ℝ × ℝ → TangentBundle I M := fun e p ↦ F e (p.1 * χ e p.2, p.2)
  set G : T.Strand → ℝ × ℝ → TangentBundle I M := fun e p ↦
    F e (1 - p.1 * (1 - χ e (kk e p.2)), kk e p.2)
  set Ψ' : T'.Strand → ℝ × ℝ → TangentBundle I M := fun e' ↦ G (ee.symm e')
  have hG : ∀ e, Ψ' (ee e) = G e := fun e ↦ congrArg G (ee.symm_apply_apply e)
  have hmem : ∀ e, ∀ s ∈ T'.domain (ee e), kk e s ∈ T.domain e := fun e s hs ↦
    (hk e).2.2.1 (hdom e ▸ hs)
  have hpt : ∀ e, ∀ s ∈ T'.domain (ee e), T'.curve (ee e) s = T.curve e (kk e s) ∧
      (∃ a : ℝ, 0 < a ∧ (T.velocity e (kk e s) : E) = a • (T'.velocity (ee e) s : E)) ∧
        F e (1, kk e s) = T'.band (ee e) s := fun e s hs ↦ by
    obtain ⟨hc, hv⟩ := hcv e _ (hmem e s hs)
    have hb := hF1 e _ (hmem e s hs)
    rw [(hk e).2.1 s] at hc hv hb
    exact ⟨hc, hv, hb⟩
  have hΨp : ∀ i u t, Ψ (Sum.inl i) (u, t + 1) = Ψ (Sum.inl i) (u, t) := fun i u t ↦ by
    simp only [Ψ, hχp]
    exact hF.periodic i _ t
  refine ⟨Ψ, Ψ', ⟨fun e ↦ ?_, fun e u hu t ht ↦ hF.independent e _ (h01 hu e t).1 t ht,
    fun e t ht ↦ by simp only [Ψ, zero_mul]; exact hF.zero e t ht, hΨp, fun i b u hu ↦
      hF.ends i b _ (h01 hu _ _).1⟩, ⟨fun e' ↦ ?_, fun e' u hu s hs ↦ ?_, fun e' s hs ↦ ?_,
      fun j u s ↦ ?_, fun j b u hu ↦ ?_⟩, fun e t ht h0 u ↦ ?_, fun e' s hs h1 u ↦ ?_,
      fun U ↦ ?_⟩
  · refine (hF.smooth e).comp ?_ fun p hp ↦ ⟨(h01 hp.1 e p.2).1, hp.2⟩
    exact (contMDiff_iff_contDiff.2
      ((contDiff_fst.mul ((hχ e).comp contDiff_snd)).prodMk contDiff_snd)).contMDiffOn
  · obtain ⟨e, rfl⟩ := ee.surjective e'
    rw [hG]
    refine (hF.smooth e).comp ?_ fun p hp ↦ ⟨(h01 hp.1 e _).2, hmem e _ hp.2⟩
    have hkc : ContDiff ℝ ∞ fun p : ℝ × ℝ ↦ kk e p.2 := (hk e).1.comp contDiff_snd
    exact (contMDiff_iff_contDiff.2 ((contDiff_const.sub
      (contDiff_fst.mul (contDiff_const.sub ((hχ e).comp hkc)))).prodMk hkc)).contMDiffOn
  · obtain ⟨e, rfl⟩ := ee.surjective e'
    rw [hG]
    obtain ⟨hc, ⟨a, ha, hv⟩, -⟩ := hpt e s hs
    obtain ⟨hp, hli⟩ := hF.independent e _ (h01 hu e (kk e s)).2 _ (hmem e s hs)
    refine ⟨hp.trans hc.symm, LinearIndependent.pair_iff.2 fun x y hxy ↦ ?_⟩
    rw [hv] at hli
    obtain ⟨hx, hy⟩ := LinearIndependent.pair_iff.1 hli (x / a) y (by
      rw [smul_smul, div_mul_cancel₀ _ ha.ne']
      exact hxy)
    exact ⟨(div_eq_zero_iff.1 hx).resolve_right ha.ne', hy⟩
  · obtain ⟨e, rfl⟩ := ee.surjective e'
    rw [hG]
    simp only [G, zero_mul, sub_zero]
    exact (hpt e s hs).2.2
  · obtain ⟨i | i, hi⟩ := ee.surjective (Sum.inl j)
    · rw [← hi, hG]
      simp only [G, hkkp, hχp]
      exact hF.periodic i _ _
    · obtain ⟨j', hj⟩ := heE i
      exact absurd (hi.symm.trans hj) Sum.inl_ne_inr
  · obtain ⟨i | i, hi⟩ := ee.surjective (Sum.inr j)
    · obtain ⟨j', hj⟩ := heL i
      exact absurd (hi.symm.trans hj) Sum.inr_ne_inl
    · have hb : ((b : ℕ) : ℝ) ∈ T'.domain (ee (Sum.inr i)) := hdom _ ▸ arcEnd_mem_Icc b
      obtain ⟨a, ha, hae⟩ := hF.ends i b _ (h01 hu (Sum.inr i) ((b : ℕ) : ℝ)).2
      obtain ⟨a', ha', hae'⟩ := hF.ends i b 1 (right_mem_Icc.2 zero_le_one)
      have he : ((T'.edge j ((b : ℕ) : ℝ)).2 : E) =
          a' • ((T.edge i ((b : ℕ) : ℝ)).2 : E) := by
        have := (hpt _ _ hb).2.2
        rw [hkkb] at this
        rw [← hae', this, hi]
        rfl
      refine ⟨a / a', div_pos ha ha', ?_⟩
      rw [← hi, hG]
      have key : ∀ v : E, a • v = (a / a') • a' • v := fun v ↦ by
        rw [smul_smul, div_mul_cancel₀ _ ha'.ne']
      exact (congrArg (fun t : ℝ ↦
        ((F (Sum.inr i) (1 - u * (1 - χ (Sum.inr i) t), t)).2 : E)) (hkkb i b)).trans
          (hae.trans ((key _).trans (congrArg (fun v : E ↦ (a / a') • v) he.symm)))
  · simp only [Ψ, h0, mul_zero]
    exact hF.zero e t ht
  · obtain ⟨e, rfl⟩ := ee.surjective e'
    rw [hG]
    simp only [G, h1 e _ (hmem e s hs) (hpt e s hs).1.symm, sub_self, mul_zero, sub_zero]
    exact (hpt e s hs).2.2
  · ext q
    constructor
    · rintro ⟨e, t, ht, hU, rfl⟩
      obtain ⟨hc, a, ha, hv⟩ := hcv e t ht
      refine ⟨ee e, k e t, (hdom e).symm ▸ (hk e).2.2.2.1 ht, hc.symm ▸ hU,
        Prod.ext (hcol e).symm (Prod.ext ?_ ?_)⟩
      · simp only [hG, G, Ψ, one_mul, sub_sub_cancel, (hk e).2.2.2.2 t]
      · simp only [hv]
        exact image_smul_smul_Ioi _ ha
    · rintro ⟨e', s, hs, hU, rfl⟩
      obtain ⟨e, rfl⟩ := ee.surjective e'
      obtain ⟨hc, ⟨a, ha, hv⟩, -⟩ := hpt e s hs
      refine ⟨e, kk e s, hmem e s hs, hc ▸ hU, Prod.ext (hcol e) (Prod.ext ?_ ?_)⟩
      · simp only [hG, G, Ψ, one_mul, sub_sub_cancel]
      · simp only [hv]
        exact (image_smul_smul_Ioi _ ha).symm

omit [FiniteDimensional ℝ E] in
/-- When the identity carries one closed graph onto another, the coupons of the first are those
of the second with other parameters. -/
theorem IsCarriedBy.exists_couponParameters (h : IsCarriedBy id T T')
    (hT : T.numEnds = 0) (hT' : T'.numEnds = 0) :
    ∃ R : Fin T'.numCoupons → ℝ × ℝ → ℝ × ℝ,
      (∀ c, IsSquareDiffeo (range (T'.label c).portPoint) (R c)) ∧
      T.couponsAlong id =
        range fun c ↦ (T'.label c, fun p : Icc (0 : ℝ × ℝ) 1 ↦ T'.coupon c (R c p)) := by
  obtain ⟨eL, eE, eC, -, -, hlab, hc, -, he⟩ := h
  choose ρ hρ hρb hρf hρp using hc
  choose hI FE HE using he
  refine ⟨fun d ↦ ρ (eC.symm d), fun d ↦ ?_, ?_⟩
  · obtain ⟨c, rfl⟩ := eC.surjective d
    simp only [eC.symm_apply_apply]
    refine (congrArg (fun l : CouponLabel κ Coupon ↦ IsSquareDiffeo (range l.portPoint) (ρ c))
      (hlab c)).mpr ?_
    exact isSquareDiffeo_of_isCarriedBy (T := ⟨T, hT⟩) (T' := ⟨T', hT'⟩) (eC := eC) (hlab c)
      (hρ c) (hρb c) (hρf c) (hρp c) fun i t ht ↦ (HE i).1 t ht
  · refine Eq.trans ?_ (eC.surjective.range_comp _)
    exact congrArg range (funext fun c ↦ Prod.ext (hlab c).symm
      (funext fun p ↦ (hρp c p p.2).trans (by simp)))

end Canon.EmbeddedRibbonGraph

end
