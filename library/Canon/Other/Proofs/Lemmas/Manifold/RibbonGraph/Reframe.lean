import Canon.Other.Proofs.Lemmas.Manifold.RibbonGraph.CarriedIsotopy
import Canon.Other.Proofs.Manifold.RibbonGraphCover

/-!
# Ribbon graphs with deformed framings

A deformation of the framings of a closed ribbon graph through nowhere tangent fields, scaled only
at the ends, with new parameters on the coupons, ends in a closed ribbon graph that the identity
carries onto the first, and it is known what the new graph covers.

## Main results

* `Canon.EmbeddedRibbonGraph.exists_reframe`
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

omit [FiniteDimensional ℝ E] in
/-- The end of a deformation of the framings of a closed graph, with new parameters on the
coupons, is a closed graph that the identity carries onto the first. -/
theorem exists_reframe (T : EmbeddedRibbonGraph κ Coupon I M) (hT : T.numEnds = 0)
    (Φ : T.Strand → ℝ × ℝ → TangentBundle I M)
    (hs : ∀ e, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I.tangent ∞ (Φ e) (Icc 0 1 ×ˢ T.domain e))
    (hi : ∀ e, ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ T.domain e, (Φ e (u, t)).proj = T.curve e t ∧
      LinearIndependent ℝ ![(T.velocity e t : E), ((Φ e (u, t)).2 : E)])
    (h0 : ∀ e, ∀ t ∈ T.domain e, Φ e (0, t) = T.band e t)
    (hper : ∀ i u t, Φ (Sum.inl i) (u, t + 1) = Φ (Sum.inl i) (u, t))
    (hend : ∀ i (b : Fin 2), ∀ u ∈ Icc (0 : ℝ) 1, ∃ a : ℝ, 0 < a ∧
      ((Φ (Sum.inr i) (u, ((b : ℕ) : ℝ))).2 : E) = a • ((T.edge i ((b : ℕ) : ℝ)).2 : E))
    {R : Fin T.numCoupons → ℝ × ℝ → ℝ × ℝ}
    (hR : ∀ c, IsSquareDiffeo (range (T.label c).portPoint) (R c)) :
    ∃ S : EmbeddedRibbonGraph κ Coupon I M, S.numEnds = 0 ∧ IsCarriedBy id S T ∧
      (∀ U, S.strandsAlong I id U = {q | ∃ e, ∃ t ∈ T.domain e, T.curve e t ∈ U ∧
        q = (T.strandColour e, Φ e (1, t), (fun a : ℝ ↦ a • (T.velocity e t : E)) '' Ioi 0)}) ∧
      S.couponsAlong id =
        range fun c ↦ (T.label c, fun p : Icc (0 : ℝ × ℝ) 1 ↦ T.coupon c (R c p)) := by
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hid : ∀ (x : M) (w : E), (differential I I id x w : E) = w := fun x w ↦ by
    rw [differential, mfderiv_id]
    rfl
  have hpair : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ fun t : ℝ ↦ ((1 : ℝ), t) :=
    contMDiff_iff_contDiff.2 (contDiff_const.prodMk contDiff_id)
  obtain ⟨⟨S, hSe⟩, eL, eE, eC, hLc, hEc, hCl, hL, hE, hC⟩ :=
    ClosedEmbeddedRibbonGraph.exists_hasPieces_reparameter ⟨T, hT⟩ (fun _ ↦ CircleReparam.id)
      (fun _ ↦ IntervalReparam.id) hR (l := fun i t ↦ Φ (Sum.inl i) (1, t))
      (e := fun i t ↦ Φ (Sum.inr i) (1, t))
      (fun i ↦ contMDiffOn_univ.1 ((hs (Sum.inl i)).comp hpair.contMDiffOn fun t _ ↦ ⟨h1, trivial⟩))
      (fun i t ↦ hper i 1 t) (fun i t ↦ (hi (Sum.inl i) 1 h1 t trivial).1)
      (fun i t ↦ (hi (Sum.inl i) 1 h1 t trivial).2)
      (fun i ↦ (hs (Sum.inr i)).comp hpair.contMDiffOn fun t ht ↦ ⟨h1, ht⟩)
      (fun i t ht ↦ (hi (Sum.inr i) 1 h1 t ht).1) (fun i t ht ↦ (hi (Sum.inr i) 1 h1 t ht).2)
      (fun i b ↦ hend i b 1 h1)
  set ee : T.Strand ≃ S.Strand := Equiv.sumCongr eL eE
  have hdom : ∀ e, S.domain (ee e) = T.domain e := by rintro (i | i) <;> rfl
  have hcol : ∀ e, S.strandColour (ee e) = T.strandColour e := by
    rintro (i | i)
    exacts [hLc i, hEc i]
  have hband : ∀ e, ∀ t ∈ T.domain e, S.band (ee e) t = Φ e (1, t) := by
    rintro (i | i) t ht
    exacts [hL i t, hE i t ht]
  have hcur : ∀ e, ∀ t ∈ T.domain e, S.curve (ee e) t = T.curve e t := fun e t ht ↦
    (congrArg (fun q : TangentBundle I M ↦ q.proj) (hband e t ht)).trans (hi e 1 h1 t ht).1
  have hvel : ∀ e, ∀ t ∈ T.domain e, (S.velocity (ee e) t : E) = T.velocity e t := fun e t ht ↦ by
    show (mfderivWithin 𝓘(ℝ) I (S.curve (ee e)) (S.domain (ee e)) t (1 : ℝ) : E) =
      mfderivWithin 𝓘(ℝ) I (T.curve e) (T.domain e) t (1 : ℝ)
    rw [hdom e]
    exact congrArg (fun L : ℝ →L[ℝ] E ↦ L 1) (mfderivWithin_congr (hcur e) (hcur e t ht))
  have hentry : ∀ e, ∀ t ∈ T.domain e, ((S.strandColour (ee e),
      ⟨id (S.curve (ee e) t), differential I I id (S.curve (ee e) t) (S.band (ee e) t).2⟩,
      (fun a : ℝ ↦ a • differential I I id (S.curve (ee e) t) (S.velocity (ee e) t)) '' Ioi 0) :
        κ × TangentBundle I M × Set E) =
      (T.strandColour e, Φ e (1, t), (fun a : ℝ ↦ a • (T.velocity e t : E)) '' Ioi 0) :=
    fun e t ht ↦ by
      refine Prod.ext (hcol e) (Prod.ext ?_ ?_)
      · show (⟨S.curve (ee e) t, differential I I id _ (S.band (ee e) t).2⟩ : TangentBundle I M) =
          Φ e (1, t)
        refine Eq.trans ?_ (hband e t ht)
        exact Bundle.TotalSpace.ext rfl (heq_of_eq (hid _ _))
      · show (fun a : ℝ ↦ a • (differential I I id _ (S.velocity (ee e) t) : E)) '' _ = _
        simp only [hid, hvel e t ht]
  refine ⟨S, hSe, ?_, fun U ↦ ?_, ?_⟩
  · -- the framings go back
    have hflip : ∀ e, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I.tangent ∞ (fun p : ℝ × ℝ ↦ Φ e (1 - p.1, p.2))
        (Icc 0 1 ×ˢ T.domain e) := fun e ↦
      (hs e).comp (contMDiff_iff_contDiff.2
        ((contDiff_const.sub contDiff_fst).prodMk contDiff_snd)).contMDiffOn fun p hp ↦
        ⟨⟨sub_nonneg.2 hp.1.2, sub_le_self _ hp.1.1⟩, hp.2⟩
    have hsub : ∀ u ∈ Icc (0 : ℝ) 1, (1 : ℝ) - u ∈ Icc (0 : ℝ) 1 := fun u hu ↦
      ⟨sub_nonneg.2 hu.2, sub_le_self _ hu.1⟩
    have hstr : ∀ e (h : ℝ → ℝ), (∀ t, h t = t) → ∀ fixed ⊆ T.domain e,
        (∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ fixed, ∃ a : ℝ, 0 < a ∧
          ((Φ e (1 - u, t)).2 : E) = a • ((Φ e (1, t)).2 : E)) →
        CarriesStrand id S T (ee e) e h fixed fun p ↦ Φ e (1 - p.1, p.2) := by
      intro e h hh fixed hfix hfixed
      obtain rfl : h = fun t ↦ t := funext hh
      refine ⟨fun t ht ↦ hcur e t (hdom e ▸ ht), hdom e ▸ hflip e,
        fun u hu t ht ↦ hi e (1 - u) (hsub u hu) t (hdom e ▸ ht), fun t ht ↦ ?_, fun u hu t ht ↦ ?_⟩
      · have ht' : t ∈ T.domain e := hdom e ▸ ht
        refine ⟨?_, ?_⟩
        · show ((Φ e (1 - 0, t)).2 : E) = differential I I id _ (S.band (ee e) t).2
          rw [sub_zero]
          exact (congrArg (fun q : TangentBundle I M ↦ (q.2 : E)) (hband e t ht')).symm.trans
            (hid _ _).symm
        · show (Φ e (1 - 1, t)).2 = _
          rw [sub_self, h0 e t ht']
      · obtain ⟨a, ha, hae⟩ := hfixed u hu t ht
        refine ⟨a, ha, ?_⟩
        show ((Φ e (1 - u, t)).2 : E) = a • ((Φ e (1 - 0, t)).2 : E)
        rw [sub_zero]
        exact hae
    refine ⟨eL.symm, eE.symm, eC.symm, fun j ↦ ?_, fun j ↦ ?_, fun d ↦ ?_, fun d ↦ ?_,
      fun j ↦ ?_, fun j ↦ ?_⟩
    · simpa using (hLc (eL.symm j)).symm
    · simpa using (hEc (eE.symm j)).symm
    · simpa using (hCl (eC.symm d)).symm
    · obtain ⟨c, rfl⟩ := eC.surjective d
      rw [eC.symm_apply_apply]
      refine ⟨R c, (hR c).smooth, (hR c).bijOn, ?_, fun p hp ↦ hC c p hp⟩
      rw [hCl]
      exact (hR c).fixed
    · obtain ⟨i, rfl⟩ := eL.surjective j
      rw [eL.symm_apply_apply]
      exact ⟨CircleReparam.id, _, hstr (Sum.inl i) _ (fun _ ↦ rfl) ∅ (empty_subset _)
        (fun _ _ _ h ↦ h.elim), fun u t ↦ hper i (1 - u) t⟩
    · obtain ⟨i, rfl⟩ := eE.surjective j
      rw [eE.symm_apply_apply]
      refine ⟨IntervalReparam.id, _, hstr (Sum.inr i) _ (fun _ ↦ rfl) {0, 1} ?_ ?_⟩
      · rintro t (rfl | rfl)
        exacts [left_mem_Icc.2 zero_le_one, h1]
      · intro u hu t ht
        obtain ⟨b, rfl⟩ : ∃ b : Fin 2, t = ((b : ℕ) : ℝ) := by
          rcases ht with rfl | rfl
          exacts [⟨0, by simp⟩, ⟨1, by simp⟩]
        obtain ⟨a, ha, hae⟩ := hend i b (1 - u) (hsub u hu)
        obtain ⟨a', ha', hae'⟩ := hend i b 1 h1
        refine ⟨a / a', div_pos ha ha', ?_⟩
        have key : ∀ v : E, a • v = (a / a') • a' • v := fun v ↦ by
          rw [smul_smul, div_mul_cancel₀ _ ha'.ne']
        exact hae.trans ((key _).trans (congrArg (fun v : E ↦ (a / a') • v) hae'.symm))
  · ext q
    constructor
    · rintro ⟨e', t, ht, hU, rfl⟩
      obtain ⟨e, rfl⟩ := ee.surjective e'
      have ht' : t ∈ T.domain e := hdom e ▸ ht
      exact ⟨e, t, ht', hcur e t ht' ▸ hU, hentry e t ht'⟩
    · rintro ⟨e, t, ht, hU, rfl⟩
      exact ⟨ee e, t, (hdom e).symm ▸ ht, (hcur e t ht).symm ▸ hU, (hentry e t ht).symm⟩
  · refine (eC.surjective.range_comp _).symm.trans (congrArg range (funext fun c ↦ ?_))
    exact Prod.ext (hCl c) (funext fun p ↦ hC c p p.2)

end Canon.EmbeddedRibbonGraph

end
