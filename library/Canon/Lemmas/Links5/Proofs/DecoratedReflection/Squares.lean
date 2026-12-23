import Canon.Bridge.Proofs.CGP.State.ReadingInvariance
import Canon.Bridge.Proofs.CGP.State.Reflect.Graph
import Canon.Lemmas.Links5.Proofs.DecoratedReflection.Opposite

/-!
# Squares that are one coupon

Smooth embedded squares of space that are one coupon differ by a smooth change of parameter that
keeps the two bases.

## Main results

* `Links5.exists_isBaseChange_of_squares`.
-/

open scoped Manifold ContDiff
open RibbonGraphB Set Function
open CGP

noncomputable section

namespace Links5

/-- Embedded squares of space that are one coupon differ by a change of parameter that keeps the
bases. -/
theorem exists_isBaseChange_of_squares {K K' : ℝ × ℝ → ℝ × ℝ × ℝ} (hK : ContDiff ℝ ∞ K)
    (hK' : ContDiff ℝ ∞ K') (hi : InjOn K unitSquare)
    (hd : ∀ q ∈ unitSquare, Injective (fderiv ℝ K q))
    (hd' : ∀ q ∈ unitSquare, Injective (fderiv ℝ K' q))
    (h : IsSameCoupon (unitSquare.domRestrict K) (unitSquare.domRestrict K')) :
    ∃ σ, IsBaseChange σ ∧ ∀ q ∈ unitSquare, K' q = K (σ q) := by
  obtain ⟨ρ, hρ, hb, hm⟩ := h
  obtain ⟨L, hL, hLK⟩ := exists_leftInverse_square hK hi hd
  have hsq : unitSquare = Icc (0 : ℝ × ℝ) 1 := (Icc_prod_eq (0 : ℝ × ℝ) 1).symm
  have hσ : ContDiff ℝ ∞ fun q => L (K' q) := hL.comp hK'
  set σ : ℝ × ℝ → ℝ × ℝ := fun q => L (K' q) with hσdef
  have key : ∀ q (hq : q ∈ unitSquare), σ q = ρ ⟨q, hq⟩ := fun q hq => by
    show L (K' q) = _
    rw [show K' q = K (ρ ⟨q, hq⟩) from hρ ⟨q, hq⟩]
    exact hLK _ (ρ ⟨q, hq⟩).2
  have hKσ : ∀ q ∈ unitSquare, K' q = K (σ q) := fun q hq => by
    rw [key q hq]
    exact hρ ⟨q, hq⟩
  have hbij : BijOn σ unitSquare unitSquare := by
    refine ⟨fun q hq => by rw [key q hq]; exact (ρ ⟨q, hq⟩).2, fun a ha b hb e => ?_,
      fun p hp => ⟨(ρ.symm ⟨p, hp⟩).1, (ρ.symm ⟨p, hp⟩).2, ?_⟩⟩
    · rw [key a ha, key b hb] at e
      exact congrArg Subtype.val (ρ.injective (Subtype.ext e))
    · rw [key _ (ρ.symm ⟨p, hp⟩).2, Subtype.coe_eta, ρ.apply_symm_apply]
  have hlevel : ∀ q ∈ unitSquare, q.2 = 0 ∨ q.2 = 1 → (σ q).2 = q.2 := fun q hq e => by
    rw [key q hq]
    exact e.elim (fun e => ((hb ⟨q, hq⟩).1.2 e).trans e.symm)
      fun e => ((hb ⟨q, hq⟩).2.2 e).trans e.symm
  refine ⟨σ, ⟨hσ, hsq ▸ hbij, fun q hq => hlevel q (hsq ▸ hq), fun q h1 h2 => ?_,
    fun q hq e => ?_⟩, hKσ⟩
  · have hq : q ∈ unitSquare := by
      obtain ⟨x, y⟩ := q
      rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> simp [unitSquare]
    rw [key q hq, coupon_reparam_corner hb hm ⟨q, hq⟩ h1 h2]
  · have hq' : q ∈ unitSquare := hsq.superset hq
    have hσd : HasDerivAt (fun x => σ (x, q.2)) (fderiv ℝ σ q (1, 0)) q.1 :=
      HasFDerivAt.comp_hasDerivAt (f := fun x : ℝ => (x, q.2)) q.1
        (hσ.differentiable (by simp) (q.1, q.2)).hasFDerivAt
        (HasDerivAt.prodMk (hasDerivAt_id q.1) (hasDerivAt_const q.1 q.2))
    have hu : UniqueDiffWithinAt ℝ (Icc (0 : ℝ) 1) q.1 := uniqueDiffOn_Icc zero_lt_one _ hq'.1
    have h0 : 0 ≤ (fderiv ℝ σ q (1, 0)).1 := by
      have hmono : MonotoneOn (fun x => (σ (x, q.2)).1) (Icc 0 1) := fun a ha b hb₂ hab => by
        show (σ (a, q.2)).1 ≤ (σ (b, q.2)).1
        rw [key (a, q.2) ⟨ha, hq'.2⟩, key (b, q.2) ⟨hb₂, hq'.2⟩]
        exact hm _ _ rfl e hab
      exact hmono.derivWithin_nonneg.trans_eq (((ContinuousLinearMap.fst ℝ ℝ
        ℝ).hasFDerivAt.comp_hasDerivAt q.1 hσd).hasDerivWithinAt.derivWithin hu)
    refine lt_of_le_of_ne h0 fun e' => one_ne_zero (congrArg Prod.fst (hd' q hq' (?_ :
      fderiv ℝ K' q ((1 : ℝ), (0 : ℝ)) = fderiv ℝ K' q 0)))
    have h2 : (fderiv ℝ σ q (1, 0)).2 = 0 :=
      hu.eq_deriv _ ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt q.1
        hσd).hasDerivWithinAt ((hasDerivWithinAt_const q.1 (Icc (0 : ℝ) 1) q.2).congr
          (fun x hx => hlevel (x, q.2) ⟨hx, hq'.2⟩ e) (hlevel q hq' e))
    rw [Diagram.fderiv_eq_of_eqOn_unitSquare (hK'.differentiable (by simp))
      ((hK.comp hσ).differentiable (by simp)) hKσ hq',
      fderiv_comp q (hK.differentiable (by simp) _) (hσ.differentiable (by simp) _),
      ContinuousLinearMap.comp_apply, show fderiv ℝ σ q (1, 0) = 0 from Prod.ext e'.symm h2,
      map_zero, map_zero]

variable {r : ℕ} [NeZero r] {S S' : DecoratedSurface r} {W : BordismB S.surface S'.surface}
  {T : CobordismGraph (S := S) (S' := S') W}

/-- An immersed square that is one coupon with a square of a ribbon graph differs from it by a
change of parameter that keeps the bases. -/
theorem exists_isBaseChange_of_isSameCoupon {g : ℝ × ℝ → W.carrier} {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) (hsq : unitSquare ⊆ U) (hg : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ g U)
    (hd : ∀ q ∈ unitSquare, Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ (2 + 1)) g q))
    (h : T.nhd.Nonempty) (c : Fin T.diagram.graph.coupons)
    (hs : IsSameCoupon (unitSquare.domRestrict g)
      (T.chart h ∘ unitSquare.domRestrict (T.diagram.plaque c))) :
    ∃ σ, IsBaseChange σ ∧ ∀ q ∈ unitSquare, g q = T.chart h (T.diagram.plaque c (σ q)) := by
  obtain ⟨ρ, hρ, hb⟩ := hs.symm
  have : IsManifold (𝓡∂ (2 + 1)) 1 W.carrier := IsManifold.of_le (n := ∞) (by simp)
  have hm : ∀ q ∈ unitSquare, T.diagram.plaque c q ∈ T.nhd := fun q hq =>
    T.support_subset_nhd ⟨Or.inr (mem_iUnion.2 ⟨c, mem_image_of_mem _ hq⟩),
      T.diagram.plaque_mem_openCube c q hq⟩
  have hld : ∀ p ∈ T.nhd,
      IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ (T.chart h) p := fun p hp =>
    Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint
      (Filter.eventually_of_mem (T.isOpen_nhd.mem_nhds hp) fun q hq =>
        (T.contMDiffOn_chart h).contMDiffAt (T.isOpen_nhd.mem_nhds hq))
      (T.bijective_mfderiv_chart h hp)
  have hopen : IsOpen (T.chart h '' T.nhd) := isOpen_iff_mem_nhds.2 <| by
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨Φ, hpΦ, he⟩ := hld p hp
    refine Filter.mem_of_superset ((Φ.toOpenPartialHomeomorph.isOpen_image_source_inter
      T.isOpen_nhd).mem_nhds ⟨p, ⟨hpΦ, hp⟩, (he hpΦ).symm⟩) ?_
    rintro _ ⟨q, ⟨hq, hq'⟩, rfl⟩
    exact ⟨q, hq', he hq⟩
  set V := U ∩ g ⁻¹' (T.chart h '' T.nhd)
  have hV : IsOpen V := hg.continuousOn.isOpen_inter_preimage hU hopen
  set G := invFunOn (T.chart h) T.nhd ∘ g
  have hGV : ∀ p ∈ V, G p ∈ T.nhd ∧ T.chart h (G p) = g p := fun p hp =>
    ⟨invFunOn_mem hp.2, invFunOn_eq hp.2⟩
  have hG : ∀ p ∈ V, ContDiffAt ℝ ∞ G p := by
    rintro p ⟨hp, q, hq, hqp⟩
    have hi := (Manifold.isLocalDiffeomorphAt_invFunOn T.isOpen_nhd (T.injOn_chart h) hq
      (hld q hq)).contMDiffAt
    rw [hqp] at hi
    exact contMDiffAt_iff_contDiffAt.1 (hi.comp p (hg.contMDiffAt (hU.mem_nhds hp)))
  have key : ∀ q (hq : q ∈ unitSquare), q ∈ V ∧ G q = T.diagram.plaque c (ρ ⟨q, hq⟩) :=
    fun q hq => by
    have e : g q = T.chart h (T.diagram.plaque c (ρ ⟨q, hq⟩)) := hρ ⟨q, hq⟩
    have hqV : q ∈ V := ⟨hsq hq, _, hm _ (ρ ⟨q, hq⟩).2, e.symm⟩
    exact ⟨hqV, T.injOn_chart h (hGV q hqV).1 (hm _ (ρ ⟨q, hq⟩).2) ((hGV q hqV).2.trans e)⟩
  obtain ⟨F, hF, hFe⟩ := exists_contDiff_eqOn_comp (f := fun q : ℝ × ℝ => (q.1, q.2, (0 : ℝ)))
    (θ := fun p => G (p.1, p.2.1)) (V := {p | (p.1, p.2.1) ∈ V})
    (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const))
    (hV.preimage (continuous_fst.prodMk (continuous_fst.comp continuous_snd)))
    (fun p hp => ((hG _ hp).comp p (contDiff_fst.prodMk
      (contDiff_fst.comp contDiff_snd)).contDiffAt).contDiffWithinAt) fun q hq => (key q hq).1
  have hFd : ∀ q ∈ unitSquare, Injective (fderiv ℝ F q) := fun q hq u v huv => hd q hq <| by
    have hu : UniqueDiffWithinAt ℝ unitSquare q := (UniqueDiffOn.prod uniqueDiffOn_Icc_zero_one
      uniqueDiffOn_Icc_zero_one) _ hq
    have hGd : DifferentiableAt ℝ G q := (hG q (key q hq).1).differentiableAt (by simp)
    have e : fderiv ℝ F q = fderiv ℝ G q := by
      rw [← (hF.differentiable (by simp) q).fderivWithin hu, ← hGd.fderivWithin hu]
      exact fderivWithin_congr hFe (hFe hq)
    have hc : mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ (2 + 1)) g q =
        mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ (2 + 1)) (T.chart h ∘ G) q :=
      (Filter.eventuallyEq_of_mem (hV.mem_nhds (key q hq).1) fun p hp =>
        (hGV p hp).2.symm).mfderiv_eq
    rw [hc, mfderiv_comp q (((T.contMDiffOn_chart h).contMDiffAt
      (T.isOpen_nhd.mem_nhds (hGV q (key q hq).1).1)).mdifferentiableAt (by simp))
      hGd.mdifferentiableAt, mfderiv_eq_fderiv, ← e]
    exact congrArg (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (T.chart h) (G q)) huv
  obtain ⟨σ, hσ, hσe⟩ := exists_isBaseChange_of_squares (T.diagram.plaque_contDiff c) hF
    (fun p hp q hq hpq => (T.diagram.plaque_injective c c p q hp hq hpq).2)
    (fun p hp => T.diagram.plaque_immersion c p hp) hFd
    ⟨ρ, fun q => (hFe q.2).trans (key q q.2).2, hb⟩
  refine ⟨σ, hσ, fun q hq => ?_⟩
  rw [← hσe q hq, hFe hq]
  exact (hGV _ (key q hq).1).2.symm

/-- The half turn of the square is a bijection. -/
theorem bijOn_rectTurn : BijOn Canon.rectTurn (Icc (0 : ℝ × ℝ) 1) (Icc 0 1) :=
  InvOn.bijOn ⟨fun q _ => Canon.rectTurn_rectTurn q, fun q _ => Canon.rectTurn_rectTurn q⟩
    Canon.mapsTo_rectTurn Canon.mapsTo_rectTurn

/-- A change of parameter along horizontal lines stays one after the square is turned. -/
theorem isLevelChange_turn {ρ : ℝ × ℝ → ℝ × ℝ} (h : IsLevelChange ρ) :
    IsLevelChange (Canon.rectTurn ∘ ρ ∘ Canon.rectTurn) where
  contDiff := Canon.contDiff_rectTurn.comp (h.contDiff.comp Canon.contDiff_rectTurn)
  bijOn := bijOn_rectTurn.comp (h.bijOn.comp bijOn_rectTurn)
  level q hq := by
    show 1 - (ρ (Canon.rectTurn q)).2 = q.2
    rw [h.level _ (Canon.mapsTo_rectTurn hq)]
    exact sub_sub_cancel 1 q.2
  side q hq hs := by
    show Canon.rectTurn (ρ (Canon.rectTurn q)) = q
    rw [h.side _ (Canon.mapsTo_rectTurn hq), Canon.rectTurn_rectTurn]
    rcases hs with hs | hs <;> simp [Canon.rectTurn, hs]
  pos q hq := by
    have hd : ∀ q, HasFDerivAt Canon.rectTurn (-ContinuousLinearMap.id ℝ (ℝ × ℝ)) q := fun q =>
      ((hasFDerivAt_id q).const_sub 1)
    have h1 := (hd (ρ (Canon.rectTurn q))).comp q
      (((h.contDiff.differentiable (by simp) (Canon.rectTurn q)).hasFDerivAt).comp q (hd q))
    rw [h1.fderiv]
    have := h.pos _ (Canon.mapsTo_rectTurn hq)
    simpa using this

variable {R R' : DecoratedSurface r} {W' : BordismB R.surface R'.surface}
  {T' : CobordismGraph (S := R) (S' := R') W'}

/-- A turned square of one ribbon graph that is one coupon with a square of another differs from it
by a change of parameter that keeps the bases. -/
theorem exists_isBaseChange_turned (ψ : W.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ W'.carrier)
    (h : T.nhd.Nonempty) (h' : T'.nhd.Nonempty) (c : Fin T.diagram.graph.coupons)
    (c' : Fin T'.diagram.graph.coupons)
    (hs : IsSameCoupon (ψ ∘ (T.chart h ∘ unitSquare.domRestrict (T.diagram.plaque c)) ∘
        halfTurn)
      (T'.chart h' ∘ unitSquare.domRestrict (T'.diagram.plaque c'))) :
    ∃ σ, IsBaseChange σ ∧ ∀ q ∈ unitSquare,
      ψ (T.chart h (T.diagram.plaque c (Canon.rectTurn q))) =
        T'.chart h' (T'.diagram.plaque c' (σ q)) := by
  have hsq : unitSquare = Icc (0 : ℝ × ℝ) 1 := (Icc_prod_eq (0 : ℝ × ℝ) 1).symm
  have hc : ContDiff ℝ ∞ (T.diagram.plaque c ∘ Canon.rectTurn) :=
    (T.diagram.plaque_contDiff c).comp Canon.contDiff_rectTurn
  have hm : ∀ q ∈ unitSquare, T.diagram.plaque c (Canon.rectTurn q) ∈ T.nhd := fun q hq => by
    have hq' : Canon.rectTurn q ∈ unitSquare :=
      hsq.superset (Canon.mapsTo_rectTurn (hsq.subset hq))
    exact T.support_subset_nhd ⟨Or.inr (mem_iUnion.2 ⟨c, mem_image_of_mem _ hq'⟩),
      T.diagram.plaque_mem_openCube c _ hq'⟩
  refine exists_isBaseChange_of_isSameCoupon
    (g := fun q => ψ (T.chart h (T.diagram.plaque c (Canon.rectTurn q))))
    (T.isOpen_nhd.preimage hc.continuous) hm ?_ (fun q hq => ?_) h' c' hs
  · exact ψ.contMDiff.comp_contMDiffOn ((T.contMDiffOn_chart h).comp hc.contMDiff.contMDiffOn
      fun q hq => hq)
  · have hch : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (T.chart h)
        (T.diagram.plaque c (Canon.rectTurn q)) :=
      ((T.contMDiffOn_chart h).contMDiffAt (T.isOpen_nhd.mem_nhds (hm q hq))).mdifferentiableAt
        (by simp)
    have hcd := hc.differentiable (by simp) q
    have ht : HasFDerivAt Canon.rectTurn (-ContinuousLinearMap.id ℝ (ℝ × ℝ)) q :=
      (hasFDerivAt_id q).const_sub 1
    have e : mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ (2 + 1))
        (ψ ∘ T.chart h ∘ T.diagram.plaque c ∘ Canon.rectTurn) q = _ :=
      mfderiv_comp q (ψ.mdifferentiable (by simp) _) (hch.comp q hcd.mdifferentiableAt)
    rw [mfderiv_comp q hch hcd.mdifferentiableAt, mfderiv_eq_fderiv, fderiv_comp q
      ((T.diagram.plaque_contDiff c).differentiable (by simp) _) ht.differentiableAt,
      ht.fderiv] at e
    intro u v huv
    have huv' := (DFunLike.congr_fun e u).symm.trans (huv.trans (DFunLike.congr_fun e v))
    exact neg_injective (T.diagram.plaque_immersion c _
      (hsq.superset (Canon.mapsTo_rectTurn (hsq.subset hq)))
      ((T.bijective_mfderiv_chart h (hm q hq)).injective
        ((ψ.mfderivToContinuousLinearEquiv (by simp) _).injective huv')))

end Links5

end
