/-
State sums of tangles of framed curves through the same points.
-/
import Canon.Lemmas.Links5.Proofs.StatedTangle.Reframe
import Canon.Other.Proofs.Lemmas.Skein.GoodPosition.SameShadow
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.Lift.StepInvariant
import Mathlib.LinearAlgebra.PiTensorProduct.Finsupp

/-!
# State sums of tangles with the same curves

A surface is cut into pieces.  The sum of a function of the isotopy classes of the stated tangles in
the pieces over the compatible states of a tangle of framed curves does not change when the framing
of the tangle is changed.

## Main results

* `Links5.sum_eq_of_isPreimage`: the sum does not depend on the inverse image.
* `Links5.sum_eq_of_isBeside`: the sum does not depend on the framing.
-/

open Set Canon Function
open Canon.Skein
open scoped Manifold ContDiff Topology

noncomputable section

namespace Links5

variable {S : MarkedSurface} {G : SurfaceGluing S} {N : Type*} [AddCommMonoid N]

/-- The sum of a function of the isotopy classes of the pieces over the compatible states does not
depend on the inverse image. -/
theorem sum_eq_of_isPreimage (f : (∀ k, TangleClass (G.piece k).punctured) → N)
    {α : StatedTangle S.punctured} {β β' : ∀ k, Tangle (G.piece k).punctured}
    (h : G.IsPreimage α.toTangle β) (h' : G.IsPreimage α.toTangle β') :
    ∑ s ∈ G.compatibleStates α β, f (fun k => TangleClass.mk ⟨β k, s k⟩) =
      ∑ s ∈ G.compatibleStates α β', f fun k => TangleClass.mk ⟨β' k, s k⟩ := by
  classical
  have key := congrArg (PiTensorProduct.ofFinsuppEquiv' (R := ℤ)) (G.stateValue_eq_of_isPreimage
    (fun k a => Finsupp.single (TangleClass.mk a) (1 : ℤ))
    (fun k a b hab => congrArg (Finsupp.single · (1 : ℤ)) (Quotient.sound hab)) h h')
  simp only [SurfaceGluing.stateValue, map_sum, PiTensorProduct.ofFinsuppEquiv'_tprod_single,
    Finset.prod_const_one] at key
  have hc : (G.compatibleStates α β).val.map (fun s k => TangleClass.mk ⟨β k, s k⟩) =
      (G.compatibleStates α β').val.map fun s k => TangleClass.mk ⟨β' k, s k⟩ := by
    refine Multiset.ext.2 fun d => ?_
    have := DFunLike.congr_fun key d
    simp only [Finsupp.finsetSum_apply, Finsupp.single_apply, Finset.sum_boole, Nat.cast_inj,
      eq_comm (b := d)] at this
    rw [Multiset.count_map, Multiset.count_map]
    exact this
  have := congrArg (fun m => (m.map f).sum) hc
  rwa [Multiset.map_map, Multiset.map_map] at this

variable {ι : Type*} {b : ι → LevelBand S.punctured}

/-- Along a family of admissible tangles through the same points the sums over the compatible states
are constant. -/
theorem sum_eq_of_family (hb : Pairwise (Disjoint on fun e => (b e).range))
    (hcuts : ∀ x, (∀ e, x ∉ (b e).strip 0 0) → x ∈ G.offCut)
    (hline : ∀ e, ∀ x ∈ (b e).strip 0 0, x ∉ G.offCut)
    (hedge : ∀ (k : Fin G.numPieces) (x y : (G.piece k).punctured), SameBoundaryEdge x y →
      G.proj k x = G.proj k y → G.proj k x ∉ G.offCut → x = y)
    {n m : ℕ} {Γ : Fin n ⊕ Fin m → ℝ × ℝ → FramedPoint S.punctured}
    (hΓ : ∀ c, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) thickeningModel.tangent ∞ (Γ c) (univ ×ˢ times c))
    (hT : ∀ x, IsTangle fun c s => Γ c (x, s))
    (hadm : ∀ x, IsAdmissible b (fun _ => 0) fun c s => Γ c (x, s))
    (hcore : ∀ c x y, ∀ t ∈ times c, (Γ c (x, t)).proj = (Γ c (y, t)).proj)
    (σ : Fin m × Bool → ℤˣ) (f : (∀ k, TangleClass (G.piece k).punctured) → N) {x₀ x₁ : ℝ}
    {β₀ β₁ : ∀ k, Tangle (G.piece k).punctured}
    (h₀ : G.IsPreimage (StatedTangle.ofStrands (fun c s => Γ c (x₀, s)) (hT x₀) σ).toTangle β₀)
    (h₁ : G.IsPreimage (StatedTangle.ofStrands (fun c s => Γ c (x₁, s)) (hT x₁) σ).toTangle β₁) :
    ∑ s ∈ G.compatibleStates (StatedTangle.ofStrands (fun c s => Γ c (x₀, s)) (hT x₀) σ) β₀,
        f (fun k => TangleClass.mk ⟨β₀ k, s k⟩) =
      ∑ s ∈ G.compatibleStates (StatedTangle.ofStrands (fun c s => Γ c (x₁, s)) (hT x₁) σ) β₁,
        f fun k => TangleClass.mk ⟨β₁ k, s k⟩ := by
  classical
  set M := fun x => StatedTangle.ofStrands (fun c s => Γ c (x, s)) (hT x) σ
  have hex : ∀ x, ∃ β, G.IsPreimage (M x).toTangle β := fun x =>
    exists_isPreimage_of_isAdmissible hb hcuts hedge
      (by rw [StatedTangle.strands_ofStrands]; exact hadm x)
  choose B hB using hex
  let v := fun x => ∑ s ∈ G.compatibleStates (M x) (B x), f fun k => TangleClass.mk ⟨B x k, s k⟩
  suffices h : IsLocallyConstant v from (sum_eq_of_isPreimage f h₀ (hB x₀)).trans
    ((h.apply_eq_of_preconnectedSpace x₀ x₁).trans (sum_eq_of_isPreimage f (hB x₁) h₁))
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun x₀ => ?_
  obtain ⟨V, hV, hVc, hx₀, P, hP, hnone, hseg⟩ :=
    exists_segment_motion hb hcuts hline hΓ hT hadm x₀
  obtain ⟨n', m', D, hD, hpre⟩ := exists_preimage_family hb hcuts hedge hΓ hT hadm hV
    hVc hx₀ (fun j => (hP j).1) hnone hseg
  choose hDT hpre using hpre
  filter_upwards [hV.mem_nhds hx₀] with x₁ hx₁
  refine (sum_eq_of_isPreimage f (hB x₁) (hpre x₁ hx₁)).trans
    (Eq.trans ?_ (sum_eq_of_isPreimage f (hpre x₀ hx₀) (hB x₀)))
  -- the ends of the pieces do not move
  have hend : ∀ k (p : Fin (m' k) × Bool), (D k (.inr p.1) (x₁, endTime p.2)).proj =
      (D k (.inr p.1) (x₀, endTime p.2)).proj := fun k p => by
    have hE : (range fun q : Fin (m' k) × Bool =>
      (D k (.inr q.1) (x₀, endTime q.2)).proj).Finite := finite_range _
    refine hVc.isPreconnected.constant_of_mapsTo hE.isDiscrete
      (f := fun x => (D k (.inr p.1) (x, endTime p.2)).proj) ?_ (fun x hx => ?_) hx₁ hx₀
    · exact (FiberBundle.continuous_proj (EuclideanSpace ℝ (Fin 2) × ℝ) _).comp_continuousOn
        ((hD k (.inr p.1)).continuousOn.comp (by fun_prop) fun x hx => ⟨hx, endTime_mem p.2⟩)
    · set q := D k (.inr p.1) (x, endTime p.2)
      have hq : q ∈ ((hDT x hx k).tangle).support :=
        Tangle.endPoint_mem_support (hDT x hx k).tangle p
      rw [hpre x hx k] at hq
      obtain ⟨c, t, ht, hw⟩ := exists_of_mem_support hq
      rw [(hT x).strands_tangle] at hw
      have hqw : G.thickProj k q.proj = (Γ c (x₀, t)).proj :=
        (congrArg (·.proj) hw).symm.trans (hcore c x x₀ t ht)
      obtain ⟨r, hr, hr'⟩ := SurfaceGluing.exists_framedProj_eq_over (Γ c (x₀, t)) k q.proj.1
        (congrArg Prod.fst hqw)
      have hrs : r ∈ ((hDT x₀ hx₀ k).tangle).support := by
        rw [hpre x₀ hx₀ k, mem_preimage, hr']
        have := strands_mem_support (T := (hT x₀).tangle) ht
        rwa [(hT x₀).strands_tangle] at this
      obtain ⟨e, he⟩ := Tangle.exists_endPoint_of_mem_support _ hrs (by
        rw [hr]
        exact (hDT x hx k).end_boundary p.1 p.2)
      refine ⟨e, (congrArg (·.proj) he).trans (hr.trans ?_)⟩
      exact Prod.ext rfl (congrArg Prod.snd hqw).symm
  refine Finset.sum_congr (Finset.filter_congr fun s _ => ?_) fun s _ =>
    congrArg f (funext fun k => ?_)
  · have h1 : ∀ k (p : Fin (m' k) × Bool), ((hDT x₁ hx₁ k).tangle.endPoint p).proj =
        ((hDT x₀ hx₀ k).tangle.endPoint p).proj := hend
    have h2 : ∀ q : Fin m × Bool, ((M x₁).endPoint q).proj = ((M x₀).endPoint q).proj :=
      fun q => hcore _ _ _ _ (endTime_mem q.2)
    exact and_congr
      (forall_congr' fun k => forall_congr' fun p => forall_congr' fun k' => forall_congr' fun p' =>
        imp_congr_left (Eq.congr (congrArg _ (h1 k p)) (congrArg _ (h1 k' p'))))
      (forall_congr' fun k => forall_congr' fun p => forall_congr' fun q =>
        imp_congr_left (Eq.congr (congrArg _ (h1 k p)) (h2 q)))
  · let ρ : ℝ → ℝ := fun s => x₁ + Real.smoothTransition s * (x₀ - x₁)
    have hρ : ContDiff ℝ ∞ ρ :=
      contDiff_const.add (Real.smoothTransition.contDiff.mul contDiff_const)
    have hρV : ∀ s, ρ s ∈ V := fun s => hVc.add_smul_sub_mem hx₁ hx₀
      ⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩
    have hq : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ fun p : ℝ × ℝ => (ρ p.1, p.2) :=
      ((hρ.comp contDiff_fst).prodMk contDiff_snd).contMDiff
    have hs : ∀ c, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) thickeningModel.tangent ∞
        (fun p : ℝ × ℝ => D k c (ρ p.1, p.2)) (univ ×ˢ times c) := fun c =>
      (hD k c).comp hq.contMDiffOn fun p hp => mk_mem_prod (hρV p.1) hp.2
    have h0 : ρ 0 = x₁ := by simp [ρ, Real.smoothTransition.zero]
    have h1 : ρ 1 = x₀ := by simp [ρ, Real.smoothTransition.one]
    exact Quotient.sound (.rel _ _ ⟨Equiv.refl _, fun _ => false,
      ⟨Equiv.refl _, fun _ => false, fun i p => D k (.inl i) (ρ p.1, p.2),
        fun i p => D k (.inr i) (ρ p.1, p.2),
        fun i => contMDiffOn_univ.1 ((hs (.inl i)).mono (by simp [times])),
        fun i => hs (.inr i), fun x => hDT (ρ x) (hρV x) k,
        fun i t => congrArg (fun x => D k (.inl i) (x, t)) h0,
        fun i t _ => congrArg (fun x => D k (.inr i) (x, t)) h0,
        fun i t => congrArg (fun x => D k (.inl i) (x, t)) h1,
        fun i t _ => congrArg (fun x => D k (.inr i) (x, t)) h1⟩,
      fun i b => congrArg (fun b => s k (i, b)) (Bool.false_xor b)⟩)

/-- **Changes of the framing.**  The sums over the compatible states agree for two tangles with the
same curves and states when the framing of the one can be moved straight to that of the other
without becoming tangent. -/
theorem sum_eq_of_isBeside {T : IdealTriangulation S} {Tp : ∀ k, IdealTriangulation (G.piece k)}
    {π : ∀ k, Fin (Tp k).numEdges → Fin T.numEdges} (h : G.IsCompatible T Tp π) {n m : ℕ}
    {loop loop' : Fin n → ℝ → FramedPoint S.punctured}
    {arc arc' : Fin m → ℝ → FramedPoint S.punctured} (hT : IsTangleBand loop arc)
    (hT' : IsTangleBand loop' arc') (hl : ∀ i t, (loop' i t).proj = (loop i t).proj)
    (ha : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, (arc' j t).proj = (arc j t).proj)
    (hls : ∀ i t, IsBeside (curveVelocity thickeningModel (fun u => (loop i u).proj) t)
      (loop i t).vector (loop' i t).vector)
    (has : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, IsBeside (arcVelocity (fun u => (arc j u).proj) t)
      (arc j t).vector (arc' j t).vector) (σ : Fin m × Bool → ℤˣ)
    (f : (∀ k, TangleClass (G.piece k).punctured) → N)
    {β β' : ∀ k, Tangle (G.piece k).punctured} (hβ : G.IsPreimage ⟨n, m, loop, arc, hT⟩ β)
    (hβ' : G.IsPreimage ⟨n, m, loop', arc', hT'⟩ β') :
    ∑ s ∈ G.compatibleStates ⟨⟨n, m, loop, arc, hT⟩, σ⟩ β, f (fun k => TangleClass.mk ⟨β k, s k⟩) =
      ∑ s ∈ G.compatibleStates ⟨⟨n, m, loop', arc', hT'⟩, σ⟩ β',
        f fun k => TangleClass.mk ⟨β' k, s k⟩ := by
  obtain ⟨b, hb, hzero⟩ := G.exists_levelBands
  have hcuts := SurfaceGluing.mem_offCut_of_cutBands hzero
  have hedge : ∀ (k : Fin G.numPieces) (x y : (G.piece k).punctured), SameBoundaryEdge x y →
      G.proj k x = G.proj k y → G.proj k x ∉ G.offCut → x = y :=
    fun k x y hs hp hc => h.eq_of_sameBoundaryEdge hs hp hc
  have hadm : ∀ {T : Tangle S.punctured} {β}, G.IsPreimage T β →
      IsAdmissible b (fun _ => 0) T.strands := fun hβ =>
    isAdmissible_of_isPreimage hb hcuts (fun c => ⟨c, (hzero c).subset⟩)
      (fun k x c y hx hxc hy => h.exists_sameBoundaryEdge_over hx hxc hy) hβ
  obtain ⟨Γ, hΓ, hΓT, h0, h1, hp, hu⟩ := exists_family_of_isBeside hT hT' hl ha hls has
  let M := fun x => StatedTangle.ofStrands (fun c s => Γ c (x, s)) (hΓT x) σ
  have key : ∀ {x : ℝ} {loop' : Fin n → ℝ → FramedPoint S.punctured}
      {arc' : Fin m → ℝ → FramedPoint S.punctured} (hT' : IsTangleBand loop' arc') {γ},
      (∀ k, ∀ t ∈ times k, Γ k (x, t) = Sum.elim loop' arc' k t) →
      G.IsPreimage ⟨n, m, loop', arc', hT'⟩ γ → G.IsPreimage (M x).toTangle γ ∧
        G.compatibleStates (M x) γ = G.compatibleStates ⟨⟨n, m, loop', arc', hT'⟩, σ⟩ γ := by
    intro x loop' arc' hT' γ e hγ
    have hs : (M x).toTangle.support = (⟨n, m, loop', arc', hT'⟩ : Tangle S.punctured).support := by
      ext w
      rw [Tangle.mem_support_iff_strands, Tangle.mem_support_iff_strands]
      refine exists_congr fun k => exists_congr fun t => and_congr_right fun ht => ?_
      have := e k t ht
      rcases k with i | j <;> exact Eq.congr this rfl
    have he : (M x).statedEnds =
        (⟨⟨n, m, loop', arc', hT'⟩, σ⟩ : StatedTangle S.punctured).statedEnds :=
      congrArg range (funext fun p => congrArg (fun w => (w.proj, σ p))
        (e (.inr p.1) _ (endTime_mem p.2)))
    exact ⟨fun k => (hγ k).trans (by rw [hs]),
      SurfaceGluing.compatibleStates_eq_of_statedEnds_eq he γ⟩
  obtain ⟨h0, e0⟩ := key hT (fun k t _ => h0 k t) hβ
  obtain ⟨h1, e1⟩ := key hT' h1 hβ'
  rw [← e0, ← e1]
  refine sum_eq_of_family hb hcuts (fun c x hx hoff => hoff c ((hzero c).subset hx)) hedge hΓ hΓT
    (fun x e => (hadm hβ e).of_proj_eq hT (fun k t _ => ?_) fun k t ht hm => ?_)
    (fun k x y t _ => (hp k x t).trans (hp k y t).symm) σ f h0 h1
  · rcases k with i | j <;> exact hp _ x t
  · have h2 := (hadm hβ e).upright k t ht hm
    have h3 := (hadm hβ' e).upright k t ht
    rcases k with i | j
    · exact hu _ x t h2 (h3 (hl i t ▸ hm))
    · exact hu _ x t h2 (h3 (ha j t ht ▸ hm))

end Links5
