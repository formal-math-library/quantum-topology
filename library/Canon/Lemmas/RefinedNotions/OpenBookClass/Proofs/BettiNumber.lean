/-
The first Betti number of an open book from which a twist is removed.
-/
import Canon.Lemmas.CassonGordon.SliceExterior.BlownUpTube
import Canon.Lemmas.FloerTheory.NegativeDefinite.Keep.Filling
import Canon.Lemmas.RefinedNotions.OpenBookClass.CoreTube
import Canon.Lemmas.FurtherProofs.InstantonKnot.Values.Proofs.InfiniteOrder
import Canon.Lemmas.SeibergWitten.TorsionSide.GeometricSystem.EndShrink

/-!
# The first Betti number after a twist is removed

If the core of an annulus of a page has infinite order once the twist of the annulus is removed,
then the twist lowers the first Betti number: it makes the meridian of the core a meridian plus or
minus a parallel, and only the meridian has finite order in the complement.

## Main results

* `RefinedNotions.OpenBookClass.finrank_integralH1_lt`
-/

open Set Function Topology Manifold Module SingularHomology SeibergWitten.TorsionSide
open FurtherProofs.ContactClass Knot
open scoped Manifold ContDiff Real

noncomputable section

namespace RefinedNotions.OpenBookClass

section Piece

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [SecondCountableTopology M]
  {K : Link (𝓡 3) M 1} (S : Tube K) (o : Manifold.Orientation (𝓡 3) M) (σ : EndProfile)

/-- The complement of a knot, compressed off a solid torus about the knot. -/
def offTube : C((linkPiece S o).carrier, M) :=
  (Drilling.linkPiece S o).incl.comp ((linkPiece S o).shrinkEnd (0 : Fin 1) σ)

/-- The compressed complement is that of the solid torus. -/
theorem range_offTube :
    range (offTube S o σ) = (S 0 '' {p | ‖p.2‖ ≤ Real.exp (-σ.bound)})ᶜ := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩ ⟨⟨t, w⟩, hw, he⟩
    have h1 := ((linkPiece S o).range_shrinkEnd (0 : Fin 1) σ).le (mem_range_self y)
    have hw0 : w ≠ 0 := by
      rintro rfl
      exact ((linkPiece S o).shrinkEnd (0 : Fin 1) σ y).2
        (mem_iUnion.2 ⟨0, t, (S.core 0 t).symm.trans he⟩)
    obtain ⟨p, hp, hp'⟩ := (image_punctMap S 0 fun s => σ.bound ≤ s).ge ⟨(t, w), ⟨hw0, by
      rw [le_neg]
      exact (Real.log_le_iff_le_exp (norm_pos_iff.2 hw0)).2 hw⟩, he⟩
    exact h1 ⟨p, hp, Subtype.ext hp'⟩
  · intro hx
    have hxK : x ∈ K.complement := (K.mem_complement x).2 fun i t hi => hx ⟨(t, 0), by
      rw [mem_ofPred_eq, norm_zero]
      positivity, by rw [S.core, ← hi, Subsingleton.elim i 0]⟩
    let x' : (linkPiece S o).carrier := ⟨x, hxK⟩
    have h1 : x' ∈ range ((linkPiece S o).shrinkEnd (0 : Fin 1) σ) := by
      refine ((linkPiece S o).range_shrinkEnd (0 : Fin 1) σ).ge ?_
      rintro ⟨p, hp, hp'⟩
      refine hx ⟨(Complex.arg p.1.1, Real.exp (-p.2) • (p.1.2 : ℂ)), ?_, congrArg Subtype.val hp'⟩
      rw [mem_ofPred_eq, norm_exp_smul]
      exact Real.exp_le_exp.2 (neg_le_neg hp)
    obtain ⟨y, hy⟩ := h1
    exact ⟨y, congrArg Subtype.val hy⟩

/-- The compressed complement is open and embedded. -/
theorem isOpenEmbedding_offTube : IsOpenEmbedding (offTube S o σ) :=
  (Drilling.linkPiece S o).isOpenEmbedding_incl.comp
    ((linkPiece S o).isOpenEmbedding_shrinkEnd (0 : Fin 1) σ)

/-- The compressed complement is smooth, as is its inverse. -/
theorem isLocalDiffeomorph_offTube : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (offTube S o σ) := fun x =>
  IsLocalDiffeomorphAt.comp (𝓡 3) M ((linkPiece S o).isLocalDiffeomorph_shrinkEnd (0 : Fin 1) σ x)
    ((Drilling.linkPiece S o).isLocalDiffeomorph_incl _)

/-- The torus about the knot does not move. -/
theorem offTube_torus (q : Torus) :
    offTube S o σ ((linkPiece S o).torus (0 : Fin 1) q) = S 0 (Complex.arg q.1, q.2) := by
  have h1 := (linkPiece S o).shrinkEnd_torusEnd (0 : Fin 1) σ (q, 0)
  rw [σ.apply_of_nonpos 0 le_rfl] at h1
  refine (congrArg Subtype.val h1).trans (congrArg (S 0) (Prod.ext rfl ?_))
  simp

/-- The core of a solid torus. -/
def coreCurve : C(Circle, M) := ((TorusTubes.ofTube S o).tube 0).comp (zeroSection Circle ℂ)

/-- If the core has infinite order, then some homomorphism of the homology of the complement tells
how often a curve on the torus runs along the core. -/
theorem exists_hom_torus
    (hS : ¬IsOfFinAddOrder (integralH1.map (coreCurve S o) integralH1.circleGenerator)) :
    ∃ F : integralH1 (linkPiece S o).carrier →+ ℤ, ∀ γ : C(Circle, Torus),
      F (integralH1.map ((linkPiece S o).torus (0 : Fin 1))
        (integralH1.map γ integralH1.circleGenerator)) = 0 ↔
          Circle.degree (ContinuousMap.fst.comp γ) = 0 := by
  have h1 : (closedPiece o).classMap (integralH1.map (coreCurve S o)
      integralH1.circleGenerator) ≠ 0 := mt (QuotientAddGroup.eq_zero_iff _).1 hS
  have := (closedPiece o).finite_integralH1
  obtain ⟨G, hG⟩ := not_forall.1 (mt (Module.forall_dual_apply_eq_zero_iff ℤ _).1 h1)
  let F : integralH1 M →+ ℤ := G.toAddMonoidHom.comp (closedPiece o).classMap
  have hF : F (integralH1.map (coreCurve S o) integralH1.circleGenerator) ≠ 0 := hG
  let t : C(Circle × ℂ, M) := (TorusTubes.ofTube S o).tube 0
  let i : C((linkPiece S o).carrier, M) := (Drilling.linkPiece S o).incl
  refine ⟨F.comp (integralH1.map i).toAddMonoidHom, fun γ => ?_⟩
  let g : C(Circle, Circle × ℂ) := ⟨fun u => ((γ u).1, ((γ u).2 : ℂ)), by fun_prop⟩
  have h2 : (i.comp ((linkPiece S o).torus (0 : Fin 1))).comp γ = t.comp g :=
    ContinuousMap.ext fun u => congrArg (S 0) (Prod.ext rfl (by simp [g, zeroSection]))
  have h3 : integralH1.map i (integralH1.map ((linkPiece S o).torus (0 : Fin 1))
      (integralH1.map γ integralH1.circleGenerator)) = integralH1.map (coreCurve S o)
        (integralH1.map (ContinuousMap.fst.comp γ) integralH1.circleGenerator) := by
    rw [← integralH1.map_comp_apply, ← integralH1.map_comp_apply, ← integralH1.map_comp_apply]
    exact (congrArg (fun f => integralH1.map f integralH1.circleGenerator) h2).trans
      (congrArg (fun f => f integralH1.circleGenerator) (integralH1.map_eq_of_homotopic
        ((ContinuousMap.Homotopic.refl t).comp (homotopic_zeroSection g))))
  have h4 : F (integralH1.map i (integralH1.map ((linkPiece S o).torus (0 : Fin 1))
      (integralH1.map γ integralH1.circleGenerator))) = 0 ↔ F (integralH1.map (coreCurve S o)
        (integralH1.map (ContinuousMap.fst.comp γ) integralH1.circleGenerator)) = 0 := by rw [h3]
  refine h4.trans ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨k, hk⟩ := integralH1.exists_zsmul_circleGenerator
      (integralH1.map (ContinuousMap.fst.comp γ) integralH1.circleGenerator)
    rw [hk, map_zsmul, map_zsmul, smul_eq_mul, mul_eq_zero, or_iff_left hF] at h
    exact CassonGordon.degree_eq_zero_of_map_circleGenerator_eq_zero (by rw [hk, h, zero_smul])
  · obtain ⟨z, hz⟩ := Circle.degree_eq_zero_iff_nullhomotopic.1 h
    rw [integralH1.map_eq_zero_of_homotopic_const hz, LinearMap.zero_apply, map_zero, map_zero]

/-- If the core has infinite order, then the meridian has finite order in the complement. -/
theorem linkMeridian_eq_zero [PathConnectedSpace M]
    (hS : ¬IsOfFinAddOrder (integralH1.map (coreCurve S o) integralH1.circleGenerator)) :
    linkMeridian S o 0 = 0 := by
  have := pathConnectedSpace_linkPiece S o
  have := (linkPiece S o).finite_integralH1
  have : Subsingleton (Fin (linkPiece S o).numEnds) := inferInstanceAs (Subsingleton (Fin 1))
  obtain ⟨F, hF⟩ := exists_hom_torus S o hS
  by_contra h
  obtain ⟨G, hG⟩ := not_forall.1 (mt (Module.forall_dual_apply_eq_zero_iff ℤ _).1 h)
  have h1 := FurtherProofs.InstantonKnot.hom_torus_mul_hom_torus (linkPiece S o) (0 : Fin 1)
    ((Int.castAddHom ℚ).comp F)
    ((Int.castAddHom ℚ).comp (G.toAddMonoidHom.comp (linkPiece S o).classMap))
    (integralH1.map meridianCurve integralH1.circleGenerator)
    (integralH1.map parallelCurve integralH1.circleGenerator)
  have h2 := (hF meridianCurve).2 (Circle.degree_const 1)
  have h3 := mt (hF parallelCurve).1 (by
    rw [show ContinuousMap.fst.comp parallelCurve = ContinuousMap.id Circle from rfl,
      Circle.degree_id]
    exact one_ne_zero)
  exact mul_ne_zero (Int.cast_ne_zero (α := ℚ).2 h3) (Int.cast_ne_zero.2 hG)
    (h1.symm.trans (mul_eq_zero_of_left (congrArg (Int.cast (R := ℚ)) h2) _))

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N] [SecondCountableTopology N]
  {K' : Link (𝓡 3) N 1} (S' : Tube K') (o' : Manifold.Orientation (𝓡 3) N)
  {ι : M → N} (hι : Bijective ι)
  (hloc : ∀ q ∉ S 0 '' {p | ‖p.2‖ ≤ 1 / 2}, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ ι q)
  (himage : ∀ r, 1 / 2 ≤ r → ∀ q, ι q ∈ S' 0 '' {p | ‖p.2‖ ≤ r} ↔ q ∈ S 0 '' {p | ‖p.2‖ ≤ r})

include hι hloc himage in
/-- **The complements of two knots** with the same complements of solid tori. -/
theorem exists_homeomorph : ∃ e : (linkPiece S o).carrier ≃ₜ (linkPiece S' o').carrier,
    ∀ x, offTube S' o' σ (e x) = ι (offTube S o σ x) := by
  have hσ : 1 / 2 ≤ Real.exp (-σ.bound) := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (Real.exp_pos _) ((Real.le_log_iff_exp_le two_pos).1 σ.bound_le)
  have hx (x : (linkPiece S o).carrier) :
      offTube S o σ x ∉ S 0 '' {p | ‖p.2‖ ≤ Real.exp (-σ.bound)} :=
    (range_offTube S o σ).le (mem_range_self x)
  have hd : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (ι ∘ offTube S o σ) := fun x =>
    IsLocalDiffeomorphAt.comp (𝓡 3) N (isLocalDiffeomorph_offTube S o σ x)
      (hloc _ fun hc => hx x (image_mono (fun p hp => hp.trans hσ) hc))
  have hf : IsOpenEmbedding (ι ∘ offTube S o σ) :=
    hd.isOpenEmbedding' (hι.1.comp (isOpenEmbedding_offTube S o σ).injective)
  have hr : range (ι ∘ offTube S o σ) = range (offTube S' o' σ) := by
    rw [range_comp, range_offTube, range_offTube]
    ext y
    obtain ⟨q, rfl⟩ := hι.2 y
    rw [hι.1.mem_set_image]
    exact not_congr (himage _ hσ q).symm
  let e := (isOpenEmbedding_offTube S' o' σ).isEmbedding.toHomeomorph
  exact ⟨hf.isEmbedding.toHomeomorph.trans ((Homeomorph.setCongr hr).trans e.symm),
    fun x => congrArg Subtype.val (e.apply_symm_apply _)⟩

include o hι hloc himage in
/-- **The first Betti number after a twist along a knot of infinite order.** -/
theorem finrank_integralH1_lt_of_twist [PathConnectedSpace M] [PathConnectedSpace N]
    {κ : C(Circle, Circle)} (hκ : Circle.degree κ ≠ 0)
    (htorus : ∀ θ : Circle, ∃ s : ℝ, κ θ = Circle.exp s ∧ ι (S 0 (0, θ)) = S' 0 (s, θ))
    (hS : ¬IsOfFinAddOrder (integralH1.map (coreCurve S' o') integralH1.circleGenerator)) :
    finrank ℤ (integralH1 M) < finrank ℤ (integralH1 N) := by
  have := pathConnectedSpace_linkPiece S o
  have := pathConnectedSpace_linkPiece S' o'
  obtain ⟨σ⟩ := EndProfile.nonempty
  obtain ⟨e, he⟩ := exists_homeomorph S o σ S' o' hι hloc himage
  obtain ⟨F, hF⟩ := exists_hom_torus S' o' hS
  let e' : C((linkPiece S o).carrier, (linkPiece S' o').carrier) := e
  let γ : C(Circle, Torus) := ⟨fun θ => (κ θ, θ), by fun_prop⟩
  have h1 : (e'.comp ((linkPiece S o).torus (0 : Fin 1))).comp meridianCurve =
      ((linkPiece S' o').torus (0 : Fin 1)).comp γ := by
    refine ContinuousMap.ext fun θ => (isOpenEmbedding_offTube S' o' σ).injective ?_
    obtain ⟨s, hs, hs'⟩ := htorus θ
    refine (he _).trans ((congrArg ι (offTube_torus S o σ (1, θ))).trans
      (Eq.trans ?_ (offTube_torus S' o' σ (κ θ, θ)).symm))
    rw [hs, S'.apply_arg_exp, ← hs', Circle.coe_one, Complex.arg_one]
  have h2 : linkMeridian S o 0 ≠ 0 := fun h => hκ <| (hF γ).1 <| by
    have h3 := (isOfFinAddOrder_iff_eq_zero _).1 ((F.comp
      (integralH1.map e').toAddMonoidHom).isOfFinAddOrder ((QuotientAddGroup.eq_zero_iff _).1 h))
    rw [← integralH1.map_comp_apply, ← h1, integralH1.map_comp_apply, integralH1.map_comp_apply]
    exact h3
  have h3 : finrank ℤ (integralH1 (linkPiece S o).carrier) =
      finrank ℤ (integralH1 (linkPiece S' o').carrier) :=
    (LinearEquiv.ofLinearMap (integralH1.map e')
      (integralH1.map (e.symm : C((linkPiece S' o').carrier, (linkPiece S o).carrier)))
      (by
        rw [← integralH1.map_comp, ← integralH1.map_id]
        exact congrArg _ (ContinuousMap.ext e.apply_symm_apply))
      (by
        rw [← integralH1.map_comp, ← integralH1.map_id]
        exact congrArg _ (ContinuousMap.ext e.symm_apply_apply))).finrank_eq
  have h4 := (FurtherProofs.InstantonKnot.finrank_integralH1_linkPiece S o).2 h2
  have h5 := (FurtherProofs.InstantonKnot.finrank_integralH1_linkPiece S' o').1
    (linkMeridian_eq_zero S' o' hS)
  omega

end Piece

variable {M N : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [TopologicalSpace N]
  [T2Space N] [CompactSpace N] [ConnectedSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {n : ℕ} {L : Link (𝓡 3) M n} {L' : Link (𝓡 3) N n}
  {o : Manifold.Orientation (𝓡 3) M} {T : Tube L} {ρ : M → ℂ} {H : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M}
  {o' : Manifold.Orientation (𝓡 3) N} {T' : Tube L'} {ρ' : N → ℂ}
  {H' : ℝ → N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N} {A : ℂ → M} {ι : M → N}

/-- **A twist along an annulus whose core has infinite order** lowers the first Betti number. -/
theorem finrank_integralH1_lt (h : IsTurnedBook o T ρ H) (h' : IsTurnedBook o' T' ρ' H')
    (hA : IsTwistAnnulus o L ρ A) (hU : IsUntwisted o T ρ H o' T' ρ' H' A ι) {c : C(Circle, N)}
    (hc : ∀ u : Circle, c u = ι (A (3 / 2 * u)))
    (hfin : ¬IsOfFinAddOrder (integralH1.map c FloerTheory.NegativeDefinite.windingOne)) :
    finrank ℤ (integralH1 M) < finrank ℤ (integralH1 N) := by
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) M
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) N
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) M
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) N
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have : PathConnectedSpace N := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨K, S, K', S', κ, hloc, himage, hκ, htorus, hcore⟩ := exists_coreTubes h hA hU h'
  refine finrank_integralH1_lt_of_twist S o S' o' hU.bijective hloc himage hκ htorus
    fun hS => hfin ?_
  have hcore' (z : Circle) : coreCurve S' o' z = H' (-(π / 2)) (c z) := by
    refine (hcore (Complex.arg z)).trans ?_
    rw [Circle.exp_arg, hc]
  have hhom : (coreCurve S' o').Homotopic c := ⟨{
    toFun := fun p => H' (-(π / 2) * (1 - p.1)) (c p.2)
    continuous_toFun := h'.contMDiff.continuous.comp (by fun_prop :
      Continuous fun p : unitInterval × Circle => (-(π / 2) * (1 - (p.1 : ℝ)), c p.2))
    map_zero_left := fun z => by simp [hcore']
    map_one_left := fun z => by simp [h'.turn_zero] }⟩
  obtain ⟨k, hk⟩ := integralH1.exists_zsmul_circleGenerator FloerTheory.NegativeDefinite.windingOne
  rw [hk, map_zsmul, ← integralH1.map_eq_of_homotopic hhom]
  exact hS.zsmul

end RefinedNotions.OpenBookClass
