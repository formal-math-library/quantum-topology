import Canon.Lemmas.Surface.OrientationCover
import Mathlib.Topology.Homotopy.Lifting

/-!
# The double cover of a thickening

The pull-back of the orientation cover of a track to a thickening is a double covering that
extends it, and every covering of the thickening that extends the orientation cover is isomorphic
to it by lifting a deformation of the thickening onto the track.

## Main results

* `Surface.TrainTrack.Thickening.DoubleCover.isCoveringMap_proj`
* `Surface.TrainTrack.Thickening.DoubleCover.exists_homeomorph_of_extends`
-/

open Set Topology
open scoped Manifold

universe u v

noncomputable section

/-- The pull-back of a covering map along a continuous map is a covering map. -/
theorem IsCoveringMap.isCoveringMap_pullback_fst {E X A : Type*} [TopologicalSpace E]
    [TopologicalSpace X] [TopologicalSpace A] {p : E → X} (hp : IsCoveringMap p) {f : A → X}
    (hf : Continuous f) : IsCoveringMap fun q : {q : A × E // p q.2 = f q.1} => q.1.1 := by
  intro a
  refine IsEvenlyCovered.to_isEvenlyCovered_preimage (I := p ⁻¹' {f a}) ?_
  obtain ⟨hI, V, haV, hV, -, H, hH⟩ := hp (f a)
  refine ⟨hI, f ⁻¹' V, haV, hV.preimage hf,
    (hV.preimage hf).preimage (continuous_fst.comp continuous_subtype_val),
    { toFun := fun q => (⟨q.1.1.1, q.2⟩, (H ⟨q.1.1.2, by
          show p q.1.1.2 ∈ V
          rw [q.1.2]; exact q.2⟩).2)
      invFun := fun w => ⟨⟨(w.1.1, (H.symm (⟨f w.1.1, w.1.2⟩, w.2)).1), by
          show p (H.symm _).1 = _
          rw [← hH, H.apply_symm_apply]⟩, w.1.2⟩
      left_inv := fun q => by
        refine Subtype.ext (Subtype.ext (Prod.ext rfl ?_))
        show (H.symm _).1 = q.1.1.2
        have hq : p q.1.1.2 ∈ V := by rw [q.1.2]; exact q.2
        rw [show ((⟨f q.1.1.1, q.2⟩ : V), (H ⟨q.1.1.2, hq⟩).2) = H ⟨q.1.1.2, hq⟩ from
          Prod.ext (Subtype.ext (by rw [hH]; exact q.1.2.symm)) rfl, H.symm_apply_apply]
      right_inv := fun w => by
        refine Prod.ext rfl ?_
        simp
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }, fun q => rfl⟩

open scoped unitInterval

namespace Surface.TrainTrack.Thickening

variable {S : Type u} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) 1 S]
  {τ : TrainTrack S} (U : τ.Thickening)

/-- The track lies in a thickening. -/
theorem carrier_subset : τ.carrier ⊆ U.carrier :=
  U.carrier_subset_interior.trans interior_subset

/-- The retraction fixes the points of the track. -/
theorem retraction_apply_of_mem {u : U.carrier} (h : (u : S) ∈ τ.carrier) :
    U.retraction u = ⟨u, h⟩ :=
  Subtype.ext (show (U.exists_deformation.choose (1, u) : S) = u by
    rw [U.exists_deformation.choose_spec.2.2 1 u h])

namespace DoubleCover

variable {U}

/-- The projection of the double cover is a covering map. -/
theorem isCoveringMap_proj : IsCoveringMap (proj : U.DoubleCover → U.carrier) :=
  OrientationCover.isCoveringMap_proj.isCoveringMap_pullback_fst U.retraction.continuous

/-- The projection of the double cover is onto. -/
theorem proj_surjective : Function.Surjective (proj : U.DoubleCover → U.carrier) := fun u => by
  obtain ⟨ξ, hξ⟩ := OrientationCover.proj_surjective (U.retraction u)
  exact ⟨⟨(u, ξ), hξ⟩, rfl⟩

/-- The involution keeps the point of the thickening. -/
theorem proj_involution (p : U.DoubleCover) : proj (involution p) = proj p := rfl

/-- The involution applied twice does nothing. -/
theorem involution_involution (p : U.DoubleCover) : involution (involution p) = p :=
  Subtype.ext (Prod.ext rfl (OrientationCover.involution_involution _))

/-- The involution has no fixed point. -/
theorem involution_ne (p : U.DoubleCover) : involution p ≠ p := fun h =>
  OrientationCover.involution_ne _ (congrArg (fun q : U.DoubleCover => q.1.2) h)

/-- Over a point of the thickening lie two points, exchanged by the involution. -/
theorem eq_or_eq_involution {p q : U.DoubleCover} (h : proj p = proj q) :
    q = p ∨ q = involution p := by
  rcases OrientationCover.eq_or_eq_involution
      (p.2.trans ((congrArg U.retraction h).trans q.2.symm)) with h' | h'
  · exact Or.inl (Subtype.ext (Prod.ext h.symm h'))
  · exact Or.inr (Subtype.ext (Prod.ext h.symm h'))

/-- The orientation cover of the track inside the double cover of the thickening. -/
def ofTrack (ξ : τ.OrientationCover) : U.DoubleCover :=
  ⟨(⟨OrientationCover.proj ξ, U.carrier_subset (OrientationCover.proj ξ).2⟩, ξ),
    (U.retraction_apply_of_mem (u := ⟨OrientationCover.proj ξ,
      U.carrier_subset (OrientationCover.proj ξ).2⟩) (OrientationCover.proj ξ).2).symm⟩

/-- The double cover restricts to the orientation cover over the track, involution included. -/
theorem ofTrack_spec :
    IsEmbedding (ofTrack : τ.OrientationCover → U.DoubleCover) ∧
      (∀ ξ, (proj (ofTrack (U := U) ξ) : S) = OrientationCover.proj ξ) ∧
      (∀ ξ, involution (ofTrack (U := U) ξ) = ofTrack (OrientationCover.involution ξ)) ∧
      range (ofTrack (U := U)) = {p | (proj p : S) ∈ τ.carrier} := by
  have hc : Continuous (ofTrack : τ.OrientationCover → U.DoubleCover) :=
    IsInducing.subtypeVal.continuous_iff.2
      (Continuous.prodMk (f := fun ξ => ((ofTrack (U := U) ξ).1).1)
        (IsInducing.subtypeVal.continuous_iff.2
          (show Continuous fun ξ : τ.OrientationCover => (OrientationCover.proj ξ : S) from
            continuous_subtype_val.comp OrientationCover.proj.continuous)) continuous_id)
  refine ⟨IsEmbedding.of_comp hc (continuous_snd.comp continuous_subtype_val) IsEmbedding.id,
    fun ξ => rfl, fun ξ => Subtype.ext (Prod.ext (Subtype.ext ?_) rfl), ?_⟩
  · show (OrientationCover.proj ξ : S) = OrientationCover.proj (OrientationCover.involution ξ)
    rw [OrientationCover.proj_involution]
  · refine Subset.antisymm (range_subset_iff.2 fun ξ => (OrientationCover.proj ξ).2) fun p hp => ?_
    refine ⟨p.1.2, Subtype.ext (Prod.ext (Subtype.ext ?_) rfl)⟩
    show (OrientationCover.proj p.1.2 : S) = p.1.1
    rw [p.2.trans (U.retraction_apply_of_mem hp)]
    rfl

/-- A covering of the thickening that extends the orientation cover of the track is isomorphic to
the double cover, by an isomorphism that is the identity on the orientation cover and carries to
the involution every continuous deck map that restricts to the involution over the track. -/
theorem exists_homeomorph_of_extends {E : Type v} [TopologicalSpace E] {p : E → U.carrier}
    (hp : IsCoveringMap p) {i : τ.OrientationCover → E} (hi : Continuous i)
    (hinj : Function.Injective i) (hpi : ∀ ξ, (p (i ξ) : S) = OrientationCover.proj ξ)
    (hrange : range i = {e | (p e : S) ∈ τ.carrier}) :
    ∃ Φ : E ≃ₜ U.DoubleCover, (∀ e, proj (Φ e) = p e) ∧ (∀ ξ, Φ (i ξ) = ofTrack ξ) ∧
      ∀ s : E → E, Continuous s → (∀ e, p (s e) = p e) →
        (∀ ξ, s (i ξ) = i (OrientationCover.involution ξ)) →
          ∀ e, Φ (s e) = involution (Φ e) := by
  let T : Set U.carrier := Subtype.val ⁻¹' τ.carrier
  let ι : τ.carrier ≃ₜ T :=
    { toFun := fun x => ⟨⟨x, U.carrier_subset x.2⟩, x.2⟩
      invFun := fun x => ⟨x.1.1, x.2⟩
      left_inv := fun x => rfl
      right_inv := fun x => rfl }
  let j : τ.OrientationCover → p ⁻¹' T := fun ξ =>
    ⟨i ξ, show (p (i ξ) : S) ∈ τ.carrier by rw [hpi]; exact (OrientationCover.proj ξ).2⟩
  have hj : IsLocalHomeomorph j := by
    refine IsLocalHomeomorph.of_comp (g := ι.symm ∘ T.restrictPreimage p) ?_
      (ι.symm.isLocalHomeomorph.comp (hp.restrictPreimage T).isLocalHomeomorph)
      (hi.subtype_mk _)
    convert OrientationCover.isCoveringMap_proj.isLocalHomeomorph using 1
    exact funext fun ξ => Subtype.ext (hpi ξ)
  have hjb : Function.Bijective j := by
    refine ⟨fun a b h => hinj (congrArg Subtype.val h), fun e => ?_⟩
    obtain ⟨ξ, hξ⟩ : e.1 ∈ range i := by rw [hrange]; exact e.2
    exact ⟨ξ, Subtype.ext hξ⟩
  let J := hj.toHomeomorphOfBijective hjb
  obtain ⟨H, h0, h1, hfix⟩ : ∃ H : C(I × U.carrier, U.carrier), (∀ u, H (0, u) = u) ∧
      (∀ u, (H (1, u) : S) = U.retraction u) ∧
      ∀ t (u : U.carrier), (u : S) ∈ τ.carrier → H (t, u) = u :=
    ⟨U.exists_deformation.choose, U.exists_deformation.choose_spec.1, fun u => rfl,
      U.exists_deformation.choose_spec.2.2⟩
  let G : C(I × E, U.carrier) :=
    H.comp (ContinuousMap.fst.prodMk
      ((ContinuousMap.mk p hp.continuous).comp ContinuousMap.snd))
  let L := hp.liftHomotopy G (ContinuousMap.id E) fun e => h0 (p e)
  have hL : ∀ t e, p (L (t, e)) = H (t, p e) := fun t e =>
    congrFun (hp.liftHomotopy_lifts G (ContinuousMap.id E) _) (t, e)
  have hL0 : ∀ e, L (0, e) = e := fun e => hp.liftHomotopy_zero G (ContinuousMap.id E) _ e
  have hLT : ∀ e, L (1, e) ∈ p ⁻¹' T := fun e => by
    show (p (L (1, e)) : S) ∈ τ.carrier
    rw [hL, h1]
    exact (U.retraction _).2
  have hLeq : ∀ {Γ : I → E} (e : E), Continuous Γ → (∀ t, p (Γ t) = H (t, p e)) → Γ 0 = e →
      ∀ t, Γ t = L (t, e) := fun {Γ} e hΓ hl hz t =>
    congrFun (hp.eq_of_comp_eq hΓ (L.continuous.comp (continuous_id.prodMk continuous_const))
      (funext fun s => (hl s).trans (hL s e).symm) 0 (hz.trans (hL0 e).symm)) t
  let φ : E → U.DoubleCover := fun e => ⟨(p e, J.symm ⟨L (1, e), hLT e⟩), by
    refine Subtype.ext ?_
    show (OrientationCover.proj (J.symm ⟨L (1, e), hLT e⟩) : S) = U.retraction (p e)
    rw [← hpi, ← h1, ← hL]
    exact congrArg (fun z : p ⁻¹' T => (p z.1 : S)) (J.apply_symm_apply _)⟩
  let G' : C(I × U.DoubleCover, U.carrier) :=
    H.comp ((ContinuousMap.mk (fun q => σ q.1) (by fun_prop)).prodMk
      ((ContinuousMap.mk proj isCoveringMap_proj.continuous).comp ContinuousMap.snd))
  let i' : C(U.DoubleCover, E) :=
    ⟨fun q => i q.1.2, hi.comp (continuous_snd.comp continuous_subtype_val)⟩
  have hG0 : ∀ q, G' (0, q) = p (i' q) := fun q => by
    refine Subtype.ext ?_
    show (H (σ 0, q.1.1) : S) = p (i q.1.2)
    rw [unitInterval.symm_zero, h1, hpi, q.2]
  let M := hp.liftHomotopy G' i' hG0
  have hM : ∀ t q, p (M (t, q)) = H (σ t, q.1.1) := fun t q =>
    congrFun (hp.liftHomotopy_lifts G' i' hG0) (t, q)
  have hM0 : ∀ q, M (0, q) = i q.1.2 := fun q => hp.liftHomotopy_zero G' i' hG0 q
  let ψ : U.DoubleCover → E := fun q => M (1, q)
  have hpψ : ∀ q, p (ψ q) = q.1.1 := fun q => by rw [hM, unitInterval.symm_one, h0]
  have hψφ : ∀ e, ψ (φ e) = e := fun e => by
    have := congrFun (hp.eq_of_comp_eq
      (g₁ := fun t => M (t, φ e)) (g₂ := fun t => L (σ t, e))
      (M.continuous.comp (continuous_id.prodMk continuous_const))
      (L.continuous.comp (unitInterval.continuous_symm.prodMk continuous_const))
      (funext fun t => (hM t (φ e)).trans (hL (σ t) e).symm) 0 (by
        show M (0, φ e) = L (σ 0, e)
        rw [hM0, unitInterval.symm_zero]
        exact congrArg Subtype.val (J.apply_symm_apply ⟨L (1, e), hLT e⟩))) 1
    simp only [unitInterval.symm_one, hL0] at this
    exact this
  have hφψ : ∀ q, φ (ψ q) = q := fun q => by
    have h : L (1, ψ q) = i q.1.2 := by
      rw [← hLeq (ψ q) (Γ := fun t => M (σ t, q))
        (M.continuous.comp (unitInterval.continuous_symm.prodMk continuous_const))
        (fun t => by rw [hM, unitInterval.symm_symm, hpψ]) (by simp [ψ]) 1]
      simp [hM0]
    refine Subtype.ext (Prod.ext (hpψ q) ?_)
    exact J.symm_apply_eq.2 (Subtype.ext h)
  let Φ : E ≃ₜ U.DoubleCover :=
    { toFun := φ
      invFun := ψ
      left_inv := hψφ
      right_inv := hφψ
      continuous_toFun := (hp.continuous.prodMk (J.symm.continuous.comp
        ((L.continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk _))).subtype_mk _
      continuous_invFun := M.continuous.comp (continuous_const.prodMk continuous_id) }
  refine ⟨Φ, fun e => rfl, fun ξ => ?_, fun s hs hps hsi e => ?_⟩
  · have hpξ : (p (i ξ) : S) ∈ τ.carrier := by rw [hpi]; exact (OrientationCover.proj ξ).2
    have h : L (1, i ξ) = i ξ :=
      (hLeq (i ξ) (Γ := fun _ => i ξ) continuous_const (fun t => (hfix t _ hpξ).symm) rfl 1).symm
    refine Subtype.ext (Prod.ext (Subtype.ext (hpi ξ)) ?_)
    exact J.symm_apply_eq.2 (Subtype.ext h)
  · have h : L (1, s e) = s (L (1, e)) :=
      (hLeq (s e) (Γ := fun t => s (L (t, e)))
        (hs.comp (L.continuous.comp (continuous_id.prodMk continuous_const)))
        (fun t => by rw [hps, hL, hps]) (by rw [hL0]) 1).symm
    refine Subtype.ext (Prod.ext (hps e) ?_)
    refine J.symm_apply_eq.2 (Subtype.ext ?_)
    show L (1, s e) = i (OrientationCover.involution (φ e).1.2)
    rw [h, ← hsi]
    exact congrArg s (congrArg Subtype.val (J.apply_symm_apply ⟨L (1, e), hLT e⟩)).symm

end DoubleCover

end Surface.TrainTrack.Thickening
