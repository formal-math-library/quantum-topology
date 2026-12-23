/-
Points of Teichmüller space and marked quotients of the half-plane.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Marking.MappingClass
import Canon.Lemmas.QuantumRep.InducedMarking.Deck
import Canon.Lemmas.QuantumRep.InducedMarking.Reversal
import Canon.Lemmas.FurtherProofs.LaszloTransport.MarkedDeck

/-!
# Points of Teichmüller space, by marked surfaces

A representation of the extended fundamental group of a closed surface of genus at least two is a
point of Teichmüller space exactly when it is the holonomy of a marked hyperbolic surface: a closed
oriented surface with a marking that preserves the orientation, the quotient of the upper half-plane
by the image of the representation.

## Main results

* `LaszloTransport.forall_puncturedDeck_eq_iff`: the deck transformations, by the lifts of loops.
* `LaszloTransport.isTeichmullerPoint_of_homotopic`: the deck transformations of a marked surface
  are a point of Teichmüller space.
* `LaszloTransport.isTeichmullerPoint_iff_exists_marking`
-/

open FurtherTheory.Faithful FurtherTheory.Faithful.Marking FlatConnection
  LowDimensionalTopology.TwistedHodge LaszloRoute QuantumRep.SUn Set UpperHalfPlane
open scoped ContDiff Manifold MatrixGroups Topology

noncomputable section

namespace LaszloTransport

variable {g : ℕ} {S : BordismB.ClosedOrientedManifold 2} {p : S.carrier}
  {q : ({p}ᶜ : Set S.carrier)} {μ : Surface.PuncturedExtension p q ≃* SurfaceGroupExtension g}
  {h : SurfaceGroupExtension g →* SL(2, ℝ)}

/-- **The deck transformations by lifts**: they are given by `h` if and only if the lift of every
loop `γ` from the point `e` ends at `h γ • e`. -/
theorem forall_puncturedDeck_eq_iff {Γ : Subgroup SL(2, ℝ)} (hΓ : h.range = Γ) {π : ℍ → S.carrier}
    (hπ : IsQuotientCoveringMap π Γ) (e : π ⁻¹' {(q : S.carrier)}) :
    (∀ y, (puncturedDeck hπ e y : SL(2, ℝ)) = h (μ y)) ↔
      ∀ (γ : Path q q) (L : C(unitInterval, ℍ)), L 0 = e.1 → (∀ t, π (L t) = γ t) →
        L 1 = h (μ (loopInExtension γ)) • e.1 := by
  subst hΓ
  refine ⟨fun he γ L hL0 hL => ?_, fun hL y => ?_⟩
  · obtain ⟨L', hL'⟩ := exists_lift_puncturedDeck hπ e γ
    rw [← he]
    exact (congrFun (hπ.isCoveringMap.eq_of_comp_eq L.continuous L'.continuous
      (funext fun t => (hL t).trans (hL' t).symm) 0 (hL0.trans L'.source.symm)) 1).trans L'.target
  · obtain ⟨γ, rfl⟩ := surjective_loopInExtension y
    obtain ⟨L, hL'⟩ := exists_lift_puncturedDeck hπ e γ
    have := hπ.isCancelSMul
    exact congrArg Subtype.val (IsCancelSMul.right_cancel _
      (⟨h (μ (loopInExtension γ)), _, rfl⟩ : h.range) e.1
        (L.target.symm.trans (hL γ L.toContinuousMap L.source hL')))

/-- **The deck transformations of a closed surface**, read in a marking, are discrete and faithful
but for the centre. -/
theorem isDiscreteFaithful_of_puncturedDeck (hS : Surface.IsOfType S.carrier g 0 0) {p : S.carrier}
    {q : ({p}ᶜ : Set S.carrier)} (μ : Surface.PuncturedExtension p q ≃* SurfaceGroupExtension g)
    (hμ : MarkingPreservesOrientation S.orientation μ) {h : SurfaceGroupExtension g →* SL(2, ℝ)}
    {Γ : Subgroup SL(2, ℝ)} (hΓ : h.range = Γ) {π : ℍ → S.carrier}
    (hπ : IsQuotientCoveringMap π Γ) (e : π ⁻¹' {(q : S.carrier)})
    (he : ∀ y, (puncturedDeck hπ e y : SL(2, ℝ)) = h (μ y)) :
    h (SurfaceGroupExtension.centre g) = 1 ∧
      (Subgroup.center SL(2, ℝ)).comap h =
        Subgroup.zpowers (SurfaceGroupExtension.centre g) ∧ DiscreteTopology h.range := by
  subst hΓ
  have := simplyConnectedSpace_upperHalfPlane
  have := (hS.compl_of_closed (finite_singleton p)).pathConnectedSpace
  obtain ⟨D, c, δ, hD, hD0, -, hc, hμ⟩ := hμ
  have hK := Surface.PunctureMarking.punctureKernel_eq_normalClosure hD hD0 c hc δ
  have h1 : h (SurfaceGroupExtension.centre g) = 1 := by
    rw [← hμ, ← he, (puncturedDeck_eq_one_iff _).2 (hK ▸ Subgroup.subset_normalClosure rfl)]
    rfl
  refine ⟨h1, le_antisymm (fun w hw => ?_) ?_, ?_⟩
  · have : (Subgroup.zpowers (SurfaceGroupExtension.centre g)).Normal :=
      FurtherTheory.Faithful.Marking.ker_toSurfaceGroup g ▸ inferInstance
    obtain ⟨y, rfl⟩ := μ.surjective w
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective y
    have h2 : puncturedDeck hπ e (QuotientGroup.mk y) = 1 := by
      have := hπ.isCancelSMul
      refine IsCancelSMul.right_cancel _ _ e.1 ?_
      rw [one_smul, Subgroup.smul_def, he]
      exact (FurtherTheory.Faithful.Marking.smul_eq_of_mk_eq
        ((QuotientGroup.eq_one_iff _).2 hw) _).trans (one_smul _ _)
    rw [puncturedDeck_eq_one_iff, hK] at h2
    exact Subgroup.normalClosure_le_normal (N := (Subgroup.zpowers
      (SurfaceGroupExtension.centre g)).comap (μ.toMonoidHom.comp (QuotientGroup.mk' _)))
      (singleton_subset_iff.2 (hμ ▸ Subgroup.mem_zpowers _)) h2
  · rw [Subgroup.zpowers_le, Subgroup.mem_comap, h1]
    exact one_mem _
  · obtain ⟨U, hU, hUd⟩ := hπ.disjoint e.1
    refine discreteTopology_of_isOpen_singleton_one (isOpen_iff_mem_nhds.2 ?_)
    rintro _ rfl
    have hc : Continuous fun a : h.range => (a : SL(2, ℝ)) • e.1 :=
      continuous_subtype_val.smul continuous_const
    filter_upwards [hc.continuousAt.preimage_mem_nhds (by simpa using hU)] with a ha
    exact hUd a ⟨_, ⟨e.1, mem_of_mem_nhds hU, rfl⟩, ha⟩

/-- **The deck transformations of a marked surface** are a point of Teichmüller space, for a
covering by the half-plane that is homotopic to smooth ones with any two values at two points. -/
theorem isTeichmullerPoint_of_homotopic (hg : 2 ≤ g) (hS : Surface.IsOfType S.carrier g 0 0)
    (hμ : MarkingPreservesOrientation S.orientation μ) {Γ : Subgroup SL(2, ℝ)} (hΓ : h.range = Γ)
    {π : ℍ → S.carrier} (hπ : IsQuotientCoveringMap π Γ) (e : π ⁻¹' {(q : S.carrier)})
    (he : ∀ y, (puncturedDeck hπ e y : SL(2, ℝ)) = h (μ y))
    (hsm : ∀ z w : ℍ, π z ≠ π w → ∃ (P : ℂ → S.carrier) (φ : C(S.carrier, S.carrier)),
      IsSmoothUniformisation S Γ P ∧ (ContinuousMap.id S.carrier).Homotopic φ ∧
        (∀ z : ℍ, P z = φ (π z)) ∧ P z = p ∧ P w = q) : IsTeichmullerPoint h := by
  obtain ⟨hc, hk, hd⟩ := isDiscreteFaithful_of_puncturedDeck hS μ hμ hΓ hπ e he
  refine ⟨hc, hk, hd, lt_of_not_ge fun ha => ?_⟩
  obtain ⟨ι, rfl, hι⟩ := exists_isProperCocompact hg hc hk hd
  obtain ⟨hj, hjr⟩ := isTeichmullerPoint_comp_reversal hc hk hd
    (ha.lt_of_ne (relatorArea_inflate_ne_zero (by omega) hι))
  obtain ⟨j, hj', hjp⟩ := exists_isProperCocompact hg hj.1 hj.2.1 hj.2.2.1
  rw [← hj'] at hj hjr
  obtain rfl : j.range = Γ := by rw [← range_inflate, hjr, hΓ]
  obtain ⟨ζ, r, hr, hball, hfar⟩ := exists_closedBall_disjoint hjp fun x : Fin g × Fin 2 =>
    isEdge_basePath (moebius (markedGenerator (inflate j) x) Complex.I)
  have hζ : 0 < ζ.im := hball (Metric.mem_closedBall_self hr.le)
  obtain ⟨P, φ, hP, hφ, hPφ, rfl, hPI⟩ := hsm ⟨ζ, hζ⟩ UpperHalfPlane.I fun h => by
    obtain ⟨⟨_, γ, rfl⟩, hγ⟩ := hπ.apply_eq_iff_mem_orbit.1 h
    have := hfar γ (⟨0, by omega⟩, 0) 0 (left_mem_Icc.2 zero_le_one)
    rw [basePath_zero] at this
    exact dist_pos.1 (hr.trans this)
      ((moebius_coe (j γ) UpperHalfPlane.I).trans (congrArg ((↑) : ℍ → ℂ) hγ))
  obtain ⟨h', hh', -, he'⟩ :=
    exists_isTeichmullerPoint_puncturedDeck hg hjp hj hS hP hr hball hfar hPI μ hμ
  obtain ⟨e', hee'⟩ := exists_puncturedDeck_eq hπ hP.isQuotientCoveringMap hφ hPφ
    ⟨UpperHalfPlane.I, hPI⟩
  obtain ⟨a, -, hae⟩ := exists_puncturedDeck_conj hπ e e'
  have key := relatorArea_conj (h := inflate ι) (h' := h') hc a (fun y z => by
    rw [he', ← hee', hae, Subgroup.coe_mul, Subgroup.coe_mul, he, μ.apply_symm_apply]
    simp [mul_smul]) UpperHalfPlane.I
  rw [relatorArea_eq_of_point hh'.1 UpperHalfPlane.I] at key
  exact (hh'.2.2.2.trans_eq key).not_ge ha

/-- **Points of Teichmüller space are the marked hyperbolic surfaces**: `h` is one if and only if it
is the holonomy of a closed oriented surface `S` of genus `g` with a marking `μ` that preserves the
orientation.  Here `S` is the quotient of the half-plane by the image of `h`, and the lift of any
loop `γ` from a point `z₀` over the base point ends at `h γ • z₀`. -/
theorem isTeichmullerPoint_iff_exists_marking (hg : 2 ≤ g) :
    IsTeichmullerPoint h ↔ ∃ (S : BordismB.ClosedOrientedManifold 2) (p : S.carrier)
      (q : ({p}ᶜ : Set S.carrier)) (μ : Surface.PuncturedExtension p q ≃* SurfaceGroupExtension g)
      (P : ℂ → S.carrier) (z₀ : ℍ), Surface.IsOfType S.carrier g 0 0 ∧
        MarkingPreservesOrientation S.orientation μ ∧ IsSmoothUniformisation S h.range P ∧
          P z₀ = q ∧ ∀ (γ : Path q q) (L : C(unitInterval, ℍ)), L 0 = z₀ → (∀ t, P (L t) = γ t) →
            L 1 = h (μ (loopInExtension γ)) • z₀ := by
  constructor
  · intro hh
    obtain ⟨S, P, hP⟩ := exists_smoothUniformisation_range hg hh
    obtain ⟨j, rfl, hj⟩ := exists_isProperCocompact hg hh.1 hh.2.1 hh.2.2.1
    have hP' := hP
    rw [range_inflate] at hP'
    have hS := isOfType_carrier hg hj hP'
    obtain ⟨ζ, r, hr, hball, hfar⟩ := exists_closedBall_disjoint hj fun x : Fin g × Fin 2 =>
      isEdge_basePath (moebius (markedGenerator (inflate j) x) Complex.I)
    obtain ⟨q, hq⟩ : ∃ q : ({P ζ}ᶜ : Set S.carrier), P UpperHalfPlane.I = q := ⟨⟨_, fun h => by
      obtain ⟨γ, hγ⟩ := (apply_eq_iff hP' (hball (Metric.mem_closedBall_self hr.le))
        UpperHalfPlane.I.im_pos).1 (Eq.symm h)
      have := hfar γ (⟨0, by omega⟩, 0) 0 (left_mem_Icc.2 zero_le_one)
      rw [basePath_zero] at this
      exact dist_pos.1 (hr.trans this) hγ⟩, rfl⟩
    obtain ⟨μ, D, c, δ, hD, h0, ho, hc, hμ⟩ := exists_marking_disc ⟨S.orientation, hS⟩ (by omega)
      (P ζ) q
    obtain ⟨α, hα⟩ := exists_centreAut_puncturedDeck hg hj hh hS hP' hr hball hfar hq μ
      ⟨D, c, δ, hD, h0, ho, hc, hμ⟩
    refine ⟨S, P ζ, q, μ.trans (α : MulAut (SurfaceGroupExtension g)).symm, P, UpperHalfPlane.I, hS,
      ⟨D, c, δ, hD, h0, ho, hc, (congrArg (α : MulAut (SurfaceGroupExtension g)).symm hμ).trans
        ((MulEquiv.symm_apply_eq _).2 (Eq.symm α.2))⟩, hP, hq,
      (forall_puncturedDeck_eq_iff (range_inflate j) hP'.isQuotientCoveringMap
        ⟨UpperHalfPlane.I, hq⟩).1 fun y => ?_⟩
    rw [hα]
    simp
  · rintro ⟨S, p, q, μ, P, z₀, hS, hμ, hP, hz₀, hL⟩
    have := hS.connectedSpace
    refine isTeichmullerPoint_of_homotopic hg hS hμ rfl hP.isQuotientCoveringMap ⟨z₀, hz₀⟩
      ((forall_puncturedDeck_eq_iff rfl hP.isQuotientCoveringMap ⟨z₀, hz₀⟩).2 hL) fun z w hzw => ?_
    have hpair : ∀ {a b : S.carrier}, a ≠ b → Function.Injective ![a, b] := fun h => by
      simpa [Function.Injective, Fin.forall_fin_two] using ⟨h, h.symm⟩
    obtain ⟨φ, hφ, hφo, hφi⟩ := Manifold.exists_diffeomorph_forall_apply_eq (I := 𝓡 2)
      (M := S.carrier) (by simp) (fun x => BoundarylessManifold.isInteriorPoint)
      (x := ![P z, P w]) (y := ![p, (q : S.carrier)]) (hpair hzw) (hpair (Ne.symm q.2))
    exact ⟨fun z => φ (P z), φ.toHomeomorph, diffeomorph_comp hP φ (hφo _),
      hφi.isotopicB.elim fun F => ⟨F.toHomotopy⟩, fun _ => rfl, hφ 0, hφ 1⟩

end LaszloTransport
