/-
Points of Teichmüller space and homeomorphisms onto quotients of the half-plane.
-/
import Canon.Bridge.Proofs.Manifold.HomeomorphPreservesOrNeg
import Canon.Lemmas.QuantumRep.InducedMarking.MarkedSurface
import Canon.Lemmas.QuantumRep.InducedMarking.Proofs.Homeomorph
import Canon.Lemmas.QuantumRep.InducedMarking.Proofs.Uniformisation

/-!
# Points of Teichmüller space, by homeomorphisms

A representation of the extended fundamental group of a closed oriented surface `S` of genus at
least two is a point of Teichmüller space exactly when it is induced by a homeomorphism of `S` onto
the quotient of the upper half-plane by its image that preserves the orientation.

## Main results

* `LaszloTransport.isTeichmullerPoint_iff_exists_homeomorph`: for every marking of every surface.
* `LaszloTransport.isTeichmullerPoint_iff`: the same for some surface, in short.
-/

open FurtherTheory.Faithful FurtherTheory.Faithful.Marking FlatConnection
  LowDimensionalTopology.TwistedHodge LaszloRoute QuantumRep.SUn Set
open scoped Manifold MatrixGroups Topology UpperHalfPlane

noncomputable section

namespace LaszloTransport

variable {g : ℕ} {S T : BordismB.ClosedOrientedManifold 2} {p : S.carrier}
  {q : ({p}ᶜ : Set S.carrier)} {μ : Surface.PuncturedExtension p q ≃* SurfaceGroupExtension g}
  {h : SurfaceGroupExtension g →* SL(2, ℝ)} {P : ℂ → T.carrier}

/-- A representation induced by a homeomorphism that preserves the orientation is a point of
Teichmüller space. -/
theorem isTeichmullerPoint_of_puncturedDeck (hg : 2 ≤ g) (hS : Surface.IsOfType S.carrier g 0 0)
    (hμ : MarkingPreservesOrientation S.orientation μ) {Γ : Subgroup SL(2, ℝ)} (hΓ : h.range = Γ)
    (hP : IsSmoothUniformisation T Γ P) (f : S.carrier ≃ₜ T.carrier)
    (hf : S.orientation.HomeomorphPreserves T.orientation f)
    (e : (f.symm ∘ fun z : ℍ => P z) ⁻¹' {(q : S.carrier)})
    (he : ∀ y, (puncturedDeck (hP.isQuotientCoveringMap.homeomorph_comp f.symm) e y : SL(2, ℝ)) =
      h (μ y)) : IsTeichmullerPoint h :=
  isTeichmullerPoint_of_homotopic hg hS hμ hΓ _ e he fun _ _ hzw =>
    let ⟨P', φ, h1, h2, h3, h4⟩ := exists_isSmoothUniformisation_homotopic hS hP f hf
      (fun h => hzw (congrArg f.symm h)) (Ne.symm q.2)
    ⟨P', φ, h1, h2, fun z => h3 z, h4⟩

/-- The reflection of a representation is the representation of the conjugate curve. -/
theorem mirrorMarking_smul_J (h : SurfaceGroupExtension g →* SL(2, ℝ)) (y : SurfaceGroupExtension g)
    (z : ℍ) : mirrorMarking h y • UpperHalfPlane.J • z = UpperHalfPlane.J • h y • z := by
  refine UpperHalfPlane.ext ?_
  rw [UpperHalfPlane.coe_J_smul, ← moebius_coe, ← moebius_coe, UpperHalfPlane.coe_J_smul]
  exact moebius_reflectConj _ _

/-- A representation that is a point of Teichmüller space is induced by a homeomorphism that
preserves the orientation. -/
theorem exists_homeomorph_of_isTeichmullerPoint (hg : 2 ≤ g)
    (hS : Surface.IsOfType S.carrier g 0 0) (hμ : MarkingPreservesOrientation S.orientation μ)
    (hh : IsTeichmullerPoint h) :
    ∃ (T : BordismB.ClosedOrientedManifold 2) (P : ℂ → T.carrier)
      (hP : IsSmoothUniformisation T h.range P) (f : S.carrier ≃ₜ T.carrier)
      (e : (f.symm ∘ fun z : ℍ => P z) ⁻¹' {(q : S.carrier)}),
      S.orientation.HomeomorphPreserves T.orientation f ∧ ∀ y,
        (puncturedDeck (hP.isQuotientCoveringMap.homeomorph_comp f.symm) e y : SL(2, ℝ)) =
          h (μ y) := by
  have := simplyConnectedSpace_upperHalfPlane
  have := hS.connectedSpace
  have := (hS.compl_of_closed (finite_singleton p)).pathConnectedSpace
  obtain ⟨T, P, hP⟩ := exists_smoothUniformisation_range hg hh
  obtain ⟨ι, hιh, hι⟩ := exists_isProperCocompact hg hh.1 hh.2.1 hh.2.2.1
  obtain ⟨e₀, -⟩ := Surface.exists_diffeomorph_of_isOfType S.orientation T.orientation hS
    (isOfType_carrier hg hι (by rwa [← range_inflate, hιh]))
  obtain ⟨D, c, δ, hD, hD0, -, hc, hμc⟩ := id hμ
  have hK := Surface.PunctureMarking.punctureKernel_eq_normalClosure hD hD0 c hc δ
  have hcK : Surface.PunctureMarking.loopClass c δ ∈ Surface.punctureKernel p q :=
    hK ▸ Subgroup.subset_normalClosure rfl
  obtain ⟨f, e, he⟩ := exists_homeomorph_puncturedDeck (by omega) hS
    (hP.isQuotientCoveringMap.homeomorph_comp e₀.toHomeomorph.symm)
    (h.rangeRestrict.comp μ.toMonoidHom) (h.rangeRestrict_surjective.comp μ.surjective) fun y => by
      refine ⟨fun hy => ?_, fun hy => Subtype.ext ?_⟩
      · have h1 : μ (QuotientGroup.mk y) ∈ Subgroup.zpowers (SurfaceGroupExtension.centre g) := by
          rw [← hh.2.1, Subgroup.mem_comap, show h (μ (QuotientGroup.mk y)) = 1 from
            congrArg Subtype.val hy]
          exact one_mem _
        obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 h1
        rw [← hμc, ← map_zpow, ← QuotientGroup.mk_zpow] at hk
        exact (Subgroup.mul_mem_cancel_left _ (inv_mem (zpow_mem hcK k))).1
          (Subgroup.commutator_le_right _ _ (QuotientGroup.eq.1 (μ.injective hk)))
      · rw [hK] at hy
        exact Subgroup.normalClosure_le_normal (N := (h.comp (μ.toMonoidHom.comp
          (QuotientGroup.mk' _))).ker) (singleton_subset_iff.2 ((congrArg h hμc).trans hh.1)) hy
  let f' : S.carrier ≃ₜ T.carrier := f.trans e₀.toHomeomorph
  have hπ := hP.isQuotientCoveringMap.homeomorph_comp f'.symm
  replace he : ∀ y, (puncturedDeck hπ e y : SL(2, ℝ)) = h (μ y) := fun y =>
    congrArg Subtype.val (he y)
  refine ⟨T, P, hP, f', e, ?_, he⟩
  refine (Manifold.Orientation.homeomorphPreserves_or_neg _ _ f').resolve_right fun hf => ?_
  have hJ : ∀ z : ℍ, -starRingEnd ℂ ((UpperHalfPlane.J • z : ℍ) : ℂ) = z := fun z => by
    simp [UpperHalfPlane.coe_J_smul]
  have hm := isTeichmullerPoint_of_puncturedDeck (T := T.reverse) (h := mirrorMarking h) hg hS hμ
    rfl hP.mirror f' hf ⟨UpperHalfPlane.J • e.1, (congrArg (fun z => f'.symm (P z)) (hJ _)).trans
      e.2⟩ fun y => by
    obtain ⟨γ, rfl⟩ := surjective_loopInExtension y
    obtain ⟨L, hL⟩ := exists_lift_puncturedDeck hπ e γ
    refine congrArg Subtype.val (puncturedDeck_mk
      (a := ⟨mirrorMarking h (μ (loopInExtension γ)), _, rfl⟩) γ
      ((L.map (continuous_const_smul UpperHalfPlane.J)).cast rfl ?_) fun t =>
        (congrArg (fun z => f'.symm (P z)) (hJ _)).trans (hL t))
    refine (mirrorMarking_smul_J h _ _).trans ?_
    rw [← he]
    rfl
  have key := relatorArea_reflect (mirrorMarking_smul_J h) UpperHalfPlane.I
  rw [relatorArea_eq_of_point hm.1 UpperHalfPlane.I] at key
  linarith [hm.2.2.2, hh.2.2.2]

/-- **Points of Teichmüller space are the representations induced by homeomorphisms** that preserve
the orientation: there is such a homeomorphism `f` onto the quotient of the half-plane by the image
of `h`, and the lift of the image of any loop `γ`, from a point `z₀` over the base point, ends at
`h γ • z₀`. -/
theorem isTeichmullerPoint_iff_exists_homeomorph (hg : 2 ≤ g)
    (hS : Surface.IsOfType S.carrier g 0 0) (hμ : MarkingPreservesOrientation S.orientation μ) :
    IsTeichmullerPoint h ↔ ∃ (T : BordismB.ClosedOrientedManifold 2) (P : ℂ → T.carrier)
      (f : S.carrier ≃ₜ T.carrier) (z₀ : ℍ), IsSmoothUniformisation T h.range P ∧
        S.orientation.HomeomorphPreserves T.orientation f ∧ P z₀ = f q ∧
          ∀ (γ : Path q q) (L : C(unitInterval, ℍ)), L 0 = z₀ → (∀ t, P (L t) = f (γ t)) →
            L 1 = h (μ (loopInExtension γ)) • z₀ := by
  constructor
  · intro hh
    obtain ⟨T, P, hP, f, e, hf, he⟩ := exists_homeomorph_of_isTeichmullerPoint hg hS hμ hh
    exact ⟨T, P, f, e.1, hP, hf, f.symm_apply_eq.1 e.2, fun γ L hL0 hL =>
      (forall_puncturedDeck_eq_iff rfl (hP.isQuotientCoveringMap.homeomorph_comp f.symm) e).1 he γ L
        hL0 fun t => f.symm_apply_eq.2 (hL t)⟩
  · rintro ⟨T, P, f, z₀, hP, hf, hz₀, hL⟩
    exact isTeichmullerPoint_of_puncturedDeck hg hS hμ rfl hP f hf ⟨z₀, f.symm_apply_eq.2 hz₀⟩
      ((forall_puncturedDeck_eq_iff rfl _ _).2 fun γ L hL0 hL' => hL γ L hL0 fun t =>
        f.symm_apply_eq.1 (hL' t))

/-- The representation `h` is **induced by a homeomorphism** that preserves the orientation, as in
Goldman's description of Teichmüller space: it maps a closed oriented surface `S` of genus `g`, with
a marking `μ` that preserves the orientation, onto the quotient of the half-plane by the image of
`h`, and the lift of the image of any loop `γ`, from a point `z₀` over the base point, ends at
`h γ • z₀`. -/
def IsInducedByHomeomorphism (h : SurfaceGroupExtension g →* SL(2, ℝ)) : Prop :=
  ∃ (S T : BordismB.ClosedOrientedManifold 2) (p : S.carrier) (q : ({p}ᶜ : Set S.carrier))
    (μ : Surface.PuncturedExtension p q ≃* SurfaceGroupExtension g) (P : ℂ → T.carrier)
    (f : S.carrier ≃ₜ T.carrier) (z₀ : ℍ), Surface.IsOfType S.carrier g 0 0 ∧
      MarkingPreservesOrientation S.orientation μ ∧ IsSmoothUniformisation T h.range P ∧
        S.orientation.HomeomorphPreserves T.orientation f ∧ P z₀ = f q ∧
          ∀ (γ : Path q q) (L : C(unitInterval, ℍ)), L 0 = z₀ → (∀ t, P (L t) = f (γ t)) →
            L 1 = h (μ (loopInExtension γ)) • z₀

/-- **Points of Teichmüller space are the representations induced by homeomorphisms** of a marked
surface onto the quotient of the half-plane by their image that preserve the orientation. -/
theorem isTeichmullerPoint_iff (hg : 2 ≤ g) :
    IsTeichmullerPoint h ↔ IsInducedByHomeomorphism h := by
  refine ⟨fun hh => ?_, fun ⟨_, T, _, _, _, P, f, z₀, hS, hμ, hf⟩ =>
    (isTeichmullerPoint_iff_exists_homeomorph hg hS hμ).2 ⟨T, P, f, z₀, hf⟩⟩
  obtain ⟨S, p, q, μ, -, -, hS, hμ, -⟩ := (isTeichmullerPoint_iff_exists_marking hg).1 hh
  obtain ⟨T, P, f, z₀, hf⟩ := (isTeichmullerPoint_iff_exists_homeomorph hg hS hμ).1 hh
  exact ⟨S, T, p, q, μ, P, f, z₀, hS, hμ, hf⟩

end LaszloTransport
