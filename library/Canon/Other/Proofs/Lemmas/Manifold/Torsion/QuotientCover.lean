import Canon.Other.Proofs.Lemmas.Manifold.Torsion.CoverHomology
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Topology.Algebra.ConstMulAction

/-!
# The coverings between the maximal abelian one and the space

For every homomorphism of `H₁` onto a group, the orbit space of the maximal abelian covering under
its kernel is a covering of the space with that group of deck transformations: an intermediate
covering.

## Main results

* `Canon.MaximalAbelianCover.exists_isIntermediateCover`
-/

noncomputable section

namespace Canon

open Set Topology

variable {X : Type} [TopologicalSpace X] {x : X}

/-- Every homomorphism of the first homology onto a group has its intermediate covering, a path
connected covering on which the group acts as the deck group. -/
theorem MaximalAbelianCover.exists_isIntermediateCover (P : MaximalAbelianCover X x) {G : Type}
    [CommGroup G] {π : Abelianization (FundamentalGroup X x) →* G} (hπ : Function.Surjective π) :
    ∃ (E : Type) (_ : TopologicalSpace E) (_ : MulAction G E) (p : E → X) (q : C(P.Total, E)),
      ContinuousConstSMul G E ∧ IsQuotientCoveringMap p G ∧ PathConnectedSpace E ∧
        P.IsIntermediateCover π p q := by
  have hP := P.isQuotientCoveringMap
  have := hP.toContinuousConstSMul
  have := P.pathConnected
  let E := MulAction.orbitRel.Quotient π.ker P.Total
  let q : C(P.Total, E) := ⟨Quotient.mk _, continuous_quot_mk⟩
  have hq : IsQuotientMap q := isQuotientMap_quotient_mk'
  have hqs : ∀ {h h' : Abelianization (FundamentalGroup X x)} {e : P.Total},
      π h = π h' → q (h • e) = q (h' • e) := fun {h h' e} hh ↦
    Quotient.sound ⟨⟨h * h'⁻¹, by rw [MonoidHom.mem_ker, map_mul, map_inv, hh, mul_inv_cancel]⟩,
      show (h * h'⁻¹) • h' • e = h • e by rw [smul_smul, inv_mul_cancel_right]⟩
  have hqe : ∀ {e e' : P.Total}, q e = q e' → ∃ h, π h = 1 ∧ h • e' = e := fun h ↦ by
    obtain ⟨⟨k, hk⟩, hke⟩ := Quotient.exact h
    exact ⟨k, hk, hke⟩
  let p : E → X := Quotient.lift P.proj fun a b ⟨k, hk⟩ ↦ by
    rw [← hk]
    exact hP.map_smul _
  let act : G → E → E := fun g ↦ Quotient.lift (fun e ↦ q (Function.surjInv hπ g • e))
    fun a b ⟨⟨k, hk⟩, hkb⟩ ↦ by
      rw [← hkb]
      show q (_ • k • b) = _
      rw [smul_smul]
      exact hqs (by rw [map_mul, MonoidHom.mem_ker.1 hk, mul_one])
  have hact : ∀ h e, act (π h) (q e) = q (h • e) := fun h e ↦
    hqs (Function.surjInv_eq hπ (π h))
  let : MulAction G E :=
    { smul := act
      one_smul := fun e ↦ Quotient.inductionOn e fun e ↦ by
        show act 1 (q e) = q e
        rw [← map_one π, hact, one_smul]
      mul_smul := fun g g' e ↦ Quotient.inductionOn e fun e ↦ by
        obtain ⟨h, rfl⟩ := hπ g
        obtain ⟨h', rfl⟩ := hπ g'
        show act (π h * π h') (q e) = act (π h) (act (π h') (q e))
        rw [← map_mul, hact, hact, hact, mul_smul] }
  have hsmul : ∀ h e, q (h • e) = π h • q e := fun h e ↦ (hact h e).symm
  have hcont : ContinuousConstSMul G E := ⟨fun g ↦ hq.continuous_iff.2 <| by
    obtain ⟨h, rfl⟩ := hπ g
    rw [show (fun e : E ↦ π h • e) ∘ q = q ∘ fun e ↦ h • e from funext fun e ↦ (hsmul h e).symm]
    exact q.continuous.comp (continuous_const_smul h)⟩
  have : ContinuousConstSMul π.ker P.Total :=
    ⟨fun k ↦ continuous_const_smul (k : Abelianization (FundamentalGroup X x))⟩
  have hqopen : IsOpenMap q := isOpenMap_quotient_mk'_mul
  have hcov : IsQuotientCoveringMap p G :=
    { toIsQuotientMap := IsQuotientMap.of_comp (f := (q : P.Total → E)) (g := p) q.continuous
        (hq.continuous_iff.2 hP.continuous) hP.toIsQuotientMap
      toContinuousConstSMul := hcont
      apply_eq_iff_mem_orbit := fun {e₁ e₂} ↦ Quotient.inductionOn₂ e₁ e₂ fun a b ↦
        ⟨fun h ↦ by
          obtain ⟨k, hk⟩ := hP.apply_eq_iff_mem_orbit.1 h
          exact ⟨π k, (hsmul k b).symm.trans (congrArg q hk)⟩,
        fun ⟨g, hg⟩ ↦ by
          obtain ⟨k, rfl⟩ := hπ g
          refine (congrArg p hg).symm.trans ?_
          show p (π k • q b) = p (q b)
          rw [← hsmul]
          exact hP.map_smul k⟩
      disjoint := fun e ↦ Quotient.inductionOn e fun a ↦ by
        obtain ⟨U, hU, hdis⟩ := hP.disjoint a
        refine ⟨q '' U, hqopen.image_mem_nhds hU, fun g hg ↦ ?_⟩
        obtain ⟨_, ⟨_, ⟨u, hu, rfl⟩, rfl⟩, u', hu', he⟩ := hg
        obtain ⟨h, rfl⟩ := hπ g
        obtain ⟨k, hk, hke⟩ := hqe (show q u' = q (h • u) from he.trans (hsmul h u).symm)
        have := hdis (k * h) ⟨u', ⟨u, hu, by rw [← hke, smul_smul]⟩, hu'⟩
        simpa [hk] using congrArg π this }
  have := hcov.isCancelSMul
  exact ⟨E, inferInstance, inferInstance, p, q, hcont, hcov,
    hq.surjective.pathConnectedSpace q.continuous,
    { isCoveringMap := hcov.isCoveringMap
      proj_comp := fun _ ↦ rfl
      map_smul := hsmul
      smul_injective := fun e g g' h ↦ IsCancelSMul.right_cancel g g' e h
      surjective := hq.surjective
      map_surjective := hπ }⟩

end Canon

end
