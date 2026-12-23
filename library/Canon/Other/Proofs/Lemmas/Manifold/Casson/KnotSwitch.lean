import Canon.Other.Proofs.Lemmas.Knot.ProjectionBasic
import Canon.Other.Proofs.Lemmas.KnotPolynomial.ComplementTransport
import Canon.Other.Proofs.Lemmas.KnotPolynomial.ConwayAlexander.SwitchFormula
import Canon.Other.Proofs.Lemmas.Manifold.Casson.PairUnknot
import Canon.Other.Proofs.Lemmas.QuantumInvariant.FirstOrder.SelfSwitch

/-!
# The Alexander side of a switch in a knot alone

A presentation by one component presents that knot in the sphere, so the normalised Alexander
polynomial of the presented knot is that of the component, and a switch changes its second
derivative at one by the sign of the crossing times twice the linking number of the two parts of
the smoothing.

## Main results

* `Canon.IsPairPresentation.isNormalizedAlexanderPolynomial`
* `Canon.IsPairPresentation.secondDerivAtOne_sub_switchCrossing_of_knot`
-/

noncomputable section

open Set
open scoped LaurentPolynomial

namespace Canon.IsPairPresentation

variable {M : OrientedHomologySphere} {K : Set M.carrier} {L : Link} {k₀ : Fin L.numComponents}
  {f : Fin L.numComponents → ℤ} {Δ : ℤ[T;T⁻¹]}

/-- With one component, the normalised Alexander polynomial of the presented knot is that of the
component. -/
theorem isNormalizedAlexanderPolynomial (h : IsPairPresentation M K L k₀ f)
    (h₁ : L.numComponents = 1) (hΔ : IsNormalizedAlexanderPolynomialIn M.carrier K Δ) :
    IsNormalizedAlexanderPolynomial ⟨L, h₁⟩ Δ := by
  have hL : (L.sublink {k₀}).sphereImage = L.sphereImage := by
    have : Subsingleton (Fin L.numComponents) := by rw [h₁]; infer_instance
    have hcur : ∀ k, (L.sublink {k₀}).curve k = L.curve k₀ := fun k =>
      congrArg L.curve (Subsingleton.elim _ _)
    refine congrArg (toSphereThree '' ·) ?_
    ext y
    simp only [Link.image, mem_iUnion, hcur]
    exact ⟨fun ⟨_, hy⟩ => ⟨k₀, hy⟩, fun ⟨i, hy⟩ =>
      ⟨⟨0, Finset.card_pos.2 (Finset.singleton_nonempty k₀)⟩, Subsingleton.elim i k₀ ▸ hy⟩⟩
  obtain ⟨e, -, rfl⟩ := h.exists_homeomorph_sphere h₁
  obtain ⟨hΔ, hsym, hone⟩ := hΔ
  refine ⟨hΔ.of_homeomorph_compl (e.symm.subtype fun y => ?_), hsym, hone⟩
  rw [← hL, e.image_eq_preimage_symm]
  rfl

variable {M' : OrientedHomologySphere} {K' : Set M'.carrier} {L' : Link}
  {k₀' : Fin L'.numComponents} {f' : Fin L'.numComponents → ℤ} {Δ' : ℤ[T;T⁻¹]}

/-- A switch in a presentation by one component changes the second derivative at one of the
normalised Alexander polynomial by the sign of the crossing times twice the linking number of the
two parts of the smoothing. -/
theorem secondDerivAtOne_sub_switchCrossing_of_knot {D : LinkDiagram} {x : Fin D.numCrossings}
    (h : IsPairPresentation M K L k₀ f) (h' : IsPairPresentation M' K' L' k₀' f')
    (h₁ : L.numComponents = 1) (h₁' : L'.numComponents = 1) (V : D.Visits L)
    (V' : (D.switchCrossing x).Visits L') {ι : Type*} [DecidableEq ι]
    {cl : Fin D.numCrossings × Bool → ι} (hcl : ∀ v w, cl v = cl w)
    (hΔ : IsNormalizedAlexanderPolynomialIn M.carrier K Δ)
    (hΔ' : IsNormalizedAlexanderPolynomialIn M'.carrier K' Δ') :
    secondDerivAtOne Δ - secondDerivAtOne Δ' =
      D.sign x * SkeinState.pairWrithe (SkeinState.splitLabel D.visitPerm x cl)
        (Finset.univ.erase x) D.upperVisit (some (cl (x, false))) none := by
  classical
  have hD := V.isProjectionOf.represents
  have hknot : D.IsKnotDiagram := hD.isKnotDiagram_iff.2 h₁
  obtain ⟨hcyc, -⟩ := LinkDiagram.numCycles_visitPerm_eq_one hknot (x, false)
  have hsame : ∀ v w, D.visitPerm.SameCycle v w := fun v w => by
    obtain ⟨hsub, -⟩ := (Nat.card_eq_one_iff_unique (α := Quotient
      (Equiv.Perm.SameCycle.setoid D.visitPerm))).1 hcyc
    exact Quotient.exact (hsub.allEq (Quotient.mk _ v) (Quotient.mk _ w))
  have hns := (SkeinState.smoothPerm_of_sameCycle (hsame (x, false) (x, true))).2.1
  have hsplit : ∀ v w, SkeinState.splitLabel D.visitPerm x cl v =
      SkeinState.splitLabel D.visitPerm x cl w ↔
        (SkeinState.smoothPerm D.visitPerm x).SameCycle v w := fun v w => by
    refine ⟨fun e => SkeinState.sameCycle_splitLabel (L := {cl (x, false)}) (c := cl (x, false))
      (fun u => hcl _ _) rfl (hcl _ _) (Finset.mem_singleton_self _) (fun a b _ _ => hsame a b) e
      fun i hi => ?_, fun e => ?_⟩
    · simp only [SkeinState.splitLabel] at hi
      split_ifs at hi
      rw [← Option.some.inj hi, hcl v (x, false), Finset.mem_singleton]
    · obtain ⟨j, rfl⟩ := e.exists_nat_pow_eq
      clear e
      induction j with
      | zero => rfl
      | succ j ih =>
        rw [pow_succ', Equiv.Perm.mul_apply,
          SkeinState.splitLabel_smoothPerm (fun _ => hcl _ _) (hcl _ _), ih]
  have e₁ : SkeinState.splitLabel D.visitPerm x cl (x, false) = some (cl (x, false)) := if_neg hns
  have e₂ : SkeinState.splitLabel D.visitPerm x cl (x, true) = none :=
    if_pos (Equiv.Perm.SameCycle.refl _ _)
  rw [(h.isNormalizedAlexanderPolynomial h₁ hΔ).secondDerivAtOne_sub_switchCrossing
    (h'.isNormalizedAlexanderPolynomial h₁' hΔ') hD V'.isProjectionOf.represents hsplit, e₁, e₂]

end Canon.IsPairPresentation

end
