import Canon.Bridge.Proofs.Surgery.FramedPresentation
import Canon.Lemmas.Links3.Proofs.Diagram.SignFramedClosure
import Canon.Lemmas.Links3.Proofs.Hopf.AdInvariant
import Canon.Lemmas.Links3.Proofs.QuantumInvariant.UniversalInvariant
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.ParityGaussInvariance
import Canon.Other.Proofs.Lemmas.QuantumInvariant.FullTwistValue
import Canon.Published3.Hennings.FullTwistInvariant

/-!
# The invariant of integral homology spheres given by full twist forms

`Canon.IsFullTwistInvariant` presents a closed oriented 3-manifold by a framed link of space that is
the closure of a bottom tangle diagram, `Published3.IsFullTwistInvariant` by a framed link of the
3-sphere that is the closure of a bottom tangle word.  For a ribbon Hopf algebra over a field the
two have the same full twist forms, and the same scalars are values of the invariant.

## Main results

* `Published3.Links.FullTwistInvariant.isFullTwistForms_iff`
* `Published3.Links.FullTwistInvariant.isFullTwistInvariant_iff`
-/

open scoped Manifold ContDiff TensorProduct
open Diagram Diagram.Sliced HopfAlgebra Metric

namespace Published3.Links.FullTwistInvariant

variable {k A : Type*} [Field k] [Ring A] [HopfAlgebra k A] {R : A ⊗[k] A} {v : A}
  {Tp Tm : A →ₗ[k] k}

/-- **Full twist forms agree** over a field, where the value of the universal invariant of the clasp
is tested by functionals. -/
theorem isFullTwistForms_iff (hv : Canon.IsRibbonElement R v) :
    Canon.IsFullTwistForms hv Tp Tm ↔ Hopf.IsFullTwistForms k R v Tp Tm := by
  have h : ∀ T : A →ₗ[k] k, Canon.drinfeldMap R (T ∘ₗ antipode k) =
      TensorProduct.lid k A (T.rTensor A (Hopf.claspElement k R)) := fun T => by
    rw [Hopf.claspElement, ← LinearMap.rTensor_comp_apply]
    rfl
  have hv' := SharedLemmasB.isRibbonElement_iff.1 hv
  rw [Canon.isFullTwistForms_iff, h, h, ← hv'.ringInverse_eq]
  exact ⟨fun ⟨h₁, h₂, h₃, h₄⟩ => ⟨hv', h₁, h₂, h₃, h₄⟩, fun h => ⟨h.2, h.3, h.4, h.5⟩⟩

/-- The numbers of a presentation agree. -/
theorem fullTwistValue_eq_of_draws (hv : Canon.IsRibbonElement R v) {n : ℕ}
    {T : Canon.BottomTangleDiagram n} {w : List (List Elementary)} (h : Draws w T.diagram)
    (ε : Fin n → ℤˣ) :
    Canon.fullTwistValue hv Tp Tm T (fun i => ε i) =
      Hopf.twistFormInvariant k R v Tp Tm w ε := by
  rw [Canon.fullTwistValue, Hopf.twistFormInvariant,
    UniversalInvariant.universalInvariant_eq_of_draws hv h]
  refine LinearMap.congr_fun (PiTensorProduct.ext (MultilinearMap.ext fun x => ?_)) _
  simp [Canon.tensorFunctional, Hopf.piTensorForm, Units.val_eq_one]

/-- **The invariants agree**: a scalar is a value of one on a closed oriented 3-manifold exactly
when it is a value of the other. -/
theorem isFullTwistInvariant_iff (hv : Canon.IsRibbonElement R v)
    (M : Canon.ClosedOrientedManifold 3) (x : k) :
    Canon.IsFullTwistInvariant hv Tp Tm M x ↔ IsFullTwistInvariant k R v Tp Tm M.carrier
      (Manifold.Orientation.ofOther M.orientation) x := by
  refine and_congr (isFullTwistForms_iff hv) ⟨?_, ?_⟩
  · rintro ⟨n, T, ε, L, hT, -, hM, rfl⟩
    obtain ⟨w, hw⟩ := exists_draws T.diagram
    obtain ⟨σ, hσ, K, hK, hKL⟩ := (isFramedPresentation_iff_of_draws hw (.refl _)).1 hT
    obtain rfl : ε = fun i => (σ i : ℤ) := funext hσ
    have := hM.connectedSpace
    exact ⟨n, w, σ, K, hK, (hM.isSurgery ⟨_, Manifold.Orientation.preserves_diffeomorph_refl _⟩
      rfl fun _ => rfl).of_isotopicB hKL.symm, (fullTwistValue_eq_of_draws hv hw σ).symm⟩
  · rintro ⟨n, w, σ, K, hK, hM, rfl⟩
    have hw : IsBottomTangle w n := hK.2.choose_spec.1.1
    have hd := (draws_iff_toDiagram_eq hw).2 rfl
    obtain ⟨F, e, hF⟩ := K.exists_isotopicB_ofPeriodOne
    have hT := (isFramedPresentation_iff_of_draws hd e).2 ⟨σ, fun _ => rfl, K, hK, hF⟩
    refine ⟨n, hw.toDiagram, _, F, hT, fun i j hij => ?_,
      hM.isPresentedBy_other ⟨_, Manifold.Orientation.preserves_diffeomorph_refl _⟩ hF rfl
        fun _ => rfl, (fullTwistValue_eq_of_draws hv hd σ).symm⟩
    obtain ⟨-, ⟨L₀, h₀, hL₀⟩, hL⟩ := hT
    obtain ⟨e, he⟩ := Canon.BottomTangleDiagram.exists_linkingMatrix_eq_diagonal hL₀ h₀ hL
    rw [he, Matrix.diagonal_apply_ne _ hij]

end Published3.Links.FullTwistInvariant
