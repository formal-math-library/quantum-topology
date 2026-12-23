import Canon.Lemmas.Soergel.Yified.YHomology
import Canon.Lemmas.Soergel.Yified.WordVanishing
import Canon.Soergel.TwistedAction

/-!
# The homology of a twisted action for labelled strands

For a twisted action and a labelling of the strands, the homology of `d + ∑ i, y (lab i) ξ i` on
Hochschild cohomology, with the actions of the variables. For models of one braid these homologies
are isomorphic, compatibly with all the actions.

## Main definitions

* `Soergel.TwistedAction.LabelledHomology T lab`, with `labelledPiece`, `labelledX`, `labelledY`
  and `labelledTheta`.

## Main results

* `Soergel.TwistedAction.exists_labelledEquiv_of_htpyEquiv`.
-/

open TensorProduct

noncomputable section

namespace Soergel

attribute [local instance] polyTensorAddCommGroup

namespace TwistedAction

open BimoduleComplex

variable {k : Type} [CommRing k] {n : ℕ} {ι : Type} {M N : BimoduleComplex k n}
  {σ : Equiv.Perm (Fin n)}

/-- The differential `HH(d) + ∑ i, y (lab i) HH(ξ i)`. -/
abbrev labelledD (T : TwistedAction M σ) (lab : Fin n → ι) :
    Module.End k (MvPolynomial ι k ⊗[k] M.HochschildTotal Finset.univ) :=
  extensionDifferential lab (M.hochschildDifferential Finset.univ) (T.hochschildXi Finset.univ)

/-- The homology of a twisted action for labelled strands. -/
abbrev LabelledHomology (T : TwistedAction M σ) (lab : Fin n → ι) : Type :=
  OperatorHomology (T.labelledD lab)

/-- The tridegrees of the homology for labelled strands. -/
abbrev labelledPiece (T : TwistedAction M σ) (lab : Fin n → ι) (a j b : ℤ) :
    Submodule k (T.LabelledHomology lab) :=
  yHomologyPiece (T.labelledD lab) a j b

theorem commute_labelledD_x (T : TwistedAction M σ) (lab : Fin n → ι) (i : Fin n) :
    Commute (T.labelledD lab) (scalarEnd ι (hochschildX M Finset.univ i)) :=
  (commute_scalarEnd_extensionDifferential (commute_X_hochschildD M Finset.univ i)
    (fun l => (show Commute (⟨M.xl i, xl_mem_biCentralizer M i⟩ : M.biCentralizer)
      ⟨T.ξ l, T.xi_mem_biCentralizer l⟩ from
        Subtype.ext (T.isTwistedAction.x_ξ i l).eq).map (M.hochschildEnd Finset.univ)) lab).symm

theorem commute_labelledD_wedge (T : TwistedAction M σ) (lab : Fin n → ι) (i : Fin n) :
    Commute (T.labelledD lab) (scalarEnd ι (M.hochschildWedge Finset.univ i)) :=
  (commute_scalarEnd_extensionDifferential
    (M.commute_hochschildEnd_hochschildWedge Finset.univ _ i).symm
    (fun _ => (M.commute_hochschildEnd_hochschildWedge Finset.univ _ i).symm) lab).symm

/-- The action of `x i`. -/
abbrev labelledX (T : TwistedAction M σ) (lab : Fin n → ι) (i : Fin n) :
    Module.End k (T.LabelledHomology lab) :=
  OperatorHomology.act _ (T.commute_labelledD_x lab i)

/-- The action of `y c`. -/
abbrev labelledY (T : TwistedAction M σ) (lab : Fin n → ι) (c : ι) :
    Module.End k (T.LabelledHomology lab) :=
  OperatorHomology.act (coeffMulX (M.HochschildTotal Finset.univ) c)
    (commute_coeffMulX_extensionDifferential c _ _ _).symm

/-- The action of `θ i`. -/
abbrev labelledTheta (T : TwistedAction M σ) (lab : Fin n → ι) (i : Fin n) :
    Module.End k (T.LabelledHomology lab) :=
  OperatorHomology.act _ (T.commute_labelledD_wedge lab i)

/-- Twisted actions on two models of one braid give isomorphic homologies for labelled strands,
compatibly with all the actions. -/
theorem exists_labelledEquiv_of_htpyEquiv [Fintype ι] [DecidableEq ι] (T : TwistedAction M σ)
    (T' : TwistedAction N σ) (lab : Fin n → ι) {β : Braid.BraidGroup n}
    (hM : IsHomBounded M) (hN : IsHomBounded N) (hβM : HtpyEquiv (rouquierBraid k n β) M)
    (hβN : HtpyEquiv (rouquierBraid k n β) N) :
    ∃ e : T.LabelledHomology lab ≃ₗ[k] T'.LabelledHomology lab,
      (∀ a j b : ℤ, (T.labelledPiece lab a j b).map e.toLinearMap =
        T'.labelledPiece lab a j b) ∧
      (∀ c, e.toLinearMap ∘ₗ T.labelledY lab c = T'.labelledY lab c ∘ₗ e.toLinearMap) ∧
      ∀ i, e.toLinearMap ∘ₗ T.labelledX lab i = T'.labelledX lab i ∘ₗ e.toLinearMap ∧
        e.toLinearMap ∘ₗ T.labelledTheta lab i = T'.labelledTheta lab i ∘ₗ e.toLinearMap := by
  obtain ⟨e, hp, hy, hn⟩ := exists_yHomologyEquiv hM hN
    (negHomTrivial_of_htpyEquiv β hβM hβN) (negHomTrivial_of_htpyEquiv β hβN hβM)
    (negHomTrivial_of_htpyEquiv β hβM hβM) (negHomTrivial_of_htpyEquiv β hβN hβN)
    (hβM.symm.trans hβN) (T.isYLift_strictLift Finset.univ lab)
    (T'.isYLift_strictLift Finset.univ lab)
  refine ⟨e, hp, fun c => hy c (commute_coeffMulX_extensionDifferential c _ _ _).symm
    (commute_coeffMulX_extensionDifferential c _ _ _).symm,
    fun i => ⟨hn (hochschildX M Finset.univ i) (hochschildX N Finset.univ i) (fun f => ?_)
      (T.commute_labelledD_x lab i) (T'.commute_labelledD_x lab i),
    hn (M.hochschildWedge Finset.univ i) (N.hochschildWedge Finset.univ i)
      (fun f => hochschildHom_hochschildWedge Finset.univ f i)
      (T.commute_labelledD_wedge lab i) (T'.commute_labelledD_wedge lab i)⟩⟩
  rw [hochschildX, hochschildX, ← hochschildHom_eq_hochschildEnd, ← hochschildHom_eq_hochschildEnd,
    ← hochschildHom_comp, ← hochschildHom_comp]
  congr 1
  exact Subtype.ext (LinearMap.ext (f.2.1 i))

end TwistedAction

end Soergel
