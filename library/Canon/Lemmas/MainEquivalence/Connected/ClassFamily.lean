import Canon.Lemmas.ClassicalLanglands.BeilinsonDrinfeld.ReductiveModel
import Canon.Lemmas.ClassicalLanglands.BunG.Universal.GramDet
import Canon.Lemmas.MainEquivalence.Connected.FrameComponent
import Canon.Lemmas.MainEquivalence.Connected.JoinedMembers

/-!
# The bundles of one class are members of one versal family

For a reductive group on a curve any two bundles of one class, joined by a chain of families over
domains however long, are members of one versal family over a smooth domain.

## Main results

* `ClassicalLanglands.BunPoint.SameClass.exists_isVersalFamily`
-/

noncomputable section

open AlgebraicGeometry CategoryTheory HopfAlgebra
open ClassicalLanglands.BunG
open ClassicalLanglands.Picard (TwoChartCover TwoChartCurve)
open SatakeTheory.CoarseFunctor.Presentation (Restriction restriction)

universe u

namespace ClassicalLanglands.BunPoint

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] (C : TwoChartCover X.hom)
  {E E' E'' A A' : BunPoint X ((Spec (.of H)).asOver (Spec (.of k)))}

/-- The restrictions of a bundle over the ground field to the charts, as a family over it. -/
theorem exists_family_of_bijective (hE : Function.Bijective (algebraMap k E.algebra)) :
    ∃ (T : TwoChartTorsor H C.toTwoChartCurve k) (e : E.algebra →ₐ[k] k) (e' : k →ₐ[k] E.algebra),
      Nonempty (TwoChartTorsor.Hom e (restriction C E).family T) ∧
        Nonempty (TwoChartTorsor.Hom e' T (restriction C E).family) := by
  let e : k ≃ₐ[k] E.algebra := .ofBijective (Algebra.ofId k E.algebra) hE
  obtain ⟨T, ⟨h⟩⟩ := (restriction C E).family.exists_hom e.symm.toAlgHom
  obtain ⟨h', -⟩ := h.exists_factor (χ := e.toAlgHom) (χ' := AlgHom.id k _)
    (AlgHom.ext fun x ↦ (e.apply_symm_apply x).symm) (.id _)
  exact ⟨T, _, _, ⟨h⟩, ⟨h'⟩⟩

variable [CharZero k] [ConnectedSpace (PrimeSpectrum H)] (hH : HopfAlgebra.IsReductive k H)
  (hE : Function.Bijective (algebraMap k E.algebra))

include hH hE

/-- Bundles with a common neighbour are members of one versal family over a smooth domain. -/
theorem exists_isVersalFamily_of_hom (hE' : Function.Bijective (algebraMap k E'.algebra))
    (hE'' : Function.Bijective (algebraMap k E''.algebra)) [IsDomain A.algebra]
    [IsDomain A'.algebra] (m₀ : A ⟶ E) (m₁ : A ⟶ E') (m₁' : A' ⟶ E') (m₂ : A' ⟶ E'') :
    ∃ w : BunPoint X ((Spec (.of H)).asOver (Spec (.of k))), IsDomain w.algebra ∧
      Algebra.Smooth k w.algebra ∧ (restriction C w).family.IsVersalFamily ∧ Nonempty (w ⟶ E) ∧
        Nonempty (w ⟶ E'') := by
  have : Algebra.Smooth k H := hH.1
  obtain ⟨μ, hμ⟩ := hH.exists_isNormalizedIntegral
  obtain ⟨N, c, σ, hc, hσ, -, htop⟩ := HopfAlgebra.exists_isSelfPairing_det_eq_one k H
  obtain ⟨T₀, f₀, f₀', ⟨e₀⟩, ⟨e₀'⟩⟩ := exists_family_of_bijective C hE
  obtain ⟨T₁, f₁, f₁', ⟨e₁⟩, -⟩ := exists_family_of_bijective C hE'
  obtain ⟨T₂, f₂, f₂', ⟨e₂⟩, ⟨e₂'⟩⟩ := exists_family_of_bijective C hE''
  obtain ⟨S, _, _, _, _, U, x₀, x₂, hU, ⟨h₀⟩, ⟨h₂⟩⟩ :=
    TwoChartTorsor.exists_isVersalFamily_of_members hσ hc hμ htop
      (e₀.comp ((restriction C A).hom (restriction C E) m₀))
      (e₁.comp ((restriction C A).hom (restriction C E') m₁))
      (e₁.comp ((restriction C A').hom (restriction C E') m₁'))
      (e₂.comp ((restriction C A').hom (restriction C E'') m₂))
  obtain ⟨M⟩ := nonempty_model U
  let w : BunPoint X ((Spec (.of H)).asOver (Spec (.of k))) := ⟨.of k S, M.E⟩
  let W : Restriction C w := ⟨U, M.q₀, M.q₁, M.isRealisation⟩
  obtain ⟨t₀, -⟩ := W.exists_hom_eq (restriction C E) (f := CommAlgCat.ofHom (f₀'.comp x₀))
    (e₀'.comp h₀)
  obtain ⟨t₂, -⟩ := W.exists_hom_eq (restriction C E'') (f := CommAlgCat.ofHom (f₂'.comp x₂))
    (e₂'.comp h₂)
  exact ⟨w, ‹IsDomain S›, ‹Algebra.Smooth k S›, hU.of_formallySmooth
    (W.hom (restriction C w) (𝟙 w)) (.of_bijective Function.bijective_id), ⟨⟨_, t₀⟩⟩, ⟨⟨_, t₂⟩⟩⟩

/-- **The bundles of one class are members of one versal family** over a smooth domain. -/
theorem SameClass.exists_isVersalFamily (h : E.SameClass E') :
    ∃ w : BunPoint X ((Spec (.of H)).asOver (Spec (.of k))), IsDomain w.algebra ∧
      Algebra.Smooth k w.algebra ∧ (restriction C w).family.IsVersalFamily ∧ Nonempty (w ⟶ E) ∧
        Nonempty (w ⟶ E') := by
  refine h.imp (P := fun F ↦ ∃ w : BunPoint X _, IsDomain w.algebra ∧ Algebra.Smooth k w.algebra ∧
    (restriction C w).family.IsVersalFamily ∧ Nonempty (w ⟶ E) ∧ Nonempty (w ⟶ F)) ?_ ?_
  · rintro F F' ⟨h₁, h₂, A, _, -, ⟨m⟩, ⟨m'⟩⟩ ⟨w, _, -, -, ⟨m₀⟩, ⟨m₁⟩⟩
    exact exists_isVersalFamily_of_hom C hH hE h₁ h₂ m₀ m₁ m m'
  · obtain ⟨-, -, A, _, -, ⟨m⟩, -⟩ := joined_of_hom hE hE (𝟙 E)
    exact exists_isVersalFamily_of_hom C hH hE hE hE m m m m

end ClassicalLanglands.BunPoint
