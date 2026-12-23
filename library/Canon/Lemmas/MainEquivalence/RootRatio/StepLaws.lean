import Canon.Lemmas.MainEquivalence.RootRatio.ScalarSpan
import Canon.Lemmas.MainEquivalence.RootRatio.StepFrameChange
import Canon.Lemmas.MainEquivalence.RootRatio.StepScalar

/-!
# Laws of the functions of maps of the values of a line along a step

## Main results

* `MainEquivalence.RootRatio.IsStepScalar.det_mul_eq`: other frames change the functions by
  determinants.
* `MainEquivalence.RootRatio.IsStepScalar.eq_of_append`: frames modulo smaller lattices.
* `MainEquivalence.RootRatio.span_range_stepScalar`: the functions have no common zero.
-/

noncomputable section

universe u w

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry Opposite TopologicalSpace Module
open AlgebraicGeometry.DetCohomology AlgebraicGeometry.SchemeTorsor
open ClassicalLanglands hiding associatedBundle
open HopfAlgebra LanglandsStatement LanglandsSpectral LanglandsTheory SatakeTheory
open LanglandsStatement.FactorisationOperation (colour Label)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace MainEquivalence.RootRatio

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {A : GlobalChain.{u, w} X (hopfGroup k H)} {B : ColourChain.{u, w} X (hopfGroup k H)}
  {V : FDComod.{u, u} k H} {hB : (colour B.chain.operation).isHecke = true} {m p q e e' : ℕ}
  {f : CrossChain A B} {U₀ U₁ : X.left.affineOpens} {g : Γ(X.left, U₀.1 ⊓ U₁.1)}
  {hcov : U₀.1 ⊔ U₁.1 = ⊤} {L : StackLine (bunStack X (hopfGroup k H))} {ev : TwistedEval V g L}
  {D : RootSet B.chain.operation} {hD : D.labels = Set.univ}
  {T : DiscTwist (runDiscSquare f D.labels D.before) g} {v v' : Fin p → OuterBundle B.chain V hB}
  {u u' : Fin q → OuterBundle B.chain V hB} {r : f.LineRatio L D.before D.after rfl rfl}
  {t t' : B.chain.algebra}

/-- **Other frames change the functions by determinants.** -/
theorem IsStepScalar.det_mul_eq (h : IsStepFrame D e v u) (h' : IsStepFrame D e v' u')
    {a : Matrix (Fin p) (Fin p) B.chain.algebra} {b : Matrix (Fin q) (Fin q) B.chain.algebra}
    (ha : ∀ l, v' l - ∑ j, a l j • v j ∈ deepRange V hB D.before e)
    (hb : ∀ l, u' l - ∑ j, b l j • u j ∈ deepRange V hB D.before e)
    (hs : IsStepScalar f hcov ev hD T e v u r t) (hs' : IsStepScalar f hcov ev hD T e v' u' r t') :
    b.det * t' = a.det * t := by
  obtain ⟨v, u, c, M, hl, rfl, rfl, hc, hs⟩ := hs
  obtain ⟨v', rfl⟩ := exists_bundleRestrict_eq hD h'.before.mem
  obtain ⟨u', rfl⟩ := exists_bundleRestrict_eq hD h'.after.mem
  have hA : IsFrameChange (beforeSide f D) e (beforeSections f v) (beforeSections f v') a :=
    isFrameChange_of_deepRange f (hL := D.labels_nonempty) (agreesOff_refl D.before D.labels) hB hD
      (agreesOff_refl D.before D.labels) ha
  have hA' : IsFrameChange (beforeSide f D) e (afterSections f u) (afterSections f u') b :=
    isFrameChange_of_deepRange f (hL := D.labels_nonempty) (agreesOff_refl D.before D.labels) hB hD
      (agreesOff_symm D.agreesOff_before_after) hb
  exact hs.det_mul_eq hA hA' (isFrame_beforeSections hD h.before)
    (isFrame_afterSections hD hl h.after) (isFrame_beforeSections hD h'.before)
    (isFrame_afterSections hD hl h'.after) (hs'.isFrameScalar hc)

variable [Algebra.FiniteType k H]

/-- **Frames modulo a smaller lattice**, completed by the same sections of the larger one, give the
same functions. -/
theorem IsStepScalar.eq_of_append (he : e ≤ e') {w : Fin m → OuterBundle B.chain V hB}
    (hw : ∀ l, w l ∈ deepRange V hB D.before e) (h : IsStepFrame D e v u)
    (h' : IsStepFrame D e' (Fin.append w v) (Fin.append w u))
    (hs : IsStepScalar f hcov ev hD T e v u r t)
    (hs' : IsStepScalar f hcov ev hD T e' (Fin.append w v) (Fin.append w u) r t') : t' = t := by
  obtain ⟨v, u, c, M, hl, rfl, rfl, hc, hs⟩ := hs
  obtain ⟨v', u', c', M', hl', h₁, h₂, hc', hs'⟩ := hs'
  have e₃ := (existsUnique_extension r).unique hc hc'
  subst e₃
  rw [h₁, h₂] at h'
  exact hs.eq_of_append f (hL := D.labels_nonempty) (agreesOff_refl D.before D.labels) hB hD
    (agreesOff_refl D.before D.labels) (agreesOff_symm D.agreesOff_before_after) he hw h₁.symm
    h₂.symm (isFrame_beforeSections hD h.before) (isFrame_afterSections hD hl h.after)
    (isFrame_beforeSections hD h'.before) (isFrame_afterSections hD hl' h'.after) hs'

/-- **The functions have no common zero.** -/
theorem span_range_stepScalar (h : IsStepFrame D e v u)
    {s : f.LineRatio L D.before D.after rfl rfl → B.chain.algebra}
    (hs : ∀ r, IsStepScalar f hcov ev hD T e v u r (s r)) : Ideal.span (Set.range s) = ⊤ := by
  obtain ⟨-, -, -, M, hl, -⟩ := hs 0
  obtain ⟨v, rfl⟩ := exists_bundleRestrict_eq hD h.before.mem
  obtain ⟨u, rfl⟩ := exists_bundleRestrict_eq hD h.after.mem
  choose b hb _ using fun r : f.LineRatio L D.before D.after rfl rfl => existsUnique_extension r
  exact ideal_span_range_frameScalar (hG := hl) (span_range_baseCut f L hb)
    (isFrame_beforeSections hD h.before) (isFrame_afterSections hD hl h.after)
    fun r => (hs r).isFrameScalar (hb r)

end MainEquivalence.RootRatio
