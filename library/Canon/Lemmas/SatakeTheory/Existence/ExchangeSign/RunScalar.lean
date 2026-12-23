import Canon.LanglandsStatement.DetRatio
import Canon.Lemmas.LanglandsTheory.RunPush.RunPushMap
import Canon.Lemmas.LanglandsTheory.Tori.OnePointDisc
import Canon.Lemmas.LanglandsSpectral.HK.RunFamilies
import Canon.Lemmas.SatakeTheory.Existence.ExchangeSign.WeightScalar

/-!
# The scalar of an automorphism on the relative determinant of a run

Let the bundles before and after a run at one point have bases of adjoint sections in which agreeing
sections have coordinates that differ by powers of a coordinate at the point.  An automorphism of
the chain over the identity of the parameters that multiplies these coordinates by the same powers
of a unit multiplies the relative determinant by a power of the value of the unit at the point.

## Main results

* `SatakeTheory.eq_zpow_smul_of_isRunPushed`
-/

noncomputable section

universe u w

open AlgebraicGeometry CategoryTheory ClassicalLanglands HopfAlgebra LanglandsStatement
  LanglandsSpectral
open LanglandsStatement.ChainPoint (pushBefore pushAfter IsRunPushed)
open LanglandsStatement.PuncturedDiscData (functionsFunctor)

namespace SatakeTheory

/-- **The scalar of an automorphism on the relative determinant of a run**, from its eigenvalues. -/
theorem eq_zpow_smul_of_isRunPushed {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
    (hH : IsReductive k H) {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
    {A : ChainPoint.{u, w} X (hopfGroup k H)} {g : ChainPoint.Hom A A}
    (hg : ∀ r : A.algebra, g.map.hom r = r) {D : RootSet A.operation}
    (h : RootSet.IsComap g.operation D D) (hone : (A.discOn D.labels).points.card = 1)
    {ϖ : functionsFunctor.obj (A.discOn D.labels)}
    (hϖ : A.graphsSumIdeal D.labels = Ideal.span {ϖ}) {d : ℕ}
    (hd : Module.finrank k (adjointComodule k H) = d)
    (e₀ : Module.Basis (Fin d) (functionsFunctor.obj (A.discOn D.labels))
      (A.SectionsOn D.labels D.before))
    (e₁ : Module.Basis (Fin d) (functionsFunctor.obj (A.discOn D.labels))
      (A.SectionsOn D.labels D.after)) {w : Fin d → ℤ} (hw : ∑ i, w i = 0) {A' : Type u}
    [CommRing A'] {ρ : functionsFunctor.obj (A.discOn D.labels) →+* A'} {z : A'ˣ} (hz : ρ ϖ = z)
    (hΓ : ∀ p, p ∈ A.agreeing D.agreesOff_before_after ↔ ∀ i,
      ρ (e₀.repr p.1 i) * (z ^ w i : A'ˣ) = ρ (e₁.repr p.2 i))
    {u : (functionsFunctor.obj (A.discOn D.labels) : Type u)ˣ}
    (h₀ : ∀ x i, e₀.repr (pushBefore g h x) i =
      (u ^ w i : (functionsFunctor.obj (A.discOn D.labels) : Type u)ˣ) * e₀.repr x i)
    (h₁ : ∀ x i, e₁.repr (pushAfter g h x) i =
      (u ^ w i : (functionsFunctor.obj (A.discOn D.labels) : Type u)ˣ) * e₁.repr x i)
    {c : (A.algebra : Type u)ˣ} (hc : u.val - (A.discOn D.labels).baseHom c.val ∈ Ideal.span {ϖ})
    {ω ω' : A.RunDet D} (hω : IsRunPushed g h ω ω') :
    ω' = (c ^ ∑ i, w i ^ 2 : (A.algebra : Type u)ˣ).val • ω := by
  cases subsingleton_or_nontrivial (A.algebra : Type u)
  · have := Module.subsingleton A.algebra (A.RunDet D)
    exact Subsingleton.elim _ _
  obtain ⟨π, hπ, -⟩ := LanglandsTheory.exists_retraction_disc (D := A.discOn D.labels)
    (discOn_punctured A) hone
  have hc' : π u = c.val := by
    have h := (hπ _).2 (hϖ.ge hc)
    rw [map_sub, sub_eq_zero] at h
    exact h.trans (π.commutes _)
  obtain ⟨e, he⟩ := exists_isStage_agreeing hH A D.agreesOff_before_after
  let M := e + ∑ i, (w i).natAbs
  have hM : ∀ i, 0 ≤ (M : ℤ) + w i := fun i => by
    have h : (w i).natAbs ≤ M := (Finset.single_le_sum (f := fun i => (w i).natAbs)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans (Nat.le_add_left _ _)
    omega
  have hK := (he M (Nat.le_add_right _ _)).1
  rw [hone, mul_one, hd] at hK
  have hA := eq_zero_of_mem_agreeing hH A D.agreesOff_before_after
  obtain ⟨E, hE⟩ := exists_runFamilyEquiv hH A D
  have hp : RankedDet.IsPushedBy (pushBefore g h) (pushAfter g h) (E ω).1 (E ω').1 :=
    Eq.mpr (congrArg₂ (RankedDet.IsPushedBy _ _) (hE ω) (hE ω'))
      ((LanglandsTheory.isRunPushed_iff_family hH g h ω ω').1 hω)
  exact E.injective ((eq_zpow_smul_of_isPushedBy hA.1 hA.2
    (exists_stage_le_agreeing hH A D.agreesOff_before_after) hK e₀ e₁ hw hM hϖ π
    (fun s hs => Ideal.mem_span_singleton.1 (hϖ.le ((hπ s).1 hs))) hz hΓ hg h₀ h₁ hc' hp).trans
      (map_smul E _ ω).symm)

end SatakeTheory
