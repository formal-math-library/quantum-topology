import Canon.Lemmas.MainEquivalence.Connected.ConstantReduction
import Canon.Lemmas.MainEquivalence.Slice.LeviClass
import Canon.Lemmas.MainEquivalence.Slice.ParabolicConjugates
import Canon.MainEquivalence.SliceMember

/-!
# Classes with a reducible local system

A local system that is not irreducible lies in one class with the bundle of a local system for a
maximal Levi subgroup.

## Main results

* `MainEquivalence.sameClass_leviBundle`: induced bundles of one class.
* `MainEquivalence.exists_isFundamental_levi`: the fundamental cocharacters of a Levi subgroup.
* `MainEquivalence.exists_levi_sameClass`: the maximal Levi subgroup.
* `MainEquivalence.SliceBundle.Member.sameClass`: the members of a slice are of one class.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory ClassicalLanglands ClassicalLanglands.BunG HopfAlgebra
  HopfAlgebra.BorelTorus PositiveGradedBialgebra SatakeTheory.Parabolic TensorProduct
open ClassicalLanglands.Picard (TwoChartCover TwoChartCurve)
open SatakeTheory.CoarseFunctor.Presentation (Restriction)

namespace MainEquivalence

section Levi

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] {Λ : Type u} [AddCommGroup Λ]

/-- Local systems of one class for a Levi subgroup give bundles of one class. -/
theorem sameClass_leviBundle {T : CharacterAction k H Λ} {l : Λ →+ ℤ}
    {F F' : BunPoint X (leviGroup T l)} (h : F.SameClass F') :
    (leviBundle F).SameClass (leviBundle F') :=
  haveI := StatementNotions.isAffineHom_asOver k H
  haveI := StatementNotions.locallyOfFinitePresentation_asOver k H
  (h.induced (leviToParabolic T l)).induced (parabolicInclusion T l)

variable [IsAlgClosed k] [CharZero k] [ConnectedSpace (PrimeSpectrum H)] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ]

/-- Levi subgroups have fundamental cocharacters if the group has. -/
theorem exists_isFundamental_levi (hH : IsReductive k H) {P : BorelTorus k H Λ} {l : Λ →+ ℤ}
    (hl : P.IsDominant l) (hP : ∀ α ∈ P.simpleRoots, ∃ l, P.IsFundamental α l) :
    ∀ α ∈ (leviBorelTorus hH P l).simpleRoots, ∃ m, (leviBorelTorus hH P l).IsFundamental α m := by
  intro β hβ
  have hs := simpleRoots_leviBorelTorus hH P hl
  rw [hs] at hβ
  obtain ⟨m, hm, h₁, h₂⟩ := hP β hβ.1
  refine ⟨m, fun γ hγ ↦ hm γ ?_, h₁, fun γ hγ ↦ h₂ γ ?_⟩
  · rw [positiveRoots_leviBorelTorus] at hγ
    exact hγ.1
  · rw [hs] at hγ
    exact hγ.1

variable [IsSmoothProjectiveCurve X.hom]

/-- **A reducible local system is of one class with one that comes from a maximal Levi
subgroup.** -/
theorem exists_levi_sameClass (hH : IsReductive k H) {P : BorelTorus k H Λ}
    (hP : ∀ α ∈ P.simpleRoots, ∃ l, P.IsFundamental α l)
    {B : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k)))}
    (hB : Function.Bijective (algebraMap k B.toBunPoint.algebra)) (h : ¬ B.IsIrreducible) :
    ∃ α ∈ P.simpleRoots, ∃ (l : Λ →+ ℤ) (_ : P.IsFundamental α l)
      (σ : LocalSystemPoint X (leviGroup (innerAction P.torus) l)),
      Function.Bijective (algebraMap k σ.toBunPoint.algebra) ∧
        (leviBundle σ.toBunPoint).SameClass B.toBunPoint := by
  obtain ⟨H', _, _, π, hπ, hπ', Q, c', w, -⟩ := exists_reduction_of_not_isIrreducible hH hB h
  obtain ⟨α, hα, hg⟩ := exists_simpleRoot_of_isParabolic hH P hπ hπ'
  obtain ⟨l, hl⟩ := hP α hα
  obtain ⟨g, hg⟩ := hg l hl
  exact ⟨α, hα, l, hl, exists_levi_sameClass_of_reduction hB hg c' w⟩

end Levi

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {C : TwoChartCover X.hom} {E : C.toTwoChartCurve.CoordinateFields}
  {F : Type u} [Field F] [Algebra k F] {ψ : k ⊗[k] C.toTwoChartCurve.A →ₐ[k] F}
  {d : Derivation k F F} {P : BorelTorus k H Λ} {l : Λ →+ ℤ} {n : ℕ} {V : WeightRep P.torus n}
  {S : SliceBundle E ψ d V l}

/-- Members of a slice are of one class with the bundle of the slice. -/
theorem SliceBundle.Member.sameClass {ρ : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k)))}
    (x : S.Member ρ) (hρ : Function.Bijective (algebraMap k ρ.toBunPoint.algebra))
    {b : BunPoint X ((Spec (.of H)).asOver (Spec (.of k)))}
    (hb : Function.Bijective (algebraMap k b.algebra)) {W : Restriction C b}
    (w : TwoChartTorsor.Hom (Algebra.ofId k _) S.torsor W.family) :
    ρ.toBunPoint.SameClass b := by
  let e : ρ.toBunPoint.algebra →ₐ[k] b.algebra :=
    (Algebra.ofId k _).comp (AlgEquiv.ofBijective (Algebra.ofId k _) hρ).symm.toAlgHom
  have he : Algebra.ofId k _ = e.comp (Algebra.ofId k _) := Subsingleton.elim _ _
  obtain ⟨h, -⟩ := x.hom.exists_factor he w
  obtain ⟨t, -⟩ := Restriction.exists_hom_eq _ W (f := CommAlgCat.ofHom e) h
  exact (BunPoint.joined_of_hom hρ hb ⟨_, t⟩).sameClass

end MainEquivalence

end
