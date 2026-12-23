import Canon.Lemmas.MainEquivalence.Slice.CoordinateFrames
import Canon.Lemmas.MainEquivalence.Slice.MaximalLevi
import Canon.Lemmas.MainEquivalence.Slice.SliceBundles
import Canon.Lemmas.MainEquivalence.Slice.SliceFamilies

/-!
# Irreducible local systems in the class of a reducible one

On a curve of genus at least two a reducible local system lies in one class with the members of a
slice family, and some of these are irreducible. If a property of local systems holds for the
reducible ones and spreads over slice families, it holds for an irreducible local system in each
class with a reducible one.

## Main results

* `MainEquivalence.exists_sliceFamily`: the slice family of a local system of a maximal Levi
  subgroup.
* `MainEquivalence.exists_isIrreducible_sameClass`: each class has irreducible local systems.
* `MainEquivalence.exists_isIrreducible_of_slice`: properties that spread over slice families.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory ClassicalLanglands CurveField HopfAlgebra
  HopfAlgebra.BorelTorus PositiveGradedBialgebra SatakeTheory.Parabolic
open SatakeTheory.MainEquivalence (curveGenus)

namespace MainEquivalence

section Finite

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {H : Type u} [CommRing H]
  [HopfAlgebra k H]

theorem bijective_leviBundle [Algebra.FiniteType k H] {Λ : Type u} [AddCommGroup Λ]
    {T : CharacterAction k H Λ} {l : Λ →+ ℤ} {b : BunPoint X (leviGroup T l)}
    (hb : Function.Bijective (algebraMap k b.algebra)) :
    Function.Bijective (algebraMap k (leviBundle b).algebra) := by
  unfold leviBundle
  exact hb

/-- The parameters of a slice family are of finite type. -/
theorem SliceFamily.finiteType [IsAlgClosed k] [IsSeparated X.hom]
    [SmoothOfRelativeDimension 1 X.hom] {R : Type u} [CommRing R] [Algebra k R]
    [Algebra.FiniteType k R] {s : R} (S : SliceFamily H X s) :
    Algebra.FiniteType k S.family.toBunPoint.algebra := by
  let _ := S.param.toRingHom.toAlgebra
  have : IsScalarTower k R S.family.toBunPoint.algebra :=
    .of_algebraMap_eq' S.param.comp_algebraMap.symm
  have : Algebra.FiniteType k (MvPolynomial Bool R) := .trans ‹_› inferInstance
  let v : Bool → S.family.toBunPoint.algebra := fun b => Bool.rec S.neg S.pos b
  exact .of_surjective ((MvPolynomial.aeval v).restrictScalars k : MvPolynomial Bool R →ₐ[k] _)
    S.exists_eq

end Finite

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] (hX : 2 ≤ curveGenus X)
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H) {Λ : Type u} [AddCommGroup Λ]
  [Module.Free ℤ Λ] [Module.Finite ℤ Λ]

include hX hH

section Levi

variable {P : BorelTorus k H Λ} (hP : ∀ α ∈ P.simpleRoots, ∃ l, P.IsFundamental α l) {α : Λ}
  (hα : α ∈ P.simpleRoots) {l : Λ →+ ℤ} (hl : P.IsFundamental α l)
  {σ : LocalSystemPoint X (leviGroup (innerAction P.torus) l)}
  (hσ : Function.Bijective (algebraMap k σ.toBunPoint.algebra)) (hσ' : σ.IsIrreducible)

include hP hα hl hσ hσ'

/-- The class of the bundle of an irreducible local system of a maximal Levi subgroup has an
irreducible local system. -/
theorem exists_isIrreducible_leviBundle :
    ∃ A : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k))),
      Function.Bijective (algebraMap k A.toBunPoint.algebra) ∧ A.IsIrreducible ∧
        A.toBunPoint.SameClass (leviBundle σ.toBunPoint) := by
  have := Algebra.FinitePresentation.of_finiteType.1 ‹Algebra.FiniteType k H›
  obtain ⟨C, E, F, _, _, _, ψ, d, hE, hψ, hd, -⟩ := exists_coordinateFrame X
  obtain ⟨n, -, V, hV⟩ := exists_weightRep P.torus
  obtain ⟨S, W, ⟨w⟩⟩ := exists_sliceBundle hψ hd hE hX hH hα hl V hσ hσ'
  obtain ⟨A, ρ, hA, hA', hρ, hAρ, x, -⟩ :=
    S.exists_isIrreducible_sameClass hH hP hl hE hψ hd hV
  exact ⟨A, hA, hA', hAρ.trans (x.sameClass hρ (bijective_leviBundle hσ) w)⟩

/-- **The class of the bundle of an irreducible local system of a maximal Levi subgroup** has the
members of a slice family. -/
theorem exists_sliceFamily [LieAlgebra.IsKilling k (PointDerivation k H)] :
    ∃ (f : Polynomial k)
      (G : SliceFamily H X (algebraMap (Polynomial k) (Localization.Away f) .X))
      (ρ : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k)))) (_ : G.family ⟶ ρ),
      f.eval 0 ≠ 0 ∧ IsDomain G.family.toBunPoint.algebra ∧
        Function.Bijective (algebraMap k ρ.toBunPoint.algebra) ∧
          ρ.toBunPoint.SameClass (leviBundle σ.toBunPoint) := by
  have := Algebra.FinitePresentation.of_finiteType.1 ‹Algebra.FiniteType k H›
  obtain ⟨C, E, F, _, _, _, ψ, d, hE, hψ, hd, -⟩ := exists_coordinateFrame X
  obtain ⟨n, -, V, hV⟩ := exists_weightRep P.torus
  obtain ⟨S, W, ⟨w⟩⟩ := exists_sliceBundle hψ hd hE hX hH hα hl V hσ hσ'
  obtain ⟨f, G, ρ, m, x, hf, hG, hρ, -⟩ := S.exists_sliceFamily hH hP hα hl hE hψ hd hV
  exact ⟨f, G, ρ, m, hf, hG, hρ, x.sameClass hρ (bijective_leviBundle hσ) w⟩

end Levi

variable (P : BorelTorus k H Λ) (hP : ∀ α ∈ P.simpleRoots, ∃ l, P.IsFundamental α l)
  {B : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k)))}
  (hB : Function.Bijective (algebraMap k B.toBunPoint.algebra))

include hP hB

/-- **Each class of local systems has irreducible ones**, for a group with fundamental
cocharacters. -/
theorem exists_isIrreducible_sameClass :
    ∃ A : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k))),
      Function.Bijective (algebraMap k A.toBunPoint.algebra) ∧ A.IsIrreducible ∧
        A.toBunPoint.SameClass B.toBunPoint := by
  induction hn : P.simpleRoots.ncard using Nat.strong_induction_on generalizing H with
  | _ n ih =>
  by_cases h : B.IsIrreducible
  · exact ⟨B, hB, h, .refl _⟩
  obtain ⟨α, hα, l, hl, σ, hσ, hσB⟩ := exists_levi_sameClass hH hP hB h
  have : Algebra.FiniteType k (H ⧸ fixedIdeal (innerAction P.torus) l) :=
    .of_surjective (Ideal.Quotient.mkₐ k _) (Ideal.Quotient.mkₐ_surjective k _)
  have hs := simpleRoots_leviBorelTorus hH P hl.1
  obtain ⟨σ', hσ', hi, hc⟩ := ih _ (by
    rw [← hn, hs]
    exact Set.ncard_lt_ncard ⟨fun β hβ => hβ.1, fun h => by simpa [hl.2.1] using (h hα).2⟩
      (P.finite_positiveRoots.subset fun β hβ => hβ.1)) (isReductive_levi hH P l)
    (leviBorelTorus hH P l) (exists_isFundamental_levi hH hl.1 hP) hσ rfl
  obtain ⟨A, hA, hA', hAσ⟩ := exists_isIrreducible_leviBundle hX hH hP hα hl hσ' hi
  exact ⟨A, hA, hA', (hAσ.trans (sameClass_leviBundle hc)).trans hσB⟩

variable [LieAlgebra.IsKilling k (PointDerivation k H)]

/-- **A reducible local system lies in one class with the members of a slice family.** -/
theorem exists_sliceFamily_sameClass (hB' : ¬ B.IsIrreducible) :
    ∃ (f : Polynomial k)
      (G : SliceFamily H X (algebraMap (Polynomial k) (Localization.Away f) .X)),
      f.eval 0 ≠ 0 ∧ IsDomain G.family.toBunPoint.algebra ∧
        ∀ (ρ : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k)))) (_ : G.family ⟶ ρ),
          Function.Bijective (algebraMap k ρ.toBunPoint.algebra) →
            ρ.toBunPoint.SameClass B.toBunPoint := by
  obtain ⟨α, hα, l, hl, σ, hσ, hσB⟩ := exists_levi_sameClass hH hP hB hB'
  have : Algebra.FiniteType k (H ⧸ fixedIdeal (innerAction P.torus) l) :=
    .of_surjective (Ideal.Quotient.mkₐ k _) (Ideal.Quotient.mkₐ_surjective k _)
  obtain ⟨σ', hσ', hi, hc⟩ := exists_isIrreducible_sameClass hX (isReductive_levi hH P l)
    (leviBorelTorus hH P l) (exists_isFundamental_levi hH hl.1 hP) hσ
  obtain ⟨f, S, ρ₀, m₀, hf, hS, h₀, hρ₀⟩ := exists_sliceFamily hX hH hP hα hl hσ' hi
  refine ⟨f, S, hf, hS, fun ρ m hρ => ?_⟩
  exact (BunPoint.Joined.sameClass ⟨hρ, h₀, S.family.toBunPoint, hS, S.finiteType, ⟨m.toBunHom⟩,
    ⟨m₀.toBunHom⟩⟩).trans ((hρ₀.trans (sameClass_leviBundle hc)).trans hσB)

/-- **A property of local systems** that holds for the reducible ones and spreads over slice
families holds for an irreducible local system in each class with a reducible one. -/
theorem exists_isIrreducible_of_slice
    {U : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k))) → Prop}
    (hU : ∀ A, IsField A.toBunPoint.algebra → ¬ A.IsIrreducible → U A)
    (hE : ∀ f : Polynomial k, f.eval 0 ≠ 0 →
      ∀ S : SliceFamily H X (algebraMap (Polynomial k) (Localization.Away f) .X),
        (∀ ρ (m : S.family ⟶ ρ), IsField ρ.toBunPoint.algebra →
          m.toBunHom.map.hom (S.param (algebraMap (Polynomial k) _ .X)) = 0 → U ρ) →
        ∃ (ρ : _) (m : S.family ⟶ ρ), Function.Bijective (algebraMap k ρ.toBunPoint.algebra) ∧
          m.toBunHom.map.hom (S.param (algebraMap (Polynomial k) _ .X)) ≠ 0 ∧ U ρ)
    (hB' : ¬ B.IsIrreducible) :
    ∃ A : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k))),
      Function.Bijective (algebraMap k A.toBunPoint.algebra) ∧ A.IsIrreducible ∧
        A.toBunPoint.SameClass B.toBunPoint ∧ U A := by
  obtain ⟨f, S, hf, _, hS⟩ := exists_sliceFamily_sameClass hX hH P hP hB hB'
  obtain ⟨ρ, m, hρ, hm, hρU⟩ := hE f hf S fun ρ m hρ h => hU _ hρ (S.not_isIrreducible m hρ h)
  exact ⟨ρ, hρ, S.isIrreducible m hρ hm, hS ρ m hρ, hρU⟩

end MainEquivalence

end
