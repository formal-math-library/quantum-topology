import Canon.Lemmas.MainEquivalence.DeepBundles.UniversalBundle
import Canon.Lemmas.MainEquivalence.DeepBundles.UniversalPoint
import Canon.Lemmas.MainEquivalence.Punctured.FreeVariables
import Canon.Lemmas.MainEquivalence.Torsors.FibreProductTypes
import Canon.Lemmas.MainEquivalence.Torsors.SplitHomomorphisms

/-!
# Universal bundles over a bundle for a quotient group

Let `H` be contracted to a quotient `L`. If the coordinates of the kernel have frames of the first
cohomology on a bundle for `L`, then the bundles for `H` over it have an initial object, and its
algebra is a polynomial ring. For a fibre product of groups one such object gives another.

## Main results

* `MainEquivalence.exists_isInitial_of_isCohomologyFrame`: the universal bundle.
* `MainEquivalence.exists_isInitial_of_isPullback`: fibre products.
-/

noncomputable section

universe u

open CategoryTheory hiding inducedFunctor
open AlgebraicGeometry BunUnipotent ClassicalLanglands ClassicalLanglands.BunG HopfAlgebra
open LanglandsTheory.BunPicard LanglandsSpectral
open ClassicalLanglands.Picard (TwoChartCover)
open SatakeTheory.CoarseFunctor.Presentation (Restriction)

namespace MainEquivalence

/-- **Universal bundles for a fibre product of groups**: a universal bundle for `P` over a bundle
for `M` gives one for the fibre product `B` over a bundle for `B'`. -/
theorem exists_isInitial_of_isPullback {k : Type u} [Field k] {X B B' P M : Over (Spec (.of k))}
    [GrpObj B] [GrpObj B'] [GrpObj P] [GrpObj M] {a : B ⟶ P} {ρ : B ⟶ B'} {π : P ⟶ M} {i : B' ⟶ M}
    [IsMonHom a] [IsMonHom ρ] [IsMonHom π] [IsMonHom i] [IsAffineHom B'.hom] [Flat B'.hom]
    [LocallyOfFinitePresentation B'.hom] [IsAffineHom P.hom] [Flat P.hom]
    [LocallyOfFinitePresentation P.hom] [IsAffineHom M.hom] [Flat M.hom]
    [LocallyOfFinitePresentation M.hom] (hP : IsPullback a ρ π i) {σ : M ⟶ P} (hσ : σ ≫ π = 𝟙 M)
    {W : BunPoint X B'} {E₁ : BundlesOfType X π ((inducedFunctor X i).obj W)} {n : ℕ}
    {x : Fin n → E₁.right.algebra} (hx : IsFreeExtension E₁.hom.map x)
    (hE : Nonempty (Limits.IsInitial E₁)) :
    ∃ (E : BundlesOfType X ρ W) (n : ℕ) (x : Fin n → E.right.algebra),
      IsFreeExtension E.hom.map x ∧ Nonempty (Limits.IsInitial E) := by
  have := flat_of_section hσ
  have := locallyOfFinitePresentation_left π
  have : Surjective (σ.left ≫ π.left) := by
    rw [← Over.comp_left, hσ]
    exact inferInstanceAs (Surjective (𝟙 M.left))
  have : Surjective π.left := .of_comp σ.left π.left
  obtain ⟨β, b, hβ⟩ := exists_inducedSquare X hP.w
  have := isEquivalence_fibreProductTypes hP hβ W
  let Φ := fibreProductTypes β W
  let j : E₁ ≅ Φ.obj (Φ.objPreimage E₁) := (Φ.objObjPreimageIso E₁).symm
  refine ⟨Φ.objPreimage E₁, n, _, hx.of_iso (.refl _)
    ((BundlesOfType.toAlgebra X π _).mapIso j) ?_, hE.map fun h ↦ ?_⟩
  · have h : E₁.hom.map ≫ j.hom.right.map = 𝟙 _ ≫ (Φ.objPreimage E₁).hom.map ≫
        (β.hom.app (Φ.objPreimage E₁).right).map :=
      congrArg BunPoint.Hom.map (StructuredArrow.w j.hom)
    rw [(hβ _).1] at h
    exact (h.trans (congrArg (𝟙 _ ≫ ·) (Category.comp_id _))).symm
  · exact Limits.IsInitial.isInitialOfObj Φ _ (h.ofIso j)

variable {k H L : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H] [CommRing L]
  [HopfAlgebra k L] [Algebra.FinitePresentation k H] [Algebra.FinitePresentation k L]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {C : TwoChartCover X.hom}
  {i : H →ₐc[k] L} {r : L →ₐc[k] H}
  [IsAffineHom ((Spec (.of L)).asOver (Spec (CommRingCat.of k))).hom]
  [Flat ((Spec (.of L)).asOver (Spec (CommRingCat.of k))).hom]
  [LocallyOfFinitePresentation ((Spec (.of L)).asOver (Spec (CommRingCat.of k))).hom]
  (hir : ∀ x, i (r x) = x)
  (hsec : ∀ {S : Type u} [CommRing S] [Algebra k S] {E : AffineTorsor k H S}
    {V : AffineTorsor k L S} (h : HomAlong r (AlgHom.id k S) V E),
    ∃ σ : HomAlong i (AlgHom.id k S) E V, σ.toAlgHom.comp h.toAlgHom = AlgHom.id k V.A)
  (𝒞 : TwistedCoordinates i r)

include hir hsec

/-- **The universal bundle over a bundle for a quotient group** on which the coordinates of the
kernel have frames of the first cohomology. -/
theorem exists_isInitial_of_isCohomologyFrame
    {F : BunPoint X ((Spec (.of L)).asOver (Spec (.of k)))} (A : Restriction C F)
    {m : 𝒞.Level → ℕ} {b : ∀ d, Fin (m d) → A.family.P.rows (𝒞.matrix d)}
    (hb : ∀ d, IsCohomologyFrame A.family (𝒞.matrix d) (b d)) :
    ∃ (E : BundlesOfType X (groupMap r) F) (n : ℕ) (x : Fin n → E.right.algebra),
      IsFreeExtension E.hom.map x ∧ Nonempty (Limits.IsInitial E) := by
  have := 𝒞.finite
  have := Fintype.ofFinite 𝒞.Level
  let ε : (Σ d, Fin (m d)) ≃ Fin (Fintype.card (Σ d, Fin (m d))) := Fintype.equivFin _
  let R := MvPolynomial (Fin (Fintype.card (Σ d, Fin (m d)))) F.algebra
  obtain ⟨W, ⟨w⟩⟩ := A.family.exists_hom (IsScalarTower.toAlgHom k F.algebra R)
  let U : ChartFamily L C.toTwoChartCurve := ⟨.of k R, W⟩
  let u : (⟨F.algebra, A.family⟩ : ChartFamily _ _) ⟶ U := ⟨CommAlgCat.ofHom _, w⟩
  obtain ⟨s, hs⟩ := 𝒞.exists_isUniversalPoint (F := ⟨F.algebra, A.family⟩) hb u
    ((MvPolynomial.renameEquiv F.algebra ε).restrictScalars k) fun x ↦ MvPolynomial.rename_C ε x
  obtain ⟨T, t, -, -, -, ht, -, hT⟩ := exists_isInitial_structuredArrow hir A u s
    hs.existsUnique hsec
  refine ⟨StructuredArrow.mk t, _, MvPolynomial.X, ?_, hT⟩
  change IsFreeExtension t.map _
  rw [ht]
  exact isFreeExtension_mvPolynomial F.algebra _

/-- The universal bundle for a fibre product of groups if the coordinates of the kernel have frames
of the first cohomology. -/
theorem exists_isInitial_of_isPullback_of_isCohomologyFrame
    [IsAffineHom ((Spec (.of H)).asOver (Spec (CommRingCat.of k))).hom]
    [Flat ((Spec (.of H)).asOver (Spec (CommRingCat.of k))).hom]
    [LocallyOfFinitePresentation ((Spec (.of H)).asOver (Spec (CommRingCat.of k))).hom]
    {B B' : Over (Spec (CommRingCat.of k))} [GrpObj B] [GrpObj B'] [IsAffineHom B'.hom]
    [Flat B'.hom] [LocallyOfFinitePresentation B'.hom]
    {a : B ⟶ (Spec (.of H)).asOver (Spec (.of k))} {ρ : B ⟶ B'}
    {j : B' ⟶ (Spec (.of L)).asOver (Spec (.of k))} [IsMonHom a] [IsMonHom ρ] [IsMonHom j]
    (hP : IsPullback a ρ (groupMap r) j) {W : BunPoint X B'}
    (A : Restriction C ((inducedFunctor X j).obj W))
    (h : ∀ d, ∃ (m : ℕ) (b : Fin m → A.family.P.rows (𝒞.matrix d)),
      IsCohomologyFrame A.family (𝒞.matrix d) b) :
    ∃ (E : BundlesOfType X ρ W) (n : ℕ) (x : Fin n → E.right.algebra),
      IsFreeExtension E.hom.map x ∧ Nonempty (Limits.IsInitial E) := by
  choose m b hb using h
  obtain ⟨E, n, x, hx, hE⟩ := exists_isInitial_of_isCohomologyFrame hir hsec 𝒞 A hb
  refine exists_isInitial_of_isPullback hP (σ := groupMap i) ?_ hx hE
  rw [groupMap, groupMap, ← algHomEquivSpec_comp, ← algHomEquivSpec_id]
  exact congrArg algHomEquivSpec (AlgHom.ext hir)

end MainEquivalence

end
