import Canon.Lemmas.MainEquivalence.Covectors.Proofs.Irregular
import Canon.Lemmas.MainEquivalence.Crystals.Proofs.LinearCrystals
import Canon.Lemmas.MainEquivalence.Irregular.Proofs.IrregularComplexes
import Canon.Lemmas.MainEquivalence.Irregular.Proofs.IwahoriFields
import Canon.Lemmas.MainEquivalence.Irregular.Proofs.JetCovectors
import Canon.Lemmas.MainEquivalence.Irregular.Proofs.KilledCrystals
import Canon.Lemmas.MainEquivalence.Irregular.Proofs.LinearIntegrals
import Canon.Lemmas.MainEquivalence.Irregular.RegularResidues
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.SelfDual
import Canon.Lemmas.SatakeTheory.PointWindow.LevelExhaustion

/-!
# Irregular crystals have no Whittaker coefficients

A Whittaker coefficient of a crystal is the integral, against a character of the unipotent group,
of inner integrals.  The opposite Borel subgroup acts on these, and if all covectors of the crystal
are irregular, so are those of the inner integrals.  Hence the coefficient is zero.

## Main results

* `SatakeTheory.MainEquivalence.exists_isIrregular_jetIntegral`: the inner integrals are irregular.
* `SatakeTheory.MainEquivalence.killedAt_of_isIrregular`: the coefficients are zero.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry DerivedGeometry DerivedGeometry.ClassicalPrestack
  TensorProduct LanglandsStatement LanglandsTheory ClassicalLanglands HopfAlgebra
open DerivedGeometry.Prestack (isStableCategory_qcoh)
open CategoryTheory.MonoidalCategory CartesianMonoidalCategory Opposite
open SatakeTheory.CoarseFunctor SatakeTheory.OneLabel

namespace SatakeTheory.MainEquivalence

section Loops

variable {k : Type u} [Field k] [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {R : CommAlgCat.{u} k} {C : Type*} [Category* C] [Preadditive C] [Linear k C]
  (Θ : C ⥤ StableHomotopy (isStableCategory_qcoh (framedLoops H R).deRham)) [Θ.Additive]
  [hΘ : Θ.Linear k]

include hΘ

/-- The values of crystals are linear. -/
theorem LoopValues.linear_ofCrystals {S : Type u} [CommRing S] [Algebra k S]
    [hS : Algebra.Smooth k S] (φ : R →ₐ[k] S) (g : LoopGroup k H S) :
    ((LoopValues.ofCrystals Θ).obj φ g).Additive ∧
      ((LoopValues.ofCrystals Θ).obj φ g).Linear k := by
  let w : (framedLoops H R).obj := framedLoop (S := .of k S) (CommAlgCat.ofHom φ) g
  have : Algebra.Smooth k ((framedLoops H R).p.obj w) := hS
  exact ⟨inferInstanceAs (Θ ⋙ Joint.chartComplex w).Additive,
    inferInstanceAs ((Θ ⋙ Joint.chartComplex w).Linear k)⟩

/-- An algebra that acts on a crystal acts on the cohomology of its inner integrals. -/
theorem exists_algHom_jetIntegral [Algebra.Smooth k H] {m : ℕ} [Algebra.Smooth k (jetBase H R m)]
    {ι Λ Y : Type u} [Finite ι] [AddCommGroup Λ] [AddCommGroup Y] (D : CellDatum k H ι Λ Y)
    (b : D.P.Base) (μ : Y) {K : Type u} [Field K] [Algebra k K] {N : C} (α : K →ₐ[k] End N)
    (n : ℤ) :
    ∃ β : K →ₐ[k] End ((DerivedCategory.homologyFunctor (ModuleCat _) n).obj
        ((jetIntegral m (.ofCrystals Θ) D b μ).obj N)),
      ∀ a, β a = (DerivedCategory.homologyFunctor (ModuleCat _) n).map
        ((jetIntegral m (.ofCrystals Θ) D b μ).map (α a)) :=
  LoopValues.exists_algHom_orbitIntegral _ _ _ _ _ _ (LoopValues.linear_ofCrystals Θ) α n

end Loops

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FinitePresentation k H]
  [ConnectedSpace (PrimeSpectrum H)] [Algebra.Smooth k H] (hG : IsReductive k H)
  {L : StackLine (bunStack X (hopfGroup k H))}
  {ι Λ : Type u} [Fintype ι] [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {D : CellDatum k H ι Λ (Λ →+ ℤ)} [D.P.IsReduced] {b b' : D.P.Base} {B : BorelTorus k H Λ}
  {F₀ : RootDecomposition B.torus D.P} (hF : D.root = F₀.rootCurve) (hD : D.torus = B.torus)
  (hev : ∀ x l, D.P.toLinearMap x l = l x) (hlpos : ∀ i, i ∈ D.lpos ↔ b.IsPos i)
  (hb' : ∀ i, b'.IsPos i ↔ ¬ b.IsPos i)
  {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X} {t : X.left.presheaf.stalk (ratPointImage x)}
  {ht : IsUniformizerAt x t} {μ : Λ →+ ℤ} (hμ : ∀ i ∈ b.support, 0 < D.P.root' i μ)
  {N : StableHomotopy (isStableCategory_halfTwisted L)} {K : Type u} [Field K] [Algebra k K]
  {α : K →ₐ[k] End ((ofHalfTwisted L).obj N)}

include hG hF hD hev hlpos hb' hμ in
/-- **Irregular crystals have irregular inner integrals.** -/
theorem exists_isIrregular_jetIntegral {F : TriangularFrame D.torus b'}
    {P : OffPoint (hopfGroup k H) (pointCover ht)} [Algebra.Smooth k P.algebra]
    (hP : ∀ E : Glueing P, HasInfinitesimalLifting (X := bunStack X (hopfGroup k H)) E.toBun)
    {Θ : StableHomotopy (isStableCategory_qcoh (squareRootGerbe L).deRham) ⥤
      StableHomotopy (isStableCategory_qcoh (framedLoops H P.algebra).deRham)}
    (hΘ : IsBundleFamily P Θ) (hα : IsIrregular D b' α) :
    ∃ m₀, ∀ m ≥ m₀, ∀ (_ : Algebra.Smooth k (jetBase H P.algebra m))
      (A : RightComodule k H (jetBase H P.algebra m)) (hA : IsJetAction A),
      ∃ β : ∀ n, K →ₐ[k] End ((DerivedCategory.homologyFunctor (ModuleCat _) n).obj
        ((jetIntegral m (.ofCrystals Θ) D b μ).obj ((ofHalfTwisted L).obj N))),
        ∀ n, F.IsIrregular hA.isAlgebraCoaction (β n) := by
  have := hΘ.additive
  have := hΘ.linear
  obtain ⟨ρ, -⟩ := exists_isSelfDual (k := k) (H := H)
  obtain ⟨N₀, hN⟩ := exists_hasLevel ρ (D.orbitPoint b (fun _ => -1) μ k)
  refine ⟨2 * N₀ + 1, fun m hm _ A hA => ?_⟩
  choose β hβ using exists_algHom_jetIntegral Θ (m := m) D b μ α
  refine ⟨β, fun n g B' _ _ _ _ _ d c β' v K' _ q η hβ' hv hη => ?_⟩
  by_contra hne
  have : Algebra.Smooth (jetBase H P.algebra m) B' := .of_isLocalization_Away g
  let : Algebra k K' := (q.comp (algebraMap k (K ⊗[k] B'))).toAlgebra
  let Ω := AlgebraicClosure K'
  let q' : K ⊗[k] B' →ₐ[k] Ω := { (algebraMap K' Ω).comp q with commutes' := fun _ => rfl }
  have hη' : c.IsCharacteristic β' q'.toRingHom fun j => algebraMap K' Ω (η j) :=
    hη.comp_ringHom (algebraMap K' Ω)
  obtain ⟨T, ξ, r, h, hξ, hr⟩ := exists_covector_jetIntegral hG hF hD hev hlpos hP hΘ (hβ n) hβ'
    hη' (hN N₀ le_rfl) (by omega) (by omega)
  have hf (i) : IsJetField P.algebra m (F.f i) 0 (v i) := fun r a n _ => by
    rw [if_pos n.zero_le, hv, hA.field_jetCoordinate, Nat.sub_zero]
  obtain ⟨F₁, hF₁⟩ : ∃ F₁ : RootDecomposition D.torus D.P, D.root = F₁.rootCurve := hD ▸ ⟨F₀, hF⟩
  obtain ⟨y, s, hs, hy⟩ := exists_isRegularAt_of_residue hG hF₁ hlpos hb' (F := F)
    (fun y s hs => (hα _ (Field.toIsField Ω) ξ hξ y s hs).1) r h (fun w s hw => by
      obtain ⟨δ, hδ⟩ := exists_isJetField (R := P.algebra) (m := m) g B' w s
      exact (hr w s δ hδ).trans (sum_eq_zero_of_isJetField hF hD hev hlpos hb' hμ (by omega) _ _ g
        hη' hw hδ)) fun i h0 => hne (Finset.prod_eq_zero (Finset.mem_univ i)
          ((algebraMap K' Ω).injective (by
            rw [map_zero, map_sum, ← h0, hr _ _ _ (hf i)]
            exact Finset.sum_congr rfl fun j _ => map_mul _ _ _)))
  exact (hα _ (Field.toIsField Ω) ξ hξ y s hs).2 hy

include hG hF hD hev hlpos hb' hμ in
/-- **Irregular crystals have no Whittaker coefficients.** -/
theorem killedAt_of_isIrregular
    (hL : ∀ E : OffPoint (hopfGroup k H) (pointCover ht),
      RegluedRoot L E (𝟙 E.algebra) (loopSection k H E.algebra 1) →
        ∃ Θ, IsBundleFamily (L := L) E Θ)
    (hα : IsIrregular D b' α) : killedAt L ht D b (fun i => D.P.root' i μ) N := by
  obtain ⟨F₁, hF₁⟩ : ∃ F₁ : RootDecomposition D.torus D.P, D.root = F₁.rootCurve := hD ▸ ⟨F₀, hF⟩
  obtain ⟨F, -⟩ := F₁.exists_triangularFrame b' (fun i => F₁.rootVec i)
      (fun i l => F₁.lie_torus l i) fun i => F₁.rootVec_ne_zero i
  obtain ⟨δ, hδ, hγ, hψ⟩ := exists_derivation_unipotentPoint hlpos F₀ hD hb' F
  refine killedAt_of_isZero hG hF hD hev hlpos hb' hμ hL fun P _ hP Θ hΘ => ?_
  obtain ⟨m₀, h⟩ := exists_isIrregular_jetIntegral (F := F) hG hF hD hev hlpos hb' hμ hP hΘ hα
  refine ⟨m₀ + 1, fun m hm _ A hA => ?_⟩
  obtain ⟨β, hβ⟩ := h m (by omega) inferInstance A hA
  exact F.isZero_directImage hA.isAlgebraCoaction _ β
    (fun n => isIntegrable_jetIntegral hF hD hev hlpos hb' hμ (by omega) _ _ hA n) hβ _ _ δ hδ hγ hψ

end SatakeTheory.MainEquivalence

end
