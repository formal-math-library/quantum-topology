import Canon.Lemmas.MainEquivalence.CentralCharacters.Proofs.CharacterTypes
import Canon.Lemmas.MainEquivalence.Centre.Proofs.PinnedCentre
import Canon.Lemmas.MainEquivalence.Doubled.GradedProducts
import Canon.Lemmas.MainEquivalence.Doubled.Proofs.AnisotropicClasses
import Canon.Lemmas.MainEquivalence.Doubled.Proofs.ConstantValues
import Canon.Lemmas.MainEquivalence.Doubled.Proofs.DoubledValues
import Canon.Lemmas.MainEquivalence.Doubled.Proofs.HasSwap
import Canon.Lemmas.MainEquivalence.Doubled.Proofs.PointSheaf
import Canon.Lemmas.MainEquivalence.Doubled.Proofs.SwapExists
import Canon.Lemmas.MainEquivalence.GenusZero.PositiveGenus
import Canon.Lemmas.MainEquivalence.UnitMaps.Proofs.DecidingSections
import Canon.Lemmas.MainEquivalence.VacuumFibre.Proofs.VacuumPart

/-!
# The values at a local system without reducible ones in its class

Let `G` be simply connected of type `A`.  The *values* at a local system `σ` are the maps from the
vacuum object to the image of the sheaf of `σ` under the left adjoint `e` of the Langlands functor.
A group `M` is isogenous to `G × G × Z` for a torus `Z`, and its values at `(σ, σ)` are `A ⊗ A` for
the values `A` at `σ`.  If no local system in the class of `σ` is reducible, the exchange of the
factors shows that `A ⊗ 1` and `1 ⊗ A` agree.  So `A` has dimension at most one.

## Main results

* `SatakeTheory.MainEquivalence.hasUnitAt_or_hasNoMapsAt`: `e` is bijective on the maps from the
  structure sheaf to the sheaf of `σ`, or there are no values at `σ`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry ClassicalLanglands LanglandsStatement
  LanglandsTheory LanglandsSpectral HopfAlgebra _root_.MainEquivalence MonoidalCategory
open scoped MonObj

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] [Algebra.FiniteType k Hd]
  [ConnectedSpace (PrimeSpectrum Hd)] (hG : IsReductive k H) {P : Pinning k H Λ}
  (hGd : IsReductive k Hd) {Pd : Pinning k Hd (Module.Dual ℤ Λ)} (hdual : P.IsDual Pd)
  (D : LanglandsDatum X P Pd)
  {f : Over.mk (nerveMap (localSystemAlgebras X Hd) ≫ animatedAlgebras.ofAlgebraFunctor k) ⟶
    D.LS.obj} {A : LocalSystemPoint X ((Spec (.of Hd)).asOver (Spec (.of k)))}

section Values

variable (hA : Function.Bijective (algebraMap k A.toBunPoint.algebra)) {N : D.Sheaves}
  (hN : IsPointSheaf D.LS (localSystemPoint f A).pt N)

include hG hGd hdual hA hN

/-- **The values at `σ` are the multiples of one section**, if a doubled group has the swap and the
part of the vacuum object on which the centre acts as on the values has no maps to its shifts but
scalars. -/
theorem exists_smul_eq_of_hasSwap [Finite (𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ centre P)]
    {hZ : SchemeTorsor.IsCentralPoint (centreMap P)}
    {α : (𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ centre P) →* kˣ}
    (hα : ∀ (i : ℤ) (a : D.Value N i) z, (D.centreAction hZ z).app D.vacuum ≫ a = (α z : k) • a)
    (hP : AddSubgroup.closure P.toBorelTorus.positiveCoroots = ⊤) (hA' : A.IsIrreducible)
    (h : ∀ i : ℤ, i ≠ 0 → ∀ g : D.vacuumPart hZ α ⟶ (D.vacuumPart hZ α)⟦i⟧, g = 0)
    (h₀ : ∀ g : D.vacuumPart hZ α ⟶ D.vacuumPart hZ α, ∃ c : k, g = c • 𝟙 _)
    {H' : Type u} [CommRing H'] [HopfAlgebra k H'] [Algebra.FiniteType k H']
    [ConnectedSpace (PrimeSpectrum H')]
    {Λ' : Type u} [AddCommGroup Λ'] [Module.Free ℤ Λ'] [Module.Finite ℤ Λ']
    {Hd' : Type u} [CommRing Hd'] [HopfAlgebra k Hd'] [Algebra.FiniteType k Hd']
    [ConnectedSpace (PrimeSpectrum Hd')]
    {Z : Type u} [AddCommGroup Z] [Module.Free ℤ Z] [Module.Finite ℤ Z] {P' : Pinning k H' Λ'}
    {Pd' : Pinning k Hd' (Module.Dual ℤ Λ')} (hG' : IsReductive k H') (hGd' : IsReductive k Hd')
    (hdual' : P'.IsDual Pd') (M : DoubledGroup Z P Pd P' Pd') (D' : LanglandsDatum X P' Pd')
    (hθ : D'.θ = D.θ) (hM : M.HasSwap D D' f) {v : D.unit ⟶ N}
    (hv : LanglandsDatum.ofSection v ≠ 0) :
    (∀ a : D.Value N 0, ∃ c : k, c • LanglandsDatum.ofSection v = a) ∧
      ∀ i ≠ 0, ∀ a : D.Value N i, a = 0 := by
  obtain ⟨q₁, h₁⟩ := exists_inducedMap D'.isClassifyingStack D.isClassifyingStack M.fst
  obtain ⟨q₂, h₂⟩ := exists_inducedMap D'.isClassifyingStack D.isClassifyingStack M.snd
  obtain ⟨d, hd⟩ := exists_inducedMap D.isClassifyingStack D'.isClassifyingStack M.diagonal
  obtain ⟨W, hW, ⟨τ⟩⟩ := exists_doubledValues hG hGd hdual hP D hZ
    (isStronglyInitial_proj_app hA (𝟙 _)) hN hα hG' hGd' hdual' M D' hθ h₁ h₂ hd
  exact exists_smul_eq_of_products hv
    (constants_le D hα h₀ (exists_smul_ofSection hG hGd D hA hN hv))
    (fun i hi => constants_eq_bot D hα (h i hi)) τ.injective τ.eq_zero fun m a =>
      τ.mem_span m a v (hM q₁ q₂ d h₁ h₂ hd A hA hA' W hW m _ (τ.comesFrom m a v))

end Values

include hG hGd hdual in
/-- **The left adjoint of the Langlands functor at a local system** in a class without reducible
members is bijective on the maps from the structure sheaf, or there are no maps from the vacuum
object. -/
theorem hasUnitAt_or_hasNoMapsAt (hf : IsLocalSystemDictionary D.η f) {m : ℕ} {a : Fin (m + 1) → Λ}
    (ha : IsTypeA P a) (hP : AddSubgroup.closure P.toBorelTorus.positiveCoroots = ⊤)
    (hA : IsAnisotropic A) : HasUnitAt D.e f A ∨ D.HasNoMapsAt f A := by
  obtain ⟨N, hN⟩ := exists_isPointSheaf hGd D (f := f) A
  have hZ := isCentralPoint_centreHom hG P
  have := finite_centre hG hP
  obtain ⟨α, hα, hα'⟩ := exists_faithful_character hG hGd hdual D hf ha hP hA hZ hN
  have hX := one_le_curveGenus hGd hdual hP hA.1 (ha.range_eq ▸ Set.range_nonempty a)
    hA.isIrreducible
  obtain ⟨h, h₀, -⟩ := hom_vacuumPart hG hGd D hZ ha hP hX hα
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, M, D', hG', hGd', hdual', hθ,
    hM⟩ := exists_hasSwap hG hGd hdual D (f := f) ha hP
  by_cases hv : ∀ v : D.unit ⟶ N, LanglandsDatum.ofSection v = 0
  · exact .inr (hasNoMapsAt_of_isPointSheaf hG hGd D hA.1 hN hv)
  · obtain ⟨v, hv⟩ := not_forall.1 hv
    obtain ⟨h₁, h₂⟩ := exists_smul_eq_of_hasSwap hG hGd hdual D hA.1 hN hα' hP hA.isIrreducible h
      h₀ hG' hGd' hdual' M D' hθ hM hv
    exact .inl (pointImages_le_of_isPointSheaf hG hGd D hA.1 hN hv h₁ h₂)

end SatakeTheory.MainEquivalence

end
