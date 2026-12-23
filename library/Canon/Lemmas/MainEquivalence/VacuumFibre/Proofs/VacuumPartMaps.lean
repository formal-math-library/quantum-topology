import Canon.Lemmas.MainEquivalence.CentralCharacters.Proofs.Projectors
import Canon.Lemmas.MainEquivalence.Centre.IsotypicArrows
import Canon.Lemmas.MainEquivalence.VacuumFibre.Proofs.VacuumPart

/-!
# Maps from the part of a faithful character to the vacuum object

For a simply connected group of type `A` the part of the vacuum object on which the centre acts by a
faithful character has no endomorphisms but the scalars, in any degree. So its maps to the vacuum
object are the multiples of the inclusion, and it has none of other degrees.

## Main results

* `SatakeTheory.MainEquivalence.hom_isotypicPart_of_hom`: maps from an isotypic part.
* `SatakeTheory.MainEquivalence.hom_vacuumPart_vacuum`: the theorem.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry DerivedGeometry ClassicalLanglands
  LanglandsStatement InfinityCat HopfAlgebra AlgebraicGeometry.SchemeTorsor
open DerivedGeometry.Prestack (isStableCategory_qcoh)
open scoped MonObj

namespace SatakeTheory.MainEquivalence

/-- Maps from an isotypic part of an object to the object and its shifts, if the part has no
endomorphisms but the scalars. -/
theorem hom_isotypicPart_of_hom {k C Γ : Type*} [Field k] [CharZero k] [Category* C] [Preadditive C]
    [Linear k C] [IsIdempotentComplete C] [HasShift C ℤ] [∀ i : ℤ, (shiftFunctor C i).Additive]
    [∀ i : ℤ, (shiftFunctor C i).Linear k] [Group Γ] [Finite Γ] {ρ : Γ →* CatCenter C}
    {χ : Γ →* kˣ} {M : C}
    (hρ : ∀ g (i : ℤ), (ρ g).app (M⟦i⟧) = (shiftFunctor C i).map ((ρ g).app M))
    (h : ∀ i : ℤ, i ≠ 0 → ∀ a : (isotypicPart ρ χ).obj M ⟶ ((isotypicPart ρ χ).obj M)⟦i⟧, a = 0)
    (h₀ : ∀ a : (isotypicPart ρ χ).obj M ⟶ (isotypicPart ρ χ).obj M, ∃ c : k, a = c • 𝟙 _) :
    (∀ a : (isotypicPart ρ χ).obj M ⟶ M, ∃ c : k,
      a = c • (fixedPartι k (twistAction ρ χ)).app M) ∧
      ∀ i : ℤ, i ≠ 0 → ∀ a : (isotypicPart ρ χ).obj M ⟶ M⟦i⟧, a = 0 := by
  have hρ' {N : C} (a : (isotypicPart ρ χ).obj M ⟶ N) (g : Γ) :
      a ≫ (ρ g).app N = (χ g : k) • a := by
    rw [CatCenter.naturality, app_isotypicPart, Linear.smul_comp, Category.id_comp]
  refine ⟨fun a => ?_, fun i hi a => ?_⟩
  · have ha := comp_map_isotypicPart (𝟭 C) (hρ' a)
    obtain ⟨c, hc⟩ := h₀ (a ≫ (fixedPartπ k (twistAction ρ χ)).app M)
    refine ⟨c, ha.symm.trans ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hc).trans ?_))⟩
    exact (Linear.smul_comp _ _ _ _ _ _).trans (congrArg _ (Category.id_comp _))
  · rw [← comp_map_isotypicPart (shiftFunctor C i) (g := a) fun g => (hρ g i ▸ hρ' a g :),
      Functor.map_comp, ← Category.assoc, h i hi (a ≫ _), zero_comp]

section Shifts

variable {k : Type u} [Field k] [CharZero k] {X F G : Over (Spec (CommRingCat.of k))}
  [GrpObj F] [GrpObj G] {j : F ⟶ G} [IsMonHom j] (hj : IsCentralPoint j)
  {L : StackLine (bunStack X G)} (hL : ∀ z, bunCentre hj z ∈ lineStabiliser L)

/-- Central points act on the shifts of half-twisted crystals by the shifts of their actions. -/
theorem centralAction_app_shift_eq_map (z : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ F)
    (N : StableHomotopy (isStableCategory_halfTwisted L)) (i : ℤ) :
    (centralAction hj hL z).app (N⟦i⟧) = ((centralAction hj hL z).app N)⟦i⟧' := by
  let J := ofHalfTwisted L
  let e := (J.commShiftIso i).app N
  let β : lineStabiliser L := ⟨bunCentre hj z, hL z⟩
  refine J.map_injective ((map_crystalCentre_app β (N⟦i⟧)).trans ((cancel_mono e.hom).1 ?_))
  refine ((crystalAction _ (rootCentre L β)).naturality e.hom).symm.trans
    ((congrArg (e.hom ≫ ·) ((crystalAction_app_shift _ _ i).trans
      (congrArg (shiftFunctor _ i).map (map_crystalCentre_app β N).symm))).trans ?_)
  exact ((J.commShiftIso i).hom.naturality _).symm

end Shifts

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] [ConnectedSpace (PrimeSpectrum Hd)]
  (hG : IsReductive k H) {P : Pinning k H Λ} (hGd : IsReductive k Hd)
  {Pd : Pinning k Hd (Module.Dual ℤ Λ)} (D : LanglandsDatum X P Pd)
  (hZ : SchemeTorsor.IsCentralPoint (centreMap P)) {χ : CentrePoints P →* kˣ} {m : ℕ}
  {α : Fin m → Λ} (hα : _root_.MainEquivalence.IsTypeA P α)
  (hP : AddSubgroup.closure P.toBorelTorus.positiveCoroots = ⊤) (hX : 1 ≤ curveGenus X)
  (hχ : Function.Injective χ) [Finite (CentrePoints P)]

include hG hGd hα hP hX hχ

/-- **Maps from the part of a faithful character** to the vacuum object are the multiples of the
inclusion. -/
theorem hom_vacuumPart_vacuum :
    (∀ a : D.vacuumPart hZ χ ⟶ D.vacuum, ∃ c : k,
      a = c • (fixedPartι k (twistAction (D.centreAction hZ) χ)).app D.vacuum) ∧
      ∀ i : ℤ, i ≠ 0 → ∀ a : D.vacuumPart hZ χ ⟶ D.vacuum⟦i⟧, a = 0 := by
  obtain ⟨h, h₀, -⟩ := hom_vacuumPart hG hGd D hZ hα hP hX hχ
  exact hom_isotypicPart_of_hom (fun g => centralAction_app_shift_eq_map hZ _ g _) h h₀

end SatakeTheory.MainEquivalence
