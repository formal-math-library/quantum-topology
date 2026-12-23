import Canon.Lemmas.MainEquivalence.Centre.Proofs.GivenValues
import Canon.Lemmas.MainEquivalence.Centre.Proofs.ShiftedCharacters
import Canon.Lemmas.MainEquivalence.Comparison.Proofs.VacuumMaps
import Canon.Lemmas.MainEquivalence.VacuumFibre.Proofs.IsolatedValues

/-!
# The part of the vacuum object of a faithful character

For a simply connected group of type `A` the summand of the vacuum object on which the centre acts
by a faithful character is the crystal of one isolated bundle. So it is not zero, and it has no
endomorphisms but the scalars, in any degree.

## Main results

* `SatakeTheory.MainEquivalence.nonempty_isotypicPart_linearEquiv`: maps from isotypic parts.
* `SatakeTheory.MainEquivalence.hom_vacuumPart`: the theorem.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry SSet InfinityCat DerivedGeometry LanglandsStatement Limits
  ClassicalLanglands MonoidalCategory HopfAlgebra AlgebraicGeometry.SchemeTorsor
open SatakeTheory.CoarseFunctor (unitObject)
open _root_.MainEquivalence (IsTypeA)
open scoped MonObj

namespace SatakeTheory.MainEquivalence

/-- Maps to an object on which a group acts by a character are the maps from the summand of this
character. -/
theorem nonempty_isotypicPart_linearEquiv {k C Γ : Type*} [Field k] [Category* C] [Preadditive C]
    [Linear k C] [IsIdempotentComplete C] [Group Γ] [Finite Γ] [CharZero k]
    (ρ : Γ →* CatCenter C) (χ : Γ →* kˣ) (M : C) {N : C}
    (hN : ∀ g, (ρ g).app N = (χ g : k) • 𝟙 N) :
    Nonempty (((isotypicPart ρ χ).obj M ⟶ N) ≃ₗ[k] (M ⟶ N)) := by
  let p : M ⟶ (isotypicPart ρ χ).obj M := (fixedPartπ k (twistAction ρ χ)).app M
  let i : (isotypicPart ρ χ).obj M ⟶ M := (fixedPartι k (twistAction ρ χ)).app M
  have hi : i ≫ p = 𝟙 _ := fixedPartι_π_app k (twistAction ρ χ) M
  refine ⟨.ofBijective (Linear.leftComp k N p) ⟨fun f g h => ?_, fun g => ⟨i ≫ g, ?_⟩⟩⟩
  · have h : p ≫ f = p ≫ g := h
    rw [← Category.id_comp f, ← hi, Category.assoc, h, ← Category.assoc, hi, Category.id_comp]
  · let q := fixedPartπ k (twistAction ρ χ) ≫ fixedPartι k (twistAction ρ χ)
    have h : g ≫ q.app N = g := comp_map_isotypicPart (𝟭 C) (ρ := ρ) (χ := χ) fun z =>
      (congrArg (g ≫ ·) (hN z)).trans ((Linear.comp_smul _ _ _ _ _ _).trans
        (congrArg _ (Category.comp_id g)))
    exact (Category.assoc _ _ _).symm.trans ((q.naturality g).symm.trans h)

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] [ConnectedSpace (PrimeSpectrum Hd)]
  (hG : HopfAlgebra.IsReductive k H) {P : HopfAlgebra.Pinning k H Λ}
  (hGd : HopfAlgebra.IsReductive k Hd) {Pd : HopfAlgebra.Pinning k Hd (Module.Dual ℤ Λ)}
  (D : LanglandsDatum X P Pd) (hZ : IsCentralPoint (centreMap P))
  {χ : (𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ centre P) →* kˣ}
  {m : ℕ} {α : Fin m → Λ} (hα : IsTypeA P α)
  (hP : AddSubgroup.closure P.toBorelTorus.positiveCoroots = ⊤)
  (hX : 1 ≤ curveGenus X) (hχ : Function.Injective χ)

include hG hGd hα hP hX hχ

/-- **The part of the vacuum object** of a faithful character of the centre is not zero and has
scalar endomorphisms only. -/
theorem hom_vacuumPart [Finite (𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ centre P)] :
    (∀ i : ℤ, i ≠ 0 → ∀ g : D.vacuumPart hZ χ ⟶ (D.vacuumPart hZ χ)⟦i⟧, g = 0) ∧
      (∀ g : D.vacuumPart hZ χ ⟶ D.vacuumPart hZ χ, ∃ c : k, g = c • 𝟙 _) ∧
        ¬ IsZero (D.vacuumPart hZ χ) := by
  classical
  obtain ⟨x, hx, ⟨r, c, m₁, m₂, φ, hc, hφ⟩, ⟨b, s, _, hb, hs⟩, n, d, hn⟩ :=
    exists_isolated_value hG D.isDetLine hZ hα hP hχ D.isLocallyFreeOfRank D.nonempty_iso
      D.isVacuumCoefficient hX
  have hL (z) := bunCentre_mem_lineStabiliser hZ z D.isDetLine
  let J := ofHalfTwisted D.L
  let M := D.vacuumPart hZ χ
  have hM := crystalAction_ofHalfTwisted hZ hL (N := M) (χ := χ)
    (app_isotypicPart (D.centreAction hZ) χ D.vacuum)
  have hn' (F) (hF : ∀ g, (crystalAction _ (gerbeAction hZ hL g)).app F =
      (signedCharacter χ g : k) • 𝟙 F) (i : ℤ) : Nonempty ((J.obj M ⟶ F⟦i⟧) ≃ₗ[k]
        ((unitObject _ : crystalsAt x) ⟶ ((valuesAt x).obj F)⟦i + (n - d)⟧)) := by
    obtain ⟨N, ⟨j⟩, hN⟩ := exists_ofHalfTwisted_iso hZ hL hF
    obtain ⟨e₁⟩ := nonempty_isotypicPart_linearEquiv (k := k) (D.centreAction hZ) χ D.vacuum
      (N := N⟦i⟧) fun z => centralAction_app_shift hZ hL (hN z) i
    obtain ⟨e₂⟩ := D.nonempty_coeff_linearEquiv hG hGd N (i - d) d
    obtain ⟨e₄⟩ := hn N hN (i - d)
    rw [sub_add_cancel] at e₂
    rw [sub_add_eq_add_sub, add_sub_assoc] at e₄
    let e₃ : (M ⟶ N⟦i⟧) ≃ₗ[k] (J.obj M ⟶ J.obj (N⟦i⟧)) :=
      .ofBijective (J.mapLinearMap k) ((Functor.FullyFaithful.ofFullyFaithful J).map_bijective _ _)
    exact ⟨(Linear.homCongr k (Iso.refl (J.obj M)) ((shiftFunctor _ i).mapIso j.symm ≪≫
      ((J.commShiftIso i).app N).symm)).trans <| e₃.symm.trans <| e₁.trans <| e₂.symm.trans <|
        e₄.trans <| Linear.homCongr k (Iso.refl _) ((shiftFunctor _ _).mapIso
          ((valuesAt x).mapIso j))⟩
  obtain ⟨h₀, h⟩ := hom_shift_of_values hx φ (gerbeAction hZ hL) hc hφ hb hs hM hn'
  refine ⟨fun i hi g => J.map_injective ?_, fun g => ?_, fun h =>
    not_isZero_of_values hx φ (gerbeAction hZ hL) hc hφ hb hs hn' (J.map_isZero h)⟩
  · rw [← cancel_mono ((J.commShiftIso i).hom.app M), J.map_zero, zero_comp]
    exact h i hi _
  · obtain ⟨c, hc⟩ := h₀ (J.map g)
    refine ⟨c, J.map_injective (hc.trans ?_)⟩
    rw [CategoryTheory.Functor.map_smul, CategoryTheory.Functor.map_id]

end SatakeTheory.MainEquivalence
