import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.ComparedFamilies
import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.RepresentationsBeside

/-!
# Comparisons of representations beside modules

Representations of the dual groups of `M` and of `G` act on modules.  Comparisons of representations
beside modules are those of the representations and of the modules, since both are read as such at
the chains of `M` (`ColourBeside.IsRead`).  So comparisons of representations and of modules give
comparisons of values.

## Main definitions and results

* `SatakeTheory.ColourBeside.IsRead`: a colour beside a module is read as such.
* `SatakeTheory.MainEquivalence.isRead_sourceSatakeReadings`,
  `SatakeTheory.MainEquivalence.isRead_inducedSatakeReadings`: representations beside modules are.
* `SatakeTheory.MainEquivalence.comparesValues_satake`: comparisons of values.
-/

universe u

open CategoryTheory AlgebraicGeometry SSet DerivedGeometry ClassicalLanglands HopfAlgebra
  InfinityCat LanglandsStatement SatakeTheory.ModuleFibre
open CategoryTheory.Functor (BaseChange)
open InfinityCat.SegalFibration (mapHo)
open LanglandsStatement.ModuleOperation (modulePosition)

noncomputable section

namespace SatakeTheory

open SatakeTheory.MainEquivalence

namespace MainEquivalence

/-- Arrows lie over the same map if they do so before arrows over identities. -/
theorem isHomLift_of_comp {𝒴₁ 𝒴₂ O : Type*} [Category* 𝒴₁] [Category* 𝒴₂] [Category* O]
    {P₁ : 𝒴₁ ⥤ O} {P₂ : 𝒴₂ ⥤ O} {x₁ y₁ z₁ : 𝒴₁} {x₂ y₂ z₂ : 𝒴₂} {X : O} {g₁ : x₁ ⟶ y₁}
    {e₁ : y₁ ⟶ z₁} {g₂ : x₂ ⟶ y₂} {e₂ : y₂ ⟶ z₂} (he₁ : P₁.IsHomLift (𝟙 X) e₁)
    (he₂ : P₂.IsHomLift (𝟙 X) e₂) (hx : P₁.obj x₁ = P₂.obj x₂) (hz : P₁.obj z₁ = P₂.obj z₂)
    (h : P₁.map (g₁ ≫ e₁) = eqToHom hx ≫ P₂.map (g₂ ≫ e₂) ≫ eqToHom hz.symm) :
    P₂.IsHomLift (P₁.map g₁) g₂ := by
  have hy : P₂.obj y₂ = P₁.obj y₁ :=
    (IsHomLift.domain_eq P₂ (𝟙 X) e₂).trans (IsHomLift.domain_eq P₁ (𝟙 X) e₁).symm
  have h' := congrArg (· ≫ eqToHom ((IsHomLift.codomain_eq P₁ (𝟙 X) e₁).trans
    (IsHomLift.domain_eq P₁ (𝟙 X) e₁).symm)) h
  simp only [Functor.map_comp, IsHomLift.fac' P₁ (𝟙 X) e₁, IsHomLift.fac' P₂ (𝟙 X) e₂,
    Category.id_comp, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id] at h'
  exact IsHomLift.of_fac' _ _ _ hx.symm hy (by simp [h'])

/-- The module alone is the only position that is not forgotten with the colours. -/
theorem positionMap_toModule (Y : PlainOperator.{u}) (i) :
    InfinityCat.positionMap HeckeActionOperad.toFinPtd (PlainOperator.toHecke.map Y.toModule) i =
      some (modulePosition (PlainOperator.moduleObject.{u} Y.size).operator) ↔
        i = modulePosition Y.operator := by
  refine ⟨fun h => ?_, ?_⟩
  · by_contra hi
    obtain ⟨a, rfl⟩ := exists_keptPosition_eq (P := Y.points) (s := Y.size) i hi
    have h' : HeckeActionOperad.positionsMap (forgetColours Y.points Y.size)
      (Fin.castAdd _ a) = none := Fin.addCases_left _
    exact absurd (h'.symm.trans h) (Option.some_ne_none _).symm
  · rintro rfl
    exact ModuleOperation.positionsMap_modulePosition _

end MainEquivalence

variable {k H H' : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [CommRing H'] [HopfAlgebra k H'] [Algebra.FiniteType k H']
  {π : H →ₐc[k] H'} {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {L' R : StackLine (bunStack X (hopfGroup k H'))}
  {i : StackLine.Iso (L'.tensor (R.tensor R)) (L.pullback (Tori.bunHopfMap X π))}
  {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ} {χ' : RatioFamily.{u, u + 1} L'}
  {hχ' : IsDetRatio χ'}

section Readings

variable {hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))}
  {hM : leftFibrations (nerveMap (HeckeChain.toBase χ' hχ'))} {𝒳₁ 𝒴₁ 𝒳₂ 𝒴₂ : Type*}
  [Category* 𝒳₁] [Category* 𝒴₁] [Category* 𝒳₂] [Category* 𝒴₂]
  {P₁ : 𝒳₁ ⥤ FactorisationOperad.{u + 1}} {P₁' : 𝒴₁ ⥤ PlainOperator.{u + 1}} {c₁ : 𝒴₁ ⥤ 𝒳₁}
  {P₂ : 𝒳₂ ⥤ FactorisationOperad.{u + 1}} {P₂' : 𝒴₂ ⥤ PlainOperator.{u + 1}} {c₂ : 𝒴₂ ⥤ 𝒳₂}
  {R₁ : InducedReadings (i := i) hG hM (P₁' ⋙ PlainOperator.toHecke)}
  {R₂ : InducedReadings (i := i) hG hM (P₂' ⋙ PlainOperator.toHecke)}
  {z₁ : ColoursAlone P₁ P₁' c₁} {z₂ : ColoursAlone P₂ P₂' c₂}
  {C₁ : BaseChange PlainOperator.colours P₁} {C₂ : BaseChange PlainOperator.colours P₂}
  {M₁ W₁ : 𝒴₁} {M₂ W₂ : 𝒴₂} (w₁ : ColourBeside P₁ P₁' c₁ C₁ M₁ W₁)
  (w₂ : ColourBeside P₂ P₂' c₂ C₂ M₂ W₂)

namespace ColourBeside

variable (R₂ z₂) in
/-- **The colour beside the module is read as such.** -/
abbrev IsRead : Prop :=
  ReadsPair R₂ moduleOutputs (PlainOperator.toHecke.map C₂.base.toModule)
    (modulePosition C₂.base.operator)
      (modulePosition (PlainOperator.moduleObject.{u + 1} C₂.base.size).operator)
        (w₂.toColour z₂) w₂.toModule

variable {w₂} (r : w₂.IsRead R₂ z₂) (hR₂ : R₂.KeepsSelections) (h : C₁.base = C₂.base)

include r hR₂ h w₁

/-- **Comparisons of colours beside modules** are those of the colours and of the modules. -/
theorem IsRead.existsUnique_comparison (hR₁ : R₁.KeepsSelections)
    (κ : Comparison R₁ R₂ moduleOutputs (z₁.alone.obj C₁) (z₂.alone.obj C₂))
    (d : Comparison R₁ R₂ moduleOutputs M₁ M₂) :
    ∃! b : Comparison R₁ R₂ moduleOutputs W₁ W₂, b.Commutes κ (w₁.toColour z₁) (w₂.toColour z₂) ∧
      b.Commutes d w₁.toModule w₂.toModule := by
  obtain ⟨Y, K₁, h₁⟩ := C₁
  obtain ⟨Y', K₂, h₂⟩ := C₂
  obtain rfl : Y = Y' := h
  have := w₁.isStronglyCocartesian_toModule
  have := w₁.isHomLift_toColour z₁
  exact ReadsPair.existsUnique_comparison hR₁ hR₂ (isHomLift_map_comp _ _ (𝟙 Y) (w₁.toColour z₁))
    (isHomLift_map_comp _ _ Y.toModule w₁.toModule) r (positionMap_toModule Y)
      (eq_modulePosition_moduleObject _) rfl rfl
        (isEquivalence_pullImaged_toFirst i hG hM _ (fun _ => rfl) Function.bijective_id _) κ d

/-- **Arrows of colours beside modules commute with comparisons** if those of the colours and of the
modules do. -/
theorem IsRead.commutes {κ : Comparison R₁ R₂ moduleOutputs (z₁.alone.obj C₁) (z₂.alone.obj C₂)}
    {d : Comparison R₁ R₂ moduleOutputs M₁ M₂} {b : Comparison R₁ R₂ moduleOutputs W₁ W₂}
    (hκ : b.Commutes κ (w₁.toColour z₁) (w₂.toColour z₂))
    (hd : b.Commutes d w₁.toModule w₂.toModule) {V₁ V₂} {b₀ : Comparison R₁ R₂ moduleOutputs V₁ V₂}
    {g₁ : V₁ ⟶ W₁} {g₂ : V₂ ⟶ W₂}
    (hκ' : b₀.Commutes κ (g₁ ≫ w₁.toColour z₁) (g₂ ≫ w₂.toColour z₂))
    (hd' : b₀.Commutes d (g₁ ≫ w₁.toModule) (g₂ ≫ w₂.toModule)) : b₀.Commutes b g₁ g₂ := by
  obtain ⟨Y, K₁, h₁⟩ := C₁
  obtain ⟨Y', K₂, h₂⟩ := C₂
  obtain rfl : Y = Y' := h
  have := w₁.isStronglyCocartesian_toModule
  have := w₁.isHomLift_toColour z₁
  have := w₂.isHomLift_toColour z₂
  have hc := isHomLift_map_comp P₁' PlainOperator.toHecke (𝟙 Y) (w₁.toColour z₁)
  have hc' := isHomLift_map_comp P₂' PlainOperator.toHecke (𝟙 Y) (w₂.toColour z₂)
  have hm := isHomLift_map_comp P₁' PlainOperator.toHecke Y.toModule w₁.toModule
  obtain rfl : P₁'.obj W₁ = Y := w₁.obj_eq
  exact ReadsPair.commutes hR₂ hc hm r (positionMap_toModule _)
    (α := (P₁' ⋙ PlainOperator.toHecke).map g₁) rfl rfl rfl (@Functor.IsEquivalence.faithful _ _ _ _
      _ (isEquivalence_pullImaged_toFirst i hG hM rfl (fun _ => rfl) Function.bijective_id _))
        (IsHomLift.map _ g₁) (isHomLift_of_comp hc hc' b₀.obj_eq κ.obj_eq hκ'.map_eq) hκ hd hκ' hd'

end ColourBeside

end Readings

namespace MainEquivalence

variable {BG BM : Prestack k}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  {S' : representationFamily X BM ⟶ (automorphicFamily k H' X : SSet.{u + 1})}
  (i) (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
  (hM : leftFibrations (nerveMap (HeckeChain.toBase χ' hχ')))
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} (k := k) (H := H) (X := X))))
  (hL' : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} (k := k) (H := H') (X := X))))
  (hA : IsCoCartesianFibration (globalAutomorphicFamily.proj χ hχ))
  (hA' : IsCoCartesianFibration (globalAutomorphicFamily.proj χ' hχ'))
  (hS : PreservesValuesAndColimits (representationFamily.proj X BG)
    (automorphicFamily.proj k H X) S)
  (hS' : PreservesValuesAndColimits (representationFamily.proj X BM)
    (automorphicFamily.proj k H' X) S')
  [IsAlgClosed k]

/-- **Representations of the dual group of `M` beside modules** are read as such at the chains of
`M`. -/
theorem isRead_sourceSatakeReadings [ConnectedSpace (PrimeSpectrum H')] (hH' : IsReductive k H')
    {z : RepresentationsAlone hχ' S'} {C M W} (w : ColourBeside _ _ _ C M W) :
    w.IsRead (sourceSatakeReadings i hS' hG hM hL' hA') z :=
  readsPair_satakeReadings rfl hA' hH' hM hS' hL' w

variable [ConnectedSpace (PrimeSpectrum H)]

/-- **Representations of the dual group of `G` beside modules** are read as such at the chains of
`M`. -/
theorem isRead_inducedSatakeReadings (hH : IsReductive k H) {z : RepresentationsAlone hχ S} {C M W}
    (w : ColourBeside _ _ _ C M W) : w.IsRead (inducedSatakeReadings i hS hG hM hL hA) z :=
  readsPair_satakeReadings (hlift := InducedPair.exists_isHomLift hG hM)
    (hfac := InducedPair.existsUnique_factor hG hM) (PairedChain.toSecond_comp _) hA hH hG hS hL w

/-- **Representations of both groups with modules are compared** at the chains of `M`. -/
theorem comparesValues_satake [ConnectedSpace (PrimeSpectrum H')] (hH : IsReductive k H)
    (hH' : IsReductive k H')
    (z₁ : RepresentationsAlone hχ' S') (z₂ : RepresentationsAlone hχ S) :
    ComparesValues (sourceSatakeReadings i hS' hG hM hL' hA')
      (inducedSatakeReadings i hS hG hM hL hA) moduleOutputs z₁ z₂
        fun T => ∃ s, T = PlainOperator.moduleObject s where
  existsUnique_pair h _ _ _ _ w₁ w₂ κ d :=
    (isRead_inducedSatakeReadings i hG hM hL hA hS hH w₂).existsUnique_comparison w₁
      (keepsSelections_inducedSatakeReadings i hS hG hM hL hA) h
        (keepsSelections_sourceSatakeReadings i hS' hG hM hL' hA') κ d
  commutes h _ _ _ _ w₁ w₂ _ _ _ hκ hd _ _ _ _ _ hκ' hd' :=
    (isRead_inducedSatakeReadings i hG hM hL hA hS hH w₂).commutes w₁
      (keepsSelections_inducedSatakeReadings i hS hG hM hL hA) h hκ hd hκ' hd'
  existsUnique_value := by
    rintro A _ f ⟨s, rfl⟩ x₁ y₁ φ₁ hφ₁ x₂ y₂ φ₂ hφ₂ c
    exact existsUnique_satakeValue i hS hS' hG hM hL hL' hA hA' hH' hφ₁ hφ₂ c

end MainEquivalence

end SatakeTheory

end
