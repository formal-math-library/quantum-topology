import Canon.Lemmas.MainEquivalence.Reducible.CouniversalSpans
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.CouniversalWords
import Canon.Lemmas.SatakeTheory.Unique.Final.Proofs.BaseChangeFunctors
import Canon.Lemmas.SatakeTheory.Tori.Mates.RelabelledOperations

/-!
# Actions of colours with dualisable labels keep couniversal arrows

A map `Φ` from the family over the sources of a Satake map to the spectral family, on the parts
without scalars, keeps colours.  Let a colour with dualisable labels act on modules with these
labels.  If `Φ N ⟶ N'` is couniversal, then so is the arrow between the values on `N` and on `N'`.

## Main results

* `SatakeTheory.isPullbackFunctor_of_isCoCartesianFibration`: homotopy categories of base changes.
* `SatakeTheory.CoarseFunctor.isCouniversalOver_of_moduleAction`
-/

universe v w u

open CategoryTheory AlgebraicGeometry Simplicial Limits MonoidalCategory CartesianMonoidalCategory
  DerivedGeometry InfinityCat LanglandsStatement SSet ClassicalLanglands LanglandsTheory
  DerivedGeometry.Prestack SatakeTheory.ModuleFibre LanglandsSpectral SegalAction
open InfinityCat.SegalFibration (mapHo mapHo_comp mapHo_comp_indexFunctor)
open LanglandsTheory.RanTuples (Labels wholeObj)
open LanglandsTheory.UnitAssociative (steps)
open SatakeTheory.MainEquivalence (IsCouniversalOver ModuleAction)

noncomputable section

namespace SatakeTheory

open LabelledOperator ColourEmbedding

/-- Cocartesian arrows over an arrow with other names of its source. -/
theorem isStronglyCocartesian_map_eqToHom_comp {𝒟 𝒮 𝒳 : Type*} [Category* 𝒟] [Category* 𝒮]
    [Category* 𝒳] {p : 𝒳 ⥤ 𝒮} {a b : 𝒳} {φ : a ⟶ b} {κ : 𝒟 ⥤ 𝒮} {d d' o : 𝒟} {s : d ⟶ o} {c : 𝒮}
    {t : c ⟶ κ.obj o} (h : p.IsStronglyCocartesian t φ) (e : d' = d) (hc : κ.obj d = c)
    (hs : HEq (κ.map s) t) : p.IsStronglyCocartesian (κ.map (eqToHom e ≫ s)) φ := by
  subst e hc
  obtain rfl := eq_of_heq hs
  rwa [eqToHom_refl, Category.id_comp]

/-- The homotopy category of a base change of a coCartesian fibration. -/
theorem isPullbackFunctor_of_isCoCartesianFibration {D D' : Type w} [Category.{v} D]
    [Category.{v} D'] {E : SSet.{max w v}} {q : E ⟶ nerve D'} (hq : IsCoCartesianFibration q)
    (κ : D ⥤ D') :
    IsPullbackFunctor (mapHo (pullback.fst q (nerveMap κ)))
      (indexFunctor (pullback.snd q (nerveMap κ))) κ (indexFunctor q) := by
  have := hq.1
  have : InnerFibration (pullback.snd q (nerveMap κ)) :=
    (IsCoCartesianFibration.of_isPullback (.of_hasPullback _ _) hq).1
  have : Quasicategory E := quasicategory_of_innerFibration q
  have : Quasicategory (pullback q (nerveMap κ)) := quasicategory_of_innerFibration
    (pullback.snd q (nerveMap κ))
  exact isPullbackFunctor_mapHo (.of_hasPullback _ _)

namespace CoarseFunctor

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : HopfAlgebra.BorelTorus k H Λ} {Pd : HopfAlgebra.BorelTorus k Hd (Module.Dual ℤ Λ)}
  {BG : Prestack k} {η : classifyingPoints k Hd ⟶ BG.obj}
  {L : StackLine (bunStack X (hopfGroup k H))}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}

/-- **Actions of colours with dualisable labels**, at the labels of a module, keep couniversal
arrows. -/
theorem isCouniversalOver_of_moduleAction (hG : HopfAlgebra.IsReductive k H)
    (hS : IsSatakeMap P Pd η S) {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
    {Φ : plainPart (satakeFamily.proj hχ S) ⟶ plainPart (spectralFamily.proj X BG)}
    (hΦ : Φ ≫ plainProj (spectralFamily.proj X BG) = plainProj (satakeFamily.proj hχ S))
    (hcc : ∀ e, IsCoCartesianEdge (plainProj (satakeFamily.proj hχ S)) e →
      IsCoCartesianEdge (plainProj (spectralFamily.proj X BG)) (Φ.app _ e))
    (hcol : AreNaturallyEquivalentOver (representationFamily.proj X BG)
      (Φ ≫ pullback.fst _ _ ≫ spectralFamily.keepColours X BG)
      (pullback.fst _ _ ≫ pullback.snd _ S)) {m : ℕ}
    {x : Labels.{u} m → sheafColours BG} (hx : ∀ i, ∃ A, Nonempty (ExactPairing (x i) A))
    {O : (QCoh (spreadPrestack X BG (Labels.{u} m)) : SSet.{u + 1}) _⦋0⦌}
    (hO : sheafClass O = (spreadClass X fun i => toSkeleton (x i)))
    {N M : ((truncation 2).obj (plainPart (satakeFamily.proj hχ S))).HomotopyCategory}
    {V' : ((truncation 2).obj (representationFamily X BG)).HomotopyCategory}
    {N' M' : ((truncation 2).obj (plainPart (spectralFamily.proj X BG))).HomotopyCategory}
    (E : ModuleAction (indexFunctor (representationFamily.proj X BG))
      (indexFunctor (plainProj (satakeFamily.proj hχ S)))
        (mapHo (pullback.fst _ _ ≫ pullback.snd _ S)) (id : Fin (m + 1) → Fin (m + 1)) id
          ((mapHo (fromSpreadSheaves X BG m ≫ (fibre _ _).ι)).obj (hoObj O)) N M)
    (E' : ModuleAction (indexFunctor (representationFamily.proj X BG))
      (indexFunctor (plainProj (spectralFamily.proj X BG)))
        (mapHo (pullback.fst _ _ ≫ spectralFamily.keepColours X BG))
          (id : Fin (m + 1) → Fin (m + 1)) id V' N' M')
    {u : (mapHo Φ).obj E.pair ⟶ E'.pair}
    (hu : (indexFunctor (plainProj (spectralFamily.proj X BG))).IsHomLift
      (𝟙 (⟨wholeObj.{u} m, m + 1⟩ : PlainOperator)) u)
    (hu' : IsIso ((mapHo (pullback.fst _ _ ≫ spectralFamily.keepColours X BG)).map u))
    {ν : (mapHo Φ).obj N ⟶ N'} (hν : (indexFunctor (plainProj (spectralFamily.proj X BG))).IsHomLift
      (𝟙 (PlainOperator.moduleObject (m + 1))) ν)
    {θ : (mapHo Φ).obj M ⟶ M'} (hθ : (indexFunctor (plainProj (spectralFamily.proj X BG))).IsHomLift
      (𝟙 (PlainOperator.moduleObject (m + 1))) θ)
    (h : (mapHo Φ).map E.module ≫ ν = u ≫ E'.module) (h' : (mapHo Φ).map E.value ≫ θ = u ≫ E'.value)
    (hc : IsCouniversalOver (indexFunctor (plainProj (satakeFamily.proj hχ S)))
      (indexFunctor (plainProj (spectralFamily.proj X BG))) (mapHo Φ)
        (PlainOperator.moduleObject (m + 1)) ν) :
    IsCouniversalOver (indexFunctor (plainProj (satakeFamily.proj hχ S)))
      (indexFunctor (plainProj (spectralFamily.proj X BG))) (mapHo Φ)
        (PlainOperator.moduleObject (m + 1)) θ := by
  obtain ⟨hcol₁, hcol₂, F, hr, hr', Q, ht, hF, hQ, hW⟩ :=
    exists_keepsCouniversal hG hS hΦ hcc hcol m
  replace hW := hW hx hO
  -- the families
  obtain ⟨hL, hC⟩ := leftFibrations_chains (X := X) hG
  have hA := Hecke.isCoCartesianFibration_globalAutomorphicFamily_of_reductive hG χ hχ
  have hR := isCoCartesianFibration_representationFamily X BG
  have hq₁ : IsCoCartesianFibration (plainProj (satakeFamily.proj hχ S)) :=
    .of_isPullback (.of_hasPullback _ _) (isCoCartesianFibration_satakeFamily hχ hS.1 (hC L χ hχ)
      hL hA)
  have hq₂ : IsCoCartesianFibration (plainProj (spectralFamily.proj X BG)) :=
    .of_isPullback (.of_hasPullback _ _) (SpectralFibration.isCoCartesianFibration_spectralFamily X
      BG)
  let W := ((mapHo Q ⋙ fibreToFiber _ _) ⋙
    fibreWord (actOn ⟨FinPtd.of 0, Fin.elim0⟩ m) ht).obj (hoObj O)
  have h₁ := isPullbackFunctor_of_isCoCartesianFibration hq₁ relabel
  have h₂ := isPullbackFunctor_of_isCoCartesianFibration hq₂ relabel
  rw [← moduleColours_comp hcol₁, ← mapHo_comp_indexFunctor] at h₁
  rw [← moduleColours_comp hcol₂, ← mapHo_comp_indexFunctor] at h₂
  have e₁ : mapHo (moduleColours hcol₁) ⋙ mapHo (pullback.fst _ _) =
      mapHo (pullback.fst _ _) ⋙ mapHo (pullback.fst _ _ ≫ pullback.snd _ S) := by
    rw [← mapHo_comp, ← mapHo_comp, moduleColours, pullback.lift_fst]
  have e₂ : mapHo (moduleColours hcol₂) ⋙ mapHo (pullback.fst _ _) =
      mapHo (pullback.fst _ _) ⋙ mapHo (pullback.fst _ _ ≫ spectralFamily.keepColours X BG) := by
    rw [← mapHo_comp, ← mapHo_comp, moduleColours, pullback.lift_fst]
  have e : F.toFunctor ⋙ mapHo (pullback.fst _ _) = mapHo (pullback.fst _ _) ⋙ mapHo Φ := by
    rw [hF, ← mapHo_comp, ← mapHo_comp, relabelledMap, pullback.lift_fst]
  have hd : (relabel.{u + 1}).obj (labelled (withModule ⟨FinPtd.of 0, Fin.elim0⟩ m) m) =
      ⟨wholeObj.{u} m, m + 1⟩ := congrArg (fun P : FactorisationOperad => (⟨P, m + 1⟩ :
        PlainOperator)) (colours_moduleObject (Fin.elim0 : Fin 0 → _))
  have hO₁ := ((mapHo Q ⋙ fibreToFiber _ _).obj (hoObj O)).2
  have hd' : (relabel.{u + 1}).obj ((indexFunctor (relabelledProj
      (representationFamily.proj X BG))).obj W.obj) = ⟨wholeObj.{u} m, m + 1⟩ :=
    (congrArg relabel.obj hO₁).trans hd
  have hγ : (mapHo (fromSpreadSheaves X BG m ≫ (fibre _ _).ι)).obj (hoObj O) =
      (mapHo (pullback.fst (representationFamily.proj X BG)
        (nerveMap (relabel ⋙ PlainOperator.colours)))).obj W.obj :=
    congrArg (fun f => (mapHo f).obj (hoObj O)) hQ.symm
  have ht₁ : HEq (relabel.map (toModuleAlone (labelled (withModule.{u + 1}
    ⟨FinPtd.of 0, Fin.elim0⟩ m) m))) (PlainOperator.toModule ⟨wholeObj.{u} m, m + 1⟩) :=
    map_toModuleAlone_heq m
  have hs₁ : HEq (relabel.map (actOn.{u + 1} ⟨FinPtd.of 0, Fin.elim0⟩ m))
      (MainEquivalence.actAt.{u} (id : Fin (m + 1) → Fin (m + 1)) id) :=
    (map_actOn_heq m).trans (heq_of_eq ((congrArg (· ≫ colourAction m id)
      (relabelModule_id (wholeObj.{u} m) (m + 1))).trans (Category.id_comp _)).symm)
  refine IsCouniversalOver.of_spans (W := W) (isPullbackFunctor_of_isCoCartesianFibration hR
    (relabel ⋙ PlainOperator.colours)) h₁ h₂ e₁ e₂ e (fun hc Z => hW _ hc Z) (x := E.pair)
      (x' := E'.pair) (E.colour ≪≫ eqToIso hγ) ?_
      (isStronglyCocartesian_map_eqToHom_comp E.isStronglyCocartesian_module hO₁ hd ht₁)
      (isStronglyCocartesian_map_eqToHom_comp E.isStronglyCocartesian_value hO₁ hd hs₁)
      (isStronglyCocartesian_map_eqToHom_comp E'.isStronglyCocartesian_module hO₁ hd ht₁)
      (isStronglyCocartesian_map_eqToHom_comp E'.isStronglyCocartesian_value hO₁ hd hs₁)
      (hd' ▸ hu) hu' hν hθ h h' hc
  have hi := E.isHomLift_colour
  have hd₀ : (relabel.{u + 1} ⋙ PlainOperator.colours).obj ((indexFunctor (relabelledProj
      (representationFamily.proj X BG))).obj W.obj) = wholeObj.{u} m :=
    congrArg PlainOperator.colours.obj hd'
  rw [hd₀]
  exact inferInstanceAs ((indexFunctor (representationFamily.proj X BG)).IsHomLift
    (𝟙 (wholeObj.{u} m)) (E.colour.hom ≫ eqToHom hγ))

end CoarseFunctor

end SatakeTheory
