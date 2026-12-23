import Canon.Lemmas.LanglandsSatake.Exact.FibreDimension
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Proofs.LatticeSatake
import Canon.Lemmas.SatakeTheory.Unique.Values.Proofs.OpenValues

/-!
# Half-twisted crystals of `IC_l` at the windows of all levels of the weight

Over an affine open of the curve with a coordinate the half-twisted crystal of the system `IC_l` is,
at the window of every level `N` at which `t^l` is bounded, the pullback of the crystal of `IC_l` on
the lattice ambient of level `N`.  For high levels this is the value at a member of the system; the
points of each window lie in the next one, and so it passes to the levels below.

## Main results

* `SatakeTheory.OpenWindow.nextWindow`: the points of one window among those of the next.
* `SatakeTheory.OpenWindow.nonempty_openValue_iso_of_isIntersectionCohomology`
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry HopfAlgebra LanglandsStatement LanglandsSpectral
  DerivedGeometry
open DerivedGeometry.ClassicalPrestack (elementsProj ofFunctorMap)
open LanglandsStatement.FactorisationOperation (identity)
open ClassicalLanglands (pushforwardDModule)
open SatakeTheory.OneLabel

namespace SatakeTheory

section Levels

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FinitePresentation k H]
  {ρ : MatrixRealisation k H} {N : ℕ}

section

variable {R : CommAlgCat.{u} k} {c : (torsorGrassmannian (hopfGroup k H)).obj R}

/-- A class of loops of one level is one of the next level. -/
theorem OneLabel.IsLoopClass.succ (hc : IsLoopClass ρ N c) : IsLoopClass ρ (N + 1) c := by
  obtain ⟨g, hg, h⟩ := hc
  exact ⟨g, hg.succ, h⟩

/-- The point of a class in the ambient of the next level. -/
theorem OneLabel.classWindow_ambientInclusion (hc : IsLoopClass ρ N c) :
    classWindow hc ≫ ρ.ambientInclusion N k = classWindow hc.succ := by
  obtain ⟨g, hg, h⟩ := hc
  refine Over.OverMorphism.ext ?_
  rw [classWindow_left _ hg.succ h]
  refine (congrArg (· ≫ (ρ.ambientInclusion N k).left) (classWindow_left _ hg h)).trans ?_
  exact congrArg (·.left) (loopPointOver_ambientInclusion hg)

end

namespace OpenWindow.NaturalClass

variable {P : ClassicalPrestack k} (c : NaturalClass H P)

variable (ρ N) in
/-- The points of one level among those of the next. -/
def levelSucc : (c.levelPart ρ N).toBasedCategory ⥤ᵇ (c.levelPart ρ (N + 1)).toBasedCategory where
  toFunctor := ObjectProperty.ιOfLE fun _ h => IsLoopClass.succ h
  w := rfl

/-- The lattices of the points of one level and of the next. -/
theorem levelSucc_window : (c.levelSucc ρ N).comp (c.window ρ (N + 1)) =
    (c.window ρ N).comp (windowInclusion ρ N) :=
  @DerivedFoundations.basedFunctor_ext _ _ _ _
    (inferInstanceAs (CategoryOfElements.π _).Faithful) _ _ fun a =>
      congrArg (Sigma.mk _) (classWindow_ambientInclusion a.property).symm

end OpenWindow.NaturalClass

end Levels

section Crystals

variable {k : Type u} [Field k] [CharZero k] {S S' Q W W' : ClassicalPrestack k}
  {β : S.toBasedCategory ⥤ᵇ W.toBasedCategory} {i : W.toBasedCategory ⥤ᵇ W'.toBasedCategory}

/-- Pullback of crystals along a composite. -/
theorem OneLabel.nonempty_iso_comp_iff {K : Crystals S} {M : Crystals W'} :
    Nonempty (K ≅ (crystalPullback (β.comp i)).obj M) ↔
      Nonempty (K ≅ (crystalPullback β).obj ((crystalPullback i).obj M)) := by
  rw [crystalPullback_comp, Functor.comp_obj]

/-- Crystals with one pullback to some points have one pullback to the points over these. -/
theorem OneLabel.nonempty_pullback_iso {τ : S.toBasedCategory ⥤ᵇ S'.toBasedCategory}
    {α' : S'.toBasedCategory ⥤ᵇ Q.toBasedCategory} {α : S.toBasedCategory ⥤ᵇ Q.toBasedCategory}
    {β' : S'.toBasedCategory ⥤ᵇ W'.toBasedCategory} (hα : τ.comp α' = α)
    (hβ : τ.comp β' = β.comp i) {K : Crystals Q} {M : Crystals W'}
    (h : Nonempty ((crystalPullback α').obj K ≅ (crystalPullback β').obj M)) :
    Nonempty ((crystalPullback α).obj K ≅
      (crystalPullback β).obj ((crystalPullback i).obj M)) := by
  obtain ⟨e⟩ := h
  have h₁ := congrArg crystalPullback hα
  have h₂ := congrArg crystalPullback hβ
  rw [crystalPullback_comp] at h₁ h₂
  rw [crystalPullback_comp] at h₂
  exact ⟨eqToIso (Functor.congr_obj h₁ K).symm ≪≫ (crystalPullback τ).mapIso e ≪≫
    eqToIso (Functor.congr_obj h₂ M)⟩

end Crystals

namespace OpenWindow

section Unique

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [ConnectedSpace (PrimeSpectrum H)] {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] (hH : IsReductive k H) (T : BorelTorus k H Λ) {σ : MatrixRealisation k H}
  {l : Λ →+ ℤ} {N : ℕ}

include hH in
/-- The module `IC_l` is unique, also when `l` is not dominant. -/
theorem nonempty_iso_of_isIntersectionCohomology
    {M M' : SheafOfModules.{u} (differentialOperatorSheaf (σ.latticeAmbient N k))}
    (hM : σ.IsIntersectionCohomology T N l M) (hM' : σ.IsIntersectionCohomology T N l M') :
    Nonempty (M ≅ M') := by
  obtain ⟨m, ⟨hm, hlm⟩, -⟩ := T.existsUnique_mem_arcOrbit hH (T.grassmannianPoint l)
  have h := LanglandsSatake.arcOrbit_eq_of_mem T hlm
  have hpts : σ.schubertPoints T N l = σ.schubertPoints T N m := by
    simp only [MatrixRealisation.schubertPoints, h]
  have hcell : σ.schubertCell T N l = σ.schubertCell T N m := by
    simp only [MatrixRealisation.schubertCell, MatrixRealisation.schubertVariety, hpts, h]
  have hb : σ.IsBounded N (T.loopPoint m) :=
    (σ.schubertPoints_nonempty_iff T).1 (hpts ▸ (σ.schubertPoints_nonempty_iff T).2 hM.1)
  exact MatrixRealisation.IsIntersectionCohomology.nonempty_iso hH T σ hm ⟨hb, hcell ▸ hM.2⟩
    ⟨hb, hcell ▸ hM'.2⟩

end Unique

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [Algebra.FinitePresentation k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {V : X.left.Opens} {s : Γ(X.left, V)} (hV : IsAffineOpen V) (hs : IsCoordinate X.hom s)
  (hH : IsReductive k H) (𝒜 : HalfFormAtlas X) (F : AdjointForm k H)
  (hL : SSet.leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] (T : BorelTorus k H Λ)
  {σ : MatrixRealisation k H} {N : ℕ}

section Next

variable (hσ : IsSelfDual σ)

/-- The lattices of the points of a window. -/
theorem toScheme_snd : (openSchemeWindow hV hs hH 𝒜 F T hσ N).toScheme.comp
    (ofFunctorMap ((Scheme.schemePoints (.of k)).map (prod.snd : openAmbient V σ N ⟶ _))) =
      (elementsProj _ (openLevelRoots hV hs hH 𝒜 F σ N)).comp
        ((chartedMovingClass hV hs hH 𝒜 F).window σ N) :=
  congrArg (BasedFunctor.comp _) (chartedOpenWindow_snd hV hs hH 𝒜 F)

/-- The points of the window of one level among those of the next. -/
def nextWindow (N : ℕ) : (openSchemeWindow hV hs hH 𝒜 F T hσ N).source.toBasedCategory ⥤ᵇ
    (openSchemeWindow hV hs hH 𝒜 F T hσ (N + 1)).source.toBasedCategory where
  toFunctor :=
    { obj a := ⟨⟨a.1.obj, a.1.property.succ⟩, a.2⟩
      map f := ⟨ObjectProperty.homMk f.1.hom, f.2⟩ }
  w := rfl

theorem nextWindow_toPoints :
    (nextWindow hV hs hH 𝒜 F T hσ N).comp (openSchemeWindow hV hs hH 𝒜 F T hσ (N + 1)).toPoints =
      (openSchemeWindow hV hs hH 𝒜 F T hσ N).toPoints :=
  rfl

/-- The lattices of the points of one window and of the next. -/
theorem nextWindow_toScheme :
    (nextWindow hV hs hH 𝒜 F T hσ N).comp
        ((openSchemeWindow hV hs hH 𝒜 F T hσ (N + 1)).toScheme.comp
          (ofFunctorMap ((Scheme.schemePoints (.of k)).map
            (prod.snd : openAmbient V σ (N + 1) ⟶ _)))) =
      ((openSchemeWindow hV hs hH 𝒜 F T hσ N).toScheme.comp
        (ofFunctorMap ((Scheme.schemePoints (.of k)).map
          (prod.snd : openAmbient V σ N ⟶ _)))).comp (windowInclusion σ N) := by
  rw [toScheme_snd, toScheme_snd]
  exact congrArg (BasedFunctor.comp (elementsProj _ (openLevelRoots hV hs hH 𝒜 F σ N)))
    (chartedMovingClass hV hs hH 𝒜 F).levelSucc_window

end Next

variable (L : LatticeCrystals σ (P := σ.IsSatakeModule T)
      (F := fun N => pushforwardDModule (σ.ambientInclusion N k))
      fun _ _ => LanglandsSatake.isSatakeModule_pushforward σ hH)
  {l : Λ →+ ℤ} {A : σ.SatakeCategory T}

/-- A crystal that is the pullback of the crystal of `IC_l` at the windows of high levels is so at
the windows of all levels of `t^l`. -/
theorem nonempty_iso_of_forall_le (hσ : IsSelfDual σ) {Q : ClassicalPrestack k}
    {G : (chartedOpen V 𝒜 F hH).toBasedCategory ⥤ᵇ Q.toBasedCategory} {K : Crystals Q} {m : ℕ}
    (h : ∀ N, m ≤ N → ∀ I : (σ.IsSatakeModule T N).FullSubcategory,
      σ.IsIntersectionCohomology T N l I.obj →
        Nonempty ((crystalPullback ((openSchemeWindow hV hs hH 𝒜 F T hσ N).toPoints.comp G)).obj K ≅
          (crystalPullback ((openSchemeWindow hV hs hH 𝒜 F T hσ N).toScheme.comp (ofFunctorMap
            ((Scheme.schemePoints (.of k)).map (prod.snd : openAmbient V σ N ⟶ _))))).obj
              ((L.crystal N).obj I)))
    (I : (σ.IsSatakeModule T N).FullSubcategory) (hI : σ.IsIntersectionCohomology T N l I.obj) :
    Nonempty ((crystalPullback ((openSchemeWindow hV hs hH 𝒜 F T hσ N).toPoints.comp G)).obj K ≅
      (crystalPullback ((openSchemeWindow hV hs hH 𝒜 F T hσ N).toScheme.comp
        (ofFunctorMap ((Scheme.schemePoints (.of k)).map (prod.snd : openAmbient V σ N ⟶ _))))).obj
          ((L.crystal N).obj I)) := by
  obtain ⟨d, hd⟩ : ∃ d, m ≤ N + d := ⟨m, by omega⟩
  induction d generalizing N with
  | zero => exact h N hd I hI
  | succ d ih =>
    have hG : (nextWindow hV hs hH 𝒜 F T hσ N).comp
        ((openSchemeWindow hV hs hH 𝒜 F T hσ (N + 1)).toPoints.comp G) =
          (openSchemeWindow hV hs hH 𝒜 F T hσ N).toPoints.comp G :=
      congrArg (BasedFunctor.comp · G) (nextWindow_toPoints hV hs hH 𝒜 F T hσ)
    have hI' : σ.IsIntersectionCohomology T (N + 1) l ((nextLevel (P := σ.IsSatakeModule T)
        (fun _ _ => LanglandsSatake.isSatakeModule_pushforward σ hH) N).obj I).obj :=
      MatrixRealisation.IsIntersectionCohomology.pushforwardDModule hH T σ hI
    obtain ⟨e⟩ := nonempty_pullback_iso hG (nextWindow_toScheme hV hs hH 𝒜 F T hσ)
      (ih _ hI' (by omega))
    exact ⟨e ≪≫ (crystalPullback _).mapIso ((L.iso N).app I).symm⟩

/-- **The half-twisted crystal of `IC_l` at the windows over an open** is, at every level of `t^l`,
the pullback of the crystal of `IC_l` on the lattice ambient of this level. -/
theorem nonempty_openValue_iso_of_isIntersectionCohomology (hσ : IsSelfDual σ)
    (hA : σ.IsIntersectionCohomologySystem T l A) (I : (σ.IsSatakeModule T N).FullSubcategory)
    (hI : σ.IsIntersectionCohomology T N l I.obj) :
    Nonempty ((crystalPullback ((openSchemeWindow hV hs hH 𝒜 F T hσ N).toPoints.comp
        ((chartedOpenι hH 𝒜 F V).comp (grassmannianRooted hL 0)))).obj
          ((rootedCrystals hH 𝒜 F hasOneLabel_identity hL startEnd).obj
            ((L.toCrystals (BasedFunctor.id (loopPrestack k H (Fin 2)).toBasedCategory) 0 1 k).obj
              A)) ≅
      (crystalPullback (openSchemeWindow hV hs hH 𝒜 F T hσ N).toScheme).obj
        ((crystalPullback (ofFunctorMap ((Scheme.schemePoints (.of k)).map
          (prod.snd : openAmbient V σ N ⟶ _)))).obj ((L.crystal N).obj I))) := by
  obtain ⟨m, hm⟩ := hA
  refine nonempty_iso_comp_iff.1 (nonempty_iso_of_forall_le hV hs hH 𝒜 F T L hσ
    (m := max m (LevelFunctors.start (R := k) (P := σ.IsSatakeModule T) A))
    (fun N hN J hJ => ?_) I hI)
  obtain ⟨e⟩ := nonempty_iso_comp_iff.2 (nonempty_openValue_iso hV hs hH 𝒜 F hL T L (R := k) hσ
    ((le_max_right _ _).trans hN))
  obtain ⟨f⟩ := nonempty_iso_of_isIntersectionCohomology hH T
    (hm N ((le_max_left _ _).trans hN)) hJ
  exact ⟨e ≪≫ (crystalPullback _).mapIso ((L.crystal N).mapIso (ObjectProperty.isoMk _ f))⟩

end OpenWindow

end SatakeTheory

end
