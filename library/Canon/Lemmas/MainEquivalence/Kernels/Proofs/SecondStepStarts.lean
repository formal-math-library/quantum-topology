import Canon.Lemmas.MainEquivalence.Kernels.Proofs.PointMaps

/-!
# The first bundles of the chains of two steps

A chain of two steps has as parts the chain of its first step, with and without the colour that it
keeps, and the chain of its first and last bundle.  A section of the first bundle of the whole chain
gives one for each of them, and maps of families of chains keep it.

## Main results

* `SatakeTheory.MainEquivalence.startsTo_map`: maps of chains keep the maps to their first bundles.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsStatement
  LanglandsSpectral DerivedGeometry SSet LanglandsTheory LanglandsTheory.Hecke InfinityCat
open LanglandsStatement.HeckeActionOperad SatakeTheory.HeckeKernel SatakeTheory.Tori
open SatakeTheory.CoarseFunctor SatakeTheory.ModuleFibre SatakeTheory.OneLabel SatakeTheory.OpenWindow
open SatakeTheory.PointFibre (ratPoint)
open SatakeTheory.LocalHecke (localFibre)

namespace SatakeTheory.MainEquivalence

section Starts

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {b : (squareRootGerbe L).obj}

omit [IsAlgClosed k] in
/-- The identity keeps the map to the first bundle. -/
theorem StartsTo.id {ρ : ModuleOperation.{u + 1}} {a : (rootedCurveFibre L ρ).obj}
    (q : b ⟶ (rootFunctor L (GlobalCut.start ρ)).obj a) : StartsTo (𝟙 a.1) q q := by
  have h := StartsTo.of_map (𝟙 a) q
  rwa [CategoryTheory.Functor.map_id, Category.comp_id] at h

omit [IsAlgClosed k] in
/-- Equal maps to the first bundle. -/
theorem StartsTo.congr {ρ ρ' : ModuleOperation.{u + 1}} {a : (rootedCurveFibre L ρ).obj}
    {a' : (rootedCurveFibre L ρ').obj} {f : a.1 ⟶ a'.1}
    {q : b ⟶ (rootFunctor L (GlobalCut.start ρ)).obj a}
    {q' q'' : b ⟶ (rootFunctor L (GlobalCut.start ρ')).obj a'} (h : StartsTo f q q')
    (e : q' = q'') : StartsTo f q q'' :=
  e ▸ h

variable {m : ℕ} {e : Fin 1 → Fin (m + 1)} (a : (rootedCurveFibre L (twoSteps.{u} e)).obj)
  (q : b ⟶ (rootFunctor L (GlobalCut.start (twoSteps.{u} e))).obj a)

/-- Nothing acts before the first step. -/
theorem start_firstStep : GlobalCut.start (twoSteps.{u} e) =
    (GlobalCut.start (keptStep.{u} e)).lift (firstStep e) :=
  start_eq_lift (firstStep e) fun _ => rfl

/-- Nor does anything without the second colour. -/
theorem start_toKeptStep : GlobalCut.start (firstOfTwo.{u} e) =
    (GlobalCut.start (keptStep.{u} e)).lift (toKeptStep e) :=
  start_eq_lift (toKeptStep e) fun _ => rfl

/-- The first bundle of the chain of the first step. -/
theorem partStart_comp : (q ≫ (partStart L e).toNatTrans.app a) ≫
    (startTransport L (start_toKeptStep (e := e))).toNatTrans.app ((firstPart e L).obj a) ≫
      (rootFunctor L (GlobalCut.start _)).map ((firstPartHom e L).toNatTrans.app a) =
    q ≫ (startTransport L (start_firstStep (e := e))).toNatTrans.app a := by
  have key {C : Type (u + 1)} [Category.{u} C] {A B D E G : C} (q : A ⟶ B) (x : B ⟶ D) (y : E ⟶ D)
      (z : G ⟶ E) (hy : IsIso y) (hz : IsIso z) :
      (q ≫ x ≫ inv y ≫ inv z) ≫ z ≫ y = q ≫ x := by simp
  exact key q _ _ _ (isIso_transformation_app (BasedCategory.whiskerRight (firstPartHom e L)
    (rootFunctor L _)) a) (isIso_transformation_app (startTransport L start_toKeptStep)
      ((firstPart e L).obj a))

/-- The first bundle of the chain of the first step without the second colour. -/
theorem startsTo_toKeptStep :
    StartsTo (toTransport L (toKeptStep e) ((firstPart e L).obj a) ≫
        ((firstPartHom e L).toNatTrans.app a).1) (q ≫ (partStart L e).toNatTrans.app a)
      (q ≫ (startTransport L (start_firstStep (e := e))).toNatTrans.app a) :=
  ((StartsTo.of_transport (start_toKeptStep (e := e)) ((firstPart e L).obj a) _).comp
    (StartsTo.of_map ((firstPartHom e L).toNatTrans.app a) _)).congr
      ((Category.assoc _ _ _).trans (partStart_comp a q))

end Starts

section Second

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [Algebra.FinitePresentation k H] [ConnectedSpace (PrimeSpectrum H)]
  (hH : IsReductive k H) {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (𝒜 : HalfFormAtlas X) (F : AdjointForm k H) {L : StackLine (bunStack X (hopfGroup k H))}
  {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
  {hL : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} (k := k) (H := H) (X := X)))}
  {Z : ClassicalPrestack k} {m : ℕ} {e : Fin 1 → Fin (m + 1)}
  {W : Z.toBasedCategory ⥤ᵇ (rootedCurveFibre L (twoSteps.{u} e)).toBasedCategory}
  {x : ULift.{u} (Fin (mapOperation (colourAction.{u + 1} 0 e)).tgt.size) →
    (testScheme (CommAlgCat.of k k) ⟶ X)}
  {b : (squareRootGerbe L).obj} (σ : DiscSection (x ⟨e 0⟩) ((squareRootGerbeProj L).obj b))
  {p₀ p₁ : Z.toBasedCategory ⥤ᵇ
    ((canonicalFibre hH 𝒜 F (x ⟨e 0⟩)).prod (sliceBase b)).toBasedCategory}
  (i₀ : W.comp (firstChain e L) ⟶ modifiedChains hH 𝒜 F hG σ hL p₀)
  (i₁ : W.comp (rootedCurveTransport L (joinedStep e)) ⟶ modifiedChains hH 𝒜 F hG σ hL p₁)
  {q : ∀ z, b ⟶ (rootFunctor L (GlobalCut.start _)).obj (W.obj z)}
  (h₀ : ∀ z, (q z ≫ (firstStart L e).toNatTrans.app (W.obj z)) ≫
    (rootFunctor L (GlobalCut.start _)).map (i₀.toNatTrans.app z) =
      ((modifiedChain hH 𝒜 F hG σ hL).obj (p₀.obj z)).2)
  (h₁ : ∀ z, (q z ≫ (joinedStart L e).toNatTrans.app (W.obj z)) ≫
    (rootFunctor L (GlobalCut.start _)).map (i₁.toNatTrans.app z) =
      ((modifiedChain hH 𝒜 F hG σ hL).obj (p₁.obj z)).2)

omit [Algebra.FinitePresentation k H] in
include h₁ in
/-- The chains of the first and the last bundle start at the given one. -/
theorem startsTo_joinedStep (z : Z.obj) :
    StartsTo (toTransport L (joinedStep e) (W.obj z) ≫ (i₁.app z).1) (q z)
      ((modifiedChain hH 𝒜 F hG σ hL).obj (p₁.obj z)).2 := by
  have h := (StartsTo.of_transport (start_joinedStep e) (W.obj z) (q z)).comp
    (StartsTo.of_map (i₁.toNatTrans.app z) _)
  exact h.congr (h₁ z)

omit [Algebra.FinitePresentation k H] in
include h₀ in
/-- So do the chains of the first two bundles. -/
theorem startsTo_toFirstStep (z : Z.obj) :
    StartsTo (toTransport L (toFirstStep e) ((W.comp (firstPart e L)).obj z) ≫ (i₀.app z).1)
      (q z ≫ (partStart L e).toNatTrans.app (W.obj z))
      ((modifiedChain hH 𝒜 F hG σ hL).obj (p₀.obj z)).2 := by
  have h := (StartsTo.of_transport (L := L) (o := toFirstStep e)
    (start_eq_lift (toFirstStep e) fun a => (act_dropPlace e 2 a).trans
      (if_neg (Fin.not_lt_zero _))) ((W.comp (firstPart e L)).obj z)
        (q z ≫ (partStart L e).toNatTrans.app (W.obj z))).comp
    (StartsTo.of_map (i₀.toNatTrans.app z) _)
  exact h.congr ((congrArg (· ≫ _) (Category.assoc _ _ _)).trans (h₀ z))

omit [Algebra.FinitePresentation k H] in
include h₁ in
/-- **Maps of chains keep the maps to their first bundles.** -/
theorem startsTo_map {z z' : Z.obj} (f : z ⟶ z') : StartsTo (W.map f).1 (q z) (q z') := by
  have key {C : Type (u + 1)} [Category.{u} C] {A B B' D D' E E' : C} {q : A ⟶ B} {q' : A ⟶ B'}
      {w : B ⟶ B'} {j : B ⟶ D} {j' : B' ⟶ D'} {t : D ⟶ D'} {r : D ⟶ E} {r' : D' ⟶ E'} {v : E ⟶ E'}
      {β : A ⟶ E} {β' : A ⟶ E'} (_ : IsIso j') (_ : IsIso r') (e₁ : w ≫ j' = j ≫ t)
      (e₂ : t ≫ r' = r ≫ v) (e₃ : (q ≫ j) ≫ r = β) (e₄ : (q' ≫ j') ≫ r' = β') (e₅ : β ≫ v = β') :
      q ≫ w = q' := by
    rw [← cancel_mono j', ← cancel_mono r', e₄, ← e₅, ← e₃]
    simp [e₁, e₂]
  refine (StartsTo.of_map (W.map f) (q z)).congr ?_
  exact key (isIso_transformation_app (joinedStart L e) (W.obj z'))
    (isIso_transformation_app (BasedCategory.whiskerRight i₁ (rootFunctor L _)) z')
    ((joinedStart L e).toNatTrans.naturality (W.map f))
    ((BasedCategory.whiskerRight i₁ (rootFunctor L _)).toNatTrans.naturality f) (h₁ z) (h₁ z')
    ((modifiedChain hH 𝒜 F hG σ hL).map (p₁.map f)).2

end Second

end SatakeTheory.MainEquivalence
