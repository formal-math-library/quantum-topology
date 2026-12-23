import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Functor.Proofs.RootedPoints
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Proofs.ClassCrystals

/-!
# Half-twisted crystals of stable systems at points with classes

Let a family of chains with a chart with spinors have classes of loops, which are those of its
loops.  The half-twisted crystal of a stable system of modules on the lattice ambients vanishes off
the points of the levels from which the system is stable.  At the points of such a level with an
isomorphism from the canonical root it is the pullback of the crystal of the member of the system.

## Main results

* `SatakeTheory.zeroOver_pullback_toCrystals`
* `SatakeTheory.nonempty_pullback_toCrystals_iso`
-/

noncomputable section

universe u v w x y

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsStatement
  LanglandsSpectral DerivedGeometry LanglandsTheory LanglandsTheory.Hecke
open DerivedGeometry.ClassicalPrestack (restrictPointsι elementsProj)
open LanglandsTheory.Kashiwara (avoiding)
open SatakeTheory.LocalHecke (localFibre)
open SatakeTheory.OneLabel
open SatakeTheory.OpenWindow (NaturalClass)

namespace SatakeTheory

namespace OneLabel

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {σ : MatrixRealisation k H} {N : ℕ}

/-- The level of the loops of a point is that of its class. -/
theorem ofLevel_iff_of_class [Algebra.FinitePresentation k H] {I : Type v} {T : ClassicalPrestack k}
    {ℓ : T.toBasedCategory ⥤ᵇ LoopChain.overAlgebras k H I} {i j : I} {Q : ClassicalPrestack k}
    {q : Q.toBasedCategory ⥤ᵇ T.toBasedCategory} {c : NaturalClass H Q}
    {h : ∀ a, ∃ g, loopTorsorClass k H (Q.p.obj a) g = c.cls a}
    (α : q.comp (ℓ.comp (LoopChain.restrict ![i, j])) ⟶ c.loops h) {a : Q.obj} :
    ofLevel ℓ σ N i j (q.obj a) ↔ c.level σ N a := by
  refine ⟨fun ha => ?_, ofLevel_of_class (ρ := σ) (N := N) α⟩
  have := isIso_map_app α a
  let P : LoopChain k H I := ℓ.obj (q.obj a)
  let P' : LoopChain k H (Fin 2) := ⟨P.base, P.loop ∘ ![i, j]⟩
  let f : P' ⟶ c.loopsAt h a := α.toNatTrans.app a
  have hf : Function.Injective (LoopChain.Hom.change f).base.hom :=
    (ConcreteCategory.bijective_of_isIso ((LoopChain.overAlgebras k H (Fin 2)).p.map
      (α.toNatTrans.app a))).1
  have e : LoopChain.hasLevel σ N 0 1 P' := ha
  exact (c.hasLevel_loopsAt_iff h).1 ((LoopChain.hasLevel_iff_of_injective f hf).2 e)

/-- The crystals of stable systems vanish off the levels from which they are stable. -/
theorem LatticeCrystals.supportedAt_toCrystals_of_start_le [CharZero k] {C : ℕ → Type w}
    [∀ n, Category.{x} (C n)] {F : ∀ n, C n ⥤ C (n + 1)} {P : ∀ n, ObjectProperty (C n)}
    {hP : ∀ n M, P n M → P (n + 1) ((F n).obj M)} (L : LatticeCrystals σ hP) {R : Type y}
    [CommRing R] [∀ n, Preadditive (C n)] [∀ n, Linear R (C n)] [∀ n, (F n).Additive]
    [∀ n, (F n).Linear R] {I : Type v} {T : ClassicalPrestack k}
    (ℓ : T.toBasedCategory ⥤ᵇ LoopChain.overAlgebras k H I) (i j : I)
    {A : (eventually R F P).FullSubcategory} (hN : LevelFunctors.start A ≤ N) :
    supportedAt σ ℓ i j N ((L.toCrystals ℓ i j R).obj A) :=
  mem_zeroCrystals_iff.2 ((mem_zeroCrystals_iff.1 ((L.spread ℓ i j N).property
    ⟨_, LevelFunctors.mem hN⟩)).of_iso ((L.levelFunctors ℓ i j).compare A N hN).symm)

end OneLabel

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [Algebra.FinitePresentation k H] [ConnectedSpace (PrimeSpectrum H)]
  (hH : IsReductive k H) {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (𝒜 : HalfFormAtlas X) (F : AdjointForm k H) {ρ : FactorisationOperation.{u + 1}}
  (hρ : HasOneLabel ρ) (hL : SSet.leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  {I : Type} [Nonempty I] (c : I → ChainNode ρ) {Z : ClassicalPrestack k}
  (K : Z.toBasedCategory ⥤ᵇ (localFibre hL ρ).toBasedCategory)
  (hK : ∀ z, hasSpinorChart 𝒜 F (K.obj z).1.chain) {i j : I} {cl : NaturalClass H Z}
  {h : ∀ a, ∃ g, loopTorsorClass k H (Z.p.obj a) g = cl.cls a}
  (α : (loopsOf hH 𝒜 F hρ hL c K hK).comp
    ((BasedFunctor.id (loopPrestack k H I).toBasedCategory).comp (LoopChain.restrict ![i, j])) ⟶
      cl.loops h)
  {σ : MatrixRealisation k H} {C : ℕ → Type w} [∀ n, Category.{x} (C n)]
  {E : ∀ n, C n ⥤ C (n + 1)} {P : ∀ n, ObjectProperty (C n)}
  {hP : ∀ n M, P n M → P (n + 1) ((E n).obj M)} (L : LatticeCrystals σ hP) {R : Type y}
  [CommRing R] [∀ n, Preadditive (C n)] [∀ n, Linear R (C n)] [∀ n, (E n).Additive]
  [∀ n, (E n).Linear R] {A : (eventually R E P).FullSubcategory} {N : ℕ}
  (hN : LevelFunctors.start A ≤ N)

omit [Algebra.FinitePresentation k H] in
/-- The loops of a part of a family. -/
theorem loopsOf_comp {Y : ClassicalPrestack k} (Φ : Y.toBasedCategory ⥤ᵇ Z.toBasedCategory) :
    loopsOf hH 𝒜 F hρ hL c (Φ.comp K) (fun y => hK (Φ.obj y)) =
      Φ.comp (loopsOf hH 𝒜 F hρ hL c K hK) :=
  BasedFunctor.comp_assoc Φ (chainsOf hL (hasSpinorChart_of_hom hH hρ) K hK)
    (spinorLoops hH 𝒜 F hρ c)

include α hN

/-- **The half-twisted crystal of a stable system** vanishes off the points of the levels from which
the system is stable. -/
theorem zeroOver_pullback_toCrystals {β : Z.baseCenter}
    (hβ : IsDoubleCover β (spinorFamilyRoots hH 𝒜 F hL K hK)) :
    ZeroOver (avoiding Z {a | cl.level σ N a}) ((crystalPullback K).obj
      ((rootedCrystals hH 𝒜 F hρ hL c).obj
        ((L.toCrystals (BasedFunctor.id (loopPrestack k H I).toBasedCategory) i j R).obj A))) := by
  have hS : {a | cl.level σ N a} =
      {z | LoopChain.hasLevel σ N i j ((loopsOf hH 𝒜 F hρ hL c K hK).obj z)} :=
    Set.ext fun a => (ofLevel_iff_of_class α).symm
  rw [hS]
  exact zeroOver_pullback_rootedCrystals hH 𝒜 F hρ hL c K hK hβ σ
    (L.supportedAt_toCrystals_of_start_le _ i j hN)

/-- **At the points of such a level** with an isomorphism from the canonical root it is the pullback
of the crystal of the member of the system. -/
theorem nonempty_pullback_toCrystals_iso :
    let ι := restrictPointsι Z (cl.level σ N) cl.level_of_hom
    let Φ := elementsProj (cl.levelPart σ N)
      (spinorFamilyRoots hH 𝒜 F hL (ι.comp K) fun a => hK a.obj)
    Nonempty ((crystalPullback (Φ.comp (ι.comp K))).obj ((rootedCrystals hH 𝒜 F hρ hL c).obj
        ((L.toCrystals (BasedFunctor.id (loopPrestack k H I).toBasedCategory) i j R).obj A)) ≅
      (crystalPullback (Φ.comp (cl.window σ N))).obj
        ((L.crystal N).obj ⟨_, LevelFunctors.mem hN⟩)) := by
  intro ι Φ
  let M := (L.toCrystals (BasedFunctor.id (loopPrestack k H I).toBasedCategory) i j R).obj A
  obtain ⟨e⟩ := nonempty_rootedCrystals_elements_iso hH 𝒜 F hρ hL c (ι.comp K) fun a => hK a.obj
  rw [loopsOf_comp hH 𝒜 F hρ hL c K hK ι] at e
  obtain ⟨e'⟩ := L.nonempty_toCrystals_iso (R := R) α hN
  have h₁ := Functor.congr_obj (crystalPullback_comp Φ (ι.comp (loopsOf hH 𝒜 F hρ hL c K hK))) M
  have h₂ := Functor.congr_obj (crystalPullback_comp Φ (cl.window σ N))
    ((L.crystal N).obj ⟨_, LevelFunctors.mem hN⟩)
  have i := eqToIso h₁ ≪≫ (crystalPullback Φ).mapIso e' ≪≫ eqToIso h₂.symm
  exact ⟨e.app M ≪≫ i⟩

end SatakeTheory

end
