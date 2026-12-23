import Canon.Lemmas.LanglandsTheory.Tori.PointId
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.ClassLoops
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Proofs.LatticeFunctor

/-!
# Crystals on prestacks with loops at points with classes

Let the points of a prestack `T` have chains of loops, and those of a prestack `Q` over `T` classes
of loops, so that the chains become those of the classes after a change of the coordinate and of the
frames.  Then the crystals on `T` from a system of crystals on the lattice ambients are on the
points of level `N` of `Q` the pullbacks along their windows.

## Main results

* `SatakeTheory.OneLabel.nonempty_toCrystals_iso`
-/

noncomputable section

universe u v v' w x

open CategoryTheory AlgebraicGeometry HopfAlgebra LanglandsStatement LanglandsTheory DerivedGeometry
open DerivedGeometry.ClassicalPrestack (restrictPointsι)
open SatakeTheory.OpenWindow (NaturalClass)

namespace SatakeTheory.OneLabel

/-- Transformations of morphisms of based categories lie over isomorphisms. -/
theorem isIso_map_app {𝒮 : Type*} [Category* 𝒮] {𝒳 𝒴 : BasedCategory 𝒮} {F G : 𝒳 ⥤ᵇ 𝒴}
    (α : F ⟶ G) (a : 𝒳.obj) : IsIso (𝒴.p.map (α.toNatTrans.app a)) := by
  have := α.isHomLift' a
  rw [IsHomLift.fac' 𝒴.p (𝟙 (𝒳.p.obj a)) (α.toNatTrans.app a)]
  infer_instance

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  {ρ : MatrixRealisation k H} {N : ℕ}

/-- Maps of chains over injective maps of algebras keep levels. -/
theorem LoopChain.hasLevel_iff_of_injective {I : Type v} {P Q : LoopChain k H I} (f : P ⟶ Q)
    (hf : Function.Injective (Hom.change f).base.hom) {i j : I} :
    LoopChain.hasLevel ρ N i j Q ↔ LoopChain.hasLevel ρ N i j P := by
  rw [LoopChain.hasLevel, LoopChain.hasLevel, LoopChain.between_eq f, hasLevel_mul_loops_mul_iff]
  simp only [map_eq_zero_iff _ hf]
  rfl

/-- The part of a chain with two bundles, on chains of level `N`. -/
def LoopChain.restrictLevel {I : Type v} (i j : I) :
    (LoopChain.hasLevel (k := k) (H := H) ρ N i j).FullSubcategory ⥤
      (LoopChain.hasLevel (k := k) (H := H) ρ N (0 : Fin 2) 1).FullSubcategory :=
  ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ (LoopChain.restrict ![i, j]).toFunctor)
    fun P => P.property

variable [Algebra.FinitePresentation k H] {I : Type v} {T : ClassicalPrestack k}
  {ℓ : T.toBasedCategory ⥤ᵇ LoopChain.overAlgebras k H I} {i j : I} {Q : ClassicalPrestack k}
  {q : Q.toBasedCategory ⥤ᵇ T.toBasedCategory} {c : NaturalClass H Q}
  {h : ∀ a, ∃ g, loopTorsorClass k H (Q.p.obj a) g = c.cls a}
  (α : q.comp (ℓ.comp (LoopChain.restrict ![i, j])) ⟶ c.loops h)

include α

theorem ofLevel_of_class {a : Q.obj} (ha : c.level ρ N a) : ofLevel ℓ ρ N i j (q.obj a) := by
  have := isIso_map_app α a
  let P : LoopChain k H I := ℓ.obj (q.obj a)
  let P' : LoopChain k H (Fin 2) := ⟨P.base, P.loop ∘ ![i, j]⟩
  let f : P' ⟶ c.loopsAt h a := α.toNatTrans.app a
  have hf : Function.Injective (LoopChain.Hom.change f).base.hom :=
    (ConcreteCategory.bijective_of_isIso ((LoopChain.overAlgebras k H (Fin 2)).p.map
      (α.toNatTrans.app a))).1
  have e : LoopChain.hasLevel ρ N 0 1 P' := (LoopChain.hasLevel_iff_of_injective f hf).1
    ((c.hasLevel_loopsAt_iff h).2 ha)
  exact e

variable (ρ N) in
/-- The points of `T` of those of level `N` of `Q`. -/
def levelMap : (c.levelPart ρ N).toBasedCategory ⥤ᵇ (levelChains ℓ ρ N i j).toBasedCategory where
  toFunctor := ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ q.toFunctor)
    fun a => ofLevel_of_class α a.property
  w := congrArg (ObjectProperty.ι _ ⋙ ·) q.w

variable (ρ N) in
/-- The change to the chains of the classes. -/
def levelChange : (levelMap ρ N α).toFunctor ⋙ levelLoops ℓ ρ N i j ⋙ LoopChain.restrictLevel i j ⟶
    c.levelLoops h ρ N where
  app a := ObjectProperty.homMk (α.toNatTrans.app a.obj)
  naturality _ _ f := ObjectProperty.hom_ext _ (α.toNatTrans.naturality f.hom)

/-- **The windows of the points of `T`** are those of the classes up to jets. -/
theorem nonempty_levelWindow_hom {m : ℕ} (hm : 2 * N ≤ m) :
    Nonempty ((levelMap ρ N α).comp (levelWindow ℓ ρ i j hm) ⟶
      (c.window ρ N).comp (windowAtlas ρ hm)) := by
  let W : (c.levelPart ρ N).toBasedCategory ⥤ᵇ
      (ClassicalPrestack.quotient (jetsOnWindows ρ N hm)).toBasedCategory :=
    ⟨c.levelLoops h ρ N ⋙ LoopChain.toWindow ρ N 0 1 hm, rfl⟩
  have hW : W = (c.window ρ N).comp (windowAtlas ρ hm) := based_ext (c.levelLoops_toWindow h hm)
  rw [← hW]
  refine ⟨{ toNatTrans := CategoryTheory.Functor.whiskerRight (levelChange ρ N α)
              (LoopChain.toWindow ρ N 0 1 hm)
            isHomLift' := fun a => ?_ }⟩
  have hα := α.isHomLift' a.obj
  have h₁ := @IsHomLift.domain_eq _ _ _ _ _ _ _ _ _ _ _ hα
  have h₂ := @IsHomLift.codomain_eq _ _ _ _ _ _ _ _ _ _ _ hα
  have h₃ := @IsHomLift.fac' _ _ _ _ _ _ _ _ _ _ _ hα
  exact IsHomLift.of_fac' _ _ _ h₁ h₂ h₃

variable [CharZero k]

/-- **Crystals spread from a lattice ambient** are on the points with classes the pullbacks along
their windows. -/
theorem WindowFunctor.nonempty_iso {𝒞 : Type w} [Category* 𝒞] {m : ℕ} {hm : 2 * N ≤ m}
    {C : 𝒞 ⥤ Crystals (windowPoints ρ N)} (S : WindowFunctor ρ ℓ i j hm C) :
    Nonempty (S.functor ⋙
        crystalPullback ((restrictPointsι Q (c.level ρ N) c.level_of_hom).comp q) ≅
      C ⋙ crystalPullback (c.window ρ N)) := by
  obtain ⟨β⟩ := nonempty_levelWindow_hom (ρ := ρ) (N := N) α hm
  have := Prestack.quasicategory_qcoh (c.levelPart ρ N).deRham
  have := Prestack.quasicategory_qcoh
    (ClassicalPrestack.quotient (jetsOnWindows ρ N hm)).deRham
  exact S.nonempty_comp_iso
    (crystalPullback_comp (levelMap ρ N α) (restrictPointsι T (ofLevel ℓ ρ N i j) ofLevel_of_hom))
    (crystalPullback_comp (levelMap ρ N α) (levelWindow ℓ ρ i j hm))
    (crystalPullback_comp (c.window ρ N) (windowAtlas ρ hm))
    (areNaturallyEquivalent_underlyingPullback_deRhamMap β).nonempty_iso_hoFunctor

/-- **The crystals of stable systems** are on the points with classes of level `N` the pullbacks of
those of the members along their windows. -/
theorem LatticeCrystals.nonempty_toCrystals_iso {C : ℕ → Type w} [∀ n, Category.{x} (C n)]
    {F : ∀ n, C n ⥤ C (n + 1)} {P : ∀ n, ObjectProperty (C n)}
    {hP : ∀ n M, P n M → P (n + 1) ((F n).obj M)} (L : LatticeCrystals ρ hP) {R : Type v'}
    [CommRing R] [∀ n, Preadditive (C n)] [∀ n, Linear R (C n)] [∀ n, (F n).Additive]
    [∀ n, (F n).Linear R] {A : (eventually R F P).FullSubcategory}
    (hN : LevelFunctors.start A ≤ N) :
    Nonempty ((crystalPullback ((restrictPointsι Q (c.level ρ N) c.level_of_hom).comp q)).obj
        ((L.toCrystals ℓ i j R).obj A) ≅
      (crystalPullback (c.window ρ N)).obj ((L.crystal N).obj ⟨_, LevelFunctors.mem hN⟩)) := by
  exact nonempty_obj_iso ((L.spread ℓ i j N).nonempty_iso α)
    ((L.levelFunctors ℓ i j).compare A N hN)

end SatakeTheory.OneLabel

end
