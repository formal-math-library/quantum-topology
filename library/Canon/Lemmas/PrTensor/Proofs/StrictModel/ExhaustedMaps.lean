import Canon.HigherCat.DwyerKan.Witnesses.LevelwiseEquivalence
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Cells.Labelling
import Canon.Lemmas.TensorCat.TC.Witnesses.Recognition

/-!
# Maps between spaces exhausted by labelled cells

Labelled cells exhaust a space when their images under a levelwise weak equivalence do, and whether
their images under a map exhaust a fibrant space depends on the homotopy class of the map alone.  A
map of complete fold Segal spaces is a levelwise weak equivalence when cells exhaust its source and
their images its target.

## Main results

* `ComparisonTheorems.TCPresentation.Cells.IsExhaustive.of_isLevelwiseWeakEquivalence`
* `ComparisonTheorems.TCPresentation.Cells.IsExhaustive.of_π₀_mk_eq`
* `ComparisonTheorems.TCPresentation.Cells.IsExhaustive.isLevelwiseWeakEquivalence`
-/

universe u a

noncomputable section

open CategoryTheory Canon Canon.MultiSimplicialSpace

namespace ComparisonTheorems.TCPresentation.Cells.IsExhaustive

/-- An object that a weak equivalence of Kan complexes takes to a contractible component is in
one. -/
theorem isWeakEquivalence_component_of_app {S T : SSet.{a}} [SSet.KanComplex S] [SSet.KanComplex T]
    {Φ : S ⟶ T} (hΦ : Canon.IsWeakEquivalence Φ) (x : S.obj (.op (.mk 0)))
    (h : Canon.IsWeakEquivalence
      (Limits.terminal.from (componentsSubcomplex T {SSet.π₀.mk (Φ.app _ x)} : SSet))) :
    Canon.IsWeakEquivalence
      (Limits.terminal.from (componentsSubcomplex S {SSet.π₀.mk x} : SSet)) := by
  have hs : SSet.mapπ₀ Φ (SSet.π₀.mk x) = SSet.π₀.mk (Φ.app _ x) := SSet.mapπ₀_mk Φ x
  let a : (componentsSubcomplex S {SSet.π₀.mk x} : SSet) ⟶
      (componentsSubcomplex T {SSet.π₀.mk (Φ.app _ x)} : SSet) :=
    componentsLift _ ((componentsSubcomplex S {SSet.π₀.mk x}).ι ≫ Φ) fun y ↦
      ((SSet.mapπ₀_mk Φ _).symm.trans ((congrArg (SSet.mapπ₀ Φ)
        (π₀_mk_mem_of_componentsSubcomplex {SSet.π₀.mk x} y)).trans hs) :)
  have ha : Canon.IsWeakEquivalence a := isWeakEquivalence_componentsLift hΦ
    (S := {SSet.π₀.mk x}) (T := {SSet.π₀.mk (Φ.app _ x)})
    (fun c ↦ ⟨fun hc ↦ (congrArg (SSet.mapπ₀ Φ) hc).trans hs,
      fun hc ↦ hΦ.bijective_mapπ₀.1 (hc.trans hs.symm)⟩) (componentsLift_ι _ _ _)
  rw [← Limits.terminal.comp_from a]
  exact ha.comp h

/-- Cells exhaust an injectively fibrant space when their images under a levelwise weak equivalence
exhaust an injectively fibrant one. -/
theorem of_isLevelwiseWeakEquivalence : ∀ {n : ℕ} {I : CellLabels.{u} n}
    {X Y : MultiSimplicialSpace.{a} n} {φ : X ⟶ Y} (_ : IsInjectivelyFibrant X)
    (_ : IsInjectivelyFibrant Y) (_ : IsLevelwiseWeakEquivalence φ) {c : Cells I X}
    (_ : (c.map (ofHom φ)).IsExhaustive), c.IsExhaustive
  | _, .last _, _, _, φ, hX, hY, hφ, c, hc => by
    refine ⟨⟨fun i j h ↦ hc.1.1 (π₀_mk_map φ h), fun z ↦ ?_⟩, fun i ↦ ?_⟩
    · obtain ⟨z, rfl⟩ := z.mk_surjective
      obtain ⟨i, hi⟩ := hc.1.2 (SSet.π₀.mk (Object.map φ z))
      exact ⟨i, (π₀_mk_map_iff hφ).1 hi⟩
    · have := hX.kanComplex_obj (.op (MultiSimplex.zero 0))
      have := hY.kanComplex_obj (.op (MultiSimplex.zero 0))
      exact isWeakEquivalence_component_of_app (hφ _) _ (hc.2 i)
  | _, .cons _ _, _, _, φ, hX, hY, hφ, c, hc => by
    refine ⟨fun z ↦ ?_, fun i j ↦ of_isLevelwiseWeakEquivalence (isInjectivelyFibrant_hom _ _ hX)
      (isInjectivelyFibrant_hom _ _ hY) (isLevelwiseWeakEquivalence_mapHom_of_fibrant hφ
        hX.kanComplex_obj (fun k ↦ fibration_source_target hX k.unop) hY _ _) (hc.2 i j)⟩
    obtain ⟨z, rfl⟩ := z.mk_surjective
    obtain ⟨i, hi⟩ := hc.1 (SSet.π₀.mk (Object.map φ z))
    exact ⟨i, (π₀_mk_map_iff hφ).1 hi⟩

/-- The images of cells under the levels of homotopic maps into an injectively fibrant diagram both
exhaust its level or neither does. -/
theorem of_π₀_mk_eq {n m : ℕ} {I : CellLabels.{u} n} {W Z : GammaSpace.{a} n}
    (hZ : IsInjectivelyFibrant Z) {f g : W ⟶ Z}
    (h : SSet.π₀.mk (mapSpace.ofHom f) = SSet.π₀.mk (mapSpace.ofHom g)) {c : Cells I (W.level m)}
    (hc : (c.map (ofHom ((Functor.curry.map f).app (SegalGamma.mk m)))).IsExhaustive) :
    (c.map (ofHom ((Functor.curry.map g).app (SegalGamma.mk m)))).IsExhaustive := by
  obtain ⟨q, rfl, rfl⟩ := pathDiagram.exists_eval_eq_of_π₀_eq hZ h
  let L {X Y : GammaSpace.{a} n} (φ : X ⟶ Y) := (Functor.curry.map φ).app (SegalGamma.mk m)
  have hP := (pathDiagram.isInjectivelyFibrant hZ).gammaLevel (SegalGamma.mk m)
  have hZ' := hZ.gammaLevel (SegalGamma.mk m)
  have he e : IsLevelwiseWeakEquivalence (L (pathDiagram.eval Z e)) := fun K ↦
    pathDiagram.isLevelwiseWeakEquivalence_eval hZ.kanComplex_obj e (SegalGamma.mk m, K)
  have e₀ := map_comp (ofHom (L q)) (ofHom (L (pathDiagram.eval Z 0))) c
  have e₁ := map_comp (ofHom (L q)) (ofHom (L (pathDiagram.eval Z 1))) c
  exact e₁ ▸ map_of_isLevelwiseWeakEquivalence hP.kanComplex_obj hZ' (he 1)
    (hasFibrantEnds hP _) (of_isLevelwiseWeakEquivalence hP hZ' (he 0) (e₀ ▸ hc))

open HigherCat HigherCat.Bridge HigherCat.NUpleSimplicialSpace

/-- The strict spaces of morphisms of an injectively fibrant complete fold Segal space are
complete. -/
theorem isCompleteNFoldSegal_hom {n : ℕ} {Z : MultiSimplicialSpace.{a} (n + 1)}
    (hZ : IsInjectivelyFibrant Z) (cZ : IsCompleteNFoldSegal Z) (x y : Z.Object) :
    IsCompleteNFoldSegal (Hom x y) :=
  (isCompleteNFoldSegal_iff_of_levelwise (homTo Z x y)
    (isInjectivelyFibrant_hom _ _ hZ).kanComplex_obj (kanComplex_homSpace_obj hZ.kanComplex_obj x y)
      (isWeakEquivalence_homTo hZ x y)).2 (isCompleteNFoldSegal_homSpace cZ x y)

/-- A map of injectively fibrant complete fold Segal spaces is a levelwise weak equivalence when
cells exhaust its source and their images its target. -/
theorem isLevelwiseWeakEquivalence : ∀ {n : ℕ} {I : CellLabels.{u} n}
    {X Y : MultiSimplicialSpace.{a} n} {φ : X ⟶ Y} (_ : IsInjectivelyFibrant X)
    (_ : IsInjectivelyFibrant Y) (_ : IsCompleteNFoldSegal X)
    (_ : IsCompleteNFoldSegal Y) {c : Cells I X} (_ : c.IsExhaustive)
    (_ : (c.map (ofHom φ)).IsExhaustive), IsLevelwiseWeakEquivalence φ
  | _, .last _, X, Y, φ, hX, hY, _, _, c, hc, hc' => fun K ↦ by
    obtain rfl : K = .op (MultiSimplex.zero 0) := congrArg Opposite.op (Subsingleton.elim K.unop _)
    have := hX.kanComplex_obj (.op (MultiSimplex.zero 0))
    have := hY.kanComplex_obj (.op (MultiSimplex.zero 0))
    refine (isWeakEquivalence_iff _).2 (TensorCat.isWeakEquivalence_of_isHomotopyDiscrete
      ⟨_, _, isWeakEquivalence_toComponents_of_components fun z ↦ ?_⟩
      ⟨_, _, isWeakEquivalence_toComponents_of_components fun z ↦ ?_⟩ ?_)
    · obtain ⟨i, rfl⟩ := hc.1.2 z
      exact hc.2 i
    · obtain ⟨i, rfl⟩ := hc'.1.2 z
      exact hc'.2 i
    · refine (Function.Bijective.of_comp_iff _ hc.1).1 ?_
      exact hc'.1
  | _, .cons _ _, X, Y, φ, hX, hY, cX, cY, c, hc, hc' => fun K ↦ by
    obtain ⟨f, d⟩ := c
    refine (isWeakEquivalence_iff _).2 ((TensorCat.isDwyerKanEquivalence_of_labels cX cY (l := f)
      (fun _ ↦ rfl) (fun x ↦ ?_) (fun y ↦ ?_) fun i j ↦
        isDwyerKanEquivalence_of_forall_isWeakEquivalence (homSpaceMap φ (f i) (f j))
          (kanComplex_homSpace_obj hX.kanComplex_obj _ _)
          (kanComplex_homSpace_obj hY.kanComplex_obj _ _) fun K ↦
            .of_comp_left (isWeakEquivalence_homTo hX (f i) (f j) K) ?_
      ).isWeakEquivalence_app_of_isCompleteNFoldSegal cX cY K)
    · obtain ⟨i, hi⟩ := hc.1 (SSet.π₀.mk x)
      exact ⟨i, (isEquivalentObj_iff_of_isCompleteNFoldSegal cX _ _).2 hi⟩
    · obtain ⟨i, hi⟩ := hc'.1 (SSet.π₀.mk y)
      exact ⟨i, (isEquivalentObj_iff_of_isCompleteNFoldSegal cY _ _).2 hi⟩
    · have h := isLevelwiseWeakEquivalence (φ := mapHom φ (f i) (f j))
        (isInjectivelyFibrant_hom _ _ hX) (isInjectivelyFibrant_hom _ _ hY)
        (isCompleteNFoldSegal_hom hX cX _ _) (isCompleteNFoldSegal_hom hY cY _ _) (hc.2 i j)
        (hc'.2 i j)
      exact (congrArg (fun t ↦ HigherCat.IsWeakEquivalence (NatTrans.app t K))
        (mapHom_comp_homTo φ (f i) (f j))).mp
          (((isWeakEquivalence_iff _).1 (h K)).comp (isWeakEquivalence_homTo hY _ _ K))

end ComparisonTheorems.TCPresentation.Cells.IsExhaustive
