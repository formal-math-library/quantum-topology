import Canon.Bordism.Higher.CobordismHypothesisModels.Proofs.CoherentNerve.FibrantObjects
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Cells.Labelling

/-!
# Labelled cells that are joined by paths

Labelled cells exhaust an injectively fibrant multi-simplicial space as soon as their images under a
levelwise weak equivalence exhaust its target.  Hence, of two families of labelled cells that are
joined by paths, with paths of their ends as ends, either both exhaust the space or none.

## Main definitions and results

* `TensorCat.Criterion.paths X`: the space of paths in a multi-simplicial space.
* `TensorCat.Criterion.isExhaustive_map_pathEnd`: labelled cells that are joined by paths.
-/

universe a u

open CategoryTheory Limits Simplicial Opposite Canon Canon.MultiSimplicialSpace
  ComparisonTheorems.TCPresentation

noncomputable section

namespace TensorCat.Criterion

/-- A component that a weak equivalence of Kan complexes takes to a contractible one is
contractible. -/
theorem isWeakEquivalence_component_of_map {S T : SSet.{a}} [SSet.KanComplex S] [SSet.KanComplex T]
    {Φ : S ⟶ T} (hΦ : Canon.IsWeakEquivalence Φ) (x : S _⦋0⦌)
    (h : Canon.IsWeakEquivalence
      (terminal.from (componentsSubcomplex T {SSet.π₀.mk (Φ.app (op ⦋0⦌) x)} : SSet))) :
    Canon.IsWeakEquivalence (terminal.from (componentsSubcomplex S {SSet.π₀.mk x} : SSet)) := by
  have hs : SSet.mapπ₀ Φ (SSet.π₀.mk x) = SSet.π₀.mk (Φ.app (op ⦋0⦌) x) := SSet.mapπ₀_mk Φ x
  have ha := isWeakEquivalence_componentsLift hΦ (S := {SSet.π₀.mk x})
    (T := {SSet.π₀.mk (Φ.app (op ⦋0⦌) x)})
    (fun c ↦ ⟨fun hc ↦ (congrArg (SSet.mapπ₀ Φ) hc).trans hs,
      fun hc ↦ hΦ.bijective_mapπ₀.1 (hc.trans hs.symm)⟩) (componentsLift_ι _ _ 
        fun y ↦ ((SSet.mapπ₀_mk Φ _).symm.trans ((congrArg (SSet.mapπ₀ Φ)
        (π₀_mk_mem_of_componentsSubcomplex {SSet.π₀.mk x} y)).trans hs) :))
  have := ha.comp h
  rwa [terminal.comp_from] at this

/-- Labelled cells exhaust an injectively fibrant space if their images under a levelwise weak
equivalence to an injectively fibrant space exhaust this. -/
theorem isExhaustive_of_map {n : ℕ} {I : CellLabels.{u} n} {X Y : MultiSimplicialSpace.{a} n}
    {φ : X ⟶ Y} (hX : IsInjectivelyFibrant X) (hY : IsInjectivelyFibrant Y)
    (hφ : IsLevelwiseWeakEquivalence φ) {c : Cells I X} (hc : (c.map (ofHom φ)).IsExhaustive) :
    c.IsExhaustive := by
  induction I with
  | last O =>
    refine ⟨⟨fun i j h ↦ hc.1.1 ((π₀_mk_map_iff hφ).2 h), fun z ↦ ?_⟩, fun i ↦ ?_⟩
    · obtain ⟨x, rfl⟩ := z.mk_surjective
      obtain ⟨i, hi⟩ := hc.1.2 (SSet.π₀.mk (onObject (ofHom φ) x))
      exact ⟨i, (π₀_mk_map_iff hφ).1 hi⟩
    · have := hX.kanComplex_obj (.op (MultiSimplex.zero 0))
      have := hY.kanComplex_obj (.op (MultiSimplex.zero 0))
      exact isWeakEquivalence_component_of_map (hφ _) _ (hc.2 i)
  | cons O H ih =>
    refine ⟨fun z ↦ ?_, fun i j ↦ ih i j (isInjectivelyFibrant_hom _ _ hX)
      (isInjectivelyFibrant_hom _ _ hY) (isLevelwiseWeakEquivalence_mapHom hφ
        (fun k ↦ hX.kanComplex_obj k) (fun k ↦ hY.kanComplex_obj k)
        (fun k ↦ fibration_source_target hX k.unop) (fun k ↦ fibration_source_target hY k.unop)
        _ _) (hc.2 i j)⟩
    obtain ⟨x, rfl⟩ := z.mk_surjective
    obtain ⟨i, hi⟩ := hc.1 (SSet.π₀.mk (onObject (ofHom φ) x))
    exact ⟨i, (π₀_mk_map_iff hφ).1 hi⟩

variable {n : ℕ}

/-- The space of paths in a multi-simplicial space, level by level. -/
abbrev paths (X : MultiSimplicialSpace.{a} n) : MultiSimplicialSpace.{a} n :=
  X ⋙ ihom (Δ[1] : SSet.{a})

/-- An end of the paths in a multi-simplicial space. -/
def pathEnd (X : MultiSimplicialSpace.{a} n) (i : Fin 2) : paths X ⟶ X where
  app k := evalVertex (SSet.stdSimplex.obj₀Equiv.symm i) (X.obj k)
  naturality _ _ _ := ihom_map_evalVertex _ _

/-- The ends of paths are levelwise weak equivalences. -/
theorem isLevelwiseWeakEquivalence_pathEnd (X : MultiSimplicialSpace.{a} n) (i : Fin 2) :
    IsLevelwiseWeakEquivalence (pathEnd X i) := fun k ↦ by
  refine (IsWeakEquivalence.comp_iff_right ((HigherCat.Bridge.isWeakEquivalence_iff _).2
    (CobordismGeneral.Models.isWeakEquivalence_constantFamilyMaps (X.obj k) 1))).1 ?_
  exact (congrArg Canon.IsWeakEquivalence (constantFamilyMaps_evalVertex _ _)).mpr (.id _)

/-- Let labelled cells go, along levelwise weak equivalences of injectively fibrant spaces, to two
families of labelled cells.  If one of these exhausts its space, then so does the other. -/
theorem isExhaustive_map_of_map {I : CellLabels.{u} n} {P X Y : MultiSimplicialSpace.{a} n}
    {φ : P ⟶ X} {ψ : P ⟶ Y} (hP : IsInjectivelyFibrant P) (hX : IsInjectivelyFibrant X)
    (hY : IsInjectivelyFibrant Y) (hφ : IsLevelwiseWeakEquivalence φ)
    (hψ : IsLevelwiseWeakEquivalence ψ) {c : Cells I P} (h : (c.map (ofHom φ)).IsExhaustive) :
    (c.map (ofHom ψ)).IsExhaustive :=
  (isExhaustive_of_map hP hX hφ h).map_of_isLevelwiseWeakEquivalence (fun k ↦ hP.kanComplex_obj k)
    hY hψ (Cells.hasFibrantEnds hP c)

/-- **Labelled cells that are joined by paths.** Let `γ` and `γ'` be paths of objects of an
injectively fibrant space, from `x` to `y` and from `x'` to `y'`, and let labelled cells between `x`
and `x'` be joined to labelled cells between `y` and `y'` by paths over `γ` and `γ'`.  If the former
exhaust the cells between `x` and `x'`, then the latter exhaust those between `y` and `y'`. -/
theorem isExhaustive_map_pathEnd {X : MultiSimplicialSpace.{a} (n + 1)} (hX : IsInjectivelyFibrant X)
    {γ γ' : (paths X).Object} {I : CellLabels.{u} n} {c : Cells I (Hom γ γ')} {i : Fin 2}
    (h : (c.map (ofHom (mapHom (pathEnd X i) γ γ'))).IsExhaustive) (j : Fin 2) :
    (c.map (ofHom (mapHom (pathEnd X j) γ γ'))).IsExhaustive := by
  have hP := CobordismGeneral.Models.isInjectivelyFibrant_comp_ihom hX (Δ[1] : SSet.{a})
  have hw (i : Fin 2) : IsLevelwiseWeakEquivalence (mapHom (pathEnd X i) γ γ') :=
    isLevelwiseWeakEquivalence_mapHom (isLevelwiseWeakEquivalence_pathEnd X i)
      (fun k ↦ hP.kanComplex_obj k) (fun k ↦ hX.kanComplex_obj k)
      (fun k ↦ fibration_source_target hP k.unop) (fun k ↦ fibration_source_target hX k.unop) _ _
  exact isExhaustive_map_of_map (isInjectivelyFibrant_hom _ _ hP) (isInjectivelyFibrant_hom _ _ hX)
    (isInjectivelyFibrant_hom _ _ hX) (hw i) (hw j) h

end TensorCat.Criterion
