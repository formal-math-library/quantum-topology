import Canon.Other.Proofs.Lemmas.HigherCategory.Fibration.InjectiveReplacement
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.Collapse
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.Completion.Existence
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.Invariance
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalGamma.UnitTranslation

/-!
# Completions are surjective on components

A completion is surjective on the components of every level as soon as maps of injectively
fibrant `n`-fold Segal spaces into complete ones extend, up to homotopy, to maps between complete
spaces along a comparison which is surjective on components on the source and injective on them on
the target. Universality then gives a map from the completion into the new source, and the
comparison on the target identifies the components it reaches.
-/

open CategoryTheory Simplicial Opposite

universe u

namespace Canon.MultiSimplicialSpace

variable {n : ℕ}

/-- A completion which is carried, up to homotopy, to a map between complete spaces by maps
surjective on the components of the source and injective on those of the target is surjective on
components. -/
theorem IsCompletion.surjective_π₀_of_comparison {X A Y B : MultiSimplicialSpace.{u} n}
    {η : X ⟶ A} (hη : IsCompletion η) (hY : Y.IsCompleteNFoldSegalSpace)
    (hY' : IsInjectivelyFibrant Y) (hB : B.IsCompleteNFoldSegalSpace)
    (hB' : IsInjectivelyFibrant B) {u : X ⟶ Y} {e : A ⟶ B} {g : Y ⟶ B}
    (sq : SSet.π₀.mk (mapSpace.ofHom (η ≫ e)) = SSet.π₀.mk (mapSpace.ofHom (u ≫ g)))
    (v : MultiSimplex n) (hu : Function.Surjective (SSet.mapπ₀ (u.app (op v))))
    (he : Function.Injective (SSet.mapπ₀ (e.app (op v)))) :
    Function.Surjective (SSet.mapπ₀ (η.app (op v))) := by
  -- the map given by universality
  obtain ⟨c, hc⟩ := (hη.universal Y hY hY').bijective_mapπ₀.2 (SSet.π₀.mk (mapSpace.ofHom u))
  obtain ⟨φ, rfl⟩ := c.mk_surjective
  obtain ⟨r, rfl⟩ := mapSpace.ofHom_surjective φ
  rw [SSet.mapπ₀_mk, mapSpace.precomp_ofHom] at hc
  -- it lifts the comparison of the target
  have hr : SSet.π₀.mk (mapSpace.ofHom (r ≫ g)) = SSet.π₀.mk (mapSpace.ofHom e) :=
    (hη.universal B hB hB').bijective_mapπ₀.1 (by
      rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, mapSpace.precomp_ofHom, mapSpace.precomp_ofHom,
        ← Category.assoc]
      exact (mapSpace.π₀_mk_ofHom_comp_right hc g).trans sq.symm)
  have hpt := fun {W Z : MultiSimplicialSpace.{u} n} {f f' : W ⟶ Z} (hZ : IsInjectivelyFibrant Z)
      (h : SSet.π₀.mk (mapSpace.ofHom f) = SSet.π₀.mk (mapSpace.ofHom f'))
      (z : (W.obj (op v)) _⦋0⦌) ↦
    (mapSpace.isHomotopic_app_of_π₀_eq hZ h (op v)).π₀_mk_eq z
  intro a
  obtain ⟨a, rfl⟩ := a.mk_surjective
  obtain ⟨x, hx⟩ := hu (SSet.mapπ₀ (r.app (op v)) (SSet.π₀.mk a))
  obtain ⟨x, rfl⟩ := x.mk_surjective
  refine ⟨SSet.π₀.mk x, he ?_⟩
  have hxg := congrArg (SSet.mapπ₀ (g.app (op v))) hx
  simp only [SSet.mapπ₀_mk] at hxg ⊢
  exact (hpt hB' sq x).trans (hxg.trans (hpt hB' hr a))

/-- If every map of injectively fibrant `n`-fold Segal spaces into a complete one extends, up to
homotopy, to a map of complete spaces along maps surjective on components at the source and
injective on them at the target, every completion is surjective on components. -/
theorem IsCompletion.surjective_π₀_of_extension
    (H : ∀ {X A : MultiSimplicialSpace.{u} n} (f : X ⟶ A), X.IsNFoldSegalSpace →
      IsInjectivelyFibrant X → A.IsCompleteNFoldSegalSpace → IsInjectivelyFibrant A →
      ∃ (Y B : MultiSimplicialSpace.{u} n) (u : X ⟶ Y) (e : A ⟶ B) (g : Y ⟶ B),
        Y.IsCompleteNFoldSegalSpace ∧ IsInjectivelyFibrant Y ∧
        B.IsCompleteNFoldSegalSpace ∧ IsInjectivelyFibrant B ∧
        (∀ v, Function.Injective (SSet.mapπ₀ (e.app (op v)))) ∧
        (∀ v, Function.Surjective (SSet.mapπ₀ (u.app (op v)))) ∧
        SSet.π₀.mk (mapSpace.ofHom (f ≫ e)) = SSet.π₀.mk (mapSpace.ofHom (u ≫ g)))
    {X A : MultiSimplicialSpace.{u} n} {η : X ⟶ A} (hη : IsCompletion η) (v : MultiSimplex n) :
    Function.Surjective (SSet.mapπ₀ (η.app (op v))) := by
  let i := InjectiveReplacement.unit X
  let j := InjectiveReplacement.unit A
  have hi : IsLevelwiseWeakEquivalence i :=
    InjectiveReplacement.isLevelwiseWeakEquivalence_unit X
  have hj : IsLevelwiseWeakEquivalence j :=
    InjectiveReplacement.isLevelwiseWeakEquivalence_unit A
  have hX' : IsInjectivelyFibrant (InjectiveReplacement.obj X) :=
    InjectiveReplacement.isInjectivelyFibrant fun k ↦ hη.isNFold.isKan k
  have hA' : IsInjectivelyFibrant (InjectiveReplacement.obj A) :=
    InjectiveReplacement.isInjectivelyFibrant fun k ↦ hη.isComplete.isKan k
  obtain ⟨Y, B, u, e, g, hY, hY', hB, hB', he, hu, sq⟩ := H (InjectiveReplacement.map η)
    (hη.isNFold.of_levelwise hi hX'.kanComplex_obj) hX'
    (hη.isComplete.of_levelwise hj hA'.kanComplex_obj) hA'
  have hje : Function.Injective (SSet.mapπ₀ ((j ≫ e).app (op v))) := fun a b h ↦
    (hj (op v)).bijective_mapπ₀.1 (he v ((SSet.mapπ₀_comp_apply (j.app (op v)) (e.app (op v))
      a).symm.trans (h.trans (SSet.mapπ₀_comp_apply (j.app (op v)) (e.app (op v)) b))))
  refine hη.surjective_π₀_of_comparison hY hY' hB hB' (u := i ≫ u) (e := j ≫ e) (g := g) ?_ v ?_ hje
  · rw [← Category.assoc, ← InjectiveReplacement.unit_map, Category.assoc, Category.assoc]
    exact mapSpace.π₀_mk_ofHom_comp_left i sq
  · intro c
    obtain ⟨b, rfl⟩ := hu v c
    obtain ⟨a, rfl⟩ := (hi (op v)).bijective_mapπ₀.2 b
    exact ⟨a, SSet.mapπ₀_comp_apply (i.app (op v)) (u.app (op v)) a⟩

end Canon.MultiSimplicialSpace
