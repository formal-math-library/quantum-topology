import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.LabelledCovers

/-!
# Chains of two families of pairs of bundles

Take two families of pairs of bundles that agree on a part of the curve, with points off the part.
An isomorphism of the families that keeps the points gives one of their chains. The chains of a
family along a map of the parameters are chains for the points along this map.

## Main definitions and results

* `SatakeTheory.MainEquivalence.PairLabels.comparison`: the map of chains.
* `SatakeTheory.MainEquivalence.PairLabels.comp`: the points along a map of the parameters.
* `SatakeTheory.MainEquivalence.exists_labels_of_comp`: points over an extension of the base.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open ClassicalLanglands LanglandsStatement MainEquivalence LanglandsSpectral
open DerivedGeometry (ClassicalPrestack)
open DerivedGeometry.ClassicalPrestack
open SatakeTheory.HeckeKernel SatakeTheory.ModuleFibre LanglandsTheory.Hecke

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom]
  {H : Type u} [CommRing H] [HopfAlgebra k H] {L : StackLine (bunStack X (hopfGroup k H))}
  {S R A : CommAlgCat.{u} k} {U U' : Over (Spec (CommRingCat.of k))}
  {p : U ⟶ (algSpec (.of k)).obj (op S)} {v : U ⟶ X} {ι : Type u} [Fintype ι]
  {ρ : ModuleOperation.{u + 1}} {l : ι → Fin ρ.tgt.size} {D E : ClassicalPrestack k}
  {β : D.toBasedCategory ⥤ᵇ (rootedPairsOff L p v).toBasedCategory}

namespace PairLabels

section Comparison

variable {β' : D.toBasedCategory ⥤ᵇ (rootedPairsOff L p v).toBasedCategory} (z : PairLabels β l)
  (z' : PairLabels β' l) (h : IsStep l) [Mono (lift v p)] (θ : β ⟶ β')
  (hθ : ∀ a j, z'.point a j =
    testHom (BunPoint.Hom.map (θ.app a).fst.point.fst) ≫ z.point a j)

include hθ in
theorem exists_comparison (a : D.obj) :
    ∃ m, IsFittedHom (z.fitted h a) (z'.fitted h a) (𝟙 ρ) (θ.app a) m :=
  exists_isFittedHom _ _ (.id l) (hθ a) (z.off a)

/-- **Chains of isomorphic pairs with the same points** are isomorphic. -/
def comparison : z.chains h ⟶ z'.chains h where
  app a := ⟨(exists_comparison z z' h θ hθ a).choose, IsHomLift.of_fac' _ _ _
    (z.fitted h _).chain.2 (z'.fitted h _).chain.2
      ((exists_comparison z z' h θ hθ a).choose_spec.operation.trans (by simp))⟩
  naturality a b f := Subtype.ext <| by
    have e₁ := (z.isFittedHom_map h f).comp (exists_comparison z z' h θ hθ b).choose_spec (.id l)
      (.id l)
    have e₂ := (exists_comparison z z' h θ hθ a).choose_spec.comp (z'.isFittedHom_map h f) (.id l)
      (.id l)
    rw [show β.map f ≫ θ.app b = θ.app a ≫ β'.map f from θ.naturality f, Category.comp_id] at e₁
    rw [Category.comp_id] at e₂
    exact e₁.unique e₂ (.id l)
  isHomLift' a := by
    have e := (exists_comparison z z' h θ hθ a).choose_spec.map_eq (.id l)
    have := θ.isHomLift' a
    refine IsHomLift.of_fac' _ _ _ ((z.chains h).w_obj a) ((z'.chains h).w_obj a) ?_
    have e' := IsHomLift.fac' (rootedPairsOff L p v).p (𝟙 (D.p.obj a)) (θ.app a)
    exact eq_conj_of_eq_conj e e'

end Comparison

/-- Points of a family of pairs along a map of families. -/
def comp (z : PairLabels β l) (x : E.toBasedCategory ⥤ᵇ D.toBasedCategory) :
    PairLabels (x.comp β) l where
  point a := z.point (x.obj a)
  point_map f := z.point_map (x.map f)
  off a := z.off (x.obj a)

end PairLabels

omit [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] in
/-- The algebra of a pair over that of the points, along a map of families. -/
theorem labelBase_obj {Φ : D.toBasedCategory ⥤ᵇ (affineBase A).toBasedCategory}
    {x : E.toBasedCategory ⥤ᵇ D.toBasedCategory}
    {t : E.toBasedCategory ⥤ᵇ (affineBase R).toBasedCategory}
    {g : (affineBase R).toBasedCategory ⥤ᵇ (affineBase A).toBasedCategory} (h : x.comp Φ = t.comp g)
    (y : E.obj) : labelBase β Φ (x.obj y) = affineMap g ≫ labelBase (x.comp β) t y := by
  have h₁ := fromBase_comp x Φ y
  rw [h, fromBase_comp_affine] at h₁
  rw [labelBase, labelBase, ← Category.assoc, h₁]
  simp

variable [Mono (lift v p)] {Φ : D.toBasedCategory ⥤ᵇ (affineBase A).toBasedCategory}
  {φ : (affineBase A).toBasedCategory ⥤ᵇ (affineBase S).toBasedCategory}
  (hΦ : Φ.comp φ = β.comp (pairsToBase L))
  {z : Fin ρ.tgt.size → ((algSpec (.of k)).obj (op A) ⟶ X)}
  {p' : U' ⟶ (algSpec (.of k)).obj (op A)} {q : U' ⟶ U}
  (hq : IsPullback q p' p ((algSpec (.of k)).map (affineMap φ).op))
  (d : graphsComplement (fun i => z (l i)) ⟶ U')
  (hd : d ≫ lift (q ≫ v) p' = graphsComplementι fun i => z (l i))
  {x : E.toBasedCategory ⥤ᵇ D.toBasedCategory}
  {t : E.toBasedCategory ⥤ᵇ (affineBase R).toBasedCategory}
  {g : (affineBase R).toBasedCategory ⥤ᵇ (affineBase A).toBasedCategory} (h : x.comp Φ = t.comp g)
  {β' : E.toBasedCategory ⥤ᵇ (rootedPairsOff L p v).toBasedCategory} (h' : x.comp β = β')
  {z' : Fin ρ.tgt.size → ((algSpec (.of k)).obj (op R) ⟶ X)}
  (hz : ∀ j, testHom (affineMap g) ≫ z j = z' j) (hl : IsStep l)

include h h' hz in
/-- **Points over an extension of the base**, along a map of families. -/
theorem exists_labels_of_comp : ∃ w : PairLabels β' l,
    (∀ y j, w.point y j = testHom (labelBase β' t y) ≫ z' j) ∧
      w.chains hl = x.comp ((extensionLabels hΦ hq d hd).chains hl) := by
  subst h'
  refine ⟨(extensionLabels hΦ hq d hd).comp x, fun y j => ?_, rfl⟩
  refine (congrArg (fun m => testHom m ≫ z j) (labelBase_obj h y)).trans ?_
  rw [PuncturedDiscData.testHom_comp, Category.assoc, hz]

end SatakeTheory.MainEquivalence

end
