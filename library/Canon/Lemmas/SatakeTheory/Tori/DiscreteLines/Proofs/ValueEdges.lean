import Canon.Bridge.Proofs.DerivedGeometry.IndProper.LineScalars
import Canon.Lemmas.DerivedGeometry.ProperPushforward.Proofs.ValueAlongEdge
import Canon.Lemmas.SatakeTheory.Tori.DiscreteLines.Proofs.DeterminedAt
import Canon.Lemmas.SatakeTheory.Tori.DiscreteLines.Proofs.ModuleMaps

/-!
# Values of morphisms of sheaves along edges of points

Morphisms of sheaves with the same value at a point have the same value at the ends of the edges out
of it.  Conversely morphisms from a connective sheaf to the structure sheaf have the same value at a
point as soon as they do at the ends of edges which are jointly injective on functions.

## Main results

* `SatakeTheory.Tori.valueFunctor_map_eq_of_edge`;
* `SatakeTheory.Tori.valueFunctor_map_eq_of_edges`.
-/

universe u

open CategoryTheory Opposite Simplicial SSet InfinityCat DerivedGeometry DerivedGeometry.Prestack
open CommDGAlgCat LanglandsSpectral

noncomputable section

namespace SatakeTheory.Tori

/-- Isomorphic functors identify the same morphisms. -/
theorem map_eq_iff_of_iso {C D E : Type*} [Category* C] [Category* D] [Category* E] {W : C ⥤ E}
    {V : C ⥤ D} {G : D ⥤ E} (i : W ≅ V ⋙ G) {M N : C} (f g : M ⟶ N) :
    W.map f = W.map g ↔ G.map (V.map f) = G.map (V.map g) := by
  rw [← cancel_mono (i.hom.app N), i.hom.naturality, i.hom.naturality, cancel_epi]
  rfl

variable {k : Type u} [Field k] [CharZero k] {Z : Prestack k}
  {R : {R : CommDGAlgCat.{u} k // IsSemifree R}} {a : (dgPoints Z : SSet.{u + 1}) _⦋0⦌}
  (ha : (dgPoints.algebra Z).app _ a = algebraVertex R)

/-- Along an edge of points values are base changes. -/
theorem nonempty_valueFunctor_iso_of_edge {S : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    {b : (dgPoints Z : SSet.{u + 1}) _⦋0⦌} (hb : (dgPoints.algebra Z).app _ b = algebraVertex S)
    {φ : R.1 ⟶ S.1} (e : SSet.Edge a b)
    (he : (dgPoints.algebra Z).app _ e.edge = (algebraEdge φ).edge) :
    Nonempty (valueFunctor hb ≅
      valueFunctor ha ⋙ (hoFunctor.map (moduleCategoryBaseChange φ)).toFunctor) := by
  have := quasicategory_moduleCategory S
  have := (isStableCategory_qcoh Z).quasicategory
  obtain ⟨i⟩ := (areNaturallyEquivalent_pointValue φ ha hb e he).nonempty_iso_hoFunctor
  exact ⟨i ≪≫ eqToIso (congrArg Cat.Hom.toFunctor
    (hoFunctor.map_comp (pointValue ha) (moduleCategoryBaseChange φ)))⟩

/-- **Equality of values passes along edges.** -/
theorem valueFunctor_map_eq_of_edge {S : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    {b : (dgPoints Z : SSet.{u + 1}) _⦋0⦌} (hb : (dgPoints.algebra Z).app _ b = algebraVertex S)
    {φ : R.1 ⟶ S.1} (e : SSet.Edge a b)
    (he : (dgPoints.algebra Z).app _ e.edge = (algebraEdge φ).edge) {M N : qcohHo.obj (op Z)}
    {f g : M ⟶ N} (h : (valueFunctor ha).map f = (valueFunctor ha).map g) :
    (valueFunctor hb).map f = (valueFunctor hb).map g := by
  obtain ⟨i⟩ := nonempty_valueFunctor_iso_of_edge ha hb e he
  exact (map_eq_iff_of_iso i f g).2 (congrArg _ h)

/-- **Values of morphisms to the structure sheaf** agree as soon as they do at the ends of edges
which are jointly injective on functions. -/
theorem valueFunctor_map_eq_of_edges {I : Type*}
    {S : I → {R : CommDGAlgCat.{u} k // IsSemifree R}}
    {b : I → (dgPoints Z : SSet.{u + 1}) _⦋0⦌}
    (hb : ∀ i, (dgPoints.algebra Z).app _ (b i) = algebraVertex (S i))
    (φ : ∀ i, R.1 ⟶ (S i).1) (e : ∀ i, SSet.Edge a (b i))
    (he : ∀ i, (dgPoints.algebra Z).app _ (e i).edge = (algebraEdge (φ i)).edge)
    (hφ : ∀ c d : R.1.zeroHomology, (∀ i, zeroHomologyMap (φ i) c = zeroHomologyMap (φ i) d) →
      c = d)
    (hR : ∀ n : ℤ, 0 < n → (SemifreeModule.unit R.1.obj).toDGModule.HomologyVanishes n)
    {N : qcohHo.obj (op Z)} (hN : connectiveHo Z N) {f g : N ⟶ unitSheaf Z}
    (h : ∀ i, (valueFunctor (hb i)).map f = (valueFunctor (hb i)).map g) :
    (valueFunctor ha).map f = (valueFunctor ha).map g := by
  have hv := (congrArg (fun T : SemifreeTuple k => ∀ c, ∀ n : ℤ, n < 0 →
    (T.obj c).toDGModule.HomologyVanishes n) (valueTuple_eq_pointValue ha N.as.as)).mp (hN a)
  refine moduleHom_ext_of_baseChange φ hφ hR (hv 0) (M := (valueFunctor ha).obj N) rfl
    (congrArg hoObj (pointValue_structureSheaf ha)) fun i => ?_
  obtain ⟨j⟩ := nonempty_valueFunctor_iso_of_edge ha (hb i) (e i) (he i)
  exact (map_eq_iff_of_iso j f g).1 (h i)

end SatakeTheory.Tori

end
