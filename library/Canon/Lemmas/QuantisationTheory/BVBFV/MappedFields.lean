/-
States read on composite fields whose forms are mapped.
-/
import Canon.Lemmas.FieldTheory.BVBFV.VectorField
import Canon.Lemmas.QuantisationTheory.BVBFV.RegularState.Equivalence

/-!
# Composite fields with mapped forms

Linear maps between the forms on the parts of two closed manifolds, one for each representation and
degree, map composite fields.  A functional of the fields on the second manifold becomes one of the
fields on the first.  If the maps commute with the differential and regular functionals stay
regular, states become states.

## Main definitions

* `QuantisationTheory.BVBFV.mapFields`: the map of composite fields.

## Main results

* `QuantisationTheory.BVBFV.comap_mapFields`: the functional on a list of fields.
* `QuantisationTheory.BVBFV.comap_mapFields_mem_stateSpace`: **states become states**.

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff
open _root_.BVBFV FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

attribute [local instance] emptyChartedSpace emptyIsManifold

variable {n : ℕ} {M M' : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [TopologicalSpace M'] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M']
  [IsManifold (𝓡 n) ∞ M'] {ι : Type} {a : Set M} {a' : Set M'}
  (p : ∀ (b : Bool) (q : ℕ), sideForms n M (bif b then a else aᶜ) q →ₗ[ℝ]
    sideForms n M' (bif b then a' else a'ᶜ) q)

/-- Composite fields with their forms mapped. -/
def mapFields : GradedMap (boundarySpace n M ι a) (boundarySpace n M' ι a') 0 where
  components
    | Sum.inl (_, _, r) => r.elim
    | Sum.inr (b, I, q) => [⟨Sum.inr (b, I, q), p b q⟩]
  degree_eq
    | Sum.inl (_, _, r), _, _ => r.elim
    | Sum.inr (b, I, q), c, hc => by
      obtain rfl := List.mem_singleton.1 hc
      exact (add_zero _).symm

/-- One composite field with its form mapped. -/
def mapField : (boundarySpace n M ι a).Point → (boundarySpace n M' ι a').Point
  | ⟨Sum.inl (_, _, r), _⟩ => r.elim
  | ⟨Sum.inr (b, I, q), α⟩ => ⟨Sum.inr (b, I, q), p b q α⟩

variable {R : Type} [CommRing R]

/-- **The functional of the mapped fields** on a list. -/
theorem comap_mapFields (F : List (boundarySpace n M' ι a').Point → R)
    (l : List (boundarySpace n M ι a).Point) :
    comap (mapFields p) F l = F (l.map (mapField p)) := by
  induction l generalizing F with
  | nil => simp
  | cons x l ih =>
    have hx : (mapFields p).apply x = [mapField p x] := by
      obtain ⟨⟨_, _, r⟩ | ⟨b, I, q⟩, α⟩ := x
      · exact r.elim
      · rfl
    simp [comap_cons, hx, ih, insertion]

/-- Mapping the forms keeps the degree of a list. -/
theorem listDegree_map_mapField (l : List (boundarySpace n M ι a).Point) :
    (boundarySpace n M' ι a').listDegree (l.map (mapField p)) =
      (boundarySpace n M ι a).listDegree l :=
  listDegree_map _ (fun x => by
    obtain ⟨⟨_, _, r⟩ | ⟨b, I, q⟩, α⟩ := x
    · exact r.elim
    · rfl) l

variable (hp : ∀ (b : Bool) (r : ℤ) (q : ℕ) (α : sideForms n M (bif b then a else aᶜ) q),
  signedDerivative (bif b then a' else a'ᶜ) r q (p b q α) =
    p b (q + 1) (signedDerivative (bif b then a else aᶜ) r q α))

include hp in
/-- **The derivation of the fields commutes with maps of forms that commute with the
differential.** -/
theorem fieldDerivation_comap_mapFields (F : List (boundarySpace n M' ι a').Point → R)
    (l : List (boundarySpace n M ι a).Point) :
    fieldDerivation (comap (mapFields p) F) l = fieldDerivation F (l.map (mapField p)) := by
  suffices h : ∀ pre l, fieldDerivationAux (comap (mapFields p) F) pre l =
      fieldDerivationAux F (pre.map (mapField p)) (l.map (mapField p)) from h [] l
  intro pre l
  induction l generalizing pre with
  | nil => rfl
  | cons x l ih =>
    have hd : fieldDifferential (mapField p x) = (fieldDifferential x).map (mapField p) := by
      obtain ⟨⟨_, _, r⟩ | ⟨b, I, q⟩, α⟩ := x
      · exact r.elim
      · exact congrArg (fun z => [(⟨Sum.inr (b, I, q + 1), z⟩ : (boundarySpace n M' ι a').Point)])
          (hp b _ q α)
    simp only [fieldDerivationAux, List.map_cons, listDegree_map_mapField, ih, List.map_append,
      List.map_nil, comap_mapFields, hd, List.map_map]
    rfl

/-- The mapped fields in a list of variables. -/
theorem map_mapField_variableList {k : ℕ} (c : Fin k → WordKind ι) (q : Fin k → ℕ)
    (β : ∀ i, KindForms n M a ((c i).inDegree (q i))) :
    (variableList [] (fun i => (c i).inDegree (q i)) β :
      List (boundarySpace n M ι a).Point).map (mapField p) =
      variableList [] (fun i => (c i).inDegree (q i)) fun i => p (c i).1 (q i) (β i) := by
  simp only [variableList, List.map_nil, List.nil_append, List.map_ofFn]
  rfl

variable [T2Space M] [CompactSpace M] [T2Space M'] [CompactSpace M']
  {oM : Manifold.Orientation (𝓡 n) M} {oM' : Manifold.Orientation (𝓡 n) M'}

include hp in
/-- **A state read on mapped fields is a state**, if the maps of forms commute with the
differential and keep functionals with logarithmic corners. -/
theorem comap_mapFields_mem_stateSpace (ha : IsClopen a) (ha' : IsClopen a')
    (hlog : ∀ (k : ℕ) (c : Fin k → WordKind ι) (Φ : FieldFunction n M' a' c), IsLogSum oM' c Φ →
      IsLogSum oM c fun q β => Φ q fun i => p (c i).1 (q i) (β i))
    {F : List (boundarySpace n M' ι a').Point → LaurentSeries ℂ}
    (hF : F ∈ stateSpace ι a' Empty Empty.elim oM') :
    comap (mapFields p) F ∈ stateSpace ι a Empty Empty.elim oM := by
  refine ⟨comap_mem _ hF.1, fun pre post b u v i j q α => ?_,
    (isRegularState_iff ha).2 fun r k c => ?_⟩
  · simp only [comap_mapFields, List.map_append, List.map_cons]
    exact hF.2.1 _ _ b u v i j q (p b q α)
  · rcases r with _ | ⟨x, r⟩
    · obtain ⟨e₀, he⟩ := (isRegularState_iff ha').1 hF.2.2 [] k c
      have h1 : ∀ e, orderCoefficient (comap (mapFields p) F) [] c e = fun q β =>
          orderCoefficient F [] c e q fun i => p (c i).1 (q i) (β i) := fun e => by
        funext q β
        rw [orderCoefficient, comap_mapFields, map_mapField_variableList]
        rfl
      have h2 : ∀ e, orderCoefficient (fieldDerivation (comap (mapFields p) F)) [] c e =
          fun q β => orderCoefficient (fieldDerivation F) [] c e q
            fun i => p (c i).1 (q i) (β i) := fun e => by
        funext q β
        rw [orderCoefficient, fieldDerivation_comap_mapFields p hp F, map_mapField_variableList]
        rfl
      refine ⟨e₀, fun e => ⟨fun hlt q β => ?_, ?_, ?_⟩⟩
      · rw [h1, h2]
        exact (he e).1 hlt q _
      · rw [h1]
        exact hlog k c _ (he e).2.1
      · rw [h2]
        exact hlog k c _ (he e).2.2
    · exact x.1.2.2.elim

end QuantisationTheory.BVBFV

end
