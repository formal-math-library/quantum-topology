import Canon.Lemmas.SatakeTheory.Existence.Disjoint.Proofs.SeparateLifts
import Canon.Lemmas.SatakeTheory.Existence.Values.Apart.Proofs.ApartGrassmannian
import Canon.Lemmas.SatakeTheory.Existence.Values.CoveredComposites

/-!
# Steps at disjoint labels cover the Grassmannian

Every chain with one step at disjoint labels is, smooth locally, a chain with a step for each label.
So the joins of steps with a frame cover the Grassmannian at disjoint labels.

## Main results

* `SatakeTheory.OneLabel.HoldsSmoothLocally.coversLocus_univ`: morphisms to whose images every point
  maps smooth locally.
* `SatakeTheory.CoversLocus.elementsTransport`: points with elements.
* `SatakeTheory.LocalHecke.coversLocus_apartJoin`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry InfinityCat ClassicalLanglands
  LanglandsStatement SSet LanglandsSpectral LanglandsTheory LanglandsTheory.Hecke
open DerivedGeometry.ClassicalPrestack (elementsPrestack)
open LanglandsTheory.BunPicard (ReachesPoints)
open SatakeTheory.OneLabel (HoldsSmoothLocally)

namespace SatakeTheory

section General

variable {k : Type u} [CommRing k] {P Q : ClassicalPrestack k}

/-- Points with a map from an image are images, up to a map that fixes the algebra. -/
theorem exists_hom_of_obj_hom {F : P.toBasedCategory ⥤ᵇ Q.toBasedCategory} {x : P.obj} {z : Q.obj}
    (l : F.obj x ⟶ z) : ∃ (x' : P.obj) (i : z ⟶ F.obj x') (e : Q.p.obj z = Q.p.obj (F.obj x')),
      Q.p.map i = eqToHom e := by
  obtain ⟨⟨C, _, p⟩, hl, hc⟩ := P
  obtain ⟨F, hF⟩ := F
  change C ⥤ Q.obj at F
  change F ⋙ Q.p = p at hF
  subst hF
  obtain ⟨x', μ, hμ⟩ := hl x (Q.p.map l)
  have e : Q.p.obj (F.obj x') = Q.p.obj z := IsHomLift.codomain_eq (F ⋙ Q.p) (Q.p.map l) μ
  obtain ⟨i, ⟨hi, -⟩, -⟩ := Q.existsUnique_factor l (F.map μ) (eqToHom e.symm)
    ((IsHomLift.fac' (F ⋙ Q.p) (Q.p.map l) μ).trans (Category.id_comp _)).symm
  exact ⟨x', i, e.symm, hi⟩

/-- **A morphism to whose images every point maps smooth locally** covers all points. -/
theorem OneLabel.HoldsSmoothLocally.coversLocus_univ {F : P.toBasedCategory ⥤ᵇ Q.toBasedCategory}
    (h : HoldsSmoothLocally fun z => ∃ x, Nonempty (F.obj x ⟶ z)) : CoversLocus F Set.univ where
  mem _ _ := trivial
  exists_smooth a _ _ p := by
    obtain ⟨z, m, ⟨x, ⟨l⟩⟩, hm, hp⟩ := h a p
    obtain ⟨x', i, e, hi⟩ := exists_hom_of_obj_hom l
    refine ⟨x', m ≫ i, ?_⟩
    have h' : Q.p.map (m ≫ i) = eqToHom rfl ≫ Q.p.map m ≫ eqToHom e :=
      (Q.p.map_comp m i).trans ((congrArg (Q.p.map m ≫ ·) hi).trans (Category.id_comp _).symm)
    exact h' ▸ smooth_eqToHom_comp rfl e hm hp

/-- A morphism that reaches all points covers them. -/
theorem coversLocus_of_reachesPoints {F : P.toBasedCategory ⥤ᵇ Q.toBasedCategory}
    (h : ReachesPoints F) : CoversLocus F Set.univ :=
  OneLabel.HoldsSmoothLocally.coversLocus_univ fun z p => by
    obtain ⟨x, φ, -⟩ := h z
    refine ⟨z, 𝟙 z, ⟨x, ⟨φ⟩⟩, ?_⟩
    rw [CategoryTheory.Functor.map_id]
    exact ⟨RingHom.Smooth.id _, p, rfl⟩

/-- **Points with elements are covered** when the points are and elements come from elements. -/
theorem CoversLocus.elementsTransport {T : P.toBasedCategory ⥤ᵇ Q.toBasedCategory}
    (hT : CoversLocus T Set.univ) {G : P.obj ⥤ Type u} {K : Q.obj ⥤ Type u}
    (θ : G ⟶ T.toFunctor ⋙ K) (hθ : ∀ a, Function.Surjective (θ.app a)) :
    CoversLocus (elementsTransport T θ) Set.univ where
  mem _ _ := trivial
  exists_smooth a _ ha p := by
    obtain ⟨b, m, hm⟩ := hT.exists_smooth a.1 trivial ha p
    obtain ⟨s, hs⟩ := hθ b (K.map m a.2)
    exact ⟨⟨b, s⟩, CategoryOfElements.homMk _ _ m hs.symm, hm⟩

end General

namespace LocalHecke

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  (hH : HopfAlgebra.IsReductive k H) (n : ℕ)

omit [IsAlgClosed k] [CharZero k] [ConnectedSpace (PrimeSpectrum H)] in
/-- **Parts with all labels cover the chains with a frame** when they cover the chains. -/
theorem coversLocus_firstTransport {ρ σ : FactorisationOperation.{u + 1}} (hρ : IsParallel ρ)
    (hσ : IsParallel σ) {f : ρ ⟶ σ} (hf : Function.Surjective (FactorisationOperation.labelMap f))
    (h : CoversLocus (localTransport hL f) Set.univ) :
    CoversLocus (firstTransport hL hρ hσ f) Set.univ :=
  h.elementsTransport _ fun b => (bijective_firstFramesMap_of_surjective hL hρ hσ hf b).2

include hH in
theorem coversLocus_toOutputIdentity : CoversLocus (localTransport hL
    (toOutputIdentity (0 : Fin 1) (separateSteps.{u} n))) Set.univ :=
  OneLabel.HoldsSmoothLocally.coversLocus_univ (holdsSmoothLocally_toOutputPart hH hL
    (ρ := apartSteps.{u} n) rfl (eq_of_meets_apartSteps n))

theorem coversLocus_labelsGrassmannian : CoversLocus (labelsGrassmannian hL hH n) Set.univ :=
  coversLocus_of_reachesPoints (exists_labelsGrassmannian hL hH n).choose_spec.1.2

/-- **Joins of steps at disjoint labels** are smooth locally all points of the Grassmannian at
these labels. -/
theorem coversLocus_apartJoin : CoversLocus (apartJoin hL hH n) Set.univ :=
  (coversLocus_labelsGrassmannian hL hH n).comp (coversLocus_firstTransport hL _ _
    (fun i => ⟨i, labelMap_toOutputPart (apartSteps.{u} n) i⟩)
      (coversLocus_toOutputIdentity hL hH n))

end LocalHecke

end SatakeTheory

end
