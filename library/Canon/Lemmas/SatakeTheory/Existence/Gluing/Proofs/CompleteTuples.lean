import Canon.Lemmas.InfinityCat.LeftFibrationLocality
import Canon.Lemmas.SatakeTheory.Existence.Gluing.CompleteLabels
import Canon.Lemmas.SatakeTheory.Existence.Gluing.CompleteTuples
import Canon.Lemmas.SatakeTheory.Existence.Gluing.Proofs.TupleLabels

/-!
# Tuples at points where labels are decided or complete

## Main results

* `SatakeTheory.hasSeparatePoints_of_mem_decided`, `SatakeTheory.isCompleteTuple_of_mem_complete`: the
  tuples at the points of the prestack of tuples where labels are decided or complete.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite SSet InfinityCat DerivedGeometry
  ClassicalLanglands LanglandsStatement LanglandsSpectral
open LanglandsStatement.FactorisationOperation (labelMap labelMap_comp colour Label)

namespace SatakeTheory

/-- The arrow of a morphism of an edge of a nerve under a functor. -/
theorem arrow_map_homEquiv {C D : Type*} [Category* C] [Category* D] (q : C ⥤ D)
    {x y : ComposableArrows C 0} (e : (nerve C).Edge x y) :
    Arrow.mk (q.map (nerve.homEquiv e)) =
      ComposableArrows.arrowEquiv ((e.edge : ComposableArrows C 1) ⋙ q) := by
  have h : Arrow.mk (nerve.homEquiv e) = Arrow.mk (ComposableArrows.hom e.edge) :=
    ComposableArrows.arrowEquiv.symm.injective (nerve.mk₁_homEquiv_apply e)
  exact congrArg q.mapArrow.obj h

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}

/-- Points agree along a map of algebras when they do along the same arrow. -/
theorem testHom_comp_eq_iff {R S S' : CommAlgCat.{u} k} {φ : R ⟶ S} {ψ : R ⟶ S'}
    (h : Arrow.mk φ = Arrow.mk ψ) (x x' : testScheme R ⟶ X) :
    testHom φ ≫ x = testHom φ ≫ x' ↔ testHom ψ ≫ x = testHom ψ ≫ x' := by
  obtain rfl : S = S' := congrArg (fun a => a.right) h
  rw [Arrow.mk_injective _ _ h]

/-- Identifications of labels are inverse. -/
theorem labelMap_eqToHom_symm {ρ σ : FactorisationOperation.{u + 1}} (h : ρ = σ) (i : Label ρ) :
    labelMap (eqToHom h) (labelMap (eqToHom h.symm) i) = i := by
  subst h
  exact (FactorisationOperation.labelMap_id _).trans (FactorisationOperation.labelMap_id i)

section

variable {ρ : FactorisationOperation.{u + 1}} {a : (classicalTuples X ρ).obj}

/-- The point of a tuple at one of its own labels. -/
theorem point_ofTuples (i : TupleLabel X a.1) :
    (PointLabels.ofTuples X ρ).point (labelMap (eqToHom a.2.symm) i) a = a.1.2.down.1 i :=
  congrArg a.1.2.down.1 (labelMap_eqToHom_symm a.2 i)

variable {e : (operationTupleFunctor X).Elements} (he : e = a.1)

include he

/-- A tuple whose labels agree or are disjoint has one point for labels that meet. -/
theorem hasSeparatePoints_of_eq (ha : ∀ i j : Label ρ, (PointLabels.ofTuples X ρ).point i a =
    (PointLabels.ofTuples X ρ).point j a ∨ (PointLabels.ofTuples X ρ).IsDisjoint i j a) :
    HasSeparatePoints X e := by
  subst he
  intro i j h
  rw [← point_ofTuples, ← point_ofTuples]
  refine (ha _ _).resolve_right fun h' => h ?_
  rw [← point_ofTuples, ← point_ofTuples]
  exact h'

/-- A partition of the labels of an operation, as one of the labels of a tuple over it. -/
theorem exists_setoid_of_eq {C : Setoid (Label ρ)}
    (ha : a ∈ (PointLabels.ofTuples X ρ).locus ⊥ C) :
    ∃ C' : Setoid (TupleLabel X e), (∀ i j, ¬ C' i j → ¬ LabelsMeet X e i j) ∧
      ∀ {e' : (operationTupleFunctor X).Elements} (φ : e ⟶ e') {b : (classicalTuples X ρ).obj}
        (ψ : a ⟶ b), Arrow.mk φ.1.2 = Arrow.mk ψ.1.1.2 →
          ((∀ i j, C' i j → testHom φ.1.2 ≫ e.2.down.1 i = testHom φ.1.2 ≫ e.2.down.1 j) ↔
            ∀ i j, C i j → (PointLabels.ofTuples X ρ).point i b =
              (PointLabels.ofTuples X ρ).point j b) := by
  subst he
  let x := PointLabels.ofTuples X ρ
  refine ⟨C.comap (labelMap (eqToHom a.2.symm)), fun i j hij h => h ?_, fun {_} φ {b} ψ h => ?_⟩
  · rw [← point_ofTuples, ← point_ofTuples]
    exact ha.2 _ _ hij
  · have key (i j : Label ρ) : x.point i b = x.point j b ↔
        testHom φ.1.2 ≫ x.point i a = testHom φ.1.2 ≫ x.point j a :=
      (iff_of_eq (congrArg₂ Eq (x.map_point i ψ).symm (x.map_point j ψ).symm)).trans
        (testHom_comp_eq_iff h _ _).symm
    refine ⟨fun H i j hij => (key i j).2 ?_, fun H i j hij => ?_⟩
    · exact H (labelMap (eqToHom a.2) i) (labelMap (eqToHom a.2) j)
        ((congrArg₂ (fun l l' => C l l') (labelMap_eqToHom_symm a.2.symm i)
          (labelMap_eqToHom_symm a.2.symm j)).mpr hij)
    · rw [← point_ofTuples, ← point_ofTuples]
      exact (key _ _).1 (H _ _ hij)

end

open DerivedGeometry.Prestack DerivedGeometry.ClassicalPrestack LanglandsTheory.Kashiwara

/-- The algebras of tuples are the reduced quotients. -/
theorem tupleChains_reducedPiZero (X : Over (Spec (CommRingCat.of k))) :
    tupleChains X ≫ nerveMap (CategoryOfElements.π (operationTupleFunctor X) ⋙
      CategoryTheory.Prod.snd _ _) = operationTuples.toAlgebras X ≫
        animatedAlgebras.reducedPiZero k := by
  simpa using (isPullback_tupleChains X).w =≫ SemiCartesianMonoidalCategory.snd _ _

/-- The algebras of the points of a classical prestack are the reduced quotients. -/
theorem deRhamPoints_reducedPiZero (V : ClassicalPrestack k) : deRhamPoints V ≫ nerveMap V.p =
    (deRham V).proj ≫ animatedAlgebras.reducedPiZero k :=
  (isPullback_fibreProduct V.pointsProjection (animatedAlgebras.reducedPiZero k)).w

variable {ρ : FactorisationOperation.{u + 1}} {z : (deRham (classicalTuples X ρ)).points _⦋0⦌}

/-- **Tuples at points where labels are decided** have one point for labels that meet. -/
theorem hasSeparatePoints_of_mem_decided (hz : z ∈ (PointLabels.ofTuples X ρ).decided) :
    HasSeparatePoints X (OneLabel.tupleAt X ((fibreTuples X ρ).app _ z)) :=
  hasSeparatePoints_of_eq (tupleAt_fibreTuples X ρ z) hz

/-- **Tuples at complete points** are complete. -/
theorem isCompleteTuple_of_mem_complete (hz : z ∈ (PointLabels.ofTuples X ρ).complete) :
    IsCompleteTuple X ((fibreTuples X ρ).app _ z) := by
  obtain ⟨C, hL, hz⟩ := hz
  obtain ⟨C', hC', h⟩ := exists_setoid_of_eq (tupleAt_fibreTuples X ρ z) hL
  refine ⟨C', hC', hz.map (fibreTuples_toAlgebras X ρ) fun s' g' => ?_⟩
  let e := g'.map (operationTuples.toAlgebras X)
  obtain ⟨w, hw, hwe⟩ := (deRham (classicalTuples X ρ)).property.exists_lift_edge z e.edge
    (e.src_eq.trans (ConcreteCategory.congr_hom
      (NatTrans.congr_app (fibreTuples_toAlgebras X ρ) _) z))
  let g : SSet.Edge z ((deRham (classicalTuples X ρ)).points.δ 0 w) := SSet.Edge.mk w hw rfl
  refine ⟨_, g, hwe, h (nerve.homEquiv (g'.map (tupleChains X)))
    (nerve.homEquiv (g.map (deRhamPoints (classicalTuples X ρ)))) ?_⟩
  have h₁ := arrow_map_homEquiv (CategoryOfElements.π (operationTupleFunctor X) ⋙
      CategoryTheory.Prod.snd _ _) (g'.map (tupleChains X))
  have h₂ := arrow_map_homEquiv (classicalTuples X ρ).p (g.map (deRhamPoints (classicalTuples X ρ)))
  refine h₁.trans (Eq.trans (congrArg ComposableArrows.arrowEquiv ?_) h₂.symm)
  refine (ConcreteCategory.congr_hom
    (NatTrans.congr_app (tupleChains_reducedPiZero X) _) g'.edge).trans
      (Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app
        (deRhamPoints_reducedPiZero (classicalTuples X ρ)) _) w).symm)
  exact congrArg ((animatedAlgebras.reducedPiZero k).app _) hwe.symm

end SatakeTheory
