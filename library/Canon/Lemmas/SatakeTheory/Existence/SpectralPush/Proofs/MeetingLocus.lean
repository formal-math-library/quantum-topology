import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.ClopenCover
import Canon.Lemmas.SatakeTheory.Existence.AgreementLocus
import Canon.Lemmas.SatakeTheory.Existence.SpectralPush.LabelSections
import Canon.Lemmas.SatakeTheory.Existence.SpectralPush.Proofs.FunctionLocus

/-!
# Where two labels meet

Two labels of the tuples over a left fibration over semifree algebras meet where finitely many
functions fail to generate the unit ideal.

## Main results

* `SatakeTheory.IsLabelling.isFunctionLocus_meetingLocus`
-/

universe u

open CategoryTheory AlgebraicGeometry Opposite Limits Simplicial MonoidalCategory InfinityCat
  DerivedGeometry DerivedGeometry.ClassicalPrestack LanglandsStatement ClassicalLanglands
  CartesianMonoidalCategory SSet

noncomputable section

namespace SatakeTheory

/-- Lifts of elements along a surjection generate the unit ideal after a map exactly when the
elements do, if the surjection over the target has nilpotent kernel. -/
theorem span_image_eq_top_iff {A B R S : Type*} [CommRing A] [CommRing B] [CommRing R] [CommRing S]
    {f : A →+* B} {φ : R →+* S} {τ : A →+* R} {σ : B →+* S} (h : ∀ a, σ (f a) = φ (τ a))
    (hσ : Function.Surjective σ) (hn : ∀ b, σ b = 0 → IsNilpotent b) {T : Finset R} {a : T → A}
    (ha : ∀ r, τ (a r) = r) :
    Ideal.span (φ '' (T : Set R)) = ⊤ ↔ Ideal.span (Set.range fun r => f (a r)) = ⊤ := by
  have hT : φ '' (T : Set R) = σ '' Set.range fun r => f (a r) := by
    rw [← Set.range_comp]
    ext x
    simp [h, ha]
  rw [hT, ← Ideal.map_span]
  refine ⟨fun h => ?_, fun h => by rw [h, Ideal.map_top]⟩
  obtain ⟨b, hb, h₁⟩ := (Ideal.mem_map_iff_of_surjective σ hσ).1 (h.ge (Submodule.mem_top (x := 1)))
  have hu := (hn (1 - b) (by rw [map_sub, map_one, h₁, sub_self])).isUnit_one_sub
  rw [sub_sub_cancel] at hu
  exact Ideal.eq_top_of_isUnit_mem _ hb hu

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  [IsSeparated X.hom] [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
  {K : SSet.{u + 1}} {t : K ⟶ (operationTuples X).left} {J : Type}
  {l : ∀ x : K _⦋0⦌, J → TupleLabel X (tupleAt t x)}

/-- **Labels meet where finitely many functions fail to generate the unit ideal.** -/
theorem IsLabelling.isFunctionLocus_meetingLocus (hl : IsLabelling t l) {v : K ⟶ DGAlgebra k}
    (hv : v ≫ toAnimated k = t ≫ operationTuples.toAlgebras X) (i j : J) :
    IsFunctionLocus v (meetingLocus t l i j) := by
  let π := CategoryOfElements.π (operationTupleFunctor X)
  let G : OperationWithAlgebra k ⥤ CommAlgCat.{u} k := CategoryTheory.Prod.snd _ _
  let F : (operationTupleFunctor X).Elements ⥤ CommAlgCat.{u} k := π ⋙ G
  have hF : (t ≫ tupleNerve X) ≫ nerveMap F =
      (v ≫ toAnimated k ≫ animatedAlgebras.piZero k) ≫
        nerveMap (CommAlgCat.nilradicalReduction k) := by
    have h₀ : operationChains ≫ nerveMap G = snd _ _ := rfl
    have h₁ : reducedChains ≫ nerveMap G = snd _ _ ≫ animatedAlgebras.reducedPiZero k := by
      rw [reducedChains, Category.assoc, h₀, whiskerLeft_snd]
    have h₂ : tupleNerve X ≫ nerveMap π = (operationTuples X).hom ≫ reducedChains :=
      pullback.condition.symm
    have h₃ : nerveMap F = nerveMap π ≫ nerveMap G := rfl
    rw [h₃, Category.assoc, reassoc_of% h₂, h₁, ← Category.assoc (operationTuples X).hom,
      ← Category.assoc t, ← hv, animatedAlgebras.reducedPiZero]
    simp only [Category.assoc]
  obtain ⟨τ, hτ, hτn⟩ := exists_natural_reduction naturalOnEdges_toAnimatedPiZeroIso v
    (t ≫ tupleNerve X) F hF
  intro c
  obtain ⟨T, hT⟩ := exists_finset_agree ((tupleAt t c).2.down.1 (l c i))
    ((tupleAt t c).2.down.1 (l c j))
  let e := T.equivFin
  choose a ha using fun r : T => (hτ c).1 r.1
  refine ⟨T.card, a ∘ e.symm, fun {y} ε => ?_⟩
  have hy : y ∉ meetingLocus t l i j ↔ LiesOffGraphs
      (fun _ : PUnit.{1} => ((tupleAt t y).2.down.1 (l y i)).left) (𝟙 _)
        ((tupleAt t y).2.down.1 (l y j)).left := not_not
  have hp : ∀ j, (tupleAt t y).2.down.1 (l y j) =
      testHom (F.map (tupleAlong t ε)) ≫ (tupleAt t c).2.down.1 (l c j) := fun j => by
    rw [← hl.map ε j]
    exact point_tupleLabelMap (tupleAlong t ε) (l y j)
  have hT' := (hT _ (F.map (tupleAlong t ε)) (hτ y).2.2).2
  have key := span_image_eq_top_iff (f := (pointMap (dgAlgebraPiZero k) v ε).hom.toRingHom)
    (φ := (F.map (tupleAlong t ε)).hom.toRingHom) (τ := (τ c).hom.toRingHom)
    (σ := (τ y).hom.toRingHom) (fun b => congrArg (fun f => f.hom b) (hτn ε)) (hτ y).1 (hτ y).2.1
    (T := T) (a := a) ha
  rw [hy, hp, hp]
  exact hT'.trans (key.trans (Eq.congr_left
    (congrArg Ideal.span (e.symm.surjective.range_comp _).symm)))

end SatakeTheory
