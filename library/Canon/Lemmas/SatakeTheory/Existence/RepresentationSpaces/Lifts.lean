import Canon.Lemmas.LanglandsTheory.Family.LiftsAlongParts
import Canon.Lemmas.SatakeTheory.Existence.RepresentationSpaces.KeptTuples
import Canon.Lemmas.SatakeTheory.Existence.RepresentationSpaces.RelabelledLifts

/-!
# Representations depend only on the labels of the output

The space over an operation on which representations live depends only on the labels of the output,
their clusters and their kind, so a family of arrows of operations that keep those lifts to these
spaces from its end, relative to a part where it is constant and over constant algebras.

## Main results

* `SatakeTheory.exists_representation_lift`
* `SatakeTheory.liftsBackwardsAlong_representationPoints`
* `SatakeTheory.liftsAlongParts_representationPoints`: the maps that keep the labels.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory
  CartesianMonoidalCategory DerivedGeometry InfinityCat LanglandsStatement SSet
  SSet.ArrowRetraction
open LanglandsTheory (LiftsAlongParts LiftsBackwardsAlong)
open LanglandsSpectral hiding exists_tuple_lift exists_isTupleRelabelling exists_representation_lift

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {C : SSet.{u + 1}}

/-- Along the lift of a family of arrows that keep the output each tuple relabels to its end. -/
theorem exists_isTupleRelabelling (θ : C ⟶ nerve (Arrow FactorisationOperation.{u + 1}))
    (hθ : ∀ c, KeepsLabelsAt (arrowAt θ c).hom.post (arrowAt θ c).hom.map_root)
    {γ : C ⟶ (operationTuples X).left}
    {τ : C ⊗ Δ[1] ⟶ (operationTuples X).left} (hτ₁ : ι₁ ≫ τ = γ)
    (hτ : τ ≫ (operationTuples X).hom = lift (nerveArrowCylinder θ)
      (fst _ _ ≫ γ ≫ (operationTuples X).hom ≫ snd _ _)) (v : (C ⊗ Δ[1] : SSet.{u + 1}) _⦋0⦌) :
    ∃ φ : nerveEquiv ((τ ≫ tupleChains X).app _ v) ⟶
      nerveEquiv (((fst C Δ[1] ≫ γ) ≫ tupleChains X).app _ v), IsTupleRelabelling φ := by
  have hend : nerveEquiv ((τ ≫ tupleChains X).app _ ((ι₁ : C ⟶ C ⊗ Δ[1]).app _ v.1)) =
      nerveEquiv (((fst C Δ[1] ≫ γ) ≫ tupleChains X).app _ v) :=
    congrArg (fun f : C ⟶ _ => nerveEquiv ((f ≫ tupleChains X).app _ v.1)) hτ₁
  obtain hv | hv := prod_stdSimplex_one_vertex v
  swap
  · have e : nerveEquiv ((τ ≫ tupleChains X).app _ v) =
        nerveEquiv (((fst C Δ[1] ≫ γ) ≫ tupleChains X).app _ v) :=
      (congrArg (fun w => nerveEquiv ((τ ≫ tupleChains X).app _ w)) hv).trans hend
    exact ⟨eqToHom e, .of_eqToHom e⟩
  have e : nerveEquiv ((τ ≫ tupleChains X).app _ v) =
      nerveEquiv ((τ ≫ tupleChains X).app _ ((ι₀ ≫ 𝟙 (C ⊗ Δ[1])).app _ v.1)) :=
    congrArg (fun w => nerveEquiv ((τ ≫ tupleChains X).app _ w)) hv
  refine ⟨eqToHom e ≫ tupleMorphism (vertexEdge v.1) τ ≫ eqToHom hend,
    (IsTupleRelabelling.of_eqToHom e).comp (IsTupleRelabelling.comp ⟨?_, ?_⟩
      (IsTupleRelabelling.of_eqToHom hend))⟩
  · have hop : (τ ≫ tupleChains X) ≫ tupleOperations X = nerveArrowCylinder θ := by
      rw [Category.assoc, tupleChains_operations, ← Category.assoc, hτ, lift_fst]
    have hc := homEquiv_map_congr (vertexEdge v.1) hop
    have h₁ : nerve.homEquiv ((vertexEdge v.1).map ((τ ≫ tupleChains X) ≫ tupleOperations X)) =
        (tupleMorphism (vertexEdge v.1) τ).1.1 :=
      homEquiv_map_operationNerveMap (CategoryOfElements.π (operationTupleFunctor X) ⋙
        CategoryTheory.Prod.fst FactorisationOperation.{u + 1} (CommAlgCat.{u} k))
        ((vertexEdge v.1).map (τ ≫ tupleChains X))
    have h₂ := isRelabelling_homEquiv (arrowAt θ v.1).hom (hθ v.1).isRelabelling
      ((vertexEdge v.1).map (nerveArrowCylinder θ)) (arrowCylinder_component θ v.1)
    rw [h₁] at hc
    have aux : ∀ {a a' b b' : FactorisationOperation.{u + 1}} (g : a ⟶ b) (h : a' ⟶ b')
        (p : b = b') (q : a = a'), g ≫ eqToHom p = eqToHom q ≫ h → IsRelabelling h →
        IsRelabelling g := by
      rintro a _ b _ g h rfl rfl hg hh
      rw [eqToHom_refl, eqToHom_refl, Category.comp_id, Category.id_comp] at hg
      rwa [hg]
    exact aux _ _ _ _ hc h₂
  · obtain ⟨e₀, e₁, he⟩ := tupleMorphism_snd (β := τ) (β' := fst C Δ[1] ≫ γ) (by
      rw [← Category.assoc, hτ, lift_snd, Category.assoc]) v.1
    obtain ⟨e', he'⟩ := tupleMorphism_fst_eq γ v.1
    obtain ⟨e'', he''⟩ := (IsTupleRelabelling.of_eqToHom e').algebra
    rw [he', he'', eqToHom_trans, comp_eqToHom_iff, eqToHom_trans] at he
    exact ⟨_, he⟩

/-- **Representations lift along operations that keep the output**, from the end of a family of
arrows, relative to a part where it is constant and over constant algebras. -/
theorem exists_representation_lift (W : Prestack k)
    (θ : C ⟶ nerve (Arrow FactorisationOperation.{u + 1}))
    (hθ : ∀ c, KeepsLabelsAt (arrowAt θ c).hom.post (arrowAt θ c).hom.map_root)
    (A : C.Subcomplex)
    (w : C ⟶ (representationPoints X W).left)
    (hw : w ≫ representationPoints.toOperation X W = θ ≫ nerveMap Arrow.rightFunc)
    (hA : A.ι ▷ Δ[1] ≫ nerveArrowCylinder θ =
      fst _ _ ≫ A.ι ≫ w ≫ representationPoints.toOperation X W) :
    ∃ l : C ⊗ Δ[1] ⟶ (representationPoints X W).left,
      ι₁ ≫ l = w ∧ A.ι ▷ Δ[1] ≫ l = fst _ _ ≫ A.ι ≫ w ∧
      l ≫ representationPoints.toOperation X W = nerveArrowCylinder θ ∧
      l ≫ representationPoints.toAlgebras X W =
        fst _ _ ≫ w ≫ representationPoints.toAlgebras X W := by
  let γ : C ⟶ (operationTuples X).left := w ≫ (representationPoints X W).hom
  have hγ : γ ≫ (operationTuples X).hom ≫ fst _ _ = θ ≫ nerveMap Arrow.rightFunc :=
    (Category.assoc _ _ _).trans hw
  obtain ⟨τ, hτ₁, hτ⟩ := exists_tuple_lift θ hθ γ hγ
  have hτA : A.ι ▷ Δ[1] ≫ τ = fst _ _ ≫ A.ι ≫ γ := by
    refine tuple_homotopy_const ?_ (by rw [ι₁_comp_assoc, hτ₁])
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, hτ, lift_fst]
      exact hA.trans (congrArg (fst _ _ ≫ A.ι ≫ ·) (Category.assoc _ _ _).symm)
    · simp only [Category.assoc, hτ, lift_snd, whiskerRight_fst_assoc]
  obtain ⟨l, hlτ, hl₁, hlA⟩ := exists_lift_of_isTupleRelabelling W hτ₁
    (by rw [← Category.assoc τ, hτ, lift_snd]) (exists_isTupleRelabelling θ hθ hτ₁ hτ) A hτA w rfl
  refine ⟨l, hl₁, hlA, ?_, ?_⟩
  · change l ≫ (representationPoints X W).hom ≫ _ = _
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hlτ).trans ?_)
    rw [← Category.assoc, hτ, lift_fst]
  · change l ≫ (representationPoints X W).hom ≫ _ ≫ _ = _
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hlτ).trans ?_)
    rw [← Category.assoc, hτ, lift_snd]
    simp only [γ, Category.assoc]
    rfl

variable (X) in
/-- **Representations over dg algebras lift along arrows that keep the labels.** -/
theorem liftsBackwardsAlong_representationPoints (W : Prestack k) :
    LiftsBackwardsAlong (π := FactorisationOperad.toFinPtd)
      (pullback.fst (representationPoints.toAlgebras X W) (toAnimated k) ≫
        representationPoints.toOperation X W)
      (pullback.snd (representationPoints.toAlgebras X W) (toAnimated k))
      fun a => KeepsLabelsAt a.hom.post a.hom.map_root := by
  intro C θ hθ A w hw hA
  obtain ⟨l, hl₁, hlA, hlω, hlβ⟩ := exists_representation_lift W θ hθ A
    (w ≫ pullback.fst _ _) ((Category.assoc _ _ _).trans hw)
    (hA.trans (by simp only [Category.assoc]))
  refine ⟨pullback.lift l (fst _ _ ≫ w ≫ pullback.snd _ _)
    (by rw [hlβ]; simp only [Category.assoc, pullback.condition]), ?_, ?_, ?_, ?_⟩
  · refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, pullback.lift_fst, hl₁]
    · rw [Category.assoc, pullback.lift_snd, ι₁_fst_assoc]
  · refine pullback.hom_ext ?_ ?_
    · simp only [Category.assoc, pullback.lift_fst, hlA]
    · simp only [Category.assoc, pullback.lift_snd, whiskerRight_fst_assoc]
  · rw [pullback.lift_fst_assoc, hlω]
  · rw [pullback.lift_snd]

variable (X) in
/-- **Representations lift along the parts of a map that keeps the labels.** -/
theorem liftsAlongParts_representationPoints (W : Prestack k) {Y Z : FactorisationOperad.{u + 1}}
    (f : Y ⟶ Z) (hf : ∀ a b (h : f.index a = some b), KeepsLabelsAt f h) :
    LiftsAlongParts (π := FactorisationOperad.toFinPtd)
      (pullback.fst (representationPoints.toAlgebras X W) (toAnimated k) ≫
        representationPoints.toOperation X W)
      (pullback.snd (representationPoints.toAlgebras X W) (toAnimated k))
      (ComposableArrows.mk₁ f) := by
  refine (liftsBackwardsAlong_representationPoints X W).mono ?_
  have key : ∀ (i j : Fin 2) (h : i ≤ j) a b
      (hab : ((ComposableArrows.mk₁ f).map (homOfLE h)).index a = some b),
      KeepsLabelsAt ((ComposableArrows.mk₁ f).map (homOfLE h)) hab := by
    intro i j h
    fin_cases i <;> fin_cases j
    · exact fun _ _ => keepsLabelsAt_id Y
    · exact hf
    · exact absurd h (by decide)
    · exact fun _ _ => keepsLabelsAt_id Z
  rintro _ ⟨x, y, h, rfl⟩
  exact key _ _ h.last_le _ _ h.map_root

end SatakeTheory

end
