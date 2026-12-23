import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.ClopenCoverProduct
import Canon.Lemmas.MainEquivalence.DegreeParts.Proofs.DistinctMarks
import Canon.Lemmas.MainEquivalence.DegreeParts.Proofs.MarkedAdjointable
import Canon.Lemmas.InfinityCat.ProductHoEquivalence

/-!
# Finite subsets of distinct points with marks

Marks among `K` distinct points of a curve are chosen by a map of labels `ι → K`.  So the prestack
of such points with marks is the disjoint union of copies of the prestack of the points, and the
sheaves on it, times a prestack, are families of sheaves.

See more: Gaitsgory, *Contractibility of the space of rational maps*, Section 1.5.

## Main definitions

* `SatakeTheory.MainEquivalence.distinctWithMarks`: distinct points with marks among them, and
  `SatakeTheory.MainEquivalence.markPiece`: the copy for a map of labels.

## Main results

* `SatakeTheory.MainEquivalence.isEquivalence_pi'_markPiece`: sheaves are families.
-/

universe u

open CategoryTheory Simplicial Opposite Limits SSet InfinityCat DerivedGeometry
open DerivedGeometry.ClassicalPrestack
open DerivedGeometry.Prestack (sheafPullback qcohHo algebraPoints)
open AlgebraicGeometry LanglandsStatement LanglandsSpectral

noncomputable section

namespace SatakeTheory.MainEquivalence

section Pieces

variable {k : Type u} [CommRing k] [Algebra ℚ k] {I : Type} {P : I → ClassicalPrestack k}
  {X : ClassicalPrestack k} (S : Prestack k)
  (F : ∀ i, (P i).toBasedCategory ⥤ᵇ X.toBasedCategory)

/-- **The homotopy category of sheaves on the product with a de Rham prestack covered by disjoint
pieces** is the product of those on the pieces. -/
theorem isEquivalence_pi'_sheafPullback_prod
    (hff : ∀ i (z z' : (P i).obj), IsReduced ((P i).p.obj z') → Nontrivial ((P i).p.obj z') →
      Function.Bijective ((F i).map : (z ⟶ z') → ((F i).obj z ⟶ (F i).obj z')))
    (hdisj : ∀ i j (z : (P i).obj) (z' : (P j).obj), IsReduced ((P j).p.obj z') →
      Nontrivial ((P j).p.obj z') → Nonempty ((F i).obj z ⟶ (F j).obj z') → i = j)
    (hcov : ∀ a : X.obj, IsReduced (X.p.obj a) → ∃ (n : ℕ) (e : Fin n → X.p.obj a),
      CompleteOrthogonalIdempotents e ∧ ∀ (l : Fin n) (b : X.obj) (φ : a ⟶ b),
        IsReduced (X.p.obj b) → (X.p.map φ).hom (e l) = 1 →
          ∃ i z, Nonempty ((F i).obj z ⟶ b)) :
    (Functor.pi' fun i =>
      sheafPullback (Prestack.prod.map (𝟙 S) (deRhamMap (F i)))).IsEquivalence := by
  have h := isEquivalence_piLift_underlyingPullback_prod S (fun i : ULift.{u + 1} I => F i.down)
    (fun i => hff i.down)
    (fun i j z z' h₁ h₂ h₃ => ULift.ext _ _ (hdisj i.down j.down z z' h₁ h₂ h₃)) fun a ha => by
      obtain ⟨n, e, he, hb⟩ := hcov a ha
      exact ⟨n, e, he, fun l b φ h₁ h₂ => by
        obtain ⟨i, z, hz⟩ := hb l b φ h₁ h₂
        exact ⟨⟨i⟩, z, hz⟩⟩
  have := fun i => Prestack.quasicategory_qcoh (Prestack.prod S (P i).deRham)
  let Z := fun i : I => (Prestack.QCoh (Prestack.prod S (P i).deRham) : SSet.{u + 1})
  let Q : (∏ᶜ fun i : ULift.{u + 1} I => Z i.down) ≅ ∏ᶜ Z :=
    { hom := Pi.lift fun i => Pi.π (fun i : ULift.{u + 1} I => Z i.down) ⟨i⟩
      inv := Pi.lift fun i => Pi.π Z i.down
      hom_inv_id := Pi.hom_ext _ _ fun i => by simp
      inv_hom_id := Pi.hom_ext _ _ fun i => by simp }
  let G (i : I) := Prestack.underlyingPullback (Prestack.prod.map (𝟙 S) (deRhamMap (F i)))
  have e : (Pi.lift fun i : ULift.{u + 1} I => G i.down) ≫ Q.hom = Pi.lift G :=
    Pi.hom_ext _ _ fun i => (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Pi.lift_π _ i)).trans
      ((Pi.lift_π _ (ULift.up i)).trans (Pi.lift_π G i).symm))
  have := Q.isIso_hom
  have := Prestack.quasicategory_qcoh (Prestack.prod S X.deRham)
  exact isEquivalence_pi'_of_isEquivalence_pi_lift (e ▸ h.comp (isEquivalence_of_isIso _))

end Pieces

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k))) (K ι : Type u)

/-- The tuples of distinct points with marks among them. -/
def distinctWithMarks :
    Subfunctor (FunctorToTypes.prod (distinctMarks X K).toFunctor (marks (algebraPoints X) ι)) where
  obj _ := {p | Set.range p.2 ⊆ Set.range p.1.1}
  map f p hp := by
    rintro _ ⟨i, rfl⟩
    obtain ⟨j, hj⟩ := hp (Set.mem_range_self i)
    exact ⟨j, congrArg ((algebraPoints X).map f) hj⟩

variable {ι} in
/-- The tuples of distinct points, with the marks that a map of labels chooses. -/
def markPiece (f : ι → K) :
    (distinctMarks X K).toFunctor ⟶ (distinctWithMarks X K ι).toFunctor where
  app _ := ↾fun y => ⟨(y, y.1 ∘ f), Set.range_comp_subset_range f y.1⟩

variable {X K} in
/-- Distinct points over a non-trivial algebra are different. -/
theorem injective_of_mem_distinctMarks {R : CommAlgCat.{u} k} [Nontrivial R]
    {y : K → (algebraPoints X).obj R} (hy : y ∈ (distinctMarks X K).obj R) :
    Function.Injective y := by
  obtain ⟨m, hm⟩ := Ideal.exists_maximal R
  have h := hy (CommAlgCat.of k (R ⧸ m)) (CommAlgCat.ofHom (Ideal.Quotient.mkₐ k m))
    ((Ideal.Quotient.maximal_ideal_iff_isField_quotient m).1 hm)
  exact Function.Injective.of_comp (f := (algebraPoints X).map
    (CommAlgCat.ofHom (Ideal.Quotient.mkₐ k m))) h

variable [CharZero k] (S : Prestack k)

/-- **Marks among distinct points** are chosen by maps of labels, on sheaves. -/
theorem isEquivalence_pi'_markPiece {I : Type} (e : I ≃ (ι → K)) :
    (Functor.pi' fun i => sheafPullback (Prestack.prod.map (𝟙 S)
      ((functorDeRham k).map (markPiece X K (e i))))).IsEquivalence := by
  refine isEquivalence_pi'_sheafPullback_prod S
    (fun i => ClassicalPrestack.ofFunctorMap (markPiece X K (e i))) (fun i z z' _ _ => ?_)
    (fun i j z z' _ hn ⟨φ⟩ => ?_) fun a _ => ?_
  · refine ⟨fun φ ψ h => CategoryOfElements.ext _ φ ψ (congrArg (fun χ => χ.1) h), fun ψ => ?_⟩
    exact ⟨⟨ψ.1, congrArg (fun p => p.1.1) ψ.2⟩, rfl⟩
  · have : Nontrivial z'.1 := hn
    have h₁ := congrArg (fun p => p.1.1.1) φ.2
    have h₂ := congrArg (fun p => p.1.2) φ.2
    refine e.injective (funext fun l => injective_of_mem_distinctMarks z'.2.2 ?_)
    exact (congrFun h₁ (e i l)).symm.trans (congrFun h₂ l)
  · refine ⟨1, fun _ => 1, CompleteOrthogonalIdempotents.unique_iff.2 rfl, fun _ b _ _ _ => ?_⟩
    choose f hf using fun i => b.2.2 (Set.mem_range_self i)
    refine ⟨e.symm f, ⟨b.1, b.2.1.1⟩, ⟨eqToHom (Sigma.ext rfl (heq_of_eq (Subtype.ext
      (Prod.ext rfl ?_))))⟩⟩
    exact (congrArg (b.2.1.1.1 ∘ ·) (e.apply_symm_apply f)).trans (funext hf)

end SatakeTheory.MainEquivalence
