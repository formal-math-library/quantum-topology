import Canon.Lemmas.MainEquivalence.AffineQuotient.Proofs.OrbitCovering
import Canon.Lemmas.MainEquivalence.AffineQuotient.Proofs.OrbitLoops
import Canon.Lemmas.MainEquivalence.AffineQuotient.Proofs.StacksWithLoops

/-!
# An open orbit is the classifying stack of the stabiliser

Let an affine algebraic group `G` act on an affine scheme, and let the orbit of a point be open with
stabiliser `P`.  The part of the quotient stack under the orbit is the classifying stack of `P`.

## Main results

* `MainEquivalence.IsOpenOrbit.exists_isEquivalence`
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat DerivedGeometry LanglandsSpectral
open SatakeTheory.DerivedFoundations

noncomputable section

namespace MainEquivalence

variable {k H R P : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [CommRing R] [Algebra k R] [CommRing P] [HopfAlgebra k P]
  {BG Z : Prestack k} {η : classifyingPoints k H ⟶ BG.obj} {c : AffineCoaction k H R}
  {ζ : (ClassicalPrestack.quotient (affineAction c)).animatedPoints ⟶ Z.obj} {f : Z ⟶ BG}
  {v : R →ₐ[k] k} {π : H →ₐc[k] P} {I : Ideal R}

omit [CharZero k] [Algebra.FiniteType k H] in
variable (ζ v) in
/-- The inclusion of the part under an orbit is a left fibration. -/
theorem leftFibrations_orbitPartι : leftFibrations (orbitPartι ζ v).hom.left :=
  leftFibrations_fullSubcomplex_ι _ (coveredPoints_forward (D := Z) (𝟙 Z.obj) _)

namespace IsOpenOrbit

/-- The classifying prestack of the stabiliser maps to the orbit, with its loops. -/
theorem exists_classifyingPoints_orbitPart (hη : IsClassifyingStack k H η)
    (hζ : IsAffineQuotient η c ζ f) (hv : IsOpenOrbit c v π I) :
    ∃ Ψ : classifyingPoints k P ⟶ (orbitPart ζ v).obj,
      HasUniversalLoops (C := (orbitPart ζ v).obj.left) Ψ.left ∧
        Ψ ≫ (orbitPartι ζ v).hom ≫ f.hom = classifyingPointsMap π ≫ η ∧
          (orbitPartι ζ v).hom.left.app _ (torsorVertex P Ψ) =
            imagePoint ζ (quotientPoint c (.of k k) v) := by
  have := animatedAlgebras.quasicategory k
  have : Quasicategory Z.obj.left := quasicategory_of_leftFibrations Z.property
  have : Quasicategory (orbitPart ζ v).obj.left :=
    quasicategory_of_leftFibrations (orbitPart ζ v).property
  let Ψ : classifyingPoints k P ⟶ Z.obj := ClassicalPrestack.animatedPointsMap (toCosets π) ≫
    ClassicalPrestack.animatedPointsMap (ClassicalPrestack.quotientMap (orbitPoints hv)) ≫ ζ
  have hpt (a : TrivialTorsors k P) : Ψ.left.app (op ⦋0⦌) (nerveEquiv.symm a) = imagePoint ζ
      (quotientPoint c a.base ((algHom (1 : HopfAlgebra.Points k H a.base)).comp (orbitMap c v))) :=
    congrArg (ζ.left.app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)
  have hΨ : ∀ t, Ψ.left.app _ t ∈ coveredPoints (D := Z) (𝟙 Z.obj) fun _ : PUnit.{u + 2} =>
      imagePoint ζ (quotientPoint c (.of k k) v) := fun t => by
    obtain ⟨a, rfl⟩ := nerveEquiv.symm.surjective t
    obtain ⟨e⟩ := nonempty_edge_of_comp_orbitMap (c := c) (v := v) (ζ := ζ) (B := a.base) _ rfl
    exact coveredLocus_forward Z.property (e.ofEq rfl (hpt a).symm)
      (apply_mem_coveredLocus Z.property PUnit.unit)
  have e : coveredPartLift Ψ hΨ ≫ (orbitPartι ζ v).hom = Ψ := coveredPartLift_ι Ψ hΨ
  refine ⟨coveredPartLift Ψ hΨ, hasUniversalLoops_of_comp (leftFibrations_orbitPartι ζ v)
    (isFullyFaithful_fullSubcomplex_ι _) ((congrArg (HasUniversalLoops (C := Z.obj.left))
      (congrArg CommaMorphism.left e :
        (coveredPartLift Ψ hΨ).left ≫ (orbitPartι ζ v).hom.left = Ψ.left)).mpr
          (hv.hasUniversalLoops hη hζ)), ?_, ?_⟩
  · refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ f.hom) e).trans
      (Over.OverMorphism.ext ?_))
    exact toCosets_comp_fac π η (ClassicalPrestack.animatedPointsMap
      (ClassicalPrestack.quotientMap (orbitPoints hv)) ≫ ζ) f.hom
        (quotientMap_comp_fac η (orbitPoints hv) ζ f.hom hζ.comp_points)
  · refine (congrArg (fun F : classifyingPoints k P ⟶ Z.obj => F.left.app (op ⦋0⦌)
      (trivialTorsor k P)) e).trans ((hpt _).trans ?_)
    exact congrArg (fun κ => imagePoint ζ (quotientPoint c (.of k k) κ))
      (algHom_one_comp_orbitMap.trans (AlgHom.ext fun _ => rfl))

/-- The point covers the part under its open orbit. -/
theorem exists_covering_edge_orbitPart (hη : IsClassifyingStack k H η)
    (hζ : IsAffineQuotient η c ζ f) (hv : IsOpenOrbit c v π I) {a : (orbitPart ζ v).obj.left _⦋0⦌}
    (ha : (orbitPartι ζ v).hom.left.app _ a = imagePoint ζ (quotientPoint c (.of k k) v))
    (w : (orbitPart ζ v).obj.left _⦋0⦌) :
    ∃ (y : (orbitPart ζ v).obj.left _⦋0⦌) (e : SSet.Edge w y),
      (orbitPart ζ v).obj.hom.app _ e.edge ∈ etaleCoverings k ∧ Nonempty (SSet.Edge a y) := by
  have hw := (vertex_mem_fullSubcomplex_iff w.1).1 w.2
  obtain ⟨y, e, he, ⟨d⟩⟩ := hv.exists_covering_edge hη hζ (z := w.1) hw
  have hy := coveredPoints_forward (D := Z) (𝟙 Z.obj) _ _ y e hw
  refine ⟨⟨y, (vertex_mem_fullSubcomplex_iff y).2 hy⟩, Edge.mk ⟨e.edge,
    mem_fullSubcomplex_of_edge e hw hy⟩ (Subtype.ext e.src_eq) (Subtype.ext e.tgt_eq), he, ?_⟩
  have d' : SSet.Edge a.1 y := d.ofEq ha.symm rfl
  exact ⟨Edge.mk ⟨d'.edge, mem_fullSubcomplex_of_edge d'
    ((vertex_mem_fullSubcomplex_iff a.1).1 a.2) hy⟩ (Subtype.ext d'.src_eq) (Subtype.ext d'.tgt_eq)⟩

/-- **The orbit is the classifying stack of the stabiliser.** -/
theorem exists_isEquivalence (hη : IsClassifyingStack k H η) (hζ : IsAffineQuotient η c ζ f)
    (hv : IsOpenOrbit c v π I) {BP : Prestack k} {ηP : classifyingPoints k P ⟶ BP.obj}
    (hP : IsClassifyingStack k P ηP) {j : BP ⟶ BG} (hj : IsInducedClassifyingMap π ηP η j) :
    ∃ t : BP ⟶ orbitPart ζ v, InfinityCat.IsEquivalence (Prestack.Hom.points t) ∧
      t ≫ orbitPartι ζ v ≫ f = j := by
  have : Algebra.FiniteType k P := .of_surjective (π : H →ₐ[k] P) hv.surjective
  obtain ⟨Ψ, hΨ, hΨf, hΨv⟩ := hv.exists_classifyingPoints_orbitPart hη hζ
  obtain ⟨θ, hθ, h⟩ := exists_isEquivalence_comp_eq_of_hasUniversalLoops hP hη.2.1
    (isDerivedStack_coveredPart (D := Z) (𝟙 Z.obj) _ hζ.isUniversalMapTo.2.1)
    (φ := (orbitPartι ζ v).hom ≫ f.hom)
    (leftFibrations.comp (leftFibrations_orbitPartι ζ v) hζ.leftFibrations_points) hΨ
    (hv.exists_covering_edge_orbitPart hη hζ hΨv) (b := j.hom) (by rw [hΨf]; exact hj)
  exact ⟨ObjectProperty.homMk θ, hθ, ObjectProperty.hom_ext _ h⟩

end IsOpenOrbit

end MainEquivalence

end
