import Canon.Lemmas.InfinityCat.PrLDuality.RightFamilies
import Canon.Lemmas.LanglandsStatement.Whittaker.Proofs.UntwistField
import Canon.Lemmas.SatakeTheory.GivenTransport.Proofs.HeckeTransformation
import Canon.Lemmas.SatakeTheory.Tori.RightAdjoints.TensorColimits

/-!
# Pushed tensor products

A pointwise tensor product of sheaves, followed by the left adjoint of the pullback along a map of
prestacks, is a universal transformation of sections along dg points.  The left adjoint preserves
small colimits, so values of universal transformations depend on the tensor product through a map
that preserves small colimits.

## Main results

* `SatakeTheory.exists_isUniversalOver_of_adjunction`: the statement in a symmetric monoidal
  `∞`-category.
* `SatakeTheory.exists_isUniversalTransformation_pushed`: the statement for sheaves on prestacks.
* `SatakeTheory.exists_isUniversalTransformation_of_constant`: universal transformations with values
  that preserve small colimits.
-/

universe w u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat
  InfinityCat.Operators DerivedGeometry LanglandsSpectral SymmetricMonoidalInfinityCategory
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace SatakeTheory

section SymmetricMonoidal

variable {C D : SymmetricMonoidalInfinityCategory.{w}} {f : C.total ⟶ D.total}
  (hf : IsSymmetricMonoidalFunctor C D f) {L : underlyingQCat D ⟶ underlyingQCat C}
  (adj : InfinityCat.Adjunction L (underlyingFunctor hf)) {W : SSet.{w}}
  {P : W ⟶ (underlying D.proj : SSet.{w})} {n : ℕ} {x : W ⟶ D.total} {t u : W ⊗ Δ[1] ⟶ D.total}

/-- **Tensor products followed by units of a left adjoint are universal** at every object. -/
theorem exists_isUniversalOver_of_adjunction (ht : IsTensorTransformation D.proj n x P t)
    (hu : IsCompositeTransformation t ((P ▷ Δ[1] ≫ adj.unit) ≫ (underlying D.proj).ι) u)
    (v : W _⦋0⦌) : ∃ e : SSet.Edge (x.app _ v) (f.app _ (L.hom.app _ (P.app _ v)).1),
      e.edge = SSet.yonedaEquiv (lift (SSet.const v) (𝟙 Δ[1]) ≫ u) ∧
      ∀ ⦃m : FinPtd.{w}⦄ (ψ : FinPtd.of.{w} 1 ⟶ m), (∀ i, ∃ j, ψ j = some i) →
        IsUniversalOver (homotopyIndex D.proj) (homotopyIndex C.proj)
          (Truncated.mapHomotopyCategory ((truncation 2).map f)) (FinPtd.fold.{w} n) ψ
          (y := HomotopyCategory.mk (L.hom.app _ (P.app _ v)).1) (edgeClass D e) := by
  have η₀ : ι₀ ≫ P ▷ Δ[1] ≫ adj.unit = P := by
    rw [ι₀_comp_assoc, adj.ι₀_unit]
    exact Category.comp_id P
  have η₁ : ι₁ ≫ P ▷ Δ[1] ≫ adj.unit = (P ≫ L.hom) ≫ (underlyingFunctor hf).hom := by
    rw [ι₁_comp_assoc, adj.ι₁_unit]
    exact (Category.assoc _ _ _).symm
  let e := MapEdge.component (P ▷ Δ[1] ≫ adj.unit) η₀ η₁ v
  have he : (HoCat.functor (underlyingFunctor hf)).IsUniversalArrowTo
      (M := HomotopyCategory.mk (P.app _ v)) (N := HomotopyCategory.mk (L.hom.app _ (P.app _ v)))
      (HomotopyCategory.homMk e.toTruncated) := by
    have h := adj.homotopyCategoryAdjunction.isUniversalArrowTo_unit
      (HomotopyCategory.mk (P.app _ v))
    refine (congrArg (fun d => Functor.IsUniversalArrowTo (HoCat.functor (underlyingFunctor hf))
      (M := HomotopyCategory.mk (P.app _ v)) (N := HomotopyCategory.mk (L.hom.app _ (P.app _ v)))
      (HomotopyCategory.homMk d)) ?_).mpr h
    exact Truncated.Edge.ext (HoCat.component_whiskerRight adj.unit P v)
  obtain ⟨τ, τ₂, τ₀, τ₁⟩ := hu
  obtain ⟨d₀, -, d₂⟩ := prism_side_corners τ
  rw [τ₁, τ₂] at d₀
  rw [τ₁, τ₀] at d₂
  let t' : SSet.Edge (x.app _ v) (P.app _ v).1 := MapEdge.component t ht.1.ι₀_eq ht.1.ι₁_eq v
  have hlift : (homotopyIndex D.proj).IsHomLift (FinPtd.fold.{w} n) (edgeClass D t') := by
    refine isHomLift_homMk (projNerve D) t' _ ?_
    refine (SSet.yonedaEquiv_comp _ _).symm.trans ?_
    rw [Category.assoc]
    refine (congrArg (fun h => SSet.yonedaEquiv (lift _ _ ≫ h)) ht.2.1).trans ?_
    rw [lift_snd_assoc, Category.id_comp, Equiv.apply_symm_apply]
    rfl
  have hi : (e.map (underlying D.proj).ι).edge = SSet.yonedaEquiv (lift (SSet.const v) (𝟙 Δ[1]) ≫
      (P ▷ Δ[1] ≫ adj.unit) ≫ (underlying D.proj).ι) := rfl
  let e' : SSet.Edge (x.app _ v) (f.app _ (L.hom.app _ (P.app _ v)).1) :=
    SSet.Edge.mk (SSet.yonedaEquiv (lift (SSet.const v) (𝟙 Δ[1]) ≫ u))
      ((δ_one_component _ _).trans (by rw [d₀, ht.1.ι₀_eq]))
      ((δ_zero_component _ _).trans (by
        rw [d₂, ← δ_zero_component, ← hi]
        exact (e.map (underlying D.proj).ι).tgt_eq))
  have hc : edgeClass D t' ≫ edgeClass D (e.map (underlying D.proj).ι) = edgeClass D e' :=
    (TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨SSet.Edge.CompStruct.mk
      (SSet.yonedaEquiv (lift (SSet.const v) (𝟙 Δ[2]) ≫ τ))
      ((prism_side_component τ v 2).trans (by rw [τ₂]; rfl))
      ((prism_side_component τ v 0).trans (by rw [τ₀]; exact hi.symm))
      ((prism_side_component τ v 1).trans (by rw [τ₁]; rfl))⟩
  exact ⟨e', rfl, fun m ψ hψ => (congrArg (fun g => IsUniversalOver (homotopyIndex D.proj)
    (homotopyIndex C.proj) (Truncated.mapHomotopyCategory ((truncation 2).map f))
    (FinPtd.fold.{w} n) ψ (y := HomotopyCategory.mk (L.hom.app _ (P.app _ v)).1) g) hc).mp
      (isUniversalOver_of_underlying hf t' (ht.2.2 v) hlift e he ψ hψ)⟩

end SymmetricMonoidal

variable {k : Type u} [Field k] [CharZero k] {X V : Prestack k} {φ : X ⟶ V} {K : SSet.{u + 1}}

/-- **The tensor product followed by the left adjoint of a pullback** is a universal
transformation. -/
theorem exists_isUniversalTransformation_pushed (hφ : Prestack.IsUniversallyLeftAdjointable φ)
    {r : ℕ} {F : Fin r → (K ⟶ (Prestack.QCoh X : SSet.{u + 1}))} {x pr P t}
    (h : IsPointwiseTensorOf (Prestack.qcohProj X) F x pr P t) :
    ∃ l : (Prestack.QCoh X : SSet.{u + 1}) ⟶ Prestack.QCoh V, SSet.PreservesSmallColimits.{u} l ∧
      ∃ u, IsUniversalTransformation (p := moduleFamilyProj k)
        (k := Prestack.dgPoints.algebra X) (y := Prestack.dgPoints.algebra V)
        (fun i => F i ≫ (Prestack.QCoh X).ι) ((P ≫ l) ≫ (Prestack.QCoh V).ι)
        (Prestack.dgPointsMap φ) (Prestack.dgPointsMap_algebra φ) x pr u := by
  obtain ⟨hV, hX, hf, ⟨l, ⟨adj⟩⟩, -⟩ := hasLinearLeftAdjoint_pullback hφ
  let C : SymmetricMonoidalInfinityCategory.{u + 1} := ⟨_, Prestack.qcohProj V, hV⟩
  let D : SymmetricMonoidalInfinityCategory.{u + 1} := ⟨_, Prestack.qcohProj X, hX⟩
  have : Quasicategory (Prestack.QCohTensor X : SSet.{u + 1}) := Operators.quasicategory_total D
  have := (underlyingQCat D).property
  have := (underlyingQCat C).property
  have η₀ : ι₀ ≫ P ▷ Δ[1] ≫ adj.unit = P := by
    rw [ι₀_comp_assoc, adj.ι₀_unit]
    exact Category.comp_id P
  have η₁ : ι₁ ≫ P ▷ Δ[1] ≫ adj.unit = (P ≫ l.hom) ≫ (underlyingFunctor hf).hom := by
    rw [ι₁_comp_assoc, adj.ι₁_unit]
    exact (Category.assoc _ _ _).symm
  obtain ⟨u, hu, u₀, u₁⟩ := exists_isCompositeTransformation t
    ((P ▷ Δ[1] ≫ adj.unit) ≫ (Prestack.QCoh X).ι)
    (h.2.1.ι₁_eq.trans ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ (Prestack.QCoh X).ι) η₀)).symm)
  have e₂ := underlyingMap_ι (Prestack.pullback φ) (Prestack.pullback_proj _)
  have u₁' : ι₁ ≫ u = ((P ≫ l.hom) ≫ (Prestack.QCoh V).ι) ≫ sectionsPullback (moduleFamilyProj k)
      (Prestack.dgPointsMap φ) (Prestack.dgPointsMap_algebra φ) := by
    rw [LanglandsTheory.sectionsPullback_dgPointsMap]
    exact u₁.trans ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (Prestack.QCoh X).ι) η₁).trans
      ((Category.assoc _ _ _).trans (((P ≫ l.hom) ≫= e₂).trans (Category.assoc _ _ _).symm))))
  have u₀' : ι₀ ≫ u = x := u₀.trans h.2.1.ι₀_eq
  refine ⟨l.hom, preservesSmallColimits_of_adjunction adj, u, h.1.ι₀_proj, h.1.ι₁_proj,
    h.1.isCoCartesian, u₀', u₁', ?_, fun v => ?_⟩
  · exact isCompositeTransformation_over (b := P ▷ Δ[1] ≫ adj.unit) hu h.2.1.over
  · obtain ⟨e, he, hu⟩ := exists_isUniversalOver_of_adjunction (C := C) (D := D) hf adj h.2 hu v
    have key : ∀ R (hR : R = sectionsPullback (moduleFamilyProj k)
        (Prestack.dgPointsMap φ) (Prestack.dgPointsMap_algebra φ))
        (e : SSet.Edge (x.app _ v) (R.app _ (l.hom.app _ (P.app _ v)).1)),
        e.edge = SSet.yonedaEquiv (lift (SSet.const v) (𝟙 Δ[1]) ≫ u) →
        IsUniversalOver (sectionsIndex (moduleFamilyProj k) _)
          (sectionsIndex (moduleFamilyProj k) _)
          (Truncated.mapHomotopyCategory ((truncation 2).map R)) (FinPtd.fold.{u + 1} r) (𝟙 _)
          (y := Truncated.HomotopyCategory.mk (l.hom.app _ (P.app _ v)).1)
          (Truncated.HomotopyCategory.homMk e.toTruncated) →
        IsUniversalOver (sectionsIndex (moduleFamilyProj k) _)
          (sectionsIndex (moduleFamilyProj k) _)
          (sectionsFunctor (moduleFamilyProj k) (Prestack.dgPointsMap φ)
            (Prestack.dgPointsMap_algebra φ)) (FinPtd.fold.{u + 1} r) (𝟙 _)
          (y := Truncated.HomotopyCategory.mk (l.hom.app _ (P.app _ v)).1)
          (Truncated.HomotopyCategory.homMk (MapEdge.component u u₀' u₁' v).toTruncated) := by
      rintro _ rfl e he h
      rwa [show MapEdge.component u u₀' u₁' v = e from SSet.Edge.ext he.symm]
    exact key _ (LanglandsTheory.sectionsPullback_dgPointsMap _).symm e he
      (hu (𝟙 _) fun i => ⟨i, rfl⟩)

/-- **Universal transformations out of tuples with constant members** but for one that preserves
small colimits have values that preserve them. -/
theorem exists_isUniversalTransformation_of_constant
    (hφ : Prestack.IsUniversallyLeftAdjointable φ) {r : ℕ}
    {F : Fin r → (K ⟶ (Prestack.QCoh X : SSet.{u + 1}))} (i : Fin r)
    (hi : SSet.PreservesSmallColimits.{u} (F i))
    (hF : ∀ j ≠ i, ∃ y, AreNaturallyEquivalent (F j) (SSet.const y)) :
    ∃ N : K ⟶ (Prestack.QCoh V : SSet.{u + 1}), SSet.PreservesSmallColimits.{u} N ∧ ∃ x pr u,
      IsUniversalTransformation (p := moduleFamilyProj k) (k := Prestack.dgPoints.algebra X)
        (y := Prestack.dgPoints.algebra V) (fun i => F i ≫ (Prestack.QCoh X).ι)
        (N ≫ (Prestack.QCoh V).ι) (Prestack.dgPointsMap φ) (Prestack.dgPointsMap_algebra φ) x pr
        u := by
  have := quasicategory_dgAlgebra k
  have hX := Prestack.isSymmetricMonoidal_qcohProj (isCoCartesianFamily_moduleFamilyProj k) X
  obtain ⟨x, pr, P, t, h⟩ := exists_isPointwiseTensorOf (Prestack.qcohProj X) F
  obtain ⟨l, hl, u, hu⟩ := exists_isUniversalTransformation_pushed hφ h
  exact ⟨P ≫ l, PresentableObj.preservesSmallColimits_comp
    (preservesSmallColimits_of_isPointwiseTensorOf
      (Prestack.isCompatibleWithColimitsOfShape_qcohProj_field X) h i hi hF) hl, x, pr, u, hu⟩

end SatakeTheory
