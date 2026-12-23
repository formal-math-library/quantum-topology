import Canon.Lemmas.RingTheory.UnramifiedProjectiveDimension
import Canon.Lemmas.SatakeTheory.MainEquivalence.FiniteFamilies.Proofs.AtlasDuals
import Canon.Lemmas.SatakeTheory.MainEquivalence.FiniteFamilies.Proofs.AvoidingCharts
import Canon.Lemmas.SatakeTheory.MainEquivalence.FiniteFamilies.Proofs.ChartDuals
import Canon.Lemmas.SatakeTheory.MainEquivalence.FiniteFamilies.Proofs.Coproducts
import Canon.Lemmas.SatakeTheory.MainEquivalence.FiniteFamilies.Proofs.PointAtlas

/-!
# Finite families

The direct image of a finite family of codimension at most `n` has a dual in degrees at most `n`,
if the stack is smooth at the members of the family.

## Main result

* `SatakeTheory.MainEquivalence.IsPointModel.hasDualLE_image`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Simplicial Limits Opposite SSet
  DerivedGeometry DerivedGeometry.Prestack InfinityCat LanglandsSpectral
  SatakeTheory.CoarseFunctor

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  (hm : IsCoCartesianFamily (moduleFamilyProj k)) {Y : Prestack k}

/-- The projective dimension of a finite and unramified map of smooth algebras. -/
private theorem hasProjectiveDimensionLE_restrictScalars {k : Type u} [Field k] [IsAlgClosed k]
    {R W Q : CommAlgCat.{u} k} [Algebra.Smooth k R] [Algebra.Smooth k W] (f : R ⟶ W) (i : W ≅ Q)
    (hf : f.hom.toRingHom.Finite) (hf' : f.hom.toRingHom.FormallyUnramified) {n : ℕ}
    (h : ∀ x : W →ₐ[k] k, Module.finrank k (RingHom.ker (x.comp f.hom)).Cotangent ≤
      Module.finrank k (RingHom.ker x).Cotangent + n) :
    HasProjectiveDimensionLE
      ((ModuleCat.restrictScalars (f ≫ i.hom).hom.toRingHom).obj (.of Q Q)) n := by
  let := f.hom.toRingHom.toAlgebra
  have : IsScalarTower k R W := .of_algebraMap_eq' f.hom.comp_algebraMap.symm
  have : Module.Finite R W := hf
  have : Algebra.FormallyUnramified R W := hf'
  have := ModuleCat.hasProjectiveDimensionLE_of_formallyUnramified (k := k) (R := R) (W := W) h
  exact hasProjectiveDimensionLT_of_iso (X := ModuleCat.of R W) (LinearEquiv.toModuleIso
    (X₂ := (ModuleCat.restrictScalars (f ≫ i.hom).hom.toRingHom).obj (.of Q Q))
    { __ := CommAlgCat.algEquivOfIso i, map_smul' := fun r w ↦ map_mul i.hom.hom (f.hom r) w }) _

namespace IsPointModel

variable {T : Type (u + 1)} [Category.{u} T] {a : T ⥤ CommAlgCat.{u} k}
  {Φ : Over.mk (nerveMap a ≫ animatedAlgebras.ofAlgebraFunctor k) ⟶ Y.obj} (hΦ : IsPointModel Φ)
  (hY : IsArtinStack Y) (hl : IsLocallyAlmostOfFiniteType Y) {U : T} {F : AffineFamily Y (a.obj U)}
  (hF : ∃ e : Edge ((Prestack.Hom.points F.map).app _ F.point) (modelPoint Φ U).pt,
    IsInvertibleEdge e)
  (hU : ∀ w, Algebra.FiniteType k (a.obj w) →
    ∃ c : BinaryCofan U w, Nonempty (IsColimit c) ∧ (a.map c.inr).hom.toRingHom.Finite)

include hΦ hY hl hF hU

/-- **Finite families of codimension at most `n`**: if the stack is smooth at the members, the
direct image has a dual in degrees at most `n`. -/
theorem hasDualLE_image [IsAlgClosed k] [Algebra.Smooth k (a.obj U)]
    (h₀ : ∀ x : DiscretePoint Y.proj, x.R = .of k k → Nonempty (Edge (modelPoint Φ U).pt x.pt) →
      ∃ y : DiscretePoint Y.proj, IsSmoothPoint Y y.pt ∧ Algebra.Smooth k y.R ∧
        Nonempty (Edge y.pt x.pt))
    (h₁ : ∀ {w} {c : BinaryCofan U w}, IsColimit c →
      (a.map c.inr).hom.toRingHom.FormallyUnramified) {n : ℕ}
    (h₂ : ∀ {w} {c : BinaryCofan U w}, IsColimit c → Algebra.FiniteType k (a.obj w) →
      ∀ x : a.obj c.pt →ₐ[k] k,
        Module.finrank k (RingHom.ker (x.comp (a.map c.inr).hom)).Cotangent ≤
          Module.finrank k (RingHom.ker x).Cotangent + n) : HasDualLE hm n F.image := by
  have := animatedAlgebras.quasicategory k
  have : Quasicategory Y.points := quasicategory_of_leftFibrations Y.2
  refine hasDualLE_of_isSmoothAtlas hm hY (y := fun y : {y // IsSmoothPoint Y y ∧
    HasDualLE hm n ((hoPull (pointSlice.toBase _ y)).obj F.image)} ↦ y.1)
    (isSmoothAtlas_of_forall_point hl (fun y ↦ y.2.1) fun x hx ↦ ?_) fun y ↦ y.2.2
  by_cases h : Nonempty (Edge (modelPoint Φ U).pt x.pt)
  · obtain ⟨y, hy, hs, ⟨f⟩⟩ := h₀ x hx h
    obtain ⟨w, g, hg⟩ := hΦ.exists_edge y
    obtain ⟨I⟩ := hg.nonempty_invStruct
    let j : a.obj w ≅ y.R := ⟨DiscretePoint.hom (x := modelPoint Φ w) g,
      DiscretePoint.hom (x := y) (y := modelPoint Φ w) I.inv,
      (DiscretePoint.hom_comp (x := modelPoint Φ w) (y := y) (z := modelPoint Φ w) I.homInvId).trans
        (DiscretePoint.hom_id _),
      (DiscretePoint.hom_comp (x := y) (y := modelPoint Φ w) (z := y) I.invHomId).trans
        (DiscretePoint.hom_id _)⟩
    have : IsIso (DiscretePoint.hom (x := y) (y := modelPoint Φ w) I.inv) := j.isIso_inv
    have hw := hy.of_isInvertibleEdge I.inv
      (DiscretePoint.isInvertibleEdge Y.2 (x := y) (y := modelPoint Φ w) I.inv)
    have : Algebra.Smooth k (a.obj w) := .of_equiv (CommAlgCat.algEquivOfIso j.symm)
    have : Algebra.Smooth k (modelPoint Φ w).R := this
    obtain ⟨c, ⟨hc⟩, hfin⟩ := hU w inferInstance
    obtain ⟨_, q, e, i, hq, he⟩ := hΦ.exists_isStronglyInitial hF hw hc
    obtain ⟨f', -⟩ := DiscretePoint.exists_comp Y.2 (x := modelPoint Φ w) (y := y) (z := x) g f
    refine ⟨⟨(modelPoint Φ w).pt, hw, F.hasDualLE_hoPull_image hm hY.2.1 (modelPoint Φ w) hq e
      ?_ ?_⟩, ⟨f'⟩⟩
    · rw [he]
      exact (RingHom.Finite.of_surjective _ (CommAlgCat.algEquivOfIso i).surjective).comp hfin
    · rw [he]
      exact hasProjectiveDimensionLE_restrictScalars (R := a.obj w) _ i hfin (h₁ hc)
        (h₂ hc inferInstance)
  · obtain ⟨y, hy, hy', h⟩ := exists_isZero hΦ hY hl hF hU hx (not_nonempty_iff.1 h)
    exact ⟨⟨y, hy, hasDualLE_of_isZero h⟩, hy'⟩

end IsPointModel

end SatakeTheory.MainEquivalence
