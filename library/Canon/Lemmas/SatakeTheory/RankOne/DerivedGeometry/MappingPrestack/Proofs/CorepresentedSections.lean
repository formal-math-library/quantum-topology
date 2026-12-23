import Canon.Lemmas.DerivedGeometry.Postnikov.Proofs.CorepresentedLocal
import Canon.Lemmas.DerivedGeometry.Sieves.SliceIdentity
import Canon.Lemmas.SatakeTheory.RankOne.InfinityCat.Proofs.StrictArrowSections

/-!
# Sections of an affine prestack over a strict diagram of algebras

When dg algebras model animated algebras, the affine prestack of the animated algebra of a
semifree algebra `R` has as its dg points the arrows out of `R`.  So over a strict diagram `G` of
semifree algebras its sections are those of the nerve relative to the mapping objects from `R`
to the values of `G`.

## Main results

* `DerivedGeometry.Prestack.exists_dgPoints_slice`: the dg points are the arrows out of `R`.
* `DerivedGeometry.Prestack.exists_corepresentedSections`: sections over a strict diagram.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open InfinityCat InfinityCat.LeftLocalization
open InfinityCat.Monadicity (valueIncl objVertex)
open CoherentNerve (vertexOf nerveToCoherent StrictArrows)
open SatakeTheory.RankOne.CoherentNerve (homsFrom)

noncomputable section

namespace SatakeTheory.RankOne.DerivedGeometry.Prestack

open SatakeTheory.RankOne _root_.DerivedGeometry _root_.DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] [Algebra ℚ k] (hT : InfinityCat.IsEquivalence (toAnimated k))

include hT

/-- **The dg points of an affine prestack are the arrows out of its algebra.** -/
theorem exists_dgPoints_slice (a : (DGAlgebra k : SSet.{u + 1}) _⦋0⦌) :
    ∃ (φ : slice a ⟶ (dgPoints (Spec ((toAnimated k).app _ a)) : SSet.{u + 1}))
      (hφ : φ ≫ dgPoints.algebra _ = sliceEnd a),
      ∀ {B : SSet.{u + 1}} (q : B ⟶ DGAlgebra k),
        HigherCat.IsWeakEquivalence (mapOver.postcomp q φ hφ) := by
  have := quasicategory_dgAlgebra k
  have := animatedAlgebras.quasicategory k
  let A := (toAnimated k).app _ a
  have sq := isPullback_dgPoints (Spec A)
  have hP : SSet.leftFibrations (dgPoints.algebra (Spec A)) :=
    MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.rlp) sq (Spec A).2
  obtain ⟨y, hy₁, hy₂⟩ : ∃ y : (dgPoints (Spec A) : SSet.{u + 1}) _⦋0⦌,
      y.1.1 = Spec.identityPoint A ∧ (dgPoints.algebra (Spec A)).app _ y = a := by
    let c := sq.lift (SSet.const (X := (Δ[0] : SSet.{u + 1})) (Spec.identityPoint A)) (SSet.const a)
      (by rw [SSet.const_comp, SSet.const_comp]
          exact congrArg SSet.const (Spec.proj_identityPoint A))
    refine ⟨SSet.yonedaEquiv c, ?_, ?_⟩
    · have h := congrArg SSet.yonedaEquiv (sq.lift_fst
        (SSet.const (X := (Δ[0] : SSet.{u + 1})) (Spec.identityPoint A)) (SSet.const a)
        (by rw [SSet.const_comp, SSet.const_comp]
            exact congrArg SSet.const (Spec.proj_identityPoint A)))
      rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const] at h
      exact h
    · rw [← SSet.yonedaEquiv_comp, sq.lift_snd, SSet.yonedaEquiv_const]
  have hy : IsStronglyInitial y :=
    isStronglyInitial_dgPoint_of_point hT (Spec A) (hy₁ ▸ HomInitial.isStronglyInitial_identity A)
  have hv := isStronglyInitial_identityArrow a
  have hv₁ := sliceEnd_identityArrow a
  have hQ : SSet.leftFibrations (sliceEnd a) := leftFibrations_sliceEnd a
  obtain ⟨φ, hφ, hφv⟩ := SSet.leftFibrations.exists_map_of_isStronglyInitial hP
    (sliceEnd a) hv y (hy₂.trans hv₁.symm)
  obtain ⟨ψ, hψ, hψy⟩ := SSet.leftFibrations.exists_map_of_isStronglyInitial hQ
    (dgPoints.algebra (Spec A)) hy (identityArrow a) (hv₁.trans hy₂.symm)
  obtain ⟨Φ, hΦ₀, hΦ₁, hΦ⟩ := SSet.leftFibrations.exists_homotopy_of_isStronglyInitial hQ hv
    (φ ≫ ψ) (𝟙 _) (by rw [Category.assoc, hψ, hφ, Category.id_comp])
    ((congrArg (ψ.app _) hφv).trans hψy)
  obtain ⟨Ψ, hΨ₀, hΨ₁, hΨ⟩ := SSet.leftFibrations.exists_homotopy_of_isStronglyInitial hP hy
    (𝟙 _) (ψ ≫ φ) (by rw [Category.assoc, hφ, hψ, Category.id_comp])
    ((congrArg (φ.app _) hψy).trans hφv).symm
  exact ⟨φ, hφ, fun q => mapOver.isWeakEquivalence_postcomp q φ hφ ψ hψ Φ hΦ₀ hΦ₁
    (hΦ.trans (by rw [Category.assoc, hψ, hφ])) Ψ hΨ₀ hΨ₁
    (hΨ.trans (by rw [Category.id_comp]))⟩

variable {I : Type (u + 1)} [SmallCategory I]

/-- **Sections of an affine prestack over a strict diagram.**  The nerve relative to the mapping
objects out of `R` maps to the affine prestack of `R` over the diagram, and gives its sections. -/
theorem exists_corepresentedSections (R : (semifreeAlgebras k).Obj)
    (G : I ⥤ (semifreeAlgebras k).Obj) :
    ∃ (Φ : Export.relativeNerve (G ⋙ homsFrom R) ⟶
        Limits.pullback (Spec ((toAnimated k).app _ (CoherentNerve.vertexOf R))).proj
          (nerveToCoherent G ≫ toAnimated k))
      (hΦ : Φ ≫ Limits.pullback.snd _ _ = Export.relativeNerve.proj _),
      ∀ {K : SSet.{u + 1}} (p : K ⟶ nerve I),
        HigherCat.IsWeakEquivalence (mapOver.postcomp p Φ hΦ) := by
  have := quasicategory_dgAlgebra k
  have := animatedAlgebras.quasicategory k
  have : ∀ X Y : (semifreeAlgebras k).Obj, SSet.KanComplex (SimplicialCategory.sHom X Y) :=
    fun X Y => kanComplex_mapsUnderForms Y.1 X.2
  let Sp := Spec ((toAnimated k).app _ (CoherentNerve.vertexOf R))
  obtain ⟨φ, hφ, hpts⟩ := exists_dgPoints_slice hT (CoherentNerve.vertexOf R)
  let S := CoherentNerve.StrictArrows.corepresented R G
  let tY : (dgPoints Sp : SSet.{u + 1}) ⟶ Sp.points := (dgPoints Sp).ι ≫ fst _ _
  have sq : IsPullback tY (dgPoints.algebra Sp) Sp.proj (toAnimated k) := isPullback_dgPoints Sp
  have hw : (S.toSlice ≫ φ ≫ tY) ≫ Sp.proj =
      Export.relativeNerve.proj _ ≫ nerveToCoherent G ≫ toAnimated k := by
    refine (Category.assoc _ _ _).trans ((congrArg (S.toSlice ≫ ·)
      ((Category.assoc _ _ _).trans ((congrArg (φ ≫ ·) sq.w).trans
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ toAnimated k) hφ))))).trans ?_)
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ toAnimated k) S.toSlice_sliceEnd).trans (Category.assoc _ _ _))
  let Φ := Limits.pullback.lift (S.toSlice ≫ φ ≫ tY) (Export.relativeNerve.proj _) hw
  refine ⟨Φ, Limits.pullback.lift_snd _ _ _, fun p => ?_⟩
  have hP : ∀ i, SSet.KanComplex ((G ⋙ homsFrom R).obj i) := fun i =>
    (SSet.Ulift.kanComplex_iff _).2 (kanComplex_mapsUnderForms (G.obj i).1 R.2)
  refine mapOver.isWeakEquivalence_postcomp_of_fibrewise p
    (InfinityCat.Monadicity.leftFibrations_proj _ hP)
    (MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.rlp)
      (IsPullback.of_hasPullback _ _) Sp.2) _ _ fun s => ?_
  obtain ⟨i, hi⟩ : ∃ i, objVertex i = p.app _ s := ⟨_, ComposableArrows.ext₀ rfl⟩
  rw [← hi]
  let v := CoherentNerve.vertexOf (G.obj i)
  have hc : SSet.const (X := Δ[0]) (objVertex i) ≫ nerveToCoherent G ≫ toAnimated k =
      SSet.const (X := Δ[0]) v ≫ toAnimated k := by
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ toAnimated k)
      ((SSet.const_comp _ _).trans
        (congrArg SSet.const (CoherentNerve.nerveToCoherent_objVertex G i))))
  let e : Limits.pullback (Limits.pullback.snd Sp.proj (nerveToCoherent G ≫ toAnimated k))
      (SSet.const (X := Δ[0]) (objVertex i)) ≅
      Limits.pullback Sp.proj (SSet.const (X := Δ[0]) v ≫ toAnimated k) :=
    pullbackLeftPullbackSndIso _ _ _ ≪≫ Limits.pullback.congrHom rfl hc
  have he : e.hom ≫ Limits.pullback.fst _ _ = Limits.pullback.fst _ _ ≫ Limits.pullback.fst _ _ :=
    (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((Limits.pullback.lift_fst _ _ _).trans
      (Category.comp_id _))).trans (pullbackLeftPullbackSndIso_hom_fst _ _ _))
  let j := (InfinityCat.Monadicity.isPullback_valueIncl (G ⋙ homsFrom R) i).isoPullback
  refine HigherCat.IsWeakEquivalence.of_comp_left
    (HigherCat.isWeakEquivalence_of_isIso j.hom) ?_
  refine HigherCat.IsWeakEquivalence.of_comp_right
    (HigherCat.isWeakEquivalence_of_isIso e.hom) ?_
  -- the three steps on the fibre
  let φ₁ : (G ⋙ homsFrom R).obj i ⟶
      Limits.pullback (sliceEnd (CoherentNerve.vertexOf R)) (SSet.const (X := Δ[0]) v) :=
    Limits.pullback.lift (valueIncl _ i ≫ S.toSlice) (SSet.stdSimplex.isTerminalObj₀.from _) (by
      rw [Category.assoc, S.toSlice_sliceEnd, ← Category.assoc,
        InfinityCat.Monadicity.valueIncl_proj, SSet.const_comp,
        CoherentNerve.nerveToCoherent_objVertex, SSet.comp_const])
  have h₁ : HigherCat.IsWeakEquivalence φ₁ :=
    S.isWeakEquivalence_toSlice_fibre i (HigherCat.isWeakEquivalence_id _) φ₁
      (Limits.pullback.lift_fst _ _ _)
  let φ₂ := Limits.pullback.map (sliceEnd (CoherentNerve.vertexOf R)) (SSet.const (X := Δ[0]) v)
    (dgPoints.algebra Sp)
    (SSet.const v) φ (𝟙 _) (𝟙 _) ((Category.comp_id _).trans hφ.symm)
    ((Category.comp_id _).trans (Category.id_comp _).symm)
  have h₂ : HigherCat.IsWeakEquivalence φ₂ :=
    HigherCat.IsWeakEquivalence.of_comp_left
      (HigherCat.isWeakEquivalence_of_isIso (mapOver.pointIso (sliceEnd (CoherentNerve.vertexOf R))
        v).hom)
      (mapOver.pointIso_hom_naturality v φ hφ ▸
        (hpts _).comp (HigherCat.isWeakEquivalence_of_isIso
          (mapOver.pointIso (dgPoints.algebra Sp) v).hom))
  let ε := ((IsPullback.of_hasPullback (dgPoints.algebra Sp)
    (SSet.const (X := Δ[0]) v)).flip.paste_vert sq.flip).flip.isoPullback
  refine Eq.mpr (congrArg HigherCat.IsWeakEquivalence ?_)
    ((h₁.comp h₂).comp (HigherCat.isWeakEquivalence_of_isIso ε.hom))
  refine Limits.pullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  refine Eq.trans (b := valueIncl (G ⋙ homsFrom R) i ≫ S.toSlice ≫ φ ≫ tY) ?_ (Eq.symm ?_)
  · refine (Category.assoc _ _ _).trans ((congrArg (j.hom ≫ ·) ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) he).trans (((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
        (Limits.pullback.lift_fst _ _ _))).trans ((Category.assoc _ _ _).trans
          (congrArg (_ ≫ ·) (Limits.pullback.lift_fst _ _ _))))))).trans ?_)
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ (S.toSlice ≫ φ ≫ tY))
      (IsPullback.isoPullback_hom_fst _))
  · refine (Category.assoc _ _ _).trans ((congrArg ((φ₁ ≫ φ₂) ≫ ·)
      (IsPullback.isoPullback_hom_fst _)).trans ?_)
    refine (Category.assoc _ _ _).trans ((congrArg (φ₁ ≫ ·) (((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ tY) (Limits.pullback.lift_fst _ _ _))).trans (Category.assoc _ _ _))).trans ?_)
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ (φ ≫ tY)) (Limits.pullback.lift_fst _ _ _)).trans (Category.assoc _ _ _))

end SatakeTheory.RankOne.DerivedGeometry.Prestack

end
