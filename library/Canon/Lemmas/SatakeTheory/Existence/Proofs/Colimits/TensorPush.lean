import Canon.Lemmas.LanglandsTheory.Family.Proofs.DGPointPushes
import Canon.Lemmas.SatakeTheory.GivenTransport.SpaceTransformation
import Canon.Lemmas.SatakeTheory.HeckeAssembly.UniversalRestrict

/-!
# Tensor products followed by a left adjoint of pullback as universal transformations

Let a symmetric monoidal functor have a left adjoint on the underlying infinity-categories.  The
tensor product of functors followed by the unit is universal among the maps from their tuple to
images.  So the tensor product of sheaves on the source of a map of prestacks, followed by the left
adjoint of pullback, comes with a universal transformation of sections along the dg points.

## Main results

* `SatakeTheory.exists_universal_of_adjunction`
* `SatakeTheory.exists_isUniversalTransformation_push`
-/

universe w u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet InfinityCat
  InfinityCat.Operators DerivedGeometry LanglandsSpectral SymmetricMonoidalInfinityCategory

noncomputable section

namespace SatakeTheory

/-- **Tensor products followed by units are universal** among the maps from a tuple to images
under a symmetric monoidal functor. -/
theorem exists_universal_of_adjunction {C D : SymmetricMonoidalInfinityCategory.{w}}
    {f : C.total ⟶ D.total} (hf : IsSymmetricMonoidalFunctor C D f)
    {l : underlyingQCat D ⟶ underlyingQCat C}
    (adj : InfinityCat.Adjunction l (underlyingFunctor hf))
    {L : SSet.{w}} {n : ℕ} {x : L ⟶ D.total} {b : L ⟶ (underlying D.proj : SSet.{w})}
    {t : L ⊗ Δ[1] ⟶ D.total} (ht : IsTensorTransformation D.proj n x b t) :
    ∃ (u : L ⊗ Δ[1] ⟶ D.total) (u₀ : ι₀ ≫ u = x)
      (u₁ : ι₁ ≫ u = ((b ≫ l.hom) ≫ (underlying C.proj).ι) ≫ f),
      u ≫ D.proj = snd _ _ ≫ SSet.yonedaEquiv.symm (NFin.fold n).edge ∧
      ∀ v : L _⦋0⦌, IsUniversalOver (homotopyIndex D.proj) (homotopyIndex C.proj)
        (Truncated.mapHomotopyCategory ((truncation 2).map f)) (FinPtd.fold.{w} n) (𝟙 _)
        (y := Truncated.HomotopyCategory.mk (((b ≫ l.hom) ≫ (underlying C.proj).ι).app _ v))
        (edgeClass D (MapEdge.component u u₀ u₁ v)) := by
  have := D.isSymmetricMonoidal.isCoCartesianFibration.1
  let ι := (underlying D.proj).ι
  let η : L ⊗ Δ[1] ⟶ (underlying D.proj : SSet.{w}) := b ▷ Δ[1] ≫ adj.unit
  have η₀ : ι₀ ≫ η = b := by
    rw [ι₀_comp_assoc, adj.ι₀_unit]
    exact Category.comp_id b
  have η₁ : ι₁ ≫ η = (b ≫ l.hom) ≫ (underlyingFunctor hf).hom := by
    rw [ι₁_comp_assoc, adj.ι₁_unit, Category.assoc]
  have hι : (underlyingFunctor hf).hom ≫ ι = (underlying C.proj).ι ≫ f := underlyingMap_ι f hf.1
  obtain ⟨τ, τ₂, τ₀, hτ⟩ := exists_prism_over (q := D.proj) t (η ≫ ι)
    (by rw [ht.1.ι₁_eq, ← Category.assoc, η₀])
    (snd _ _ ≫ SSet.yonedaEquiv.symm (Edge.CompStruct.compId (NFin.fold n)).simplex)
    (by rw [prism_face, (Edge.CompStruct.compId _).d₂, ht.1.over])
    (by
      rw [prism_face, (Edge.CompStruct.compId _).d₀, Category.assoc, fibre_ι_comp, SSet.comp_const,
        Edge.id_edge, (SSet.yonedaEquiv.symm_apply_eq.2 (congrArg (fun θ : ⦋1⦌ ⟶ ⦋0⦌ =>
          NFin.map θ.op (NFin.pt 1)) (Subsingleton.elim _ _)) :
          SSet.yonedaEquiv.symm (NFin.σ 0 (NFin.pt 1)) = SSet.const (NFin.pt 1)), SSet.comp_const])
  obtain ⟨d₀, -, d₂⟩ := prism_side_corners τ
  rw [τ₂] at d₀
  rw [τ₀] at d₂
  refine ⟨L ◁ stdSimplex.δ 1 ≫ τ, d₀.trans ht.1.ι₀_eq, d₂.trans ?_, ?_, fun v => ?_⟩
  · rw [← Category.assoc, η₁, Category.assoc, hι, Category.assoc, Category.assoc, Category.assoc]
  · rw [prism_side_comp hτ 1, (Edge.CompStruct.compId _).d₁]
  · let M := b.app _ v
    let t' : SSet.Edge (x.app _ v) M.1 := MapEdge.component t ht.1.ι₀_eq ht.1.ι₁_eq v
    let e : SSet.Edge M ((underlyingFunctor hf).hom.app _ ((b ≫ l.hom).app _ v)) :=
      MapEdge.component η η₀ η₁ v
    have hη : Truncated.HomotopyCategory.homMk e.toTruncated =
        adj.homotopyCategoryAdjunction.unit.app (Truncated.HomotopyCategory.mk M) :=
      congrArg (fun d => Truncated.HomotopyCategory.homMk d)
        (Truncated.Edge.ext (HoCat.component_whiskerRight adj.unit b v))
    have he : (HoCat.functor (underlyingFunctor hf)).IsUniversalArrowTo
        (M := Truncated.HomotopyCategory.mk M)
        (N := Truncated.HomotopyCategory.mk ((b ≫ l.hom).app _ v))
        (Truncated.HomotopyCategory.homMk e.toTruncated) :=
      (congrArg (fun t => (HoCat.functor (underlyingFunctor hf)).IsUniversalArrowTo
        (M := Truncated.HomotopyCategory.mk M)
        (N := Truncated.HomotopyCategory.mk ((b ≫ l.hom).app _ v)) t) hη).mpr
        (adj.homotopyCategoryAdjunction.isUniversalArrowTo_unit _)
    have hlift : (homotopyIndex D.proj).IsHomLift (FinPtd.fold.{w} n) (edgeClass D t') := by
      refine isHomLift_homMk (projNerve D) t' _ ?_
      refine (SSet.yonedaEquiv_comp _ _).symm.trans ?_
      rw [Category.assoc]
      refine (congrArg (fun h => SSet.yonedaEquiv (lift _ _ ≫ h)) ht.2.1).trans ?_
      rw [lift_snd_assoc, Category.id_comp, Equiv.apply_symm_apply]
      rfl
    have hu := isUniversalOver_of_underlying hf t' (ht.2.2 v) hlift e he (𝟙 _) fun i => ⟨i, rfl⟩
    have hc : ∀ (u₀ : ι₀ ≫ L ◁ stdSimplex.δ 1 ≫ τ = x)
        (u₁ : ι₁ ≫ L ◁ stdSimplex.δ 1 ≫ τ = ((b ≫ l.hom) ≫ (underlying C.proj).ι) ≫ f),
        edgeClass D t' ≫ edgeClass D (e.map ι) = edgeClass D (MapEdge.component _ u₀ u₁ v) :=
      fun _ _ => (TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨SSet.Edge.CompStruct.mk
        (SSet.yonedaEquiv (lift (SSet.const v) (𝟙 Δ[2]) ≫ τ))
        ((prism_side_component τ v 2).trans (by rw [τ₂]; rfl))
        ((prism_side_component τ v 0).trans (by rw [τ₀]; rfl)) (prism_side_component τ v 1)⟩
    exact (congrArg (fun g => IsUniversalOver (homotopyIndex D.proj) (homotopyIndex C.proj)
      (Truncated.mapHomotopyCategory ((truncation 2).map f)) (FinPtd.fold.{w} n) (𝟙 _)
      (y := Truncated.HomotopyCategory.mk (((b ≫ l.hom) ≫ (underlying C.proj).ι).app _ v)) g)
        (hc _ _)).mp hu

variable {k : Type u} [Field k] [CharZero k] {X V : Prestack k} {φ : X ⟶ V} {L : SSet.{u + 1}}

/-- Pulled back sheaves as pulled back sections along the dg points. -/
theorem underlyingPullback_ι (φ : X ⟶ V) (s : L ⟶ (Prestack.QCoh V : SSet.{u + 1})) :
    (s ≫ Prestack.underlyingPullback φ) ≫ (Prestack.QCoh X).ι =
      (s ≫ (Prestack.QCoh V).ι) ≫ sectionsPullback (moduleFamilyProj k) (Prestack.dgPointsMap φ)
        (Prestack.dgPointsMap_algebra φ) := by
  rw [LanglandsTheory.sectionsPullback_dgPointsMap, Category.assoc, Prestack.underlyingPullback,
    Subcomplex.lift_ι]
  exact (Category.assoc _ _ _).symm

variable
  {hX : IsSymmetricMonoidal (Prestack.qcohProj X)} {hV : IsSymmetricMonoidal (Prestack.qcohProj V)}
  (hf : IsSymmetricMonoidalFunctor ⟨_, Prestack.qcohProj V, hV⟩ ⟨_, Prestack.qcohProj X, hX⟩
    (Prestack.pullback φ))
  {l : underlyingQCat ⟨_, Prestack.qcohProj X, hX⟩ ⟶ underlyingQCat ⟨_, Prestack.qcohProj V, hV⟩}
  (adj : InfinityCat.Adjunction l (underlyingFunctor hf))

include adj in
/-- **Tensor products followed by units are universal transformations** of sections along the dg
points. -/
theorem exists_isUniversalTransformation_push {r : ℕ}
    {a : Fin r → (L ⟶ (Prestack.QCoh X : SSet.{u + 1}))}
    {x : L ⟶ (Prestack.QCohTensor X : SSet.{u + 1})}
    {pr : Fin r → (L ⊗ Δ[1] ⟶ (Prestack.QCohTensor X : SSet.{u + 1}))}
    {b : L ⟶ (Prestack.QCoh X : SSet.{u + 1})}
    {t : L ⊗ Δ[1] ⟶ (Prestack.QCohTensor X : SSet.{u + 1})}
    (h : IsPointwiseTensorOf (Prestack.qcohProj X) a x pr b t) :
    ∃ u : L ⊗ Δ[1] ⟶ (Prestack.QCohTensor X : SSet.{u + 1}),
      IsUniversalTransformation (p := moduleFamilyProj k) (k := Prestack.dgPoints.algebra X)
        (y := Prestack.dgPoints.algebra V) (fun i => a i ≫ (Prestack.QCoh X).ι)
        ((b ≫ l.hom) ≫ (Prestack.QCoh V).ι) (Prestack.dgPointsMap φ)
        (Prestack.dgPointsMap_algebra φ) x pr u := by
  obtain ⟨u, u₀, u₁, hu, hU⟩ := exists_universal_of_adjunction hf adj h.2
  have key : ∀ R (_ : Prestack.pullback φ = R),
      ∃ u₁' : ι₁ ≫ u = ((b ≫ l.hom) ≫ (Prestack.QCoh V).ι) ≫ R,
      ∀ v : L _⦋0⦌, IsUniversalOver
        (sectionsIndex (moduleFamilyProj k) (Prestack.dgPoints.algebra X))
        (sectionsIndex (moduleFamilyProj k) (Prestack.dgPoints.algebra V))
        (Truncated.mapHomotopyCategory ((truncation 2).map R)) (FinPtd.fold.{u + 1} r) (𝟙 _)
        (y := Truncated.HomotopyCategory.mk (((b ≫ l.hom) ≫ (Prestack.QCoh V).ι).app _ v))
        (Truncated.HomotopyCategory.homMk (MapEdge.component u u₀ u₁' v).toTruncated) := by
    rintro _ rfl
    exact ⟨u₁, hU⟩
  obtain ⟨u₁', hU'⟩ := key _ (LanglandsTheory.sectionsPullback_dgPointsMap φ).symm
  exact ⟨u, h.1.ι₀_proj, h.1.ι₁_proj, h.1.isCoCartesian, u₀, u₁', hu, hU'⟩

omit hf adj in
/-- A functor pushes sheaves forward along a map of prestacks: it keeps colimits, it is an
equivalence when pullback is one, and tensor products have universal transformations to it. -/
structure IsSheafPush (φ : X ⟶ V)
    (l : (Prestack.QCoh X : SSet.{u + 1}) ⟶ (Prestack.QCoh V : SSet.{u + 1})) : Prop where
  isColimitCocone : ∀ {K : SSet.{u + 1}} {h : K ⊗ Δ[1] ⟶ (Prestack.QCoh X : SSet.{u + 1})}
    {x : (Prestack.QCoh X : SSet.{u + 1}) _⦋0⦌}, InfinityCat.IsColimitCocone h x →
      InfinityCat.IsColimitCocone (h ≫ l) (l.app _ x)
  isEquivalence : InfinityCat.IsEquivalence (Prestack.underlyingPullback φ) →
    InfinityCat.IsEquivalence l
  exists_universal : ∀ {L : SSet.{u + 1}} {r : ℕ}
    {a : Fin r → (L ⟶ (Prestack.QCoh X : SSet.{u + 1}))}
    {x : L ⟶ (Prestack.QCohTensor X : SSet.{u + 1})}
    {pr : Fin r → (L ⊗ Δ[1] ⟶ (Prestack.QCohTensor X : SSet.{u + 1}))}
    {b : L ⟶ (Prestack.QCoh X : SSet.{u + 1})}
    {t : L ⊗ Δ[1] ⟶ (Prestack.QCohTensor X : SSet.{u + 1})},
    IsPointwiseTensorOf (Prestack.qcohProj X) a x pr b t →
      ∃ u : L ⊗ Δ[1] ⟶ (Prestack.QCohTensor X : SSet.{u + 1}),
        IsUniversalTransformation (p := moduleFamilyProj k) (k := Prestack.dgPoints.algebra X)
          (y := Prestack.dgPoints.algebra V) (fun i => a i ≫ (Prestack.QCoh X).ι)
          ((b ≫ l) ≫ (Prestack.QCoh V).ι) (Prestack.dgPointsMap φ)
          (Prestack.dgPointsMap_algebra φ) x pr u

include adj in
/-- A left adjoint of pullback pushes sheaves forward. -/
theorem isSheafPush_of_adjunction : IsSheafPush φ l.hom := by
  refine ⟨adj.isColimitCocone_comp, fun h => ?_,
    fun h => exists_isUniversalTransformation_push hf adj h⟩
  have : (HoCat.functor (underlyingFunctor hf)).IsEquivalence :=
    isEquivalence_hoFunctor_map (F := (underlyingFunctor hf).hom) h
  have := adj.homotopyCategoryAdjunction.isEquivalence_left_of_isEquivalence_right
  exact adj.isEquivalence_of_isEquivalence_functor

omit hf adj in
/-- **Sheaves push forward** along universally left adjointable maps. -/
theorem exists_isSheafPush (hφ : Prestack.IsUniversallyLeftAdjointable φ) :
    ∃ l, IsSheafPush φ l := by
  obtain ⟨hV, hX, hf, ⟨l, ⟨adj⟩⟩, -⟩ := hasLinearLeftAdjoint_pullback hφ
  exact ⟨l.hom, isSheafPush_of_adjunction hf adj⟩

end SatakeTheory

end
