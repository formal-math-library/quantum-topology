import Canon.Lemmas.DerivedGeometry.ClassifyingPoints.Proofs.UniversalMapFullyFaithful
import Canon.Lemmas.DerivedGeometry.ClassifyingPoints.Subgroup.Fibre
import Canon.Lemmas.DerivedGeometry.ClassifyingPoints.SubgroupCosetLoops
import Canon.Lemmas.MainEquivalence.AffineQuotient.Proofs.Existence
import Canon.Lemmas.MainEquivalence.Reducible.OrbitMap

/-!
# The loops of an affine quotient at a point with an open orbit

Let an affine algebraic group `G` act on an affine scheme.  The fibre of the quotient stack over the
trivial torsor is the scheme.  So the loops of the quotient stack at a point with an open orbit are
the stabiliser.

## Main results

* `MainEquivalence.IsAffineQuotient.exists_isStronglyInitial_framed`: the fibre over the trivial
  torsor, with its framed points.
* `MainEquivalence.IsOpenOrbit.hasUniversalLoops`: the loops.
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat DerivedGeometry
open InfinityCat.LeftLocalization InfinityCat.mappingFibration SatakeTheory.DerivedFoundations

noncomputable section

namespace MainEquivalence

section Framed

variable {k H : Type u} [CommRing k] [CommRing H] [HopfAlgebra k H]
  {S W : Over (animatedAlgebras k)} (η : classifyingPoints k H ⟶ S)

section

variable {A : ActedFunctor (affineGroupFunctor k H)}
  (η' : (ClassicalPrestack.quotient A).animatedPoints ⟶ W) (φ : W ⟶ S)
  (hfac : η'.left ≫ φ.left = nerveMap A.torsorFunctor ≫ η.left)

/-- An edge to the point moved by the inverse frame continues to the framed point over the same
edge of the base. -/
theorem exists_edge_framedFibreMap
    {q : pullback φ.left (sliceEnd (torsorVertex H η)) ⟶ animatedAlgebras k}
    (hq : (framedFibreMap η η' φ hfac).left ≫ q =
      (ClassicalPrestack.quotient A.framed).animatedPoints.hom) [InnerFibration q]
    (t : A.QuotientPoint) (g : (affineGroupFunctor k H).obj t.base)
    {u : (pullback φ.left (sliceEnd (torsorVertex H η))) _⦋0⦌}
    (a : SSet.Edge u ((quotientFibreMap η η' φ hfac).left.app _ (ComposableArrows.mk₀
      (⟨t.base, A.act t.base g⁻¹ t.point⟩ : A.space.Elements)))) :
    ∃ c : SSet.Edge u ((framedFibreMap η η' φ hfac).left.app _
        (ComposableArrows.mk₀ (⟨t.base, (t.point, g)⟩ : A.framed.QuotientPoint))),
      q.app _ c.edge = q.app _ a.edge := by
  let μ := nerve.edgeMk (A.framePoint t g)
  have hμ := animatedPoints_edgeMk t.base _ _ (A.framePoint t g) rfl
  exact exists_edge_over_of_degenerate q a
    ((μ.map (framedFibreMap η η' φ hfac).left).ofEq
      (framedFibreMap_unit η η' φ hfac ⟨t.base, A.act t.base g⁻¹ t.point⟩) rfl)
    ((app_map_edge_eq (Over.homMk (U := (ClassicalPrestack.quotient A.framed).animatedPoints)
        (V := Over.mk q) (framedFibreMap η η' φ hfac).left hq) μ hμ).trans
      (congrArg (fun z => (animatedAlgebras k).σ 0 (q.app _ z))
        (framedFibreMap_unit η η' φ hfac ⟨t.base, A.act t.base g⁻¹ t.point⟩)))

end

variable {A B : ActedFunctor (affineGroupFunctor k H)} (θ : A.Hom B)
  (η' : (ClassicalPrestack.quotient B).animatedPoints ⟶ W) (φ : W ⟶ S)
  (hfac : η'.left ≫ φ.left = nerveMap B.torsorFunctor ≫ η.left)

include hfac in
/-- Equivariant maps are compatible with the torsors of points. -/
theorem quotientMap_comp_fac :
    (ClassicalPrestack.animatedPointsMap (ClassicalPrestack.quotientMap θ) ≫ η').left ≫ φ.left =
      nerveMap A.torsorFunctor ≫ η.left :=
  (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hfac).trans rfl)

/-- The framed points of an equivariant map. -/
theorem framedFibreMap_quotientMap (R : CommAlgCat.{u} k) (x : A.space.obj R)
    (g : (affineGroupFunctor k H).obj R) :
    (framedFibreMap η (ClassicalPrestack.animatedPointsMap (ClassicalPrestack.quotientMap θ) ≫ η') φ
        (quotientMap_comp_fac η θ η' φ hfac)).left.app (op ⦋0⦌)
          (ComposableArrows.mk₀ (⟨R, (x, g)⟩ : A.framed.QuotientPoint)) =
      (framedFibreMap η η' φ hfac).left.app (op ⦋0⦌)
        (ComposableArrows.mk₀ (⟨R, (θ.toNatTrans.app R x, g)⟩ : B.framed.QuotientPoint)) := by
  refine SSet.yonedaEquiv.symm.injective (pullback.hom_ext ?_ ?_)
  · rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp]
    refine congrArg SSet.yonedaEquiv.symm ?_
    refine (congrArg (fun f : (ClassicalPrestack.quotient A.framed).animatedPoints.left ⟶ W.left =>
      f.app (op ⦋0⦌) _) (pullback.lift_fst _ _ _)).trans (Eq.trans ?_
        (congrArg (fun f : (ClassicalPrestack.quotient B.framed).animatedPoints.left ⟶ W.left =>
          f.app (op ⦋0⦌) _) (pullback.lift_fst _ _ _)).symm)
    exact congrArg (η'.left.app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)
  · rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp]
    refine congrArg SSet.yonedaEquiv.symm ?_
    refine (congrArg (fun f : (ClassicalPrestack.quotient A.framed).animatedPoints.left ⟶
      slice (torsorVertex H η) => f.app (op ⦋0⦌) _) (pullback.lift_snd _ _ _)).trans (Eq.trans ?_
        (congrArg (fun f : (ClassicalPrestack.quotient B.framed).animatedPoints.left ⟶
          slice (torsorVertex H η) => f.app (op ⦋0⦌) _) (pullback.lift_snd _ _ _)).symm)
    exact congrArg ((torsorSlice H η).app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)

end Framed

attribute [local instance] DivisionRing.toRatAlgebra

variable {k H R P : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing R] [Algebra k R]
  [CommRing P] [HopfAlgebra k P] {BG Z : Prestack k} {η : classifyingPoints k H ⟶ BG.obj}
  {c : AffineCoaction k H R}
  {ζ : (ClassicalPrestack.quotient (affineAction c)).animatedPoints ⟶ Z.obj} {f : Z ⟶ BG}
  {v : R →ₐ[k] k} {π : H →ₐc[k] P} {I : Ideal R}

/-- The cosets of the stabiliser as points of the orbit. -/
def orbitPoints (hv : IsOpenOrbit c v π I) : (cosetAction π).Hom (affineAction c) where
  toNatTrans :=
    { app := fun A => TypeCat.ofHom (cosetBase π (B := CommAlgCat.of k R) (orbitMap c v)
        (fun _ => hv.comp_orbitMap_eq_iff) A)
      naturality := fun A A' f => by
        ext x
        obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
        rfl }
  equivariant A g x := by
    obtain ⟨g', rfl⟩ := QuotientGroup.mk_surjective x
    exact CommAlgCat.hom_ext (algHom_mul_comp_orbitMap (v := v) (g : HopfAlgebra.Points k H A) g')

variable [CharZero k] [Algebra.FiniteType k H]

/-- **The fibre of the quotient stack of `Spec R` over the trivial torsor is `Spec R`**, a framed
point being the point moved by the inverse frame. -/
theorem IsAffineQuotient.exists_isStronglyInitial_framed (hη : IsClassifyingStack k H η)
    (h : IsAffineQuotient η c ζ f) :
    ∃ x : (pullback f.hom.left (sliceEnd (torsorVertex H η)) : SSet.{u + 1}) _⦋0⦌,
      IsStronglyInitial x ∧
        ∀ (t : (affineAction c).QuotientPoint) (g : (affineGroupFunctor k H).obj t.base),
          ∃ α : SSet.Edge x ((framedFibreMap η ζ f.hom h.comp_points).left.app _
              (ComposableArrows.mk₀
                (⟨t.base, (t.point, g)⟩ : (affineAction c).framed.QuotientPoint))),
            (pullback.snd f.hom.left (sliceEnd (torsorVertex H η)) ≫
                sliceEnd (torsorVertex H η) ≫ BG.obj.hom).app _ α.edge =
              (ofAlgebraEdge k (A := CommAlgCat.of k R)
                ((affineAction c).act t.base g⁻¹ t.point)).edge := by
  have hT := isEquivalence_toAnimated (k := k)
  have := animatedAlgebras.quasicategory k
  have := hη.1.innerFibration
  have : Quasicategory BG.obj.left := quasicategory_of_innerFibration BG.obj.hom
  let o : (affineAction c).space.Elements :=
    (coyoneda.obj (op (CommAlgCat.of k R))).elementsMk (CommAlgCat.of k R) (𝟙 _)
  have ho : IsInitial o :=
    Functor.Elements.isInitialOfCorepresentableBy (.coyoneda (op (CommAlgCat.of k R)))
  obtain ⟨ηc, e, hc, he, hcomp⟩ := exists_isEquivalenceOver_spec_quotientFibre η ζ f.hom
    h.comp_points hη.2.1 h.isUniversalMapTo h.leftFibrations_points
    (isStronglyInitial_ofAlgebraFunctor_ground k)
    (fun V hV => isDerivedStack_relativeMaps_of_isEquivalence hT hη.2.1 hV
      (leftFibrations_sliceEnd _))
    (isInitialOver_torsorArrows_of_finiteType hη) ho (Prestack.isDerivedStack_spec hT _)
  let F := Over.mk (pullback.snd f.hom.left (sliceEnd (torsorVertex H η)) ≫
    sliceEnd (torsorVertex H η) ≫ BG.obj.hom)
  have hF : leftFibrations F.hom := MorphismProperty.comp_mem leftHornInclusions.rlp _ _
    (MorphismProperty.pullback_snd (P := leftHornInclusions.rlp) f.hom.left
      (sliceEnd (torsorVertex H η)) h.leftFibrations_points)
    (MorphismProperty.comp_mem leftHornInclusions.rlp _ _
      (leftFibrations_sliceEnd (torsorVertex H η)) hη.1)
  have := hF.innerFibration
  have : Quasicategory (pullback f.hom.left (sliceEnd (torsorVertex H η)) : SSet.{u + 1}) :=
    quasicategory_of_leftFibrations hF
  have := quasicategory_of_leftFibrations (Prestack.Spec
    ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌) (ComposableArrows.mk₀ o.1))).property
  refine ⟨_, he.isEquivalence.isStronglyInitial_app
    (AffineOpenPoints.isStronglyInitial_identityPoint _), fun t g => ?_⟩
  let y : (affineAction c).space.Elements := ⟨t.base, (affineAction c).act t.base g⁻¹ t.point⟩
  let m : o ⟶ y := ho.to y
  have hm : m.1 = y.2 := (Category.id_comp (obj := CommAlgCat.{u} k) m.1).symm.trans m.2
  let G := ηc ≫ e
  let a₁ : SSet.Edge _ (G.left.app _ (ComposableArrows.mk₀ y)) :=
    (((nerve.edgeMk m).map ηc.left).map e.left).ofEq (congrArg (e.left.app _) hc) rfl
  have ha₁ : F.hom.app _ a₁.edge = (ofAlgebraEdge k (A := CommAlgCat.of k R) y.2).edge := by
    rw [← hm]
    let X := (ClassicalPrestack.ofFunctor (affineAction c).space).animatedPoints.left
    exact (congrArg (fun f : X ⟶ animatedAlgebras k => f.app (op ⦋1⦌) (nerve.edgeMk m).edge)
      (Over.w G)).trans
      (congrArg ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋1⦌))
        (ComposableArrows.ext₁ rfl rfl (by simp only [nerve.edgeMk_edge]; rfl)))
  obtain ⟨K, K₀, K₁, hK, -⟩ := hcomp.exists_invertibleTransformation
  obtain ⟨a₂, ha₂⟩ := exists_edge_over_of_degenerate F.hom a₁
    ((componentEdge K K₀ K₁ (ComposableArrows.mk₀ y)).ofEq rfl rfl)
    (app_componentEdge_eq K₀ K₁ hK (ComposableArrows.mk₀ y))
  obtain ⟨a₃, ha₃⟩ := exists_edge_framedFibreMap η ζ f.hom h.comp_points (q := F.hom) (Over.w _) t g
    a₂
  exact ⟨a₃, ha₃.trans (ha₂.trans ha₁)⟩

/-- **The loops of a quotient stack at a point with a flat orbit are the stabiliser.** -/
theorem IsOpenOrbit.hasUniversalLoops (hη : IsClassifyingStack k H η)
    (hζ : IsAffineQuotient η c ζ f) (hv : IsOpenOrbit c v π I) [Quasicategory Z.obj.left] :
    HasUniversalLoops (C := Z.obj.left) (ClassicalPrestack.animatedPointsMap (toCosets π) ≫
      ClassicalPrestack.animatedPointsMap (ClassicalPrestack.quotientMap (orbitPoints hv)) ≫
        ζ).left := by
  have hT := isEquivalence_toAnimated (k := k)
  obtain ⟨x, hx, he⟩ := hζ.exists_isStronglyInitial_framed hη
  refine hasUniversalLoops_of_isInitialOver_torsorArrows (H := P) (S := Z.obj) _ fun A => ?_
  refine isInitialOver_torsorArrows_of_cosets π (B := CommAlgCat.of k R) (orbitMap c v) η
    (ClassicalPrestack.animatedPointsMap (ClassicalPrestack.quotientMap (orbitPoints hv)) ≫ ζ) f.hom
    (quotientMap_comp_fac η (orbitPoints hv) ζ f.hom hζ.comp_points) hT hη.1
    hζ.leftFibrations_points (isInitialOver_torsorArrows_of_finiteType hη) hv.surjective
    hv.flat_orbitMap (fun _ => hv.comp_orbitMap_eq_iff) hx (fun B g => ?_) A
  obtain ⟨α, hα⟩ := he ⟨B, (orbitPoints hv).toNatTrans.app B (QuotientGroup.mk 1)⟩ g
  refine ⟨α.ofEq rfl (framedFibreMap_quotientMap η (orbitPoints hv) ζ f.hom hζ.comp_points B
    (QuotientGroup.mk 1) g).symm, ?_⟩
  refine (congrArg (fun q => q.app (op ⦋1⦌) α.edge) (pullback.condition_assoc BG.obj.hom)).trans
    (hα.trans ?_)
  refine congrArg (fun m => (ofAlgebraEdge k (A := CommAlgCat.of k R) m).edge) ?_
  refine ((orbitPoints hv).equivariant B g⁻¹ (QuotientGroup.mk 1)).symm.trans ?_
  exact congrArg (fun g' : HopfAlgebra.Points k H B =>
    CommAlgCat.ofHom ((g' : WithConv (H →ₐ[k] B)).ofConv.comp (orbitMap c v))) (mul_one g⁻¹)

end MainEquivalence

end
