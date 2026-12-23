import Canon.Lemmas.DerivedGeometry.AnimatedDG.FlatTranslation
import Canon.Lemmas.DerivedGeometry.SingularSupport.SmoothSquareAlgebras
import Canon.Lemmas.DerivedGeometry.SmoothDescent.AtlasVanishing
import Canon.Lemmas.InfinityCat.PathPointInitial
import Canon.Lemmas.MainEquivalence.CompactValues.Proofs.FlatNeighbours

/-!
# Flat neighbours of a family

Let `p` and `p'` be maps from `U` to `W` that agree on a stack `Z` over `U`, and let `σ` be a family
of points of `W` over an algebra `B` that lifts to `Z` along `p'`.  If the base change of `σ` along
`p'` is the family of an algebra `A` and `Z` is affine and flat over it, then `p` on that base
change and `σ` agree over a flat algebra over `A` that has a retraction to `B`.

## Main results

* `SatakeTheory.MainEquivalence.exists_flat_edges`: the theorem.
* `SatakeTheory.MainEquivalence.exists_flat_dgPoint`: flat affine neighbourhoods of dg points.
* `SatakeTheory.MainEquivalence.nonempty_extendScalars_iso_of_edgeClass`: maps of algebras with one
  class have isomorphic extensions of scalars.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory SSet InfinityCat

noncomputable section

namespace SatakeTheory.MainEquivalence

open DerivedGeometry DerivedGeometry.Prestack CommDGAlgCat

/-- Each map out of an affine point to the image of a point factors through the initial point of
the fibre product. -/
theorem exists_compStruct_of_isStronglyInitial {X Y : SSet.{u + 1}} [Quasicategory Y] {f : X ⟶ Y}
    {y : Y _⦋0⦌} {c : (pointFibreProduct f y : SSet.{u + 1}) _⦋0⦌} (hc : IsStronglyInitial c)
    {z : X _⦋0⦌} (d : SSet.Edge y (f.app _ z)) :
    ∃ s : SSet.Edge c.1.1 z, Nonempty (SSet.Edge.CompStruct
      ((slicePointEdge c.1.2).ofEq rfl c.2.symm) (s.map f) d) := by
  obtain ⟨v, -, hz, hd⟩ := underObjects.exists_pointFibreProduct (f := f) d
  subst hz
  obtain ⟨s⟩ := hc.nonempty_edge v
  obtain ⟨t⟩ := nonempty_compStruct_slicePointEdge (s.map ((pointFibreProduct f y).ι ≫ snd _ _))
  exact ⟨s.map ((pointFibreProduct f y).ι ≫ fst _ _),
    ⟨SSet.Edge.CompStruct.mk t.simplex t.d₂ (t.d₀.trans s.edge.2.symm) (t.d₁.trans hd)⟩⟩

/-- An equivalence reflects triangles. -/
theorem nonempty_compStruct_of_map {X Y : SSet.{u}} {F : X ⟶ Y} (hF : InfinityCat.IsEquivalence F)
    {x y z : X _⦋0⦌} {e : SSet.Edge x y} {e' : SSet.Edge y z} {e'' : SSet.Edge x z}
    (h : edgeClass (e.map F) ≫ edgeClass (e'.map F) = edgeClass (e''.map F)) :
    Nonempty (SSet.Edge.CompStruct e e' e'') := by
  obtain ⟨_, _, -⟩ := id hF
  have := isEquivalence_hoFunctor_map hF
  exact (TwoCells.nonempty_compStruct_iff _ _ _).2 ((hoFunctor.map F).toFunctor.map_injective
    (((hoFunctor.map F).toFunctor.map_comp _ _).trans h))

attribute [local instance] DivisionRing.toRatAlgebra

variable {k : Type u} [Field k] [CharZero k] {Z U W R S : Prestack k}
  {A B C : {R : CommDGAlgCat.{u} k // IsSemifree R}}

/-- Maps of algebras with one class have isomorphic extensions of scalars. -/
theorem nonempty_extendScalars_iso_of_edgeClass {f g : A.1 ⟶ B.1}
    (h : edgeClass (algebraEdge f) = edgeClass (algebraEdge g)) :
    Nonempty (extendScalars f ≅ extendScalars g) := by
  have := quasicategory_dgAlgebra k
  have ha : (dgPoints.algebra _).app _ (Spec.dgIdentityPoint (algebraVertex A)) =
    algebraVertex A := rfl
  obtain ⟨b, e, hb, he⟩ := exists_edge_algebraEdge ha f
  obtain ⟨c⟩ := (TwoCells.nonempty_compStruct_iff (algebraEdge f) (Edge.id _) (algebraEdge g)).2
    (((congrArg (_ ≫ ·) (Truncated.HomotopyCategory.homMk_id _)).trans
      (Category.comp_id _)).trans h)
  obtain ⟨e', he', -⟩ := (leftFibrations_dgPointsAlgebra _).exists_composite e (Edge.id b)
    (b := (algebraEdge g).ofEq rfl hb.symm) (Edge.CompStruct.mk c.simplex (c.d₂.trans he.symm)
      (c.d₀.trans ((congrArg ((DGAlgebra k).σ 0) hb.symm).trans
        (σ_naturality_apply (dgPoints.algebra _) 0 b).symm)) c.d₁)
  obtain ⟨i⟩ := nonempty_pointValueFunctor_iso ha hb e he
  obtain ⟨i'⟩ := nonempty_pointValueFunctor_iso ha hb e' he'
  have := isEquivalence_pointValueFunctor A
  exact ⟨((Functor.whiskeringLeft _ _ _).obj (pointValueFunctor ha)).preimageIso (i ≪≫ i'.symm)⟩

/-- **Flat affine neighbourhoods of dg points.**  If the fibre product with a dg point is affine and
flat over it, it is that of a dg point through which all others factor. -/
theorem exists_flat_dgPoint {θ : Z ⟶ U} {w : (dgPoints U : SSet.{u + 1}) _⦋0⦌}
    (hfl : ∃ c : (pointFibreProduct (Hom.points θ)
      ((dgPoints.point U).app _ w) : SSet.{u + 1}) _⦋0⦌, IsStronglyInitial c ∧
        animatedAlgebras.IsFlat (U.proj.app _ (pointFibreProduct.edge c))) :
    ∃ (v : (dgPoints Z : SSet.{u + 1}) _⦋0⦌) (E : SSet.Edge w ((dgPointsMap θ).app _ v)),
      animatedAlgebras.IsFlat ((toAnimated k).app _ ((dgPoints.algebra U).app _ E.edge)) ∧
      ∀ (z : (dgPoints Z : SSet.{u + 1}) _⦋0⦌) (d : SSet.Edge w ((dgPointsMap θ).app _ z)),
        ∃ s : SSet.Edge v z, Nonempty (SSet.Edge.CompStruct E (s.map (dgPointsMap θ)) d) := by
  have hP := isEquivalence_dgPoints_fst (isEquivalence_toAnimated k)
  have := animatedAlgebras.quasicategory k
  have : Quasicategory U.points := quasicategory_of_leftFibrations U.property
  have : Quasicategory Z.points := quasicategory_of_leftFibrations Z.property
  obtain ⟨c, hc, hf⟩ := hfl
  let ε := (slicePointEdge c.1.2).ofEq rfl c.2.symm
  obtain ⟨v, j, hj⟩ := (hP Z).exists_edge_to_app c.1.1
  obtain ⟨E, ⟨t⟩⟩ := (hP U).exists_edge_lift (x := w) (x' := (dgPointsMap θ).app _ v) ε
    (j.map (Hom.points θ))
  refine ⟨v, E, ?_, fun z d => ?_⟩
  · have h₁ : animatedAlgebras.IsFlat ((j.map (Hom.points θ)).map U.proj).edge :=
      (animatedAlgebras.isEtale_of_isInvertibleEdge _ ((hj.map (Hom.points θ)).map U.proj)).1
    have h₀ : animatedAlgebras.IsFlat (ε.map U.proj).edge := hf
    have h₂ := animatedAlgebras.IsFlat.comp (t.map U.proj) h₀ h₁
    have h₃ : U.proj.app _ (E.map (dgPoints.point U)).edge =
      (toAnimated k).app _ ((dgPoints.algebra U).app _ E.edge) := E.edge.2
    exact (congrArg animatedAlgebras.IsFlat h₃).mp h₂
  · obtain ⟨s', ⟨t'⟩⟩ := exists_compStruct_of_isStronglyInitial hc (z := (dgPoints.point Z).app _ z)
      (d.map (dgPoints.point U))
    obtain ⟨I⟩ := hj.nonempty_invStruct
    obtain ⟨s, ⟨t''⟩⟩ := (hP Z).exists_edge_lift (x := v) (x' := z) I.inv s'
    refine ⟨s, nonempty_compStruct_of_map (hP U) ?_⟩
    have e₁ := (TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨t⟩
    have e₂ := (TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨t'⟩
    have e₃ := (TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨t''.map (Hom.points θ)⟩
    have e₄ : edgeClass (j.map (Hom.points θ)) ≫ edgeClass (I.inv.map (Hom.points θ)) = 𝟙 _ :=
      ((TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨I.homInvId.map (Hom.points θ)⟩).trans
        ((congrArg edgeClass (SSet.Edge.map_id _ _)).trans (Truncated.HomotopyCategory.homMk_id _))
    refine (congrArg₂ (· ≫ ·) e₁.symm e₃.symm).trans (Eq.trans ?_ e₂)
    refine (Category.assoc _ _ _).trans (congrArg (edgeClass ε ≫ ·) ?_)
    exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) e₄)).trans (Category.id_comp _)

/-- Equivalent maps of prestacks join the images of a dg point by a map over its algebra. -/
theorem exists_edge_dgPointsMap_of_over {f g : Z ⟶ W}
    (e : AreNaturallyEquivalentOver W.proj (Hom.points f) (Hom.points g))
    {v : (dgPoints Z : SSet.{u + 1}) _⦋0⦌} (hv : (dgPoints.algebra Z).app _ v = algebraVertex C) :
    ∃ E : SSet.Edge ((dgPointsMap f).app _ v) ((dgPointsMap g).app _ v),
      (dgPoints.algebra W).app _ E.edge = (algebraEdge (𝟙 C.1)).edge := by
  obtain ⟨-, h, h₀, h₁, hh, -⟩ := e
  let d := componentEdge h h₀ h₁ v.1.1
  have hd : W.proj.app _ d.edge = (toAnimated k).app _ (algebraEdge (𝟙 C.1)).edge := by
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app hh _) _).trans
      ((ConcreteCategory.congr_hom (NatTrans.congr_app (Hom.points_proj f) _) _).trans ?_)
    refine (σ_naturality_apply Z.proj 0 v.1.1).trans ((congrArg ((animatedAlgebras k).σ 0)
      (v.2.trans (congrArg ((toAnimated k).app _) hv))).trans ?_)
    exact (σ_naturality_apply (toAnimated k) 0 _).symm.trans
      (congrArg ((toAnimated k).app _) (algebraEdge_id_edge_eq C).symm)
  exact ⟨SSet.Edge.mk ⟨(d.edge, (algebraEdge (𝟙 C.1)).edge), hd⟩
      (Subtype.ext (Prod.ext d.src_eq ((algebraEdge _).src_eq.trans hv.symm)))
      (Subtype.ext (Prod.ext d.tgt_eq ((algebraEdge _).tgt_eq.trans hv.symm))), rfl⟩

variable {θ : Z ⟶ U} {p p' : U ⟶ W} {a : R ⟶ U} {b : R ⟶ S} {σ : S ⟶ W} {δ : S ⟶ Z}
  {x : (dgPoints S : SSet.{u + 1}) _⦋0⦌} {y : (dgPoints R : SSet.{u + 1}) _⦋0⦌}

/-- **Two maps that agree on a flat neighbourhood of a family** give flat neighbours of the
family. -/
theorem exists_flat_edges (hθ : SSet.leftFibrations (Hom.points θ))
    (hp' : SSet.leftFibrations (Hom.points p'))
    (e : AreNaturallyEquivalentOver W.proj (Hom.points (θ ≫ p)) (Hom.points (θ ≫ p')))
    (sq : IsPullback (Hom.points a) (Hom.points b) (Hom.points p') (Hom.points σ))
    (hδ : AreNaturallyEquivalentOver W.proj (Hom.points (δ ≫ θ ≫ p')) (Hom.points σ))
    (hx : IsStronglyInitial x) (hxB : (dgPoints.algebra S).app _ x = algebraVertex B)
    (hy : IsStronglyInitial y) (hyA : (dgPoints.algebra R).app _ y = algebraVertex A)
    (hfl : ∃ c : (pointFibreProduct (Hom.points θ)
      ((dgPoints.point R ≫ Hom.points a).app _ y) : SSet.{u + 1}) _⦋0⦌, IsStronglyInitial c ∧
        animatedAlgebras.IsFlat (U.proj.app _ (pointFibreProduct.edge c))) :
    ∃ (C : {R : CommDGAlgCat.{u} k // IsSemifree R}) (φ : A.1 ⟶ C.1) (χ : B.1 ⟶ C.1)
      (ψ : C.1 ⟶ B.1) (c : (dgPoints W : SSet.{u + 1}) _⦋0⦌)
      (i : SSet.Edge ((dgPointsMap (a ≫ p)).app _ y) c) (j : SSet.Edge ((dgPointsMap σ).app _ x) c),
      (dgPoints.algebra W).app _ i.edge = (algebraEdge φ).edge ∧
        (dgPoints.algebra W).app _ j.edge = (algebraEdge χ).edge ∧ IsFlatMap φ ∧
          Nonempty (extendScalars χ ⋙ extendScalars ψ ≅ 𝟭 _) := by
  have sq' := isPullback_dgPointsMap_of_points sq
    (ObjectProperty.hom_ext _ (Over.OverMorphism.ext sq.w))
  -- the point of `Z` over the family, and the point of the base change that it gives
  obtain ⟨E₁, -⟩ := exists_edge_dgPointsMap_of_over hδ hxB
  have hl : SSet.leftFibrations (dgPointsMap (θ ≫ p')) :=
    leftFibrations_dgPointsMap _ (MorphismProperty.comp_mem leftHornInclusions.rlp _ _ hθ hp')
  obtain ⟨z, hz, -, -⟩ := LeftClass.exists_edge_from hl (t := (dgPointsMap δ).app _ x) rfl E₁
  obtain ⟨r, hr₁, hr₂⟩ := exists_app_of_isPullback sq' ((dgPointsMap θ).app _ z) x hz
  obtain ⟨m⟩ := hy.nonempty_edge r
  obtain ⟨n⟩ := hx.nonempty_edge ((dgPointsMap b).app _ y)
  obtain ⟨t⟩ := hx.nonempty_compStruct n ((m.map (dgPointsMap b)).ofEq rfl hr₂) (SSet.Edge.id x)
  -- its factorisation through the flat neighbourhood
  obtain ⟨v, E, hE, huniv⟩ := exists_flat_dgPoint (w := (dgPointsMap a).app _ y) hfl
  obtain ⟨s, ⟨t'⟩⟩ := huniv z ((m.map (dgPointsMap a)).ofEq rfl hr₁)
  -- the maps of algebras
  obtain ⟨C, hC⟩ := exists_algebraVertex_eq ((dgPoints.algebra Z).app _ v)
  have hzB : (dgPoints.algebra Z).app _ z = algebraVertex B :=
    (congrArg ((dgPoints.algebra W).app _) hz).trans hxB
  have hrB : (dgPoints.algebra R).app _ r = algebraVertex B :=
    (congrArg ((dgPoints.algebra S).app _) hr₂).trans hxB
  obtain ⟨φ, hφ⟩ := exists_algebraEdge_eq ((E.map (dgPoints.algebra U)).ofEq hyA hC.symm)
  obtain ⟨ψ, hψ⟩ := exists_algebraEdge_eq ((s.map (dgPoints.algebra Z)).ofEq hC.symm hzB)
  obtain ⟨ν, hν⟩ := exists_algebraEdge_eq ((n.map (dgPoints.algebra S)).ofEq hxB hyA)
  obtain ⟨ρ, hρ⟩ := exists_algebraEdge_eq ((m.map (dgPoints.algebra R)).ofEq hyA hrB)
  have := quasicategory_dgAlgebra k
  have h₁ : edgeClass (algebraEdge ν) ≫ edgeClass (algebraEdge ρ) = 𝟙 _ := by
    let t₁ := t.map (dgPoints.algebra S)
    refine ((TwoCells.nonempty_compStruct_iff _ _ (SSet.Edge.id _)).1 ⟨Edge.CompStruct.mk t₁.simplex
      (t₁.d₂.trans hν.symm) (t₁.d₀.trans hρ.symm) (t₁.d₁.trans ?_)⟩).trans
        (Truncated.HomotopyCategory.homMk_id _)
    exact (σ_naturality_apply (dgPoints.algebra S) 0 x).trans (congrArg ((DGAlgebra k).σ 0) hxB)
  have h₂ : edgeClass (algebraEdge φ) ≫ edgeClass (algebraEdge ψ) = edgeClass (algebraEdge ρ) := by
    let t₁ := t'.map (dgPoints.algebra U)
    exact (TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨Edge.CompStruct.mk t₁.simplex
      (t₁.d₂.trans hφ.symm) (t₁.d₀.trans hψ.symm) (t₁.d₁.trans hρ.symm)⟩
  have h₃ : edgeClass (algebraEdge ((ν ≫ φ) ≫ ψ)) = edgeClass (algebraEdge (𝟙 B.1)) := by
    rw [Category.assoc]
    exact (homMk_algebraEdge_comp ν (φ ≫ ψ)).symm.trans ((congrArg (_ ≫ ·)
      ((homMk_algebraEdge_comp φ ψ).symm.trans h₂)).trans (h₁.trans (homMk_algebraEdge_id B).symm))
  -- the edges
  have hl' := leftFibrations_dgPointsAlgebra W
  obtain ⟨F, hF⟩ := exists_edge_dgPointsMap_of_over e hC.symm
  obtain ⟨i, hi⟩ := exists_edge_algebraEdge_comp hl' (E.map (dgPointsMap p)) hφ.symm F hF
  obtain ⟨j, hj⟩ := exists_edge_algebraEdge_comp hl' (n.map (dgPointsMap σ)) hν.symm
    ((E.map (dgPointsMap p')).ofEq (ConcreteCategory.congr_hom (NatTrans.congr_app sq'.w _) y) rfl)
      hφ.symm
  refine ⟨C, φ, ν ≫ φ, ψ, _, i, j, ?_, hj, ?_, ?_⟩
  · rwa [Category.comp_id] at hi
  · exact isFlatMap_of_isFlat_toAnimated φ
      ((congrArg (fun q => animatedAlgebras.IsFlat ((toAnimated k).app _ q)) hφ).mpr hE)
  · obtain ⟨f⟩ := nonempty_extendScalars_comp_iso (ν ≫ φ) ψ
    obtain ⟨f'⟩ := nonempty_extendScalars_iso_of_edgeClass h₃
    obtain ⟨f''⟩ := nonempty_extendScalars_id_iso B
    exact ⟨f ≪≫ f' ≪≫ f''⟩

end SatakeTheory.MainEquivalence

end
