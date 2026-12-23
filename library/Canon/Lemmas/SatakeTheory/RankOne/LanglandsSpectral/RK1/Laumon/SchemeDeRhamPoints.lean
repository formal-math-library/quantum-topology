import Canon.Lemmas.DerivedGeometry.IndProper.UnderlyingDeRham
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.SmoothCrystals.Forgetful.ReducedTargets
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.CentralTwistFixtures
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.LocalSystemsP1.DiscreteRigidified.FinitePoints
import Canon.Lemmas.SatakeTheory.RankOne.NerveFunctors

/-!
# From the stack of a scheme to the de Rham prestack of the scheme

Let the points of a scheme `X` map to those of a prestack `Y` by an equivalence on ordinary
algebras.  The de Rham prestack of `Y` maps to that of the functor of points of `X` by a pointwise
equivalence that, after the natural map of `Y`, sends a point over `R` to its restriction to
`(π₀ R)_red`: at a discrete algebra the map to the reduced components is the quotient by the
nilradical, and points over reduced quotients form sets.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*, 3.1.1.

## Main results

* `LanglandsSpectral.RankOne.nonempty_compStruct_toDiscreteReduction`
* `LanglandsSpectral.RankOne.exists_deRham_schemeDeRham`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits SSet
  InfinityCat AlgebraicGeometry DerivedGeometry SatakeTheory.RankOne.DerivedGeometry
  DerivedGeometry.Prestack LanglandsStatement SatakeTheory.RankOne.LanglandsStatement
  SatakeTheory.RankOne.LanglandsStatement.CentralTwistFixtures

noncomputable section

namespace SatakeTheory.RankOne.LanglandsSpectral.RankOne

variable {k : Type u} [Field k] [CharZero k]

omit [CharZero k] in
/-- The map to the reduced quotient of the components of a discrete algebra is a quotient by the
nilradical. -/
theorem surjective_and_ker_toDiscreteReduction (R : CommAlgCat.{u} k) :
    Function.Surjective ((toDiscreteReduction k).app R).hom ∧
      RingHom.ker ((toDiscreteReduction k).app R).hom = nilradical (R : Type u) :=
  surjective_and_ker_eq_nilradical_conj (Iso.refl R)
    ((Functor.isoWhiskerRight (Functor.isoWhiskerRight (componentsLiftIso k)
      (AlgebraPresheaf.toAlgebra k) ≪≫ AlgebraPresheaf.toAlgebraPointsIso k).symm
      (CommAlgCat.nilradicalReduction k)).app R)
    (f := (CommAlgCat.toReduction.{u} k).app R)
    ⟨Ideal.Quotient.mkₐ_surjective k (nilradical (R : Type u)),
      Ideal.Quotient.mkₐ_ker k (nilradical (R : Type u))⟩
    (Category.id_comp _).symm

variable (k) in
omit [CharZero k] in
/-- The reduced points of discrete algebras are the discrete algebras of their reductions. -/
theorem ofAlgebraFunctor_reducedPoints :
    animatedAlgebras.ofAlgebraFunctor k ≫ animatedAlgebras.reducedPoints k =
      nerveMap (discreteReduction k) ≫ animatedAlgebras.ofAlgebraFunctor k := by
  rw [animatedAlgebras.reducedPoints, ← Category.assoc, ofAlgebraFunctor_reducedPiZero]

omit [CharZero k] in
/-- The reduced points of a discrete algebra, as a discrete algebra. -/
theorem reducedPoints_ofAlgebraFunctor (R : CommAlgCat.{u} k) :
    (animatedAlgebras.reducedPoints k).app (op ⦋0⦌)
        ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌) (nerveEquiv.symm R)) =
      (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
        (nerveEquiv.symm ((discreteReduction k).obj R)) :=
  app_app_eq_of_app_eq (n := op ⦋0⦌) (ofAlgebraFunctor_reducedPoints k) (nerveEquiv.symm R)
    (ComposableArrows.ext₀ rfl)

/-- The image of a triangle with a degenerate side under a map, when a composite is known. -/
def compStructMap {A B C : SSet.{u}} {o : A ⟶ B} {p : B ⟶ C} {q : A ⟶ C} (h : o ≫ p = q)
    {a a' : A _⦋0⦌} {g : Edge a a'} {b : B _⦋0⦌} {e : Edge (o.app _ a) b}
    {e₂ : Edge (o.app _ a) b} (s : Edge.CompStruct (Edge.id (o.app _ a)) e e₂)
    (he₂ : e₂.edge = o.app _ g.edge) {c : C _⦋0⦌} {e' x : Edge (q.app _ a) c}
    (he : e'.edge = p.app _ e.edge) (hx : x.edge = q.app _ g.edge) :
    Edge.CompStruct (Edge.id (q.app _ a)) e' x := by
  subst h
  exact (s.map p).ofEq (Edge.ext_iff.mp (Edge.map_id (o.app _ a) p) :) he.symm
    ((congrArg (p.app _) he₂).trans hx.symm)

/-- **At a discrete algebra a natural map to the reduced components is the quotient by the
nilradical**, up to homotopy. -/
theorem nonempty_compStruct_toDiscreteReduction
    {θ : animatedAlgebras k ⊗ Δ[1] ⟶ animatedAlgebras k}
    (hθ : animatedAlgebras.IsReductionTransformation k θ) (R : CommAlgCat.{u} k) :
    Nonempty (Edge.CompStruct
      (Edge.id ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌) (nerveEquiv.symm R)))
      ((MapEdge.component θ hθ.1 hθ.2.1
        ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌) (nerveEquiv.symm R))).ofEq rfl
          (reducedPoints_ofAlgebraFunctor R))
      ((nerve.edgeMk ((toDiscreteReduction k).app R)).map
        (animatedAlgebras.ofAlgebraFunctor k))) := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨Φ, ⟨ε⟩, hΦ⟩ := exists_functor_ofAlgebraFunctor_piZero k
  have : Φ.Faithful := Functor.Faithful.of_iso ε.symm
  let p := animatedAlgebras.piZero k
  let o := animatedAlgebras.ofAlgebraFunctor k
  have h₀ : ι₀ ≫ o ▷ Δ[1] ≫ θ ≫ p = nerveMap Φ := by
    rw [ι₀_comp_assoc, ← Category.assoc ι₀ θ, hθ.1, Category.id_comp]
    exact hΦ
  have h₁ : ι₁ ≫ o ▷ Δ[1] ≫ θ ≫ p = nerveMap (discreteReduction k ⋙ Φ) := by
    rw [ι₁_comp_assoc, ← Category.assoc ι₁ θ, hθ.2.1, ← Category.assoc,
      ofAlgebraFunctor_reducedPoints, Category.assoc, hΦ]
    rfl
  let β := homotopyTransformation _ h₀ h₁
  let γ : 𝟭 (CommAlgCat.{u} k) ⟶ discreteReduction k :=
    { app := fun B => ε.inv.app B ≫ β.app B ≫ ε.hom.app ((discreteReduction k).obj B)
      naturality := fun B B' f => by
        simp only [Functor.id_map]
        have hε := ε.inv.naturality f
        simp only [Functor.id_map] at hε
        rw [reassoc_of% hε, reassoc_of% (β.naturality f)]
        simp only [ε.hom.naturality, Category.assoc, Functor.id_map] }
  have hβ : ∀ B, Function.Surjective (β.app B).hom ∧
      RingHom.ker (β.app B).hom = nilradical (Φ.obj B) := fun B => by
    refine surjective_and_ker_eq_nilradical_homEquiv
      (e := InfinityCat.componentEdge _ h₀ h₁ (nerveEquiv.symm B)) ?_
    have key : ∀ x y : ComposableArrows (CommAlgCat.{u} k) 1, x = y →
        Function.Surjective y.hom.hom ∧ RingHom.ker y.hom.hom = nilradical y.left →
        Function.Surjective x.hom.hom ∧ RingHom.ker x.hom.hom = nilradical x.left := by
      rintro _ _ rfl h
      exact h
    exact key _ _ (componentEdge_whiskerRight_edge o θ p _ _ _) (hθ.2.2 _)
  have hγ : γ = toDiscreteReduction k := natTrans_eq_of_ker_eq_nilradical
    (fun B => surjective_and_ker_eq_nilradical_conj (ε.app B).symm
      (ε.app ((discreteReduction k).obj B)) (hβ B) rfl)
    surjective_and_ker_toDiscreteReduction
  obtain ⟨c, hc⟩ := exists_edge_ofAlgebraFunctor_homMk_eq
    ((MapEdge.component θ hθ.1 hθ.2.1 (o.app (op ⦋0⦌) (nerveEquiv.symm R))).ofEq rfl
      (reducedPoints_ofAlgebraFunctor R))
  obtain ⟨f, rfl⟩ := nerve.edgeMk_surjective c
  obtain ⟨s⟩ := (TwoCells.nonempty_compStruct_iff
    (Edge.id (o.app (op ⦋0⦌) (nerveEquiv.symm R)))
    ((MapEdge.component θ hθ.1 hθ.2.1 (o.app (op ⦋0⦌) (nerveEquiv.symm R))).ofEq rfl
      (reducedPoints_ofAlgebraFunctor R)) ((nerve.edgeMk f).map o)).2
    ((congrArg₂ (· ≫ ·) (Truncated.HomotopyCategory.homMk_id _) rfl).trans
      ((Category.id_comp _).trans hc.symm))
  suffices hf : f = (toDiscreteReduction k).app R by
    subst hf
    exact ⟨s⟩
  apply Φ.map_injective
  let x : Edge ((nerveMap Φ).app (op ⦋0⦌) (nerveEquiv.symm R))
      ((nerveMap (discreteReduction k ⋙ Φ)).app (op ⦋0⦌) (nerveEquiv.symm R)) :=
    ((nerve.edgeMk f).map (nerveMap Φ)).ofEq rfl (ComposableArrows.ext₀ rfl)
  have s' : Edge.CompStruct (Edge.id ((nerveMap Φ).app (op ⦋0⦌) (nerveEquiv.symm R)))
      (InfinityCat.componentEdge (o ▷ Δ[1] ≫ θ ≫ p) h₀ h₁ (nerveEquiv.symm R)) x :=
    compStructMap hΦ s rfl (componentEdge_whiskerRight_edge o θ p h₀ h₁ _) rfl
  have e₂ : β.app R = Φ.map ((toDiscreteReduction k).app R) := by
    rw [← cancel_mono (ε.hom.app ((discreteReduction k).obj R)), ε.hom.naturality, ← hγ]
    simp [γ]
  refine ((nerve.homEquiv_edgeMk_map_nerveMap f Φ).symm.trans (nerve.homEquiv_comp s').symm).trans
    (Eq.trans ?_ e₂)
  exact (congrArg (· ≫ _) (nerve.homEquiv_id _)).trans (Category.id_comp _)

variable {X : Over (AlgebraicGeometry.Spec (CommRingCat.of k))}

/-- A point over an algebra, restricted to the reduced quotient of its components. -/
abbrev reduceElements (X : Over (AlgebraicGeometry.Spec (CommRingCat.of k))) :
    ((Scheme.schemePoints (CommRingCat.of k)).obj X).Elements ⥤
      PointedPoints.Points (discreteReduction k) X :=
  CategoryOfElements.map (Functor.whiskerRight (toDiscreteReduction k)
    ((Scheme.schemePoints (CommRingCat.of k)).obj X))

/-- **The de Rham prestack of the stack of a scheme maps to that of the scheme** by a pointwise
equivalence, which after the natural map restricts points to reduced quotients. -/
theorem exists_deRham_schemeDeRham {Y : Prestack k}
    (η : (schemeOrdinaryPoints k).obj X ⟶ Y.obj)
    (hcl : InfinityCat.IsEquivalence (schemeOnClassicalPoints η)) {s : Y ⟶ deRham Y}
    (hs : IsToDeRham s) :
    ∃ φ : deRham Y ⟶ schemeDeRham X, IsPointwiseEquivalence φ ∧
      η.left ≫ Hom.points (s ≫ φ) =
        nerveMap (reduceElements X) ≫
          PointedPoints.toDeRham (ofAlgebraFunctor_reducedPiZero k) := by
  let P := (Scheme.schemePoints (CommRingCat.of k)).obj X
  have hp := ReducedPoints.isDiscreteLeftFibration_elements_small P
  have hπ := leftFibrations_nerveMap_π_small P
  have hq := ClosedSupport.leftFibrations_classicalPointsAlgebra Y
  have := hπ.innerFibration
  have := hq.innerFibration
  have he := hcl.isEquivalenceOver hπ.isCoCartesianFibration hq.isCoCartesianFibration rfl
  obtain ⟨-, e, he₀, ⟨-, W, hW₀, hW₁, hW, -⟩, -⟩ := he
  -- the inverse on ordinary algebras is strict
  have hse : schemeOnClassicalPoints η ≫ e = 𝟙 _ := by
    refine (hp.hom_ext ?_ fun n => ?_).symm
    · rw [Category.id_comp, Category.assoc, he₀]
      rfl
    · refine eq_of_edge_over_degenerate_elements (MapEdge.component W hW₀ hW₁ n) ?_
      change (nerveMap (CategoryOfElements.π P)).app _ (SSet.yonedaEquiv _) = _
      rw [← SSet.yonedaEquiv_comp, Category.assoc, hW, Category.id_comp, lift_fst_assoc,
        SSet.const_comp]
      exact SSet.yonedaEquiv_const_one _
  have heq : InfinityCat.IsEquivalence e := IsEquivalence.of_comp_left hcl
    (hse ▸ isEquivalence_of_isIso (𝟙 (nerve P.Elements : SSet.{u + 1})))
  obtain ⟨φ, hφ, hφe⟩ : ∃ φ : deRham Y ⟶ schemeDeRham X, IsPointwiseEquivalence φ ∧
      Hom.points φ ≫ (DerivedGeometry.fibreProduct (ClassicalPrestack.ofFunctor P).pointsProjection
        (animatedAlgebras.reducedPiZero k)).ι ≫ fst _ _ =
        ClosedSupport.deRhamClassicalPoint Y ≫ e := by
    have hY := ClosedSupport.isPullback_deRhamClassicalPoint Y
    have hX := isPullback_functorDeRham_points P
    let f := hX.lift (ClosedSupport.deRhamClassicalPoint Y ≫ e) (deRham Y).proj
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) he₀).trans hY.w))
    refine ⟨ObjectProperty.homMk (Over.homMk f (hX.lift_snd _ _ _)),
      isPointwiseEquivalence_of_rlp ?_, hX.lift_fst _ _ _⟩
    refine MorphismProperty.of_isPullback (f' := ClosedSupport.deRhamClassicalPoint Y)
      (IsPullback.of_bot ?_ (hX.lift_fst _ _ _).symm hX)
      (hp.rlp_monomorphisms_of_isEquivalence hπ he₀ hq heq)
    exact (congrArg₂ (fun a b => IsPullback (ClosedSupport.deRhamClassicalPoint Y) a b
      (animatedAlgebras.reducedPiZero k)) (hX.lift_snd _ _ _) he₀).mpr hY
  refine ⟨φ, hφ, ?_⟩
  obtain ⟨θ, hθ, H, hH, hH₀, hH₁⟩ := hs
  have hη : η.left ≫ Y.proj =
      nerveMap (CategoryOfElements.π P) ≫ animatedAlgebras.ofAlgebraFunctor k := Over.w η
  have hbase : (η.left ≫ Hom.points (s ≫ φ)) ≫ (schemeDeRham X).proj =
      (nerveMap (reduceElements X) ≫ PointedPoints.toDeRham (ofAlgebraFunctor_reducedPiZero k)) ≫
        (schemeDeRham X).proj :=
    (Category.assoc _ _ _).trans ((congrArg (η.left ≫ ·) (Hom.points_proj (s ≫ φ))).trans
      (hη.trans ((congrArg (nerveMap · ≫ animatedAlgebras.ofAlgebraFunctor k)
        (CategoryOfElements.map_π _).symm).trans ((nerveMap_comp_assoc _ _ _).trans
          ((congrArg (nerveMap (reduceElements X) ≫ ·) (PointedPoints.toDeRham_hom _)).symm.trans
            (Category.assoc _ _ _).symm)))))
  refine (isPullback_functorDeRham_points P).hom_ext
    (hp.hom_ext ?_ fun n => ?_) ?_
  · refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
    refine (congrArg (_ ≫ ·) (isPullback_functorDeRham_points P).w).trans (Eq.trans ?_
      (congrArg (_ ≫ ·) (isPullback_functorDeRham_points P).w).symm)
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hbase).trans (Category.assoc _ _ _))
  swap
  · exact hbase
  obtain ⟨z, rfl⟩ := nerveEquiv.symm.surjective n
  obtain ⟨R, x, rfl⟩ : ∃ R x, z = P.elementsMk R x := ⟨z.1, z.2, rfl⟩
  let w : P.Elements :=
    P.elementsMk ((discreteReduction k).obj R) (P.map ((toDiscreteReduction k).app R) x)
  let f : P.elementsMk R x ⟶ w :=
    CategoryOfElements.homMk _ _ ((toDiscreteReduction k).app R) rfl
  let y := η.left.app (op ⦋0⦌) (nerveEquiv.symm (P.elementsMk R x))
  have hy : Y.proj.app _ y =
      (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌) (nerveEquiv.symm R) :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app hη (op ⦋0⦌)) _).trans
      (congrArg ((animatedAlgebras.ofAlgebraFunctor k).app _) (ComposableArrows.ext₀ rfl))
  obtain ⟨t⟩ := nonempty_compStruct_toDiscreteReduction hθ R
  obtain ⟨e₁, he₁⟩ := exists_vertical_of_compStruct Y.property rfl (Edge.id y)
    (MapEdge.component H hH₀ hH₁ y) ((nerve.edgeMk f).map η.left) t
    ((congrArg (Y.proj.app _) (Edge.id_edge y)).trans ((σ_naturality_apply Y.proj 0 y).trans
      (congrArg ((animatedAlgebras k).σ 0) hy)))
    (proj_component_image hθ hH hH₀ hH₁ hy) (proj_edgeMk_map hη f)
  -- the two classical points
  let v := (ClosedSupport.deRhamClassicalPoint Y).app (op ⦋0⦌) ((Hom.points s).app _ y)
  let v' := (schemeOnClassicalPoints η).app (op ⦋0⦌) (nerveEquiv.symm w)
  have hv₁ : v.1.1 = (Hom.points s ≫
      (DerivedGeometry.fibreProduct Y.proj (animatedAlgebras.reducedPoints k)).ι ≫
      fst _ _).app (op ⦋0⦌) y := rfl
  have hv₂ : v.1.2 = v'.1.2 := by
    change (animatedAlgebras.reducedPiZero k).app (op ⦋0⦌)
      ((Hom.points s ≫ (deRham Y).proj).app (op ⦋0⦌) y) = _
    rw [Hom.points_proj, hy]
    exact (NatTrans.comp_app_apply (animatedAlgebras.ofAlgebraFunctor k) _ _ _).symm.trans
      ((ConcreteCategory.congr_hom (NatTrans.congr_app (ofAlgebraFunctor_reducedPiZero k)
        (op ⦋0⦌)) _).trans (ComposableArrows.ext₀ rfl))
  have mkEdge : ∀ {S T C : SSet.{u + 1}} {p : S ⟶ C} {q : T ⟶ C}
      {v v' : (DerivedGeometry.fibreProduct p q : SSet.{u + 1}) _⦋0⦌} (a : S _⦋1⦌) (b : T _⦋1⦌),
      p.app _ a = q.app _ b → S.δ 1 a = v.1.1 → S.δ 0 a = v'.1.1 → T.δ 1 b = v.1.2 →
        T.δ 0 b = v'.1.2 → ∃ d : Edge v v', d.edge.1.2 = b := fun a b h h₁ h₂ h₃ h₄ =>
    ⟨Edge.mk ⟨(a, b), h⟩ (Subtype.ext (Prod.ext h₁ h₃)) (Subtype.ext (Prod.ext h₂ h₄)), rfl⟩
  obtain ⟨d, hd₂⟩ : ∃ d : Edge v v', d.edge.1.2 = (nerve (CommAlgCat.{u} k)).σ 0 v.1.2 := mkEdge
    (v := v) (v' := v') e₁.edge ((nerve (CommAlgCat.{u} k)).σ 0 v.1.2)
    (he₁.trans ((congrArg ((animatedAlgebras k).σ 0)
      ((congrArg (Y.proj.app _) hv₁.symm).trans v.2)).trans
        (σ_naturality_apply (animatedAlgebras.ofAlgebraFunctor k) 0 v.1.2).symm))
    (e₁.src_eq.trans hv₁.symm) e₁.tgt_eq (δ_comp_σ_succ_apply (i := 0) v.1.2)
    ((δ_comp_σ_self_apply (i := 0) v.1.2).trans hv₂)
  have hd : e.app _ v = e.app _ v' := by
    refine eq_of_edge_over_degenerate_elements (d.map e) ?_
    rw [Edge.map_edge, ← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply, he₀]
    exact hd₂
  change (Hom.points φ ≫ (DerivedGeometry.fibreProduct
    (ClassicalPrestack.ofFunctor P).pointsProjection
    (animatedAlgebras.reducedPiZero k)).ι ≫ fst _ _).app _ ((Hom.points s).app _ y) = _
  rw [hφe]
  refine (hd : e.app (op ⦋0⦌) v = _).trans
    ((ConcreteCategory.congr_hom (NatTrans.congr_app hse (op ⦋0⦌)) _).trans ?_)
  exact ComposableArrows.ext₀ rfl

end SatakeTheory.RankOne.LanglandsSpectral.RankOne

end
