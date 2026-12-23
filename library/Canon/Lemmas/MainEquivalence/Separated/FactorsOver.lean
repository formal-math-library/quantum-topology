import Canon.Lemmas.DerivedGeometry.SupportConditions.ChartAtlas.ProductPoints
import Canon.Lemmas.MainEquivalence.Separated.GraphArcs

/-!
# Points of the source of a map over a subalgebra

Let `i : L ⟶ Y` be a map of prestacks and `φ : R ⟶ T` a map of ordinary algebras.  We consider maps
such that a point of `Y` over `R` comes from `L` as soon as it does over `T`.  Then edges over `φ`
lift along `i`, and isomorphisms over `T` between points of `Y` over `R` and images of points of
`S` over `R` under `S ⟶ L ⟶ Y` extend as soon as they do for `S ⟶ L`.

## Main definitions and results

* `MainEquivalence.FactorsOver φ i`
* `MainEquivalence.ExtendsOver.comp`
* `MainEquivalence.FactorsOver.liftsOver`
* `MainEquivalence.liftsInjections_of_liftsOver`
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat DerivedGeometry DerivedGeometry.Prestack
open SatakeTheory.CoarseFunctor (LiftsInjections)
open SSet.Truncated.HomotopyCategory (homMk homMk_id)

noncomputable section

namespace MainEquivalence

variable {k : Type u} [CommRing k] {S L Y : Prestack k} {R T : CommAlgCat.{u} k}

/-- Edges compose to edges over the composites of their maps. -/
theorem exists_comp_over {P : SSet.{u + 1}} {p : P ⟶ animatedAlgebras k} (hp : leftFibrations p)
    {x y z : DiscretePoint p} (a : Edge x.pt y.pt) (b : Edge y.pt z.pt) :
    ∃ c : Edge x.pt z.pt,
      p.app _ c.edge = (discreteEdge (DiscretePoint.hom a ≫ DiscretePoint.hom b)).edge ∧
        homMk (V := (truncation 2).obj P) a.toTruncated ≫ homMk b.toTruncated =
          homMk c.toTruncated := by
  have := animatedAlgebras.quasicategory k
  have := quasicategory_of_leftFibrations hp
  obtain ⟨c₀, hc₀⟩ := TwoCells.exists_homMk_eq
    (homMk (V := (truncation 2).obj P) a.toTruncated ≫ homMk b.toTruncated)
  obtain ⟨c, hc, h⟩ := DiscretePoint.exists_edge_over_homMk hp c₀
  refine ⟨c, ?_, hc₀.symm.trans h.symm⟩
  rw [hc, DiscretePoint.hom_eq_of_comp_eq hc₀.symm]

/-- A point of `Y` over `R` comes from `L` if it does over `T`: edges over `φ` to images of points
of `L` are, up to isomorphism, images of edges. -/
def FactorsOver (φ : R ⟶ T) (i : L ⟶ Y) : Prop :=
  ∀ ⦃y : Y.points _⦋0⦌⦄ ⦃l : L.points _⦋0⦌⦄ (u : Edge y ((Hom.points i).app _ l)),
    Y.proj.app _ u.edge = (discreteEdge φ).edge →
      ∃ (l' : L.points _⦋0⦌) (w : Edge y ((Hom.points i).app _ l')) (v : Edge l' l),
        Y.proj.app _ w.edge = (discreteEdge (𝟙 R)).edge ∧
          L.proj.app _ v.edge = (discreteEdge φ).edge ∧
            Nonempty (Edge.CompStruct w (v.map (Hom.points i)) u)

variable {φ : R ⟶ T} {s : S ⟶ L} {i : L ⟶ Y}

variable (k) in
/-- Ordinary algebras, with lifted maps, among animated algebras. -/
def liftedAlgebras : nerve (ULiftHom.{u + 1} (CommAlgCat.{u} k)) ⟶ animatedAlgebras k :=
  (RelativeLocalization.nerveDownIso (CommAlgCat.{u} k)).hom ≫ animatedAlgebras.ofAlgebraFunctor k

/-- The edge of a lifted map. -/
theorem liftedAlgebras_mk₁ {A B : CommAlgCat.{u} k} (χ : A ⟶ B) :
    (liftedAlgebras k).app (op ⦋1⦌) (ComposableArrows.mk₁ (ULiftHom.up.{u, u + 1, u + 1}.map χ)) =
      (discreteEdge χ).edge :=
  congrArg ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋1⦌))
    (ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm)

/-- The triangle of two lifted maps. -/
theorem liftedAlgebras_mk₂ {A B C : CommAlgCat.{u} k} (χ : A ⟶ B) (ψ : B ⟶ C) :
    (liftedAlgebras k).app (op ⦋2⦌) (ComposableArrows.mk₂ (ULiftHom.up.{u, u + 1, u + 1}.map χ)
      (ULiftHom.up.{u, u + 1, u + 1}.map ψ)) = discreteTriangle χ ψ :=
  congrArg ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋2⦌))
    (ComposableArrows.ext₂ rfl rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
      ((Category.id_comp _).trans (Category.comp_id _)).symm)

/-- **Edges over `φ` lift along `i`.** -/
theorem FactorsOver.liftsOver (hi : FactorsOver φ i) :
    LiftsOver φ (Hom.points (pathReplacement.proj i)) Y.proj := by
  intro v z a ha
  have hY : leftFibrations Y.proj := Y.property
  have := animatedAlgebras.quasicategory k
  have := quasicategory_of_leftFibrations hY
  have hξ : IsOverArrow (liftedAlgebras k) Y.proj (ULiftHom.up.{u, u + 1, u + 1}.map φ) a :=
    ha.trans (liftedAlgebras_mk₁ φ).symm
  obtain ⟨d, hd⟩ := leftFibrations.exists_overComposite_comp hY hξ
    (pathFibreProduct.isOverArrow_vertexPath (f := 𝟙 Y.obj) (g := i.hom) (z := z) hξ.tgt)
  have hd' : Y.proj.app _ d.edge = (discreteEdge φ).edge := by
    refine hd.long.trans ?_
    rw [Category.comp_id]
    exact liftedAlgebras_mk₁ φ
  obtain ⟨l, w, v', hw, hv', t⟩ := hi d hd'
  obtain ⟨t, ht₂, ht₀, ht₁, ht⟩ := exists_triangle_over_discrete (b := v'.map (Hom.points i)) hY hw
    ((congrArg (fun q : L.points ⟶ animatedAlgebras k => q.app (op ⦋1⦌) v'.edge)
      (Hom.points_proj i)).trans hv') (by rwa [Category.id_comp])
    ((TwoCells.nonempty_compStruct_iff _ _ _).1 t)
  obtain ⟨z₀, e₀, hz₀, he₀⟩ := pathFibreProduct.exists_edge_to_of_path (f := 𝟙 Y.obj)
    (g := i.hom) (path := w) a v' hξ (hv'.trans (liftedAlgebras_mk₁ φ).symm) hd
    ⟨Edge.CompStruct.mk t ht₂ ht₀ ht₁, ht.trans (liftedAlgebras_mk₂ (𝟙 R) φ).symm⟩
  exact ⟨z₀, hz₀, e₀, ⟨(Edge.CompStruct.idComp a).ofEq rfl he₀.symm rfl⟩⟩

/-- Maps that lift edges over every injective map lift injections. -/
theorem liftsInjections_of_liftsOver {P Q : SSet.{u + 1}} {p : P ⟶ animatedAlgebras k}
    (hp : leftFibrations p) {π : Q ⟶ P}
    (h : ∀ {R T : CommAlgCat.{u} k} {φ : R ⟶ T}, Function.Injective φ.hom → LiftsOver φ π p) :
    LiftsInjections π p := by
  intro v z a ha
  have := animatedAlgebras.quasicategory k
  have := quasicategory_of_leftFibrations hp
  obtain ⟨a', ha', t⟩ := DiscretePoint.exists_edge_over hp (x := v) (y := z.map π rfl) a
  obtain ⟨z₀, hz₀, e, t'⟩ := h ha v.pt z.pt a' ha'
  refine ⟨z₀, hz₀, e, (TwoCells.nonempty_compStruct_iff _ _ _).2 ?_⟩
  exact ((TwoCells.nonempty_compStruct_iff _ _ _).1 t').trans
    (((congrArg (· ≫ _) (homMk_id _)).trans (Category.id_comp _)).symm.trans
      ((TwoCells.nonempty_compStruct_iff _ _ _).1 t))

/-- **Extension of isomorphisms along a composite.** -/
theorem ExtendsOver.comp (hs : ExtendsOver φ s) (hi : FactorsOver φ i) :
    ExtendsOver φ (s ≫ i) := by
  intro a y b u u' hu hu'
  have hL : leftFibrations L.proj := L.property
  have hY : leftFibrations Y.proj := Y.property
  have := animatedAlgebras.quasicategory k
  have := quasicategory_of_leftFibrations hL
  have := quasicategory_of_leftFibrations hY
  have pi : ∀ {n : ℕ} (x : L.points _⦋n⦌), Y.proj.app _ ((Hom.points i).app _ x) =
      L.proj.app _ x := fun x =>
    congrArg (fun q : L.points ⟶ animatedAlgebras k => q.app _ x) (Hom.points_proj i)
  have src : ∀ {x : Y.points _⦋0⦌} (e : Edge x b), Y.proj.app _ e.edge = (discreteEdge φ).edge →
      Y.proj.app _ x = discreteVertex R := fun e he => by
    rw [← e.src_eq, δ_naturality_apply, he]
    exact (discreteEdge φ).src_eq
  have hb : Y.proj.app _ b = discreteVertex T := by
    rw [← u.tgt_eq, δ_naturality_apply, hu]
    exact (discreteEdge φ).tgt_eq
  let x : L.points _⦋0⦌ := (Hom.points s).app _ a
  have hx : L.proj.app _ x = discreteVertex R := (pi x).symm.trans (src u hu)
  obtain ⟨l, hl, v₀, hv₀, -⟩ := DiscretePoint.exists_lift hL ⟨x, R, hx⟩ φ
  let X : DiscretePoint Y.proj := ⟨(Hom.points i).app _ x, R, src u hu⟩
  let Y₀ : DiscretePoint Y.proj := ⟨y, R, src u' hu'⟩
  let B : DiscretePoint Y.proj := ⟨b, T, hb⟩
  let B' : DiscretePoint Y.proj := ⟨(Hom.points i).app _ l, T, (pi l).trans hl⟩
  have eu : DiscretePoint.hom (x := X) (y := B) u = φ := DiscretePoint.hom_eq_of_edge hu
  have eu' : DiscretePoint.hom (x := Y₀) (y := B) u' = φ := DiscretePoint.hom_eq_of_edge hu'
  have ev : DiscretePoint.hom (x := X) (y := B') (v₀.map (Hom.points i)) = φ :=
    DiscretePoint.hom_eq_of_edge ((pi _).trans hv₀)
  -- the point over `T` is the image of a point of `L`
  obtain ⟨c, hc, tc⟩ := DiscretePoint.exists_factor hY (x := X) (y := B) (z := B') u
    (v₀.map (Hom.points i)) (φ := 𝟙 T) (by rw [eu, ev, Category.comp_id])
  have ec : DiscretePoint.hom (x := B) (y := B') c = 𝟙 T := DiscretePoint.hom_eq_of_edge hc
  obtain ⟨u'', hu'', tu⟩ := exists_comp_over hY (x := Y₀) (y := B) (z := B') u' c
  rw [eu', ec, Category.comp_id] at hu''
  obtain ⟨l', w, v, hw, hv, tw⟩ := hi u'' hu''
  obtain ⟨θ, hθ, tθ⟩ := hs v₀ v hv₀ hv
  let X' : DiscretePoint Y.proj := ⟨(Hom.points i).app _ l', R, by
    rw [← w.tgt_eq, δ_naturality_apply, hw]
    exact (discreteEdge (𝟙 R)).tgt_eq⟩
  obtain ⟨Θ, hΘ, tΘ⟩ := exists_comp_over hY (x := Y₀) (y := X') (z := X) w (θ.map (Hom.points i))
  rw [DiscretePoint.hom_eq_of_edge (x := Y₀) (y := X') hw,
    DiscretePoint.hom_eq_of_edge (x := X') (y := X) (e := θ.map (Hom.points i))
      ((pi _).trans hθ), Category.comp_id] at hΘ
  have iso : IsIso (DiscretePoint.hom (x := B) (y := B') c) := ec ▸ inferInstance
  have := (CoreKan.isInvertibleEdge_iff_isIso _).1 (DiscretePoint.isInvertibleEdge hY
    (x := B) (y := B') c)
  refine ⟨Θ, hΘ, (TwoCells.nonempty_compStruct_iff _ _ _).2 ?_⟩
  rw [← cancel_mono (homMk (V := (truncation 2).obj Y.points) c.toTruncated)]
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
    ((TwoCells.nonempty_compStruct_iff _ _ _).1 tc)).trans ?_)
  refine ((congrArg (· ≫ _) tΘ.symm).trans ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
    ((TwoCells.nonempty_compStruct_iff _ _ _).1 (tθ.map fun t => t.map (Hom.points i)))))).trans ?_
  exact ((TwoCells.nonempty_compStruct_iff _ _ _).1 tw).trans tu.symm

end MainEquivalence
