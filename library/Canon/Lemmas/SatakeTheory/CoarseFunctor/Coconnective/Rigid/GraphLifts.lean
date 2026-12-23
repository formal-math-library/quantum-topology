import Canon.DerivedGeometry.IntegralTransform.PathReplacement
import Canon.DerivedGeometry.PrestackProduct
import Canon.Lemmas.DerivedGeometry.SupportConditions.ChartAtlas.DiscreteTriangles
import Canon.Lemmas.InfinityCat.PathFibreProductEdges
import Canon.Lemmas.InfinityCat.RelativeLocalization.Large
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Rigid.CartesianInjections

/-!
# Injections lift along graphs

Let `s : S ⟶ Y` be a map to a prestack with cartesian injections.  A point of the path replacement
of its graph is a point of `S × Y` with a path to a point of the graph.  If the point of `S × Y`
comes from a subalgebra, so does the path: edges over injective maps lift along the projection of
the path replacement.

## Main results

* `SatakeTheory.CoarseFunctor.HasCartesianInjections.exists_factor_graph`: the path.
* `SatakeTheory.CoarseFunctor.liftsInjections_graph`: graphs lift injections.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat DerivedGeometry DerivedGeometry.Prestack
open SSet.ArrowVertex (pullbackSimplex fst_pullbackSimplex snd_pullbackSimplex)
open SSet.Truncated.HomotopyCategory (homMk homMk_id)

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

/-- The degenerate triangle at the start of the edge of a map. -/
theorem σ_zero_discreteEdge {R S : CommAlgCat.{u} k} (φ : R ⟶ S) :
    (animatedAlgebras k).σ 0 (discreteEdge φ).edge = discreteTriangle (𝟙 R) φ := by
  refine (σ_naturality_apply (animatedAlgebras.ofAlgebraFunctor k) 0 _).symm.trans (congrArg _ ?_)
  refine SSet.ext_two_of_isStrictSegal ?_ ?_
  · rw [nerve.δ₂_mk₂_eq]
    refine (δ_comp_σ_of_gt_apply (i := (1 : Fin 2)) (j := 0) (by decide) _).trans ?_
    exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
  · rw [nerve.δ₀_mk₂_eq]
    exact δ_comp_σ_self_apply (i := (0 : Fin 2)) _

end DerivedGeometry

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [CommRing k] {S Y : Prestack k}

/-- Two edges to one point over an injective map of ordinary algebras are sides of a triangle over
the triangle of this map and an identity. -/
theorem HasCartesianInjections.exists_simplex (hY : HasCartesianInjections Y)
    {R T : CommAlgCat.{u} k} {φ : R ⟶ T} (hφ : Function.Injective φ.hom)
    {y y' b : Y.points _⦋0⦌} (c : Edge y b) (c' : Edge y' b)
    (hc : Y.proj.app _ c.edge = (discreteEdge φ).edge)
    (hc' : Y.proj.app _ c'.edge = (discreteEdge φ).edge) :
    ∃ t : Y.points _⦋2⦌, Y.points.δ 0 t = c'.edge ∧ Y.points.δ 1 t = c.edge ∧
      Y.proj.app _ t = discreteTriangle (𝟙 R) φ := by
  have hp : leftFibrations Y.proj := Y.property
  have := animatedAlgebras.quasicategory k
  have := quasicategory_of_leftFibrations hp
  have src : ∀ {x : Y.points _⦋0⦌} (e : Edge x b), Y.proj.app _ e.edge = (discreteEdge φ).edge →
      Y.proj.app _ x = discreteVertex R := fun e he => by
    rw [← e.src_eq, δ_naturality_apply, he]
    exact (discreteEdge φ).src_eq
  have hb : Y.proj.app _ b = discreteVertex T := by
    rw [← c.tgt_eq, δ_naturality_apply, hc]
    exact (discreteEdge φ).tgt_eq
  let P : DiscretePoint Y.proj := ⟨y, R, src c hc⟩
  let P' : DiscretePoint Y.proj := ⟨y', R, src c' hc'⟩
  let Q : DiscretePoint Y.proj := ⟨b, T, hb⟩
  have e₁ : DiscretePoint.hom (x := P) (y := Q) c = φ := DiscretePoint.hom_eq_of_edge hc
  have e₂ : DiscretePoint.hom (x := P') (y := Q) c' = φ := DiscretePoint.hom_eq_of_edge hc'
  obtain ⟨θ₀, hθ₀, tθ₀⟩ := hY (a := P) (a' := P') (b := Q) c c' (𝟙 R)
    (by rw [e₁, e₂, Category.id_comp]) (by rwa [e₂])
  obtain ⟨θ, hθ, tθ⟩ := DiscretePoint.exists_edge_over hp (x := P) (y := P') θ₀
  rw [hθ₀] at hθ
  have h : homMk (V := (truncation 2).obj Y.points) θ.toTruncated = homMk θ₀.toTruncated :=
    ((congrArg (· ≫ _) (homMk_id _)).trans (Category.id_comp _)).symm.trans
      ((TwoCells.nonempty_compStruct_iff _ _ _).1 tθ)
  obtain ⟨t, -, ht₀, ht₁, ht⟩ := exists_triangle_over_discrete hp hθ hc'
    (by rw [Category.id_comp]; exact hc)
    ((congrArg (· ≫ _) h).trans ((TwoCells.nonempty_compStruct_iff _ _ _).1 tθ₀))
  exact ⟨t, ht₀, ht₁, ht⟩

/-- **Factorisation through the graph.**  An edge over an injective map of ordinary algebras to a
point of the graph of `s` factors through a point of the graph by an edge over the identity. -/
theorem HasCartesianInjections.exists_factor_graph (hY : HasCartesianInjections Y) (s : S ⟶ Y)
    {R T : CommAlgCat.{u} k} {φ : R ⟶ T} (hφ : Function.Injective φ.hom)
    {v : (Prestack.prod S Y).points _⦋0⦌} {u : S.points _⦋0⦌}
    (d : Edge v ((Hom.points (prod.lift (𝟙 S) s)).app _ u))
    (hd : (Prestack.prod S Y).proj.app _ d.edge = (discreteEdge φ).edge) :
    ∃ (w : S.points _⦋0⦌) (η : Edge w u) (e : Edge v ((Hom.points (prod.lift (𝟙 S) s)).app _ w))
      (t : Edge.CompStruct e (η.map (Hom.points (prod.lift (𝟙 S) s))) d),
      S.proj.app _ η.edge = (discreteEdge φ).edge ∧
      (Prestack.prod S Y).proj.app _ t.simplex = discreteTriangle (𝟙 R) φ := by
  let V := Prestack.prod S Y
  let f := Hom.points (prod.lift (𝟙 S) s)
  let p₁ := Hom.points (prod.fst S Y)
  let p₂ := Hom.points (prod.snd S Y)
  have h₁ : f ≫ p₁ = 𝟙 _ := Limits.pullback.lift_fst _ _ _
  have h₂ : f ≫ p₂ = Hom.points s := Limits.pullback.lift_snd _ _ _
  let η : Edge (p₁.app _ v) u :=
    (d.map p₁).ofEq rfl (congrArg (fun m : S.points ⟶ S.points => m.app (op ⦋0⦌) u) h₁)
  let c : Edge (p₂.app _ v) ((Hom.points s).app _ u) :=
    (d.map p₂).ofEq rfl (congrArg (fun m : S.points ⟶ Y.points => m.app (op ⦋0⦌) u) h₂)
  have hη : S.proj.app _ η.edge = (discreteEdge φ).edge :=
    (congrArg (fun m : V.points ⟶ animatedAlgebras k => m.app (op ⦋1⦌) d.edge)
      (Hom.points_proj (prod.fst S Y))).trans hd
  have hc : Y.proj.app _ c.edge = (discreteEdge φ).edge :=
    (congrArg (fun m : V.points ⟶ animatedAlgebras k => m.app (op ⦋1⦌) d.edge)
      (Hom.points_proj (prod.snd S Y))).trans hd
  obtain ⟨t, ht₀, ht₁, ht⟩ := hY.exists_simplex hφ c (η.map (Hom.points s)) hc
    ((congrArg (fun m : S.points ⟶ animatedAlgebras k => m.app (op ⦋1⦌) η.edge)
      (Hom.points_proj s)).trans hη)
  have hT : S.proj.app _ (S.points.σ 0 η.edge) = Y.proj.app _ t := by
    rw [σ_naturality_apply, hη, σ_zero_discreteEdge, ht]
  let T : V.points _⦋2⦌ := pullbackSimplex (S.points.σ 0 η.edge) t hT
  have hT₁ : p₁.app _ T = S.points.σ 0 η.edge := fst_pullbackSimplex _ _ hT
  have hT₂ : p₂.app _ T = t := snd_pullbackSimplex _ _ hT
  have d₀ : V.points.δ 0 T = (η.map f).edge := pullbackSimplex_ext
    ((δ_naturality_apply p₁ 0 T).trans ((congrArg _ hT₁).trans
      ((δ_comp_σ_self_apply (i := (0 : Fin 2)) _).trans
        (congrArg (fun m : S.points ⟶ S.points => m.app (op ⦋1⦌) η.edge) h₁).symm)))
    ((δ_naturality_apply p₂ 0 T).trans ((congrArg _ hT₂).trans
      (ht₀.trans (congrArg (fun m : S.points ⟶ Y.points => m.app (op ⦋1⦌) η.edge) h₂).symm)))
  have d₁ : V.points.δ 1 T = d.edge := pullbackSimplex_ext
    ((δ_naturality_apply p₁ 1 T).trans ((congrArg _ hT₁).trans
      (δ_comp_σ_succ_apply (i := (0 : Fin 2)) _)))
    ((δ_naturality_apply p₂ 1 T).trans ((congrArg _ hT₂).trans ht₁))
  exact ⟨_, η, Edge.mk (V.points.δ 2 T)
      ((δ_comp_δ_apply (i := (1 : Fin 2)) (j := 1) le_rfl T).trans
        ((congrArg (V.points.δ 1) d₁).trans d.src_eq))
      ((δ_comp_δ_apply (i := (0 : Fin 2)) (j := 1) (by decide) T).trans
        ((congrArg (V.points.δ 1) d₀).trans (η.map f).src_eq)),
    Edge.CompStruct.mk T rfl d₀ d₁, hη, (congrArg (Y.proj.app (op ⦋2⦌)) hT₂).trans ht⟩

/-- **The graph of a map to a prestack with cartesian injections** lifts injections. -/
theorem liftsInjections_graph (hY : HasCartesianInjections Y) (s : S ⟶ Y) :
    LiftsInjections (Hom.points (pathReplacement.proj (Prestack.prod.lift (𝟙 S) s)))
      (Prestack.prod S Y).proj := by
  intro v z a ha
  have hV : leftFibrations (Prestack.prod S Y).proj := (Prestack.prod S Y).property
  -- ordinary algebras with lifted maps
  let Θ := (RelativeLocalization.nerveDownIso (CommAlgCat.{u} k)).hom ≫
    animatedAlgebras.ofAlgebraFunctor k
  have hΘ₁ : ∀ {A B : CommAlgCat.{u} k} (χ : A ⟶ B), Θ.app (op ⦋1⦌)
      (ComposableArrows.mk₁ (ULiftHom.up.{u, u + 1, u + 1}.map χ)) = (discreteEdge χ).edge :=
    fun χ => congrArg ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋1⦌))
      (ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm)
  have hΘ₂ : ∀ {A B C : CommAlgCat.{u} k} (χ : A ⟶ B) (ψ : B ⟶ C), Θ.app (op ⦋2⦌)
      (ComposableArrows.mk₂ (ULiftHom.up.{u, u + 1, u + 1}.map χ)
        (ULiftHom.up.{u, u + 1, u + 1}.map ψ)) = discreteTriangle χ ψ :=
    fun χ ψ => congrArg ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋2⦌))
      (ComposableArrows.ext₂ rfl rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
        ((Category.id_comp _).trans (Category.comp_id _)).symm)
  obtain ⟨a', ha', ta⟩ := DiscretePoint.exists_edge_over hV (x := v) (y := z.map _ rfl) a
  generalize DiscretePoint.hom (x := v) (y := z.map _ rfl) a = φ at ha ha'
  have hξ : IsOverArrow Θ (Prestack.prod S Y).proj (ULiftHom.up.{u, u + 1, u + 1}.map φ) a' :=
    ha'.trans (hΘ₁ φ).symm
  -- the composite with the path factors through the graph
  obtain ⟨d, hd⟩ := leftFibrations.exists_overComposite_comp hV hξ
    (pathFibreProduct.isOverArrow_vertexPath (f := 𝟙 (Prestack.prod S Y).obj)
      (g := (prod.lift (𝟙 S) s).hom) (z := z.pt) hξ.tgt)
  obtain ⟨w, η, e, t, hη, ht⟩ := hY.exists_factor_graph s ha d (by
    refine hd.long.trans ?_
    rw [Category.comp_id]
    exact hΘ₁ φ)
  obtain ⟨z₀, e₀, hz₀, he₀⟩ := pathFibreProduct.exists_edge_to_of_path
    (f := 𝟙 (Prestack.prod S Y).obj) (g := (prod.lift (𝟙 S) s).hom) (path := e) a' η hξ
    (hη.trans (hΘ₁ φ).symm) hd ⟨t, ht.trans (hΘ₂ (𝟙 v.R) φ).symm⟩
  exact ⟨z₀, hz₀, e₀, ta.map fun t => t.ofEq rfl he₀.symm rfl⟩

end SatakeTheory.CoarseFunctor
