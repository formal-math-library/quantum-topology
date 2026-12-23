/-
Edges over a map of algebras lift along the graph of a map of prestacks if isomorphisms extend.
-/
import Canon.Lemmas.MainEquivalence.Separated.ChartExtension
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Rigid.GraphLifts

/-!
# Graphs over a map of algebras

Let `s : S ⟶ Y` be a map of prestacks and `φ : R ⟶ T` a map of ordinary algebras.  If isomorphisms
over `T` between points of `Y` over `R` and images of points of `S` over `R` come from isomorphisms
over `R`, edges over `φ` lift along the graph of `s`.

## Main definitions and results

* `MainEquivalence.ExtendsOver φ s`: isomorphisms extend.
* `MainEquivalence.liftsOver_graph`: edges over `φ` lift along the graph.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat DerivedGeometry DerivedGeometry.Prestack
open SSet.ArrowVertex (pullbackSimplex fst_pullbackSimplex snd_pullbackSimplex)
open SSet.Truncated.HomotopyCategory (homMk homMk_id)

noncomputable section

namespace MainEquivalence

variable {k : Type u} [CommRing k] {S Y : Prestack k} {R T : CommAlgCat.{u} k}

/-- Isomorphisms over `T` between points over `R` and images of points of `S` over `R` extend. -/
def ExtendsOver (φ : R ⟶ T) (s : S ⟶ Y) : Prop :=
  ∀ {a : S.points _⦋0⦌} {y b : Y.points _⦋0⦌} (u : Edge ((Hom.points s).app _ a) b) (u' : Edge y b),
    Y.proj.app _ u.edge = (discreteEdge φ).edge → Y.proj.app _ u'.edge = (discreteEdge φ).edge →
      ∃ θ : Edge y ((Hom.points s).app _ a),
        Y.proj.app _ θ.edge = (discreteEdge (𝟙 R)).edge ∧ Nonempty (Edge.CompStruct θ u u')

variable {φ : R ⟶ T} {s : S ⟶ Y}

/-- Two edges over `φ` to one point, from a point of `Y` and from the image of a point of `S`, are
sides of a triangle over the triangle of `φ` and an identity. -/
theorem ExtendsOver.exists_simplex (hs : ExtendsOver φ s) {a : S.points _⦋0⦌} {y b : Y.points _⦋0⦌}
    (u : Edge ((Hom.points s).app _ a) b) (u' : Edge y b)
    (hu : Y.proj.app _ u.edge = (discreteEdge φ).edge)
    (hu' : Y.proj.app _ u'.edge = (discreteEdge φ).edge) :
    ∃ t : Y.points _⦋2⦌, Y.points.δ 0 t = u.edge ∧ Y.points.δ 1 t = u'.edge ∧
      Y.proj.app _ t = discreteTriangle (𝟙 R) φ := by
  have hp : leftFibrations Y.proj := Y.property
  have := animatedAlgebras.quasicategory k
  have := quasicategory_of_leftFibrations hp
  obtain ⟨θ, hθ, tθ⟩ := hs u u' hu hu'
  obtain ⟨t, -, ht₀, ht₁, ht⟩ := exists_triangle_over_discrete hp hθ hu
    (by rw [Category.id_comp]; exact hu') ((TwoCells.nonempty_compStruct_iff _ _ _).1 tθ)
  exact ⟨t, ht₀, ht₁, ht⟩

/-- **Factorisation through the graph.**  An edge over `φ` to a point of the graph of `s` factors
through a point of the graph by an edge over the identity. -/
theorem ExtendsOver.exists_factor_graph (hs : ExtendsOver φ s)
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
  obtain ⟨t, ht₀, ht₁, ht⟩ := hs.exists_simplex (η.map (Hom.points s)) c
    ((congrArg (fun m : S.points ⟶ animatedAlgebras k => m.app (op ⦋1⦌) η.edge)
      (Hom.points_proj s)).trans hη) hc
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

/-- **Edges over `φ` lift along the graph of `s`** if isomorphisms extend. -/
theorem liftsOver_graph (hs : ExtendsOver φ s) :
    LiftsOver φ (Hom.points (pathReplacement.proj (Prestack.prod.lift (𝟙 S) s)))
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
  have hξ : IsOverArrow Θ (Prestack.prod S Y).proj (ULiftHom.up.{u, u + 1, u + 1}.map φ) a :=
    ha.trans (hΘ₁ φ).symm
  -- the composite with the path factors through the graph
  obtain ⟨d, hd⟩ := leftFibrations.exists_overComposite_comp hV hξ
    (pathFibreProduct.isOverArrow_vertexPath (f := 𝟙 (Prestack.prod S Y).obj)
      (g := (prod.lift (𝟙 S) s).hom) (z := z) hξ.tgt)
  obtain ⟨w, η, e, t, hη, ht⟩ := hs.exists_factor_graph d (by
    refine hd.long.trans ?_
    rw [Category.comp_id]
    exact hΘ₁ φ)
  obtain ⟨z₀, e₀, hz₀, he₀⟩ := pathFibreProduct.exists_edge_to_of_path
    (f := 𝟙 (Prestack.prod S Y).obj) (g := (prod.lift (𝟙 S) s).hom) (path := e) a η hξ
    (hη.trans (hΘ₁ φ).symm) hd ⟨t, ht.trans (hΘ₂ (𝟙 R) φ).symm⟩
  exact ⟨z₀, hz₀, e₀, ⟨(Edge.CompStruct.idComp a).ofEq rfl he₀.symm rfl⟩⟩

end MainEquivalence
