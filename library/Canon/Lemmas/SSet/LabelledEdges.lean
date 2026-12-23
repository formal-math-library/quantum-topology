import Canon.AlgebraicTopology.Quasicategory.ConeOpDuality
import Canon.AlgebraicTopology.Quasicategory.Limit
import Canon.AlgebraicTopology.Quasicategory.LimitOfDiagram
import Canon.Lemmas.SSet.ContractibleCompact
import Canon.AlgebraicTopology.Quasicategory.Operad.Basic
import Canon.Lemmas.Quasicategory.InitialVertex
import Canon.Lemmas.Quasicategory.NerveLimit
import Canon.InfinityCat.Equivalence

/-!
# A contractible simplicial set with many edges

The `n`-simplices of `SSet.labelledEdges E e₀` are the labellings of the edges of `Δⁿ` by `E` with
`e₀` on degenerate edges.  It has one vertex and the edges are the labels; as every labelling of
the edges of a simplicial subset extends, it is a contractible Kan complex.  It is the nerve of no
category once `E` has two elements, so it is a model in which spaces of maps are not discrete.
In a contractible simplicial set every cone is a limit cone.

## Main results

* `SSet.labelledEdges.trivialFibrations_toUnit`: it is contractible.
* `SSet.labelledEdges.ofLabels`: the map to it given by a labelling of edges.
* `SSet.labelledEdges.isInvertibleEdge`: all its edges are invertible.
* `SSet.isLimitCone_of_contractible`: cones in a contractible simplicial set are limit cones.
* `SSet.exists_limitCone_const`: the constant cone over a constant discrete diagram.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits Simplicial
  Opposite

namespace SSet

/-- The simplicial set whose simplices are labellings of edges, `e₀` on degenerate ones. -/
def labelledEdges (E : Type u) (e₀ : E) : SSet.{u} where
  obj k := {f : (⦋1⦌ ⟶ k.unop) → E // ∀ v : ⦋0⦌ ⟶ k.unop, f (SimplexCategory.σ 0 ≫ v) = e₀}
  map α := ↾fun f => ⟨fun g => f.1 (g ≫ α.unop), fun v => by
    simpa only [Category.assoc] using f.2 (v ≫ α.unop)⟩
  map_id _ := by
    ext f g
    exact congrArg f.1 (Category.comp_id _)
  map_comp _ _ := by
    ext f
    rfl

namespace labelledEdges

variable {E : Type u} {e₀ : E}

/-- Simplices with the same labels on all edges are equal. -/
theorem ext {k : SimplexCategoryᵒᵖ} {f g : (labelledEdges E e₀).obj k}
    (h : ∀ e, f.1 e = g.1 e) : f = g :=
  Subtype.ext (funext h)

/-- There is one vertex. -/
theorem subsingleton_vertex : Subsingleton ((labelledEdges E e₀) _⦋0⦌) :=
  ⟨fun f g => ext fun e => by
    obtain rfl : e = SimplexCategory.σ 0 ≫ 𝟙 _ := SimplexCategory.Hom.ext _ _
      (OrderHom.ext _ _ (funext fun i => Subsingleton.elim (α := Fin 1) _ _))
    exact (f.2 _).trans (g.2 _).symm⟩

/-- The vertex. -/
def vertex (E : Type u) (e₀ : E) : (labelledEdges E e₀) _⦋0⦌ :=
  ⟨fun _ => e₀, fun _ => rfl⟩

/-- The loop with label `a`. -/
def loop (a : E) : Edge (vertex E e₀) (vertex E e₀) :=
  haveI := subsingleton_vertex (E := E) (e₀ := e₀)
  Edge.mk ⟨fun g => if g.toOrderHom 0 = g.toOrderHom 1 then e₀ else a,
    fun _ => if_pos (congrArg _ (Subsingleton.elim (α := Fin 1) _ _))⟩
    (Subsingleton.elim _ _) (Subsingleton.elim _ _)

/-- Loops with different labels differ. -/
theorem loop_injective : Function.Injective (loop (e₀ := e₀) (E := E)) := fun _ _ h =>
  congrArg (fun e : Edge (vertex E e₀) (vertex E e₀) => e.edge.1 (𝟙 ⦋1⦌)) h

/-- The map to the point is a trivial fibration: every labelling of the edges of a sphere
extends. -/
theorem trivialFibrations_toUnit (E : Type u) (e₀ : E) :
    trivialFibrations (toUnit (labelledEdges E e₀)) := by
  classical
  rw [trivialFibrations_toUnit_iff_boundary]
  intro n s
  let φ : (⦋1⦌ ⟶ ⦋n⦌) → E := fun g =>
    if h : stdSimplex.objEquiv.symm g ∈ (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).obj (op ⦋1⦌)
      then (s.app _ ⟨_, h⟩).1 (𝟙 _) else e₀
  have hφ : ∀ v : ⦋0⦌ ⟶ ⦋n⦌, φ (SimplexCategory.σ 0 ≫ v) = e₀ := fun v => by
    unfold φ
    split_ifs with h
    · have hv : stdSimplex.objEquiv.symm v ∈
          (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).obj (op ⦋0⦌) := by
        have := (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).map (SimplexCategory.δ (0 : Fin 2)).op h
        simp only [Set.mem_preimage, stdSimplex.map_apply, Equiv.apply_symm_apply,
          Quiver.Hom.unop_op] at this
        rw [← Category.assoc,
          SimplexCategory.δ_comp_σ_self' (j := 0) (i := 0) rfl, Category.id_comp] at this
        exact this
      have h' := NatTrans.naturality_apply s (SimplexCategory.σ (0 : Fin 1)).op ⟨_, hv⟩
      refine (congrArg (fun x => x.1 (𝟙 ⦋1⦌)) h').trans ?_
      refine Eq.trans ?_ ((s.app _ ⟨_, hv⟩).2 (𝟙 _))
      exact congrArg (s.app _ ⟨_, hv⟩).1 ((Category.id_comp _).trans (Category.comp_id _).symm)
    · rfl
  refine ⟨yonedaEquiv.symm ⟨φ, hφ⟩, ?_⟩
  ext k ⟨x, hx⟩
  obtain ⟨x, rfl⟩ := stdSimplex.objEquiv.symm.surjective x
  refine ext fun g => ?_
  have hg : stdSimplex.objEquiv.symm (g ≫ x) ∈
      (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).obj (op ⦋1⦌) :=
    (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).map g.op hx
  have h' := NatTrans.naturality_apply s g.op ⟨_, hx⟩
  change φ (g ≫ x) = _
  unfold φ
  rw [dif_pos hg]
  refine (congrArg (fun y => y.1 (𝟙 ⦋1⦌)) h').trans ?_
  exact congrArg (s.app _ ⟨_, hx⟩).1 (Category.id_comp g)

/-- The map to the labelled simplicial set of a labelling of edges, `e₀` on degenerate ones. -/
def ofLabels {A : SSet.{u}} (φ : A _⦋1⦌ → E) (hφ : ∀ a, φ (A.σ 0 a) = e₀) :
    A ⟶ labelledEdges E e₀ where
  app k := ↾fun a => ⟨fun g => φ (A.map g.op a), fun v => by
    show φ (A.map (SimplexCategory.σ 0 ≫ v).op a) = e₀
    rw [op_comp, Functor.map_comp]
    exact hφ (A.map v.op a)⟩
  naturality k l α := by
    ext a
    exact Subtype.ext (funext fun g => congrArg φ (by
      show A.map g.op (A.map α a) = A.map (g ≫ α.unop).op a
      rw [op_comp, Functor.map_comp]
      rfl))

/-- The triangle with the labels `a`, `b` and `c` on the edges `01`, `12` and `02`. -/
def triangle (a b c : E) : (labelledEdges E e₀) _⦋2⦌ :=
  ⟨fun g => if g.toOrderHom 0 = g.toOrderHom 1 then e₀
    else if g.toOrderHom 1 = 1 then a else if g.toOrderHom 0 = 1 then b else c,
    fun _ => if_pos (congrArg _ (Subsingleton.elim (α := Fin 1) _ _))⟩

/-- An edge is determined by its label. -/
theorem edge_ext {f g : (labelledEdges E e₀) _⦋1⦌} (h : f.1 (𝟙 _) = g.1 (𝟙 _)) : f = g := by
  refine ext fun e => ?_
  by_cases he : e.toOrderHom 0 = e.toOrderHom 1
  · have hq : e = SimplexCategory.σ 0 ≫ SimplexCategory.const ⦋0⦌ _ (e.toOrderHom 0) :=
      SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => by
        fin_cases i
        · rfl
        · exact he.symm))
    rw [hq]
    exact (f.2 _).trans (g.2 _).symm
  · have key : ∀ a b : Fin 2, a ≤ b → a ≠ b → a = 0 ∧ b = 1 := by decide
    have h01 := key _ _ (e.toOrderHom.monotone (Fin.zero_le 1)) he
    obtain rfl : e = 𝟙 _ := SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => by
      fin_cases i
      · exact h01.1
      · exact h01.2))
    exact h

/-- The faces of the triangle are the edges with its labels. -/
theorem δ_triangle (a b c : E) :
    (labelledEdges E e₀).δ 2 (triangle a b c) = (loop a).edge ∧
      (labelledEdges E e₀).δ 0 (triangle a b c) = (loop b).edge ∧
      (labelledEdges E e₀).δ 1 (triangle a b c) = (loop c).edge :=
  ⟨edge_ext rfl, edge_ext rfl, edge_ext rfl⟩

/-- Every edge is a loop with its label. -/
theorem eq_loop_edge (f : (labelledEdges E e₀) _⦋1⦌) : f = (loop (f.1 (𝟙 _))).edge :=
  edge_ext rfl

/-- All edges are invertible. -/
theorem isInvertibleEdge {x y : (labelledEdges E e₀) _⦋0⦌} (f : Edge x y) :
    InfinityCat.IsInvertibleEdge f := by
  have := subsingleton_vertex (E := E) (e₀ := e₀)
  let g : Edge y x := (loop e₀).ofEq (Subsingleton.elim _ _) (Subsingleton.elim _ _)
  refine ⟨g, g, ⟨Edge.CompStruct.mk (triangle (f.edge.1 (𝟙 _)) e₀ e₀) ?_ ?_ ?_⟩,
    ⟨Edge.CompStruct.mk (triangle e₀ (f.edge.1 (𝟙 _)) e₀) ?_ ?_ ?_⟩⟩
  · exact (δ_triangle _ _ _).1.trans (eq_loop_edge _).symm
  · exact edge_ext rfl
  · exact edge_ext (x.2 (𝟙 _)).symm
  · exact edge_ext rfl
  · exact (δ_triangle _ _ _).2.1.trans (eq_loop_edge _).symm
  · exact edge_ext (y.2 (𝟙 _)).symm

end labelledEdges

/-- In a contractible simplicial set every cone is a limit cone. -/
theorem isLimitCone_of_contractible {K C : SSet.{u}} (hC : trivialFibrations (toUnit C))
    {p : K ⟶ C} (c : (coneSpace p) _⦋0⦌) : IsLimitCone c :=
  (isLimitCone_iff_isColimitCocone_coneOpIso K p c).2
    (isColimitCocone_of_contractible (trivialFibrations_toUnit_op hC) _)

/-- In a contractible simplicial set a diagram on a sum of points that is constant at `v` has a
limit cone at `v` with degenerate legs. -/
theorem exists_limitCone_const {C : SSet.{u}} (hC : trivialFibrations (toUnit C)) (ι : Type u)
    (v : C _⦋0⦌) :
    ∃ c : ConeOver (discreteDiagram fun _ : ι => v), IsLimitOfDiagram _ c ∧ coneApex c = v ∧
      ∀ k, edgeOfArrowVertex ((lift (const k) (𝟙 _) ≫ (ihom.ev _).app _).app _ (coneLegs c)) =
        (Edge.id v).edge := by
  set p := discreteDiagram fun _ : ι => v
  have hp : p = const v := Sigma.hom_ext _ _ fun i =>
    (Sigma.ι_desc _ _).trans ((yonedaEquiv_symm_zero v).trans (comp_const _ _).symm)
  let t : C ⟶ (ihom Δ[1]).obj C := curry (snd Δ[1] C)
  let r : (Δ[0] : SSet.{u}) ⟶ (ihom (∐ fun _ : ι => (Δ[0] : SSet.{u}))).obj ((ihom Δ[1]).obj C) :=
    yonedaEquiv.symm (diagramVertex (p ≫ t))
  have ht : ∀ i : Fin 2, t ≫ C.evVertex i = C.toEHomStdSimplexZero := fun i => by
    ext m x
    rfl
  have hr : ∀ i : Fin 2, r ≫ (ihom (∐ fun _ : ι => (Δ[0] : SSet.{u}))).map (C.evVertex i) =
      const (diagramVertex (p ≫ C.toEHomStdSimplexZero)) := fun i => by
    rw [← yonedaEquiv_symm_zero, ← ht i]
    simp only [r, diagramVertex, Equiv.symm_apply_apply]
    refine (curry_natural_right _ _).symm.trans (congrArg curry ?_)
    rfl
  refine ⟨yonedaEquiv (pullback.lift r (const v) ?_), isLimitCone_of_contractible hC _, ?_,
    fun k => ?_⟩
  · apply CartesianMonoidalCategory.hom_ext
    · refine ((Category.assoc _ _ _).trans ((congrArg (r ≫ ·) (lift_fst _ _)).trans
        (hr 0))).trans ?_
      refine Eq.trans ?_ ((Category.assoc _ _ _).trans (congrArg _ (lift_fst _ _))).symm
      rw [hp, ← yonedaEquiv_symm_zero, diagramVertex, Equiv.symm_apply_apply]
      refine Eq.trans ?_ (curry_natural_left _ _)
      refine congrArg curry ?_
      rw [← Category.assoc, ← Category.assoc, whiskerLeft_snd, comp_const, comp_const]
    · refine ((Category.assoc _ _ _).trans ((congrArg (r ≫ ·) (lift_snd _ _)).trans
        (hr 1))).trans ?_
      exact ((Category.assoc _ _ _).trans ((congrArg _ (lift_snd _ _)).trans
        (comp_const _ _))).symm
  · exact ((yonedaEquiv_comp _ _).symm.trans
      (congrArg yonedaEquiv (pullback.lift_snd _ _ _))).trans (yonedaEquiv_const v)
  · have hl : ∀ w, coneLegs (p := p) (yonedaEquiv (pullback.lift r (const v) w)) =
        diagramVertex (p ≫ t) := fun w => by
      exact ((yonedaEquiv_comp _ _).symm.trans
        (congrArg yonedaEquiv (pullback.lift_fst _ _ _))).trans (Equiv.apply_symm_apply _ _)
    rw [hl]
    change edgeOfArrowVertex ((evalAt _ k).app _ (diagramVertex (p ≫ t))) = _
    refine (congrArg edgeOfArrowVertex (((NerveLimit.evalAt_app _ _).trans
      (InitialVertex.ev_diagramVertex (p ≫ t) k)).trans (congrArg (t.app _)
        (show p.app _ k = v by rw [hp, InitialVertex.const_app_zero])))).trans ?_
    unfold edgeOfArrowVertex
    have hv : yonedaEquiv.symm (t.app _ v) = yonedaEquiv.symm v ≫ t :=
      yonedaEquiv.injective ((Equiv.apply_symm_apply _ _).trans
        ((congrArg (t.app _) (Equiv.apply_symm_apply _ _)).symm.trans (yonedaEquiv_comp _ _).symm))
    rw [hv, uncurry_natural_left, uncurry_curry, whiskerLeft_snd, ← Category.assoc, lift_snd,
      yonedaEquiv_symm_zero, comp_const]
    exact congrArg (fun f : ⦋1⦌ ⟶ ⦋0⦌ => C.map f.op v) (SimplexCategory.Hom.ext _ _
      (OrderHom.ext _ _ (funext fun i => Subsingleton.elim (α := Fin 1) _ _)))

end SSet
