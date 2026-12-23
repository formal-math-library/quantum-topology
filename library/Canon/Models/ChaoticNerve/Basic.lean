import Canon.AlgebraicTopology.Quasicategory.Stable
import Canon.AlgebraicTopology.Quasicategory.TwoCategory
import Mathlib.AlgebraicTopology.SimplicialSet.CoherentIso
import Mathlib.AlgebraicTopology.Quasicategory.Nerve

universe u

noncomputable section

namespace SSet.ChaoticNerve

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits Simplicial
  Opposite

/-- The chaotic (0-coskeletal) simplicial set on `S`: the nerve of the codiscrete category. -/
abbrev chaotic (S : Type u) : SSet.{u} := nerve (Codiscrete S)

/-- `Y` is *chaotic*: a map into `Y` is the same as a function on vertices. -/
def IsChaotic (Y : SSet.{u}) : Prop :=
  ∀ Z : SSet.{u}, Function.Bijective (fun (f : Z ⟶ Y) (z : Z _⦋0⦌) => f.app _ z)

/-- The vertex `i` of a simplex `z`. -/
def vtx {Z : SSet.{u}} {n : SimplexCategoryᵒᵖ} (i : Fin (n.unop.len + 1)) (z : Z.obj n) :
    Z _⦋0⦌ :=
  Z.map (SimplexCategory.const ⦋0⦌ n.unop i).op z

/-- The vertices of a face or degeneracy of `z` are vertices of `z`. -/
theorem vtx_map {Z : SSet.{u}} {n m : SimplexCategoryᵒᵖ} (θ : n ⟶ m) (i : Fin (m.unop.len + 1))
    (z : Z.obj n) : vtx i (Z.map θ z) = vtx (θ.unop.toOrderHom i) z := by
  simp only [vtx]
  rw [← Functor.map_comp_apply,
    show θ ≫ (SimplexCategory.const ⦋0⦌ m.unop i).op =
      (SimplexCategory.const ⦋0⦌ m.unop i ≫ θ.unop).op from rfl, SimplexCategory.const_comp]

/-- The only vertex of a vertex is itself. -/
theorem vtx_zero {Z : SSet.{u}} (z : Z _⦋0⦌) : vtx (n := op ⦋0⦌) 0 z = z := by
  simp only [vtx]
  rw [show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ from Subsingleton.elim _ _, op_id,
    Functor.map_id_apply]

/-- A map of simplicial sets sends the vertices of `z` to the vertices of its image. -/
theorem vtx_app {Z Y : SSet.{u}} (f : Z ⟶ Y) {n : SimplexCategoryᵒᵖ}
    (i : Fin (n.unop.len + 1)) (z : Z.obj n) : vtx i (f.app n z) = f.app _ (vtx i z) :=
  (NatTrans.naturality_apply f _ z).symm

/-- The map into `N(Codiscrete S)` named by a function on vertices (data, built directly). -/
def ofVertices {Z : SSet.{u}} {S : Type u} (φ : Z _⦋0⦌ → S) : Z ⟶ chaotic S where
  app n := TypeCat.ofHom fun z => Codiscrete.functor fun i => φ (vtx i z)
  naturality n m θ := by
    ext z : 3
    refine nerve.ext_of_isThin (C := Codiscrete S) ?_
    funext i
    exact congrArg (fun v => Codiscrete.mk (φ v)) (vtx_map θ i z)

/-- The object `i` of a simplex of the chaotic nerve is its vertex `i`. -/
theorem obj_eq_vtx {S : Type u} {n : SimplexCategoryᵒᵖ} (x : (chaotic S).obj n)
    (i : Fin (n.unop.len + 1)) : x.obj i = (vtx i x).obj 0 := rfl

/-- The vertex of the chaotic nerve at a point `s`. -/
def pt {S : Type u} (s : S) : (chaotic S) _⦋0⦌ := nerveEquiv.symm (Codiscrete.mk s)

/-- `ofVertices φ` sends a vertex `z` to the vertex `φ z`. -/
theorem ofVertices_app_zero {Z : SSet.{u}} {S : Type u} (φ : Z _⦋0⦌ → S) (z : Z _⦋0⦌) :
    (ofVertices φ).app _ z = pt (φ z) := by
  refine nerve.ext_of_isThin (C := Codiscrete S) (funext fun i => ?_)
  obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
  change Codiscrete.mk (φ (vtx (n := op ⦋0⦌) 0 z)) = Codiscrete.mk (φ z)
  rw [vtx_zero]

/-- H1: the nerve of a codiscrete category is chaotic. -/
theorem isChaotic_chaotic (S : Type u) : IsChaotic (chaotic S) := fun Z => by
  constructor
  · intro f g h
    ext n z : 4
    refine nerve.ext_of_isThin (C := Codiscrete S) (funext fun i => ?_)
    change (vtx i (f.app n z)).obj 0 = (vtx i (g.app n z)).obj 0
    rw [vtx_app, vtx_app]
    exact congrArg (fun ψ => (ψ (vtx i z)).obj 0) h
  · intro ψ
    refine ⟨ofVertices fun z => ((ψ z).obj 0).as, funext fun z => ?_⟩
    refine nerve.ext_of_isThin (C := Codiscrete S) (funext fun i => ?_)
    obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
    change Codiscrete.mk ((ψ (vtx (n := op ⦋0⦌) 0 z)).obj 0).as = (ψ z).obj 0
    rw [vtx_zero]

/-- Maps into a chaotic simplicial set agreeing on vertices are equal. -/
theorem IsChaotic.hom_ext {Y : SSet.{u}} (hY : IsChaotic Y) {Z : SSet.{u}} {f g : Z ⟶ Y}
    (h : ∀ z : Z _⦋0⦌, f.app _ z = g.app _ z) : f = g :=
  (hY Z).1 (funext h)

/-- The map `Δ[n] ⟶ Y` named by an `n`-simplex sends the vertex `i` to the vertex `i`. -/
theorem yonedaEquiv_symm_app_vertex {Y : SSet.{u}} {n : ℕ} (σ : Y _⦋n⦌)
    (v : (Δ[n] : SSet.{u}) _⦋0⦌) :
    (yonedaEquiv.symm σ).app _ v =
      vtx (n := op ⦋n⦌) ((stdSimplex.objEquiv v).toOrderHom 0) σ := by
  change Y.map (stdSimplex.objEquiv v).op σ = Y.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ _).op σ
  rw [← SimplexCategory.eq_const_of_zero]

/-- SIMPLEX EXT: two simplices of a chaotic simplicial set with the same vertices are equal. -/
theorem IsChaotic.simplex_ext {Y : SSet.{u}} (hY : IsChaotic Y) {n : ℕ} {σ τ : Y _⦋n⦌}
    (h : ∀ i : Fin (n + 1), vtx (n := op ⦋n⦌) i σ = vtx (n := op ⦋n⦌) i τ) : σ = τ :=
  yonedaEquiv.symm.injective (hY.hom_ext fun v => by
    rw [yonedaEquiv_symm_app_vertex, yonedaEquiv_symm_app_vertex]
    exact h _)

/-- `Δ[0]` is chaotic: it has one simplex in each degree. -/
theorem isChaotic_stdSimplex_zero : IsChaotic (Δ[0] : SSet.{u}) := fun Z =>
  ⟨fun _ _ _ => stdSimplex.isTerminalObj₀.hom_ext _ _, fun _ =>
    ⟨stdSimplex.isTerminalObj₀.from Z, funext fun _ =>
      yonedaEquiv.symm.injective (stdSimplex.isTerminalObj₀.hom_ext _ _)⟩⟩

end SSet.ChaoticNerve
