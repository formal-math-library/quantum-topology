/-
The embedding of a subfactor planar algebra into the planar algebra of its principal graph.
-/
import Canon.Lemmas.PlanarAlgebra.Embedding.GraphBridge
import Canon.Lemmas.PlanarAlgebra.Embedding.GraphVertices
import Canon.Lemmas.PlanarAlgebra.Embedding.ModelHom

/-!
# The embedding into a graph planar algebra

A frame of the calculus of a subfactor planar algebra whose darts and weights are those of a
bipartite multigraph sends every element to the function of its coefficients at the loops of this
graph.  This is a homomorphism of planar star algebras into the graph planar algebra, and it is
injective as soon as one vertex is the root.

## Main definitions

* `PlanarEmbedding.towerModel`: the coefficients of a family of elements at all loops.
* `PlanarEmbedding.graphHom`: the maps into the functions on loops.

## Main results

* `PlanarEmbedding.isStarHom_graphHom`, `PlanarEmbedding.graphHom_injective`.
* `PlanarEmbedding.dartGraph_graphFrame`: the frame of the principal graph has its darts and
  weights.
-/

noncomputable section

namespace PlanarEmbedding

open ShadedPlanar BipartiteMultigraph

universe u

variable {P : Colour → Type u} [∀ c, AddCommGroup (P c)] [∀ c, Module ℂ (P c)]
variable {O : Operations P} {δ : ℝ} (h : IsSubfactor O δ)

/-- The effect of a list of slices is its value in the calculus. -/
theorem foldl_towerStep_eq_eval {ι : Type} {X : ι → Colour} (x : ∀ i, P (X i)) {s : Bool}
    (w : List (Slice ι)) (y : Tower P s) :
    w.foldl (towerStep h.toIsPlanarAlgebra x) y =
      (subfactorCalculus h).eval (fun i => towerSingle (x i)) w y := by
  induction w generalizing y with
  | nil => rfl
  | cons g w ih =>
    rw [List.foldl_cons, SliceCalculus.eval_cons, ih]
    cases g <;> rfl

variable {V : Type u} [Fintype V] [DecidableEq V] {G : BipartiteMultigraph V}
  [DecidableEq G.Dart] (F : EdgeFrame (subfactorCalculus h) V G.Dart)

/-- The coefficients of the components of a family of elements at the loops of their lengths. -/
def towerModel (s : Bool) : Tower P s →ₗ[ℂ] (V → List G.Dart → ℂ) where
  toFun y v l :=
    F.toModel s (2 * (l.length / 2)) (towerSingle (c := (s, l.length / 2)) (y (l.length / 2))) v l
  map_add' y z := funext fun v => funext fun l => by simp
  map_smul' r y := funext fun v => funext fun l => by simp

/-- On an element with `m` points these are the coefficients at the loops of length `m`. -/
theorem towerModel_of_mem {s : Bool} {m : ℕ} {y : Tower P s}
    (hy : y ∈ (subfactorCalculus h).gr s m) : towerModel h F s y = F.toModel s m y := by
  rcases tower_cases hy with rfl | ⟨k, a, rfl, rfl⟩
  · simp
  funext v l
  show F.toModel s (2 * (l.length / 2))
    (towerSingle (c := (s, l.length / 2)) (Pi.single (M := fun k => P (s, k)) k a (l.length / 2)))
      v l = F.toModel s (2 * k) (towerSingle (c := (s, k)) a) v l
  rcases eq_or_ne (l.length / 2) k with hl | hl
  · subst hl
    rw [Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne hl, map_zero, map_zero,
      EdgeFrame.toModel_apply_of_not fun hL => hl (by rw [hL.length_eq]; omega)]
    rfl

/-- The function on loops of an element. -/
def graphHom (c : Colour) : P c →ₗ[ℂ] (G.Loop c → ℂ) where
  toFun a l := towerModel h F c.1 (towerSingle a) l.1.1 l.1.2
  map_add' a b := funext fun l => by simp
  map_smul' r a := funext fun l => by simp

variable {lam : V → ℝ} {hpos : ∀ v, 0 < lam v}
  {heig : ∀ v, ∑ w, (G.adj v w : ℝ) * lam w = δ * lam v}
  (hG : F.dartGraph = G.dartGraph hpos heig)
include hG

/-- The extension of the function of an element to all lists of darts. -/
theorem embLoop_graphHom {c : Colour} (a : P c) :
    G.embLoop hpos heig c (graphHom h F c a) = towerModel h F c.1 (towerSingle a) := by
  refine DartGraph.ext_loops (embLoop_mem hpos heig _ _) ?_ fun v l hl => ?_
  · rw [towerModel_of_mem h F (towerSingle_mem a), ← hG]
    exact F.toModel_mem _
  · exact embLoop_apply hpos heig _ ⟨(v, l), (G.isLoop_iff hpos heig).mpr hl⟩

/-- The maps commute with all tangles. -/
theorem graphHom_act {ι : Type} {X : ι → Colour} {Y : Colour} (T : Picture X Y)
    (x : ∀ i, P (X i)) :
    graphHom h F Y (O.act T x) =
      (G.planarAlgebra lam hpos).act T fun i => graphHom h F (X i) (x i) := by
  refine embLoop_injective hpos heig Y ?_
  rw [embLoop_act, embLoop_graphHom h F hG, single_act_eq_towerWord h.toIsPlanarAlgebra,
    towerWord, foldl_towerStep_eq_eval h]
  simp only [embLoop_graphHom h F hG]
  refine ((subfactorCalculus h).map_eval (G.dartGraph hpos heig).starCalculus.toSliceCalculus
    (towerModel h F) ?_ ?_ ?_ (fun i => towerSingle_mem (x i)) T.valid
    ((subfactorCalculus h).unit_mem Y.1)).trans ?_
  · intro s p m y hy hp
    have := (subfactorCalculus h).cup_mem hy hp
    rw [towerModel_of_mem h F hy, towerModel_of_mem h F this, ← hG]
    rcases tower_cases hy with rfl | ⟨k, a, rfl, rfl⟩
    · simp
    · exact F.toModel_cup (even_two_mul k) hp hy
  · intro s p m y hy hp
    have := (subfactorCalculus h).cap_mem hy hp
    rw [towerModel_of_mem h F hy, towerModel_of_mem h F this, ← hG]
    rcases tower_cases hy with rfl | ⟨k, a, hk, rfl⟩
    · simp
    · exact F.toModel_cap ⟨k - 1, by omega⟩ hp hy
  · intro s t p m j z y ht hz hj hy hp
    have := (subfactorCalculus h).ins_mem ht hz hy hp
    rw [towerModel_of_mem h F hy, towerModel_of_mem h F hz, towerModel_of_mem h F this, ← hG]
    rcases tower_cases hy with rfl | ⟨k, a, rfl, rfl⟩
    · simp
    · exact F.toModel_ins (even_two_mul k) hj hp ht hz hy
  · congr 1
    rw [towerModel_of_mem h F ((subfactorCalculus h).unit_mem Y.1), ← hG]
    exact F.toModel_unit Y.1

/-- The maps commute with the involutions. -/
theorem graphHom_star {c : Colour} (a : P c) :
    graphHom h F c (O.star a) = (G.planarAlgebra lam hpos).star (graphHom h F c a) := by
  refine embLoop_injective hpos heig c ?_
  rw [embLoop_star, embLoop_graphHom h F hG, embLoop_graphHom h F hG, towerSingle_star h,
    towerModel_of_mem h F ((subfactorCalculus h).adj_mem (towerSingle_mem a)),
    towerModel_of_mem h F (towerSingle_mem a), ← hG]
  exact F.toModel_adj (even_two_mul c.2) (towerSingle_mem a)

/-- The maps are a homomorphism of planar star algebras. -/
theorem isStarHom_graphHom : IsStarHom O (G.planarAlgebra lam hpos) (graphHom h F) :=
  ⟨graphHom_act h F hG, graphHom_star h F hG⟩

/-- With a root the maps are injective. -/
theorem graphHom_injective {r : V} (hd : F.dep r = 0)
    (hp : F.proj r = (subfactorCalculus h).unit false) (c : Colour) :
    Function.Injective (graphHom h F c) := by
  refine (injective_iff_map_eq_zero _).2 fun a ha => ?_
  have e := embLoop_graphHom h F hG a
  rw [ha, map_zero, towerModel_of_mem h F (towerSingle_mem a)] at e
  exact towerSingle_injective
    ((F.toModel_eq_zero hd hp (even_two_mul c.2) (towerSingle_mem a) e.symm).trans
      (map_zero (towerSingle (c := c))).symm)

omit hG

variable [Fintype O.GraphVertex] [DecidableEq O.GraphVertex]
  [DecidableEq (O.depthGraph).Dart]

/-- The weighted graph of the frame of the principal graph is the principal graph with the
weights of its vertices. -/
theorem dartGraph_graphFrame (hpos : ∀ v, 0 < O.vertexDim v)
    (heig : ∀ v, ∑ w, ((O.depthGraph).adj v w : ℝ) * O.vertexDim w =
      δ * O.vertexDim v) :
    (graphFrame h).dartGraph = (O.depthGraph).dartGraph hpos heig := by
  unfold EdgeFrame.dartGraph BipartiteMultigraph.dartGraph
  congr 1
  · funext v
    show shade false v.1 = v.1.bodd
    simp [shade_eq_shade, ShadedPlanar.shade]
  · funext v
    exact (vertexDim_eq_lam (graphVertexSystem h) (graphVertexSystem_rep h) v).symm

/-- The vertex of depth zero of the frame of the principal graph is the root. -/
theorem exists_root_graphFrame : ∃ r, (graphFrame h).dep r = 0 ∧
    (graphFrame h).proj r = (subfactorCalculus h).unit false := by
  obtain ⟨a, ha, -⟩ := (graphVertexSystem h).existsUnique_root
  exact ⟨⟨0, a⟩, rfl, (congrArg SubfactorCalculus.EndBox.val ha).trans rfl⟩

end PlanarEmbedding

end
