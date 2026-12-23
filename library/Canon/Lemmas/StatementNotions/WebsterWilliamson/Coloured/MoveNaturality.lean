import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.MoveMap

/-!
# Naturality of the map of a negative letter

Let two webs differ in the strand of one index. A change of the other edges gives webs that differ
in the same way. The maps between the cohomology of the webs commute with the inverse images.

## Main definitions

* `WebsterWilliamson.Web.Move.Hom`: maps that change edges away from the vertex where the index is
  moved.
* `WebsterWilliamson.Web.Move.Hom.cell`: the map between the open substacks.

## Main results

* `WebsterWilliamson.Web.Move.Hom.lower_pull`: the map of a negative letter is natural.
-/

open CategoryTheory

noncomputable section

universe w

namespace WebsterWilliamson

open QuotientStack

theorem QuotientStack.Map.ext {k : Type} [CommRing k] {S T : QuotientStack k} {φ ψ : Map S T}
    (h : ∀ (A : Type) [CommRing A] [Algebra k A] (g : S.Group A), φ.onGroup A g = ψ.onGroup A g)
    (h' : ∀ (A : Type) [CommRing A] [Algebra k A] (x : S.Points A), φ.onPoints x = ψ.onPoints x) :
    φ = ψ := by
  cases φ
  cases ψ
  congr 1
  · funext A _ _
    exact MonoidHom.ext (h A)
  · funext A _ _ x
    exact h' A x

/-- The restriction of a map of quotient stacks to open substacks. -/
def QuotientStack.Map.restrict {k : Type} [CommRing k] {S T : QuotientStack k} (φ : Map S T)
    {U : OpenPart S} {V : OpenPart T}
    (h : ∀ (A : Type) [CommRing A] [Algebra k A], ∀ x ∈ U.1 A, φ.onPoints x ∈ V.1 A) :
    Map (Weil.openSubstack U) (Weil.openSubstack V) where
  onGroup := φ.onGroup
  onPoints x := ⟨φ.onPoints x.1, h _ _ x.2⟩
  onGroup_mapGroup := φ.onGroup_mapGroup
  onPoints_mapPoint f x := Subtype.ext (φ.onPoints_mapPoint f x.1)
  onPoints_smul g x := Subtype.ext (φ.onPoints_smul g x.1)

theorem QuotientStack.Map.IsSmooth.restrict {k : Type} [Field k] {S T : QuotientStack k}
    {φ : Map S T} (hφ : φ.IsSmooth) {U : OpenPart S} {V : OpenPart T}
    (h : ∀ (A : Type) [CommRing A] [Algebra k A], ∀ x ∈ U.1 A, φ.onPoints x ∈ V.1 A) :
    (φ.restrict h).IsSmooth :=
  fun hx ↦ Weil.isSmooth_mk (hφ (Weil.isSmooth_val hx)) _

variable {N : ℕ}

namespace Web.Move

variable {V V' W W' : Web N}

/-- Maps between the webs of two moves, which commute with the moves. They leave out vertices, and
change edges away from the vertex where the index is moved. -/
structure Hom (m : V.Move V') (m' : W.Move W') where
  /-- The map between the webs before the move. -/
  source : V.Hom W
  /-- The map between the webs after the move. -/
  target : V'.Hom W'
  vertex_apply (a : W'.Vertex) : source.vertex (m'.vertex a) = m.vertex (target.vertex a)
  edge_apply (x : W'.Edge) : source.edge (m'.edge x) = m.edge (target.edge x)
  center_eq : target.vertex m'.center = m.center
  index_eq : m'.index = m.index
  injective_vertex : Function.Injective source.vertex
  source_vertex_eq (a : W.Vertex) (i j : Fin N) :
    W.vertex a i = W.vertex a j → V.vertex (source.vertex a) i = V.vertex (source.vertex a) j
  target_vertex_eq (a : W'.Vertex) (i j : Fin N) :
    W'.vertex a i = W'.vertex a j → V'.vertex (target.vertex a) i = V'.vertex (target.vertex a) j
  target_edge_eq (i j : Fin N) : W'.edge (W'.left m'.center) i = W'.edge (W'.left m'.center) j →
    V'.edge (V'.left m.center) i = V'.edge (V'.left m.center) j

namespace Hom

variable {m : V.Move V'} {m' : W.Move W'} (f : m.Hom m')

theorem vertex_center : f.source.vertex (m'.vertex m'.center) = m.vertex m.center :=
  (f.vertex_apply _).trans (congrArg m.vertex f.center_eq)

/-- The map between the webs in which the index is split off both edges. -/
def web : m.web.Hom m'.web where
  vertex := f.source.vertex
  edge := f.source.edge
  left_vertex := f.source.left_vertex
  right_vertex := f.source.right_vertex
  vertex_eq := f.source.vertex_eq
  edge_eq x i j h := by
    by_cases hx : x = W.left (m'.vertex m'.center) ∨ x = W.right (m'.vertex m'.center)
    · have hx' : f.source.edge x = V.left (m.vertex m.center) ∨
          f.source.edge x = V.right (m.vertex m.center) := by
        rw [← f.vertex_center, f.source.left_vertex, f.source.right_vertex]
        exact hx.imp (congrArg _) (congrArg _)
      have h := (m.web_edge_eq_iff hx').1 h
      rw [← f.index_eq] at h
      exact (m'.web_edge_eq_iff hx).2
        (h.imp_right fun h ↦ ⟨h.1, h.2.1, f.source.edge_eq x i j h.2.2⟩)
    · rw [not_or] at hx
      rw [m'.web_edge_of_ne hx.1 hx.2]
      exact f.source.edge_eq x i j
        (V.edge_eq_of_splitEdge _ _ (m.leftWeb.edge_eq_of_splitEdge _ _ h))

variable (k : Type) [Field k]

/-- The map between the open substacks where the diagonal entry of the index is invertible. -/
def cell : Map (m.pivot.cell k) (m'.pivot.cell k) :=
  (f.web.map k).restrict fun A _ _ x hx ↦ by
    have h (a) (ha : a = m.vertex m.center) (q) (hq : q = m.index) :
        IsUnit ((m.web.points A x a).1.1 q q) := by
      subst ha hq
      exact hx
    exact h _ f.vertex_center _ f.index_eq

theorem toSource_comp_cell :
    (m'.toSource k).comp (f.cell k) = (f.source.map k).comp (m.toSource k) := rfl

variable {k} in
theorem eliminated_cell {A : Type} [CommRing A] [Algebra k A] (x : (m.pivot.cell k).Points A)
    (a : W.Vertex) : m'.pivot.eliminated ((f.cell k).onPoints x) a =
      m.pivot.eliminated x (f.source.vertex a) := by
  obtain rfl | ha := eq_or_ne a m'.pivot.vertex
  · have h (b) (hb : b = m.pivot.vertex) (q) (hq : q = m.pivot.index) :
        eliminate (m.web.points A x.1 b).1.1 q = (m.pivot.eliminated x b).1 := by
      subst hb hq
      exact (m.pivot.eliminated_vertex x).symm
    exact Units.ext ((m'.pivot.eliminated_vertex _).trans (h _ f.vertex_center _ f.index_eq))
  · have h : f.source.vertex a ≠ m.pivot.vertex := fun h ↦
      ha (f.injective_vertex (h.trans f.vertex_center.symm))
    exact (m'.pivot.eliminated_of_ne _ ha).trans (m.pivot.eliminated_of_ne x h).symm

theorem toTarget_comp_cell :
    (m'.toTarget k).comp (f.cell k) = (f.target.map k).comp (m.toTarget k) := by
  refine Map.ext (fun A _ _ g ↦ ?_) fun A _ _ x ↦ ?_
  · refine (W'.group A).injective (funext fun x ↦ Subtype.ext ?_)
    change (m.web.group A g (f.source.edge (m'.edge x))).1 =
      (m.web.group A g (m.edge (f.target.edge x))).1
    rw [f.edge_apply]
  · refine (W'.points A).injective (funext fun a ↦ Subtype.ext ?_)
    exact (f.eliminated_cell x _).trans (congrArg _ (f.vertex_apply a))

theorem isSmooth_source : (f.source.map k).IsSmooth :=
  f.source.isSmooth_map k f.injective_vertex f.source_vertex_eq

theorem isSmooth_target : (f.target.map k).IsSmooth :=
  f.target.isSmooth_map k
    (fun a b h ↦ m'.vertex.injective <| f.injective_vertex <| by
      rw [f.vertex_apply, f.vertex_apply, h]) f.target_vertex_eq

theorem isSmooth_cell : (f.cell k).IsSmooth :=
  Map.IsSmooth.restrict (f.web.isSmooth_map k f.injective_vertex f.source_vertex_eq) _

theorem character_cell (A : Type) [CommRing A] [Algebra k A] (g : (m.pivot.cell k).Group A) :
    (m'.character k).value A ((f.cell k).onGroup A g) = (m.character k).value A g := by
  have he : f.source.edge (m'.edge (W'.left m'.center)) = m.edge (V'.left m.center) := by
    rw [f.edge_apply, ← f.target.left_vertex, f.center_eq]
  have h (x) (hx : x = m.edge (V'.left m.center)) (q) (hq : q = m.index) :
      (m.web.group A g x).1.1 q q = ((m.character k).value A g : A) := by
    subst hx hq
    rfl
  exact Units.ext (h _ he _ f.index_eq)

include f in
theorem rank_eq : m.rank = m'.rank := by
  refine congrArg Finset.card (Finset.filter_congr fun i _ ↦ ?_)
  rw [← f.index_eq]
  refine ⟨fun h ↦ f.target.edge_eq _ _ _ ?_, f.target_edge_eq _ _⟩
  rwa [← f.target.left_vertex, f.center_eq]

variable {k} {R : Type} [CommRing R] (T : FlagTheory.{w} k R) [Finite V'.Vertex] [Finite V'.Edge]
  [Finite W'.Vertex] [Finite W'.Edge]

/-- The map of a negative letter is natural. -/
theorem lower_pull (x : T.H (W.stack k)) : m.lower T (T.pull (f.isSmooth_source k) x) =
    T.pull (f.isSmooth_target k) (m'.lower T x) := by
  have h := m.bijective_powerSum T
  have h₁ : Function.Bijective (T.powerSum (m.isSmooth_toTarget k) (m.character k) m'.rank) :=
    f.rank_eq ▸ h
  have h₂ (y) : FlagTheory.coefficient h ⟨m.rank - 1, Nat.sub_lt m.rank_pos one_pos⟩ y =
      FlagTheory.coefficient h₁ ⟨m'.rank - 1, Nat.sub_lt m'.rank_pos one_pos⟩ y := by
    rw [FlagTheory.coefficient_of_eq h f.rank_eq h₁]
    exact congrArg (FlagTheory.coefficient h₁ · y) (Fin.ext (congrArg (· - 1) f.rank_eq))
  have h₃ : T.pull (m.isSmooth_toSource k) (T.pull (f.isSmooth_source k) x) =
      T.pull (f.isSmooth_cell k) (T.pull (m'.isSmooth_toSource k) x) :=
    (T.pull_pull ..).trans (T.pull_pull (m'.isSmooth_toSource k) (f.isSmooth_cell k) x).symm
  refine (h₂ _).trans ((congrArg _ h₃).trans ?_)
  exact FlagTheory.coefficient_map (m'.bijective_powerSum T) h₁
    (T.pull (f.isSmooth_cell k)).toAddMonoidHom (T.pull (f.isSmooth_target k)).toAddMonoidHom
    (fun y ↦ (T.pull_pull ..).trans
      (T.pull_pull_of_eq _ _ _ (f.toTarget_comp_cell k).symm _).symm)
    (T.pull_mul _ (f.character_cell k)) _ _

end Hom

end Web.Move

end WebsterWilliamson
