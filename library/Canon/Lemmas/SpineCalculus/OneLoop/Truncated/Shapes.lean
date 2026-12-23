/-
The combinatorics of a subdivided truncated ideal triangulation.
-/
import Canon.Lemmas.ThreeDIndex.Gluing
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Logic.Relation

/-!
# The complex of chains of cells of glued tetrahedra

In a tetrahedron with ordered vertices, the face on the first `d + 1` of them is the cell in
dimension `d`.  A set `D` of dimensions thus stands for a chain of cells, which is a point of the
barycentric subdivision, and a decreasing sequence of such sets for a simplex of the second
subdivision.  Leaving out the set `{0}` cuts off the corners: what remains are the simplices of a
subdivision of the truncated tetrahedra, the sets that contain `0` lying on the truncation
triangles.

## Main definitions

* `SpineCalculus.OneLoop.Truncated.Cls`: the flags up to those with the same cells in the
  dimensions `D`.
* `SpineCalculus.OneLoop.Truncated.Vertex`: the vertices.
* `SpineCalculus.OneLoop.Truncated.faces`: the simplices, as sets of numbered vertices.
* `SpineCalculus.OneLoop.Truncated.simplexEquiv`: the simplices by shape and class of the top.
-/

noncomputable section

open Finset Equiv TuraevViro TuraevViro.GluedTetrahedra

namespace SpineCalculus.OneLoop.Truncated

/-- The sets of dimensions that give vertices: all nonempty ones but `{0}`. -/
abbrev Dims : Type := {D : Finset (Fin 4) // D.Nonempty ∧ D ≠ {0}}

/-- The shapes of simplices: strictly decreasing sequences of sets of dimensions. -/
abbrev Shape (n : ℕ) : Type := {c : Fin (n + 1) → Dims // StrictAnti fun i => (c i).1}

/-- The sets of a shape below the top one are contained in it. -/
theorem Shape.subset_top {n : ℕ} (c : Shape n) (i : Fin (n + 1)) : (c.1 i).1 ⊆ (c.1 0).1 :=
  c.2.antitone (Fin.zero_le i)

/-- The shape on some of the sets. -/
def Shape.select {n m : ℕ} (c : Shape n) (J : Fin (m + 1) → Fin (n + 1)) (hJ : StrictMono J) :
    Shape m :=
  ⟨c.1 ∘ J, c.2.comp_strictMono hJ⟩

variable {M : Type*} [TopologicalSpace M] (T : GluedTetrahedra M)

/-- A tetrahedron with ordered vertices. -/
abbrev Flag : Type := T.Tet × Perm (Fin 4)

variable {T}

/-- The flag on the other side of the face opposite to the last vertex. -/
def crossFlag (x : Flag T) : Flag T :=
  ((T.neighbourSide x.1 (x.2 3)).1, T.gluingPerm x.1 (x.2 3) * x.2)

/-- The last vertex of the crossed flag is the apex of the neighbouring side. -/
theorem crossFlag_apply_three (x : Flag T) :
    (crossFlag x).2 3 = (T.neighbourSide x.1 (x.2 3)).2 := by
  simp [crossFlag, Perm.mul_apply, T.gluingPerm_apply_self]

/-- Crossing twice gives back the flag. -/
theorem crossFlag_crossFlag (x : Flag T) : crossFlag (crossFlag x) = x := by
  have h : T.neighbourSide (crossFlag x).1 ((crossFlag x).2 3) = (x.1, x.2 3) := by
    rw [crossFlag_apply_three]
    exact T.neighbourSide_neighbourSide _ _
  refine Prod.ext (congrArg Prod.fst h :) ?_
  show T.gluingPerm (crossFlag x).1 ((crossFlag x).2 3) * (crossFlag x).2 = x.2
  rw [crossFlag_apply_three]
  show T.gluingPerm (T.neighbourSide x.1 (x.2 3)).1 (T.neighbourSide x.1 (x.2 3)).2 * _ = _
  rw [T.gluingPerm_neighbourSide]
  ext i
  simp [crossFlag, Perm.mul_apply]

/-- Two flags of one tetrahedron with the same cells in the dimensions `D`, or two flags that
meet at a face containing all these cells. -/
def Step (D : Finset (Fin 4)) (x y : Flag T) : Prop :=
  (y.1 = x.1 ∧ ∀ d ∈ D, ∀ i, x.2.symm (y.2 i) ≤ d ↔ i ≤ d) ∨ (3 ∉ D ∧ y = crossFlag x)

/-- Fewer cells give more steps. -/
theorem Step.mono {D D' : Finset (Fin 4)} (h : D' ⊆ D) {x y : Flag T} (hs : Step D x y) :
    Step D' x y :=
  hs.imp (fun hs => ⟨hs.1, fun d hd => hs.2 d (h hd)⟩) fun hs => ⟨fun h' => hs.1 (h h'), hs.2⟩

variable (T)

/-- The chains of cells in the dimensions `D`. -/
def Cls (D : Finset (Fin 4)) : Type := Quot (Step (T := T) D)

instance (D : Finset (Fin 4)) : Finite (Cls T D) := inferInstanceAs (Finite (Quot _))

variable {T}

/-- The chain of cells of a flag. -/
def cls (D : Finset (Fin 4)) (x : Flag T) : Cls T D := Quot.mk _ x

/-- Every chain is the chain of a flag. -/
theorem cls_surjective (D : Finset (Fin 4)) : Function.Surjective (cls (T := T) D) :=
  Quot.mk_surjective

/-- Flags a step apart have one chain. -/
theorem cls_eq_of_step {D : Finset (Fin 4)} {x y : Flag T} (h : Step D x y) : cls D x = cls D y :=
  Quot.sound h

/-- Crossing a face keeps the cells on it. -/
theorem cls_crossFlag {D : Finset (Fin 4)} (h : 3 ∉ D) (x : Flag T) :
    cls D (crossFlag x) = cls D x :=
  (cls_eq_of_step (D := D) (Or.inr ⟨h, rfl⟩)).symm

/-- Forgetting some of the cells. -/
def restrict {D D' : Finset (Fin 4)} (h : D' ⊆ D) : Cls T D → Cls T D' :=
  Quot.map id fun _ _ hs => hs.mono h

/-- The class of a flag restricts to its class. -/
@[simp]
theorem restrict_cls {D D' : Finset (Fin 4)} (h : D' ⊆ D) (x : Flag T) :
    restrict h (cls D x) = cls D' x := rfl

/-- An invariant of the steps is one of the chain. -/
theorem eq_of_cls_eq {A : Type*} {D : Finset (Fin 4)} (F : Flag T → A)
    (hF : ∀ x y, Step D x y → F x = F y) {x y : Flag T} (h : cls D x = cls D y) : F x = F y :=
  congrArg (Quot.lift F hF) h

variable (T)

/-- The vertices: sets of dimensions with chains of cells. -/
abbrev Vertex : Type := Σ D : Dims, Cls T D.1

instance : Fintype (Vertex T) := Fintype.ofFinite _

/-- The number of vertices. -/
abbrev numVertex : ℕ := Fintype.card (Vertex T)

/-- There is a numbering in which larger sets of dimensions come first. -/
theorem exists_vertexNumber :
    ∃ e : Vertex T ≃ Fin (numVertex T), ∀ v w, w.1.1.card < v.1.1.card → e v < e w := by
  let e₀ := Fintype.equivFin (Vertex T)
  let f : Fin (numVertex T) → ℕ := fun i => 4 - (e₀.symm i).1.1.card
  refine ⟨e₀.trans (Tuple.sort f).symm, fun v w h => ?_⟩
  by_contra hc
  have := Tuple.monotone_sort f (not_lt.1 hc)
  have hv := Finset.card_le_univ v.1.1
  simp only [Function.comp_apply, Equiv.trans_apply, Equiv.apply_symm_apply,
    Equiv.symm_apply_apply, f, Fintype.card_fin] at this hv
  omega

/-- A numbering of the vertices in which larger sets of dimensions come first. -/
def number : Vertex T ≃ Fin (numVertex T) := (exists_vertexNumber T).choose

/-- Larger sets of dimensions have smaller numbers. -/
theorem number_lt_number {v w : Vertex T} (h : w.1.1.card < v.1.1.card) :
    number T v < number T w :=
  (exists_vertexNumber T).choose_spec v w h

/-- Simplices by shape and chain of the top set. -/
abbrev Cell (n : ℕ) : Type := Σ c : Shape n, Cls T (c.1 0).1

variable {T}

/-- The vertices of a simplex. -/
def Cell.vertex {n : ℕ} (a : Cell T n) (i : Fin (n + 1)) : Vertex T :=
  ⟨a.1.1 i, restrict (a.1.subset_top i) a.2⟩

/-- The simplex of a shape at a flag. -/
def cellAt {n : ℕ} (c : Shape n) (x : Flag T) : Cell T n := ⟨c, cls _ x⟩

/-- Every simplex is one at a flag. -/
theorem exists_cellAt_eq {n : ℕ} (a : Cell T n) : ∃ x, cellAt a.1 x = a := by
  obtain ⟨c, q⟩ := a
  obtain ⟨x, rfl⟩ := cls_surjective _ q
  exact ⟨x, rfl⟩

/-- The vertices of the simplex at a flag. -/
theorem vertex_cellAt {n : ℕ} (c : Shape n) (x : Flag T) (i : Fin (n + 1)) :
    (cellAt c x).vertex i = ⟨c.1 i, cls _ x⟩ := rfl

/-- The numbers of the vertices of a simplex increase. -/
theorem strictMono_number_vertex {n : ℕ} (a : Cell T n) :
    StrictMono fun i => number T (a.vertex i) :=
  fun _ _ hij => number_lt_number T (Finset.card_lt_card (a.1.2 hij))

/-- The numbered vertices of a simplex. -/
def Cell.support {n : ℕ} (a : Cell T n) : Finset (Fin (numVertex T)) :=
  Finset.univ.image fun i => number T (a.vertex i)

/-- A simplex in dimension `n` has `n + 1` vertices. -/
theorem card_support {n : ℕ} (a : Cell T n) : a.support.card = n + 1 := by
  rw [Cell.support, card_image_of_injective _ (strictMono_number_vertex a).injective, card_univ,
    Fintype.card_fin]

variable (T)

/-- The simplices, as sets of numbered vertices. -/
def faces : Set (Finset (Fin (numVertex T))) := {s | ∃ (n : ℕ) (a : Cell T n), a.support = s}

variable {T}

/-- Simplices have vertices. -/
theorem nonempty_of_mem_faces : ∀ s ∈ faces T, s.Nonempty := by
  rintro _ ⟨n, a, rfl⟩
  rw [← card_pos, card_support]
  omega

/-- Every vertex is a simplex. -/
theorem singleton_mem_faces (v : Fin (numVertex T)) : {v} ∈ faces T := by
  obtain ⟨⟨D, q⟩, rfl⟩ := (number T).surjective v
  obtain ⟨x, rfl⟩ := cls_surjective _ q
  refine ⟨0, cellAt ⟨fun _ => D, fun i j hij => absurd hij (by omega)⟩ x, ?_⟩
  simp [Cell.support, vertex_cellAt]

/-- Some of the vertices of a simplex span a simplex. -/
theorem mem_faces_of_subset :
    ∀ s ∈ faces T, ∀ u : Finset (Fin (numVertex T)), u ⊆ s → u.Nonempty → u ∈ faces T := by
  rintro _ ⟨n, a, rfl⟩ u hu hne
  classical
  obtain ⟨c, q⟩ := a
  obtain ⟨x, rfl⟩ := cls_surjective _ q
  set J := Finset.univ.filter fun i => number T ((cellAt c x).vertex i) ∈ u with hJ
  have hsupp : J.image (fun i => number T ((cellAt c x).vertex i)) = u := by
    ext y
    simp only [hJ, mem_image, mem_filter, mem_univ, true_and]
    refine ⟨fun ⟨i, hi, e⟩ => e ▸ hi, fun hy => ?_⟩
    obtain ⟨i, -, rfl⟩ := mem_image.1 (hu hy)
    exact ⟨i, hy, rfl⟩
  have hpos : 0 < J.card := by
    refine card_pos.2 ?_
    rw [← Finset.image_nonempty (f := fun i => number T ((cellAt c x).vertex i)), hsupp]
    exact hne
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
  refine ⟨m, cellAt (c.select (J.orderEmbOfFin hm) (J.orderEmbOfFin hm).strictMono) x, ?_⟩
  rw [← hsupp]
  conv_rhs => rw [← image_orderEmbOfFin_univ J hm, image_image]
  rfl

/-- A simplex is determined by its set of vertices. -/
theorem eq_of_support_eq {n : ℕ} {a b : Cell T n} (h : a.support = b.support) : a = b := by
  have hfun : ∀ c : Cell T n,
      (fun i => number T (c.vertex i)) = c.support.orderEmbOfFin (card_support c) := fun c =>
    orderEmbOfFin_unique _ (fun i => mem_image_of_mem _ (mem_univ i)) (strictMono_number_vertex c)
  have he : ∀ i, a.vertex i = b.vertex i := fun i => (number T).injective <| by
    have ha := congrFun (hfun a) i
    have hb := congrFun (hfun b) i
    simp only [h] at ha
    exact ha.trans hb.symm
  obtain ⟨c, q⟩ := a
  obtain ⟨c', q'⟩ := b
  obtain rfl : c = c' :=
    Subtype.ext (funext fun i => congrArg (fun v : Vertex T => v.1) (he i))
  obtain ⟨x, rfl⟩ := cls_surjective _ q
  obtain ⟨y, rfl⟩ := cls_surjective _ q'
  have h0 := he 0
  simp only [Cell.vertex, restrict_cls, Sigma.mk.inj_iff, heq_eq_eq, true_and] at h0
  rw [h0]

variable (T)

/-- The simplices with `n + 1` vertices are the simplices by shape and chain. -/
def simplexEquiv (n : ℕ) :
    Cell T n ≃ {s : Finset (Fin (numVertex T)) // s ∈ faces T ∧ s.card = n + 1} :=
  Equiv.ofBijective (fun a => ⟨a.support, ⟨n, a, rfl⟩, card_support a⟩)
    ⟨fun _ _ h => eq_of_support_eq (congrArg Subtype.val h), by
      rintro ⟨_, ⟨m, a, rfl⟩, hs⟩
      rw [card_support] at hs
      obtain rfl : m = n := by omega
      exact ⟨a, rfl⟩⟩

variable {T}

/-- The vertices of a simplex in increasing order. -/
theorem orderEmbOfFin_support {n : ℕ} (a : Cell T n) (i : Fin (n + 1)) :
    a.support.orderEmbOfFin (card_support a) i = number T (a.vertex i) :=
  (congrFun (orderEmbOfFin_unique _ (fun i => mem_image_of_mem _ (mem_univ i))
    (strictMono_number_vertex a)) i).symm

end SpineCalculus.OneLoop.Truncated

end
