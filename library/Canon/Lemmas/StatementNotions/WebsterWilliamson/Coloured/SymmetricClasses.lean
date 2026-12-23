import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.FlagTheory
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.UniversalRing
import Mathlib.LinearAlgebra.Matrix.Swap

/-!
# Symmetric classes of webs

The cohomology of the classifying stack of a torus consists of the polynomials in the classes of the
coordinates. The edges of a web have products of general linear groups. The cohomology of their
classifying stacks consists of the symmetric polynomials. Every vertex of a web leads to relations:
a symmetric polynomial has the same value for the edges on both sides.

## Main definitions

* `WebsterWilliamson.Web.flags W`: the web in which all strands have the colour one.
* `WebsterWilliamson.QuotientStack.FlagTheory.UnitClass`: elements that generate the cohomology of
  the classifying stacks of tori.

## Main results

* `WebsterWilliamson.QuotientStack.FlagTheory.UnitClass.exists_pull_eq_eval`: the symmetric
  polynomials have classes in the cohomology of a web.
* `WebsterWilliamson.QuotientStack.FlagTheory.UnitClass.eval_rename_left_eq`: the relations.
-/

open CategoryTheory MvPolynomial Matrix Soergel

noncomputable section

universe w

namespace WebsterWilliamson

variable {N : ℕ}

namespace blockSubgroup

variable {b : Fin N → Fin N} {A B : Type*} [CommRing A] [CommRing B]

variable (A) in
/-- The matrix of a transposition of two indices of a block. -/
def swap {i j : Fin N} (h : b i = b j) : blockSubgroup b A :=
  ⟨GeneralLinearGroup.swap A i j, fun p q hpq ↦ by
    change Matrix.swap A i j p q = 0
    rw [Matrix.swap, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, if_neg]
    rintro h'
    obtain rfl : Equiv.swap i j p = q := by simpa using h'
    refine hpq ?_
    rw [Equiv.swap_apply_def]
    split_ifs <;> simp_all⟩

theorem conj_swap_apply (i j : Fin N) (g : GL (Fin N) A) (p q : Fin N) :
    (GeneralLinearGroup.swap A i j * g * (GeneralLinearGroup.swap A i j)⁻¹).1 p q =
      g.1 (Equiv.swap i j p) (Equiv.swap i j q) := by
  change (Matrix.swap A i j * g.1 * Matrix.swap A i j) p q = _
  rw [Matrix.swap, Equiv.Perm.permMatrix, PEquiv.mul_toMatrix_toPEquiv,
    PEquiv.toMatrix_toPEquiv_mul]
  rfl

variable (A) in
/-- Conjugation with the matrix of a transposition, on diagonal matrices. -/
def conjSwap (i j : Fin N) :
    blockSubgroup (id : Fin N → Fin N) A →* blockSubgroup (id : Fin N → Fin N) A :=
  ((MulAut.conj (GeneralLinearGroup.swap A i j)).toMonoidHom.comp
    (Subgroup.subtype _)).codRestrict _ fun g p q hpq ↦
      (conj_swap_apply i j g.1 p q).trans (g.2 _ _ ((Equiv.swap i j).injective.ne hpq))

end blockSubgroup

namespace Web

variable (W : Web N)

/-- The web with the same vertices and the same edges in which all strands have the colour one. -/
def flags : Web N where
  Vertex := W.Vertex
  Edge := W.Edge
  left := W.left
  right := W.right
  vertex := W.vertex
  edge _ := id
  vertex_eq_of_left a _ _ := congrArg (W.vertex a)
  vertex_eq_of_right a _ _ := congrArg (W.vertex a)

/-- The map from the web in which all strands have the colour one. -/
def fromFlags : W.flags.Hom W where
  vertex := id
  edge := id
  left_vertex _ := rfl
  right_vertex _ := rfl
  vertex_eq _ _ _ := id
  edge_eq x _ _ := congrArg (W.edge x)

theorem isFlag_fromFlags : W.fromFlags.IsFlag where
  bijective_vertex := Function.bijective_id
  bijective_edge := Function.bijective_id
  vertex_eq _ _ _ := id
  injective_edge _ := Function.injective_id

section Swap

variable {W} (k : Type) [CommRing k] [IsEmpty W.Vertex] (i : Fin N) (τ : W.Edge → Fin N)

/-- The map that exchanges two strands of every edge of a web without vertices. -/
def swapMap : QuotientStack.Map (W.flags.stack k) (W.flags.stack k) where
  onGroup A _ _ := (W.flags.group A).symm.toMonoidHom.comp ((MonoidHom.pi fun y ↦
    (blockSubgroup.conjSwap A i (τ y)).comp (Pi.evalMonoidHom _ y)).comp
      (W.flags.group A).toMonoidHom)
  onPoints x := x
  onGroup_mapGroup {_ B} _ _ _ _ f _ := (W.flags.group B).injective (funext fun _ ↦
    Subtype.ext (Units.ext (Matrix.ext fun _ _ ↦ (blockSubgroup.conj_swap_apply ..).trans
      (congrArg f (blockSubgroup.conj_swap_apply ..).symm))))
  onPoints_mapPoint _ _ := rfl
  onPoints_smul {A} _ _ _ _ :=
    (W.flags.points A).injective (funext fun a ↦ isEmptyElim (α := W.Vertex) a)

theorem isSmooth_swapMap : (swapMap k i τ).IsSmooth :=
  QuotientStack.Map.IsSmooth.of_exists_lift (fun _ _ _ _ _ _ y h ↦ ⟨y, h.symm, rfl⟩)
    fun _ _ _ _ ↦ W.flags.surjective_mapGroup

variable {k} in
/-- The map that exchanges strands, followed by the map to the web. -/
def swapTranslation (h : ∀ y, W.edge y i = W.edge y (τ y)) :
    (W.fromFlags.map k).Translation ((W.fromFlags.map k).comp (swapMap k i τ)) where
  elem {A} _ _ _ := (W.group A).symm fun y ↦ blockSubgroup.swap A (h y)
  elem_mapPoint {_ B} _ _ _ _ f _ := (W.group B).injective (funext fun y ↦
    Subtype.ext (GeneralLinearGroup.map_swap f.toRingHom i (τ y)).symm)
  elem_smul_onPoints {A} _ _ _ :=
    (W.points A).injective (funext fun a ↦ isEmptyElim (α := W.Vertex) a)
  elem_smul {A} _ _ _ _ := (W.group A).injective (funext fun _ ↦
    Subtype.ext (inv_mul_cancel_right _ _).symm)

end Swap

section Vertex

/-- The web with one edge and without vertices. -/
def ofEdge (b : Fin N → Fin N) : Web N where
  Vertex := Empty
  Edge := PUnit
  left := nofun
  right := nofun
  vertex := nofun
  edge _ := b
  vertex_eq_of_left := nofun
  vertex_eq_of_right := nofun

variable {W} (b : Fin N → Fin N) (k : Type) [CommRing k]

/-- The map to the web of one of the edges. -/
def toEdge (x : W.Edge) : W.flags.Hom (ofEdge b).flags where
  vertex := nofun
  edge _ := x
  left_vertex := nofun
  right_vertex := nofun
  vertex_eq := nofun
  edge_eq _ _ _ := id

theorem isSmooth_toEdge (x : W.Edge) : ((toEdge b x).map k).IsSmooth :=
  (toEdge b x).isSmooth_map k (fun a : Empty ↦ a.elim) fun a : Empty ↦ a.elim

/-- The matrix of a vertex relates the two edges at this vertex. -/
def vertexTranslation (a : W.Vertex) :
    ((ofEdge (W.vertex a)).fromFlags.comp (toEdge _ (W.right a))).map k |>.Translation
      (((ofEdge (W.vertex a)).fromFlags.comp (toEdge _ (W.left a))).map k) where
  elem {A} _ _ x := ((ofEdge (W.vertex a)).group A).symm fun _ ↦ W.flags.points A x a
  elem_mapPoint _ _ := rfl
  elem_smul_onPoints _ := funext nofun
  elem_smul {A} _ _ _ _ := ((ofEdge (W.vertex a)).group A).injective (funext fun _ ↦
    Subtype.ext (inv_mul_cancel_right _ _))

end Vertex

section Edges

/-- The web without its vertices. -/
def edges : Web N where
  Vertex := Empty
  Edge := W.Edge
  left := Empty.elim
  right := Empty.elim
  vertex := Empty.elim
  edge := W.edge
  vertex_eq_of_left a := a.elim
  vertex_eq_of_right a := a.elim

instance : IsEmpty W.edges.Vertex := inferInstanceAs (IsEmpty Empty)

instance [Fintype W.Edge] : Fintype W.edges.Edge := inferInstanceAs (Fintype W.Edge)

/-- The map to the web without vertices. -/
def toEdges : W.Hom W.edges where
  vertex := Empty.elim
  edge := id
  left_vertex a := a.elim
  right_vertex a := a.elim
  vertex_eq a := a.elim
  edge_eq _ _ _ := id

theorem isSmooth_toEdges (k : Type) [CommRing k] : (W.toEdges.map k).IsSmooth :=
  W.toEdges.isSmooth_map k (fun a : Empty ↦ a.elim) fun a : Empty ↦ a.elim

end Edges

end Web

namespace QuotientStack.FlagTheory

variable {k R : Type} [CommRing k] [CommRing R] (T : FlagTheory.{w} k R)

/-- Elements that are preserved by inverse images. They generate the modules of the classifying
stacks of tori freely over the polynomials in the classes of the coordinates. -/
structure UnitClass where
  /-- The element for a quotient stack. -/
  one (S : QuotientStack k) : T.H S
  pull_one {S S' : QuotientStack k} {φ : Map S S'} (hφ : φ.IsSmooth) : T.pull hφ (one S') = one S
  bijective_eval {N : ℕ} (W : Web N) [IsEmpty W.Vertex] [Finite W.Edge] : Function.Bijective
    fun p : MvPolynomial (W.Edge × Fin N) R ↦ T.eval W.isFlag_fromFlags.coordinate p (one _)

namespace UnitClass

variable {T} (u : T.UnitClass) (W : Web N)

section NoVertices

variable [IsEmpty W.Vertex] [Fintype W.Edge]

theorem mem_symmetricPolynomials {p : MvPolynomial (W.Edge × Fin N) R} {y : T.H (W.stack k)}
    (h : T.pull W.isFlag_fromFlags.isSmooth y =
      T.eval W.isFlag_fromFlags.coordinate p (u.one _)) : p ∈ W.symmetricPolynomials R := by
  classical
  intro x i j hij
  let τ (y : W.Edge) : Fin N := if y = x then j else i
  have hτ (y) : W.edge y i = W.edge y (τ y) := by
    by_cases hy : y = x
    · rw [show τ y = j from if_pos hy, hy, hij]
    · rw [show τ y = i from if_neg hy]
  have hσ : Equiv.swap (x, i) (x, j) =
      fun s : W.Edge × Fin N ↦ (s.1, Equiv.swap i (τ s.1) s.2) := by
    refine funext fun ⟨y, p⟩ ↦ ?_
    by_cases hy : y = x
    · rw [show τ y = j from if_pos hy, hy]
      exact (Prod.mk_right_injective x).swap_apply i j p
    · rw [show τ y = i from if_neg hy, Equiv.swap_self]
      exact Equiv.swap_apply_of_ne_of_ne (fun h ↦ hy congr(($h).1)) fun h ↦ hy congr(($h).1)
  refine (u.bijective_eval W).1 ?_
  have h₁ := T.pull_eval (Web.isSmooth_swapMap k i τ) (χ := W.isFlag_fromFlags.coordinate)
    (χ' := W.isFlag_fromFlags.coordinate) (σ := fun s ↦ (s.1, Equiv.swap i (τ s.1) s.2))
    (fun s A _ _ g ↦ Units.ext (blockSubgroup.conj_swap_apply i (τ s.1) _ s.2 s.2)) p (u.one _)
  rw [u.pull_one, ← h, T.pull_pull, ← T.pull_eq (Web.swapTranslation i τ hτ)
    W.isFlag_fromFlags.isSmooth, h, ← hσ] at h₁
  convert h₁.symm

/-- The symmetric polynomials come from the classifying stack. -/
theorem exists_pull_eq [IsDomain R] {p : MvPolynomial (W.Edge × Fin N) R}
    (hp : p ∈ W.symmetricPolynomials R) : ∃ y : T.H (W.stack k),
      T.pull W.isFlag_fromFlags.isSmooth y =
        T.eval W.isFlag_fromFlags.coordinate p (u.one _) := by
  obtain ⟨y, hy⟩ := T.surjective_flagSum W.isFlag_fromFlags
    (T.eval W.isFlag_fromFlags.coordinate p (u.one _))
  choose q hq using fun e ↦ (u.bijective_eval W).2 (T.pull W.isFlag_fromFlags.isSmooth (y e))
  have h := (u.bijective_eval W).1 ((T.flagSum_eq_eval _ fun e ↦ (hq e).symm).symm.trans hy)
  have h₀ := W.apply_zero_eq_sum (fun e ↦ u.mem_symmetricPolynomials W (hq e).symm) (h ▸ hp)
  exact ⟨y 0, (hq 0).symm.trans congr(T.eval _ $(h₀.trans h) _)⟩

end NoVertices

instance (b : Fin N → Fin N) : IsEmpty (Web.ofEdge b).Vertex := inferInstanceAs (IsEmpty Empty)

instance (b : Fin N → Fin N) : Fintype (Web.ofEdge b).Edge := inferInstanceAs (Fintype PUnit)

variable {W} in
theorem exists_pull_eq_eval [Fintype W.Edge] [IsDomain R] {p : MvPolynomial (W.Edge × Fin N) R}
    (hp : p ∈ W.symmetricPolynomials R) : ∃ y : T.H (W.stack k),
      T.pull W.isFlag_fromFlags.isSmooth y =
        T.eval W.isFlag_fromFlags.coordinate p (u.one _) := by
  obtain ⟨y, hy⟩ := u.exists_pull_eq W.edges (p := p) hp
  let e : W.flags.Hom W.edges.flags := W.flags.toEdges
  have he : (e.map k).IsSmooth := W.flags.isSmooth_toEdges k
  have hm := Web.Hom.map_comp (k := k) W.toEdges W.fromFlags
  have hs : ((W.toEdges.comp W.fromFlags).map k).IsSmooth :=
    hm ▸ (W.isSmooth_toEdges k).comp W.isFlag_fromFlags.isSmooth
  have h : T.pull @he (T.eval W.edges.isFlag_fromFlags.coordinate p (u.one _)) =
      T.eval W.isFlag_fromFlags.coordinate p (u.one _) := by
    refine (T.pull_eval @he (χ := W.isFlag_fromFlags.coordinate) (σ := id) (fun _ _ _ _ _ ↦ rfl) p
      _).trans ?_
    rw [u.pull_one, rename_id_apply]
  have h₁ := T.pull_pull_of_eq (W.isSmooth_toEdges k) W.isFlag_fromFlags.isSmooth @hs hm y
  have h₂ := T.pull_pull_of_eq W.edges.isFlag_fromFlags.isSmooth @he @hs (Web.Hom.map_comp ..) y
  exact ⟨_, h₁.trans (h₂.symm.trans ((congrArg _ hy).trans h))⟩

variable {W} in
/-- The relations of the vertices. -/
theorem eval_rename_left_eq [IsDomain R] (a : W.Vertex) {g : MvPolynomial (Fin N) R}
    (hg : g ∈ blockInvariants R (W.vertex a)) :
    T.eval W.isFlag_fromFlags.coordinate (rename (Prod.mk (W.left a)) g) (u.one (W.flags.stack k)) =
      T.eval W.isFlag_fromFlags.coordinate (rename (Prod.mk (W.right a)) g) (u.one _) := by
  let V := Web.ofEdge (W.vertex a)
  obtain ⟨y, hy⟩ := u.exists_pull_eq V (V.edgePolynomial R PUnit.unit ⟨g, hg⟩).2
  have key (x : W.Edge) : T.eval W.isFlag_fromFlags.coordinate (rename (Prod.mk x) g)
      (u.one (W.flags.stack k)) =
        T.pull (Web.isSmooth_toEdge (W.vertex a) k x) (T.pull V.isFlag_fromFlags.isSmooth y) := by
    rw [hy, T.pull_eval _ (χ := W.isFlag_fromFlags.coordinate) (σ := fun s ↦ (x, s.2))
      fun _ _ _ _ _ ↦ rfl, u.pull_one]
    exact congrArg (T.eval _ · (u.one _))
      (rename_rename (Prod.mk PUnit.unit) (fun s : PUnit × Fin N ↦ (x, s.2)) g).symm
  rw [key, key, T.pull_pull, T.pull_pull]
  exact (LinearMap.congr_fun (T.pull_eq (Web.vertexTranslation k a) _ _) y).symm

end UnitClass

end QuotientStack.FlagTheory

end WebsterWilliamson
