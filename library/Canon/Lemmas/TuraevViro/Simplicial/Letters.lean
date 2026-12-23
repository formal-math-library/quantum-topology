/-
The letters of the triangles of a tetrahedron, read from their last vertices.
-/
import Canon.Lemmas.StringNet.FaceLetters
import Canon.Lemmas.StringNet.SphereJoin
import Canon.Lemmas.TuraevViro.Simplicial.FirstSides
import Canon.Lemmas.TuraevViro.Simplicial.TetrahedronGraph

/-!
# The letters of the triangles of a tetrahedron

The edges of a complex are directed from the larger to the smaller vertex.  A triangle on the
boundary sphere of a tetrahedron, read from its last vertex, is then one of two words.

## Main definitions

* `PreAbstractSimplicialComplex.cellDirection`: the directions of the edges on the boundary sphere.
* `PreAbstractSimplicialComplex.IsSplit`: the triangle `x < y < z` is read as `(z, x, y)`.

## Main results

* `PreAbstractSimplicialComplex.faceLetters_cellSphere`: the letters of a triangle.
* `PreAbstractSimplicialComplex.isSplit_iff`: the two cases, by the orientation.
* `PreAbstractSimplicialComplex.faceLetters_inner`,
  `PreAbstractSimplicialComplex.faceLetters_outer`: the letters from inside and from outside, read
  from the first or from the last vertex.
-/

universe u

open StringNet TuraevViro
open Published3.CombinatorialMap (tetrahedron)

namespace PreAbstractSimplicialComplex

variable {m : ℕ} {K : PreAbstractSimplicialComplex (Fin m)} (P : Set (Fin 4 → Fin m))

/-- The edges of the boundary sphere of a tetrahedron are directed from the larger to the smaller
vertex. -/
noncomputable def cellDirection (σ : K.OrdTetrahedron) : StringNet.Orientation (cellSphere P σ) :=
  ⟨fun d => decide (d.snd < d.fst), fun d => (congrArg (fun d => decide (d.snd < d.fst))
    (cellSphere_apply P σ d).2.2).trans (decide_symm_lt d)⟩

/-- The last vertex of a triangle belongs to it. -/
theorem last_mem_verts (t : K.OrdTriangle) : t.1.2.2 ∈ t.verts := by
  simp [OrdTriangle.verts]

/-- The side of a triangle that starts at its last vertex. -/
theorem fst_cornerBase_last (σ : K.OrdTetrahedron) (i : Fin 4) :
    ((cornerBase P last_mem_verts σ).1 i).fst = if i = 3 then 2 else 3 := by
  refine σ.toFun_injective ((toFun_cornerBase (P := P) last_mem_verts σ i).trans ?_)
  fin_cases i <;> rfl

/-- On the boundary sphere of the tetrahedron `σ` the triangle `x < y < z` opposite to the corner
`i` lies to the left of the sides `(z, x)`, `(x, y)` and `(y, z)`. -/
def IsSplit (σ : K.OrdTetrahedron) (i : Fin 4) : Prop :=
  σ.toFun ∈ P ↔ i = 0 ∨ i = 2

/-- The triangle is read as `(z, x, y)` if its vertices, after the fourth vertex of the tetrahedron,
are in a positive order. -/
theorem isSplit_iff {P : Set (Fin 4 → Fin m)} (hP : K.IsOrientation P) (σ : K.OrdTetrahedron)
    (i : Fin 4) : IsSplit P σ i ↔ coneTuple (σ.toFun i) (σ.triangle i) ∈ P := by
  have h := hP.2.1 _ σ.toFun_injective (σ.image_toFun ▸ σ.verts_mem)
  have key : ∀ i : Fin 4, ∃ π : Equiv.Perm (Fin 4), (π.sign = 1 ↔ i = 0 ∨ i = 2) ∧
      π = ![i, if i = 0 then 1 else 0, if i ≤ 1 then 2 else 1, if i = 3 then 2 else 3] := by
    decide +kernel
  obtain ⟨π, hs, hπ⟩ := key i
  have hv : σ.toFun ∘ π = coneTuple (σ.toFun i) (σ.triangle i) := by
    rw [hπ]
    funext j
    fin_cases i <;> fin_cases j <;> rfl
  rw [← hv, h π, hs, IsSplit]

/-- A tetrahedron consists of a triangle and the fourth vertex. -/
theorem OrdTetrahedron.toFun_notMem_triangle (σ : K.OrdTetrahedron) (i : Fin 4) :
    σ.toFun i ∉ (σ.triangle i).verts ∧ insert (σ.toFun i) (σ.triangle i).verts = σ.verts := by
  rw [σ.verts_triangle]
  exact ⟨Finset.notMem_erase _ _, Finset.insert_erase
    (σ.image_toFun ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i))⟩

/-- Two tetrahedra at a triangle read it in opposite directions. -/
theorem isSplit_iff_not_isSplit {P : Set (Fin 4 → Fin m)} (hP : K.IsOrientation P)
    {σ τ : K.OrdTetrahedron} {i j : Fin 4} (h : σ.triangle i = τ.triangle j)
    (hne : σ.toFun i ≠ τ.toFun j) : IsSplit P σ i ↔ ¬ IsSplit P τ j := by
  have hσ := σ.toFun_notMem_triangle i
  have hτ := τ.toFun_notMem_triangle j
  rw [isSplit_iff hP, isSplit_iff hP, ← h]
  exact coneTuple_mem_iff_not hP _ hne hσ.1 (hσ.2.symm ▸ σ.verts_mem) (h.symm ▸ hτ.1)
    (h.symm ▸ hτ.2.symm ▸ τ.verts_mem)

open Classical in
/-- **The letters of a triangle**, read from its last vertex. -/
theorem faceLetters_cellSphere {C : Type u} (X : K.OrdEdge → C) (σ : K.OrdTetrahedron) (i : Fin 4) :
    faceLetters (cellSphere P σ) (cellDirection P σ) (fun e => X (σ.edge e))
      (cornerBase P last_mem_verts σ).1 i =
    if IsSplit P σ i then [(true, X (σ.triangle i).edge1), (false, X (σ.triangle i).edge2),
      (false, X (σ.triangle i).edge0)]
    else [(true, X (σ.triangle i).edge0), (true, X (σ.triangle i).edge2),
      (false, X (σ.triangle i).edge1)] := by
  have hb := fst_cornerBase_last P σ
  generalize cornerBase P last_mem_verts σ = b at hb
  have ho : ∀ d, (cellDirection P σ).1 d = decide (d.snd < d.fst) := fun _ => rfl
  generalize cellDirection P σ = o at ho
  obtain ⟨b, hb'⟩ := b
  by_cases h : σ.toFun ∈ P
  · have hS : cellSphere P σ = tetrahedron := if_pos h
    have key : ∀ (i : Fin 4) (x : (⊤ : SimpleGraph (Fin 4)).Dart), tetrahedron.face x = i →
        x.fst = (if i = 3 then 2 else 3) →
          x = (![side 3 1, side 3 2, side 3 0, side 2 1] : Fin 4 → _) i := by decide +kernel
    generalize cellSphere P σ = S at *
    subst hS
    simp only [IsSplit, h, true_iff]
    rw [faceLetters, key i _ (hb' i) (hb i), walk_tetrahedron]
    simp only [ho]
    fin_cases i <;> rfl
  · have hS : cellSphere P σ = tetrahedron.mirror := if_neg h
    have key : ∀ (i : Fin 4) (x : (⊤ : SimpleGraph (Fin 4)).Dart), tetrahedron.mirror.face x = i →
        x.fst = (if i = 3 then 2 else 3) →
          x = (![side 3 2, side 3 0, side 3 1, side 2 0] : Fin 4 → _) i := by decide +kernel
    generalize cellSphere P σ = S at *
    subst hS
    simp only [IsSplit, h, false_iff]
    rw [faceLetters, key i _ (hb' i) (hb i), walk_mirror_tetrahedron]
    simp only [ho]
    fin_cases i <;> rfl

/-! ### Letters from another side -/

variable {P}

/-- The rotation keeps the first vertex of a side. -/
theorem fst_rot (σ : K.OrdTetrahedron) (d) : ((cellSphere P σ).rot d).fst = d.fst := by
  have h := ((cellSphere P σ).vert_eq_iff ((cellSphere P σ).rot d) d).2 ⟨-1, by simp⟩
  rwa [(cellSphere_apply P σ _).1, (cellSphere_apply P σ _).1] at h

/-- The side of a triangle that starts at its first vertex. -/
theorem fst_cornerBase_first {c : K.OrdTriangle → Fin m} (hc : ∀ t, c t ∈ t.verts)
    {σ : K.OrdTetrahedron} {i : Fin 4} (h : c (σ.triangle i) = (σ.triangle i).1.1) :
    ((cornerBase P hc σ).1 i).fst = if i = 0 then 1 else 0 := by
  refine σ.toFun_injective (((toFun_cornerBase (P := P) hc σ i).trans h).trans ?_)
  fin_cases i <;> rfl

/-- The sides `(z, x)` and `(x, y)` follow each other, from inside or from outside. -/
private theorem next_side : ∀ (s : ℤˣ) (i : Fin 4) (x y : (⊤ : SimpleGraph (Fin 4)).Dart),
    let S := if s = 1 then tetrahedron else tetrahedron.mirror
    S.face x = i → x.fst = (if i = 3 then 2 else 3) → S.face y = i →
      y.fst = (if i = 0 then 1 else 0) →
        ((s = 1 ↔ i = 0 ∨ i = 2) → (S.rot⁻¹ * S.flip) x = y) ∧
          (¬ (s = 1 ↔ i = 0 ∨ i = 2) →
            (S.mirror.rot⁻¹ * S.mirror.flip) (S.rot x) = S.rot y) := by
  decide +kernel

/-- The side after the one from the last vertex starts at the first vertex. -/
theorem next_cornerBase {c : K.OrdTriangle → Fin m} (hc : ∀ t, c t ∈ t.verts)
    {σ : K.OrdTetrahedron} {i : Fin 4} (h : c (σ.triangle i) = (σ.triangle i).1.1) :
    (IsSplit P σ i → ((cellSphere P σ).rot⁻¹ * (cellSphere P σ).flip)
        ((cornerBase P last_mem_verts σ).1 i) = (cornerBase P hc σ).1 i) ∧
      (¬ IsSplit P σ i → ((cellSphere P σ).mirror.rot⁻¹ * (cellSphere P σ).mirror.flip)
        ((mirrorBase _ (cornerBase P last_mem_verts σ)).1 i) =
          (mirrorBase _ (cornerBase P hc σ)).1 i) := by
  obtain ⟨s, hs, hS⟩ := exists_cellSphere_eq P σ
  have h1 := next_side s i ((cornerBase P last_mem_verts σ).1 i) ((cornerBase P hc σ).1 i)
  rw [← hS, ← hs] at h1
  exact h1 ((cornerBase P last_mem_verts σ).2 i) (fst_cornerBase_last P σ i)
    ((cornerBase P hc σ).2 i) (fst_cornerBase_first hc h)

/-- The letters of a face from the next side on. -/
theorem map_walk_next {D V E F : Type} [Finite D] (M : CombinatorialMapB D V E F) {α : Type*}
    (f : D → α) {x : D} {a : α} {l : List α} (h : (walk M x).map f = a :: l) :
    (walk M ((M.rot⁻¹ * M.flip) x)).map f = l ++ [a] := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (walk_period_pos M x).ne'
  have hx : walk M x = x :: (walk M x).tail := by rw [walk, hn]; rfl
  rw [hx, List.map_cons, List.cons.injEq] at h
  rw [walk_next, List.map_append, h.2, ← h.1]
  rfl

variable {c : K.OrdTriangle → Fin m} (hc : ∀ t, c t ∈ t.verts) {C : Type u} (X : K.OrdEdge → C)
  {σ : K.OrdTetrahedron} {i : Fin 4} {t : K.OrdTriangle} (ht : σ.triangle i = t) {p : Prop}
  [Decidable p] (h : c t = if p then t.1.1 else t.1.2.2)
include ht h

/-- The letters of a triangle from inside, read from its first vertex if it is read as
`(z, x, y)`. -/
theorem faceLetters_inner (hs : IsSplit P σ i ↔ p) :
    faceLetters (cellSphere P σ) (cellDirection P σ) (fun e => X (σ.edge e))
        (cornerBase P hc σ).1 i =
      if p then [(false, X t.edge2), (false, X t.edge0), (true, X t.edge1)]
      else [(true, X t.edge0), (true, X t.edge2), (false, X t.edge1)] := by
  subst ht
  have hl := faceLetters_cellSphere P X σ i
  split_ifs at h ⊢ with hp
  · rw [if_pos (hs.2 hp)] at hl
    rw [faceLetters, ← (next_cornerBase hc h).1 (hs.2 hp)]
    exact map_walk_next _ _ hl
  · rw [if_neg (mt hs.1 hp)] at hl
    rwa [faceLetters, cornerBase_congr hc last_mem_verts h]

/-- The letters of a triangle from outside, read from its first vertex if it is read as `(z, y, x)`
from inside. -/
theorem faceLetters_outer (hs : IsSplit P σ i ↔ ¬ p) :
    faceLetters (cellSphere P σ).mirror (mirrorOrientation _ (cellDirection P σ))
        (fun e => X (σ.edge e)) (mirrorBase _ (cornerBase P hc σ)).1 i =
      if p then [(false, X t.edge2), (false, X t.edge0), (true, X t.edge1)]
      else [(true, X t.edge0), (true, X t.edge2), (false, X t.edge1)] := by
  subst ht
  have hl := (faceLetters_mirror _ (cellDirection P σ) (fun e => X (σ.edge e))
    (cornerBase P last_mem_verts σ) i).trans (congrArg (fun l => l.reverse.map fun p => (!p.1, p.2))
      (faceLetters_cellSphere P X σ i))
  split_ifs at h ⊢ with hp
  · have hs' := fun h' => hs.1 h' hp
    rw [if_neg hs'] at hl
    rw [faceLetters, ← (next_cornerBase hc h).2 hs']
    exact map_walk_next _ _ hl
  · rw [if_pos (hs.2 hp)] at hl
    refine (congrArg (fun d => (walk (cellSphere P σ).mirror ((cellSphere P σ).rot d)).map _)
      (cornerBase_congr hc last_mem_verts h)).trans hl

end PreAbstractSimplicialComplex
