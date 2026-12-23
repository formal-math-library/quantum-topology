/-
First sides of the triangles of a triangulated cobordism.
-/
import Canon.Lemmas.TuraevViro.Simplicial.EndFaces
import Canon.Lemmas.TuraevViro.Simplicial.Letters

/-!
# First sides on a triangulated cobordism

In a triangulated surface a positive triangle is read from its first vertex and a negative one from
its last vertex.  The triangles of a cobordism between two such surfaces are read in the same way,
and those inside from their last vertices.

## Main definitions

* `TuraevViro.RelativeComplex.IsPositive`: the positive triangles of the two surfaces.
* `TuraevViro.RelativeComplex.corner`: the vertex from which a triangle is read.

## Main results

* `TuraevViro.RelativeComplex.isSplit_source_iff`, `TuraevViro.RelativeComplex.isSplit_target_iff`:
  the word of a triangle of one of the two surfaces, by its sign.
-/

open PreAbstractSimplicialComplex

namespace TuraevViro.RelativeComplex

variable {n n' m : ℕ} {ι : Type} {K : PreAbstractSimplicialComplex (Fin n)}
  {P : Set (Fin 3 → Fin n)} {v : ι → Fin n} {K' : PreAbstractSimplicialComplex (Fin n')}
  {P' : Set (Fin 3 → Fin n')} {v' : ι → Fin n'} {S : DiscClosure K P v} {S' : DiscClosure K' P' v'}
  {L : PreAbstractSimplicialComplex (Fin m)} {Q : Set (Fin 4 → Fin m)}
  (W : RelativeComplex S S' L Q)

/-- The triangles of the two surfaces whose vertices are in a positive order. -/
def IsPositive (_W : RelativeComplex S S' L Q) : K.OrdTriangle ⊕ K'.OrdTriangle → Prop :=
  Sum.elim (fun t => ![t.1.1, t.1.2.1, t.1.2.2] ∈ P) fun t => ![t.1.1, t.1.2.1, t.1.2.2] ∈ P'

open Classical in
/-- The vertex from which a triangle is read: the first one for a positive triangle of one of the
two surfaces, and else the last one. -/
noncomputable def corner (t : L.OrdTriangle) : Fin m :=
  if ∃ u, W.endTriangle u = t ∧ W.IsPositive u then t.1.1 else t.1.2.2

/-- A triangle is read from one of its vertices. -/
theorem corner_mem (t : L.OrdTriangle) : W.corner t ∈ t.verts := by
  rw [corner]
  split_ifs
  exacts [Finset.mem_insert_self _ _, last_mem_verts t]

/-- The positive triangles of the two surfaces are read from their first vertices. -/
theorem corner_endTriangle {u : K.OrdTriangle ⊕ K'.OrdTriangle} (h : W.IsPositive u) :
    W.corner (W.endTriangle u) = (W.endTriangle u).1.1 :=
  if_pos ⟨u, rfl, h⟩

/-- The negative triangles of the two surfaces are read from their last vertices. -/
theorem corner_endTriangle_of_not {u : K.OrdTriangle ⊕ K'.OrdTriangle} (h : ¬ W.IsPositive u) :
    W.corner (W.endTriangle u) = (W.endTriangle u).1.2.2 :=
  if_neg fun ⟨_, hu, hp⟩ => h (W.injective_endTriangle hu ▸ hp)

/-- The triangles inside are read from their last vertices. -/
theorem corner_of_notMem {t : L.OrdTriangle} (h : t ∉ Set.range W.endTriangle) :
    W.corner t = t.1.2.2 :=
  if_neg fun ⟨u, hu, _⟩ => h ⟨u, hu⟩

/-- A triangle of a surface and the fourth vertex of a tetrahedron at it. -/
private theorem vertices_of_eq (hQ : L.IsOrientation Q) {p : ℕ}
    {A : PreAbstractSimplicialComplex (Fin p)} {f : Fin p → Fin m} (hf : StrictMono f)
    (hA : ∀ s ∈ A.faces, s.image f ∈ L.faces) {t : A.OrdTriangle} {σ : L.OrdTetrahedron} {i : Fin 4}
    (h : σ.triangle i = mapTriangle f hf hA t) :
    StrictMono ![t.1.1, t.1.2.1, t.1.2.2] ∧
      Finset.univ.image ![t.1.1, t.1.2.1, t.1.2.2] ∈ A.faces ∧
      σ.toFun i ∉ Set.range (f ∘ ![t.1.1, t.1.2.1, t.1.2.2]) ∧
      Finset.univ.image ![f t.1.1, f t.1.2.1, f t.1.2.2, σ.toFun i] ∈ L.faces ∧
      (![f t.1.1, f t.1.2.1, f t.1.2.2, σ.toFun i] ∈ Q ↔ ¬ IsSplit Q σ i) := by
  have hv : Finset.univ.image ![t.1.1, t.1.2.1, t.1.2.2] = t.verts := by
    simp [Finset.ext_iff, OrdTriangle.verts, Fin.exists_fin_succ, eq_comm]
  obtain ⟨hi, hσ⟩ := σ.toFun_notMem_triangle i
  have hc : coneTuple (σ.toFun i) (σ.triangle i) ∘ cycle4.symm =
      ![f t.1.1, f t.1.2.1, f t.1.2.2, σ.toFun i] := by
    rw [h]
    funext j
    fin_cases j <;> rfl
  have himg : Finset.univ.image (coneTuple (σ.toFun i) (σ.triangle i)) ∈ L.faces := by
    rw [image_coneTuple, hσ]
    exact σ.verts_mem
  refine ⟨?_, hv ▸ t.verts_mem, fun hr => ?_, ?_, ?_⟩
  · refine Fin.strictMono_iff_lt_succ.2 fun j => ?_
    fin_cases j
    exacts [t.2.1, t.2.2.1]
  · obtain ⟨j, hj⟩ := hr
    rw [h, verts_mapTriangle] at hi
    exact hi (hj ▸ Finset.mem_image_of_mem f (hv ▸ Finset.mem_image_of_mem _ (Finset.mem_univ j)))
  · rwa [← hc, ← Finset.image_image, Finset.image_univ_equiv]
  · rw [← hc, hQ.2.1 _ (coneTuple_injective hi) himg, isSplit_iff hQ, Equiv.Perm.sign_symm,
      sign_cycle4]
    simp [show ¬ ((-1 : ℤˣ) = 1) by decide]

/-- The word of a triangle of the first surface. -/
theorem isSplit_source_iff {σ : L.OrdTetrahedron} {i : Fin 4} {t : K.OrdTriangle}
    (h : σ.triangle i = W.endTriangle (.inl t)) : IsSplit Q σ i ↔ ¬ W.IsPositive (.inl t) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ :=
    vertices_of_eq W.isOrientation W.source_strictMono W.image_source_mem h
  exact (not_iff_comm.1 (h5.symm.trans (W.source_orientation _ _ h1 h2 h3 h4))).symm

/-- The word of a triangle of the second surface. -/
theorem isSplit_target_iff {σ : L.OrdTetrahedron} {i : Fin 4} {t : K'.OrdTriangle}
    (h : σ.triangle i = W.endTriangle (.inr t)) : IsSplit Q σ i ↔ W.IsPositive (.inr t) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ :=
    vertices_of_eq W.isOrientation W.target_strictMono W.image_target_mem h
  exact not_iff_not.1 (h5.symm.trans (W.target_orientation _ _ h1 h2 h3 h4))

end TuraevViro.RelativeComplex
