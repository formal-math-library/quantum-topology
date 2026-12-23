import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.FlagTheory

/-!
# An index that merges with a strand

Let an index be a strand of colour one at a vertex of a web and at its two edges. It merges with
another strand, which is the same at the vertex and at the right edge. Then the group of the right
edge acts freely on this block of the vertex. So the quotient stack does not change, if the index
merges only at the vertex and at the right edge.

## Main definitions

* `WebsterWilliamson.Web.Hom.IsMerge`: maps of webs that merge an index with a strand.

## Main results

* `WebsterWilliamson.Web.Hom.isEquivalence_map_of_split`: the index merges at the vertex and at the
  right edge.
* `WebsterWilliamson.Web.Hom.IsMerge.isEquivalence_toSplitOff`: the same for a map that merges the
  index also at the left edge.
-/

open CategoryTheory Matrix

noncomputable section

namespace WebsterWilliamson

variable {N : ℕ}

namespace blockSubgroup

variable {b : Fin N → Fin N} {A : Type*} [CommRing A]

/-- The matrix with one block of a given block diagonal matrix, and the identity elsewhere. -/
def single (q : Fin N) : blockSubgroup b A →* GL (Fin N) A :=
  MonoidHom.toHomUnits
    { toFun g := (of fun i j ↦ if b i = b q then g.1.1 i j else (1 : Matrix _ _ A) i j :
        Matrix (Fin N) (Fin N) A)
      map_one' := by ext; simp
      map_mul' g h := by
        ext i j
        rw [of_apply, mul_apply]
        by_cases hi : b i = b q
        · rw [if_pos hi]
          refine (mul_apply ..).trans (Finset.sum_congr rfl fun l _ ↦ ?_)
          rw [of_apply, of_apply, if_pos hi]
          by_cases hl : b i = b l
          · rw [if_pos (hl.symm.trans hi)]
          · rw [g.2 i l hl, zero_mul, zero_mul]
        · rw [if_neg hi, Finset.sum_eq_single i, of_apply, of_apply, if_neg hi, if_neg hi,
            one_apply_eq, one_mul]
          · intro l _ hl
            rw [of_apply, if_neg hi, one_apply_ne hl.symm, zero_mul]
          · exact fun h ↦ (h (Finset.mem_univ i)).elim }

theorem single_apply (q : Fin N) (g : blockSubgroup b A) (i j : Fin N) :
    (single q g).1 i j = if b i = b q then g.1.1 i j else (1 : Matrix _ _ A) i j := rfl

/-- A block of a block diagonal matrix can be replaced by the identity. -/
theorem mul_single_inv_mem (q : Fin N) (g : blockSubgroup b A) :
    g.1 * (single q g)⁻¹ ∈ blockSubgroup (splitBlocks b q) A := by
  intro i j hij
  rw [Ne, splitBlocks_eq_iff, not_or] at hij
  rw [← map_inv]
  refine (mul_apply ..).trans ?_
  by_cases hi : b i = b q
  · refine .trans (Finset.sum_congr rfl fun l _ ↦ ?_) ((mul_apply ..).symm.trans
      (congr(($(mul_inv_cancel g)).1.1 i j).trans (one_apply_ne hij.1)))
    by_cases hl : b i = b l
    · rw [single_apply, if_pos (hl.symm.trans hi)]
    · rw [g.2 i l hl, zero_mul, zero_mul]
  · refine .trans (Finset.sum_congr rfl fun l _ ↦ ?_) ((mul_apply ..).symm.trans
      (congr($(mul_one g.1.1) i j).trans (g.2 i j fun h ↦ hij.2 ⟨?_, ?_, h⟩)))
    · by_cases hl : b i = b l
      · rw [single_apply, if_neg (hl ▸ hi)]
      · rw [g.2 i l hl, zero_mul, zero_mul]
    · rintro rfl
      exact hi rfl
    · rintro rfl
      exact hi h

/-- A family of matrices, indexed by the vertices or edges of another graph. -/
theorem exists_forall_eq {κ κ' : Type*} {f : κ → κ'} (hf : Function.Bijective f)
    {b : κ' → Fin N → Fin N} (g : κ → GL (Fin N) A) (h : ∀ a, g a ∈ blockSubgroup (b (f a)) A) :
    ∃ g' : ∀ a, blockSubgroup (b a) A, ∀ a, (g' (f a)).1 = g a := by
  let e := Equiv.ofBijective f hf
  refine ⟨fun a ↦ ⟨g (e.symm a), ?_⟩, fun a ↦ congrArg g (e.symm_apply_apply a)⟩
  have := h (e.symm a)
  rwa [show f (e.symm a) = a from e.apply_symm_apply a] at this

end blockSubgroup

namespace Web.Hom

variable {V D : Web N} {g : V.Hom D} {a : D.Vertex} {q : Fin N} {k : Type} [CommRing k]

/-- An index merges with a strand at a vertex and at its right edge. If the strand is the same
there, the quotient stack does not change. -/
theorem isEquivalence_map_of_split (hv : Function.Bijective g.vertex)
    (he : Function.Bijective g.edge) (h₀ : D.left a ≠ D.right a)
    (h₁ : ∀ b ≠ a, ∀ i j, D.vertex b i = D.vertex b j →
      V.vertex (g.vertex b) i = V.vertex (g.vertex b) j)
    (h₂ : ∀ x ≠ D.right a, ∀ i j, D.edge x i = D.edge x j →
      V.edge (g.edge x) i = V.edge (g.edge x) j)
    (h₃ : ∀ i j, i = j ∨ i ≠ q ∧ j ≠ q ∧ D.vertex a i = D.vertex a j →
      V.vertex (g.vertex a) i = V.vertex (g.vertex a) j)
    (h₄ : ∀ i j, V.vertex (g.vertex a) i = V.vertex (g.vertex a) j →
      D.edge (D.right a) i = D.edge (D.right a) j →
        V.edge (g.edge (D.right a)) i = V.edge (g.edge (D.right a)) j)
    (h₅ : ∀ i, D.vertex a i = D.vertex a q → D.edge (D.right a) i = D.edge (D.right a) q) :
    (g.map k).IsEquivalence := by
  intro A _ _
  have hrange (y : (D.stack k).Points A)
      (hy : (D.points A y a).1 ∈ blockSubgroup (V.vertex (g.vertex a)) A) :
      ∃ x, (g.map k).onPoints x = y := by
    obtain ⟨x, hx⟩ := blockSubgroup.exists_forall_eq hv (b := V.vertex)
      (fun b ↦ (D.points A y b).1) fun b ↦ by
        obtain rfl | hb := eq_or_ne b a
        · exact hy
        · exact fun i j hij ↦ (D.points A y b).2 i j fun h ↦ hij (h₁ b hb i j h)
    exact ⟨(V.points A).symm x, (D.points A).injective (funext fun b ↦ Subtype.ext (hx b))⟩
  have hinj : Function.Injective ((g.map k).onPoints (A := A)) := fun x y h ↦
    (V.points A).injective (funext fun b ↦ by
      obtain ⟨b, rfl⟩ := hv.2 b
      exact Subtype.ext congr(($h b).1))
  have hinj' : Function.Injective ((g.map k).onGroup A) := fun x y h ↦
    (V.group A).injective (funext fun b ↦ by
      obtain ⟨b, rfl⟩ := he.2 b
      exact Subtype.ext congr(($h b).1))
  refine ⟨fun x y t hxy ↦ ?_, fun y ↦ ?_⟩
  · suffices h : ∃ u, (g.map k).onGroup A u = t by
      obtain ⟨u, rfl⟩ := h
      exact ⟨u, ⟨hinj (((g.map k).onPoints_smul u x).trans hxy), rfl⟩, fun v hv ↦ hinj' hv.2⟩
    let t' (e : D.Edge) : GL (Fin N) A := (D.group A t e).1
    have hl : t' (D.left a) ∈ blockSubgroup (V.vertex (g.vertex a)) A := fun i j hij ↦
      (D.group A t _).2 i j fun h ↦ hij (V.vertex_eq_of_left _ _ _
        ((g.left_vertex a).symm ▸ h₂ _ h₀ i j h))
    have hr : t' (D.right a) ∈ blockSubgroup (V.vertex (g.vertex a)) A := by
      have h : t' (D.left a) * (V.points A x (g.vertex a)).1 * (t' (D.right a))⁻¹ =
        (V.points A y (g.vertex a)).1 := congr(($hxy a).1)
      rw [mul_inv_eq_iff_eq_mul, ← inv_mul_eq_iff_eq_mul] at h
      exact h ▸ mul_mem (inv_mem (V.points A y _).2) (mul_mem hl (V.points A x _).2)
    obtain ⟨u, hu⟩ := blockSubgroup.exists_forall_eq he (b := V.edge) t' fun e ↦ by
      obtain rfl | he := eq_or_ne e (D.right a)
      · intro i j hij
        by_cases h : V.vertex (g.vertex a) i = V.vertex (g.vertex a) j
        · exact (D.group A t _).2 i j fun h' ↦ hij (h₄ i j h h')
        · exact hr i j h
      · exact fun i j hij ↦ (D.group A t e).2 i j fun h ↦ hij (h₂ e he i j h)
    exact ⟨(V.group A).symm u, (D.group A).injective (funext fun e ↦ Subtype.ext (hu e))⟩
  · classical
    let b : blockSubgroup (D.edge (D.right a)) A :=
      ⟨blockSubgroup.single q (D.points A y a), fun i j hij ↦ by
        rw [blockSubgroup.single_apply]
        split_ifs with hi
        · exact (D.points A y a).2 i j fun h ↦ hij ((h₅ i hi).trans (h₅ j (h ▸ hi)).symm)
        · exact one_apply_ne fun h ↦ hij (congrArg _ h)⟩
    let M (e : D.Edge) : Type := blockSubgroup (D.edge e) A
    let u : D.EdgeMatrices A := Pi.mulSingle (M := M) (D.right a) b
    have hl' : u (D.left a) = 1 := Pi.mulSingle_eq_of_ne (M := M) h₀ b
    have hr' : u (D.right a) = b := Pi.mulSingle_eq_same (M := M) (D.right a) b
    have hl : D.leftMatrix A a u = 1 := Subtype.ext congr(($hl').1)
    have hr : (D.rightMatrix A a u).1 = blockSubgroup.single q (D.points A y a) := congr(($hr').1)
    obtain ⟨x, hx⟩ := hrange ((D.group A).symm u • y) (by
      intro i j hij
      rw [D.points_smul, MulEquiv.apply_symm_apply, hl, one_mul, Subgroup.coe_mul, Subgroup.coe_inv,
        hr]
      exact blockSubgroup.mul_single_inv_mem q _ i j fun h ↦
        hij (h₃ i j ((splitBlocks_eq_iff _ _).1 h)))
    exact ⟨x, ((D.group A).symm u)⁻¹, by rw [hx, inv_smul_smul]⟩

end Web.Hom

variable {V W : Web N}

/-- A map of webs merges the index `q` with one strand at the vertex `a` and at its two edges. In
the source it is a strand of colour one, and the webs agree otherwise. -/
structure Web.Hom.IsMerge (g : V.Hom W) (a : W.Vertex) (q : Fin N) : Prop where
  bijective_vertex : Function.Bijective g.vertex
  bijective_edge : Function.Bijective g.edge
  left_ne_right : W.left a ≠ W.right a
  vertex_eq {b : W.Vertex} (hb : b ≠ a) (i j : Fin N) :
    W.vertex b i = W.vertex b j → V.vertex (g.vertex b) i = V.vertex (g.vertex b) j
  edge_eq {x : W.Edge} (hl : x ≠ W.left a) (hr : x ≠ W.right a) (i j : Fin N) :
    W.edge x i = W.edge x j → V.edge (g.edge x) i = V.edge (g.edge x) j
  vertex_eq_iff (i j : Fin N) : V.vertex (g.vertex a) i = V.vertex (g.vertex a) j ↔
    i = j ∨ i ≠ q ∧ j ≠ q ∧ W.vertex a i = W.vertex a j
  edge_eq_iff {x : W.Edge} (hx : x = W.left a ∨ x = W.right a) (i j : Fin N) :
    V.edge (g.edge x) i = V.edge (g.edge x) j ↔ i = j ∨ i ≠ q ∧ j ≠ q ∧ W.edge x i = W.edge x j
  edge_right_eq (i : Fin N) : W.vertex a i = W.vertex a q →
    W.edge (W.right a) i = W.edge (W.right a) q

namespace Web.Hom.IsMerge

variable {g : V.Hom W} {a : W.Vertex} {q : Fin N} (h : g.IsMerge a q) {k : Type} [CommRing k]

include h

/-- The map to the web in which the index is split off the left edge. -/
def toSplitOff : V.Hom (W.splitOff (W.left a) q) where
  vertex := g.vertex
  edge := g.edge
  left_vertex := g.left_vertex
  right_vertex := g.right_vertex
  vertex_eq := g.vertex_eq
  edge_eq x i j hij := by
    obtain rfl | hx := eq_or_ne x (W.left a)
    · exact (W.splitEdge_self_eq_iff _ q).2 ((h.edge_eq_iff (.inl rfl) i j).1 hij)
    · change W.splitEdge _ q x i = W.splitEdge _ q x j
      rw [W.splitEdge_of_ne _ q hx]
      exact g.edge_eq x i j hij

theorem isEquivalence_toSplitOff : (h.toSplitOff.map k).IsEquivalence :=
  have hr : W.splitEdge (W.left a) q (W.right a) = W.edge (W.right a) :=
    W.splitEdge_of_ne _ q h.left_ne_right.symm
  h.toSplitOff.isEquivalence_map_of_split h.bijective_vertex h.bijective_edge h.left_ne_right
    (fun _ hb ↦ h.vertex_eq hb)
    (fun x hx i j hij ↦ by
      change W.splitEdge _ q x i = W.splitEdge _ q x j at hij
      obtain rfl | hl := eq_or_ne x (W.left a)
      · exact (h.edge_eq_iff (.inl rfl) i j).2 ((W.splitEdge_self_eq_iff _ q).1 hij)
      · rw [W.splitEdge_of_ne _ q hl] at hij
        exact h.edge_eq hl hx i j hij)
    (fun i j ↦ (h.vertex_eq_iff i j).2)
    (fun i j hij hij' ↦ (h.edge_eq_iff (.inr rfl) i j).2 (((h.vertex_eq_iff i j).1 hij).imp_right
      fun h' ↦ ⟨h'.1, h'.2.1, (congrFun hr i).symm.trans (hij'.trans (congrFun hr j))⟩))
    fun i hi ↦ (congrFun hr i).trans ((h.edge_right_eq i hi).trans (congrFun hr q).symm)

theorem fromSplitOff_comp_toSplitOff : (W.fromSplitOff (W.left a) q).comp h.toSplitOff = g := rfl

theorem isSmooth : (g.map k).IsSmooth := by
  rw [← h.fromSplitOff_comp_toSplitOff, ← map_comp]
  exact (W.isSplit_fromSplitOff _ q).isSmooth.comp h.isEquivalence_toSplitOff.isSmooth

/-- The character of the index on the left edge. -/
def character : QuotientStack.Character (V.stack k) :=
  V.strandCharacter k (g.edge (W.left a)) q fun i hi ↦
    ((h.edge_eq_iff (.inl rfl) i q).1 hi).resolve_right fun h' ↦ h'.2.1 rfl

end Web.Hom.IsMerge

end WebsterWilliamson
