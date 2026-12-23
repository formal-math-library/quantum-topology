import Canon.Lemmas.StringNet.EdgeAdd
import Canon.Lemmas.StringNet.PointedSkelBlock
import Canon.Lemmas.StringNet.PointedSkelLoop

/-!
# Erasing an edge in the pointed category of a group

In the pointed category `TensorCat.PointedSkel k A` of a group `A` every morphism is a scalar.
When an edge between two faces of a cell decomposition is erased, the two vertices of a coloured
graph in these faces are contracted along the strand across the edge; the scalar of the new
vertex is the product of the scalars of the two vertices and of the scalar of the pairing of the
two legs of the strand. This file computes these scalars and the coefficients of the class of
the graph with the edge erased.

## Main results

* `StringNet.contractLeg_val`, `StringNet.legPairing_val`: the scalars of a mate and of the
  pairing of the two legs of a strand.
* `StringNet.prod_eraseEdgeVertex_val`: the product of the scalars of the vertices of the new
  graph.
* `StringNet.pointedCoeff_mk_eraseEdgeVertex`: the coefficients of the class of the graph with
  an edge erased.
-/

universe w u t

namespace StringNet

open CategoryTheory MonoidalCategory Autonomous TensorCat PivotalCategoryB

variable {k : Type w} [Field k] {A : Type u} [Group A]

section Scalars

/-- The scalar of the mate of a vertex under a pairing of its first leg: the product of the
scalars of the vertex and of the pairing. -/
theorem contractLeg_val {P B W : PointedSkel k A} (e : B ⊗ P ⟶ 𝟙_ (PointedSkel k A))
    (φ : 𝟙_ (PointedSkel k A) ⟶ P ⊗ W) : (contractLeg e φ).1 = φ.1 * e.1 := by
  simp [contractLeg]

/-- In the pointed category the comparison of the tensor product of a concatenation with the
tensor product of the two products has an inverse of scalar `1`. -/
theorem appIso_inv_val {L : Type t} (B : L → PointedSkel k A) (l l' : List L) :
    (appIso B l l').inv.1 = 1 := by
  have h := congrArg Subtype.val (appIso B l l').hom_inv_id
  rw [PointedSkel.comp_val, appIso_hom_val, one_mul] at h
  exact h

variable [PivotalCategoryB (PointedSkel k A)]

/-- The scalar of the pairing of a strand with the same strand in the other direction: `1` for
a strand in its own direction, the scalar of the pivotal isomorphism of the colour for a strand
against its direction. -/
theorem signedPairing_val (b : Bool) (Z : PointedSkel k A) :
    (signedPairing b Z).1 = if b = true then 1 else (pivotalIso Z).hom.1 := by
  cases b
  · exact pivotalEvaluation_val Z
  · rfl

variable {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F} (o : Orientation M)

/-- The scalar of the pairing of the two legs of the strand across the edge of a dart: `1` for
a positive dart, the scalar of the pivotal isomorphism of the colour for a negative dart. -/
theorem legPairing_val (X : E → PointedSkel k A) (d : D) :
    (legPairing o X d).1 = if o.1 d = true then 1 else (pivotalIso (X (M.edge d))).hom.1 := by
  rw [legPairing, PointedSkel.comp_val, PointedSkel.eqToHom_val, one_mul, signedPairing_val]

end Scalars

section Erase

variable [PivotalCategoryB (PointedSkel k A)]
  {D V E F D' V' E' F' : Type t} [Finite D] [Finite D']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D} {d : D}
  {o : Orientation M} {o' : Orientation M'} {base : F → D} {base' : F' → D'}

/-- The scalar of the vertex of the new graph in the face made of the two faces at the erased
edge: the product of the scalars of the two old vertices and of the pairing of the two legs of
the erased strand. -/
theorem eraseEdgeVertex_val_of_eq (h : M.IsEdgeErasure M' ι d) (ho : ∀ x, o'.1 x = o.1 (ι x))
    (hd : base (M.face d) = d) (hd' : base (M.face (M.flip d)) = M.flip d)
    (hbase : ∀ f, ι (base' f) = (M.rot⁻¹ * M.flip) d ∨
      base (M.face (ι (base' f))) = ι (base' f))
    (X : E → PointedSkel k A)
    (ψ : ∀ f, 𝟙_ (PointedSkel k A) ⟶ boundaryWord M o base X f) {f : F'}
    (hx : ι (base' f) = (M.rot⁻¹ * M.flip) d) :
    (eraseEdgeVertex h ho hd hd' hbase X ψ f).1 =
      (ψ (M.face d)).1 * (ψ (M.face (M.flip d))).1 * (legPairing o X d).1 := by
  rw [eraseEdgeVertex, dif_pos hx]
  simp only [PointedSkel.comp_val, PointedSkel.eqToHom_val, PointedSkel.whiskerRight_val,
    contractLeg_val, appIso_inv_val, mul_one]
  ring

/-- The scalar of the vertex of the new graph in a face that does not meet the erased edge:
the scalar of the old vertex in that face. -/
theorem eraseEdgeVertex_val_of_ne (h : M.IsEdgeErasure M' ι d) (ho : ∀ x, o'.1 x = o.1 (ι x))
    (hd : base (M.face d) = d) (hd' : base (M.face (M.flip d)) = M.flip d)
    (hbase : ∀ f, ι (base' f) = (M.rot⁻¹ * M.flip) d ∨
      base (M.face (ι (base' f))) = ι (base' f))
    (X : E → PointedSkel k A)
    (ψ : ∀ f, 𝟙_ (PointedSkel k A) ⟶ boundaryWord M o base X f) {f : F'}
    (hx : ι (base' f) ≠ (M.rot⁻¹ * M.flip) d) :
    (eraseEdgeVertex h ho hd hd' hbase X ψ f).1 = (ψ (M.face (ι (base' f)))).1 := by
  rw [eraseEdgeVertex, dif_neg hx, PointedSkel.comp_val, PointedSkel.eqToHom_val, mul_one]

/-- The face of the new map whose first side is the side after the erased dart is the face made
of the two faces at the erased edge, and conversely. -/
theorem base_eq_faceStep_iff (h : M.IsEdgeErasure M' ι d) (hd : base (M.face d) = d)
    (hd' : base (M.face (M.flip d)) = M.flip d)
    (hbase : ∀ f, ι (base' f) = (M.rot⁻¹ * M.flip) d ∨
      base (M.face (ι (base' f))) = ι (base' f))
    (hbase' : ∀ f, M'.face (base' f) = f) (f : F') :
    ι (base' f) = (M.rot⁻¹ * M.flip) d ↔ f = h.faceMap (M.face d) := by
  constructor
  · intro hx
    rw [← hbase' f, ← h.faceMap_face, hx]
    exact congrArg h.faceMap ((M.face_eq_iff _ _).2 (Equiv.Perm.SameCycle.symm ⟨1, by simp⟩))
  · intro hf
    by_contra hx
    have hy := (hbase f).resolve_left hx
    have h1 : h.faceMap (M.face (ι (base' f))) = h.faceMap (M.face d) := by
      rw [h.faceMap_face, hbase', hf]
    have h2 : M.face (ι (base' f)) = M.face d ∨ M.face (ι (base' f)) = M.face (M.flip d) := by
      rcases (h.faceMap_eq_iff _ _).1 h1 with h3 | ⟨h3, -⟩
      · exact Or.inl h3
      · exact h3
    rcases h2 with h2 | h2
    · rw [h2, hd] at hy
      exact h.ne_left _ hy.symm
    · rw [h2, hd'] at hy
      exact h.ne_right _ hy.symm

/-- The product of the scalars of the vertices of the new graph: the product of the scalars of
the vertices of the old graph and of the pairing of the two legs of the erased strand. -/
theorem prod_eraseEdgeVertex_val [Fintype F] [Fintype F'] (h : M.IsEdgeErasure M' ι d)
    (ho : ∀ x, o'.1 x = o.1 (ι x)) (hd : base (M.face d) = d)
    (hd' : base (M.face (M.flip d)) = M.flip d)
    (hbase : ∀ f, ι (base' f) = (M.rot⁻¹ * M.flip) d ∨
      base (M.face (ι (base' f))) = ι (base' f))
    (hbase' : ∀ f, M'.face (base' f) = f) (X : E → PointedSkel k A)
    (ψ : ∀ f, 𝟙_ (PointedSkel k A) ⟶ boundaryWord M o base X f) :
    ∏ f, (eraseEdgeVertex h ho hd hd' hbase X ψ f).1 =
      (∏ f, (ψ f).1) * (legPairing o X d).1 := by
  classical
  have hiff := base_eq_faceStep_iff h hd hd' hbase hbase'
  have key : ∀ f : F', (eraseEdgeVertex h ho hd hd' hbase X ψ f).1 =
      (∏ g with h.faceMap g = f, (ψ g).1) *
        if f = h.faceMap (M.face d) then (legPairing o X d).1 else 1 := by
    intro f
    by_cases hx : ι (base' f) = (M.rot⁻¹ * M.flip) d
    · have hf := (hiff f).1 hx
      have hfib : (Finset.univ.filter fun g => h.faceMap g = f) =
          {M.face d, M.face (M.flip d)} := by
        ext g
        rw [Finset.mem_filter_univ, Finset.mem_insert, Finset.mem_singleton, hf,
          h.faceMap_eq_iff]
        constructor
        · rintro (h1 | ⟨h1, -⟩)
          · exact Or.inl h1
          · exact h1
        · exact fun h1 => Or.inr ⟨h1, Or.inl rfl⟩
      rw [eraseEdgeVertex_val_of_eq h ho hd hd' hbase X ψ hx, hfib,
        Finset.prod_pair h.face_ne, if_pos hf]
    · have hf : f ≠ h.faceMap (M.face d) := fun hf => hx ((hiff f).2 hf)
      have hy := (hbase f).resolve_left hx
      have hfib : (Finset.univ.filter fun g => h.faceMap g = f) =
          {M.face (ι (base' f))} := by
        ext g
        rw [Finset.mem_filter_univ, Finset.mem_singleton]
        have h0 : h.faceMap (M.face (ι (base' f))) = f := by rw [h.faceMap_face, hbase']
        constructor
        · intro hg
          rcases (h.faceMap_eq_iff _ _).1 (hg.trans h0.symm) with h1 | ⟨h1, -⟩
          · exact h1
          · exfalso
            apply hf
            rw [← hg]
            rcases h1 with h1 | h1
            · rw [h1]
            · rw [h1]
              exact (h.faceMap_eq_iff _ _).2 (Or.inr ⟨Or.inr rfl, Or.inl rfl⟩)
        · rintro rfl
          exact h0
      rw [eraseEdgeVertex_val_of_ne h ho hd hd' hbase X ψ hx, hfib, Finset.prod_singleton,
        if_neg hf, mul_one]
  simp_rw [key]
  rw [Finset.prod_mul_distrib, Finset.prod_fiberwise Finset.univ h.faceMap fun g => (ψ g).1,
    Finset.prod_ite_eq' Finset.univ, if_pos (Finset.mem_univ _)]

/-- The coefficients, in the pointed category, of the class of the graph with an edge erased:
the labels of the remaining edges are kept, and the product of the scalars at the vertices is
multiplied by the scalar of the pairing of the two legs of the erased strand. -/
theorem pointedCoeff_mk_eraseEdgeVertex [Fintype F] [Fintype D'] [Fintype F']
    (h : M.IsEdgeErasure M' ι d) (ho : ∀ x, o'.1 x = o.1 (ι x)) (hd : base (M.face d) = d)
    (hd' : base (M.face (M.flip d)) = M.flip d)
    (hbase : ∀ f, ι (base' f) = (M.rot⁻¹ * M.flip) d ∨
      base (M.face (ι (base' f))) = ι (base' f))
    (hbase' : ∀ f, M'.face (base' f) = f) (X : E → PointedSkel k A)
    (ψ : ∀ f, 𝟙_ (PointedSkel k A) ⟶ boundaryWord M o base X f) :
    pointedCoeff k M' o' base' hbase'
        (mk k M' o' base' (fun e => X (h.edgeMap e)) (eraseEdgeVertex h ho hd hd' hbase X ψ)) =
      Finsupp.single (fun e => (X (h.edgeMap e)).as)
        ((∏ f, (ψ f).1) * (legPairing o X d).1) := by
  rw [pointedCoeff_mk, prod_eraseEdgeVertex_val h ho hd hd' hbase hbase' X ψ]

end Erase

end StringNet
