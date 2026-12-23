/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.SimplicialComplex.ConeCompletion
import Canon.Lemmas.StateSum.Graded.GhostCone
import Canon.Lemmas.StateSum.Graded.OpenGauge

/-!
# Change of the dual pairs in a positional sum

The positional sum of a label model on an oriented manifold with boundary, computed in other dual
pairs of families, is the sum in the given ones in which the weights at the triangles of the
boundary are replaced by the coordinates of the same vectors and covectors.

## Main results

* `StateSum.positionalSum_eq_sum_mul_of_prod`: a positional sum is linear in the products of the
  weights of the triangles.
* `StateSum.LabelModel.positionalSum_changeBases`: the change of the dual pairs.
-/

open PreAbstractSimplicialComplex TensorNetwork

universe u v w x

namespace StateSum

variable {k : Type u} [Field k] {J : Type v} {I₀ : Type w}

/-- **A positional sum is linear in the products of the weights of the triangles.** -/
theorem positionalSum_eq_sum_mul_of_prod {V κ : Type*} [LT V] [DecidableEq V] [Fintype κ]
    {gp gn : TetWeights k J I₀} {Q : Set V} {de : V → V → J → k}
    {K : PreAbstractSimplicialComplex V} [K.IsOrdered] {P : Set (Fin 4 → V)}
    {wt : V → V → V → I₀ → k} (a : κ → k) (wt' : κ → V → V → V → I₀ → k)
    (h : ∀ s : K.OrdTriangle → I₀, ∏ᶠ t : K.OrdTriangle, wt t.1.1 t.1.2.1 t.1.2.2 (s t) =
      ∑ c, a c * ∏ᶠ t : K.OrdTriangle, wt' c t.1.1 t.1.2.1 t.1.2.2 (s t))
    (hfin : ∀ c, (Function.support (positionalTerm gp gn Q de (wt' c) K P)).Finite) :
    positionalSum gp gn Q de wt K P = ∑ c, a c * positionalSum gp gn Q de (wt' c) K P := by
  have hterm : ∀ p, positionalTerm gp gn Q de wt K P p =
      ∑ c, a c * positionalTerm gp gn Q de (wt' c) K P p := fun p => by
    simp only [positionalTerm, h, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun c _ => by ring
  rw [positionalSum_eq_finsum, finsum_congr hterm, finsum_sum_comm]
  · exact Finset.sum_congr rfl fun c _ => by
      rw [← mul_finsum, positionalSum_eq_finsum (hfin c)]
  · exact fun c _ => (hfin c).subset fun p hp => right_ne_zero_of_mul hp
  · refine (Set.finite_iUnion hfin).subset fun p hp => ?_
    rw [Function.mem_support, hterm] at hp
    obtain ⟨c, -, hc⟩ := Finset.exists_ne_zero_of_sum_ne_zero hp
    exact Set.mem_iUnion.2 ⟨c, right_ne_zero_of_mul hc⟩

variable {V : Type*} [LinearOrder V] {K L : PreAbstractSimplicialComplex V} {P : Set (Fin 4 → V)}

/-- **Change of the dual pairs in a positional sum.**  On an oriented manifold with boundary the sum
in the dual pairs `c`, `c'` with the weights `wt'` is that in the given ones with the weights `wt`,
if at a triangle of the boundary `wt'` consists of the pairings of `c'`, resp. of `c`, with the
vector, resp. the covector, with coordinates `wt`. -/
theorem LabelModel.positionalSum_changeBases [Fintype I₀] (M : LabelModel.{u, v, w, x} k J I₀)
    (h : IsManifoldPair K L) (hP : K.IsOrientation P) {c : ∀ p q r, I₀ → M.X p q r}
    {c' : ∀ p q r, I₀ → M.Y p q r}
    (hc : ∀ p q r, IsDualPair (M.pairing p q r) (c p q r) (c' p q r))
    {de : V → V → J → k} {wt wt' : V → V → V → I₀ → k}
    (h1 : ∀ t : K.OrdTriangle, t.verts ∉ L.faces →
      wt t.1.1 t.1.2.1 t.1.2.2 = 1 ∧ wt' t.1.1 t.1.2.1 t.1.2.2 = 1)
    (hL : ∀ ℓ : K.OrdEdge → J, (∀ e : K.OrdEdge, de e.1.1 e.1.2 (ℓ e) ≠ 0) →
      ∀ t : K.OrdTriangle, t.verts ∈ L.faces → ∀ a, a ∉ t.verts → insert a t.verts ∈ K.faces →
        (coneTuple a t ∉ P → ∀ j, wt' t.1.1 t.1.2.1 t.1.2.2 j = M.pairing _ _ _
          (∑ i, wt t.1.1 t.1.2.1 t.1.2.2 i • M.B (ℓ t.edge0) (ℓ t.edge1) (ℓ t.edge2) i)
          (c' _ _ _ j)) ∧
        (coneTuple a t ∈ P → ∀ j, wt' t.1.1 t.1.2.1 t.1.2.2 j = M.pairing _ _ _ (c _ _ _ j)
          (∑ i, wt t.1.1 t.1.2.1 t.1.2.2 i • M.B' (ℓ t.edge0) (ℓ t.edge1) (ℓ t.edge2) i))) :
    positionalSum ({ M with B := c, B' := c', isDualPair := hc } : LabelModel k J I₀).gp
        ({ M with B := c, B' := c', isDualPair := hc } : LabelModel k J I₀).gn ∅ de wt' K P =
      positionalSum M.gp M.gn ∅ de wt K P := by
  classical
  let f : V → WithTop V := WithTop.some
  have hinj : Function.Injective f := WithTop.coe_injective
  have hg : ({⊤} : Finset (WithTop V)) ∉ (K.map f).faces := fun hs => by
    obtain ⟨s, -, hs⟩ := mem_faces_map.1 hs
    obtain ⟨a, -, ha⟩ := Finset.mem_image.1 (hs ▸ Finset.mem_singleton_self ⊤)
    exact WithTop.coe_ne_top ha
  let K' := (K.map f).coneCompletion (L.map f) ⊤
  let P' := coneOrientation (K.map f) (L.map f) ⊤ ((f ∘ ·) '' P)
  have hpair := h.map hinj
  have hK' : K'.IsSingularManifold := hpair.isSingularManifold_coneCompletion hg
  have hPf := hP.map_of_injOn (f := f) hinj.injOn
  have hP' : K'.IsOrientation P' := hpair.isOrientation_coneOrientation hg hPf
  -- the complex is the deletion of the apex
  have hf : IsOrdEmbedding f K (K'.deletion ⊤) :=
    ⟨hinj, fun x y h _ => WithTop.coe_lt_coe.2 h, fun s hs => ⟨Or.inl ⟨s, hs, rfl⟩, by simp [f]⟩⟩
  have hsurj : ∀ t ∈ (K'.deletion ⊤).faces, ∃ s ∈ K.faces, s.image f = t := fun t ht =>
    mem_faces_map.1 ((mem_coneCompletion_of_notMem hpair.le ht.2).1 ht.1)
  have hor : ∀ σ : K.OrdTetrahedron, f ∘ σ.toFun ∈ deleteOrderings P' ⊤ ↔ σ.toFun ∈ P := by
    intro σ
    have hn : ∀ i, (f ∘ σ.toFun) i ≠ ⊤ := fun i => WithTop.coe_ne_top
    rw [← hinj.comp_left.mem_set_image (s := P), deleteOrderings, Set.mem_ofPred_eq,
      and_iff_left hn]
    exact IsManifoldPair.mem_coneOrientation_of_notMem (by simpa using hn)
  let de' : WithTop V → WithTop V → J → k := fun x y =>
    Function.extend (Prod.map f f) (fun p => de p.1 p.2) 0 (x, y)
  have hde : ∀ x y, de' (f x) (f y) = de x y := fun x y =>
    (hinj.prodMap hinj).extend_apply (fun p => de p.1 p.2) 0 (x, y)
  let ext : (V → V → V → I₀ → k) → WithTop V → WithTop V → WithTop V → I₀ → k := fun w x y z =>
    Function.extend (Prod.map f (Prod.map f f)) (fun p => w p.1 p.2.1 p.2.2) 0 (x, y, z)
  have hext : ∀ w x y z, ext w (f x) (f y) (f z) = w x y z := fun w x y z =>
    (hinj.prodMap (hinj.prodMap hinj)).extend_apply (fun p => w p.1 p.2.1 p.2.2) 0 (x, y, z)
  -- the triangles at the apex are those of the boundary
  have hv : ∀ t : K.OrdTriangle, (t.push hf).verts = t.verts.image f := fun t => by
    simp [OrdTriangle.verts, OrdTriangle.push]
  have hcone : ∀ t : K.OrdTriangle,
      insert ⊤ (t.push hf).verts ∈ K'.faces ↔ t.verts ∈ L.faces := fun t => by
    rw [hv]
    exact (insert_mem_coneCompletion hg (by simp [f])
      ((K.isRelLowerSet_faces t.verts_mem).1.image f)).trans (image_mem_faces_map hinj)
  have hside : ∀ t : K.OrdTriangle, t.verts ∈ L.faces → ∃ a, a ∉ t.verts ∧
      insert a t.verts ∈ K.faces ∧ (coneTuple ⊤ (t.push hf) ∈ P' ↔ coneTuple a t ∉ P) := by
    intro t ht
    obtain ⟨b, hb, hbK, -, hiff⟩ := hpair.exists_mem_coneOrientation_iff hg hPf
      (coneTuple_injective (w := ⊤) (t := t.push hf) (by rw [hv]; simp [f]))
      (by rw [image_coneTuple]; exact (hcone t).2 ht) (i := 0) rfl
    obtain ⟨s, -, hse⟩ := mem_faces_map.1 hbK
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1
      (hse ▸ Finset.mem_image.2 ⟨0, Finset.mem_univ _, Function.update_self _ _ _⟩ : b ∈ s.image f)
    have hup : Function.update (coneTuple ⊤ (t.push hf)) 0 (f a) = f ∘ coneTuple a t :=
      funext fun i => by fin_cases i <;> rfl
    rw [hup] at hb hbK hiff
    rw [← Finset.image_image, image_mem_faces_map hinj, image_coneTuple] at hbK
    refine ⟨a, fun ha => ?_, hbK, hiff.trans (not_congr hinj.comp_left.mem_set_image)⟩
    have hcard := Finset.card_image_of_injective Finset.univ hb.of_comp
    rw [image_coneTuple, Finset.insert_eq_of_mem ha, t.card_verts] at hcard
    simp at hcard
  rw [← positionalSum_eq_of_forall_exists_image hf hsurj (de' := de') (wt' := ext wt') hor
      (fun e => hde _ _) fun t => hext _ _ _ _,
    ← positionalSum_eq_of_forall_exists_image hf hsurj (de' := de') (wt' := ext wt) hor
      (fun e => hde _ _) fun t => hext _ _ _ _]
  have := finite_ordEdge (finite_faces_deletion (q := ⊤) hK'.1)
  refine finsum_congr fun ℓ => ?_
  by_cases hℓ : ∀ e : (K'.deletion ⊤).OrdEdge, de' e.1.1 e.1.2 (ℓ e) ≠ 0
  · refine congrArg (· * _) ?_
    simp only [Set.mem_empty_iff_false, exists_false, if_false]
    rw [← M.finsum_deletion_eq hK' hP' ℓ (fun t => c _ _ _) (fun t => c' _ _ _) (fun t => hc _ _ _)
      (fun t => ext wt t.1.1 t.1.2.1 t.1.2.2) (fun t => ext wt' t.1.1 t.1.2.1 t.1.2.2) ?_ ?_ ?_]
    · refine finsum_congr fun s => congrArg (· * _) (finprod_congr fun σ => ?_)
      exact LabelModel.tetScalar_eq_tetWeight _ _ _ _ _
    all_goals
      intro t
      obtain ⟨s, hs, hst⟩ := hsurj _ t.verts_mem
      obtain ⟨t, rfl⟩ := hf.exists_push_triangle t hs hst
    · intro ht j
      have htL := (hcone t).1 (by rw [← image_coneTuple]; exact (hP'.1 _ ht).2)
      obtain ⟨a, ha, haK, hiff⟩ := hside t htL
      have := ((hL (ℓ ∘ OrdEdge.push hf) (fun e => by
        rw [← hde]
        exact hℓ (e.push hf)) t htL a ha haK).1 (hiff.1 ht)) j
      rw [← hext wt', ← hext wt] at this
      exact this
    · intro htL ht j
      obtain ⟨a, ha, haK, hiff⟩ := hside t ((hcone t).1 htL)
      have := ((hL (ℓ ∘ OrdEdge.push hf) (fun e => by
        rw [← hde]
        exact hℓ (e.push hf)) t ((hcone t).1 htL) a ha haK).2 (not_not.1 (mt hiff.2 ht))) j
      rw [← hext wt', ← hext wt] at this
      exact this
    · intro htL
      have := h1 t (mt (hcone t).2 htL)
      rw [← hext wt, ← hext wt'] at this
      exact ⟨congrFun this.1, congrFun this.2⟩
  · push Not at hℓ
    obtain ⟨e, he⟩ := hℓ
    rw [finprod_eq_zero _ e he (Set.toFinite _), mul_zero, mul_zero]

end StateSum
