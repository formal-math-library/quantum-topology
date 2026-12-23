/-
Composites in the flow category of a diagram on the cube.
-/
import Canon.Lemmas.Burnside.ChainLength
import Canon.Lemmas.StatementNotions.FlowCategory.Facets
import Canon.StatementNotions.FlowCategory

/-!
# Composites in the flow category of a diagram on the cube

A morphism of the flow category of a diagram on the cube is a composite through an object over a
vertex `v` if and only if its point lies in the facet of the permutohedron that belongs to `v`, and
then the two factors are unique. In particular the projection to the cube flow category reflects
composites.

## Main results

* `StatementNotions.FlowCategory.exists_comp_eq_of_toCube`: a morphism is a composite if its image in
  the cube flow category is one.
-/

universe u

open CategoryTheory Bicategory Finset

namespace StatementNotions.FlowCategory

variable {n : ℕ} {F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Burnside.Cube n))
  Burnside.FiniteSet.{u}}

/-- A morphism whose point is made up of a point on the way to `v` and a point on the way from `v`
is a composite through an object over `v`. -/
theorem exists_comp_eq {x y : FlowCategory F} (f : x ⟶ y) {v : Burnside.Cube n}
    (a : x.vertex ⟶ v) (c : v ⟶ y.vertex) (p : permutohedron (dropped x.vertex v))
    (q : permutohedron (dropped v y.vertex))
    (e : glue (dropped x.vertex v) (dropped v y.vertex) p q = f.2) :
    ∃ (z : (F.obj ⟨v⟩).carrier) (h : x ⟶ .mk v z) (h' : FlowCategory.mk v z ⟶ y),
      h.2 = p ∧ h'.2 = q ∧ h ≫ h' = f := by
  obtain ⟨⟨⟨t, s⟩, hts⟩, hf⟩ := (F.mapComp a.toLoc c.toLoc).toEquiv.surjective f.1.2.1
  have hs := (F.mapComp a.toLoc c.toLoc).source_comm ⟨(t, s), hts⟩
  have ht := (F.mapComp a.toLoc c.toLoc).target_comm ⟨(t, s), hts⟩
  rw [hf] at hs ht
  exact ⟨(F.map a.toLoc).target s, (⟨a, s, hs.symm.trans f.1.2.2.1, rfl⟩, p),
    (⟨c, t, hts.symm, ht.symm.trans f.1.2.2.2⟩, q), rfl, rfl,
    Prod.ext (Sheet.mk_eq_mk hf) (Subtype.ext e)⟩

/-- A morphism is a composite if its image in the cube flow category is one. -/
theorem exists_comp_eq_of_toCube {x y : FlowCategory F} (f : x ⟶ y) {z : CubeFlowCategory n}
    (h : (toCube F).obj x ⟶ z) (h' : z ⟶ (toCube F).obj y) (e : h ≫ h' = (toCube F).map f) :
    ∃ (w : FlowCategory F) (k : x ⟶ w) (k' : w ⟶ y), w.vertex = z.vertex ∧ k ≫ k' = f := by
  have he : (h ≫ h').2.1 = ((toCube F).map f).2.1 := by rw [e]
  obtain ⟨w, k, k', -, -, hk⟩ := exists_comp_eq f h.1.1 h'.1.1 h.2 h'.2 he
  exact ⟨⟨z.vertex, w⟩, k, k', rfl, hk⟩

/-- The number of coordinates that drop on the way from `v` to `w` is the difference of the
weights. -/
theorem card_dropped_add_weight {v w : Burnside.Cube n} (f : v ⟶ w) :
    (dropped v w).card + w.weight = v.weight := by
  have h : dropped v w ∪ ({i | w.vertex i = true} : Finset (Fin n)) =
      ({i | v.vertex i = true} : Finset (Fin n)) := by
    ext i
    have h₁ := f.down.down i
    simp only [dropped, mem_union, mem_filter, mem_univ, true_and]
    generalize v.vertex i = a at h₁
    generalize w.vertex i = c at h₁
    revert a c
    decide
  have hd : Disjoint (dropped v w) ({i | w.vertex i = true} : Finset (Fin n)) := by
    refine Finset.disjoint_left.mpr fun i => ?_
    simp only [dropped, mem_filter, mem_univ, true_and]
    generalize v.vertex i = a
    generalize w.vertex i = c
    revert a c
    decide
  rw [Burnside.Cube.weight, Burnside.Cube.weight, ← h, card_union_of_disjoint hd]

/-- A vertex above `w` is determined by the coordinates that drop from it to `w`. -/
theorem vertex_eq_of_dropped_eq {u v w : Burnside.Cube n} (f : u ⟶ w) (g : v ⟶ w)
    (h : dropped u w = dropped v w) : u = v := by
  obtain ⟨u⟩ := u
  obtain ⟨v⟩ := v
  refine congrArg Burnside.Cube.mk (funext fun i => ?_)
  have h₁ := f.down.down i
  have h₂ := g.down.down i
  have h₃ := Finset.ext_iff.mp h i
  simp only [dropped, mem_filter, mem_univ, true_and] at h₁ h₂ h₃
  generalize u i = a at h₁ h₃ ⊢
  generalize v i = b at h₂ h₃ ⊢
  generalize w.vertex i = c at h₁ h₂ h₃
  revert a b c
  decide

/-- **The factors of a morphism are unique**, if the weight of the object in the middle is given. -/
theorem comp_inj {x y z w : FlowCategory F} (h : x ⟶ z) (h' : z ⟶ y) (k : x ⟶ w) (k' : w ⟶ y)
    (hw : z.vertex.weight = w.vertex.weight) (e : h ≫ h' = k ≫ k') :
    (⟨z, h, h'⟩ : Σ z : FlowCategory F, (x ⟶ z) × (z ⟶ y)) = ⟨w, k, k'⟩ := by
  have e₂ : glue (dropped x.vertex z.vertex) (dropped z.vertex y.vertex) h.2 h'.2 =
      glue (dropped x.vertex w.vertex) (dropped w.vertex y.vertex) k.2 k'.2 :=
    congrArg (fun f : x ⟶ y => (f.2 : Fin n → ℝ)) e
  have hv : z.vertex = w.vertex := by
    refine vertex_eq_of_dropped_eq h'.1.1 k'.1.1 (eq_of_mem_facets (h ≫ h').2.2 ?_ ?_ ?_
      (sum_glue (disjoint_dropped _ _ _) h'.2.2) ?_)
    · exact subset_union_right.trans_eq (dropped_union_dropped h.1.1 h'.1.1)
    · exact subset_union_right.trans_eq (dropped_union_dropped k.1.1 k'.1.1)
    · have h₁ := card_dropped_add_weight h'.1.1
      have h₂ := card_dropped_add_weight k'.1.1
      omega
    · change ∑ i ∈ _, glue _ _ _ _ i = _
      rw [e₂]
      exact sum_glue (disjoint_dropped _ _ _) k'.2.2
  obtain ⟨v, a⟩ := z
  obtain ⟨v', b⟩ := w
  obtain rfl : v = v' := hv
  obtain ⟨hp, hq⟩ := (glue_inj (disjoint_dropped _ _ _) h.2.2 h'.2.2 k.2.2 k'.2.2).mp e₂
  obtain ⟨⟨⟨⟨f⟩⟩, s, hs, hs'⟩, p⟩ := h
  obtain ⟨⟨⟨⟨g⟩⟩, t, ht, ht'⟩, q⟩ := h'
  obtain ⟨⟨⟨⟨f'⟩⟩, s₁, hs₁, hs₁'⟩, p₁⟩ := k
  obtain ⟨⟨⟨⟨g'⟩⟩, t₁, ht₁, ht₁'⟩, q₁⟩ := k'
  have e₁ := eq_of_heq (Sigma.mk.inj (congrArg (fun f : x ⟶ y => f.1) e)).2
  have e₃ := (F.mapComp _ _).toEquiv.injective (congrArg Subtype.val e₁)
  have e₄ := congrArg Subtype.val e₃
  obtain rfl : t = t₁ := congrArg Prod.fst e₄
  obtain rfl : s = s₁ := congrArg Prod.snd e₄
  obtain rfl : p = p₁ := Subtype.ext hp
  obtain rfl : q = q₁ := Subtype.ext hq
  obtain rfl : a = b := hs'.symm.trans hs₁'
  rfl

end StatementNotions.FlowCategory
