/-
The state-sum operators of the erasure of a vertex, in the string-net space.
-/
import Canon.Lemmas.StringNet.CylinderLoops
import Canon.Lemmas.StringNet.Fusion
import Canon.Lemmas.StringNet.VertexMoveCells

/-!
# The state-sum operators of the erasure of a vertex in the string-net space

When a vertex of valency two is erased from a cell decomposition of a surface, the Turaev–Viro
state sum gives an operator `StringNet.weightedEraseVertex` from the state space of the old
decomposition to the state space of the new one, and an operator
`StringNet.weightedAddVertex` for the inverse move.  This file computes both in the string-net
space of the new decomposition, where a vector with the labelling `l` is the dual graph coloured
by it, times the product of the square roots `r (l e)` of the dimensions of the labels.

## Main results

* `StringNet.graphClass_project_out`: in the string-net space, the change of colours from a
  labelling by simple objects multiplies the class of the graph by the product over the edges of
  the multiplicity of the label in the new colour, divided by the dimension of the label.
* `StringNet.comp_weightedEraseVertex`: the operator of the erasure of the vertex is the map
  that erases the vertex from the coloured graphs, divided by `Dg`, the square root of the sum
  of the squares of the dimensions of the simple objects.
* `StringNet.eraseVertexState_comp_weightedAddVertex`: the operator of the addition of the
  vertex, followed by the erasure of the vertex from the coloured graphs, is `Dg` times the map
  to the string-net space.
-/

universe w v u t

namespace StringNet

open CategoryTheory MonoidalCategory Autonomous TensorCat TensorNetwork StateSum
open scoped TensorProduct

section Project

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsFusion k C]
  {D V E F : Type t} [Finite D] (M : CombinatorialMapB D V E F) (o : Orientation M)
  (base : F → D) (hbase : ∀ f, M.face (base f) = f)

omit [IsAlgClosed k] [PivotalCategoryB C] [IsFusion k C] in
include hbase in
/-- Scalar multiples of the identities act on the positive sides of the edges by the product of
the scalars. -/
theorem mixedSpaceMap_smul_id [Fintype E] (a b : E → C) (c : E → k) :
    mixedSpaceMap k M o base (fun e => 𝟙 (a e)) (fun e => c e • 𝟙 (b e)) =
      (∏ e, c e) • (LinearMap.id : MixedSpace k M o base a b →ₗ[k] MixedSpace k M o base a b) := by
  have h := (mixedSpaceMapRight k M o base hbase a b b).map_smul_univ c (fun e => 𝟙 (b e))
  have h2 : mixedSpaceMapRight k M o base hbase a b b (fun e => 𝟙 (b e)) = LinearMap.id :=
    mixedSpaceMap_id k M o base a b
  rw [h2] at h
  exact h

include hbase in
/-- **The change of colours from simple labels, in the string-net space.**  The class of the
graph obtained from a graph with the labelling `l` of its edges by classes of simple objects
by the change of colours to `Y` is the class of the graph, times the product over the edges `e`
of the multiplicity of `l e` in `Y e` divided by the dimension of `l e`. -/
theorem graphClass_project_out [Fintype E] [DecidableEq E] [Fintype (SimpleClass C)]
    (l : E → SimpleClass C) (Y : E → C)
    (x : ⨂[k] f : F, (𝟙_ C ⟶ boundaryWord M o base (fun e => (l e).out) f)) :
    graphClass k M o base Y
        (toMixedSpace k M o base Y (project k M o base (fun e => (l e).out) Y x)) =
      (∏ e, (Module.finrank k ((l e).out ⟶ Y e) : k) *
          (PivotalCategoryB.scalarDim k (l e).out)⁻¹) •
        graphClass k M o base (fun e => (l e).out)
          (toMixedSpace k M o base (fun e => (l e).out) x) := by
  classical
  choose inc prj h1 _ h3 using fun e => exists_inc_prj k (Y e)
  rw [project_eq_sum_mixedSpaceMap k M o base hbase (fun e => (l e).out) Y
    (fun e => inc e (l e))
    (fun e a => (PivotalCategoryB.scalarDim k (l e).out)⁻¹ • prj e (l e) a)
    (fun e => h3 e (l e))]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
    LinearMap.sum_apply, map_sum]
  have hs : ∀ s : ∀ e, Fin (Module.finrank k ((l e).out ⟶ Y e)),
      graphClass k M o base Y
          (mixedSpaceMap k M o base
            (fun e => (PivotalCategoryB.scalarDim k (l e).out)⁻¹ • prj e (l e) (s e))
            (fun e => inc e (l e) (s e))
            (toMixedSpace k M o base (fun e => (l e).out) x)) =
        (∏ e, (PivotalCategoryB.scalarDim k (l e).out)⁻¹) •
          graphClass k M o base (fun e => (l e).out)
            (toMixedSpace k M o base (fun e => (l e).out) x) := by
    intro s
    rw [graphClass_mixedSpaceMap k M o base hbase]
    have hc : (fun e => inc e (l e) (s e) ≫
        ((PivotalCategoryB.scalarDim k (l e).out)⁻¹ • prj e (l e) (s e))) =
        fun e => (PivotalCategoryB.scalarDim k (l e).out)⁻¹ • 𝟙 (l e).out := by
      funext e
      rw [Linear.comp_smul, h1 e (l e) (s e) (s e), if_pos rfl]
    rw [hc, mixedSpaceMap_smul_id k M o base hbase, LinearMap.smul_apply, LinearMap.id_apply,
      map_smul]
  rw [Finset.sum_congr rfl fun s _ => hs s, Finset.sum_const, Finset.card_univ, Fintype.card_pi]
  simp only [Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul k, smul_smul, Nat.cast_prod, ← Finset.prod_mul_distrib]

end Project

section Sum

/-- A sum over the labellings of the edges of a map in which two edges `eA`, `eB` are merged to
one edge `e₀` of a second map: if a labelling contributes only when it agrees with a given
labelling `l'` of the second map on the other edges, the sum is a sum over the labels of `eA`
and `eB`. -/
theorem sum_prod_mul_prod_merge {k : Type*} [Field k] {E E' I : Type*} [Fintype E] [Fintype E']
    [Fintype I] [DecidableEq E] [DecidableEq E'] [DecidableEq I]
    (p : E → E') (s : E' → E) (e₀ : E') (eA eB : E) (hAB : eA ≠ eB)
    (hpA : p eA = e₀) (hpB : p eB = e₀) (hps : ∀ e', e' ≠ e₀ → p (s e') = e')
    (hsp : ∀ e, e ≠ eA → e ≠ eB → s (p e) = e) (hne : ∀ e, e ≠ eA → e ≠ eB → p e ≠ e₀)
    (dd : I → k) (hdd : ∀ i, dd i ≠ 0) (l' : E' → I) (n : I → I → k) :
    ∑ l : E → I, (∏ e, dd (l e)) *
        ∏ e', (if e' = e₀ then n (l eA) (l eB) else if l' e' = l (s e') then 1 else 0) *
          (dd (l' e'))⁻¹ =
      (dd (l' e₀))⁻¹ * ∑ i, ∑ j, dd i * dd j * n i j := by
  classical
  let J : I × I → E → I := fun q e => if e = eA then q.1 else if e = eB then q.2 else l' (p e)
  have hJA : ∀ q, J q eA = q.1 := fun q => if_pos rfl
  have hJB : ∀ q, J q eB = q.2 := fun q => by
    show (if eB = eA then q.1 else if eB = eB then q.2 else l' (p eB)) = q.2
    rw [if_neg hAB.symm, if_pos rfl]
  have hJo : ∀ q e, e ≠ eA → e ≠ eB → J q e = l' (p e) := fun q e h1 h2 => by
    show (if e = eA then q.1 else if e = eB then q.2 else l' (p e)) = l' (p e)
    rw [if_neg h1, if_neg h2]
  have hJ : Function.Injective J := by
    intro q q' hq
    have h1 := congrFun hq eA
    have h2 := congrFun hq eB
    rw [hJA, hJA] at h1
    rw [hJB, hJB] at h2
    exact Prod.ext h1 h2
  rw [Finset.mul_sum]
  simp_rw [Finset.mul_sum]
  rw [← Fintype.sum_prod_type' (f := fun i j => (dd (l' e₀))⁻¹ * (dd i * dd j * n i j))]
  refine (Fintype.sum_of_injective J hJ _ _ ?_ ?_).symm
  · intro l hl
    have hex : ∃ e, e ≠ eA ∧ e ≠ eB ∧ l e ≠ l' (p e) := by
      by_contra hcon
      simp only [not_exists, not_and, not_not] at hcon
      refine hl ⟨(l eA, l eB), funext fun e => ?_⟩
      by_cases h1 : e = eA
      · rw [h1, hJA]
      · by_cases h2 : e = eB
        · rw [h2, hJB]
        · rw [hJo _ e h1 h2, hcon e h1 h2]
    obtain ⟨e, h1, h2, h3⟩ := hex
    refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ (p e)) ?_)
    rw [if_neg (hne e h1 h2), hsp e h1 h2, if_neg (Ne.symm h3), zero_mul]
  · rintro ⟨i, j⟩
    have hs : ∀ e', e' ≠ e₀ → s e' ≠ eA ∧ s e' ≠ eB := fun e' he' =>
      ⟨fun h => he' (by rw [← hps e' he', h, hpA]), fun h => he' (by rw [← hps e' he', h, hpB])⟩
    have h1 : ∏ e, dd (J (i, j) e) =
        dd i * (dd j * ∏ e ∈ (Finset.univ.erase eA).erase eB, dd (l' (p e))) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ eA), hJA,
        ← Finset.mul_prod_erase (Finset.univ.erase eA) _
          (Finset.mem_erase.2 ⟨hAB.symm, Finset.mem_univ eB⟩), hJB]
      congr 2
      refine Finset.prod_congr rfl fun e he => ?_
      rw [Finset.mem_erase, Finset.mem_erase] at he
      rw [hJo _ e he.2.1 he.1]
    have h2 : ∏ e', (if e' = e₀ then n (J (i, j) eA) (J (i, j) eB)
          else if l' e' = J (i, j) (s e') then 1 else 0) * (dd (l' e'))⁻¹ =
        n i j * (dd (l' e₀))⁻¹ * ∏ e' ∈ Finset.univ.erase e₀, (dd (l' e'))⁻¹ := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ e₀), if_pos rfl, hJA, hJB]
      congr 1
      refine Finset.prod_congr rfl fun e' he' => ?_
      rw [Finset.mem_erase] at he'
      rw [if_neg he'.1, hJo _ _ (hs e' he'.1).1 (hs e' he'.1).2, hps e' he'.1, if_pos rfl,
        one_mul]
    have h3 : ∏ e ∈ (Finset.univ.erase eA).erase eB, dd (l' (p e)) =
        ∏ e' ∈ Finset.univ.erase e₀, dd (l' e') := by
      refine Finset.prod_nbij' p s (fun e he => ?_) (fun e' he' => ?_) (fun e he => ?_)
        (fun e' he' => ?_) (fun e _ => rfl)
      · rw [Finset.mem_erase, Finset.mem_erase] at he
        exact Finset.mem_erase.2 ⟨hne e he.2.1 he.1, Finset.mem_univ _⟩
      · rw [Finset.mem_erase] at he'
        exact Finset.mem_erase.2 ⟨(hs e' he'.1).2,
          Finset.mem_erase.2 ⟨(hs e' he'.1).1, Finset.mem_univ _⟩⟩
      · rw [Finset.mem_erase, Finset.mem_erase] at he
        exact hsp e he.2.1 he.1
      · rw [Finset.mem_erase] at he'
        exact hps e' he'.1
    have h4 : (∏ e' ∈ Finset.univ.erase e₀, dd (l' e')) *
        ∏ e' ∈ Finset.univ.erase e₀, (dd (l' e'))⁻¹ = 1 := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_eq_one fun e' _ => mul_inv_cancel₀ (hdd _)
    rw [h1, h2, h3]
    calc (dd (l' e₀))⁻¹ * (dd i * dd j * n i j)
        = dd i * dd j * (n i j * (dd (l' e₀))⁻¹) * 1 := by ring
      _ = dd i * dd j * (n i j * (dd (l' e₀))⁻¹) *
          ((∏ e' ∈ Finset.univ.erase e₀, dd (l' e')) *
            ∏ e' ∈ Finset.univ.erase e₀, (dd (l' e'))⁻¹) := by rw [h4]
      _ = _ := by ring

end Sum

section Colour

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {D V E F D' V' E' F' : Type t} [Finite D] [Finite D']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D} {d : D}

/-- The positive dart of an edge is an end of that edge. -/
theorem edge_posDart (M : CombinatorialMapB D V E F) (o : Orientation M) (e : E) :
    M.edge (posDart M o e) = e := by
  have hc := Classical.choose_spec (M.edge_surjective e)
  unfold posDart
  split_ifs
  · exact hc
  · rw [M.edge_flip_eq, hc]

/-- **The colours of the strands after a vertex is erased.**  The edges of the old map are the
edges of the new map, except that two different edges `eA`, `eB` are the two halves of one edge
`e₀` of the new map.  The strand across `e₀` is coloured by the tensor product of the colours of
`eA` and of `eB`; the strand across every other edge keeps its colour, the colour of the edge
of the old map that it is. -/
theorem exists_merge (h : M.IsVertexErasure M' ι d) (o' : Orientation M') :
    ∃ (e₀ : E') (eA eB : E), eA ≠ eB ∧ h.edgeMap eA = e₀ ∧ h.edgeMap eB = e₀ ∧
      (∀ e, e ≠ eA → e ≠ eB → h.edgeMap e ≠ e₀) ∧
      (∀ e', h.edgeMap (M.edge (ι (posDart M' o' e'))) = e') ∧
      (∀ e, e ≠ eA → e ≠ eB → M.edge (ι (posDart M' o' (h.edgeMap e))) = e) ∧
      (∀ X : E → C, eraseVertexColour M ι d o' X e₀ = X eA ⊗ X eB) ∧
      ∀ (X : E → C) (e' : E'), e' ≠ e₀ →
        eraseVertexColour M ι d o' X e' = X (M.edge (ι (posDart M' o' e'))) := by
  obtain ⟨x₀, hx₀⟩ := h.exists_eq_flip
  -- a dart is an end of the merged edge exactly when its edge is the edge of `x₀`
  have hm : ∀ y, isMerged M ι d y = true ↔ M'.edge y = M'.edge x₀ := by
    intro y
    rw [isMerged_eq_true_iff, eq_comm (a := M'.edge y), M'.edge_eq_iff]
    constructor
    · rintro (h1 | h1)
      · exact Or.inl (h.injective (h1.trans hx₀.symm))
      · exact Or.inr (h.injective (h1.trans (h.flip_apply_flip x₀ hx₀).symm))
    · rintro (h1 | h1)
      · exact Or.inl (h1 ▸ hx₀)
      · exact Or.inr (h1 ▸ h.flip_apply_flip x₀ hx₀)
  have hy₀ : isMerged M ι d (posDart M' o' (M'.edge x₀)) = true :=
    (hm _).2 (edge_posDart M' o' _)
  -- the two halves of the merged edge are the two edges at the erased vertex
  have hAB : (M.edge (ι (posDart M' o' (M'.edge x₀))) = M.edge d ∧
        M.edge ((M.rot⁻¹ * M.flip) (ι (posDart M' o' (M'.edge x₀)))) = M.edge (M.rot d)) ∨
      (M.edge (ι (posDart M' o' (M'.edge x₀))) = M.edge (M.rot d) ∧
        M.edge ((M.rot⁻¹ * M.flip) (ι (posDart M' o' (M'.edge x₀)))) = M.edge d) := by
    rcases (isMerged_eq_true_iff _).1 hy₀ with h1 | h1
    · exact Or.inl ⟨by rw [h1, M.edge_flip_eq], by rw [h1, h.faceStep_flip]⟩
    · exact Or.inr ⟨by rw [h1, M.edge_flip_eq], by rw [h1, CombinatorialMapB.faceStep_flip_rot]⟩
  have hpos : ∀ e', h.edgeMap (M.edge (ι (posDart M' o' e'))) = e' := fun e' => by
    rw [h.edgeMap_edge, edge_posDart]
  have hmem : ∀ e, e ≠ M.edge (ι (posDart M' o' (M'.edge x₀))) →
      e ≠ M.edge ((M.rot⁻¹ * M.flip) (ι (posDart M' o' (M'.edge x₀)))) →
      ¬ (M.edge d = e ∨ M.edge (M.rot d) = e) := by
    intro e h1 h2 h3
    rcases hAB with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · rcases h3 with h3 | h3
      · exact h1 (h3.symm.trans ha.symm)
      · exact h2 (h3.symm.trans hb.symm)
    · rcases h3 with h3 | h3
      · exact h2 (h3.symm.trans hb.symm)
      · exact h1 (h3.symm.trans ha.symm)
  refine ⟨M'.edge x₀, M.edge (ι (posDart M' o' (M'.edge x₀))),
    M.edge ((M.rot⁻¹ * M.flip) (ι (posDart M' o' (M'.edge x₀)))), ?_, hpos _, ?_, ?_, hpos, ?_,
    ?_, ?_⟩
  · rcases hAB with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · rw [ha, hb]
      exact h.edge_ne
    · rw [ha, hb]
      exact h.edge_ne.symm
  · refine Eq.trans ((h.edgeMap_eq_iff _ _).2 (Or.inr ?_)) (hpos (M'.edge x₀))
    rcases hAB with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact ⟨Or.inr hb.symm, Or.inl ha.symm⟩
    · exact ⟨Or.inl hb.symm, Or.inr ha.symm⟩
  · intro e h1 h2 h3
    rcases (h.edgeMap_eq_iff _ _).1 (h3.trans (hpos (M'.edge x₀)).symm) with h4 | h4
    · exact h1 h4
    · exact hmem e h1 h2 h4.1
  · intro e h1 h2
    have h3 := hpos (h.edgeMap e)
    rw [h.edgeMap_eq_iff] at h3
    rcases h3 with h3 | h3
    · exact h3
    · exact absurd h3.2 (hmem e h1 h2)
  · intro X
    unfold eraseVertexColour
    rw [hy₀]
    rfl
  · intro X e' he'
    have hf : isMerged M ι d (posDart M' o' e') = false := by
      rw [Bool.eq_false_iff]
      intro h1
      exact he' (by rw [← (hm _).1 h1, edge_posDart])
    unfold eraseVertexColour
    rw [hf]
    rfl

end Colour

section Operator

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsFusion k C]
  {D V E F D' V' E' F' : Type t} [Finite D] [Finite D']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D} {d : D}
  {o : Orientation M} {o' : Orientation M'} {base : F → D} {base' : F' → D'}

omit [IsAlgClosed k] [MonoidalPreadditive C] [MonoidalLinear k C] [PivotalCategoryB C]
  [IsFusion k C] in
/-- Making two legs of the leg across the merged edge, and then one leg of the two again, gives
back the vertex colours. -/
theorem eraseVertexTensor_addVertexTensor (h : M.IsVertexErasure M' ι d)
    (ho : ∀ x, o'.1 x = o.1 (ι x)) (hbase : ∀ f, base (M.face (ι (base' f))) = ι (base' f))
    (hbase' : ∀ f, M'.face (base' f) = f) (X : E → C)
    (x : ⨂[k] f : F', (𝟙_ C ⟶ boundaryWord M' o' base' (eraseVertexColour M ι d o' X) f)) :
    eraseVertexTensor k h ho hbase hbase' X (addVertexTensor k h ho hbase hbase' X x) = x := by
  unfold eraseVertexTensor addVertexTensor
  erw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.apply_symm_apply,
    ← LinearMap.comp_apply, ← PiTensorProduct.map_comp]
  have hid : (fun f : F' => Linear.rightComp k (𝟙_ C) (wordIso h ho hbase X f).hom ∘ₗ
      Linear.rightComp k (𝟙_ C) (wordIso h ho hbase X f).inv) = fun _ => LinearMap.id := by
    funext f
    refine LinearMap.ext fun g => ?_
    simp only [LinearMap.comp_apply, Linear.rightComp_apply, Category.assoc, Iso.inv_hom_id,
      Category.comp_id, LinearMap.id_apply]
  erw [hid, PiTensorProduct.map_id, LinearMap.id_apply]

/-- The state-sum operator of the erasure of a vertex as a map of direct sums, for any decision
procedures for the equality of labellings. -/
theorem weightedEraseVertex_eq [DecidableEq (E → SimpleClass C)]
    [DecidableEq (E' → SimpleClass C)] (h : M.IsVertexErasure M' ι d)
    (ho : ∀ x, o'.1 x = o.1 (ι x)) (hbase : ∀ f, base (M.face (ι (base' f))) = ι (base' f))
    (hbase' : ∀ f, M'.face (base' f) = f) (r : SimpleClass C → k) (Dg : k) :
    weightedEraseVertex k h ho hbase hbase' r Dg =
      Dg⁻¹ • DirectSum.toModule k (E → SimpleClass C) _ fun l =>
        ∑ᶠ l' : E' → SimpleClass C, ((∏ᶠ e, r (l e)) * ∏ᶠ e, r (l' e)) •
          (DirectSum.lof k (E' → SimpleClass C)
              (fun l => ⨂[k] f : F', (𝟙_ C ⟶ boundaryWord M' o' base' (fun e => (l e).out) f))
              l' ∘ₗ
            project k M' o' base' (eraseVertexColour M ι d o' fun e => (l e).out)
              (fun e => (l' e).out) ∘ₗ
            eraseVertexTensor k h ho hbase hbase' fun e => (l e).out) := by
  obtain rfl : ‹DecidableEq (E → SimpleClass C)› = fun a b => Classical.propDecidable (a = b) :=
    Subsingleton.elim _ _
  obtain rfl : ‹DecidableEq (E' → SimpleClass C)› = fun a b => Classical.propDecidable (a = b) :=
    Subsingleton.elim _ _
  rfl

/-- The state-sum operator of the addition of a vertex as a map of direct sums, for any decision
procedures for the equality of labellings. -/
theorem weightedAddVertex_eq [DecidableEq (E → SimpleClass C)]
    [DecidableEq (E' → SimpleClass C)] (h : M.IsVertexErasure M' ι d)
    (ho : ∀ x, o'.1 x = o.1 (ι x)) (hbase : ∀ f, base (M.face (ι (base' f))) = ι (base' f))
    (hbase' : ∀ f, M'.face (base' f) = f) (r : SimpleClass C → k) (Dg : k) :
    weightedAddVertex k h ho hbase hbase' r Dg =
      Dg⁻¹ • DirectSum.toModule k (E' → SimpleClass C) _ fun l' =>
        ∑ᶠ l : E → SimpleClass C, ((∏ᶠ e, r (l e)) * ∏ᶠ e, r (l' e)) •
          (DirectSum.lof k (E → SimpleClass C)
              (fun l => ⨂[k] f : F, (𝟙_ C ⟶ boundaryWord M o base (fun e => (l e).out) f)) l ∘ₗ
            addVertexTensor k h ho hbase hbase' (fun e => (l e).out) ∘ₗ
            project k M' o' base' (fun e => (l' e).out)
              (eraseVertexColour M ι d o' fun e => (l e).out)) := by
  obtain rfl : ‹DecidableEq (E → SimpleClass C)› = fun a b => Classical.propDecidable (a = b) :=
    Subsingleton.elim _ _
  obtain rfl : ‹DecidableEq (E' → SimpleClass C)› = fun a b => Classical.propDecidable (a = b) :=
    Subsingleton.elim _ _
  rfl

/-- The map from the state space of a map to the string-net space of the map with a vertex
erased that sends a vector with the labelling `l` to the class of the coloured graph with that
vertex erased, times the product of the numbers `r (l e)`: the map that a coloured graph
induces on the string-net spaces, after the map from the state space to the string-net
space. -/
noncomputable def eraseVertexState [DecidableEq (E → SimpleClass C)]
    (h : M.IsVertexErasure M' ι d) (ho : ∀ x, o'.1 x = o.1 (ι x))
    (hbase : ∀ f, base (M.face (ι (base' f))) = ι (base' f))
    (hbase' : ∀ f, M'.face (base' f) = f) (r : SimpleClass C → k) :
    (DirectSum (E → SimpleClass C) fun l =>
        ⨂[k] f : F, (𝟙_ C ⟶ boundaryWord M o base (fun e => (l e).out) f)) →ₗ[k]
      space k C M' o' base' :=
  DirectSum.toModule k (E → SimpleClass C) _ fun l =>
    (∏ᶠ e, r (l e)) •
      (graphClass k M' o' base' (eraseVertexColour M ι d o' fun e => (l e).out) ∘ₗ
        (toMixedSpace k M' o' base' (eraseVertexColour M ι d o' fun e => (l e).out)).toLinearMap ∘ₗ
        eraseVertexTensor k h ho hbase hbase' fun e => (l e).out)

omit [IsAlgClosed k] [IsFusion k C] in
/-- The value of `StringNet.eraseVertexState` on a pure tensor with the labelling `l`: the
class of the coloured graph with the vertex erased, times the product of the `r (l e)`. -/
theorem eraseVertexState_lof_tprod [DecidableEq (E → SimpleClass C)]
    (h : M.IsVertexErasure M' ι d) (ho : ∀ x, o'.1 x = o.1 (ι x))
    (hbase : ∀ f, base (M.face (ι (base' f))) = ι (base' f))
    (hbase' : ∀ f, M'.face (base' f) = f) (r : SimpleClass C → k) (l : E → SimpleClass C)
    (ψ : ∀ f : F, 𝟙_ C ⟶ boundaryWord M o base (fun e => (l e).out) f) :
    eraseVertexState k h ho hbase hbase' r
        (DirectSum.lof k (E → SimpleClass C)
          (fun l => ⨂[k] f : F, (𝟙_ C ⟶ boundaryWord M o base (fun e => (l e).out) f)) l
          (PiTensorProduct.tprod k ψ)) =
      (∏ᶠ e, r (l e)) •
        mk k M' o' base' (erasedVertexGraph C h ho hbase ⟨fun e => (l e).out, ψ⟩).1
          (erasedVertexGraph C h ho hbase ⟨fun e => (l e).out, ψ⟩).2 := by
  unfold eraseVertexState
  rw [DirectSum.toModule_lof, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.comp_apply]
  congr 1
  have h1 : eraseVertexTensor k h ho hbase hbase' (fun e => (l e).out)
      (PiTensorProduct.tprod k ψ) =
      PiTensorProduct.tprod k fun f : F' =>
        ψ (M.face (ι (base' f))) ≫ (wordIso h ho hbase (fun e => (l e).out) f).hom :=
    (congrArg (PiTensorProduct.map fun f : F' =>
        Linear.rightComp k (𝟙_ C) (wordIso h ho hbase (fun e => (l e).out) f).hom)
      (PiTensorProduct.reindex_tprod (R := k)
        (s := fun f : F => (𝟙_ C ⟶ boundaryWord M o base (fun e => (l e).out) f))
        (firstSideFace h hbase').symm ψ)).trans (PiTensorProduct.map_tprod _ _)
  exact (congrArg (fun y => graphClass k M' o' base' _ (toMixedSpace k M' o' base' _ y)) h1).trans
    (graphClass_toMixedSpace_tprod k M' o' base' _ _)

/-- **The operator of the erasure of a vertex, in the string-net space.**  Let `π'` be a linear
map from the state space of the map with a vertex erased to its string-net space that sends a
pure tensor with the labelling `l` to the class of the dual graph coloured by it, times the
product of the numbers `r (l e)`, where `r i` is a square root of the dimension of the simple
object `i`.  Then `π'` after the state-sum operator of the erasure of the vertex is the inverse
of `Dg` times the map that erases the vertex from the coloured graphs: the sum over the
labellings of the new edges and over the dual bases is the completeness relation on every
strand. -/
theorem comp_weightedEraseVertex [DecidableEq (E → SimpleClass C)]
    [DecidableEq (E' → SimpleClass C)] (h : M.IsVertexErasure M' ι d)
    (ho : ∀ x, o'.1 x = o.1 (ι x)) (hbase : ∀ f, base (M.face (ι (base' f))) = ι (base' f))
    (hbase' : ∀ f, M'.face (base' f) = f) (r : SimpleClass C → k)
    (hr : ∀ i, r i ^ 2 = PivotalCategoryB.scalarDim k i.out) (Dg : k)
    (π' : (DirectSum (E' → SimpleClass C) fun l =>
        ⨂[k] f : F', (𝟙_ C ⟶ boundaryWord M' o' base' (fun e => (l e).out) f)) →ₗ[k]
      space k C M' o' base')
    (hπ' : ∀ (l : E' → SimpleClass C)
      (ψ : ∀ f : F', 𝟙_ C ⟶ boundaryWord M' o' base' (fun e => (l e).out) f),
      π' (DirectSum.lof k (E' → SimpleClass C)
          (fun l => ⨂[k] f : F', (𝟙_ C ⟶ boundaryWord M' o' base' (fun e => (l e).out) f)) l
          (PiTensorProduct.tprod k ψ)) =
        (∏ᶠ e, r (l e)) • mk k M' o' base' (fun e => (l e).out) ψ) :
    π' ∘ₗ weightedEraseVertex k h ho hbase hbase' r Dg =
      Dg⁻¹ • eraseVertexState k h ho hbase hbase' r := by
  have hfinS : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  have hfinE : Finite E := Finite.of_surjective M.edge M.edge_surjective
  have hfinE' : Finite E' := Finite.of_surjective M'.edge M'.edge_surjective
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  let _ : Fintype E := Fintype.ofFinite E
  let _ : Fintype E' := Fintype.ofFinite E'
  let _ : DecidableEq E' := Classical.decEq E'
  -- the map `π'` on a summand of the state space
  have hπ'' : ∀ (l : E' → SimpleClass C)
      (x : ⨂[k] f : F', (𝟙_ C ⟶ boundaryWord M' o' base' (fun e => (l e).out) f)),
      π' (DirectSum.lof k (E' → SimpleClass C)
          (fun l => ⨂[k] f : F', (𝟙_ C ⟶ boundaryWord M' o' base' (fun e => (l e).out) f)) l x) =
        (∏ e, r (l e)) • graphClass k M' o' base' (fun e => (l e).out)
          (toMixedSpace k M' o' base' (fun e => (l e).out) x) := by
    intro l x
    induction x using PiTensorProduct.induction_on with
    | smul_tprod c ψ =>
      simp only [map_smul]
      rw [hπ', graphClass_toMixedSpace_tprod, finprod_eq_prod_of_fintype, smul_comm]
    | add x y hx hy => simp only [map_add, hx, hy, smul_add]
  rw [weightedEraseVertex_eq]
  change (π' ∘ₗ _ : (DirectSum (E → SimpleClass C) fun l =>
      ⨂[k] f : F, (𝟙_ C ⟶ boundaryWord M o base (fun e => (l e).out) f)) →ₗ[k]
    space k C M' o' base') = _
  refine DirectSum.linearMap_ext k fun l => LinearMap.ext fun x => ?_
  unfold eraseVertexState
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, DirectSum.toModule_lof, map_smul,
    finsum_eq_sum_of_fintype, finprod_eq_prod_of_fintype, LinearMap.sum_apply, map_sum, hπ'',
    LinearEquiv.coe_coe]
  congr 1
  rw [← sum_prod_smul_graphClass_project k M' o' base' hbase'
      (eraseVertexColour M ι d o' fun e => (l e).out)
      (eraseVertexTensor k h ho hbase hbase' (fun e => (l e).out) x),
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun l' _ => ?_
  rw [smul_smul, smul_smul]
  congr 1
  simp only [← hr, Finset.prod_pow]
  ring

/-- **The operator of the addition of a vertex, in the string-net space.**  Let `π'` be a
linear map from the state space of the map with a vertex erased to its string-net space that
sends a pure tensor with the labelling `l` to the class of the dual graph coloured by it, times
the product of the numbers `r (l e)`, where `r i` is a square root of the dimension of the
simple object `i`, and let `Dg` be a square root of the sum of the squares of the dimensions of
the simple objects.  Then the state-sum operator of the addition of the vertex, followed by the
map to the string-net space that erases the vertex again from the coloured graphs, is `Dg`
times `π'`: the dual bases on the merged strand give the multiplicity of the label of the edge
in the tensor product of the labels of its two halves, and the sum of these multiplicities
weighted by the dimensions is the sum of the squares of the dimensions. -/
theorem eraseVertexState_comp_weightedAddVertex [IsSpherical C]
    [DecidableEq (E → SimpleClass C)] [DecidableEq (E' → SimpleClass C)]
    (h : M.IsVertexErasure M' ι d) (ho : ∀ x, o'.1 x = o.1 (ι x))
    (hbase : ∀ f, base (M.face (ι (base' f))) = ι (base' f))
    (hbase' : ∀ f, M'.face (base' f) = f) (r : SimpleClass C → k)
    (hr : ∀ i, r i ^ 2 = PivotalCategoryB.scalarDim k i.out) (Dg : k)
    (hD : Dg ^ 2 = ∑ᶠ i : SimpleClass C, PivotalCategoryB.scalarDim k i.out ^ 2)
    (π' : (DirectSum (E' → SimpleClass C) fun l =>
        ⨂[k] f : F', (𝟙_ C ⟶ boundaryWord M' o' base' (fun e => (l e).out) f)) →ₗ[k]
      space k C M' o' base')
    (hπ' : ∀ (l : E' → SimpleClass C)
      (ψ : ∀ f : F', 𝟙_ C ⟶ boundaryWord M' o' base' (fun e => (l e).out) f),
      π' (DirectSum.lof k (E' → SimpleClass C)
          (fun l => ⨂[k] f : F', (𝟙_ C ⟶ boundaryWord M' o' base' (fun e => (l e).out) f)) l
          (PiTensorProduct.tprod k ψ)) =
        (∏ᶠ e, r (l e)) • mk k M' o' base' (fun e => (l e).out) ψ) :
    eraseVertexState k h ho hbase hbase' r ∘ₗ weightedAddVertex k h ho hbase hbase' r Dg =
      Dg • π' := by
  have hfinS : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  have hfinE : Finite E := Finite.of_surjective M.edge M.edge_surjective
  have hfinE' : Finite E' := Finite.of_surjective M'.edge M'.edge_surjective
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  let _ : Fintype E := Fintype.ofFinite E
  let _ : Fintype E' := Fintype.ofFinite E'
  let _ : DecidableEq E := Classical.decEq E
  let _ : DecidableEq E' := Classical.decEq E'
  let _ : DecidableEq (SimpleClass C) := Classical.decEq _
  have hker : Limits.HasKernels C := IsLocallyFinite.hasKernels k C
  have hd : ∀ i : SimpleClass C, PivotalCategoryB.scalarDim k i.out ≠ 0 := fun i =>
    scalarDim_ne_zero_of_simple k ‹_› i.out
  -- the map `π'` on a summand of the state space
  have hπ'' : ∀ (l : E' → SimpleClass C)
      (x : ⨂[k] f : F', (𝟙_ C ⟶ boundaryWord M' o' base' (fun e => (l e).out) f)),
      π' (DirectSum.lof k (E' → SimpleClass C)
          (fun l => ⨂[k] f : F', (𝟙_ C ⟶ boundaryWord M' o' base' (fun e => (l e).out) f)) l x) =
        (∏ e, r (l e)) • graphClass k M' o' base' (fun e => (l e).out)
          (toMixedSpace k M' o' base' (fun e => (l e).out) x) := by
    intro l x
    induction x using PiTensorProduct.induction_on with
    | smul_tprod c ψ =>
      simp only [map_smul]
      rw [hπ', graphClass_toMixedSpace_tprod, finprod_eq_prod_of_fintype, smul_comm]
    | add x y hx hy => simp only [map_add, hx, hy, smul_add]
  obtain ⟨e₀, eA, eB, hAB, hpA, hpB, hne, hps, hsp, hcol₀, hcol⟩ :=
    exists_merge (C := C) h o'
  rw [weightedAddVertex_eq]
  change (_ ∘ₗ _ : (DirectSum (E' → SimpleClass C) fun l =>
      ⨂[k] f : F', (𝟙_ C ⟶ boundaryWord M' o' base' (fun e => (l e).out) f)) →ₗ[k]
    space k C M' o' base') = _
  refine DirectSum.linearMap_ext k fun l' => LinearMap.ext fun x => ?_
  unfold eraseVertexState
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, DirectSum.toModule_lof, map_smul,
    finsum_eq_sum_of_fintype, finprod_eq_prod_of_fintype, LinearMap.sum_apply, map_sum, hπ'',
    LinearEquiv.coe_coe, eraseVertexTensor_addVertexTensor,
    graphClass_project_out k M' o' base' hbase' l']
  -- the multiplicities
  have hN : ∀ (l : E → SimpleClass C) (e' : E'),
      (Module.finrank k ((l' e').out ⟶ eraseVertexColour M ι d o' (fun e => (l e).out) e') : k) =
        if e' = e₀ then
          (Module.finrank k ((l' e₀).out ⟶ (l eA).out ⊗ (l eB).out) : k)
        else if l' e' = l (M.edge (ι (posDart M' o' e'))) then 1 else 0 := by
    intro l e'
    by_cases he' : e' = e₀
    · subst he'
      rw [if_pos rfl, hcol₀]
    · rw [if_neg he', hcol _ e' he',
        SimpleClass.finrank_hom_out k
          (fun X hX f => IsLocallyFinite.exists_eq_smul_id_of_simple k X hX f)]
      split_ifs <;> simp
  simp only [hN]
  have hsum := sum_prod_mul_prod_merge (k := k) h.edgeMap
    (fun e' => M.edge (ι (posDart M' o' e'))) e₀ eA eB hAB hpA hpB (fun e' _ => hps e') hsp hne
    (fun i : SimpleClass C => PivotalCategoryB.scalarDim k i.out) hd l'
    (fun i j => (Module.finrank k ((l' e₀).out ⟶ i.out ⊗ j.out) : k))
  have hcount : ∑ i : SimpleClass C, ∑ j : SimpleClass C,
      PivotalCategoryB.scalarDim k i.out * PivotalCategoryB.scalarDim k j.out *
        (Module.finrank k ((l' e₀).out ⟶ i.out ⊗ j.out) : k) =
      (∑ i : SimpleClass C, PivotalCategoryB.scalarDim k i.out ^ 2) *
        PivotalCategoryB.scalarDim k (l' e₀).out := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 := sum_scalarDim_mul_finrank_tensor_left k (l' e₀) i.out
    calc ∑ j : SimpleClass C, PivotalCategoryB.scalarDim k i.out *
          PivotalCategoryB.scalarDim k j.out *
            (Module.finrank k ((l' e₀).out ⟶ i.out ⊗ j.out) : k)
        = PivotalCategoryB.scalarDim k i.out * ∑ j : SimpleClass C,
            PivotalCategoryB.scalarDim k j.out *
              (Module.finrank k ((l' e₀).out ⟶ i.out ⊗ j.out) : k) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => mul_assoc _ _ _
      _ = _ := by rw [h1]; ring
  have hD' : ∑ i : SimpleClass C, PivotalCategoryB.scalarDim k i.out ^ 2 = Dg ^ 2 := by
    rw [hD, finsum_eq_sum_of_fintype]
  have hscal : ∀ l : E → SimpleClass C, ∀ c : k,
      ((∏ e, r (l e)) * ∏ e, r (l' e)) * ((∏ e, r (l e)) * c) =
        (∏ e, r (l' e)) * ((∏ e, PivotalCategoryB.scalarDim k (l e).out) * c) := by
    intro l c
    have h1 : (∏ e, r (l e)) * ∏ e, r (l e) = ∏ e, PivotalCategoryB.scalarDim k (l e).out := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun e _ => by rw [← hr, sq]
    rw [← h1]
    ring
  simp_rw [smul_smul]
  rw [← Finset.sum_smul, smul_smul]
  congr 1
  simp_rw [hscal]
  rw [← Finset.mul_sum, hsum, hcount, hD']
  have h0 := hd (l' e₀)
  by_cases hDg : Dg = 0
  · simp [hDg]
  · field_simp

omit [IsAlgClosed k] [IsFusion k C] in
/-- A linear map of the string-net spaces that sends the class of a coloured graph to the class
of the graph with the vertex erased is, after the map `π` from the state space to the
string-net space, the map `StringNet.eraseVertexState`. -/
theorem comp_eq_eraseVertexState [DecidableEq (E → SimpleClass C)]
    (h : M.IsVertexErasure M' ι d) (ho : ∀ x, o'.1 x = o.1 (ι x))
    (hbase : ∀ f, base (M.face (ι (base' f))) = ι (base' f))
    (hbase' : ∀ f, M'.face (base' f) = f) (r : SimpleClass C → k)
    (τ : space k C M o base →ₗ[k] space k C M' o' base')
    (hτ : ∀ G : Graph C M o base, τ (mk k M o base G.1 G.2) =
      mk k M' o' base' (erasedVertexGraph C h ho hbase G).1 (erasedVertexGraph C h ho hbase G).2)
    (π : (DirectSum (E → SimpleClass C) fun l =>
        ⨂[k] f : F, (𝟙_ C ⟶ boundaryWord M o base (fun e => (l e).out) f)) →ₗ[k]
      space k C M o base)
    (hπ : ∀ (l : E → SimpleClass C)
      (ψ : ∀ f : F, 𝟙_ C ⟶ boundaryWord M o base (fun e => (l e).out) f),
      π (DirectSum.lof k (E → SimpleClass C)
          (fun l => ⨂[k] f : F, (𝟙_ C ⟶ boundaryWord M o base (fun e => (l e).out) f)) l
          (PiTensorProduct.tprod k ψ)) =
        (∏ᶠ e, r (l e)) • mk k M o base (fun e => (l e).out) ψ) :
    τ ∘ₗ π = eraseVertexState k h ho hbase hbase' r := by
  refine DirectSum.linearMap_ext k fun l => PiTensorProduct.ext (MultilinearMap.ext fun ψ => ?_)
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply]
  rw [hπ, map_smul, hτ ⟨fun e => (l e).out, ψ⟩, eraseVertexState_lof_tprod]

end Operator

end StringNet
