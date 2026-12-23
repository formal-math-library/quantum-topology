import Canon.Lemmas.StringNet.CylinderBigonEntries

/-!
# The matrix of the operator of the cylinder over the sphere with two vertices and two edges

For the graded vector spaces of a finite group `G` the state space of the sphere with two
vertices joined by two edges is a sum of lines, one for every element `g` of `G`, with the first
edge labelled `g` and the second `g⁻¹`. A loop around the vertex `0` carries the lines to one
another and fixes the image of the operator of the cylinder, and the closed sphere does not see
it. So the components of a vector in that image form a basis in which all entries of the matrix
of the operator are equal, namely to the inverse of the order of `G`.

## Main results

* `StringNet.exists_basis_repr_weightedCylinderSum_bigonSphere_vecG`: the matrix of the operator.
-/

namespace StringNet

universe u v

open CategoryTheory MonoidalCategory TensorCat TensorCat.VecG CombinatorialMapB
open scoped TensorProduct

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {G : Type v} [Group G] [Finite G]
  {ω : groupCohomology.mulCocycles₃ G kˣ} (o : Orientation bigonSphere)
  (ho0 : o.1 0 = true) (ho3 : o.1 3 = true)

omit [IsAlgClosed k] [CharZero k] [Finite G] in
/-- The one-dimensional graded vector spaces have dimension `1`. -/
theorem scalarDim_single_eq_one (s : G) :
    PivotalCategoryB.scalarDim k (single k ω s) = 1 := by
  obtain ⟨e⟩ := nonempty_out_simpleClassEquiv_iso k ω s
  rw [← PivotalCategoryB.scalarDim_eq_of_iso k e, VecG.scalarDim_out]

omit [IsAlgClosed k] [CharZero k] in
/-- The closed sphere does not see a loop around a vertex. -/
theorem toClosed_loops_single (s : G) (y : space k (VecG k ω) bigonSphere o ![0, 1]) :
    toClosed k (VecG k ω) bigonSphere o ![0, 1]
        (loops k bigonSphere o ![0, 1] (loopAt (0 : Fin 2) (single k ω s)) y) =
      toClosed k (VecG k ω) bigonSphere o ![0, 1] y := by
  refine (Submodule.Quotient.eq _).2 (loopRelations_le_crossRelations k (VecG k ω) bigonSphere o
    ![0, 1] IsFusion.unit_end (by decide) ?_)
  have h := loops_apply_sub_smul_mem k bigonSphere o ![0, 1] (0 : Fin 2) (single k ω s) y
  rwa [scalarDim_single_eq_one, one_smul] at h

/-- The image of the operator of the cylinder is fixed by a loop around a vertex. -/
theorem loops_single_weightedCylinderSum (s : G)
    (r : SimpleClass (VecG k ω) → k) (hr : ∀ i, r i ^ 2 = PivotalCategoryB.scalarDim k i.out)
    (y : labelSumSpace k (VecG k ω) bigonSphere o ![0, 1]) :
    loops k bigonSphere o ![0, 1] (loopAt (0 : Fin 2) (single k ω s))
        (weightedDualGraphMap k bigonSphere o ![0, 1] r
          (weightedCylinderSum k bigonSphere o ![0, 1] r y)) =
      weightedDualGraphMap k bigonSphere o ![0, 1] r
        (weightedCylinderSum k bigonSphere o ![0, 1] r y) := by
  have hb : ∀ f, bigonSphere.face ((![0, 1] : Fin 2 → Fin 4) f) = f := by decide
  have hy := LinearMap.congr_fun
    (weightedDualGraphMap_comp_weightedCylinderSum_eq_list_prod_plaquette_comp k (C := VecG k ω)
      bigonSphere o ![0, 1] hb r hr [0, 1] (by decide) (by decide)) y
  have hB := mul_loopProjector' k
    (fun X : VecG k ω => loops k bigonSphere o ![0, 1] (loopAt (0 : Fin 2) X))
    (loops_loopAt_eq_finsum k bigonSphere o ![0, 1] hb 0)
    (loops_loopAt_mul k bigonSphere o ![0, 1] 0) (single k ω s)
  rw [scalarDim_single_eq_one, one_smul] at hB
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    LinearMap.comp_apply, Module.End.mul_apply] at hy
  rw [hy]
  exact LinearMap.congr_fun hB _

include ho0 ho3 in
/-- For the graded vector spaces of a finite group `G` the state space of the sphere with two
vertices joined by two edges has a basis with one vector for every element `g`, in the summand
of the labelling `(g, g⁻¹)`, in which every entry of the matrix of the operator of the cylinder
is the inverse of the order of `G`. -/
theorem exists_basis_repr_weightedCylinderSum_bigonSphere_vecG
    (r : {r : SimpleClass (VecG k ω) → k //
      ∀ i, r i ^ 2 • 𝟙 (𝟙_ (VecG k ω)) = PivotalCategoryB.dim i.out}) :
    ∃ b : Module.Basis G k (labelSumSpace k (VecG k ω) bigonSphere o ![0, 1]),
      (∀ g, b g ∈ LinearMap.range (labelIncl k (VecG k ω) bigonSphere o ![0, 1]
        ![simpleClassEquiv k ω g, simpleClassEquiv k ω g⁻¹])) ∧
      ∀ g h, b.repr (weightedCylinderSum k bigonSphere o ![0, 1] r.1 (b g)) h =
        (Nat.card G : k)⁻¹ := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  have hb : ∀ f, bigonSphere.face ((![0, 1] : Fin 2 → Fin 4) f) = f := by decide
  have hr : ∀ i, r.1 i ^ 2 = PivotalCategoryB.scalarDim k i.out := fun i =>
    sq_eq_scalarDim_of_smul_id_eq_dim k (r.2 i)
  have hr0 := ne_zero_of_sq_eq_scalarDim k r.1 hr
  let π := weightedDualGraphMap k (C := VecG k ω) bigonSphere o ![0, 1] r.1
  have hπ : Function.Bijective π := bijective_weightedDualGraphMap k (C := VecG k ω)
    bigonSphere o ![0, 1] hb r.1 hr0
  let A := weightedCylinderSum k (C := VecG k ω) bigonSphere o ![0, 1] r.1
  let L := fun s : G => loops k bigonSphere o ![0, 1] (loopAt (0 : Fin 2) (single k ω s))
  let lab : G → Fin 2 → SimpleClass (VecG k ω) := fun g =>
    ![simpleClassEquiv k ω g, simpleClassEquiv k ω g⁻¹]
  have hlab0 : ∀ g, classDeg k ω (lab g 0) = g := fun g => classDeg_simpleClassEquiv g
  have hlab1 : ∀ g, classDeg k ω (lab g 1) = g⁻¹ := fun g => classDeg_simpleClassEquiv g⁻¹
  have hlab : Function.Injective lab := fun g h e => by rw [← hlab0 g, e, hlab0]
  let i := fun m : Fin 2 → SimpleClass (VecG k ω) =>
    labelIncl k (VecG k ω) bigonSphere o ![0, 1] m
  let p := fun m => labelProj k (VecG k ω) bigonSphere o ![0, 1] m
  have hpi : ∀ m x, p m (i m x) = x := labelProj_labelIncl_self
  have hpi0 : ∀ {m n}, m ≠ n → ∀ x, p n (i m x) = 0 := fun h x =>
    labelProj_labelIncl_of_ne h x
  -- a vector in the image of the operator, and its components
  obtain ⟨x, hx⟩ := exists_labelIncl_ne_zero k (C := VecG k ω) bigonSphere o ![0, 1]
    (fun _ => SimpleClass.unit k (VecG k ω)) fun _ => SimpleClass.nonempty_unit_out_iso k
  have hx0 : x ≠ 0 := fun h => hx (by rw [h]; exact map_zero _)
  let v := A (i _ x)
  have hv : ∀ g, p (lab g) v ≠ 0 := fun g =>
    component_weightedCylinderSum_bigonSphere_vecG_ne_zero o ho0 ho3 r _ (lab g)
      (by rw [hlab0, hlab1]) x hx0
  let b := fun g => i (lab g) (p (lab g) v)
  have hsum : v = ∑ g, b g := by
    refine stateSpace_ext fun l => ?_
    change p l v = p l (∑ g, b g)
    rw [map_sum]
    by_cases hl : ∃ g, lab g = l
    · obtain ⟨g, rfl⟩ := hl
      rw [Finset.sum_eq_single g (fun h _ hg => hpi0 (fun e => hg (hlab e)) _)
        fun h => absurd (Finset.mem_univ _) h]
      exact (hpi _ _).symm
    · rw [Finset.sum_eq_zero fun g _ => hpi0 (fun e => hl ⟨g, e⟩) _]
      by_contra hne
      have hdeg := classDeg_eq_inv_of_ne_zero o ho0 ho3 l _ hne
      refine hl ⟨classDeg k ω (l 0), funext fun e => (simpleClassEquiv k ω).symm.injective ?_⟩
      fin_cases e
      · exact hlab0 _
      · exact (hlab1 _).trans hdeg.symm
  -- a loop around the vertex `0` carries the components to one another
  have hshift : ∀ s g, L s (π (b g)) = π (b (s⁻¹ * g)) := by
    intro s
    choose z hz using fun g => exists_loops_loopAt_labelIncl_bigonSphere o ho0 ho3 r.1 hr0 s
      (lab g) (lab (s⁻¹ * g)) (by rw [hlab0, hlab0]) (by rw [hlab1, hlab1]; group)
      (p (lab g) v)
    have hz' : ∀ g, L s (π (b g)) = π (i (lab (s⁻¹ * g)) (z g)) := hz
    have h1 : π (∑ g, i (lab (s⁻¹ * g)) (z g)) = π v := by
      rw [map_sum, ← Finset.sum_congr rfl fun g _ => hz' g, ← map_sum, ← map_sum, ← hsum]
      exact loops_single_weightedCylinderSum o s r.1 hr _
    intro g
    have h2 := congrArg (p (lab (s⁻¹ * g))) (hπ.1 h1)
    rw [map_sum, Finset.sum_eq_single g (fun h _ hg => hpi0
      (fun e => hg (mul_left_cancel (hlab e))) _) fun h => absurd (Finset.mem_univ _) h] at h2
    rw [hz', (hpi _ _).symm.trans h2]
  -- so all of them have the same class in the closed sphere
  let φ := toClosed k (VecG k ω) bigonSphere o ![0, 1] ∘ₗ π
  have hφ : ∀ g, φ (b g) = φ (b 1) := fun g => by
    have h := congrArg (toClosed k (VecG k ω) bigonSphere o ![0, 1]) (hshift g g)
    rw [inv_mul_cancel] at h
    exact (toClosed_loops_single o g _).symm.trans h
  have hφv : φ v = (Nat.card G : k) • φ (b 1) := by
    rw [hsum, map_sum, Finset.sum_congr rfl fun g _ => hφ g, Finset.sum_const, Finset.card_univ,
      Nat.card_eq_fintype_card, Nat.cast_smul_eq_nsmul]
  have hφA : ∀ y, φ (A y) = φ y := LinearMap.congr_fun
    (toClosed_comp_weightedDualGraphMap_comp_weightedCylinderSum k bigonSphere o ![0, 1] hb r.1 hr)
  -- the image of the operator is the line of `v`
  have hv0 : v ≠ 0 := fun h => hv 1 (by rw [h, map_zero])
  have hrank := finrank_range_cylinderStateSum_bigonSphere k o ho0 ho3 r
  have hline : ∀ y, ∃ t : k, t • v = A y := fun y => by
    obtain ⟨t, ht⟩ := (finrank_eq_one_iff_of_nonzero'
      (⟨v, LinearMap.mem_range_self _ _⟩ : LinearMap.range A)
      (fun h => hv0 (congrArg Subtype.val h))).1 hrank ⟨A y, LinearMap.mem_range_self _ _⟩
    exact ⟨t, congrArg Subtype.val ht⟩
  have hne : φ (b 1) ≠ 0 := fun h0 => by
    have hnt : Nontrivial (closedSpace k (VecG k ω) bigonSphere o ![0, 1]) :=
      (weightedCylinderSum_ne_zero_iff k bigonSphere o ![0, 1] hb r.1 hr).1 fun h =>
        hv0 (LinearMap.congr_fun h _)
    obtain ⟨q, hq⟩ := exists_ne (0 : closedSpace k (VecG k ω) bigonSphere o ![0, 1])
    obtain ⟨q', rfl⟩ := Submodule.mkQ_surjective _ q
    obtain ⟨y, rfl⟩ := hπ.2 q'
    obtain ⟨t, ht⟩ := hline y
    refine hq ?_
    change φ y = 0
    rw [← hφA, ← ht, map_smul, hφv, h0, smul_zero, smul_zero]
  have hcard : (Nat.card G : k) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  have hA : ∀ g, A (b g) = (Nat.card G : k)⁻¹ • ∑ h, b h := fun g => by
    obtain ⟨t, ht⟩ := hline (b g)
    have h1 : (t * Nat.card G - 1) • φ (b 1) = 0 := by
      rw [sub_smul, one_smul, mul_smul, ← hφv, ← map_smul, ht, hφA, hφ, sub_self]
    have h2 := sub_eq_zero.1 ((smul_eq_zero.1 h1).resolve_right hne)
    rw [← ht, ← hsum, eq_inv_of_mul_eq_one_left h2]
  -- the components form a basis
  have hli : LinearIndependent k b := Fintype.linearIndependent_iff.2 fun c hc g => by
    have h := congrArg (p (lab g)) hc
    rw [map_sum, map_zero, Finset.sum_eq_single g (fun h _ hg => by
      rw [map_smul, hpi0 (fun e => hg (hlab e)), smul_zero]) fun h => absurd (Finset.mem_univ _) h,
      map_smul, hpi] at h
    exact (smul_eq_zero.1 h).resolve_right (hv g)
  let B := basisOfLinearIndependentOfCardEqFinrank hli
    ((Nat.card_eq_fintype_card.symm).trans
      (finrank_stateSpace_bigonSphere_vecG ω o ho0 ho3).symm)
  have hB : ∀ g, B g = b g := fun g => by
    rw [coe_basisOfLinearIndependentOfCardEqFinrank]
  refine ⟨B, fun g => ⟨p (lab g) v, (hB g).symm⟩, fun g h => ?_⟩
  have h1 : A (B g) = (Nat.card G : k)⁻¹ • ∑ h, B h := by
    rw [hB, hA]
    exact congrArg _ (Finset.sum_congr rfl fun h _ => (hB h).symm)
  change B.repr (A (B g)) h = _
  rw [h1, map_smul, map_sum, Finsupp.smul_apply, Finsupp.finsetSum_apply]
  simp only [Module.Basis.repr_self, Finsupp.single_apply, Finset.sum_ite_eq', Finset.mem_univ,
    if_true, smul_eq_mul, mul_one]

end StringNet
