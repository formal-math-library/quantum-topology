import Canon.Lemmas.StringNet.CylinderRange
import Canon.Lemmas.StringNet.LoopColourVecG
import Canon.Lemmas.TensorCat.VecG.ScalarDimSum

/-!
# The entries of the operator of the cylinder over the sphere with two vertices and two edges

For the graded vector spaces of a finite group the state space of that decomposition has one
line for every element `g`, the first edge labelled `g` and the second `g⁻¹`. A loop of degree
`s` around the vertex `0` moves the line of `g` to the line of `s⁻¹ * g`. The image of the
operator of the cylinder is fixed by these loops and keeps its class in the closed sphere, so
the operator takes every line to a vector with a non-zero component on every other line.

## Main results

* `StringNet.exists_loops_loopAt_labelIncl_bigonSphere`: a loop moves a line to a line.
* `StringNet.component_weightedCylinderSum_bigonSphere_vecG_ne_zero`: all entries are non-zero.
-/

namespace StringNet

universe u v

open CategoryTheory MonoidalCategory TensorCat TensorCat.VecG CombinatorialMapB
open scoped TensorProduct

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {G : Type v} [Group G] [Finite G]
  {ω : groupCohomology.mulCocycles₃ G kˣ} (o : Orientation bigonSphere)
  (ho0 : o.1 0 = true) (ho3 : o.1 3 = true)

include ho0 ho3 in
omit [IsAlgClosed k] [CharZero k] [Finite G] in
/-- A labelling of the two edges with a non-zero space of vertex colours has inverse degrees. -/
theorem classDeg_eq_inv_of_ne_zero (l : Fin 2 → SimpleClass (VecG k ω))
    (x : ⨂[k] f : Fin 2,
      (𝟙_ (VecG k ω) ⟶ boundaryWord bigonSphere o ![0, 1] (fun e => (l e).out) f))
    (hx : x ≠ 0) : classDeg k ω (l 1) = (classDeg k ω (l 0))⁻¹ := by
  classical
  by_contra hne
  have := fun X Y : VecG k ω => finite_hom X Y
  have h0 : Module.finrank k
      (⨂[k] f : Fin 2,
        (𝟙_ (VecG k ω) ⟶ boundaryWord bigonSphere o ![0, 1] (fun e => (l e).out) f)) = 0 := by
    rw [PiTensorProduct.finrank_eq_prod, Fin.prod_univ_two, finrank_unit_hom_boundaryWord]
    have hw : walk bigonSphere 0 = [0, 3] := by
      rw [walk_eq_iterate (n := 2) bigonSphere (by norm_num) (by decide) (by decide)]
      decide
    have he0 : bigonSphere.edge 0 = 0 := by decide
    have he3 : bigonSphere.edge 3 = 1 := by decide
    rw [if_neg, zero_mul]
    rw [Matrix.cons_val_zero, hw, List.map_cons, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_cons, List.prod_nil, mul_one, if_pos ho0, if_pos ho3, he0, he3]
    exact fun h => hne (eq_inv_of_mul_eq_one_right h)
  have := Module.finrank_zero_iff.1 h0
  exact hx (Subsingleton.elim _ _)

include ho0 ho3 in
/-- A loop of degree `s` around the vertex `0` takes the line of a labelling `l` into the line of
the labelling with the degrees `s⁻¹ * deg (l 0)` and `deg (l 1) * s`. -/
theorem exists_loops_loopAt_labelIncl_bigonSphere (r : SimpleClass (VecG k ω) → k)
    (hr : ∀ i, r i ≠ 0) (s : G) (l l' : Fin 2 → SimpleClass (VecG k ω))
    (h0 : classDeg k ω (l' 0) = s⁻¹ * classDeg k ω (l 0))
    (h1 : classDeg k ω (l' 1) = classDeg k ω (l 1) * s)
    (x : ⨂[k] f : Fin 2,
      (𝟙_ (VecG k ω) ⟶ boundaryWord bigonSphere o ![0, 1] (fun e => (l e).out) f)) :
    ∃ z, loops k bigonSphere o ![0, 1] (loopAt 0 (single k ω s))
        (weightedDualGraphMap k bigonSphere o ![0, 1] r
          (labelIncl k (VecG k ω) bigonSphere o ![0, 1] l x)) =
      weightedDualGraphMap k bigonSphere o ![0, 1] r
        (labelIncl k (VecG k ω) bigonSphere o ![0, 1] l' z) := by
  classical
  have : Finite (SimpleClass (VecG k ω)) := SimpleClass.finite_of_isFiniteAbelian k _
  let _ : Fintype (SimpleClass (VecG k ω)) := Fintype.ofFinite _
  let a : Fin 2 → VecG k ω := loopAt 0 (single k ω s)
  let X : Fin 2 → VecG k ω := fun e => (l e).out
  let y := loopsTensor k bigonSphere o ![0, 1] a X x
  have hw : (∏ᶠ e, r (l' e)) ≠ 0 := by
    rw [finprod_eq_prod_of_fintype]
    exact Finset.prod_ne_zero_iff.2 fun e _ => hr _
  refine ⟨((∏ᶠ e, r (l e)) * (∏ᶠ e, r (l' e))⁻¹ *
    ∏ e, PivotalCategoryB.scalarDim k (l' e).out) •
      project k bigonSphere o ![0, 1] (loopColour o a X) (fun e => (l' e).out) y, ?_⟩
  have h := (sum_prod_smul_graphClass_project k bigonSphere o ![0, 1] (by decide)
    (loopColour o a X) y).trans (graphClass_toMixedSpace_loopsTensor k bigonSphere o ![0, 1] a X x)
  rw [weightedDualGraphMap_labelIncl, weightedDualGraphMap_labelIncl, map_smul]
  refine (congrArg (fun q => (∏ᶠ e, r (l e)) • q)
    (h.symm.trans (Finset.sum_eq_single l' ?_ ?_))).trans ?_
  rotate_right
  · rw [map_smul, map_smul, smul_smul, smul_smul]
    congr 1
    field_simp
  · intro m _ hm
    have hb : ∀ v, Nonempty (a v ≅ single k ω (if v = 0 then s else 1)) := fun v => by
      by_cases hv : v = 0
      · rw [if_pos hv]
        exact ⟨eqToIso (loopAt_of_eq hv _)⟩
      · rw [if_neg hv]
        obtain ⟨u⟩ := nonempty_unit_iso_single (k := k) (ω := ω)
        exact ⟨eqToIso (loopAt_of_ne hv _) ≪≫ u⟩
    have hp0 : posDart bigonSphere o 0 = 0 := by
      have h := posDart_edge_of_pos bigonSphere o ho0
      rwa [show bigonSphere.edge 0 = 0 by decide] at h
    have hp1 : posDart bigonSphere o 1 = 3 := by
      have h := posDart_edge_of_pos bigonSphere o ho3
      rwa [show bigonSphere.edge 3 = 1 by decide] at h
    obtain ⟨e, he⟩ : ∃ e, classDeg k ω (m e) ≠ classDeg k ω (l' e) := by
      by_contra hall
      push Not at hall
      exact hm (funext fun e => (simpleClassEquiv k ω).symm.injective (hall e))
    rw [project_loopColour_eq_zero o ![0, 1] a X (fun v => if v = 0 then s else 1)
      (fun e => classDeg k ω (l e)) hb (fun e => nonempty_out_iso_single_classDeg (l e)) m
      (e := e) ?_, LinearMap.zero_apply, map_zero, map_zero, smul_zero]
    refine fun h => he (h.trans ?_)
    fin_cases e
    · rw [Fin.zero_eta, hp0, h0, if_pos (by decide), if_neg (by decide), mul_one]
    · rw [Fin.mk_one, hp1, h1, if_neg (by decide), if_pos (by decide), inv_one, one_mul]
  · exact fun h => absurd (Finset.mem_univ _) h

include ho0 ho3 in
/-- The operator of the cylinder over the sphere with two vertices joined by two edges takes a
non-zero vector with any labelling to a vector that has a non-zero component on every labelling
with inverse degrees on the two edges. -/
theorem component_weightedCylinderSum_bigonSphere_vecG_ne_zero
    (r : {r : SimpleClass (VecG k ω) → k //
      ∀ i, r i ^ 2 • 𝟙 (𝟙_ (VecG k ω)) = PivotalCategoryB.dim i.out})
    (l l' : Fin 2 → SimpleClass (VecG k ω))
    (hl' : classDeg k ω (l' 1) = (classDeg k ω (l' 0))⁻¹)
    (x : ⨂[k] f : Fin 2,
      (𝟙_ (VecG k ω) ⟶ boundaryWord bigonSphere o ![0, 1] (fun e => (l e).out) f))
    (hx : x ≠ 0) :
    DirectSum.component k (Fin 2 → SimpleClass (VecG k ω))
      (fun m => labelSpace k (VecG k ω) bigonSphere o ![0, 1] m) l'
      (weightedCylinderSum k bigonSphere o ![0, 1] r.1
        (labelIncl k (VecG k ω) bigonSphere o ![0, 1] l x)) ≠ 0 := by
  classical
  let _ : DecidableEq (Fin 2 → SimpleClass (VecG k ω)) := Classical.decEq _
  have hb : ∀ f, bigonSphere.face ((![0, 1] : Fin 2 → Fin 4) f) = f := by decide
  have hr : ∀ i, r.1 i ^ 2 = PivotalCategoryB.scalarDim k i.out := fun i =>
    sq_eq_scalarDim_of_smul_id_eq_dim k (r.2 i)
  have hr0 := ne_zero_of_sq_eq_scalarDim k r.1 hr
  let π := weightedDualGraphMap k (C := VecG k ω) bigonSphere o ![0, 1] r.1
  let A := weightedCylinderSum k (C := VecG k ω) bigonSphere o ![0, 1] r.1
  let P := (LinearEquiv.ofBijective π (bijective_weightedDualGraphMap k (C := VecG k ω)
    bigonSphere o ![0, 1] hb r.1 hr0))
  let φ := toClosed k (VecG k ω) bigonSphere o ![0, 1] ∘ₗ π
  let L := fun s : G => loops k bigonSphere o ![0, 1] (loopAt (0 : Fin 2) (single k ω s))
  let i := fun m : Fin 2 → SimpleClass (VecG k ω) =>
    labelIncl k (VecG k ω) bigonSphere o ![0, 1] m
  let c := fun m => DirectSum.component k (Fin 2 → SimpleClass (VecG k ω))
      (fun m => labelSpace k (VecG k ω) bigonSphere o ![0, 1] m) m
  have hdim : ∀ s : G, PivotalCategoryB.scalarDim k (single k ω s) = 1 := fun s => by
    obtain ⟨e⟩ := nonempty_out_simpleClassEquiv_iso k ω s
    rw [← PivotalCategoryB.scalarDim_eq_of_iso k e, VecG.scalarDim_out]
  -- the closed sphere does not see a loop around a vertex
  have hφL : ∀ s y, toClosed k (VecG k ω) bigonSphere o ![0, 1] (L s y) =
      toClosed k (VecG k ω) bigonSphere o ![0, 1] y := fun s y => by
    refine (Submodule.Quotient.eq _).2 (loopRelations_le_crossRelations k (VecG k ω) bigonSphere o
      ![0, 1] IsFusion.unit_end hb ?_)
    have h := loops_apply_sub_smul_mem k bigonSphere o ![0, 1] (0 : Fin 2) (single k ω s) y
    rwa [hdim, one_smul] at h
  -- the image of the operator is fixed by the loops
  have hfix : ∀ s y, L s (π (A y)) = π (A y) := fun s y => by
    have h : π ∘ₗ A = ([0, 1].map (plaquette k (C := VecG k ω) bigonSphere o ![0, 1])).prod ∘ₗ π :=
      weightedDualGraphMap_comp_weightedCylinderSum_eq_list_prod_plaquette_comp k bigonSphere o
        ![0, 1] hb r.1 hr [0, 1] (by decide) (by decide)
    have hy := LinearMap.congr_fun h y
    have hB : L s * plaquette k (C := VecG k ω) bigonSphere o ![0, 1] 0 =
        PivotalCategoryB.scalarDim k (single k ω s) • plaquette k bigonSphere o ![0, 1] 0 :=
      mul_loopProjector' k (fun X => loops k bigonSphere o ![0, 1] (loopAt (0 : Fin 2) X))
        (loops_loopAt_eq_finsum k bigonSphere o ![0, 1] hb 0)
        (loops_loopAt_mul k bigonSphere o ![0, 1] 0) _
    rw [hdim, one_smul] at hB
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      LinearMap.comp_apply, Module.End.mul_apply] at hy
    rw [hy]
    exact LinearMap.congr_fun hB _
  -- a loop moves a summand to a summand
  have hmove : ∀ s m m', classDeg k ω (m' 0) = s⁻¹ * classDeg k ω (m 0) →
      classDeg k ω (m' 1) = classDeg k ω (m 1) * s → ∀ z, ∃ z', L s (π (i m z)) = π (i m' z') :=
    fun s m m' h0 h1 z =>
      exists_loops_loopAt_labelIncl_bigonSphere o ho0 ho3 r.1 hr0 s m m' h0 h1 z
  -- the class in the closed sphere does not vanish on a summand
  have hne : ∀ m (z : labelSpace k (VecG k ω) bigonSphere o ![0, 1] m), z ≠ 0 → φ (i m z) ≠ 0 := by
    intro m z hz hφz
    have hnt : Nontrivial (closedSpace k (VecG k ω) bigonSphere o ![0, 1]) := by
      refine (weightedCylinderSum_ne_zero_iff k bigonSphere o ![0, 1] hb r.1 hr).1 fun h0 => ?_
      have h1 := finrank_range_cylinderStateSum_bigonSphere k o ho0 ho3 r
      rw [h0, LinearMap.range_zero, finrank_bot] at h1
      exact zero_ne_one h1
    have hall : φ = 0 := by
      refine DirectSum.linearMap_ext k fun n => LinearMap.ext fun w => ?_
      change φ (i n w) = 0
      by_cases hw : w = 0
      · rw [hw, map_zero, map_zero]
      have hm := classDeg_eq_inv_of_ne_zero o ho0 ho3 m z hz
      have hn := classDeg_eq_inv_of_ne_zero o ho0 ho3 n w hw
      obtain ⟨w', hw'⟩ := hmove (classDeg k ω (n 0) * (classDeg k ω (m 0))⁻¹) n m
        (by group) (by rw [hm, hn]; group) w
      have h1 : φ (i n w) = φ (i m w') :=
        (hφL _ _).symm.trans (congrArg (toClosed k (VecG k ω) bigonSphere o ![0, 1]) hw')
      have := fun X Y : VecG k ω => finite_hom X Y
      obtain ⟨d, hd⟩ : ∃ d : k, d • z = w' :=
        (finrank_eq_one_iff_of_nonzero' (V := ⨂[k] f : Fin 2, (𝟙_ (VecG k ω) ⟶
            boundaryWord bigonSphere o ![0, 1] (fun e => (m e).out) f)) z hz).1
          (le_antisymm (finrank_vertexColours_vecG_le_one o ![0, 1] m)
            (Module.finrank_pos_iff_exists_ne_zero.2 ⟨z, hz⟩)) w'
      subst hd
      rw [h1, map_smul, map_smul, hφz, smul_zero]
    obtain ⟨q, hq⟩ := exists_ne (0 : closedSpace k (VecG k ω) bigonSphere o ![0, 1])
    obtain ⟨q', rfl⟩ := Submodule.mkQ_surjective _ q
    obtain ⟨q'', rfl⟩ := P.surjective q'
    exact hq (LinearMap.congr_fun hall q'')
  intro hzero
  -- the image is not zero, so one of its components is not zero
  have hA : A (i l x) ≠ 0 := fun h => hne l x hx <| by
    rw [← LinearMap.congr_fun (toClosed_comp_weightedDualGraphMap_comp_weightedCylinderSum k
      bigonSphere o ![0, 1] hb r.1 hr) (i l x)]
    change φ (A (i l x)) = 0
    rw [h, map_zero]
  obtain ⟨m, hm⟩ : ∃ m, c m (A (i l x)) ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hA (DirectSum.ext_component k hall)
  have hflat := classDeg_eq_inv_of_ne_zero o ho0 ho3 m _ hm
  set s := classDeg k ω (m 0) * (classDeg k ω (l' 0))⁻¹ with hs
  -- the component at `l'` of the image of a loop depends on the component at `m` only
  let T := c l' ∘ₗ P.symm.toLinearMap ∘ₗ L s ∘ₗ π
  have hT : T = T ∘ₗ i m ∘ₗ c m := by
    refine DirectSum.linearMap_ext k fun n => LinearMap.ext fun w => ?_
    change T (i n w) = T (i m (c m (i n w)))
    by_cases hnm : n = m
    · subst hnm
      exact congrArg (fun q => T (i n q)) (DirectSum.component.lof_self k n w).symm
    · have h0 : c m (i n w) = 0 :=
        (DirectSum.component.of (R := k) (i := m) (j := n) (b := w)).trans (dif_neg hnm)
      rw [h0, map_zero, map_zero]
      let n' : Fin 2 → SimpleClass (VecG k ω) :=
        ![simpleClassEquiv k ω (s⁻¹ * classDeg k ω (n 0)),
          simpleClassEquiv k ω (classDeg k ω (n 1) * s)]
      obtain ⟨w', hw'⟩ := hmove s n n' (classDeg_simpleClassEquiv _)
        (classDeg_simpleClassEquiv _) w
      have hne' : n' ≠ l' := fun h => hnm <| funext fun e => by
        refine (simpleClassEquiv k ω).symm.injective ?_
        fin_cases e
        · have h2 : s⁻¹ * classDeg k ω (n 0) = classDeg k ω (l' 0) :=
            (classDeg_simpleClassEquiv _).symm.trans (congrArg (classDeg k ω) (congrFun h 0))
          rw [hs] at h2
          change classDeg k ω (n 0) = classDeg k ω (m 0)
          rw [inv_mul_eq_iff_eq_mul] at h2
          rw [h2]; group
        · have h2 : classDeg k ω (n 1) * s = classDeg k ω (l' 1) :=
            (classDeg_simpleClassEquiv _).symm.trans (congrArg (classDeg k ω) (congrFun h 1))
          rw [hs, hl', ← eq_mul_inv_iff_mul_eq] at h2
          change classDeg k ω (n 1) = classDeg k ω (m 1)
          rw [h2, hflat]; group
      change c l' (P.symm (L s (π (i n w)))) = 0
      rw [hw', show P.symm (π (i n' w')) = i n' w' from P.symm_apply_apply _]
      exact (DirectSum.component.of (R := k) (i := l') (j := n') (b := w')).trans (dif_neg hne')
  obtain ⟨z, hz⟩ := hmove s m l' (by rw [hs]; group) (by rw [hflat, hs, hl']; group)
    (c m (A (i l x)))
  have hz0 : z = 0 := by
    have h1 : T (A (i l x)) = 0 := by
      change c l' (P.symm (L s (π (A (i l x))))) = 0
      rw [hfix, show P.symm (π (A (i l x))) = A (i l x) from P.symm_apply_apply _]
      exact hzero
    rw [hT] at h1
    change c l' (P.symm (L s (π (i m (c m (A (i l x))))))) = 0 at h1
    rw [hz, show P.symm (π (i l' z)) = i l' z from P.symm_apply_apply _] at h1
    exact (DirectSum.component.lof_self k l' z).symm.trans h1
  refine hne m _ hm ?_
  refine (hφL s _).symm.trans ?_
  rw [hz, hz0, map_zero, map_zero, map_zero]

end StringNet
