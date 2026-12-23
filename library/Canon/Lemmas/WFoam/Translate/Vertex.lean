import Canon.Lemmas.WFoam.Eval.Standard
import Canon.Lemmas.WFoam.Structure.ArrowsTo
import Canon.Lemmas.WFoam.StrandMap.CableTree
import Canon.Lemmas.WFoam.Structure.Adjoint
import Canon.Lemmas.WFoam.Weight.Detect

/-!
# R4 and unitarity for a vertex value

For the series `V = e^b e^{uD}` on two strands, `D` a tuple of Lie series, the R4 equation says
that `e^D (x + y) = ch(y, x)` and unitarity says that the wheels of `2 b - j(e^D)` vanish, which
is a condition on the sums over rotations of the coefficients in the degrees `≥ 2`
(Bar-Natan–Dancso II, Section 4.5).

## Main results

* `WFoamB.ArrowAlgebra.wheelSum_mk_eq_zero_iff`: the kernel of `ι`.
* `WFoamB.ArrowAlgebra.r4_exp_wheelSum_mul_exp_treeSeries_iff`: the R4 equation.
* `WFoamB.ArrowAlgebra.mul_adjoint_eq_one_iff`: unitarity.
* `WFoamB.ArrowAlgebra.isVertexSeries_iff`: both.
-/

open GradedCompletion (component exp log)
open FreeAlgebra (gradedPart)
open KV KV.Ass

namespace WFoamB

namespace StrandWords

variable {n : ℕ} {K : Type*} [Field K]

theorem treeMap_ι (i j : Fin n) :
    treeMap K j (FreeAlgebra.ι K i) = ArrowAlgebra.of K (StrandDiagram.arrow i j) := by
  rw [← tree_singleton, ← treeMap_basis, FreeAlgebra.basisFreeMonoid_apply,
    FreeMonoid.ofList_singleton, FreeMonoid.lift_eval_of]

/-- The trees of a tangential derivation are `u(D, 0)`. -/
theorem treeSeries_coe (D : tder K n) :
    treeSeries (D : Fin n → Ass K (Fin n)) = ArrowAlgebra.upper D 0 := by
  rw [← treeSeries_eq_upper]
  congr 1
  funext j
  simp

/-- The wheel with one tail vanishes, by RI. -/
theorem wheelClass_singleton (i : Fin n) : wheelClass K [i] = 0 := by
  have h := cls_ri (K := K) (1 : WordAlg K n) 1 i 0
  have e := wheelWord_eq (K := K) (u := []) (a := 0) (List.nodup_singleton 0) fun _ => i
  rw [List.nil_append, List.map_singleton, wheelWord, tailProd_nil, comb_nil, heads_gen, br] at e
  rw [← e, one_mul]
  simpa [mul_assoc] using h

/-- A series is determined by its value at the arrows to a further strand and its constant
term. -/
theorem eq_of_evalGen_arrowsTo_eq {f g : Ass K (Fin n)} (h0 : coeff [] f = coeff [] g)
    (h : Ass.evalGen (arrowsTo K) f = Ass.evalGen (arrowsTo K) g) : f = g := by
  rw [← sub_eq_zero]
  have hfg : Ass.evalGen (arrowsTo K) (f - g) = 0 := by rw [map_sub, h, sub_self]
  rw [← treeSeries_single_last_eq_evalGen] at hfg
  refine GradedCompletion.ext fun d => ?_
  rw [map_zero]
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact component_zero_eq_zero_iff.2 (by rw [map_sub, h0, sub_self])
  have hc := congrArg (component (ArrowAlgebra.degreePart K (n + 1)) d) hfg
  rw [map_zero, component_treeSeries, Finset.sum_eq_single (Fin.last n)
    (fun j _ hj => by rw [Pi.single_eq_of_ne hj, map_zero, map_zero])
    (fun h => absurd (Finset.mem_univ _) h), Pi.single_eq_same, component_subst_forgetLast] at hc
  set q := component (gradedPart K (Fin n)) d (f - g)
  have hq : (FreeAlgebra.basisFreeMonoid K (Fin (n + 1))).repr
      (renameLetters K Fin.castSucc q) 1 = 0 :=
    FreeAlgebra.repr_eq_zero_of_mem_gradedPart
      (renameLetters_mem_gradedPart _ (component_mem d _)) (by simpa using hd.ne)
  have hz := ArrowAlgebra.eq_zero_of_sum_treeMap_add_wheelMap_eq_zero
    (a := Pi.single (Fin.last n) (renameLetters K Fin.castSucc q)) (f := 0)
    (fun j => by
      rcases eq_or_ne j (Fin.last n) with rfl | hj
      · rw [Pi.single_eq_same]; exact hq
      · rw [Pi.single_eq_of_ne hj, map_zero, Finsupp.zero_apply])
    (by rw [map_zero, Finsupp.zero_apply])
    (by
      rw [map_zero, add_zero, Finset.sum_eq_single (Fin.last n)
        (fun j _ hj => by rw [Pi.single_eq_of_ne hj, map_zero])
        (fun h => absurd (Finset.mem_univ _) h), Pi.single_eq_same]
      exact hc) (Fin.last n)
  rw [Pi.single_eq_same] at hz
  have e : (FreeAlgebra.lift K (Fin.lastCases 0 (FreeAlgebra.ι K))).comp
      (renameLetters K (Fin.castSucc (n := n))) = AlgHom.id K (FreeAlgebra K (Fin n)) :=
    FreeAlgebra.hom_ext (funext fun i => by simp [renameLetters])
  have := AlgHom.congr_fun e q
  rw [AlgHom.comp_apply, hz, map_zero, AlgHom.id_apply] at this
  exact this.symm

end StrandWords

namespace ArrowAlgebra

open StrandWords

variable {K : Type*} [Field K] [CharZero K]

/-- The wheels of degree `d` of a series vanish when `d ≤ 1` or the sums over rotations of its
coefficients of degree `d` vanish. -/
theorem component_wheelSum_mk_eq_zero {n : ℕ} (f : Ass K (Fin n)) (d : ℕ)
    (h : 2 ≤ d → ∀ w : Fin d → Fin n,
      ∑ r ∈ Finset.range d, coeff ((List.ofFn w).rotate r) f = 0) :
    component (degreePart K n) d (wheelsOfTr (tr.mk f)) = 0 := by
  rcases Nat.lt_or_ge d 2 with hd | hd
  · rw [component_wheelSum, map_eq_sum_repr _ (component_mem d f)]
    refine Finset.sum_eq_zero fun v _ => ?_
    rw [wheelMap_basis]
    have hz : wheelClass K (List.ofFn v) = 0 := by
      rcases d with _ | _ | d
      · simp [wheelClass, StrandDiagram.wheelTerms]
      · exact wheelClass_singleton _
      · omega
    rw [hz, smul_zero]
  · refine (GradedCompletion.component_mk _ d).trans ?_
    rw [LinearMap.pi_apply, LinearMap.sum_apply, AddSubmonoidClass.coe_finsetSum]
    refine Finset.sum_eq_zero fun w _ => ?_
    rw [LinearMap.smulRight_apply, LinearMap.smul_apply, LinearMap.sum_apply, h hd w, smul_zero,
      zero_smul, Submodule.coe_zero]

/-- The wheels of a series vanish exactly when the sums over rotations of its coefficients
vanish in the degrees `≥ 2`. -/
theorem wheelSum_mk_eq_zero_iff {n : ℕ} (f : Ass K (Fin n)) :
    wheelsOfTr (tr.mk f) = (0 : Series K n) ↔ ∀ w : List (Fin n), 2 ≤ w.length →
      ∑ r ∈ Finset.range w.length, coeff (w.rotate r) f = 0 := by
  constructor
  · intro h
    refine (eq_zero_of_upper_add_wheelSum_eq_zero (D := 0) (α := 0) (f := f) ?_).2.2
    rw [h, add_zero, ← treeSeries_coe]
    exact map_zero treeSeries
  · intro h
    refine GradedCompletion.ext fun d => ?_
    rw [map_zero]
    exact component_wheelSum_mk_eq_zero f d fun hd w => by
      simpa [List.length_ofFn] using h (List.ofFn w) (by rwa [List.length_ofFn])

omit [CharZero K] in
/-- The arrow from the first to the second strand, placed, is an arrow to the last of three. -/
theorem placeSeries_arrowSeries (f : Fin 2 → Fin 3) (hf : Function.Injective f) (i : Fin 2)
    (h0 : f 0 = i.castSucc) (h1 : f 1 = Fin.last 2) :
    placeSeries K f hf (arrowSeries K) = Ass.evalGen (arrowsTo K) (Ass.gen i) := by
  rw [Ass.evalGen_gen]
  refine GradedCompletion.ext fun d => ?_
  rw [component_placeSeries, arrowSeries, GradedCompletion.component_ofHomogeneous,
    GradedCompletion.component_ofHomogeneous]
  split_ifs
  · rw [coe_homogeneous (by decide), ← treeMap_ι, placeHom_treeMap, renameLetters,
      FreeAlgebra.lift_ι_apply, h0, h1]
    rfl
  · exact map_zero _

omit [CharZero K] in
/-- The arrow with its foot doubled is the sum of the arrows to the last of three strands. -/
theorem cableSeries_arrowSeries :
    cableSeries K ![0, 0, 1] (arrowSeries K) =
      Ass.evalGen (arrowsTo K) (Ass.gen 0 + Ass.gen 1) := by
  rw [map_add, Ass.evalGen_gen, Ass.evalGen_gen]
  refine GradedCompletion.ext fun d => ?_
  rw [map_add, component_cableSeries, arrowSeries, GradedCompletion.component_ofHomogeneous,
    GradedCompletion.component_ofHomogeneous, GradedCompletion.component_ofHomogeneous]
  split_ifs
  · rw [coe_homogeneous (by decide), cable_arrow]
    change _ = treeMap K (Fin.last 2) (FreeAlgebra.ι K (0 : Fin 2).castSucc) +
      treeMap K (Fin.last 2) (FreeAlgebra.ι K (1 : Fin 2).castSucc)
    rw [treeMap_ι, treeMap_ι]
    simp [Finset.sum_filter, Fin.sum_univ_three]
  · simp

/-- **R4.** For `V = e^b e^{uD}` the R4 equation says that `e^D (x + y) = ch(y, x)`. -/
theorem r4_exp_wheelSum_mul_exp_treeSeries_iff {a : Fin 2 → Ass K (Fin 2)}
    (ha : ∀ k, a k ∈ lie K (Fin 2)) (b : tr K (Fin 2)) :
    placeSeries K ![0, 1] (by decide) (exp (wheelsOfTr b) * exp (treeSeries a)) *
        cableSeries K ![0, 0, 1] (crossingSeries K true) =
      placeSeries K ![1, 2] (by decide) (crossingSeries K true) *
        placeSeries K ![0, 2] (by decide) (crossingSeries K true) *
          placeSeries K (![0, 1] : Fin 2 → Fin 3) (by decide)
            (exp (wheelsOfTr b) * exp (treeSeries a)) ↔
      tanExp a (Ass.gen 0 + Ass.gen 1) = ch (Ass.gen 1) (Ass.gen 0) := by
  set V := exp (wheelsOfTr b) * exp (treeSeries a)
  have hp : placeSeries K (![0, 1] : Fin 2 → Fin 3) (by decide) V =
      placeSeries K Fin.castSucc (Fin.castSucc_injective 2) V :=
    placeSeries_congr _ (funext fun i => by fin_cases i <;> rfl) V
  have hV : component (degreePart K 3) 0
      (placeSeries K Fin.castSucc (Fin.castSucc_injective 2) V) = 1 := by
    rw [component_placeSeries, GradedCompletion.component_zero_mul,
      GradedCompletion.component_zero_exp, GradedCompletion.component_zero_exp, one_mul, map_one]
  have hunit := GradedCompletion.isUnit_of_component_zero_eq_one _ hV
  have e1 : placeSeries K (![1, 2] : Fin 2 → Fin 3) (by decide) (crossingSeries K true) =
      Ass.evalGen (arrowsTo K) (exp (Ass.gen 1)) := by
    rw [Ass.evalGen_exp, ← placeSeries_arrowSeries ![1, 2] (by decide) 1 rfl rfl]
    exact GradedCompletion.map_exp _ _ _
  have e2 : placeSeries K (![0, 2] : Fin 2 → Fin 3) (by decide) (crossingSeries K true) =
      Ass.evalGen (arrowsTo K) (exp (Ass.gen 0)) := by
    rw [Ass.evalGen_exp, ← placeSeries_arrowSeries ![0, 2] (by decide) 0 rfl rfl]
    exact GradedCompletion.map_exp _ _ _
  have e3 : cableSeries K (![0, 0, 1] : Fin 3 → Fin 2) (crossingSeries K true) =
      Ass.evalGen (arrowsTo K) (exp (Ass.gen 0 + Ass.gen 1)) := by
    rw [Ass.evalGen_exp, ← cableSeries_arrowSeries]
    exact GradedCompletion.map_exp _ _ _
  have h0 : ∀ i : Fin 2, coeff [] (Ass.gen i : Ass K (Fin 2)) = 0 := fun i => by simp [coeff_gen]
  have h01 : coeff [] (Ass.gen 0 + Ass.gen 1 : Ass K (Fin 2)) = 0 := by
    rw [map_add, h0, h0, add_zero]
  have hT := isFilteredAlgHom_tanExp (K := K) a
  rw [hp, e1, e2, e3, ← map_mul, placeSeries_vertex_mul_evalGen ha, hunit.mul_left_inj,
    hT.map_exp h01, ← exp_ch]
  constructor
  · intro h
    have h1 : ∀ z : Ass K (Fin 2), coeff [] (exp z) = 1 := fun z => by
      have e := coeff_one (K := K) ([] : List (Fin 2))
      rw [if_pos rfl, coeff_eq_repr_component] at e
      rw [coeff_eq_repr_component]
      simp only [List.length_nil, GradedCompletion.component_zero_exp,
        GradedCompletion.component_one, if_pos] at e ⊢
      exact e
    have h' := eq_of_evalGen_arrowsTo_eq ((h1 _).trans (h1 _).symm) h
    have hl := congrArg log h'
    rwa [GradedCompletion.log_exp (component_zero_eq_zero_iff.2 (hT.coeff_nil h01)),
      GradedCompletion.log_exp (component_zero_eq_zero_iff.2 (coeff_nil_ch _ _))] at hl
  · intro h
    rw [h]

/-- **Unitarity.** For `V = e^b e^{uD}` it says that the wheels of `2 b - j(e^D)` vanish. -/
theorem mul_adjoint_eq_one_iff {n : ℕ} {a : Fin n → Ass K (Fin n)}
    (ha : ∀ k, a k ∈ lie K (Fin n)) (b : tr K (Fin n)) :
    exp (wheelsOfTr b) * exp (treeSeries a) * switchSeries K (fun _ => true)
        (tailSignSeries K (fun _ => true) (exp (wheelsOfTr b) * exp (treeSeries a))) = 1 ↔
      wheelsOfTr ((2 : K) • b - jac a) = (0 : Series K n) := by
  change exp (wheelsOfTr b) * exp (treeSeries a) *
    adjointSeries K (exp (wheelsOfTr b) * exp (treeSeries a)) = 1 ↔ _
  rw [vertex_mul_adjointSeries ha]
  constructor
  · intro h
    have h' := congrArg log h
    rwa [GradedCompletion.log_exp (GradedCompletion.mem_degreeGE.1
      (wheelSum_mem_degreeGE_one _) 0 Nat.one_pos), GradedCompletion.log_one] at h'
  · intro h
    rw [h, GradedCompletion.exp_zero]

/-- The series `e^b e^{uD}` is the value of a vertex exactly when `e^D (x + y) = ch(y, x)` and
the wheels of `2 b - j(e^D)` vanish. -/
theorem isVertexSeries_iff {a : Fin 2 → Ass K (Fin 2)}
    (ha : ∀ k, a k ∈ lie K (Fin 2)) (b : tr K (Fin 2)) :
    IsVertexSeries (exp (wheelsOfTr b) * exp (treeSeries a) : Series K 2) ↔
      tanExp a (Ass.gen 0 + Ass.gen 1) = ch (Ass.gen 1) (Ass.gen 0) ∧
        wheelsOfTr ((2 : K) • b - jac a) = (0 : Series K 2) :=
  ⟨fun h => ⟨(r4_exp_wheelSum_mul_exp_treeSeries_iff ha b).1 h.r4,
      (mul_adjoint_eq_one_iff ha b).1 h.unitary⟩,
    fun h => ⟨by rw [GradedCompletion.component_zero_mul, GradedCompletion.component_zero_exp,
        GradedCompletion.component_zero_exp, one_mul],
      (r4_exp_wheelSum_mul_exp_treeSeries_iff ha b).2 h.1,
      (mul_adjoint_eq_one_iff ha b).2 h.2⟩⟩

end ArrowAlgebra

end WFoamB
