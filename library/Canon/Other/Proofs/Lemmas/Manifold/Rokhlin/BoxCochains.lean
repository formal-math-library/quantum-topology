import Canon.Other.Proofs.Lemmas.Manifold.Cup.Evaluation
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.CubeChain
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.SmallChains

/-!
# Cochains crossing the centre of a cube

The coboundary of the step of one coordinate at the centre of the cube is a one-cocycle that counts
the crossings of a hyperplane. The product of all of them is one on the fundamental chain of the
cube and on its subdivisions. In dimension four it is the cup product of the cocycle of the plane
through the centre along the last two coordinates with that of the plane along the first two.

## Main results

* `Canon.BoxCochain.evalChain_crossing_cubeChain`
* `Canon.BoxCochain.pairCochain_mem_relativeTwoCocycles`
* `Canon.BoxCochain.cupEvaluation_iterate_subdivideChain_cubeChain`
-/

noncomputable section

open Set

namespace Canon.BoxCochain

variable {N n : ℕ}

/-- The step at the centre of the cube. -/
def step (t : ℝ) : ℝ :=
  if 1 / 2 < t then 1 else 0

theorem step_eq_of_lt {s t : ℝ} (hs : s < 1 / 2) (ht : t < 1 / 2) : step s = step t := by
  rw [step, step, if_neg hs.le.not_gt, if_neg ht.le.not_gt]

theorem step_eq_of_gt {s t : ℝ} (hs : 1 / 2 < s) (ht : 1 / 2 < t) : step s = step t := by
  rw [step, step, if_pos hs, if_pos ht]

@[simp]
theorem step_zero : step 0 = 0 := by norm_num [step]

@[simp]
theorem step_one : step 1 = 1 := by norm_num [step]

/-- The coordinate `j` lies on one side of the centre along the simplex `σ`. -/
def IsBeside (σ : SingularSimplex (Fin N → ℝ) n) (j : Fin N) : Prop :=
  (∀ t, σ t j < 1 / 2) ∨ ∀ t, 1 / 2 < σ t j

theorem IsBeside.step_eq {σ : SingularSimplex (Fin N → ℝ) n} {j : Fin N} (h : IsBeside σ j)
    (s t : stdSimplex ℝ (Fin (n + 1))) : step (σ s j) = step (σ t j) :=
  h.elim (fun h => step_eq_of_lt (h s) (h t)) fun h => step_eq_of_gt (h s) (h t)

/-- The product over the edges of a simplex of the jumps of the step of the coordinate with the
number of the edge. -/
def crossing (N : ℕ) (σ : SingularSimplex (Fin N → ℝ) N) : ℝ :=
  ∏ j : Fin N, (step (σ (simplexVertex j.succ) j) - step (σ (simplexVertex j.castSucc) j))

theorem crossing_eq_zero {σ : SingularSimplex (Fin N → ℝ) N} {j : Fin N} (h : IsBeside σ j) :
    crossing N σ = 0 :=
  Finset.prod_eq_zero (Finset.mem_univ j) (sub_eq_zero.2 (h.step_eq _ _))

/-- The crossing of a simplex of the prism over a simplex. -/
theorem crossing_consMap_prismSimplex (τ : SingularSimplex (Fin N → ℝ) N) (i : Fin (N + 1)) :
    crossing (N + 1) ((consMap N).comp (prismSimplex τ
        (FiniteGauge.prismVertices (levelVertices 0 N) (levelVertices 1 N) i))) =
      if i = 0 then crossing N τ else 0 := by
  have hv : ∀ j : Fin (N + 2), ((consMap N).comp (prismSimplex τ
      (FiniteGauge.prismVertices (levelVertices 0 N) (levelVertices 1 N) i))) (simplexVertex j) =
        Fin.cons ((FiniteGauge.prismVertices (levelVertices 0 N) (levelVertices 1 N) i j).2)
          (τ (FiniteGauge.prismVertices (levelVertices 0 N) (levelVertices 1 N) i j).1) :=
            fun j => by
    simp only [ContinuousMap.comp_apply, prismSimplex, ContinuousMap.prod_eval,
      affineSimplex_vertex, Function.comp_apply, straightSimplex_apply]
    simp [consMap, simplexVertex, Pi.single_apply]
  simp only [crossing, Fin.prod_univ_succ, hv, Fin.cons_zero, Fin.cons_succ]
  have hzero : ∀ {k : Fin (N + 2)} (hk : (k : ℕ) ≤ i),
      FiniteGauge.prismVertices (levelVertices 0 N) (levelVertices 1 N) i k =
        (simplexVertex ⟨k, hk.trans_lt i.isLt⟩, 0) := fun hk => dif_pos hk
  by_cases hi : i = 0
  · subst hi
    rw [if_pos rfl]
    simp [FiniteGauge.prismVertices, levelVertices]
    exact Finset.prod_congr rfl fun x _ => rfl
  · rw [if_neg hi, hzero (k := Fin.succ 0) (by
      have := Fin.val_ne_of_ne hi
      simp only [Fin.val_succ, Fin.val_zero] at this ⊢
      omega), hzero (k := Fin.castSucc 0) (by simp)]
    simp

/-- The crossing of the fundamental chain of the cube is one. -/
theorem evalChain_crossing_cubeChain : ∀ N, evalChain (crossing N) (cubeChain N) = 1
  | 0 => by simp [cubeChain, crossing]
  | N + 1 => by
    have key : ((evalChain (crossing (N + 1))).comp ((pushChain (consMap N) (N + 1)).comp
        (prismChain (Fin N → ℝ) 1 N))) = evalChain (crossing N) :=
      singularChains_addHom_ext fun τ => by
        simp only [AddMonoidHom.comp_apply, prismChain_toChain, FiniteGauge.prismSum, map_sum,
          map_zsmul, pushChain_toChain, evalChain_toChain, crossing_consMap_prismSimplex]
        simp
    rw [cubeChain]
    exact (DFunLike.congr_fun key (cubeChain N)).trans (evalChain_crossing_cubeChain N)

/-- The cocycle of the coordinate plane through the centre on which the coordinates `i` and `j`
are those of the centre: the product of the jumps of their steps. -/
def pairCochain (i j : Fin N) (σ : SingularSimplex (Fin N → ℝ) 2) : ℝ :=
  (step (σ (simplexVertex 1) i) - step (σ (simplexVertex 0) i)) *
    (step (σ (simplexVertex 2) j) - step (σ (simplexVertex 1) j))

theorem pairCochain_eq_zero_left {i : Fin N} (j : Fin N) {σ : SingularSimplex (Fin N → ℝ) 2}
    (h : IsBeside σ i) : pairCochain i j σ = 0 := by
  rw [pairCochain, h.step_eq (simplexVertex 1) (simplexVertex 0), sub_self, zero_mul]

theorem pairCochain_eq_zero_right (i : Fin N) {j : Fin N} {σ : SingularSimplex (Fin N → ℝ) 2}
    (h : IsBeside σ j) : pairCochain i j σ = 0 := by
  rw [pairCochain, h.step_eq (simplexVertex 2) (simplexVertex 1), sub_self, mul_zero]

theorem pairCochain_mem_relativeTwoCocycles (i j : Fin N) :
    pairCochain i j ∈ relativeTwoCocycles (∅ : Set (Fin N → ℝ)) := by
  refine ⟨fun τ => ?_, fun σ hσ => absurd (hσ ⟨simplexVertex 0, rfl⟩) (notMem_empty _)⟩
  have h : ∀ (f : Fin 4) (k : Fin 3),
      (τ.face f) (simplexVertex k) = τ (simplexVertex (f.succAbove k)) := fun f k =>
    congrArg τ (stdSimplex.map_vertex f.succAbove k)
  simp only [Fin.sum_univ_four, pairCochain, h]
  norm_num [Fin.succAbove, Fin.lt_def, show Fin.succ (2 : Fin 3) = 3 from rfl,
    show Fin.castSucc (2 : Fin 3) = 2 from rfl]
  ring

theorem cupTwoTwo_pairCochain (σ : SingularSimplex (Fin 4 → ℝ) 4) :
    cupTwoTwo (pairCochain 0 1) (pairCochain 2 3) σ = crossing 4 σ := by
  have h : ∀ (f : Fin 3 → Fin 5) (k : Fin 3),
      (σ.restrictVertices f) (simplexVertex k) = σ (simplexVertex (f k)) := fun f k =>
    congrArg σ (stdSimplex.map_vertex f k)
  simp only [cupTwoTwo, pairCochain, h, crossing, Fin.prod_univ_four]
  simp
  ring

theorem cupEvaluation_pairCochain (c : singularChains (Fin 4 → ℝ) 4) :
    cupEvaluation c (pairCochain 0 1) (pairCochain 2 3) = evalChain (crossing 4) c := by
  show evalChain (cupTwoTwo _ _) c = _
  rw [funext cupTwoTwo_pairCochain]

/-- On a subdivided chain of the cube the product of the cocycles of the two planes is one. -/
theorem cupEvaluation_iterate_subdivideChain_cubeChain (r : ℕ) :
    cupEvaluation ((subdivideChain (Fin 4 → ℝ) 4)^[r] (cubeChain 4))
      (pairCochain 0 1) (pairCochain 2 3) = 1 := by
  induction r with
  | zero => rw [Function.iterate_zero_apply, cupEvaluation_pairCochain,
      evalChain_crossing_cubeChain]
  | succ r ih =>
    have h := congrArg (fun c => cupEvaluation c (pairCochain 0 1) (pairCochain 2 3))
      (singularBoundary_chainHomotopy (k := 3)
        ((subdivideChain (Fin 4 → ℝ) 4)^[r] (cubeChain 4)))
    replace h : _ = _ := (cupEvaluation_add _ _ _ _).symm.trans h
    rw [cupEvaluation_singularBoundary (pairCochain_mem_relativeTwoCocycles 0 1)
      (pairCochain_mem_relativeTwoCocycles 2 3)] at h
    have hz : cupEvaluation (chainHomotopy (Fin 4 → ℝ) 3 (singularBoundary (Fin 4 → ℝ) 3
        ((subdivideChain (Fin 4 → ℝ) 4)^[r] (cubeChain 4))))
        (pairCochain 0 1) (pairCochain 2 3) = 0 := by
      let H : AddSubgroup (singularChains (Fin 4 → ℝ) 3) :=
        AddSubgroup.comap ((evalChain (crossing 4)).comp (chainHomotopy (Fin 4 → ℝ) 3)) ⊥
      have hside : ∀ i : Fin 4, ∀ ε : ℝ, ε = 0 ∨ ε = 1 → ∀ e : singularChains (Fin 3 → ℝ) 3,
          pushChain (facetMap 3 i ε) 3 e ∈ H := fun i ε hε e => by
        show evalChain (crossing 4) (chainHomotopy _ 3 (pushChain (facetMap 3 i ε) 3 e)) ∈
          (⊥ : AddSubgroup ℝ)
        rw [chainHomotopy_pushChain, AddSubgroup.mem_bot]
        refine DFunLike.congr_fun (singularChains_addHom_ext
          (f := (evalChain (crossing 4)).comp (pushChain (facetMap 3 i ε) 4)) (g := 0)
            fun σ => ?_) _
        rw [AddMonoidHom.comp_apply, pushChain_toChain, evalChain_toChain]
        refine crossing_eq_zero (j := i) ?_
        rcases hε with rfl | rfl
        · exact Or.inl fun t => by simp [facetMap]
        · exact Or.inr fun t => by simp [facetMap]; norm_num
      have hpush : ∀ (r : ℕ) (f : C(Fin 3 → ℝ, Fin 4 → ℝ)) (e : singularChains (Fin 3 → ℝ) 3),
          (subdivideChain (Fin 4 → ℝ) 3)^[r] (pushChain f 3 e) =
            pushChain f 3 ((subdivideChain (Fin 3 → ℝ) 3)^[r] e) := fun r f e => by
        induction r with
        | zero => rfl
        | succ r hr =>
          rw [Function.iterate_succ_apply', hr, Function.iterate_succ_apply',
            subdivideChain_pushChain]
      have hb : singularBoundary (Fin 4 → ℝ) 3
          ((subdivideChain (Fin 4 → ℝ) 4)^[r] (cubeChain 4)) ∈ H := by
        have hsum : ∀ (r : ℕ) (e : Fin 4 → singularChains (Fin 4 → ℝ) 3),
            (subdivideChain (Fin 4 → ℝ) 3)^[r] (∑ i, e i) =
              ∑ i, (subdivideChain (Fin 4 → ℝ) 3)^[r] (e i) := fun r e => by
          induction r with
          | zero => rfl
          | succ r hr => simp only [Function.iterate_succ_apply', hr, map_sum]
        rw [singularBoundary_iterate_subdivideChain, singularBoundary_cubeChain, hsum]
        refine sum_mem fun i _ => ?_
        rw [iterate_map_zsmul, iterate_map_sub, hpush, hpush]
        exact zsmul_mem (sub_mem (hside i 1 (Or.inr rfl) _) (hside i 0 (Or.inl rfl) _)) _
      rw [cupEvaluation_pairCochain]
      exact AddSubgroup.mem_bot.1 hb
    rw [hz, zero_add] at h
    rw [Function.iterate_succ_apply']
    have : cupEvaluation ((subdivideChain (Fin 4 → ℝ) 4)^[r] (cubeChain 4) -
        subdivideChain (Fin 4 → ℝ) 4 ((subdivideChain (Fin 4 → ℝ) 4)^[r] (cubeChain 4)))
        (pairCochain 0 1) (pairCochain 2 3) = 0 := h.symm
    rw [cupEvaluation_pairCochain, map_sub, ← cupEvaluation_pairCochain,
      ← cupEvaluation_pairCochain, ih] at this
    linarith

/-- The boundaries of the subdivided chains of the cube are made of simplices on the facets. -/
theorem singularBoundary_iterate_cubeChain_mem (r : ℕ) :
    singularBoundary (Fin 4 → ℝ) 3 ((subdivideChain (Fin 4 → ℝ) 4)^[r] (cubeChain 4)) ∈
      chainsOf fun τ : SingularSimplex (Fin 4 → ℝ) 3 => ∃ i, IsBeside τ i := by
  rw [singularBoundary_iterate_subdivideChain]
  induction r with
  | zero =>
    rw [Function.iterate_zero_apply, singularBoundary_cubeChain]
    refine sum_mem fun i _ => zsmul_mem (sub_mem ?_ ?_) _
    · refine map_mem_of_mem_chainsOf (pushChain _ 3) (fun σ _ => ?_)
        (cubeChain_mem_chainsWithin 3)
      rw [pushChain_toChain]
      exact toChain_mem_chainsOf ⟨i, Or.inr fun t => by simp [facetMap]; norm_num⟩
    · refine map_mem_of_mem_chainsOf (pushChain _ 3) (fun σ _ => ?_)
        (cubeChain_mem_chainsWithin 3)
      rw [pushChain_toChain]
      exact toChain_mem_chainsOf ⟨i, Or.inl fun t => by simp [facetMap]⟩
  | succ r ih =>
    rw [Function.iterate_succ_apply']
    refine map_mem_of_mem_chainsOf _ (fun σ ⟨i, hi⟩ => ?_) ih
    rw [subdivideChain_toChain]
    refine map_mem_of_mem_chainsOf (pushChain σ 3) (P := fun _ => True) (fun τ _ => ?_)
      (by rw [chainsOf_true]; exact AddSubgroup.mem_top _)
    rw [pushChain_toChain]
    exact toChain_mem_chainsOf ⟨i, hi.imp (fun h t => h (τ t)) fun h t => h (τ t)⟩

end Canon.BoxCochain

end
