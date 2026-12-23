import Canon.Other.Proofs.Lemmas.LinkHomology.Spectrum.PrismCocycle.Retraction

/-!
# The collapse on the simplices of the cube

The fundamental chain of the cube of dimension three is made of the six straight simplices of the
orders of the coordinates. The collapse takes the three on which the first coordinate is the
larger of the first two into a facet and is affine on the others, which go to the staircase.
-/

noncomputable section

open Set

namespace Canon.LinkHomology.TriangularPrism

open ModTwoCochain

theorem straightSimplex_affineSimplex {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m k : ℕ} (v : Fin (m + 1) → E) (w : Fin (k + 1) → ClosedSimplex m) (t : ClosedSimplex k) :
    straightSimplex v (affineSimplex w t) = straightSimplex (straightSimplex v ∘ w) t := by
  have h : ∀ j, affineSimplex w t j = ∑ i, t i * w i j := fun j => by
    show (affineSimplex w t : Fin (m + 1) → ℝ) j = _
    simp [coe_affineSimplex]
  simp only [straightSimplex_apply, Function.comp_apply, h, Finset.sum_smul, Finset.smul_sum,
    smul_smul]
  exact Finset.sum_comm

/-- The prism of a straight simplex, put first among the coordinates, is made of straight
simplices. -/
theorem evalChain_prism_straight {m N : ℕ} (g : Cochain (Fin (N + 1) → ℝ) (m + 1))
    (v : Fin (m + 1) → Fin N → ℝ) :
    evalChain g (pushChain (consMap N) (m + 1)
        (prismChain (Fin N → ℝ) 1 m (straightSimplex v).toChain)) =
      ∑ i, g (straightSimplex (FiniteGauge.prismVertices
        (fun j => (Fin.cons 0 (v j) : Fin (N + 1) → ℝ))
        (fun j => (Fin.cons 1 (v j) : Fin (N + 1) → ℝ)) i)) := by
  rw [prismChain_toChain, FiniteGauge.prismSum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul, map_zsmul, pushChain_toChain, evalChain_toChain]
  have e : (consMap N).comp (prismSimplex (straightSimplex v)
      (FiniteGauge.prismVertices (levelVertices 0 m) (levelVertices 1 m) i)) =
      straightSimplex (FiniteGauge.prismVertices
        (fun j => (Fin.cons 0 (v j) : Fin (N + 1) → ℝ))
        (fun j => (Fin.cons 1 (v j) : Fin (N + 1) → ℝ)) i) := by
    refine ContinuousMap.ext fun t => ?_
    show (Fin.cons (straightSimplex _ t) (straightSimplex v (affineSimplex _ t)) :
      Fin (N + 1) → ℝ) = _
    rw [straightSimplex_affineSimplex]
    funext l
    simp only [straightSimplex_apply, Finset.sum_apply, Pi.smul_apply, Function.comp_apply]
    cases l using Fin.cases with
    | zero =>
      simp only [Fin.cons_zero]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [FiniteGauge.prismVertices]
      split_ifs <;> simp [levelVertices]
    | succ l =>
      simp only [Fin.cons_succ, Finset.sum_apply, Pi.smul_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [FiniteGauge.prismVertices]
      split_ifs <;> simp [levelVertices, simplexVertex, Pi.single_apply]
  rw [e]
  rcases neg_one_pow_eq_or ℤ (i : ℕ) with h | h <;> simp [h, ZModModule.neg_eq_self]

/-- The six simplices of the cube, by the order in which the coordinates go up. -/
def cubeVertices : Bool → Fin 3 → Fin 4 → Fin 3 → ℝ
  | false => ![![![0, 0, 0], ![0, 0, 1], ![0, 1, 1], ![1, 1, 1]],
      ![![0, 0, 0], ![0, 1, 0], ![0, 1, 1], ![1, 1, 1]],
      ![![0, 0, 0], ![0, 1, 0], ![1, 1, 0], ![1, 1, 1]]]
  | true => ![![![0, 0, 0], ![0, 0, 1], ![1, 0, 1], ![1, 1, 1]],
      ![![0, 0, 0], ![1, 0, 0], ![1, 0, 1], ![1, 1, 1]],
      ![![0, 0, 0], ![1, 0, 0], ![1, 1, 0], ![1, 1, 1]]]

theorem evalChain_cubeChain_succ {N : ℕ} (g : Cochain (Fin (N + 1) → ℝ) (N + 1)) :
    evalChain g (cubeChain (N + 1)) = evalChain (fun σ => evalChain g (pushChain (consMap N) (N + 1)
      (prismChain (Fin N → ℝ) 1 N σ.toChain))) (cubeChain N) :=
  DFunLike.congr_fun (singularChains_addHom_ext
    (f := (evalChain g).comp ((pushChain (consMap N) (N + 1)).comp (prismChain (Fin N → ℝ) 1 N)))
    (g := evalChain fun σ => evalChain g (pushChain (consMap N) (N + 1)
      (prismChain (Fin N → ℝ) 1 N σ.toChain))) fun σ => by simp) (cubeChain N)

theorem evalChain_cubeChain (g : Cochain (Fin 3 → ℝ) 3) :
    evalChain g (cubeChain 3) = ∑ b, ∑ j, g (straightSimplex (cubeVertices b j)) := by
  have h0 : cubeChain 0 = (straightSimplex fun _ : Fin 1 => (0 : Fin 0 → ℝ)).toChain :=
    congrArg SingularSimplex.toChain (ContinuousMap.ext fun t => Subsingleton.elim _ _)
  rw [evalChain_cubeChain_succ, evalChain_cubeChain_succ, evalChain_cubeChain_succ, h0,
    evalChain_toChain]
  simp only [evalChain_prism_straight, Fintype.sum_bool, Fin.sum_univ_succ, Fin.sum_univ_zero,
    add_zero]
  have e : ∀ {v : Fin 4 → Fin 3 → ℝ} (b : Bool) (j : Fin 3),
      (∀ l i, v l i = cubeVertices b j l i) →
      g (straightSimplex v) = g (straightSimplex (cubeVertices b j)) := fun b j h => by
    rw [show _ = cubeVertices b j from funext fun l => funext (h l)]
  refine (congrArg₂ (· + ·) (congrArg₂ (· + ·) (e true 2 ?_) (congrArg₂ (· + ·) (e false 2 ?_)
    (e false 1 ?_))) (congrArg₂ (· + ·) (e true 1 ?_) (congrArg₂ (· + ·) (e true 0 ?_)
    (e false 0 ?_)))).trans
    (by simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two]; abel)
  all_goals
    intro l i
    fin_cases l <;> fin_cases i <;> rfl

theorem cubeVertices_spec (b : Bool) (j : Fin 3) (l : Fin 4) :
    (∀ i, cubeVertices b j l i ∈ Icc (0 : ℝ) 1) ∧
      (if b then cubeVertices b j l 1 ≤ cubeVertices b j l 0
        else cubeVertices b j l 0 ≤ cubeVertices b j l 1) ∧
      (b = false → staircase j l = ![cubeVertices b j l 1 - cubeVertices b j l 0,
        cubeVertices b j l 0, cubeVertices b j l 2]) := by
  refine ⟨fun i => ?_, ?_, fun hb => ?_⟩
  · cases b <;> fin_cases j <;> fin_cases l <;> fin_cases i <;> simp [cubeVertices]
  · cases b <;> fin_cases j <;> fin_cases l <;> simp [cubeVertices]
  · subst hb
    fin_cases j <;> fin_cases l <;> funext i <;> fin_cases i <;> simp [cubeVertices, staircase]

theorem clamp_straightSimplex (b : Bool) (j : Fin 3) (t : ClosedSimplex 3) (i : Fin 3) :
    clamp (straightSimplex (cubeVertices b j) t i) = straightSimplex (cubeVertices b j) t i :=
  clamp_of_mem (straightSimplex_mem (V := {w : Fin 3 → ℝ | w i ∈ Icc (0 : ℝ) 1})
    ((convex_Icc 0 1).linear_preimage (LinearMap.proj i : (Fin 3 → ℝ) →ₗ[ℝ] ℝ))
    (fun l => (cubeVertices_spec b j l).1 i) t)

theorem straightSimplex_order (b : Bool) (j : Fin 3) (t : ClosedSimplex 3) :
    if b then straightSimplex (cubeVertices b j) t 1 ≤ straightSimplex (cubeVertices b j) t 0
      else straightSimplex (cubeVertices b j) t 0 ≤ straightSimplex (cubeVertices b j) t 1 := by
  simp only [straightSimplex_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  cases b <;> simp only [Bool.false_eq_true, if_true, if_false] <;>
    refine Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left ?_ (t.2.1 l)
  · simpa using (cubeVertices_spec false j l).2.1
  · simpa using (cubeVertices_spec true j l).2.1

/-- The four charts evaluate a relative cocycle on the staircase. -/
theorem evalChain_charts (h : Cochain points 3) (hh : IsRelCocycle facets h) :
    (∑ first : Bool, ∑ star : Bool, evalChain (pullback (chart first star) h) (cubeChain 3)) =
      ∑ j, h (staircaseSimplex j) := by
  rw [evalChain_charts_eq_collapse hh, evalChain_cubeChain, Fintype.sum_bool]
  rw [Finset.sum_eq_zero fun j _ => ?_, zero_add]
  · refine Finset.sum_congr rfl fun j _ => congrArg h (ContinuousMap.ext fun t => Subtype.ext ?_)
    show ![max 0 (clamp _ - clamp _), min (clamp _) (clamp _), clamp _] =
      straightSimplex (staircase j) t
    have hle := straightSimplex_order false j t
    simp only [Bool.false_eq_true, if_false] at hle
    rw [clamp_straightSimplex, clamp_straightSimplex, clamp_straightSimplex,
      max_eq_right (sub_nonneg.2 hle), min_eq_left hle,
      show staircase j = fun l => ![cubeVertices false j l 1 - cubeVertices false j l 0,
        cubeVertices false j l 0, cubeVertices false j l 2] from
          funext fun l => (cubeVertices_spec false j l).2.2 rfl]
    funext i
    simp only [straightSimplex_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    fin_cases i <;> simp [mul_sub, Finset.sum_sub_distrib]
  · refine hh.1 _ ⟨_, mem_facets.2 (.inl rfl), range_subset_iff.2 fun t => ?_⟩
    show max 0 (clamp _ - clamp _) = 0
    have hle := straightSimplex_order true j t
    simp only [if_true] at hle
    rw [clamp_straightSimplex, clamp_straightSimplex, max_eq_left (by linarith)]

end Canon.LinkHomology.TriangularPrism

end
