import Canon.Other.Proofs.Lemmas.CharacterVariety.GroupSkein.Contraction
import Canon.Other.Proofs.Lemmas.CharacterVariety.GroupSkein.CycleProd
import Canon.Other.Proofs.Lemmas.CharacterVariety.GroupSkein.SecondFundamental
import Canon.Other.Proofs.Lemmas.CharacterVariety.GroupSkein.Relations
import Mathlib.Data.Matrix.Basis

/-!
# The expectation of a matrix on a tensor power in the skein algebra of a group

For a tuple `g` of group elements the cycle products of the skein algebra extend linearly to the
span of the permutations by the second fundamental theorem. Composed with the projection onto the
span this gives `expectation g`; it is compatible with renumbering, with merging two factors into
one, with deleting a factor at the neutral element and with the determinant.
-/

open Matrix Equiv

namespace Canon.CharacterVariety.GroupSkein

open GroupSkeinAlgebra

variable {G : Type*} [Group G] {n m : ℕ}

theorem linearMap_ext_permSpan {N : Type*} [AddCommMonoid N] [Module ℂ N]
    {f f' : permSpan n →ₗ[ℂ] N}
    (h : ∀ σ, f ⟨_, permMatrix_mem_permSpan σ⟩ = f' ⟨_, permMatrix_mem_permSpan σ⟩) :
    f = f' := by
  refine LinearMap.ext fun b => ?_
  obtain ⟨b, hb⟩ := b
  induction hb using Submodule.span_induction with
  | mem x hx => obtain ⟨σ, rfl⟩ := hx; exact h σ
  | zero => exact (map_zero f).trans (map_zero f').symm
  | add x y hx hy ihx ihy =>
    rw [show (⟨x + y, add_mem hx hy⟩ : permSpan n) = ⟨x, hx⟩ + ⟨y, hy⟩ from rfl, map_add,
      map_add, ihx, ihy]
  | smul c x hx ih =>
    rw [show (⟨c • x, Submodule.smul_mem _ c hx⟩ : permSpan n) = c • ⟨x, hx⟩ from rfl, map_smul,
      map_smul, ih]

theorem exists_cycleLinearMap (g : Fin n → G) :
    ∃ L : permSpan n →ₗ[ℂ] GroupSkeinAlgebra ℂ G,
      ∀ σ, L ⟨permMatrix σ, permMatrix_mem_permSpan σ⟩ = cycleProd (gen ℂ) g σ :=
  @exists_linearMap_permMatrix n (GroupSkeinAlgebra ℂ G) _ Algebra.toModule _
    fun σ a b c hab hbc hac =>
    alternatingSum_cycleProd (gen ℂ) gen_mul_comm gen_cayleyHamilton g σ a b c hab hbc hac

/-- The linear map on the span of the permutations whose values are the cycle products. -/
noncomputable def cycleLinearMap (g : Fin n → G) : permSpan n →ₗ[ℂ] GroupSkeinAlgebra ℂ G :=
  (exists_cycleLinearMap g).choose

theorem cycleLinearMap_permMatrix (g : Fin n → G) (σ : Perm (Fin n)) :
    cycleLinearMap g ⟨_, permMatrix_mem_permSpan σ⟩ = cycleProd (gen ℂ) g σ :=
  (exists_cycleLinearMap g).choose_spec σ

/-- The expectation of a matrix on the tensor power: the cycle products of its projection onto
the span of the permutations. -/
noncomputable def expectation (g : Fin n → G) :
    Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ →ₗ[ℂ] GroupSkeinAlgebra ℂ G :=
  (cycleLinearMap g).comp (projection n)

theorem expectation_apply (g : Fin n → G) (Z : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) :
    expectation g Z = cycleLinearMap g (projection n Z) :=
  rfl

theorem expectation_one (g : Fin n → G) : expectation g 1 = ∏ i, gen ℂ (g i) := by
  rw [← permMatrix_one, expectation_apply]
  rw [projection_apply_of_mem ⟨permMatrix (1 : Perm (Fin n)), permMatrix_mem_permSpan 1⟩,
    cycleLinearMap_permMatrix, cycleProd_one]

/-- A map with an adjoint that turns the cycle products of one tuple into those of another does so
for the expectations. -/
theorem expectation_map (g : Fin n → G) (g' : Fin m → G) (k : ℂ)
    (F : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ →ₗ[ℂ]
      Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ)
    (F' : Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ → Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ)
    (hF : ∀ b ∈ permSpan n, F b ∈ permSpan m) (hF' : ∀ b ∈ permSpan m, F' b ∈ permSpan n)
    (hadj : ∀ Z W, (F Z * W).trace = (Z * F' W).trace)
    (hval : ∀ σ, cycleLinearMap g' ⟨F (permMatrix σ), hF _ (permMatrix_mem_permSpan σ)⟩ =
      k • cycleProd (gen ℂ) g σ)
    (Z : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) :
    expectation g' (F Z) = k • expectation g Z := by
  rw [expectation_apply, expectation_apply, projection_map F F' hF hF' hadj]
  have : (cycleLinearMap g').comp (F.restrict hF) = k • cycleLinearMap g :=
    linearMap_ext_permSpan fun σ => by
      refine (hval σ).trans ?_
      rw [← cycleLinearMap_permMatrix]
      rfl
  exact LinearMap.congr_fun this (projection n Z)

theorem expectation_partialTrace (g : Fin n → G)
    (Z : Matrix (Fin (n + 1) → Fin 2) (Fin (n + 1) → Fin 2) ℂ) :
    expectation g (partialTrace Z) = expectation (Fin.cons 1 g) Z := by
  rw [expectation_map (Fin.cons 1 g) g 1 partialTrace extendFirst
    (fun _ => partialTrace_mem_permSpan) (fun _ => extendFirst_mem_permSpan)
    trace_partialTrace_mul fun σ => ?_, one_smul]
  obtain ⟨⟨p, e⟩, rfl⟩ := Perm.decomposeFin.symm.surjective σ
  rw [one_smul]
  induction p using Fin.cases with
  | zero =>
    simp only [partialTrace_permMatrix_zero]
    rw [show (⟨(2 : ℂ) • permMatrix e, _⟩ : permSpan n) =
        (2 : ℂ) • ⟨_, permMatrix_mem_permSpan e⟩ from rfl, map_smul, cycleLinearMap_permMatrix,
      cycleProd_symm_zero, Fin.cons_zero, Fin.tail_cons, gen_one, two_smul, two_mul]
  | succ q =>
    simp only [partialTrace_permMatrix_succ]
    rw [cycleLinearMap_permMatrix, cycleProd_symm_succ, Fin.cons_zero, Fin.cons_succ, one_mul,
      Fin.tail_cons, Function.update_eq_self]

theorem swap_mul_symm_zero (e : Perm (Fin (n + 1))) :
    swap (0 : Fin (n + 2)) 1 * Perm.decomposeFin.symm (0, e) =
      Perm.decomposeFin.symm (1, e) := by
  refine Equiv.ext fun x => ?_
  induction x using Fin.cases <;> simp

theorem expectation_merge (g : Fin n → G) (a b : G)
    (Z : Matrix (Fin (n + 1) → Fin 2) (Fin (n + 1) → Fin 2) ℂ) :
    expectation (Fin.cons a (Fin.cons b g)) (extendFirst Z * permMatrix (swap 0 1)) =
      expectation (Fin.cons (a * b) g) Z := by
  refine (expectation_map (Fin.cons (a * b) g) (Fin.cons a (Fin.cons b g)) 1
    ((LinearMap.mulRight ℂ (permMatrix (swap 0 1))).comp extendFirst)
    (fun W => partialTrace (permMatrix (swap 0 1) * W))
    (fun _ h => mul_permMatrix_mem_permSpan (extendFirst_mem_permSpan h) _)
    (fun _ h => partialTrace_mem_permSpan (permMatrix_mul_mem_permSpan _ h))
    (fun Y W => ?_) (fun σ => ?_) Z).trans (one_smul _ _)
  · simp only [LinearMap.comp_apply, LinearMap.mulRight_apply]
    rw [mul_assoc, trace_extendFirst_mul]
  · simp only [LinearMap.comp_apply, LinearMap.mulRight_apply, extendFirst_permMatrix,
      permMatrix_mul, swap_mul_symm_zero, one_smul]
    rw [cycleLinearMap_permMatrix, cycleProd_symm_one]
    simp

theorem expectation_det (g : Fin n → G) (h : G) (Z : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) :
    expectation (Fin.cons h (Fin.cons h g))
        (extendFirst (extendFirst Z) * (1 - permMatrix (swap 0 1))) =
      (2 : ℂ) • expectation g Z := by
  have hsub : ∀ {b : Matrix (Fin (n + 2) → Fin 2) (Fin (n + 2) → Fin 2) ℂ},
      b ∈ permSpan (n + 2) → b * (1 - permMatrix (swap 0 1)) ∈ permSpan (n + 2) := fun hb => by
    rw [mul_sub, mul_one]
    exact sub_mem hb (mul_permMatrix_mem_permSpan hb _)
  refine expectation_map g (Fin.cons h (Fin.cons h g)) 2
    ((LinearMap.mulRight ℂ (1 - permMatrix (swap (0 : Fin (n + 2)) 1))).comp
      (extendFirst.comp extendFirst))
    (fun W => partialTrace (partialTrace ((1 - permMatrix (swap 0 1)) * W)))
    (fun _ hb => hsub (extendFirst_mem_permSpan (extendFirst_mem_permSpan hb)))
    (fun b hb => partialTrace_mem_permSpan (partialTrace_mem_permSpan (by
      rw [sub_mul, one_mul]
      exact sub_mem hb (permMatrix_mul_mem_permSpan _ hb))))
    (fun Y W => ?_) (fun σ => ?_) Z
  · simp only [LinearMap.comp_apply, LinearMap.mulRight_apply]
    rw [mul_assoc, trace_extendFirst_mul, trace_extendFirst_mul]
  · set e₂ := Perm.decomposeFin.symm ((0 : Fin (n + 1)), σ) with he₂
    have : (⟨_, hsub (extendFirst_mem_permSpan (extendFirst_mem_permSpan
        (permMatrix_mem_permSpan σ)))⟩ : permSpan (n + 2)) =
        ⟨_, permMatrix_mem_permSpan (Perm.decomposeFin.symm (0, e₂))⟩ -
          ⟨_, permMatrix_mem_permSpan (Perm.decomposeFin.symm (1, e₂))⟩ := by
      refine Subtype.ext ?_
      simp [extendFirst_permMatrix, mul_sub, permMatrix_mul, swap_mul_symm_zero, he₂]
    simp only [LinearMap.comp_apply, LinearMap.mulRight_apply]
    rw [this, map_sub, cycleLinearMap_permMatrix, cycleLinearMap_permMatrix, cycleProd_symm_zero,
      cycleProd_symm_one, he₂, cycleProd_symm_zero, cycleProd_symm_zero]
    simp only [Fin.cons_zero, Fin.cons_one, Fin.tail_cons]
    rw [← mul_assoc, ← sub_mul, gen_mul_self, two_smul, two_mul]

theorem expectation_comp_perm (g : Fin n → G) (τ : Perm (Fin n))
    (Z : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) :
    expectation (g ∘ τ) (permMatrix τ * Z * permMatrix τ⁻¹) = expectation g Z := by
  refine (expectation_map g (g ∘ τ) 1
    ((LinearMap.mulRight ℂ (permMatrix τ⁻¹)).comp (LinearMap.mulLeft ℂ (permMatrix τ)))
    (fun W => permMatrix τ⁻¹ * W * permMatrix τ)
    (fun _ h => mul_permMatrix_mem_permSpan (permMatrix_mul_mem_permSpan _ h) _)
    (fun _ h => mul_permMatrix_mem_permSpan (permMatrix_mul_mem_permSpan _ h) _)
    (fun Y W => ?_) (fun σ => ?_) Z).trans (one_smul _ _)
  · simp only [LinearMap.comp_apply, LinearMap.mulRight_apply, LinearMap.mulLeft_apply, mul_assoc]
    rw [trace_mul_comm]
    simp only [mul_assoc]
  · simp only [LinearMap.comp_apply, LinearMap.mulRight_apply, LinearMap.mulLeft_apply,
      permMatrix_mul, one_smul]
    rw [cycleLinearMap_permMatrix, ← mul_assoc, cycleProd_comp_conj (gen ℂ) gen_mul_comm]

section Single

theorem permMatrix_conj_single (τ : Perm (Fin n)) (y x : Fin n → Fin 2) :
    permMatrix τ * Matrix.single y x 1 * permMatrix τ⁻¹ = Matrix.single (y ∘ τ) (x ∘ τ) 1 := by
  ext a b
  have hb : x = b ∘ ⇑τ⁻¹ ↔ x ∘ τ = b := by
    rw [Perm.inv_def, Equiv.eq_comp_symm]
  rw [mul_apply, Finset.sum_eq_single x (fun z _ hz => by
      rw [mul_apply, Finset.sum_eq_single y (fun w _ hw => by simp [Ne.symm hw]) (by simp)]
      simp [Ne.symm hz]) (by simp),
    mul_apply, Finset.sum_eq_single y (fun w _ hw => by simp [Ne.symm hw]) (by simp)]
  simp only [permMatrix_apply, Matrix.single_apply, hb, eq_comm (a := a)]
  split_ifs <;> simp_all

theorem partialTrace_single (y x : Fin n → Fin 2) (j i : Fin 2) :
    partialTrace (Matrix.single (Fin.cons j y) (Fin.cons i x) (1 : ℂ)) =
      if j = i then Matrix.single y x 1 else 0 := by
  ext a b
  simp only [partialTrace_apply, Matrix.single_apply, Fin.cons_inj, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [Matrix.single_apply]

theorem mul_permMatrix_apply (Z : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) (σ : Perm (Fin n))
    (y x : Fin n → Fin 2) : (Z * permMatrix σ) y x = Z y (x ∘ σ) := by
  simp [mul_apply, permMatrix_apply]

theorem cons_cons_comp_swap (u₀ u₁ : Fin 2) (x : Fin n → Fin 2) :
    (Fin.cons u₀ (Fin.cons u₁ x) : Fin (n + 2) → Fin 2) ∘ swap 0 1 =
      Fin.cons u₁ (Fin.cons u₀ x) := by
  funext k
  induction k using Fin.cases with
  | zero => simp
  | succ k =>
    induction k using Fin.cases with
    | zero => simp
    | succ k =>
      simp [swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) (Fin.succ_succ_ne_one _)]

theorem extendFirst_single_mul_swap (y x : Fin n → Fin 2) (j i : Fin 2) :
    extendFirst (Matrix.single (Fin.cons j y) (Fin.cons i x) (1 : ℂ)) * permMatrix (swap 0 1) =
      ∑ k, Matrix.single (Fin.cons k (Fin.cons j y)) (Fin.cons i (Fin.cons k x)) 1 := by
  ext a b
  induction a using Fin.consCases with | _ a₀ a => ?_
  induction a using Fin.consCases with | _ a₁ a => ?_
  induction b using Fin.consCases with | _ b₀ b => ?_
  induction b using Fin.consCases with | _ b₁ b => ?_
  rw [mul_permMatrix_apply, cons_cons_comp_swap, extendFirst_cons, Matrix.sum_apply]
  simp only [Matrix.single_apply, Fin.cons_inj, Fin.sum_univ_two]
  fin_cases a₀ <;> fin_cases a₁ <;> fin_cases b₀ <;> fin_cases b₁ <;> fin_cases i <;>
    fin_cases j <;> simp

theorem extendFirst_extendFirst_single_mul (y x : Fin n → Fin 2) :
    extendFirst (extendFirst (Matrix.single y x (1 : ℂ))) *
        (1 - permMatrix (swap (0 : Fin (n + 2)) 1)) =
      Matrix.single (Fin.cons 0 (Fin.cons 1 y)) (Fin.cons 0 (Fin.cons 1 x)) 1 +
          Matrix.single (Fin.cons 1 (Fin.cons 0 y)) (Fin.cons 1 (Fin.cons 0 x)) 1 -
        Matrix.single (Fin.cons 0 (Fin.cons 1 y)) (Fin.cons 1 (Fin.cons 0 x)) 1 -
      Matrix.single (Fin.cons 1 (Fin.cons 0 y)) (Fin.cons 0 (Fin.cons 1 x)) 1 := by
  ext a b
  induction a using Fin.consCases with | _ a₀ a => ?_
  induction a using Fin.consCases with | _ a₁ a => ?_
  induction b using Fin.consCases with | _ b₀ b => ?_
  induction b using Fin.consCases with | _ b₁ b => ?_
  rw [mul_sub, mul_one, Matrix.sub_apply, mul_permMatrix_apply, cons_cons_comp_swap]
  simp only [extendFirst_cons, Matrix.sub_apply, Matrix.add_apply, Matrix.single_apply,
    Fin.cons_inj]
  fin_cases a₀ <;> fin_cases a₁ <;> fin_cases b₀ <;> fin_cases b₁ <;> simp

end Single

end Canon.CharacterVariety.GroupSkein
