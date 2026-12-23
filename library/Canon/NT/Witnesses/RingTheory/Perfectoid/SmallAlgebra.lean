import Canon.RingTheory.Perfectoid.SmallAlgebra
import Canon.RingTheory.Perfectoid.SmallAlgebra.Sanity
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.RingTheory.AdicCompletion.Completeness

noncomputable section

open TensorProduct

namespace NT.Witnesses.RingTheory.Perfectoid.SmallAlgebra

section Torus

variable {A : Type*} [CommRing A] {σ : Type*}

/-- The variable `x_s` as a unit of `S_Σ = A[ℤ^Σ]`. -/
def xUnit (s : σ) : (TorusAlgebra A σ)ˣ where
  val := TorusAlgebra.X s
  inv := AddMonoidAlgebra.single (Finsupp.single s (-1)) 1
  val_inv := by
    rw [TorusAlgebra.X, AddMonoidAlgebra.single_mul_single, ← Finsupp.single_add, add_neg_cancel,
      Finsupp.single_zero, mul_one, AddMonoidAlgebra.one_def]
  inv_val := by
    rw [TorusAlgebra.X, AddMonoidAlgebra.single_mul_single, ← Finsupp.single_add, neg_add_cancel,
      Finsupp.single_zero, mul_one, AddMonoidAlgebra.one_def]

/-- `x_s^k = x^{k e_s}` in `S_Σ`. -/
theorem xUnit_zpow (s : σ) (k : ℤ) :
    ((xUnit (A := A) s ^ k : (TorusAlgebra A σ)ˣ) : TorusAlgebra A σ) =
      AddMonoidAlgebra.single (Finsupp.single s k) 1 := by
  induction k using Int.induction_on with
  | zero => simp [AddMonoidAlgebra.one_def]
  | succ k ih =>
    rw [zpow_add_one, Units.val_mul, ih]
    change _ * AddMonoidAlgebra.single (Finsupp.single s 1) 1 = _
    rw [AddMonoidAlgebra.single_mul_single, ← Finsupp.single_add, mul_one]
  | pred k ih =>
    rw [zpow_sub_one, Units.val_mul, ih]
    change _ * AddMonoidAlgebra.single (Finsupp.single s (-1)) 1 = _
    rw [AddMonoidAlgebra.single_mul_single, ← Finsupp.single_add, mul_one, sub_eq_add_neg]

/-- `lift u` sends the monomial `x^g` to `∏_s u_s^{g_s}`. -/
theorem lift_single {R : Type*} [CommRing R] [Algebra A R] (u : σ → Rˣ) (g : σ →₀ ℤ) :
    TorusAlgebra.lift (A := A) u (AddMonoidAlgebra.single g 1) =
      ((g.prod fun s k => u s ^ k : Rˣ) : R) := by
  simp only [TorusAlgebra.lift, Finsupp.prodChar, AddMonoidAlgebra.lift_single, one_smul]
  simp [Finsupp.sum, Finsupp.prod, toMul_sum]

/-- Naturality of `lift` in the target. -/
theorem comp_lift {R R' : Type*} [CommRing R] [Algebra A R] [CommRing R'] [Algebra A R']
    (f : R →ₐ[A] R') (u : σ → Rˣ) :
    f.comp (TorusAlgebra.lift u) = TorusAlgebra.lift fun s => Units.map f.toMonoidHom (u s) := by
  refine AddMonoidAlgebra.algHom_ext (fun g => ?_) (Subsingleton.elim _ _)
  rw [AlgHom.comp_apply, lift_single, lift_single]
  change ((Units.map (f.toRingHom : R →* R') (g.prod fun s k => u s ^ k) : R'ˣ) : R') = _
  rw [map_finsuppProd]
  simp only [map_zpow]
  rfl

/-- `lift` of the variables themselves is the identity of `S_Σ`. -/
theorem lift_xUnit : TorusAlgebra.lift (A := A) (xUnit (A := A) (σ := σ)) = AlgHom.id A _ := by
  refine AddMonoidAlgebra.algHom_ext (fun g => ?_) (Subsingleton.elim _ _)
  rw [lift_single, AlgHom.id_apply]
  induction g using Finsupp.induction with
  | zero => simp [AddMonoidAlgebra.one_def]
  | single_add s k g hs hk ih =>
    rw [Finsupp.prod_add_index' (by simp) (fun _ _ _ => zpow_add _ _ _), Units.val_mul, ih,
      Finsupp.prod_single_index (by simp), xUnit_zpow, AddMonoidAlgebra.single_mul_single,
      mul_one]

end Torus

section Model

variable (p : ℕ) (O : Type*) [CommRing O]

/-- The Laurent polynomial ring `O[T^{±1}] = S_{1}`. -/
abbrev Laurent := TorusAlgebra O (Fin 1)

/-- The ideal `p · O[T^{±1}]`. -/
abbrev pIdeal : Ideal (Laurent O) := (Ideal.span {(p : O)}).map (algebraMap O (Laurent O))

/-- The formal torus `O⟨T^{±1}⟩`: the `p`-adic completion of `O[T^{±1}]`. -/
abbrev CompletedTorus := AdicCompletion (pIdeal p O) (Laurent O)

/-- The coordinate `T` as a unit of `O⟨T^{±1}⟩`. -/
def tUnit (i : Fin 1) : (CompletedTorus p O)ˣ :=
  Units.map (algebraMap (Laurent O) (CompletedTorus p O)).toMonoidHom (xUnit i)

/-- `O⟨T^{±1}⟩` is `p`-adically complete as an `O`-module. -/
theorem completedTorus_isAdicComplete :
    IsAdicComplete (Ideal.span {(p : O)}) (CompletedTorus p O) := by
  have h : IsAdicComplete (pIdeal p O) (CompletedTorus p O) :=
    AdicCompletion.isAdicComplete (Ideal.FG.map (Submodule.fg_span_singleton _) _)
  exact { toIsHausdorff := IsHausdorff.map_algebraMap_iff.1 h.toIsHausdorff
          toIsPrecomplete := IsPrecomplete.map_algebraMap_iff.1 h.toIsPrecomplete }

variable (n : ℕ)

/-- Reduction `O[T^{±1}] → (O/p^n)[T^{±1}]`. -/
def reduce : Laurent O →ₐ[O] TorusAlgebra (O ⧸ Ideal.span {(p : O) ^ n}) (Fin 1) :=
  TorusAlgebra.lift xUnit

/-- An `O`-algebra map out of `O[T^{±1}]` killing `p^n` kills `(pIdeal)^n`. -/
theorem pIdeal_pow_le {B : Type*} [CommRing B] [Algebra O B] (f : Laurent O →ₐ[O] B)
    (hf : algebraMap O B ((p : O) ^ n) = 0) : pIdeal p O ^ n ≤ RingHom.ker f := by
  rw [← Ideal.map_pow, Ideal.span_singleton_pow, Ideal.map_le_iff_le_comap, Ideal.span_le,
    Set.singleton_subset_iff]
  change f (algebraMap O _ _) = 0
  rw [AlgHom.commutes, hf]

theorem pIdeal_pow_le_ker : pIdeal p O ^ n ≤ RingHom.ker (reduce p O n) := by
  refine pIdeal_pow_le p O n _ ?_
  rw [IsScalarTower.algebraMap_apply O (O ⧸ Ideal.span {(p : O) ^ n}),
    Ideal.Quotient.algebraMap_eq,
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _), map_zero]

/-- `O⟨T^{±1}⟩ → O[T^{±1}]/p^n → (O/p^n)[T^{±1}]`. -/
def reduceCompleted :
    CompletedTorus p O →ₐ[O] TorusAlgebra (O ⧸ Ideal.span {(p : O) ^ n}) (Fin 1) :=
  (Ideal.Quotient.liftₐ (pIdeal p O ^ n) (reduce p O n)
    fun _ h => RingHom.mem_ker.1 (pIdeal_pow_le_ker p O n h)).comp
    ((AdicCompletion.evalₐ (pIdeal p O) n).restrictScalars O)

/-- The inverse `(O/p^n) ⊗_O O⟨T^{±1}⟩ → (O/p^n)[T^{±1}]` of the chart. -/
def chartInv :
    (O ⧸ Ideal.span {(p : O) ^ n}) ⊗[O] CompletedTorus p O →ₐ[O ⧸ Ideal.span {(p : O) ^ n}]
    TorusAlgebra (O ⧸ Ideal.span {(p : O) ^ n}) (Fin 1) :=
  Algebra.TensorProduct.lift (Algebra.ofId _ _) (reduceCompleted p O n)
    fun _ _ => Commute.all _ _

theorem chartInv_tUnit (i : Fin 1) :
    chartInv p O n (1 ⊗ₜ (tUnit p O i : CompletedTorus p O)) = TorusAlgebra.X i := by
  rw [chartInv, Algebra.TensorProduct.lift_tmul, map_one, one_mul]
  change reduceCompleted p O n (algebraMap (Laurent O) (CompletedTorus p O)
    (TorusAlgebra.X (A := O) i)) = _
  rw [reduceCompleted, AlgHom.comp_apply, AlgHom.restrictScalars_apply, AlgHom.commutes,
    Ideal.Quotient.algebraMap_eq, Ideal.Quotient.liftₐ_apply]
  exact SmallAlgebraSanity.lift_X _ i

/-- The chart `(O/p^n)[T^{±1}] → (O/p^n) ⊗_O O⟨T^{±1}⟩`, `T ↦ T`, is bijective. -/
theorem chartModPow_bijective :
    Function.Bijective (TorusAlgebra.chartModPow p O (tUnit p O) n) := by
  set Q := O ⧸ Ideal.span {(p : O) ^ n}
  set u : Fin 1 → (Q ⊗[O] CompletedTorus p O)ˣ := fun i => Units.map
    (Algebra.TensorProduct.includeRight :
      CompletedTorus p O →ₐ[O] Q ⊗[O] CompletedTorus p O).toMonoidHom (tUnit p O i)
  have hchart : ∀ x, TorusAlgebra.chartModPow p O (tUnit p O) n x = TorusAlgebra.lift u x :=
    fun _ => rfl
  refine ⟨Function.LeftInverse.injective (g := chartInv p O n) fun x => ?_, fun z => ?_⟩
  · have h : (chartInv p O n).comp (TorusAlgebra.lift u) = AlgHom.id _ _ := by
      rw [comp_lift, ← lift_xUnit]
      congr 1
      funext i
      exact Units.ext (chartInv_tUnit p O n i)
    rw [hchart, ← AlgHom.comp_apply, h, AlgHom.id_apply]
  set φ := TorusAlgebra.lift (A := Q) u
  set ι : Laurent O →ₐ[O] Q ⊗[O] CompletedTorus p O :=
    Algebra.TensorProduct.includeRight.comp (IsScalarTower.toAlgHom O (Laurent O) _)
  have hcomp : (φ.restrictScalars O).comp (reduce p O n) = ι := by
    conv_rhs => rw [← AlgHom.comp_id ι, ← lift_xUnit, comp_lift]
    rw [reduce, comp_lift]
    congr 1
    funext i
    exact Units.ext (SmallAlgebraSanity.lift_X u i)
  have hker : pIdeal p O ^ n ≤ RingHom.ker ι := by
    refine pIdeal_pow_le p O n _ ?_
    rw [Algebra.TensorProduct.algebraMap_apply, Ideal.Quotient.algebraMap_eq,
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _), TensorProduct.zero_tmul]
  have hR : ∀ r : CompletedTorus p O, (1 : Q) ⊗ₜ[O] r ∈ φ.range := by
    intro r
    obtain ⟨s, hs⟩ := Submodule.Quotient.mk_surjective _
      (AdicCompletion.eval (pIdeal p O) (Laurent O) n r)
    have hmem : r - AdicCompletion.of _ _ s ∈
        (pIdeal p O ^ n • ⊤ : Submodule (Laurent O) (CompletedTorus p O)) := by
      rw [AdicCompletion.pow_smul_top_eq_ker_eval
        (Ideal.FG.map (Submodule.fg_span_singleton _) _), LinearMap.mem_ker, map_sub,
        AdicCompletion.eval_of, ← hs]
      simp
    have hle : (pIdeal p O ^ n • ⊤ : Submodule (Laurent O) (CompletedTorus p O)) ≤
        (RingHom.ker (Algebra.TensorProduct.includeRight :
          CompletedTorus p O →ₐ[O] Q ⊗[O] CompletedTorus p O)).restrictScalars (Laurent O) := by
      rw [Submodule.smul_le]
      intro a ha y _
      rw [Submodule.restrictScalars_mem, Algebra.smul_def]
      exact Ideal.mul_mem_right _ _ (hker ha)
    have h0 : (1 : Q) ⊗ₜ[O] (r - AdicCompletion.of _ _ s) = 0 := hle hmem
    rw [← sub_add_cancel r (AdicCompletion.of _ _ s), TensorProduct.tmul_add, h0, zero_add]
    exact ⟨reduce p O n s, congrArg (fun F => F s) hcomp⟩
  obtain ⟨x, hx⟩ : z ∈ φ.range := by
    induction z using TensorProduct.induction_on with
    | zero => exact zero_mem _
    | tmul a r =>
      rw [← mul_one a, ← smul_eq_mul, ← TensorProduct.smul_tmul']
      exact Subalgebra.smul_mem _ (hR r) a
    | add x y hx hy => exact add_mem hx hy
  exact ⟨x, hx⟩

/-- The formal torus `O⟨T^{±1}⟩` is very small over `O`, for any `O` and `p`. -/
theorem isVerySmall : Algebra.IsVerySmall p O (CompletedTorus p O) where
  isAdicComplete := completedTorus_isAdicComplete p O
  small := ⟨1, tUnit p O, fun n => RingHom.Etale.of_bijective (chartModPow_bijective p O n)⟩
  closedEmbedding := ⟨1, tUnit p O, fun n => (chartModPow_bijective p O n).2⟩

end Model

/-- The formal torus `Ĝ_m = Spf O_C⟨T^{±1}⟩` over `O_C`, `C = ℂ_2`, is a very small formally
smooth `O_C`-algebra at `p = 2` (Bhatt–Morrow–Scholze, §12.2, p. 98): `d = m = 1`, with chart and
closed immersion both given by the coordinate `T`. -/
theorem Gm :
    Algebra.IsVerySmall 2 𝓞_ℂ_[2] (CompletedTorus 2 𝓞_ℂ_[2]) :=
  isVerySmall 2 𝓞_ℂ_[2]

end NT.Witnesses.RingTheory.Perfectoid.SmallAlgebra
