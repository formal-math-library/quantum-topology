import Canon.Lemmas.ClassicalLanglands.BunUnipotent.Chart
import Mathlib.RingTheory.Finiteness.Finsupp

/-!
# Coordinates on the solutions over one line

Let functions `f s` on the overlap of two charts span the first cohomology of a line, given by the
transition function `t`. Over every algebra `C` the elements `(x, y, c)` of two charts and of `Cᵀ`
are determined by the value `x - t y + ∑ c s f s` and finitely many coordinates in `C`.

## Main results

* `BunUnipotent.exists_lineCoordinates`
-/

noncomputable section

universe u

open CategoryTheory TensorProduct

namespace BunUnipotent

variable {k : Type u} [Field k] {R₀ R₁ R : CommAlgCat.{u} k} (a₀ : R₀ ⟶ R) (a₁ : R₁ ⟶ R) (t : R)
  {T : Type} [Fintype T] (f : T → R)

/-- The linear map `(x, y, c) ↦ x - t y + ∑ c s f s`. -/
def lineSum : ((R₀ × R₁) × (T → k)) →ₗ[k] R :=
  (lineDifference a₀ a₁ t).coprod (Fintype.linearCombination k f)

/-- The same map over an algebra. -/
def lineSumOver (C : CommAlgCat.{u} k) (x : (R₀ ⊗[k] C × R₁ ⊗[k] C) × (T → C)) : R ⊗[k] C :=
  (chartMap a₀).app C x.1.1 - (t ⊗ₜ 1) * (chartMap a₁).app C x.1.2 + ∑ s, f s ⊗ₜ x.2 s

/-- The parts over the two charts and the ground field. -/
def lineParts (R₀ R₁ C : CommAlgCat.{u} k) (T : Type) [Fintype T] :
    C ⊗[k] ((R₀ × R₁) × (T → k)) ≃ₗ[k] (R₀ ⊗[k] C × R₁ ⊗[k] C) × (T → C) := by
  classical
  exact (prodRight k k C (R₀ × R₁) (T → k)).trans (((prodRight k k C R₀ R₁).trans
    ((TensorProduct.comm k C R₀).prodCongr (TensorProduct.comm k C R₁))).prodCongr
    (piScalarRight k k C T))

/-- The parts of a pure tensor. -/
theorem lineParts_tmul (C : CommAlgCat.{u} k) (c : C) (x : (R₀ × R₁) × (T → k)) :
    lineParts R₀ R₁ C T (c ⊗ₜ x) = ((x.1.1 ⊗ₜ c, x.1.2 ⊗ₜ c), fun s ↦ x.2 s • c) := by
  classical
  simp [lineParts]

/-- The map over an algebra is additive. -/
theorem lineSumOver_add (C : CommAlgCat.{u} k) (x y : (R₀ ⊗[k] C × R₁ ⊗[k] C) × (T → C)) :
    lineSumOver a₀ a₁ t f C (x + y) = lineSumOver a₀ a₁ t f C x + lineSumOver a₀ a₁ t f C y := by
  simp only [lineSumOver, Prod.fst_add, Prod.snd_add, map_add, mul_add, Pi.add_apply, tmul_add,
    Finset.sum_add_distrib]
  abel

/-- The map over an algebra in parts. -/
theorem lineSumOver_lineParts (C : CommAlgCat.{u} k) (x : C ⊗[k] ((R₀ × R₁) × (T → k))) :
    lineSumOver a₀ a₁ t f C (lineParts R₀ R₁ C T x) =
      TensorProduct.comm k C R ((lineSum a₀ a₁ t f).lTensor C x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp [lineSumOver]
  | tmul c x =>
    rw [lineParts_tmul, LinearMap.lTensor_tmul, TensorProduct.comm_tmul]
    simp only [lineSumOver, lineSum, lineDifference, LinearMap.coprod_apply, add_tmul,
      Fintype.linearCombination_apply, sum_tmul, smul_tmul, LinearMap.neg_apply, neg_tmul]
    simp [chartMap, sub_eq_add_neg]
  | add x y hx hy => rw [map_add, lineSumOver_add, hx, hy, map_add, map_add]

/-- Parts are natural in the algebra. -/
theorem lineParts_tensorMap {C D : CommAlgCat.{u} k} (h : C ⟶ D)
    (x : C ⊗[k] ((R₀ × R₁) × (T → k))) :
    lineParts R₀ R₁ D T (tensorMap _ h x) =
      (((chartFunctor R₀).map h (lineParts R₀ R₁ C T x).1.1,
        (chartFunctor R₁).map h (lineParts R₀ R₁ C T x).1.2),
        fun s ↦ h ((lineParts R₀ R₁ C T x).2 s)) := by
  induction x using TensorProduct.induction_on with
  | zero => simp; rfl
  | tmul c x => simp [lineParts_tmul, tensorMap, chartFunctor]
  | add x y hx hy =>
    rw [map_add, map_add, hx, hy, map_add]
    simp [Pi.add_def]

/-- With further functions the kernel stays finite-dimensional. -/
theorem finiteDimensional_ker_lineSum
    [FiniteDimensional k (LinearMap.ker (lineDifference a₀ a₁ t))] :
    FiniteDimensional k (LinearMap.ker (lineSum a₀ a₁ t f)) := by
  refine Module.Finite.of_fg (Submodule.fg_of_fg_map_of_fg_inf_ker
    (LinearMap.snd k (R₀ × R₁) (T → k)) (IsNoetherian.noetherian _) ?_)
  have h : LinearMap.ker (lineSum a₀ a₁ t f) ⊓ LinearMap.ker (LinearMap.snd k (R₀ × R₁) (T → k)) =
      (LinearMap.ker (lineDifference a₀ a₁ t)).map (LinearMap.inl k (R₀ × R₁) (T → k)) := by
    ext ⟨x, c⟩
    simp only [Submodule.mem_inf, LinearMap.mem_ker, LinearMap.snd_apply, Submodule.mem_map,
      LinearMap.inl_apply, Prod.mk.injEq, lineSum, LinearMap.coprod_apply]
    constructor
    · rintro ⟨hx, rfl⟩
      exact ⟨x, by simpa using hx, rfl, rfl⟩
    · rintro ⟨y, hy, rfl, rfl⟩
      simpa using hy
  rw [h]
  exact (Module.Finite.iff_fg.mp inferInstance).map _

/-- **The solutions over one line have coordinates**, if the functions span the cohomology. -/
theorem exists_lineCoordinates [FiniteDimensional k (LinearMap.ker (lineDifference a₀ a₁ t))]
    (hf : Submodule.span k (Set.range f) ⊔ LinearMap.range (lineDifference a₀ a₁ t) = ⊤) :
    ∃ (n : ℕ) (κ : ∀ C : CommAlgCat.{u} k, (R₀ ⊗[k] C × R₁ ⊗[k] C) × (T → C) → Fin n → C),
      (∀ {C D : CommAlgCat.{u} k} (h : C ⟶ D) (x : (R₀ ⊗[k] C × R₁ ⊗[k] C) × (T → C)) (i : Fin n),
        h (κ C x i) = κ D (((chartFunctor R₀).map h x.1.1, (chartFunctor R₁).map h x.1.2),
          fun s ↦ h (x.2 s)) i) ∧
      ∀ C, Function.Bijective fun x ↦ (lineSumOver a₀ a₁ t f C x, κ C x) := by
  have := finiteDimensional_ker_lineSum a₀ a₁ t f
  have hr : LinearMap.range (lineSum a₀ a₁ t f) = ⊤ := by
    rw [lineSum, LinearMap.range_coprod, Fintype.range_linearCombination, sup_comm, hf]
  have : Subsingleton (R ⧸ LinearMap.range (lineSum a₀ a₁ t f)) :=
    Submodule.Quotient.subsingleton_iff.mpr hr
  obtain ⟨S⟩ := exists_linearSolver (lineSum a₀ a₁ t f)
  have h0 : IsEmpty (Fin (Module.finrank k (R ⧸ LinearMap.range (lineSum a₀ a₁ t f)))) := by
    rw [Module.finrank_zero_of_subsingleton]
    infer_instance
  refine ⟨_, fun C x i ↦ coord (S.kerCoord i) ((lineParts R₀ R₁ C T).symm x),
    fun {C D} h x i ↦ ?_, fun C ↦ ⟨fun x y hxy ↦ ?_, fun ⟨c, y⟩ ↦ ?_⟩⟩
  · obtain ⟨z, rfl⟩ := (lineParts R₀ R₁ C T).surjective x
    dsimp only
    rw [← lineParts_tensorMap, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply,
      coord_tensorMap]
  · obtain ⟨z, rfl⟩ := (lineParts R₀ R₁ C T).surjective x
    obtain ⟨w, rfl⟩ := (lineParts R₀ R₁ C T).surjective y
    simp only [lineSumOver_lineParts, LinearEquiv.symm_apply_apply, Prod.mk.injEq,
      EmbeddingLike.apply_eq_iff_eq] at hxy
    exact congrArg _ ((S.eq_solution hxy.1).trans (by rw [hxy.2, ← S.eq_solution rfl]))
  · refine ⟨lineParts R₀ R₁ C T (S.solution ((TensorProduct.comm k C R).symm c) y), ?_⟩
    simp only [lineSumOver_lineParts, LinearEquiv.symm_apply_apply, S.coord_solution]
    rw [S.map_solution _ fun i ↦ h0.elim i, LinearEquiv.apply_symm_apply]

end BunUnipotent
