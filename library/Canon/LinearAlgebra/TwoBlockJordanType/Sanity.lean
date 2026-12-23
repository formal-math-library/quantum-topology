/-
Tests for endomorphisms of Jordan type (m, m).
-/
import Canon.AlgebraicGeometry.CautisKamnitzer.Variety
import Canon.LinearAlgebra.TwoBlockJordanType
import Canon.Lemmas.LinearAlgebra.TwoBlockJordanType
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.StdBasis

/-!
# Tests for `Module.End.HasTwoBlockJordanType`

* The shift of `ℂ^{2N}` with two blocks has type `(N, N)`, and over `ℂ` the type is conjugacy to it.
* The type forces dimension `2m`, `f ^ m = 0`, `f ^ (m - 1) ≠ 0` and a kernel of dimension two, so
  `m` is unique.
* The identity of a plane, the zero map of `ℂ⁴` as type `(2, 2)`, one block of size four and blocks
  of sizes `(2, 1, 1)` are no examples.
-/

namespace Module.End.TwoBlockJordanTypeSanity

open CautisKamnitzer

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

/-- The standard shift has type `(N, N)`. -/
theorem shift_hasType (N : ℕ) :
    HasTwoBlockJordanType (shift ℂ N : Module.End ℂ (Fin 2 × Fin N → ℂ)) N :=
  hasTwoBlockJordanType_iff_exists_shift.2 ⟨LinearEquiv.refl ℂ _, fun _ => rfl⟩

/-- Over `ℂ` the type is conjugacy to the standard shift. -/
theorem iff_conj_shift {V : Type} [AddCommGroup V] [Module ℂ V] (f : Module.End ℂ V) (m : ℕ) :
    f.HasTwoBlockJordanType m ↔
      ∃ e : (Fin 2 × Fin m → ℂ) ≃ₗ[ℂ] V, ∀ v, e (shift ℂ m v) = f (e v) :=
  hasTwoBlockJordanType_iff_exists_shift

/-- The space has dimension `2m`. -/
theorem finrank_eq {f : Module.End K V} {m : ℕ} (h : f.HasTwoBlockJordanType m) :
    Module.finrank K V = 2 * m := by
  obtain ⟨b, -, -⟩ := h
  simp [Module.finrank_eq_card_basis b]

/-- So `m` is determined. -/
theorem type_unique {f : Module.End K V} {m m' : ℕ} (h : f.HasTwoBlockJordanType m)
    (h' : f.HasTwoBlockJordanType m') : m = m' := by
  have := (finrank_eq h).symm.trans (finrank_eq h')
  omega

/-- The type is invariant under conjugation. -/
theorem hasType_conj {f : Module.End K V} {m : ℕ} (h : f.HasTwoBlockJordanType m)
    (e : V ≃ₗ[K] W) : (e.conj f).HasTwoBlockJordanType m := by
  obtain ⟨b, h0, h1⟩ := h
  refine ⟨b.map e, fun i j hj => ?_, fun i j j' hj => ?_⟩
  · simp [LinearEquiv.conj_apply, h0 i j hj]
  · simp [LinearEquiv.conj_apply, h1 i j j' hj]

theorem pow_apply_eq_zero {f : Module.End K V} {m : ℕ} {b : Module.Basis (Fin 2 × Fin m) K V}
    (h0 : ∀ (i : Fin 2) (j : Fin m), (j : ℕ) = 0 → f (b (i, j)) = 0)
    (h1 : ∀ (i : Fin 2) (j j' : Fin m), (j' : ℕ) = (j : ℕ) + 1 → f (b (i, j')) = b (i, j))
    (k : ℕ) (i : Fin 2) (j : Fin m) : (j : ℕ) < k → (f ^ k) (b (i, j)) = 0 := by
  induction k generalizing j with
  | zero => intro h; omega
  | succ k ih =>
    intro hj
    rw [pow_succ, Module.End.mul_apply]
    rcases Nat.eq_zero_or_pos (j : ℕ) with hj' | hj'
    · rw [h0 i j hj', map_zero]
    · rw [h1 i ⟨(j : ℕ) - 1, by omega⟩ j (by simp; omega)]
      exact ih _ (by simp; omega)

/-- An endomorphism of type `(m, m)` is killed by its `m`-th power. -/
theorem pow_eq_zero {f : Module.End K V} {m : ℕ} (h : f.HasTwoBlockJordanType m) :
    f ^ m = 0 := by
  obtain ⟨b, h0, h1⟩ := h
  exact b.ext fun ⟨i, j⟩ => by simpa using pow_apply_eq_zero h0 h1 m i j j.isLt

/-- Its `(m-1)`-st power is not zero. -/
theorem pow_pred_ne_zero {f : Module.End K V} {m : ℕ} (h : f.HasTwoBlockJordanType (m + 1)) :
    f ^ m ≠ 0 := by
  obtain ⟨b, -, h1⟩ := h
  have key : ∀ (k : ℕ) (hk : k < m + 1), (f ^ k) (b (0, ⟨k, hk⟩)) = b (0, 0) := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      rw [pow_succ, Module.End.mul_apply, h1 0 ⟨k, by omega⟩ ⟨k + 1, hk⟩ rfl]
      exact ih _
  intro hf
  exact b.ne_zero (0, 0) (by simpa [hf] using (key m (by omega)).symm)

/-- For `m ≥ 1` the kernel is two-dimensional: there are two blocks. -/
theorem finrank_ker {f : Module.End K V} {m : ℕ} (h : f.HasTwoBlockJordanType (m + 1)) :
    Module.finrank K (LinearMap.ker f) = 2 := by
  obtain ⟨b, h0, h1⟩ := h
  have hb : ∀ (v : V) (i : Fin 2) (j : Fin m),
      b.coord (i, j.castSucc) (f v) = b.coord (i, j.succ) v := by
    intro v i j
    refine LinearMap.congr_fun (b.ext (f₁ := b.coord (i, j.castSucc) ∘ₗ f)
      (f₂ := b.coord (i, j.succ)) fun ⟨a, c⟩ => ?_) v
    rcases Fin.eq_zero_or_eq_succ c with rfl | ⟨c, rfl⟩
    · simp [h0 a 0 rfl]
    · simp [h1 a c.castSucc c.succ rfl, Finsupp.single_apply]
  have hker : LinearMap.ker f = Submodule.span K (Set.range fun i : Fin 2 => b (i, 0)) := by
    refine le_antisymm (fun v hv => ?_) (Submodule.span_le.2 ?_)
    · rw [← b.sum_repr v]
      refine Submodule.sum_mem _ fun p _ => ?_
      obtain ⟨a, c⟩ := p
      rcases Fin.eq_zero_or_eq_succ c with rfl | ⟨c, rfl⟩
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
      · have := hb v a c
        rw [LinearMap.mem_ker.1 hv, map_zero] at this
        rw [show b.repr v (a, c.succ) = 0 from this.symm, zero_smul]
        exact zero_mem _
    · rintro _ ⟨i, rfl⟩
      exact h0 i 0 rfl
  rw [hker]
  exact (finrank_span_eq_card (b.linearIndependent.comp _ (Prod.mk_left_injective 0))).trans
    (Fintype.card_fin 2)

/-- The zero map of a plane has type `(1, 1)`. -/
theorem zero_hasType_one : (0 : Module.End ℚ (Fin 2 × Fin 1 → ℚ)).HasTwoBlockJordanType 1 :=
  ⟨Pi.basisFun ℚ _, fun _ _ _ => rfl, fun _ j j' h => absurd h (by omega)⟩

/-- The identity of a plane is not nilpotent. -/
theorem one_not_hasType_one :
    ¬ (1 : Module.End ℚ (Fin 2 × Fin 1 → ℚ)).HasTwoBlockJordanType 1 := fun h => by
  simpa using pow_eq_zero h

/-- The zero map of a space of dimension four has four blocks. -/
theorem zero_not_hasType_two :
    ¬ (0 : Module.End ℚ (Fin 2 × Fin 2 → ℚ)).HasTwoBlockJordanType 2 := fun h =>
  pow_pred_ne_zero h (by simp)

/-- One block of size four is not of type `(2, 2)`. -/
theorem oneBlock_not_hasType_two :
    ¬ HasTwoBlockJordanType (LinearMap.pi ![LinearMap.proj 1, LinearMap.proj 2, LinearMap.proj 3, 0]
        : Module.End ℚ (Fin 4 → ℚ)) 2 := fun h => by
  have := congrFun (LinearMap.congr_fun (pow_eq_zero h) (Pi.single 2 1)) 0
  simp [pow_two, Module.End.mul_apply] at this

/-- Blocks of sizes two, one and one are not of type `(2, 2)`: the kernel is too large. -/
theorem twoOneOne_not_hasType_two :
    ¬ HasTwoBlockJordanType
        (LinearMap.pi ![LinearMap.proj 1, 0, 0, 0] : Module.End ℚ (Fin 4 → ℚ)) 2 := by
  intro h
  have hle : Submodule.span ℚ (Set.range (Pi.basisFun ℚ (Fin 4) ∘ ![0, 2, 3])) ≤
      LinearMap.ker (LinearMap.pi ![LinearMap.proj 1, 0, 0, 0] : Module.End ℚ (Fin 4 → ℚ)) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨k, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    ext r
    fin_cases k <;> fin_cases r <;> simp
  have := Submodule.finrank_mono hle
  rw [finrank_ker (m := 1) h, finrank_span_eq_card
    ((Pi.basisFun ℚ (Fin 4)).linearIndependent.comp _ (by decide))] at this
  simp at this

end Module.End.TwoBlockJordanTypeSanity
