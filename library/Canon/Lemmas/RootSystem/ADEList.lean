/-
The indecomposable data of type `A`, `D`, `E` are those of the diagrams `A_n`, `D_n`, `E₆`, `E₇`,
`E₈`.
-/
import Canon.RootSystem.SimplyLaced
import Canon.Lemmas.RootSystem.FiniteType
import Canon.Lemmas.RootSystem.FiniteTypeExamples
import Canon.Lemmas.RootSystem.SimplyLaced
import Canon.Lemmas.RootSystem.TypeAFinite
import Canon.Lemmas.LieAlgebra.Classification.CartanMatrixClassification

/-!
# The list of diagrams of type `A`, `D`, `E`

* `QuantumGroup.CartanDatum.isADE_typeD`, `isADE_typeE6`, `isADE_typeE7`: the data of `D_n`,
  `E₆`, `E₇` are of type `A`, `D`, `E`; `not_isADE_typeF4`: that of `F₄` is not.
* `QuantumGroup.CartanDatum.IsADE.exists_equiv`: an indecomposable datum of type `A`, `D`, `E`
  is, after relabelling, one of `A_n` (`n ≥ 1`), `D_n` (`n ≥ 4`), `E₆`, `E₇`, `E₈`.
* `QuantumGroup.CartanDatum.isADE_iff_of_isIndecomposable`: for an indecomposable datum type
  `A`, `D`, `E` is membership in this list with all symmetrizers `1`.
-/

namespace QuantumGroup

namespace CartanDatum

open FiniteTypes

/-- Type `D_n` is of type `A`, `D`, `E`, for `n ≥ 2`. -/
theorem isADE_typeD (m : ℕ) : (typeD (m + 2)).IsADE :=
  ⟨⟨fun _ => rfl, CartanMatrix.isSimplyLaced_D _⟩, isFiniteType_typeD m⟩

/-- Type `E₆` is of type `A`, `D`, `E`. -/
theorem isADE_typeE6 : typeE6.IsADE :=
  ⟨⟨fun _ => rfl, CartanMatrix.isSimplyLaced_E₆⟩, isFiniteType_typeE6⟩

/-- Type `E₇` is of type `A`, `D`, `E`. -/
theorem isADE_typeE7 : typeE7.IsADE :=
  ⟨⟨fun _ => rfl, CartanMatrix.isSimplyLaced_E₇⟩, isFiniteType_typeE7⟩

/-- Type `F₄` is of finite type and not of type `A`, `D`, `E`. -/
theorem not_isADE_typeF4 : typeF4.IsFiniteType ∧ ¬ typeF4.IsADE :=
  ⟨isFiniteType_typeF4, fun h => CartanMatrix.not_isSimplyLaced_F₄ h.1.2⟩

variable {I : Type*} [Fintype I] {C : CartanDatum I}

/-- The Cartan matrix of a datum of finite type is a Cartan matrix of finite type. -/
theorem IsFiniteType.cartanMatrix (hC : C.IsFiniteType) :
    CartanMatrix.IsFiniteType C.cartan := by
  refine ⟨C.cartan_diag, C.cartan_nonpos, fun i j h => (C.cartan_eq_zero_iff i j).1 h,
    fun x _ hx0 => ?_⟩
  by_contra hcon
  push Not at hcon
  refine (hC x hx0).not_ge ?_
  unfold rootNorm form
  refine Finset.sum_nonpos fun i _ => ?_
  have h : C.toWeight x i = (Matrix.mulVec C.cartan x) i := by
    rw [toWeight_apply]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have hd : (0 : ℤ) < C.d i := by exact_mod_cast C.d_pos i
  rw [h, mul_left_comm]
  exact mul_nonpos_of_nonneg_of_nonpos hd.le (hcon i)

/-- The Cartan matrix of an indecomposable datum is indecomposable. -/
theorem IsIndecomposable.cartanMatrix (hC : C.IsIndecomposable) :
    CartanMatrix.IsIndecomposable C.cartan := by
  classical
  intro p i j hi hp
  have h := hC.2 (Finset.univ.filter p) ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩⟩
    fun a ha b hb => by
      by_contra hab
      exact hb (Finset.mem_filter.2 ⟨Finset.mem_univ _, hp a b (Finset.mem_filter.1 ha).2
        fun h0 => hab ((C.cartan_eq_zero_iff b a).1 h0)⟩)
  exact (Finset.mem_filter.1 (h.symm ▸ Finset.mem_univ j)).2

/-- An indecomposable datum of type `A`, `D`, `E` is, after relabelling, one of `A_n` for
`n ≥ 1`, `D_n` for `n ≥ 4`, `E₆`, `E₇`, `E₈`. -/
theorem IsADE.exists_equiv (h : C.IsADE) (hI : C.IsIndecomposable) :
    (∃ n, 1 ≤ n ∧ ∃ e : Fin n ≃ I, C.cartan.submatrix e e = CartanMatrix.A n) ∨
    (∃ n, 4 ≤ n ∧ ∃ e : Fin n ≃ I, C.cartan.submatrix e e = CartanMatrix.D n) ∨
    (∃ e : Fin 6 ≃ I, C.cartan.submatrix e e = CartanMatrix.E₆) ∨
    (∃ e : Fin 7 ≃ I, C.cartan.submatrix e e = CartanMatrix.E₇) ∨
    ∃ e : Fin 8 ≃ I, C.cartan.submatrix e e = CartanMatrix.E₈ := by
  classical
  have : Nonempty I := hI.1
  obtain ⟨n, X, hX, f, hf, hfX⟩ := h.2.cartanMatrix.isStandard hI.cartanMatrix
  let e : Fin n ≃ I := Equiv.ofBijective f hf
  have he : C.cartan.submatrix e e = X := hfX
  have hlaced : X.IsSimplyLaced := fun a b hab => by
    rw [← he]
    exact h.1.2 (e.injective.ne hab)
  cases hX with
  | A n hn => exact .inl ⟨n, hn, e, he⟩
  | D n hn => exact .inr (.inl ⟨n, hn, e, he⟩)
  | E₆ => exact .inr (.inr (.inl ⟨e, he⟩))
  | E₇ => exact .inr (.inr (.inr (.inl ⟨e, he⟩)))
  | E₈ => exact .inr (.inr (.inr (.inr ⟨e, he⟩)))
  | B n hn =>
    have hne : (⟨n - 2, by omega⟩ : Fin n) ≠ ⟨n - 1, by omega⟩ := by
      simp [Fin.ext_iff]; omega
    have h2 : CartanMatrix.B n ⟨n - 2, by omega⟩ ⟨n - 1, by omega⟩ = -2 := by
      simp [CartanMatrix.B, hne, show n - 2 + 1 = n - 1 by omega]
    rcases hlaced hne with h0 | h0 <;> rw [h2] at h0 <;> norm_num at h0
  | C n hn =>
    have hne : (⟨n - 1, by omega⟩ : Fin n) ≠ ⟨n - 2, by omega⟩ := by
      simp [Fin.ext_iff]; omega
    have h2 : CartanMatrix.C n ⟨n - 1, by omega⟩ ⟨n - 2, by omega⟩ = -2 := by
      simp [CartanMatrix.C, hne, show n - 2 + 1 = n - 1 by omega, show n - 1 + 1 ≠ n - 2 by omega]
    rcases hlaced hne with h0 | h0 <;> rw [h2] at h0 <;> norm_num at h0
  | F₄ => exact absurd hlaced CartanMatrix.not_isSimplyLaced_F₄
  | G₂ => exact absurd hlaced CartanMatrix.not_isSimplyLaced_G₂

/-- A datum with all symmetrizers `1` whose Cartan matrix is, after relabelling, that of a
datum of type `A`, `D`, `E` is of that type. -/
theorem isADE_of_equiv {J : Type*} [Fintype J] {D : CartanDatum J} (hD : D.IsADE)
    (hd : ∀ i, C.d i = 1) (e : J ≃ I) (he : C.cartan.submatrix e e = D.cartan) : C.IsADE := by
  have hC : ∀ a b, C.cartan (e a) (e b) = D.cartan a b := fun a b =>
    congrFun (congrFun he a) b
  refine ⟨⟨hd, fun i j hij => ?_⟩, fun β hβ => ?_⟩
  · show C.cartan i j = 0 ∨ C.cartan i j = -1
    rw [← e.apply_symm_apply i, ← e.apply_symm_apply j, hC]
    exact hD.1.2 (e.symm.injective.ne hij)
  · have hne : β ∘ e ≠ 0 := fun h0 => hβ (funext fun i => by
      simpa using congrFun h0 (e.symm i))
    have hw : ∀ a, C.toWeight β (e a) = D.toWeight (β ∘ e) a := fun a => by
      rw [toWeight_apply, toWeight_apply, ← e.sum_comp]
      exact Finset.sum_congr rfl fun b _ => by simp [hC]
    have hn : C.rootNorm β = D.rootNorm (β ∘ e) := by
      unfold rootNorm form
      rw [← e.sum_comp]
      exact Finset.sum_congr rfl fun a _ => by simp [hw, hd, hD.1.1]
    exact hn ▸ hD.2 _ hne

/-- For an indecomposable datum, type `A`, `D`, `E` means: all symmetrizers are `1` and the
diagram is one of `A_n` (`n ≥ 1`), `D_n` (`n ≥ 4`), `E₆`, `E₇`, `E₈`. -/
theorem isADE_iff_of_isIndecomposable (hI : C.IsIndecomposable) :
    C.IsADE ↔ (∀ i, C.d i = 1) ∧
      ((∃ n, 1 ≤ n ∧ ∃ e : Fin n ≃ I, C.cartan.submatrix e e = CartanMatrix.A n) ∨
      (∃ n, 4 ≤ n ∧ ∃ e : Fin n ≃ I, C.cartan.submatrix e e = CartanMatrix.D n) ∨
      (∃ e : Fin 6 ≃ I, C.cartan.submatrix e e = CartanMatrix.E₆) ∨
      (∃ e : Fin 7 ≃ I, C.cartan.submatrix e e = CartanMatrix.E₇) ∨
      ∃ e : Fin 8 ≃ I, C.cartan.submatrix e e = CartanMatrix.E₈) := by
  refine ⟨fun h => ⟨h.1.1, h.exists_equiv hI⟩, fun ⟨hd, h⟩ => ?_⟩
  rcases h with ⟨n, _, e, he⟩ | ⟨n, hn, e, he⟩ | ⟨e, he⟩ | ⟨e, he⟩ | ⟨e, he⟩
  · exact isADE_of_equiv (D := typeA n) ⟨⟨fun _ => rfl, CartanMatrix.isSimplyLaced_A n⟩,
      isFiniteType_typeA n⟩ hd e he
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    exact isADE_of_equiv (isADE_typeD m) hd e he
  · exact isADE_of_equiv isADE_typeE6 hd e he
  · exact isADE_of_equiv isADE_typeE7 hd e he
  · exact isADE_of_equiv (D := typeE8) ⟨⟨fun _ => rfl, CartanMatrix.isSimplyLaced_E₈⟩,
      isFiniteType_typeE8⟩ hd e he

end CartanDatum

end QuantumGroup
