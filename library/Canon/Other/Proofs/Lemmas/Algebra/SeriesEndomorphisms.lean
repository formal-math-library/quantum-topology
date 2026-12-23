import Canon.Other.Proofs.Algebra.CompletedTensorPower
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Algebra.Algebra.Opposite

/-!
# Series over opposite algebras and of endomorphisms

## Main definitions

* `Canon.HAdic.unopSeriesHom`: series over the opposite algebra as opposite series.
* `Canon.HAdic.seriesEndAct`: a series of endomorphisms of an algebra acting on series over it.
* `Canon.HAdic.applyAt`, `applyOpAt`: its value at a series, as a linear map.
-/

open PowerSeries MulOpposite

noncomputable section

namespace Canon.HAdic

variable {k : Type*} [CommRing k] {A B : Type*} [Ring A] [Algebra k A] [Ring B] [Algebra k B]

/-- Series over the opposite algebra, as the opposite of the series over the algebra. -/
def unopSeriesHom : PowerSeries Aᵐᵒᵖ →ₐ[k] (PowerSeries A)ᵐᵒᵖ :=
  AlgHom.ofLinearMap
    { toFun := fun u ↦ op (PowerSeries.mk fun N ↦ (coeff N u).unop)
      map_add' := fun u v ↦ unop_injective (by ext; simp)
      map_smul' := fun r u ↦ unop_injective (by ext; simp) }
    (unop_injective (by ext N; rcases N with _ | N <;> simp [coeff_one]))
    (fun u v ↦ unop_injective (by
      ext N
      simp only [LinearMap.coe_mk, AddHom.coe_mk, unop_op, unop_mul, coeff_mk, coeff_mul,
        Finset.unop_sum]
      rw [← Finset.Nat.sum_antidiagonal_swap]
      rfl))

/-- The coefficients of the opposite series. -/
theorem coeff_unop_unopSeriesHom (u : PowerSeries Aᵐᵒᵖ) (N : ℕ) :
    coeff N (unopSeriesHom (k := k) u).unop = (coeff N u).unop := by
  simp [unopSeriesHom]

/-- Series of endomorphisms act on series. -/
def seriesEndAct : PowerSeries (Module.End k A) →ₐ[k] Module.End k (PowerSeries A) :=
  AlgHom.ofLinearMap
    { toFun := fun G ↦
        { toFun := fun z ↦ PowerSeries.mk fun N ↦
            ∑ p ∈ Finset.HasAntidiagonal.antidiagonal N, coeff p.1 G (coeff p.2 z)
          map_add' := fun x y ↦ by ext; simp [Finset.sum_add_distrib]
          map_smul' := fun r x ↦ by ext; simp [Finset.smul_sum] }
      map_add' := fun G H ↦ by ext; simp [Finset.sum_add_distrib]
      map_smul' := fun r G ↦ by ext; simp [Finset.smul_sum] }
    (by
      ext z N
      simp only [LinearMap.coe_mk, AddHom.coe_mk, coeff_mk, Module.End.one_apply]
      rw [Finset.sum_eq_single (0, N)]
      · simp
      · intro p hp hne
        have : p.1 ≠ 0 := fun h ↦
          hne (Prod.ext h (by simpa [h] using Finset.HasAntidiagonal.mem_antidiagonal.1 hp))
        simp [coeff_one, this]
      · simp)
    (fun G H ↦ by
      ext z N
      simp only [LinearMap.coe_mk, AddHom.coe_mk, coeff_mk, Module.End.mul_apply, coeff_mul,
        map_sum, LinearMap.sum_apply, Finset.sum_sigma']
      apply Finset.sum_nbij' (fun ⟨⟨_, j⟩, ⟨a, b⟩⟩ ↦ ⟨(a, b + j), (b, j)⟩)
        (fun ⟨⟨a, _⟩, ⟨b, j⟩⟩ ↦ ⟨(a + b, j), (a, b)⟩) <;>
        aesop (add simp [add_assoc]))

/-- The coefficients of the action of a series of endomorphisms. -/
theorem coeff_seriesEndAct (G : PowerSeries (Module.End k A)) (z : PowerSeries A) (N : ℕ) :
    coeff N (seriesEndAct G z) =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal N, coeff p.1 G (coeff p.2 z) := by
  simp [seriesEndAct]

/-- Multiplication on the right, as a representation of the opposite algebra. -/
def mulRightEnd : Aᵐᵒᵖ →ₐ[k] Module.End k A :=
  AlgHom.ofLinearMap
    { toFun := fun a ↦ LinearMap.mulRight k a.unop
      map_add' := fun a b ↦ by ext; simp [mul_add]
      map_smul' := fun r a ↦ by ext; simp }
    (by ext; simp) (fun a b ↦ by ext; simp [mul_assoc])

/-- Multiplications on the two sides commute. -/
theorem commute_lmul_mulRightEnd (a : A) (b : Aᵐᵒᵖ) :
    Commute (Algebra.lmul k A a) (mulRightEnd b) :=
  LinearMap.ext fun z ↦ by simp [mulRightEnd, mul_assoc]

/-- Left multiplications in each degree act as left multiplication by the series. -/
theorem seriesEndAct_lmul (u z : PowerSeries A) :
    seriesEndAct (mapAlgHom (Algebra.lmul k A) u) z = u * z := by
  ext N
  simp [coeff_seriesEndAct, mapAlgHom_apply, coeff_mul]

/-- Right multiplications in each degree act as right multiplication by the series. -/
theorem seriesEndAct_mulRightEnd (u : PowerSeries Aᵐᵒᵖ) (z : PowerSeries A) :
    seriesEndAct (mapAlgHom (mulRightEnd (k := k)) u) z = z * (unopSeriesHom (k := k) u).unop := by
  ext N
  rw [coeff_seriesEndAct, coeff_mul, ← Finset.Nat.sum_antidiagonal_swap]
  simp [mapAlgHom_apply, coeff_unop_unopSeriesHom, mulRightEnd]

/-- A linear family of operators on series that commutes with `ℏ` keeps an ideal containing a
power of `ℏ` if its values at constants do. -/
theorem apply_mem_of_apply_C_mem (F : PowerSeries B →ₗ[k] Module.End k (PowerSeries A))
    (hX : ∀ w z, F (PowerSeries.X * w) z = PowerSeries.X * F w z)
    {T : TwoSidedIdeal (PowerSeries A)} {N : ℕ} (hN : PowerSeries.X ^ N ∈ T)
    (hC : ∀ b, ∀ z ∈ T, F (PowerSeries.C b) z ∈ T) (u : PowerSeries B) :
    ∀ z ∈ T, F u z ∈ T := by
  intro z hz
  have hXpow : ∀ i w, F (PowerSeries.X ^ i * w) z = PowerSeries.X ^ i * F w z := fun i w ↦ by
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ', mul_assoc, hX, ih, ← mul_assoc, ← pow_succ']
  have e : u = (∑ i ∈ Finset.range N, PowerSeries.X ^ i * PowerSeries.C (coeff i u)) +
      PowerSeries.X ^ N * PowerSeries.mk fun j ↦ coeff (j + N) u := by
    ext j
    simp only [map_add, map_sum, coeff_X_pow_mul', coeff_C]
    by_cases hj : j < N
    · rw [Finset.sum_eq_single_of_mem j (Finset.mem_range.2 hj)]
      · simp [show ¬ N ≤ j by omega]
      · intro i hi hne; split_ifs <;> first | rfl | omega
    · rw [Finset.sum_eq_zero fun i hi ↦ by
        have := Finset.mem_range.1 hi; split_ifs <;> first | rfl | omega]
      rw [if_pos (by omega), coeff_mk, zero_add, show j - N + N = j by omega]
  rw [e, map_add, map_sum, LinearMap.add_apply, LinearMap.sum_apply, hXpow]
  refine T.add_mem (sum_mem fun i _ ↦ ?_) (T.mul_mem_right _ _ hN)
  rw [hXpow]
  exact T.mul_mem_left _ _ (hC _ z hz)

/-- Left multiplications by images act as left multiplication. -/
theorem seriesEndAct_lmul_comp (f : B →ₐ[k] A) (u : PowerSeries B) (z : PowerSeries A) :
    seriesEndAct (mapAlgHom ((Algebra.lmul k A).comp f) u) z = mapAlgHom f u * z := by
  rw [← seriesEndAct_lmul (k := k)]
  congr 2

/-- Right multiplications by images act as right multiplication. -/
theorem seriesEndAct_mulRightEnd_comp (f : B →ₐ[k] A) (u : PowerSeries Bᵐᵒᵖ) (z : PowerSeries A) :
    seriesEndAct (mapAlgHom ((mulRightEnd (k := k)).comp (AlgHom.op f)) u) z =
      z * mapAlgHom f (unopSeriesHom (k := k) u).unop := by
  have e : (unopSeriesHom (k := k) (mapAlgHom (AlgHom.op f) u)).unop =
      mapAlgHom f (unopSeriesHom (k := k) u).unop := by
    ext N
    simp [coeff_unop_unopSeriesHom, mapAlgHom_apply]
  rw [← e, ← seriesEndAct_mulRightEnd]
  congr 2

/-- A two-sided ideal of series is closed under scalars. -/
theorem smul_mem_ideal (T : TwoSidedIdeal (PowerSeries A)) (c : k) {x : PowerSeries A}
    (hx : x ∈ T) : c • x ∈ T := by
  rw [Algebra.smul_def]
  exact T.mul_mem_left _ _ hx

/-- The values at a series of operators depending linearly on a series. -/
def applyAt (F : PowerSeries B →ₐ[k] Module.End k (PowerSeries A)) (z : PowerSeries A) :
    PowerSeries B →ₗ[k] PowerSeries A :=
  (LinearMap.applyₗ z) ∘ₗ F.toLinearMap

/-- The values at a series of operators depending linearly and contravariantly on a series. -/
def applyOpAt (F : PowerSeries B →ₐ[k] (Module.End k (PowerSeries A))ᵐᵒᵖ) (z : PowerSeries A) :
    PowerSeries B →ₗ[k] PowerSeries A :=
  (LinearMap.applyₗ z) ∘ₗ (MulOpposite.opLinearEquiv k).symm.toLinearMap ∘ₗ F.toLinearMap

/-- The values of `applyAt`. -/
@[simp] theorem applyAt_apply (F : PowerSeries B →ₐ[k] Module.End k (PowerSeries A))
    (z : PowerSeries A) (w : PowerSeries B) : applyAt F z w = F w z := rfl

/-- The values of `applyOpAt`. -/
@[simp] theorem applyOpAt_apply (F : PowerSeries B →ₐ[k] (Module.End k (PowerSeries A))ᵐᵒᵖ)
    (z : PowerSeries A) (w : PowerSeries B) : applyOpAt F z w = (F w).unop z := rfl

/-- Left multiplication by a series, as a linear map. -/
def seriesMulLeft (z : PowerSeries A) : PowerSeries A →ₗ[k] PowerSeries A :=
  LinearMap.mulLeft k z

/-- The values of `seriesMulLeft`. -/
@[simp] theorem seriesMulLeft_apply (z w : PowerSeries A) :
    seriesMulLeft (k := k) z w = z * w := rfl

/-- Linear maps of series that commute with `ℏ` agree if they agree on constants. -/
theorem linearMap_ext_of_apply_C {L M : PowerSeries B →ₗ[k] PowerSeries A}
    (hL : ∀ w, L (PowerSeries.X * w) = PowerSeries.X * L w)
    (hM : ∀ w, M (PowerSeries.X * w) = PowerSeries.X * M w)
    (h : ∀ b, L (PowerSeries.C b) = M (PowerSeries.C b)) (u : PowerSeries B) : L u = M u := by
  have key : ∀ N, ∀ u, coeff N (L u - M u) = 0 := by
    intro N
    induction N with
    | zero =>
      intro u
      have e : u = PowerSeries.C (coeff 0 u) +
          PowerSeries.X * PowerSeries.mk fun j ↦ coeff (j + 1) u := by
        ext j; rcases j with _ | j <;> simp
      rw [e, map_add, map_add, hL, hM, h, add_sub_add_left_eq_sub, ← mul_sub, coeff_zero_X_mul]
    | succ N ih =>
      intro u
      have e : u = PowerSeries.C (coeff 0 u) +
          PowerSeries.X * PowerSeries.mk fun j ↦ coeff (j + 1) u := by
        ext j; rcases j with _ | j <;> simp
      rw [e, map_add, map_add, hL, hM, h, add_sub_add_left_eq_sub, ← mul_sub, coeff_succ_X_mul]
      exact ih _
  exact sub_eq_zero.1 (PowerSeries.ext fun N ↦ (key N u).trans (map_zero _).symm)

/-- Three pairwise commuting maps commute as a family. -/
theorem commute_vecThree {f g h : A →ₐ[k] B} (fg : ∀ x y, Commute (f x) (g y))
    (fh : ∀ x y, Commute (f x) (h y)) (gh : ∀ x y, Commute (g x) (h y)) (i j : Fin 3)
    (hij : i ≠ j) (x y : A) : Commute (![f, g, h] i x) (![f, g, h] j y) := by
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · exact fg x y
  · exact fh x y
  · exact (fg y x).symm
  · exact absurd rfl hij
  · exact gh x y
  · exact (fh y x).symm
  · exact (gh y x).symm
  · exact absurd rfl hij

end Canon.HAdic

end
