import Canon.Lemmas.LanglandsStatement.Whittaker.RegularKoszul
import Canon.Lemmas.MainEquivalence.Koszul.PolynomialModule
import Mathlib.Data.Finsupp.Weight

/-!
# Shifted variables are a regular family

For commuting endomorphisms `σ_i` of `M` the operators `t_i + σ_i` on `M[t_i]` are a regular
family with quotient `M`. So they may be left out of a Koszul complex over `M[t_i]`.
-/

noncomputable section

open CategoryTheory

universe v u

namespace MvPolynomialModule

variable {A : Type*} {ι M : Type*} [CommRing A] [AddCommGroup M] [Module A M]
  (σ : ι → Module.End A M)

/-- The operator `t_i + σ_i`. -/
def shiftedVar (i : ι) : Module.End A (MvPolynomialModule ι M) :=
  var A M i + coeffs (σ i)

@[simp]
theorem shiftedVar_single (i : ι) (a : ι →₀ ℕ) (m : M) :
    shiftedVar σ i (Finsupp.single a m) =
      Finsupp.single (a + Finsupp.single i 1) m + Finsupp.single a (σ i m) := by
  simp [shiftedVar]

/-- The shifted variables are injective. -/
theorem injective_shiftedVar (i : ι) : Function.Injective (shiftedVar σ i) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  by_contra h0
  obtain ⟨a, ha, hmax⟩ := x.support.exists_max_image (fun a => a i)
    (Finsupp.support_nonempty_iff.2 h0)
  have h1 : x (a + Finsupp.single i 1) = 0 := by
    by_contra h
    simpa using hmax _ (Finsupp.mem_support_iff.2 h)
  have h2 := DFunLike.congr_fun hx (a + Finsupp.single i 1)
  rw [shiftedVar, LinearMap.add_apply, Finsupp.add_apply, var_apply_add_single, coeffs_apply, h1,
    map_zero, add_zero] at h2
  exact Finsupp.mem_support_iff.1 ha h2

/-- The substitution `t_i ↦ -σ_i`. -/
def evalVar (i : ι) : Module.End A (MvPolynomialModule ι M) :=
  Finsupp.lsum A fun a => Finsupp.lsingle (a.erase i) ∘ₗ (-σ i) ^ a i

@[simp]
theorem evalVar_single (i : ι) (a : ι →₀ ℕ) (m : M) :
    evalVar σ i (Finsupp.single a m) = Finsupp.single (a.erase i) (((-σ i) ^ a i) m) := by
  simp [evalVar]

/-- The substitution kills `t_i + σ_i`. -/
theorem evalVar_mul_shiftedVar (i : ι) : evalVar σ i * shiftedVar σ i = 0 :=
  Finsupp.lhom_ext fun a m => by
    have h : (a + Finsupp.single i 1).erase i = a.erase i := by
      ext k
      rcases eq_or_ne k i with rfl | hk <;> simp [*]
    simp [h, pow_succ]

variable {σ} in
/-- The substitution for `t_i` commutes with the other shifted variables. -/
theorem commute_evalVar_shiftedVar (hσ : ∀ i j, Commute (σ i) (σ j)) {i j : ι} (h : i ≠ j) :
    Commute (evalVar σ i) (shiftedVar σ j) :=
  Finsupp.lhom_ext fun a m => by
    have h' : (a + Finsupp.single j 1).erase i = a.erase i + Finsupp.single j 1 := by
      ext k
      rcases eq_or_ne k i with rfl | hk <;> simp [*]
    have h₂ : σ j (((-σ i) ^ a i) m) = ((-σ i) ^ a i) (σ j m) :=
      (LinearMap.congr_fun ((hσ i j).neg_left.pow_left (a i)).eq m).symm
    simp [h', h, h₂]

/-- The substitution changes a polynomial by a multiple of `t_i + σ_i`. -/
theorem sub_evalVar_mem_range (i : ι) (x : MvPolynomialModule ι M) :
    x - evalVar σ i x ∈ LinearMap.range (shiftedVar σ i) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    rw [map_add, add_sub_add_comm]
    exact add_mem hx hy
  | single a m =>
    induction h : a i generalizing a m with
    | zero =>
      simp [h, Finsupp.erase_of_notMem_support]
    | succ k ih =>
      have ha : a - Finsupp.single i 1 + Finsupp.single i 1 = a :=
        tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (by omega))
      have e : Finsupp.single a m = shiftedVar σ i (Finsupp.single (a - Finsupp.single i 1) m) -
          Finsupp.single (a - Finsupp.single i 1) (σ i m) := by
        simp [ha]
      have h₀ := LinearMap.congr_fun (evalVar_mul_shiftedVar σ i)
        (Finsupp.single (a - Finsupp.single i 1) m)
      rw [Module.End.mul_apply, LinearMap.zero_apply] at h₀
      rw [e, map_sub, h₀, zero_sub, sub_neg_eq_add, sub_add]
      exact sub_mem ⟨_, rfl⟩ (ih _ _ (by simp [h]))

variable {σ} in
/-- The substitution for the variables of a finite set. -/
theorem exists_eval (hσ : ∀ i j, Commute (σ i) (σ j)) (p : Finset ι) :
    ∃ E : Module.End A (MvPolynomialModule ι M), (∀ i ∈ p, E * shiftedVar σ i = 0) ∧
      (∀ i ∉ p, Commute E (shiftedVar σ i)) ∧
      (∀ x, x - E x ∈ ⨆ i ∈ p, LinearMap.range (shiftedVar σ i)) ∧
      ∀ m, E (Finsupp.single 0 m) = Finsupp.single 0 m := by
  classical
  induction p using Finset.induction_on with
  | empty => exact ⟨1, by simp, fun i _ => Commute.one_left _, by simp, by simp⟩
  | insert j p hj ih =>
    obtain ⟨E, h₁, h₂, h₃, h₄⟩ := ih
    refine ⟨evalVar σ j * E, fun i hi => ?_, fun i hi => ?_, fun x => ?_, fun m => by simp [h₄]⟩
    · rcases Finset.mem_insert.1 hi with rfl | hi
      · rw [mul_assoc, (h₂ _ hj).eq, ← mul_assoc, evalVar_mul_shiftedVar, zero_mul]
      · rw [mul_assoc, h₁ i hi, mul_zero]
    · rw [Finset.mem_insert, not_or] at hi
      exact (commute_evalVar_shiftedVar hσ (Ne.symm hi.1)).mul_left (h₂ i hi.2)
    · rw [Finset.iSup_insert, ← sub_add_sub_cancel x (E x), add_comm]
      exact Submodule.add_mem_sup (sub_evalVar_mem_range σ j _) (h₃ x)

/-- Every polynomial is a constant up to multiples of the `t_i + σ_i`. -/
theorem exists_sub_single_mem (x : MvPolynomialModule ι M) :
    ∃ m, x - Finsupp.single 0 m ∈ ⨆ i, LinearMap.range (shiftedVar σ i) := by
  induction x using Finsupp.induction_linear with
  | zero => exact ⟨0, by simp⟩
  | add x y hx hy =>
    obtain ⟨m, hm⟩ := hx
    obtain ⟨m', hm'⟩ := hy
    exact ⟨m + m', by
      rw [Finsupp.single_add, add_sub_add_comm]
      exact add_mem hm hm'⟩
  | single a m =>
    induction h : a.degree generalizing a m with
    | zero =>
      rw [Finsupp.degree_eq_zero_iff] at h
      exact ⟨m, by simp [h]⟩
    | succ k ih =>
      obtain ⟨i, hi⟩ : ∃ i, a i ≠ 0 := by
        by_contra! h'
        simp [Finsupp.ext (g := 0) h'] at h
      have ha : a - Finsupp.single i 1 + Finsupp.single i 1 = a :=
        tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (by omega))
      obtain ⟨m', hm'⟩ := ih (a - Finsupp.single i 1) (-σ i m) (by
        rw [← ha, map_add, Finsupp.degree_single] at h
        omega)
      refine ⟨m', ?_⟩
      have e : Finsupp.single a m = shiftedVar σ i (Finsupp.single (a - Finsupp.single i 1) m) +
          Finsupp.single (a - Finsupp.single i 1) (-σ i m) := by
        simp [ha]
      rw [e, add_sub_assoc]
      exact add_mem (Submodule.mem_iSup_of_mem i ⟨_, rfl⟩) hm'

/-- **Shifted variables are a regular family.** For commuting endomorphisms `σ_i` of `M` the
operators `t_i + σ_i` on `M[t_i]` are a regular family with quotient `M`. -/
theorem exists_isRegularFamily_shiftedVar {n : ℕ} {σ : Fin n → Module.End A M}
    (hσ : ∀ i j, Commute (σ i) (σ j)) :
    ∃ a : MvPolynomialModule (Fin n) M →ₗ[A] M, (∀ m, a (Finsupp.single 0 m) = m) ∧
      CochainComplex.IsRegularFamily (shiftedVar σ) a := by
  obtain ⟨E, h₁, -, -, h₄⟩ := exists_eval hσ Finset.univ
  have h : ∀ i x, (Finsupp.lapply 0 ∘ₗ E) (shiftedVar σ i x) = 0 := fun i x => by
    have := LinearMap.congr_fun (h₁ i (Finset.mem_univ i)) x
    rw [LinearMap.comp_apply, ← Module.End.mul_apply, this, LinearMap.zero_apply, map_zero]
  have hs : ∀ m, (Finsupp.lapply 0 ∘ₗ E) (Finsupp.single 0 m) = m := fun m => by simp [h₄]
  refine ⟨Finsupp.lapply 0 ∘ₗ E, hs, fun m => ⟨_, hs m⟩, le_antisymm (fun x hx => ?_) ?_,
    fun j x hx => ?_⟩
  · obtain ⟨m, hm⟩ := exists_sub_single_mem σ x
    have hle : ⨆ i, LinearMap.range (shiftedVar σ i) ≤ LinearMap.ker (Finsupp.lapply 0 ∘ₗ E) :=
      iSup_le fun i => by
        rintro _ ⟨y, rfl⟩
        exact h i y
    have hm' := hle hm
    rw [LinearMap.mem_ker, map_sub, LinearMap.mem_ker.1 hx, hs, zero_sub, neg_eq_zero] at hm'
    simpa [hm'] using hm
  · exact iSup_le fun i => by
      rintro _ ⟨y, rfl⟩
      exact h i y
  · obtain ⟨F, g₁, g₂, g₃, -⟩ := exists_eval hσ (Finset.univ.filter (· < j))
    have hle : ⨆ i : {i // i < j}, LinearMap.range (shiftedVar σ i.1) ≤ LinearMap.ker F :=
      iSup_le fun i => by
        rintro _ ⟨y, rfl⟩
        exact LinearMap.congr_fun (g₁ i.1 (by simp [i.2])) y
    have h0 : F x = 0 := injective_shiftedVar σ j (by
      have := LinearMap.congr_fun (g₂ j (by simp)).eq x
      rw [Module.End.mul_apply, Module.End.mul_apply, LinearMap.mem_ker.1 (hle hx)] at this
      rw [← this, map_zero])
    have := g₃ x
    rw [h0, sub_zero] at this
    simpa [iSup_subtype] using this

end MvPolynomialModule

end
