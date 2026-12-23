import Canon.NumberTheory.Automorphic.TraceFormula.ReductionTheory
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.FinTwo
import Mathlib.MeasureTheory.Group.FundamentalDomain
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.NumberTheory.ModularForms.Basic
import Mathlib.NumberTheory.NumberField.Completion.InfinitePlace
import Mathlib.Topology.Algebra.Constructions
import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

noncomputable section

open Set MeasureTheory NumberField AutomorphicForm Matrix.GeneralLinearGroup
open scoped Manifold

namespace ReductionTheorySanity

local notation "𝔸" => AdeleRing ℤ ℚ

theorem adele_fst_one : (1 : 𝔸).1 = 1 := rfl

theorem adele_fst_zero : (0 : 𝔸).1 = 0 := rfl

theorem adele_snd_one : (1 : 𝔸).2 = 1 := rfl

theorem adele_snd_zero : (0 : 𝔸).2 = 0 := rfl

theorem finiteAdele_one_apply (v : IsDedekindDomain.HeightOneSpectrum ℤ) :
    (1 : IsDedekindDomain.FiniteAdeleRing ℤ ℚ) v = 1 := rfl

theorem finiteAdele_zero_apply (v : IsDedekindDomain.HeightOneSpectrum ℤ) :
    (0 : IsDedekindDomain.FiniteAdeleRing ℤ ℚ) v = 0 := rfl

theorem infiniteAdele_one_apply (v : InfinitePlace ℚ) : (1 : InfiniteAdeleRing ℚ) v = 1 := rfl

theorem infiniteAdele_zero_apply (v : InfinitePlace ℚ) : (0 : InfiniteAdeleRing ℚ) v = 0 := rfl

theorem infiniteAdele_natCast_apply (v : InfinitePlace ℚ) (n : ℕ) :
    (n : InfiniteAdeleRing ℚ) v = n := rfl

theorem norm_natCast_infinitePlace (v : InfinitePlace ℚ) (n : ℕ) : ‖(n : v.Completion)‖ = n := by
  have h := InfinitePlace.Completion.Rat.norm_infinitePlace_completion v (n : ℚ)
  simpa using h

theorem measurableSet_of_subsingleton {X : Type*} [MeasurableSpace X] [Subsingleton X]
    (s : Set X) : MeasurableSet s := by
  rcases s.eq_empty_or_nonempty with h | ⟨x, hx⟩
  · rw [h]; exact .empty
  · rw [show s = univ from eq_univ_of_forall fun y => Subsingleton.elim x y ▸ hx]; exact .univ

theorem inv_subsingleton_apply {κ : Type*} [Subsingleton κ] {_f : Fintype κ} {_d : DecidableEq κ}
    (B : Matrix κ κ ℝ) (i₀ : κ) (h : B i₀ i₀ ≠ 0) (i j : κ) : B⁻¹ i j = (B i₀ i₀)⁻¹ := by
  have hB : B⁻¹ = Matrix.of fun _ _ => (B i₀ i₀)⁻¹ := by
    apply Matrix.inv_eq_left_inv
    ext k l
    rw [Matrix.mul_apply, Fintype.sum_subsingleton _ i₀, Matrix.one_apply, Matrix.of_apply,
      Subsingleton.elim k i₀, Subsingleton.elim l i₀, if_pos rfl, inv_mul_cancel₀ h]
  rw [hB, Matrix.of_apply]

instance : IsEmpty (standardBase 1).support :=
  ⟨fun i => i.1.2 (Subsingleton.elim _ _)⟩

/-- The simple root `e₁^* − e₂^*` of `GL(2)`. -/
def i₀ : (standardBase 2).support :=
  ⟨⟨(0, 1), by decide⟩, by simp [standardBase]⟩

theorem eq_i₀ (i : (standardBase 2).support) : i = i₀ := by
  obtain ⟨⟨⟨a, c⟩, hac⟩, hi⟩ := i
  simp only [standardBase, Finset.mem_filter, Finset.mem_univ, true_and] at hi
  apply Subtype.ext; apply Subtype.ext
  fin_cases a <;> fin_cases c <;> simp_all [i₀]

instance : Subsingleton (standardBase 2).support := ⟨fun i j => (eq_i₀ i).trans (eq_i₀ j).symm⟩

theorem gl2_root_apply (i : (standardBase 2).support) (H : Fin 2 → ℝ) :
    (rootPairing 2).toLinearMap ((rootPairing 2).root i.1) H = H 0 - H 1 := by
  rw [eq_i₀ i]; rfl

theorem parabolicSimpleRoot_empty {ι M N : Type*} [AddCommGroup M] [Module ℝ M] [AddCommGroup N]
    [Module ℝ N] {P : RootPairing ι ℝ M N} (b : P.Base) (i : {i : b.support // i ∉ (∅ : Set _)}) :
    b.parabolicSimpleRoot ∅ i = P.root i.1.1 := by
  simp [RootPairing.Base.parabolicSimpleRoot, RootPairing.Base.parabolicRestriction]

/-- The unipotent `u(n) = (1 a; 0 1)`, `a = n` at the infinite place and `0` at the finite ones. -/
def u (n : ℕ) : GL (Fin 2) 𝔸 :=
  upperRightHom ((⟨(n : InfiniteAdeleRing ℚ), 0⟩ : InfiniteAdeleRing ℚ ×
    IsDedekindDomain.FiniteAdeleRing ℤ ℚ) : 𝔸)

/-- The height of an element of `GL(2, 𝔸)` integral at every finite place with a unit `(1,1)`
entry is the Euclidean norm of its archimedean component. -/
theorem adelicHeight_id_gl2 (y : GL (Fin 2) 𝔸)
    (hfin : ∀ v (i j : Fin 2), ‖((y : Matrix (Fin 2) (Fin 2) 𝔸) i j).2 v‖ ≤ 1)
    (h00 : ∀ v, ‖((y : Matrix (Fin 2) (Fin 2) 𝔸) 0 0).2 v‖ = 1) :
    adelicHeight (MonoidHom.id _) y =
      √(∑ i, ∑ j, ‖((y : Matrix (Fin 2) (Fin 2) 𝔸) i j).1 default‖ ^ 2) := by
  simp only [adelicHeight, MonoidHom.id_apply, finprod_unique]
  have hv : ∀ v : IsDedekindDomain.HeightOneSpectrum ℤ, Finset.univ.sup' Finset.univ_nonempty
      (fun ij : Fin 2 × Fin 2 => ‖((y : Matrix (Fin 2) (Fin 2) 𝔸) ij.1 ij.2).2 v‖) = 1 :=
    fun v => le_antisymm (Finset.sup'_le _ _ fun ij _ => hfin v ij.1 ij.2)
      ((h00 v).symm.le.trans (Finset.le_sup' (fun ij : Fin 2 × Fin 2 =>
        ‖((y : Matrix (Fin 2) (Fin 2) 𝔸) ij.1 ij.2).2 v‖) (Finset.mem_univ (0, 0))))
  rw [finprod_congr hv, finprod_one, mul_one]

/-- `‖1‖ = √2` on `GL(2, 𝔸_ℚ)` (the Euclidean norm of the identity at `∞`; the
max norm would give `1`). -/
theorem adelicHeight_one_gl2 : adelicHeight (MonoidHom.id (GL (Fin 2) 𝔸)) 1 = √2 := by
  rw [adelicHeight_id_gl2]
  · simp [Fin.sum_univ_two, Matrix.one_apply, adele_fst_one, adele_fst_zero,
      infiniteAdele_one_apply, infiniteAdele_zero_apply]
    norm_num
  · intro v i j
    fin_cases i <;> fin_cases j <;>
      simp [adele_snd_one, adele_snd_zero, finiteAdele_one_apply, finiteAdele_zero_apply]
  · intro v
    simp [adele_snd_one, finiteAdele_one_apply]

/-- On `GL(1, 𝔸_ℚ)` the height is the product of the local absolute values `∏_v |y_v|_v` (the
content of the idèle `y`). -/
theorem adelicHeight_gl1 (y : GL (Fin 1) 𝔸) :
    adelicHeight (MonoidHom.id _) y =
      (∏ᶠ v : InfinitePlace ℚ, ‖((y : Matrix (Fin 1) (Fin 1) 𝔸) 0 0).1 v‖) *
        ∏ᶠ v : IsDedekindDomain.HeightOneSpectrum ℤ,
          ‖((y : Matrix (Fin 1) (Fin 1) 𝔸) 0 0).2 v‖ := by
  simp only [adelicHeight, MonoidHom.id_apply, Fin.sum_univ_one, Real.sqrt_sq (norm_nonneg _)]
  congr 1

/-- The height is nonnegative. -/
theorem adelicHeight_nonneg {G : Type*} [Group G] {m : ℕ} [NeZero m]
    (r : G →* GL (Fin m) 𝔸) (x : G) : 0 ≤ adelicHeight r x :=
  mul_nonneg (finprod_nonneg fun _ => Real.sqrt_nonneg _) (finprod_nonneg fun v =>
    (norm_nonneg _).trans (Finset.le_sup' (fun ij : Fin m × Fin m =>
      ‖((r x : Matrix (Fin m) (Fin m) 𝔸) ij.1 ij.2).2 v‖) (Finset.mem_univ (0, 0))))

/-- The height is unbounded: `‖u(n)‖ = √(n² + 2) ≥ n`. -/
theorem le_adelicHeight_u (n : ℕ) : (n : ℝ) ≤ adelicHeight (MonoidHom.id _) (u n) := by
  have hval : ((u n : GL (Fin 2) 𝔸) : Matrix (Fin 2) (Fin 2) 𝔸) =
      !![1, ((⟨(n : InfiniteAdeleRing ℚ), 0⟩ : InfiniteAdeleRing ℚ ×
        IsDedekindDomain.FiniteAdeleRing ℤ ℚ) : 𝔸); 0, 1] := rfl
  rw [adelicHeight_id_gl2]
  · rw [hval]
    refine (le_abs_self _).trans (Real.abs_le_sqrt ?_)
    have h := norm_natCast_infinitePlace (default : InfinitePlace ℚ) n
    simp only [Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one,
      infiniteAdele_natCast_apply, h]
    nlinarith
  · intro v i j
    rw [hval]
    fin_cases i <;> fin_cases j <;>
      simp [finiteAdele_one_apply, finiteAdele_zero_apply]
  · intro v
    rw [hval]
    simp [finiteAdele_one_apply]

/-- `G = ℝ²` written multiplicatively. -/
abbrev G₂ := Multiplicative (Fin 2 → ℝ)

/-- `H₀ = H_{P₀} : G → 𝔞₀`. -/
def H₂ : G₂ → Fin 2 → ℝ := Multiplicative.toAdd

theorem relInd_univ_eq_one (H : Fin 2 → ℝ) :
    (standardBase 2).relativeChamberIndicator ∅ univ H = 1 ↔ 0 < H 0 - H 1 := by
  unfold RootPairing.Base.relativeChamberIndicator
  split_ifs with hc
  · simp only [true_iff]
    have := hc ⟨i₀, trivial⟩ (notMem_empty _)
    rwa [parabolicSimpleRoot_empty, gl2_root_apply] at this
  · simp only [zero_ne_one, false_iff]
    intro h
    exact hc fun i hi => by rw [parabolicSimpleRoot_empty, gl2_root_apply]; exact h

theorem relInd_empty (H : Fin 2 → ℝ) :
    (standardBase 2).relativeChamberIndicator ∅ ∅ H = 1 := by
  unfold RootPairing.Base.relativeChamberIndicator
  exact if_pos fun i => i.2.elim

theorem mem_siegelSet_model (Θ : Set (standardBase 2).support) (T₁ : Fin 2 → ℝ) (x : G₂) :
    x ∈ siegelSet (standardBase 2) H₂ ⊤ ⊥ Θ T₁ {1} ↔
      (standardBase 2).relativeChamberIndicator ∅ Θ (H₂ x - T₁) = 1 := by
  constructor
  · rintro ⟨p, hp, a, -, k, hk, rfl, h⟩
    rw [mem_singleton_iff.1 hp, Subgroup.mem_bot.1 hk, one_mul, mul_one]
    exact h
  · intro h
    exact ⟨1, rfl, x, trivial, 1, one_mem _, by rw [one_mul, mul_one], h⟩

/-- `(1, 0) ∈ S^G(0, {1})` (`α(H) = 1 > 0`). -/
theorem siegelSet_gl2_mem :
    Multiplicative.ofAdd ![1, 0] ∈ siegelSet (standardBase 2) H₂ ⊤ ⊥ univ 0 {1} := by
  rw [mem_siegelSet_model, relInd_univ_eq_one]
  simp [H₂]

/-- `(0, 1) ∉ S^G(0, {1})`: the simple root is tested (`α(H) = -1`). -/
theorem siegelSet_gl2_not_mem :
    Multiplicative.ofAdd ![0, 1] ∉ siegelSet (standardBase 2) H₂ ⊤ ⊥ univ 0 {1} := by
  rw [mem_siegelSet_model, relInd_univ_eq_one]
  simp [H₂]

/-- `T₁` enters as `H(a) − T₁`: `0 ∈ S^G((0, 1), {1})` since `α(0 − (0, 1)) = 1 > 0`. -/
theorem siegelSet_gl2_shift :
    (1 : G₂) ∈ siegelSet (standardBase 2) H₂ ⊤ ⊥ univ ![0, 1] {1} := by
  rw [mem_siegelSet_model, relInd_univ_eq_one]
  simp [H₂]

/-- For `P = P₀` (`Θ = ∅`) the Siegel set has no condition: `S^{P₀}(T₁, ω) = ω A K`. -/
theorem siegelSet_gl2_minimal (T₁ : Fin 2 → ℝ) :
    siegelSet (standardBase 2) H₂ ⊤ ⊥ ∅ T₁ {1} = univ :=
  eq_univ_of_forall fun x => (mem_siegelSet_model _ _ x).2 (relInd_empty _)

theorem weight_gl2 {_f : Fintype (univ : Set (standardBase 2).support)}
    {_d : DecidableEq (univ : Set (standardBase 2).support)}
    (i : (univ : Set (standardBase 2).support)) (H : Fin 2 → ℝ) :
    ∑ j : (univ : Set (standardBase 2).support),
      (((standardBase 2).cartanMatrixIn ℝ).submatrix Subtype.val Subtype.val)⁻¹ i j *
        (rootPairing 2).toLinearMap ((rootPairing 2).root j.1.1) H = (H 0 - H 1) / 2 := by
  rw [Fintype.sum_subsingleton _ i, inv_subsingleton_apply _ i (by simp), gl2_root_apply]
  · simp only [Matrix.submatrix_apply, RootPairing.Base.cartanMatrixIn_apply_same]
    ring

theorem mem_truncatedSiegelSet_model (T₁ T : Fin 2 → ℝ) (x : G₂) :
    x ∈ truncatedSiegelSet (standardBase 2) H₂ ⊤ ⊥ univ T₁ T {1} ↔
      0 < (H₂ x - T₁) 0 - (H₂ x - T₁) 1 ∧ (H₂ x - T) 0 - (H₂ x - T) 1 ≤ 0 := by
  simp only [truncatedSiegelSet, mem_ofPred_eq, mem_siegelSet_model, relInd_univ_eq_one,
    weight_gl2]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, by linarith [h2 ⟨i₀, trivial⟩]⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun _ => by linarith⟩

/-- `(1, 0) ∈ S^G(0, (2, 0), {1})` (`ϖ((1, 0) − (2, 0)) = -1/2 ≤ 0`). -/
theorem truncatedSiegelSet_gl2_mem :
    Multiplicative.ofAdd ![1, 0] ∈
      truncatedSiegelSet (standardBase 2) H₂ ⊤ ⊥ univ 0 ![2, 0] {1} := by
  rw [mem_truncatedSiegelSet_model]
  simp [H₂]

/-- `(3, 0) ∈ S^G(0, {1})` is cut off by the truncation: `ϖ((3, 0) − (2, 0)) = 1/2 > 0`. -/
theorem truncatedSiegelSet_gl2_not_mem :
    Multiplicative.ofAdd ![3, 0] ∉
      truncatedSiegelSet (standardBase 2) H₂ ⊤ ⊥ univ 0 ![2, 0] {1} := by
  rw [mem_truncatedSiegelSet_model]
  simp [H₂]
  norm_num

/-- With `Γ = G`, `F^G((0, 1), T) = 1`, since the translate `(1, -1)(0, 1) = (1, 0)`
lies in `S^G(0, T)` although `(0, 1)` does not. -/
theorem truncationIndicator_gl2_translate :
    truncationIndicator (standardBase 2) H₂ ⊤ ⊥ ⊤ univ 0 ![2, 0] {1}
      (Multiplicative.ofAdd ![0, 1]) = 1 := by
  unfold truncationIndicator
  rw [if_pos]
  refine ⟨Multiplicative.ofAdd ![1, -1], trivial, ?_⟩
  rw [mem_truncatedSiegelSet_model]
  simp [H₂]

/-- With `ω = ∅` the truncated Siegel set is empty and `F^G = 0`. -/
theorem truncationIndicator_gl2_empty (x : G₂) :
    truncationIndicator (standardBase 2) H₂ ⊤ ⊥ ⊤ univ 0 0 ∅ x = 0 := by
  unfold truncationIndicator
  rw [if_neg]
  rintro ⟨γ, -, ⟨⟨p, hp, -⟩, -⟩⟩
  exact hp

theorem chamberInd_empty_eq_one (H : Fin 2 → ℝ) :
    (standardBase 2).chamberIndicator ∅ H = 1 ↔ 0 < H 0 - H 1 := by
  unfold RootPairing.Base.chamberIndicator
  split_ifs with hc
  · simp only [true_iff]
    have := hc ⟨i₀, notMem_empty _⟩
    rwa [parabolicSimpleRoot_empty, gl2_root_apply] at this
  · simp only [zero_ne_one, false_iff]
    intro h
    exact hc fun i => by rw [parabolicSimpleRoot_empty, gl2_root_apply]; exact h

theorem truncationIndicator_minimal (x : G₂) :
    truncationIndicator (standardBase 2) H₂ ⊤ ⊥ ⊥ ∅ 0 0 {1} x = 1 := by
  unfold truncationIndicator
  rw [if_pos]
  refine ⟨1, one_mem _, ?_, fun i => i.2.elim⟩
  rw [one_mul]
  exact (mem_siegelSet_model _ _ x).2 (relInd_empty _)

theorem mk_eq_mk_bot {x y : G₂} (h : (Quotient.mk _ x : Quotient (QuotientGroup.rightRel
    (⊥ : Subgroup G₂))) = Quotient.mk _ y) : x = y :=
  (mul_inv_eq_one.1 (Subgroup.mem_bot.1 (QuotientGroup.rightRel_apply.1 (Quotient.exact h)))).symm

/-- `(1, 0) ∈ G_{P₀}(0)` (`τ_{P₀}((1, 0)) = 1`). -/
theorem truncatedParabolicSet_gl2_mem :
    Quotient.mk _ (Multiplicative.ofAdd ![1, 0]) ∈
      truncatedParabolicSet (standardBase 2) H₂ ⊤ ⊥ ⊥ ⊥ ∅ 0 0 {1} := by
  refine ⟨_, rfl, truncationIndicator_minimal _, ?_⟩
  rw [chamberInd_empty_eq_one]
  simp [H₂]

/-- `(0, 1) ∉ G_{P₀}(0)`: `τ_{P₀}(H_{P₀}(x) − T)` is tested. -/
theorem truncatedParabolicSet_gl2_not_mem :
    Quotient.mk _ (Multiplicative.ofAdd ![0, 1]) ∉
      truncatedParabolicSet (standardBase 2) H₂ ⊤ ⊥ ⊥ ⊥ ∅ 0 0 {1} := by
  rintro ⟨x, hx, -, hτ⟩
  rw [mk_eq_mk_bot hx, chamberInd_empty_eq_one] at hτ
  norm_num [H₂] at hτ

/-- With `ω = ∅`, `F^{P₀} = 0` and `G_{P₀}(T) = ∅`: the truncation `F^P(x, T) = 1` is tested. -/
theorem truncatedParabolicSet_gl2_empty :
    truncatedParabolicSet (standardBase 2) H₂ ⊤ ⊥ ⊥ ⊥ ∅ 0 0 ∅ = ∅ := by
  refine eq_empty_of_forall_notMem fun q hq => ?_
  obtain ⟨x, -, hF, -⟩ := hq
  unfold truncationIndicator at hF
  rw [if_neg] at hF
  · exact zero_ne_one hF
  · rintro ⟨γ, -, ⟨⟨p, hp, -⟩, -⟩⟩
    exact hp

theorem relInd_gl1 (Θ : Set (standardBase 1).support) (H : Fin 1 → ℝ) :
    (standardBase 1).relativeChamberIndicator ∅ Θ H = 1 := by
  unfold RootPairing.Base.relativeChamberIndicator
  exact if_pos fun i => (IsEmpty.false i.1).elim

/-- The constant `1` is not rapidly decreasing, the height being unbounded on the
Siegel set. -/
theorem not_isRapidlyDecreasing_one :
    ¬ IsRapidlyDecreasing (standardBase 1) (fun _ : GL (Fin 2) 𝔸 => (0 : Fin 1 → ℝ)) ⊤ ⊥ {1} ⊤ ⊥
      (MonoidHom.id (GL (Fin 2) 𝔸)) fun _ => 1 := by
  intro h
  obtain ⟨C, hC⟩ := h 1 0 {1} subset_rfl isCompact_singleton
  obtain ⟨n, hn⟩ := exists_nat_gt (max C 1)
  have hmem : u n ∈ siegelSet (standardBase 1) (fun _ : GL (Fin 2) 𝔸 => (0 : Fin 1 → ℝ)) ⊤ ⊥
      univ 0 {1} := ⟨1, rfl, u n, trivial, 1, one_mem _, by rw [one_mul, mul_one], relInd_gl1 _ _⟩
  have h1 := hC (u n) hmem trivial
  have hh := le_adelicHeight_u n
  have hpos : 0 < adelicHeight (MonoidHom.id _) (u n) := by
    linarith [le_max_right C 1]
  rw [norm_one, pow_one, ← div_eq_mul_inv, le_div_iff₀ hpos, one_mul] at h1
  linarith [le_max_left C 1]

/-- Only `G(𝔸)¹` is tested: with `G₁ = 1` every function is rapidly decreasing. -/
theorem isRapidlyDecreasing_of_trivial_normOne
    (φ : Quotient (QuotientGroup.rightRel (⊥ : Subgroup (GL (Fin 2) 𝔸))) → ℂ) :
    IsRapidlyDecreasing (standardBase 1) (fun _ : GL (Fin 2) 𝔸 => (0 : Fin 1 → ℝ)) ⊤ ⊥ {1} ⊥ ⊥
      (MonoidHom.id (GL (Fin 2) 𝔸)) φ := by
  intro n T₁ ω _ _
  refine ⟨‖φ (Quotient.mk _ 1)‖ * adelicHeight (MonoidHom.id (GL (Fin 2) 𝔸)) 1 ^ n,
    fun x _ hx => ?_⟩
  rw [Subgroup.mem_bot.1 hx, adelicHeight_one_gl2, mul_assoc,
    mul_inv_cancel₀ (pow_ne_zero _ (by positivity)), mul_one]

theorem mem_contMDiffFunctions_bot (φ : GL (Fin 2) 𝔸 → ℂ) :
    φ ∈ contMDiffFunctions (⊥ : Subgroup (GL (Fin 2) 𝔸)) 𝓘(ℝ, PUnit)
      (1 : PUnit →* GL (Fin 2) 𝔸) (1 : PUnit →* GL (Fin 2) 𝔸) ⊤ := by
  refine Submodule.mem_iSup_of_mem ⟨⊤, isOpen_univ, isCompact_univ⟩ ?_
  refine (show _ ∧ _ ∧ _ from ⟨fun γ hγ x => ?_, fun k _ x => ?_, fun x => ?_⟩)
  · rw [Subgroup.mem_bot.1 hγ, one_mul]
  · rw [MonoidHom.one_apply, mul_one]
  · simp only [MonoidHom.one_apply, mul_one]
    exact contMDiff_const

/-- `φ = ‖·‖` is uniformly tempered (`N₀ = 1`). -/
theorem isUniformlyTempered_height :
    IsUniformlyTempered 𝓘(ℝ, PUnit) (1 : PUnit →* GL (Fin 2) 𝔸) (1 : PUnit →* GL (Fin 2) 𝔸) ⊥
      (MonoidHom.id _) fun x => (adelicHeight (MonoidHom.id _) x : ℂ) := by
  refine ⟨mem_contMDiffFunctions_bot _, 1, fun l => ?_⟩
  cases l with
  | nil =>
    refine ⟨1, fun x => ?_⟩
    show ‖((adelicHeight (MonoidHom.id (GL (Fin 2) 𝔸)) x : ℝ) : ℂ)‖ ≤ 1 * _ ^ 1
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (adelicHeight_nonneg _ x), one_mul,
      pow_one]
  | cons X l =>
    refine ⟨0, fun x => ?_⟩
    show ‖@id ℂ (mfderiv 𝓘(ℝ, PUnit) 𝓘(ℝ, ℂ) (fun g : PUnit => List.foldr
      (fun (X : PUnit) (ψ : GL (Fin 2) 𝔸 → ℂ) (y : GL (Fin 2) 𝔸) =>
        (mfderiv 𝓘(ℝ, PUnit) 𝓘(ℝ, ℂ) (fun g : PUnit => ψ (y * (1 : PUnit →* GL (Fin 2) 𝔸) g)) 1
          X : ℂ))
      (fun x => (adelicHeight (MonoidHom.id (GL (Fin 2) 𝔸)) x : ℂ)) l
      (x * (1 : PUnit →* GL (Fin 2) 𝔸) g)) 1 X)‖ ≤ 0 * _
    simp
    rfl

/-- `φ = e^{‖·‖}` outgrows every power of the height: it is not uniformly tempered. -/
theorem not_isUniformlyTempered_exp_height :
    ¬ IsUniformlyTempered 𝓘(ℝ, PUnit) (1 : PUnit →* GL (Fin 2) 𝔸) (1 : PUnit →* GL (Fin 2) 𝔸) ⊥
      (MonoidHom.id _) fun x => (Real.exp (adelicHeight (MonoidHom.id _) x) : ℂ) := by
  rintro ⟨-, N₀, h⟩
  obtain ⟨c, hc⟩ := h []
  obtain ⟨n, hn⟩ := exists_nat_gt (max (((N₀ + 1).factorial : ℝ) * c) 1)
  have h1 : ‖((Real.exp (adelicHeight (MonoidHom.id _) (u n)) : ℝ) : ℂ)‖ ≤
      c * adelicHeight (MonoidHom.id _) (u n) ^ N₀ := hc (u n)
  have htn := le_adelicHeight_u n
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at h1
  set t := adelicHeight (MonoidHom.id _) (u n)
  have htpos : 0 < t := by linarith [le_max_right (((N₀ + 1).factorial : ℝ) * c) 1]
  have h2 := Real.pow_div_factorial_le_exp (x := t) htpos.le (N₀ + 1)
  have hf : (0 : ℝ) < (N₀ + 1).factorial := by positivity
  rw [div_le_iff₀ hf] at h2
  have h3 : t ^ N₀ * t ≤ t ^ N₀ * (((N₀ + 1).factorial : ℝ) * c) := by
    have := mul_le_mul_of_nonneg_right h1 hf.le
    rw [← pow_succ]
    nlinarith
  have h4 := le_of_mul_le_mul_left h3 (pow_pos htpos N₀)
  linarith [le_max_left (((N₀ + 1).factorial : ℝ) * c) 1]

/-- With no proper standard parabolic (`GL(1)`: `Δ₀ = ∅`) every `φ ∈ L²` is cuspidal. -/
theorem cuspidalFunctions_gl1 {G : Type*} [Group G] [MeasurableSpace G] (Γ : Subgroup G)
    (μ : Measure (Quotient (QuotientGroup.rightRel Γ))) (dx : Measure G)
    (Nu : Set (standardBase 1).support → Subgroup G)
    (dn : ∀ Θ, Measure (Quotient (QuotientGroup.rightRel (Γ.subgroupOf (Nu Θ))))) :
    cuspidalFunctions (standardBase 1) Γ μ dx Nu dn = univ :=
  eq_univ_of_forall fun _ _ hΘ => (hΘ (eq_univ_of_forall fun i => (IsEmpty.false i).elim)).elim

/-- `G(𝔸) = N_P(𝔸) = ℤ`, which is not compact. -/
abbrev Z := Multiplicative ℤ

local instance : MeasurableSpace Z := ⊤

/-- `G(ℚ) = N_P(ℚ) = 2ℤ`. -/
def evens : Subgroup Z := AddSubgroup.toSubgroup (AddSubgroup.even ℤ)

/-- `N_P(𝔸) = ℤ` for every `P`. -/
def NuZ : Set (standardBase 2).support → Subgroup Z := fun _ => ⊤

/-- `G(ℚ)\G(𝔸) = 2ℤ\ℤ`, two points. -/
abbrev X₂ := Quotient (QuotientGroup.rightRel evens)

/-- `N_P(ℚ)\N_P(𝔸) = 2ℤ\ℤ`, two points. -/
abbrev Y₂ (Θ : Set (standardBase 2).support) :=
  Quotient (QuotientGroup.rightRel (evens.subgroupOf (NuZ Θ)))

/-- The class of an integer is that of `0` or of `1`. -/
theorem mk_eq (n : Z) : (Quotient.mk _ n : X₂) = Quotient.mk _ 1 ∨
    (Quotient.mk _ n : X₂) = Quotient.mk _ (Multiplicative.ofAdd 1) := by
  rcases Int.even_or_odd n.toAdd with h | h
  · exact .inl (Quotient.sound (QuotientGroup.rightRel_apply.2
      (show Even (0 - n.toAdd) by rwa [zero_sub, even_neg])))
  · exact .inr (Quotient.sound (QuotientGroup.rightRel_apply.2
      (show Even (1 - n.toAdd) from odd_one.sub_odd h)))

theorem mk_one_ne : (Quotient.mk _ 1 : X₂) ≠ Quotient.mk _ (Multiplicative.ofAdd 1) := fun h =>
  absurd (show Even (1 - 0 : ℤ) from QuotientGroup.rightRel_apply.1 (Quotient.exact h)) (by decide)

instance : Finite X₂ :=
  .of_surjective (fun c : Bool => (Quotient.mk _ (bif c then Multiplicative.ofAdd 1 else 1) : X₂))
    fun q => Quotient.inductionOn q fun n => (mk_eq n).elim (fun h => ⟨false, h.symm⟩)
      fun h => ⟨true, h.symm⟩

/-- `n ↦ [nx]` is a bijection from `N_P(ℚ)\N_P(𝔸)` to `G(ℚ)\G(𝔸)`. -/
theorem bijective_translate (Θ : Set (standardBase 2).support) (x : Z) :
    Function.Bijective fun n : Y₂ Θ =>
      evens.rightCosetTranslate x (unipotentCosetMap evens (NuZ Θ) n) := by
  constructor
  · intro a c
    refine Quotient.inductionOn₂ a c fun a c h => Quotient.sound (QuotientGroup.rightRel_apply.2
      (Subgroup.mem_subgroupOf.2 ?_))
    have := QuotientGroup.rightRel_apply.1 (Quotient.exact h)
    rwa [mul_inv_rev, mul_assoc, mul_inv_cancel_left] at this
  · exact fun q => Quotient.inductionOn q fun n => ⟨Quotient.mk _ ⟨n * x⁻¹, Subgroup.mem_top _⟩,
      congrArg (Quotient.mk _) (inv_mul_cancel_right n x)⟩

/-- The element of `L²(2ℤ\ℤ)` of a function. -/
def ofFun (f : X₂ → ℂ) : Lp ℂ 2 (Measure.count : Measure X₂) :=
  (MemLp.of_discrete (f := f)).toLp f

theorem ofFun_apply (f : X₂ → ℂ) (q : X₂) : (ofFun f : X₂ → ℂ) q = f q := by
  have h : Measure.count {x | ¬ (ofFun f : X₂ → ℂ) x = f x} = 0 := MemLp.coeFn_toLp _
  exact not_not.1 (eq_empty_iff_forall_notMem.1 (Measure.count_eq_zero_iff.1 h) q)

/-- On `2ℤ\ℤ` the constant term is the sum over the two points: the cuspidal functions are those
with sum zero. -/
theorem ofFun_mem_cuspidalFunctions_iff (f : X₂ → ℂ) :
    ofFun f ∈ cuspidalFunctions (standardBase 2) evens _ Measure.count NuZ
        (fun _ => Measure.count) ↔
      f (Quotient.mk _ 1) + f (Quotient.mk _ (Multiplicative.ofAdd 1)) = 0 := by
  have := Fintype.ofFinite X₂
  have hsum : ∑ q, f q = f (Quotient.mk _ 1) + f (Quotient.mk _ (Multiplicative.ofAdd 1)) :=
    Fintype.sum_eq_add _ _ mk_one_ne fun q => Quotient.inductionOn q fun n h =>
      ((mk_eq n).elim h.1 h.2).elim
  have hint : ∀ (Θ : Set (standardBase 2).support) (x : Z), ∫ n : Y₂ Θ,
      ofFun f (evens.rightCosetTranslate x (unipotentCosetMap evens (NuZ Θ) n)) ∂Measure.count =
        ∑ q, f q := fun Θ x => by
    have : Finite (Y₂ Θ) := .of_injective _ (bijective_translate Θ x).injective
    have := Fintype.ofFinite (Y₂ Θ)
    simp only [ofFun_apply, integral_count]
    exact (bijective_translate Θ x).sum_comp f
  have : Nonempty (standardBase 2).support := ⟨i₀⟩
  rw [← hsum]
  refine ⟨fun h => ?_, fun h Θ _ => .of_forall fun x => (hint Θ x).trans h⟩
  obtain ⟨x, hx⟩ := (h ∅ empty_ne_univ).exists
  exact (hint ∅ x).symm.trans hx

/-- The constant `1` on `2ℤ\ℤ` is not cuspidal. -/
theorem cuspidalFunctions_gl2_const_not_mem :
    ofFun 1 ∉ cuspidalFunctions (standardBase 2) evens _ Measure.count NuZ
      fun _ => Measure.count := fun h => by
  have := (ofFun_mem_cuspidalFunctions_iff 1).1 h
  norm_num at this

/-- Over `N_P(𝔸) = ℤ` in place of the quotient the constant `1` is not integrable and has the
integral `0`, so that it would count as cuspidal. -/
theorem integral_const_unipotent (Θ : Set (standardBase 2).support) (x : Z) :
    ∫ n : NuZ Θ, ofFun 1 (Quotient.mk _ (n * x)) ∂Measure.count = 0 := by
  have : Infinite (NuZ Θ) := inferInstanceAs (Infinite (⊤ : Subgroup Z))
  simp only [ofFun_apply, Pi.one_apply, integral_const]
  rw [Measure.real, Measure.count_apply_infinite infinite_univ, ENNReal.toReal_top, zero_smul]

open Classical in
/-- The function on `2ℤ\ℤ` that is `1` on even and `-1` on odd numbers is cuspidal. -/
theorem sign_mem_cuspidalFunctions :
    ofFun (fun q => if q = Quotient.mk _ 1 then 1 else -1) ∈
      cuspidalFunctions (standardBase 2) evens _ Measure.count NuZ fun _ => Measure.count := by
  rw [ofFun_mem_cuspidalFunctions_iff, if_pos rfl, if_neg mk_one_ne.symm, add_neg_cancel]

open UpperHalfPlane in
open scoped MatrixGroups in
/-- Test (stated, not proved): the adelic lift of a level-one holomorphic cusp form `f` of weight
`k` lies in `L²_cusp(GL(2, ℚ)\GL(2, 𝔸)¹)`. The lift `φ` is pinned down by left `GL(2, ℚ)`-invariance
(it lives on `Γ\G₁`), right `GL(2, Ẑ)`-invariance (`κ_∞ = 1`, `κ_p` integral with unit
determinant), and `φ(g_∞) = f(g_∞ i) j(g_∞, i)^{-k} (det g_∞)^{k/2}` on `GL(2, ℝ)⁺` (finite
components `1`); `dx` is Haar, `μ` its image on `Γ\G₁` through a fundamental domain of `Γ`, and
`dn ∅` is the image on `N_{P₀}(ℚ)\N_{P₀}(𝔸)` of Haar on `N_{P₀}(𝔸) = {u(a)}` through a fundamental
domain of `N_{P₀}(ℚ)`. The only proper standard parabolic of `GL(2)` is the Borel (`Θ = ∅`). -/
def CuspFormLiftMemCuspidalFunctions : Prop :=
  ∀ (k : ℤ) (f : CuspForm 𝒮ℒ k) (G₁ : Subgroup (GL (Fin 2) 𝔸)) [MeasurableSpace G₁] [BorelSpace G₁]
    (Γ : Subgroup G₁) (Nu : Set (standardBase 2).support → Subgroup G₁)
    (μ : Measure (Quotient (QuotientGroup.rightRel Γ))) (dx : Measure G₁)
    (dn : ∀ Θ, Measure (Quotient (QuotientGroup.rightRel (Γ.subgroupOf (Nu Θ)))))
    (φ : Quotient (QuotientGroup.rightRel Γ) → ℂ),
    (∀ x : GL (Fin 2) 𝔸, x ∈ G₁ ↔
      (∏ᶠ v : InfinitePlace ℚ, ‖(Matrix.det (x : Matrix (Fin 2) (Fin 2) 𝔸)).1 v‖) *
        ∏ᶠ v : IsDedekindDomain.HeightOneSpectrum ℤ,
          ‖(Matrix.det (x : Matrix (Fin 2) (Fin 2) 𝔸)).2 v‖ = 1) →
    (∀ γ : G₁, γ ∈ Γ ↔ ∃ g : GL (Fin 2) ℚ,
      Units.map (RingHom.mapMatrix (algebraMap ℚ 𝔸)).toMonoidHom g = γ) →
    (∀ n : G₁, n ∈ Nu ∅ ↔ ∃ a : 𝔸, (n : GL (Fin 2) 𝔸) = upperRightHom a) →
    dx.IsHaarMeasure →
    (∃ F : Set G₁, IsFundamentalDomain Γ F dx ∧ μ = (dx.restrict F).map (Quotient.mk _)) →
    (∃ (ν : Measure (Nu ∅)) (F : Set (Nu ∅)), ν.IsHaarMeasure ∧
      IsFundamentalDomain (Γ.subgroupOf (Nu ∅)) F ν ∧
        dn ∅ = (ν.restrict F).map (Quotient.mk _)) →
    (∀ x κ : G₁,
      (∀ i j, (((κ : GL (Fin 2) 𝔸) : Matrix (Fin 2) (Fin 2) 𝔸) i j).1 =
        ((1 : Matrix (Fin 2) (Fin 2) 𝔸) i j).1) →
      (∀ v i j, ‖(((κ : GL (Fin 2) 𝔸) : Matrix (Fin 2) (Fin 2) 𝔸) i j).2 v‖ ≤ 1) →
      (∀ v, ‖(Matrix.det ((κ : GL (Fin 2) 𝔸) : Matrix (Fin 2) (Fin 2) 𝔸)).2 v‖ = 1) →
      φ (Quotient.mk _ (x * κ)) = φ (Quotient.mk _ x)) →
    (∀ (x : G₁) (g : GL (Fin 2) ℝ), 0 < g.det.val →
      (∀ (v : InfinitePlace ℚ) (hv : v.IsReal) i j,
        InfinitePlace.Completion.ringEquivRealOfIsReal hv
          ((((x : GL (Fin 2) 𝔸) : Matrix (Fin 2) (Fin 2) 𝔸) i j).1 v) = (g : Matrix _ _ ℝ) i j) →
      (∀ i j, (((x : GL (Fin 2) 𝔸) : Matrix (Fin 2) (Fin 2) 𝔸) i j).2 =
        ((1 : Matrix (Fin 2) (Fin 2) 𝔸) i j).2) →
      φ (Quotient.mk _ x) =
        f (g • I) * denom g I ^ (-k) * ((g.det.val : ℝ) : ℂ) ^ (k / 2 : ℂ)) →
    ∀ hL2 : MemLp φ 2 μ, hL2.toLp φ ∈ cuspidalFunctions (standardBase 2) Γ μ dx Nu dn

end ReductionTheorySanity
