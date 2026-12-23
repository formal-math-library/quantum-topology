import Canon.Other.Proofs.FiniteType.KashiwaraVergne.FreeLie
import Canon.Other.Proofs.Lemmas.FiniteType.Completion.Series
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.Algebra.Opposite
import Mathlib.Tactic.NoncommRing

/-!
# Group-like series and Lie series

Group-like series are closed under products, exponentials of variables are group-like and the
logarithm of a group-like series is a Lie series (the theorems of Friedrichs and Dynkin).
-/

namespace Canon.FreeSeries

open GradedCompletion TensorProduct

attribute [local instance] LieRing.ofAssociativeRing

variable {R : Type*} [CommRing R] {X : Type*}

/-- The grading of the tensor square of the free algebra by total length of words. -/
noncomputable def pairGrading (R : Type*) [CommRing R] (X : Type*) (n : ℕ) :
    Submodule R (FreeAlgebra R X ⊗[R] FreeAlgebra R X) :=
  Submodule.span R (Set.range (fun x : X => FreeAlgebra.ι R x ⊗ₜ[R] (1 : FreeAlgebra R X)) ∪
    Set.range (fun x : X => (1 : FreeAlgebra R X) ⊗ₜ[R] FreeAlgebra.ι R x)) ^ n

noncomputable instance : SetLike.GradedMonoid (pairGrading R X) :=
  Submodule.nat_power_gradedMonoid _

theorem map_mem_pairGrading (φ : FreeAlgebra R X →ₐ[R] FreeAlgebra R X ⊗[R] FreeAlgebra R X)
    (h : ∀ x, φ (FreeAlgebra.ι R x) ∈ pairGrading R X 1) (k : ℕ) (a : FreeAlgebra R X)
    (ha : a ∈ freeGrading R X k) : φ a ∈ pairGrading R X k := by
  have hle : (freeGrading R X k).map φ.toLinearMap ≤ pairGrading R X k := by
    rw [freeGrading, pairGrading, Submodule.map_pow]
    gcongr
    rw [Submodule.map_span_le]
    rintro _ ⟨x, rfl⟩
    have := h x
    rwa [pairGrading, Submodule.pow_one] at this
  exact hle ⟨a, ha, rfl⟩

/-- The map of series `a ↦ a ⊗ 1`. -/
noncomputable def leftCopy : FreeSeries R X →ₐ[R] gradedCompletion (pairGrading R X) :=
  GradedCompletion.map Algebra.TensorProduct.includeLeft <| map_mem_pairGrading _ fun x => by
    rw [pairGrading, Submodule.pow_one]
    exact Submodule.subset_span (Or.inl ⟨x, rfl⟩)

/-- The map of series `a ↦ 1 ⊗ a`. -/
noncomputable def rightCopy : FreeSeries R X →ₐ[R] gradedCompletion (pairGrading R X) :=
  GradedCompletion.map Algebra.TensorProduct.includeRight <| map_mem_pairGrading _ fun x => by
    rw [pairGrading, Submodule.pow_one]
    exact Submodule.subset_span (Or.inr ⟨x, rfl⟩)

/-- The coproduct of series. -/
noncomputable def seriesCoproduct : FreeSeries R X →ₐ[R] gradedCompletion (pairGrading R X) :=
  GradedCompletion.map freeCoproduct <| map_mem_pairGrading _ fun x => by
    rw [pairGrading, Submodule.pow_one, freeCoproduct, FreeAlgebra.lift_ι_apply]
    exact Submodule.add_mem _ (Submodule.subset_span (Or.inl ⟨x, rfl⟩))
      (Submodule.subset_span (Or.inr ⟨x, rfl⟩))

theorem commute_leftCopy_rightCopy (a b : FreeSeries R X) :
    Commute (leftCopy a) (rightCopy b) := by
  refine GradedCompletion.ext fun n => ?_
  rw [component_mul, component_mul]
  refine (Finset.sum_congr rfl fun p _ => ?_).trans (Finset.sum_equiv (Equiv.prodComm ℕ ℕ)
    (t := Finset.antidiagonal n)
    (g := fun p => component p.1 (rightCopy b) * component p.2 (leftCopy a))
    (fun p => by simp [add_comm]) fun p _ => rfl)
  simp [leftCopy, rightCopy]

theorem isGroupLike_iff (a : FreeSeries R X) :
    IsGroupLike a ↔ component 0 a = 1 ∧ seriesCoproduct a = leftCopy a * rightCopy a := by
  refine and_congr_right fun _ => ?_
  have h : ∀ n, component n (leftCopy a * rightCopy a) =
      ∑ p ∈ Finset.antidiagonal n, component p.1 a ⊗ₜ[R] component p.2 a := fun n => by
    simp [component_mul, leftCopy, rightCopy]
  constructor
  · exact fun H => GradedCompletion.ext fun n => by rw [h]; simpa [seriesCoproduct] using H n
  · intro H n
    rw [← h, ← H]
    simp [seriesCoproduct]

theorem IsGroupLike.mul {a b : FreeSeries R X} (ha : IsGroupLike a) (hb : IsGroupLike b) :
    IsGroupLike (a * b) := by
  rw [isGroupLike_iff] at ha hb ⊢
  refine ⟨by simp [component_mul, ha.1, hb.1], ?_⟩
  rw [map_mul, map_mul, map_mul, ha.2, hb.2]
  exact Commute.mul_mul_mul_comm (commute_leftCopy_rightCopy b a).symm _ _

theorem isGroupLike_exp_var [Algebra ℚ R] (i : X) :
    IsGroupLike (GradedCompletion.exp (var i : FreeSeries R X) (component_zero_var i)) := by
  rw [isGroupLike_iff]
  refine ⟨component_zero_exp _ _, ?_⟩
  have h : seriesCoproduct (var i : FreeSeries R X) = leftCopy (var i) + rightCopy (var i) := by
    refine GradedCompletion.ext fun n => ?_
    simp only [seriesCoproduct, leftCopy, rightCopy, component_map, map_add, component_var]
    split_ifs <;> simp [freeCoproduct]
  simp only [seriesCoproduct, leftCopy, rightCopy] at h
  rw [GradedCompletion.exp, seriesCoproduct, map_evalSeries, leftCopy, map_evalSeries, rightCopy,
    map_evalSeries, evalSeries_congr h]
  exact exp_add_of_commute _ _ (commute_leftCopy_rightCopy _ _)

theorem ι_mem_lieWords (x : X) : FreeAlgebra.ι R x ∈ (lieWords R X).toSubmodule :=
  LieSubalgebra.subset_lieSpan ⟨x, rfl⟩

theorem lie_mem_lieWords {a b : FreeAlgebra R X} (ha : a ∈ (lieWords R X).toSubmodule)
    (hb : b ∈ (lieWords R X).toSubmodule) : a * b - b * a ∈ (lieWords R X).toSubmodule := by
  rw [← LieRing.of_associative_ring_bracket]
  exact (lieWords R X).lie_mem ha hb

/-- Reversal of words with the sign `(-1)^length`, valued in the opposite algebra. -/
noncomputable def antipode : FreeAlgebra R X →ₐ[R] (FreeAlgebra R X)ᵐᵒᵖ :=
  FreeAlgebra.lift R fun x => MulOpposite.op (-FreeAlgebra.ι R x)

/-- The derivation multiplying each word by its length, with the identity, in dual numbers. -/
noncomputable def lengthLift : FreeAlgebra R X →ₐ[R] DualNumber (FreeAlgebra R X) :=
  FreeAlgebra.lift R fun x =>
    TrivSqZeroExt.inl (FreeAlgebra.ι R x) + TrivSqZeroExt.inr (FreeAlgebra.ι R x)

/-- The convolution `m ∘ (g ⊗ S) ∘ Δ` of a linear map `g` with the antipode `S`. -/
noncomputable def convAntipode (g : FreeAlgebra R X →ₗ[R] FreeAlgebra R X) :
    FreeAlgebra R X →ₗ[R] FreeAlgebra R X :=
  TensorProduct.lift ((LinearMap.mul R (FreeAlgebra R X)).compl₁₂ g
    ((MulOpposite.opLinearEquiv R).symm.toLinearMap ∘ₗ antipode.toLinearMap)) ∘ₗ
      freeCoproduct.toLinearMap

theorem fst_lengthLift (a : FreeAlgebra R X) : (lengthLift a).fst = a := by
  induction a using FreeAlgebra.induction with
  | grade0 r => simp [TrivSqZeroExt.algebraMap_eq_inl']
  | grade1 x => simp [lengthLift]
  | mul a b ha hb => simp [ha, hb]
  | add a b ha hb => simp [ha, hb]

theorem convAntipode_tmul (g : FreeAlgebra R X →ₗ[R] FreeAlgebra R X) (u v : FreeAlgebra R X) :
    TensorProduct.lift ((LinearMap.mul R (FreeAlgebra R X)).compl₁₂ g
      ((MulOpposite.opLinearEquiv R).symm.toLinearMap ∘ₗ antipode.toLinearMap)) (u ⊗ₜ v) =
        g u * (antipode v).unop := rfl

/-- The linear map `a ↦ θ a`, where `θ` multiplies a word by its length. -/
noncomputable def lengthDeriv : FreeAlgebra R X →ₗ[R] FreeAlgebra R X :=
  (TrivSqZeroExt.sndHom _ _).restrictScalars R ∘ₗ lengthLift.toLinearMap

theorem lengthDeriv_ι_mul (x : X) (u : FreeAlgebra R X) :
    lengthDeriv (FreeAlgebra.ι R x * u) =
      FreeAlgebra.ι R x * u + FreeAlgebra.ι R x * lengthDeriv u := by
  have hs : (lengthLift (FreeAlgebra.ι R x)).snd = FreeAlgebra.ι R x := by simp [lengthLift]
  show (lengthLift (FreeAlgebra.ι R x * u)).snd = _ + _ * (lengthLift u).snd
  rw [map_mul, DualNumber.snd_mul, fst_lengthLift, fst_lengthLift, hs]
  exact add_comm _ _

theorem convAntipode_ι_mul (x : X) (b : FreeAlgebra R X) :
    convAntipode LinearMap.id (FreeAlgebra.ι R x * b) =
        FreeAlgebra.ι R x * convAntipode LinearMap.id b -
          convAntipode LinearMap.id b * FreeAlgebra.ι R x ∧
      convAntipode lengthDeriv (FreeAlgebra.ι R x * b) =
        FreeAlgebra.ι R x * convAntipode LinearMap.id b +
          (FreeAlgebra.ι R x * convAntipode lengthDeriv b -
            convAntipode lengthDeriv b * FreeAlgebra.ι R x) := by
  simp only [convAntipode, LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_mul]
  have hx : freeCoproduct (FreeAlgebra.ι R x) =
      FreeAlgebra.ι R x ⊗ₜ[R] (1 : FreeAlgebra R X) + 1 ⊗ₜ FreeAlgebra.ι R x := by
    simp [freeCoproduct]
  rw [hx]
  induction freeCoproduct b using TensorProduct.induction_on with
  | zero => simp
  | tmul u v =>
    simp only [add_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, map_add, convAntipode_tmul,
      LinearMap.id_apply, lengthDeriv_ι_mul, map_mul, MulOpposite.unop_mul]
    have hS : (antipode (FreeAlgebra.ι R x)).unop = -FreeAlgebra.ι R x := by simp [antipode]
    rw [hS]
    constructor <;> noncomm_ring
  | add u v hu hv =>
    rw [mul_add, map_add, map_add, map_add, map_add, hu.1, hv.1, hu.2, hv.2]
    constructor <;> noncomm_ring

theorem convAntipode_spec (b : FreeAlgebra R X) :
    convAntipode LinearMap.id b = algebraMap R _ (FreeAlgebra.algebraMapInv b) ∧
      convAntipode lengthDeriv b ∈ (lieWords R X).toSubmodule := by
  suffices h : ∀ a b : FreeAlgebra R X,
      (convAntipode LinearMap.id b = algebraMap R _ (FreeAlgebra.algebraMapInv b) ∧
        convAntipode lengthDeriv b ∈ (lieWords R X).toSubmodule) →
      (convAntipode LinearMap.id (a * b) = algebraMap R _ (FreeAlgebra.algebraMapInv (a * b)) ∧
        convAntipode lengthDeriv (a * b) ∈ (lieWords R X).toSubmodule) by
    have h1 : freeCoproduct (1 : FreeAlgebra R X) = 1 ⊗ₜ[R] 1 := map_one _
    simpa using h b 1 (by
      simp [convAntipode, h1, lengthDeriv, TrivSqZeroExt.snd_one])
  intro a
  induction a using FreeAlgebra.induction with
  | grade0 r =>
    intro b hb
    rw [← Algebra.smul_def]
    refine ⟨?_, by simpa using Submodule.smul_mem _ r hb.2⟩
    rw [map_smul, hb.1, map_smul, Algebra.smul_def, smul_eq_mul, map_mul]
  | grade1 x =>
    intro b hb
    obtain ⟨h1, h2⟩ := convAntipode_ι_mul x b
    refine ⟨?_, ?_⟩
    · rw [h1, hb.1, Algebra.commutes, sub_self]
      simp [FreeAlgebra.algebraMapInv]
    · rw [h2, hb.1]
      refine Submodule.add_mem _ ?_ (lie_mem_lieWords (ι_mem_lieWords x) hb.2)
      rw [← Algebra.commutes, ← Algebra.smul_def]
      exact Submodule.smul_mem _ _ (ι_mem_lieWords x)
  | mul a a' ha ha' =>
    intro b hb
    rw [mul_assoc]
    exact ha _ (ha' b hb)
  | add a a' ha ha' =>
    intro b hb
    rw [add_mul]
    refine ⟨?_, by simpa using Submodule.add_mem _ (ha b hb).2 (ha' b hb).2⟩
    rw [map_add, (ha b hb).1, (ha' b hb).1, map_add, map_add]

theorem lengthDeriv_of_mem_freeGrading {n : ℕ} {a : FreeAlgebra R X}
    (ha : a ∈ freeGrading R X n) : lengthDeriv a = (n : R) • a := by
  rw [freeGrading_eq_span] at ha
  induction ha using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨w, rfl, rfl⟩ := hy
    induction w with
    | nil => simp [wordProd, lengthDeriv, TrivSqZeroExt.snd_one]
    | cons a l ih =>
      have h : (wordProd (a :: l) : FreeAlgebra R X) = FreeAlgebra.ι R a * wordProd l := by
        simp [wordProd]
      rw [h, lengthDeriv_ι_mul, ih]
      simp [add_smul, add_comm]
  | zero => simp
  | add y z _ _ hy hz => simp [hy, hz]
  | smul r y _ hy => simp [hy, smul_comm r]

/-- A homogeneous primitive element is a combination of Lie words (Friedrichs, Dynkin). -/
theorem mem_lieWords_of_primitive [Algebra ℚ R] {n : ℕ} {a : FreeAlgebra R X}
    (ha : a ∈ freeGrading R X (n + 1))
    (hp : freeCoproduct a = a ⊗ₜ[R] 1 + 1 ⊗ₜ a) : a ∈ lieWords R X := by
  have h1 : lengthDeriv (1 : FreeAlgebra R X) = 0 := by
    simp [lengthDeriv, TrivSqZeroExt.snd_one]
  have h : convAntipode lengthDeriv a = ((n + 1 : ℕ) : R) • a := by
    simp [convAntipode, hp, h1, lengthDeriv_of_mem_freeGrading ha]
  have hu : IsUnit (((n + 1 : ℕ) : R)) := by
    rw [← map_natCast (algebraMap ℚ R)]
    exact (IsUnit.mk0 ((n + 1 : ℕ) : ℚ) (by positivity)).map _
  have hmem := Submodule.smul_mem _ (↑hu.unit⁻¹ : R) (convAntipode_spec a).2
  rwa [h, smul_smul, IsUnit.val_inv_mul, one_smul] at hmem

theorem log_mem_lieSeries [Algebra ℚ R] {a : FreeSeries R X} (ha : IsGroupLike a) :
    GradedCompletion.log a ha.1 ∈ lieSeries R X := by
  obtain ⟨h0, hΔ⟩ := (isGroupLike_iff a).mp ha
  have key : seriesCoproduct (GradedCompletion.log a h0) =
      leftCopy (GradedCompletion.log a h0) + rightCopy (GradedCompletion.log a h0) := by
    have hl : component 0 (leftCopy a) = 1 := by simp [leftCopy, h0, Algebra.TensorProduct.one_def]
    have hr : component 0 (rightCopy a) = 1 :=
        by simp [rightCopy, h0, Algebra.TensorProduct.one_def]
    have e1 : seriesCoproduct (GradedCompletion.log a h0) =
        GradedCompletion.log (seriesCoproduct a)
            (by simp [seriesCoproduct, h0, Algebra.TensorProduct.one_def]) := by
      simp only [GradedCompletion.log_eq_evalSeries, seriesCoproduct, map_evalSeries,
          map_sub, map_one]
    have e2 : leftCopy (GradedCompletion.log a h0) = GradedCompletion.log (leftCopy a) hl := by
      simp only [GradedCompletion.log_eq_evalSeries, leftCopy, map_evalSeries, map_sub, map_one]
    have e3 : rightCopy (GradedCompletion.log a h0) = GradedCompletion.log (rightCopy a) hr := by
      simp only [GradedCompletion.log_eq_evalSeries, rightCopy, map_evalSeries, map_sub, map_one]
    rw [e1, log_congr hΔ, log_mul_of_commute hl hr (e2 ▸ e3 ▸ commute_leftCopy_rightCopy _ _),
      e2, e3]
  refine mem_lieSeries.mpr fun k => ?_
  rcases k with _ | k
  · rw [component_zero_log]
    exact zero_mem _
  · refine mem_lieWords_of_primitive (component_mem _ _) ?_
    simpa [seriesCoproduct, leftCopy, rightCopy] using congrArg (component (k + 1)) key

theorem freeCoproduct_of_mem_lieWords {a : FreeAlgebra R X} (ha : a ∈ lieWords R X) :
    freeCoproduct a = a ⊗ₜ[R] 1 + 1 ⊗ₜ a := by
  refine LieSubalgebra.lieSpan_induction
    (p := fun a _ => freeCoproduct a = a ⊗ₜ[R] 1 + 1 ⊗ₜ a) R ?_ ?_ ?_ ?_ ?_ ha
  · rintro _ ⟨i, rfl⟩; simp [freeCoproduct]
  · simp
  · intro a b _ _ ha hb
    rw [map_add, ha, hb, TensorProduct.add_tmul, TensorProduct.tmul_add]
    abel
  · intro r a _ ha
    rw [map_smul, ha, smul_add, TensorProduct.smul_tmul', TensorProduct.tmul_smul]
  · intro a b _ _ ha hb
    rw [LieRing.of_associative_ring_bracket, map_sub, map_mul, map_mul, ha, hb,
      TensorProduct.sub_tmul, TensorProduct.tmul_sub]
    simp only [add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
    abel

/-- The exponential of a Lie series without constant term is group-like. -/
theorem isGroupLike_exp [Algebra ℚ R] {x : FreeSeries R X} (hl : x ∈ lieSeries R X)
    (hx : component 0 x = 0) : IsGroupLike (GradedCompletion.exp x hx) := by
  rw [isGroupLike_iff]
  refine ⟨component_zero_exp _ _, ?_⟩
  have h : seriesCoproduct x = leftCopy x + rightCopy x := by
    refine GradedCompletion.ext fun n => ?_
    simp only [seriesCoproduct, leftCopy, rightCopy, component_map, map_add]
    exact freeCoproduct_of_mem_lieWords (mem_lieSeries.mp hl n)
  simp only [seriesCoproduct, leftCopy, rightCopy] at h
  rw [GradedCompletion.exp, seriesCoproduct, map_evalSeries, leftCopy, map_evalSeries, rightCopy,
    map_evalSeries, evalSeries_congr h]
  exact exp_add_of_commute _ _ (commute_leftCopy_rightCopy _ _)

theorem bch_mem_lieSeries [Algebra ℚ R] : bch R ∈ lieSeries R (Fin 2) :=
  log_mem_lieSeries ((isGroupLike_exp_var 0).mul (isGroupLike_exp_var 1))

end Canon.FreeSeries
