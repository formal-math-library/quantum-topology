import Canon.Lemmas.QuantumGroup.Positivity.Operators.Juxtaposition
import Canon.Lemmas.QuantumGroup.Positivity.Operators.SymmetricFree
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# The operators spanned by juxtapositions

An operator linear over the polynomials symmetric in both parts that carries the multiples of a
product of two factors to multiples of another such product is a sum of juxtapositions of
operators with the same two properties on each part, and it is so in a unique way.

## Main results

* `QuantumGroup.PositivityRoute.divOperators`: linear maps with a divisibility.
* `QuantumGroup.PositivityRoute.mem_span_juxt_iff`
-/

open MvPolynomial
open scoped TensorProduct

namespace QuantumGroup

namespace PositivityRoute

/-- A finite sum of values of a bilinear map can be written with independent second arguments in
the span of the given ones, the first arguments staying in theirs. -/
theorem exists_sum_bilinear_linearIndependent {K V W M : Type*} [Field K] [AddCommGroup V]
    [Module K V] [AddCommGroup W] [Module K W] [AddCommGroup M] [Module K M]
    (B : V →ₗ[K] W →ₗ[K] M) {m : ℕ} (f : Fin m → V) (g : Fin m → W) :
    ∃ (r : ℕ) (f' : Fin r → V) (g' : Fin r → W), LinearIndependent K g' ∧
      (∀ k, f' k ∈ Submodule.span K (Set.range f)) ∧
      (∀ k, g' k ∈ Submodule.span K (Set.range g)) ∧
      ∑ l, B (f l) (g l) = ∑ k, B (f' k) (g' k) := by
  have : FiniteDimensional K (Submodule.span K (Set.range g)) :=
    FiniteDimensional.span_of_finite K (Set.finite_range g)
  let b := Module.finBasis K (Submodule.span K (Set.range g))
  let gl : Fin m → Submodule.span K (Set.range g) := fun l =>
    ⟨g l, Submodule.subset_span (Set.mem_range_self l)⟩
  refine ⟨_, fun k => ∑ l, b.repr (gl l) k • f l, fun k => (b k : W),
    b.linearIndependent.map' (Submodule.subtype _) (Submodule.ker_subtype _),
    fun k => Submodule.sum_mem _ fun l _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self l)),
    fun k => (b k).2, ?_⟩
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [← map_smul (B (f l)), ← map_sum]
  congr 1
  have h := congrArg (Submodule.subtype _) (b.sum_repr (gl l))
  simp only [map_sum, map_smul, Submodule.coe_subtype] at h
  exact h.symm

variable {I : Type} [Fintype I] [LinearOrder I]

/-- The maps linear over the symmetric polynomials that carry multiples of `d` to multiples
of `e`. -/
noncomputable def divOperators (ν : I → ℕ) (d e : Pol ν) :
    Submodule ℝ (Module.End ℝ (Pol ν)) where
  carrier := {f | (∀ s ∈ symmetricPart ν, ∀ a, f (s * a) = s * f a) ∧ ∀ a, e ∣ f (d * a)}
  add_mem' hf hg := ⟨fun s hs a => by simp [hf.1 s hs, hg.1 s hs, mul_add],
    fun a => dvd_add (hf.2 a) (hg.2 a)⟩
  zero_mem' := ⟨fun _ _ _ => (mul_zero _).symm, fun _ => dvd_zero _⟩
  smul_mem' r _ hf := ⟨fun s hs a => by simp [hf.1 s hs],
    fun a => by
      rw [LinearMap.smul_apply, smul_eq_C_mul]
      exact (hf.2 a).mul_left _⟩

/-- An operator linear over symmetric polynomials that vanishes on the multiples of a nonzero
polynomial vanishes. -/
theorem eq_zero_of_apply_mul_eq_zero {ν : I → ℕ} {g : Module.End ℝ (Pol ν)}
    (hg : ∀ s ∈ symmetricPart ν, ∀ a, g (s * a) = s * g a) {d : Pol ν} (hd : d ≠ 0)
    (h : ∀ a, g (d * a) = 0) : g = 0 := by
  classical
  set N := ∏ σ : ∀ i, Equiv.Perm (Fin (ν i)), permLevels σ d with hN
  have hsym : N ∈ symmetricPart ν := fun π => by
    change permLevels π N = N
    rw [hN, map_prod]
    refine Fintype.prod_equiv (Equiv.mulLeft π) _ _ fun σ => ?_
    simp only [permLevels, rename_rename, Equiv.coe_mulLeft]
    rfl
  have hne : N ≠ 0 := Finset.prod_ne_zero_iff.2 fun σ _ =>
    (map_ne_zero_iff _ (rename_injective _ fun v w e =>
      (Equiv.sigmaCongrRight σ).injective e)).2 hd
  obtain ⟨q, hq⟩ : d ∣ N := by
    have h1 : permLevels (fun i => (1 : Equiv.Perm (Fin (ν i)))) d = d := rename_id_apply d
    conv_lhs => rw [← h1]
    exact Finset.dvd_prod_of_mem _ (Finset.mem_univ _)
  refine LinearMap.ext fun a => ?_
  have h2 := hg N hsym a
  rw [hq, mul_assoc, h, ← hq] at h2
  exact (mul_eq_zero.1 h2.symm).resolve_left hne

variable (ν' ν'' : I → ℕ)

omit [Fintype I] [LinearOrder I] in
/-- A functional on the polynomials of the low levels, extended to the polynomials of both. -/
theorem exists_leftContraction (lam : Pol ν' →ₗ[ℝ] ℝ) :
    ∃ L : Pol (ν' + ν'') →ₗ[ℝ] Pol ν'',
      ∀ a b, L (leftInj ν' ν'' a * rightInj ν' ν'' b) = lam a • b :=
  ⟨((TensorProduct.lid ℝ (Pol ν'')).toLinearMap.comp (TensorProduct.map lam LinearMap.id)).comp
    (splitEquiv ν' ν'').symm.toLinearMap, fun a b => by
      rw [← splitEquiv_tmul, LinearMap.comp_apply, AlgEquiv.toLinearMap_apply,
        AlgEquiv.symm_apply_apply]
      simp⟩

omit [Fintype I] [LinearOrder I] in
/-- A functional on the polynomials of the high levels, extended to the polynomials of both. -/
theorem exists_rightContraction (lam : Pol ν'' →ₗ[ℝ] ℝ) :
    ∃ L : Pol (ν' + ν'') →ₗ[ℝ] Pol ν',
      ∀ a b, L (leftInj ν' ν'' a * rightInj ν' ν'' b) = lam b • a :=
  ⟨((TensorProduct.rid ℝ (Pol ν')).toLinearMap.comp (TensorProduct.map LinearMap.id lam)).comp
    (splitEquiv ν' ν'').symm.toLinearMap, fun a b => by
      rw [← splitEquiv_tmul, LinearMap.comp_apply, AlgEquiv.toLinearMap_apply,
        AlgEquiv.symm_apply_apply]
      simp⟩

/-- With independent right factors, divisibility of a sum of juxtapositions passes to the left
factors. -/
theorem dvd_left_of_dvd_sum {ι : Type*} [Fintype ι] {f : ι → Module.End ℝ (Pol ν')}
    {g : ι → Module.End ℝ (Pol ν'')} (hgi : LinearIndependent ℝ g)
    (hg : ∀ l, ∀ s ∈ symmetricPart ν'', ∀ b, g l (s * b) = s * g l b) {d e : Pol ν'} {d' : Pol ν''}
    (hd' : d' ≠ 0) (h : ∀ a b, leftInj ν' ν'' e ∣
      ∑ l, leftInj ν' ν'' (f l (d * a)) * rightInj ν' ν'' (g l (d' * b)))
    (l : ι) (a : Pol ν') : e ∣ f l (d * a) := by
  classical
  suffices f l (d * a) ∈ (Ideal.span {e}).restrictScalars ℝ from Ideal.mem_span_singleton.1 this
  rw [← Subspace.dualAnnihilator_dualCoannihilator_eq
    (W := (Ideal.span {e}).restrictScalars ℝ), Submodule.mem_dualCoannihilator]
  intro lam hlam
  rw [Submodule.mem_dualAnnihilator] at hlam
  obtain ⟨L, hL⟩ := exists_leftContraction ν' ν'' lam
  have hkill : ∀ y, L (leftInj ν' ν'' e * y) = 0 := fun y => by
    induction y using split_induction ν' ν'' with
    | h p q =>
      rw [← mul_assoc, ← map_mul, hL, hlam _ (Ideal.mem_span_singleton.2 (dvd_mul_right e p)),
        zero_smul]
    | hadd x y hx hy => rw [mul_add, map_add, hx, hy, add_zero]
  have hz : ∑ l, lam (f l (d * a)) • g l = 0 := by
    refine eq_zero_of_apply_mul_eq_zero (fun s hs b => ?_) hd' fun b => ?_
    · simp [hg _ s hs, Finset.mul_sum]
    · obtain ⟨y, hy⟩ := h a b
      have := congrArg L hy
      rw [hkill, map_sum] at this
      simp only [hL] at this
      simpa using this
  exact Fintype.linearIndependent_iff.1 hgi _ hz l

/-- With independent left factors, divisibility of a sum of juxtapositions passes to the right
factors. -/
theorem dvd_right_of_dvd_sum {ι : Type*} [Fintype ι] {f : ι → Module.End ℝ (Pol ν')}
    {g : ι → Module.End ℝ (Pol ν'')} (hfi : LinearIndependent ℝ f)
    (hf : ∀ l, ∀ s ∈ symmetricPart ν', ∀ a, f l (s * a) = s * f l a) {d : Pol ν'} {d' e' : Pol ν''}
    (hd : d ≠ 0) (h : ∀ a b, rightInj ν' ν'' e' ∣
      ∑ l, leftInj ν' ν'' (f l (d * a)) * rightInj ν' ν'' (g l (d' * b)))
    (l : ι) (b : Pol ν'') : e' ∣ g l (d' * b) := by
  classical
  suffices g l (d' * b) ∈ (Ideal.span {e'}).restrictScalars ℝ from
    Ideal.mem_span_singleton.1 this
  rw [← Subspace.dualAnnihilator_dualCoannihilator_eq
    (W := (Ideal.span {e'}).restrictScalars ℝ), Submodule.mem_dualCoannihilator]
  intro lam hlam
  rw [Submodule.mem_dualAnnihilator] at hlam
  obtain ⟨L, hL⟩ := exists_rightContraction ν' ν'' lam
  have hkill : ∀ y, L (rightInj ν' ν'' e' * y) = 0 := fun y => by
    induction y using split_induction ν' ν'' with
    | h p q =>
      rw [mul_left_comm, ← map_mul, hL, hlam _ (Ideal.mem_span_singleton.2 (dvd_mul_right e' q)),
        zero_smul]
    | hadd x y hx hy => rw [mul_add, map_add, hx, hy, add_zero]
  have hz : ∑ l, lam (g l (d' * b)) • f l = 0 := by
    refine eq_zero_of_apply_mul_eq_zero (fun s hs a => ?_) hd fun a => ?_
    · simp [hf _ s hs, Finset.mul_sum]
    · obtain ⟨y, hy⟩ := h a b
      have := congrArg L hy
      rw [hkill, map_sum] at this
      simp only [hL] at this
      simpa using this
  exact Fintype.linearIndependent_iff.1 hfi _ hz l

omit [Fintype I] [LinearOrder I] in
/-- A member of the span of juxtapositions is a finite sum of juxtapositions. -/
theorem exists_sum_of_mem_span_juxt (P : Submodule ℝ (Module.End ℝ (Pol ν')))
    (Q : Submodule ℝ (Module.End ℝ (Pol ν''))) {X : Module.End ℝ (Pol (ν' + ν''))}
    (hX : X ∈ Submodule.span ℝ (Set.image2 (fun f g => juxt ν' ν'' f g) P Q)) :
    ∃ (m : ℕ) (f : Fin m → Module.End ℝ (Pol ν')) (g : Fin m → Module.End ℝ (Pol ν'')),
      (∀ l, f l ∈ P) ∧ (∀ l, g l ∈ Q) ∧ X = ∑ l, juxt ν' ν'' (f l) (g l) := by
  induction hX using Submodule.span_induction with
  | mem X hX =>
    obtain ⟨f, hf, g, hg, rfl⟩ := hX
    exact ⟨1, fun _ => f, fun _ => g, fun _ => hf, fun _ => hg, by simp⟩
  | zero => exact ⟨0, Fin.elim0, Fin.elim0, fun l => l.elim0, fun l => l.elim0, by simp⟩
  | add X Y _ _ hX hY =>
    obtain ⟨m, f, g, hf, hg, rfl⟩ := hX
    obtain ⟨m', f', g', hf', hg', rfl⟩ := hY
    refine ⟨m + m', Fin.append f f', Fin.append g g', fun l => ?_, fun l => ?_,
      by simp [Fin.sum_univ_add]⟩
    · induction l using Fin.addCases with
      | left l => simpa using hf l
      | right l => simpa using hf' l
    · induction l using Fin.addCases with
      | left l => simpa using hg l
      | right l => simpa using hg' l
  | smul r X _ hX =>
    obtain ⟨m, f, g, hf, hg, rfl⟩ := hX
    exact ⟨m, fun l => r • f l, g, fun l => P.smul_mem r (hf l), hg, by simp [Finset.smul_sum]⟩

/-- The operators linear over the polynomials symmetric in both parts are spanned by the
juxtapositions. -/
theorem mem_span_juxt_of_linear {X : Module.End ℝ (Pol (ν' + ν''))}
    (hlin : ∀ s, (∀ σ τ, permLevels (glueLevels ν' ν'' σ τ) s = s) →
      ∀ x, X (s * x) = s * X x) :
    X ∈ Submodule.span ℝ (Set.image2 (fun f g => juxt ν' ν'' f g)
      (divOperators ν' 1 1 : Set (Module.End ℝ (Pol ν')))
      (divOperators ν'' 1 1 : Set (Module.End ℝ (Pol ν'')))) := by
  classical
  obtain ⟨κ, _, _, U, -, c, h1, -, h3, h4, -, -, -⟩ := exists_symmetric_basis ν'
  obtain ⟨κ', _, _, U', -, c', k1, -, k3, k4, -, -, -⟩ := exists_symmetric_basis ν''
  have hfix : ∀ (j : κ) (k : κ') x σ τ, permLevels (glueLevels ν' ν'' σ τ)
      (juxt ν' ν'' (c j) (c' k) x) = juxt ν' ν'' (c j) (c' k) x := by
    intro j k x σ τ
    induction x using split_induction ν' ν'' with
    | h a b =>
      rw [juxt_apply_mul, permLevels_glueLevels]
      exact congrArg₂ (leftInj ν' ν'' · * rightInj ν' ν'' ·) (h3 j a σ) (k3 k b τ)
    | hadd x y hx hy => rw [map_add, map_add, hx, hy]
  have hX : X = ∑ j, ∑ k,
      LinearMap.mulLeft ℝ (X (leftInj ν' ν'' (U j) * rightInj ν' ν'' (U' k))) *
        juxt ν' ν'' (c j) (c' k) := by
    refine LinearMap.ext fun x => ?_
    have hid : ∀ x, ∑ j, ∑ k, juxt ν' ν'' (c j) (c' k) x *
        (leftInj ν' ν'' (U j) * rightInj ν' ν'' (U' k)) = x := fun x => by
      induction x using split_induction ν' ν'' with
      | h a b =>
        conv_rhs => rw [← h1 a, ← k1 b, map_sum, map_sum, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
        rw [juxt_apply_mul, map_mul, map_mul]
        ring
      | hadd x y hx hy => simp only [map_add, add_mul, Finset.sum_add_distrib, hx, hy]
    conv_lhs => rw [← hid x]
    simp only [map_sum, LinearMap.sum_apply, Module.End.mul_apply, LinearMap.mulLeft_apply]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    rw [hlin _ (hfix j k x), mul_comm]
  rw [hX]
  refine Submodule.sum_mem _ fun j _ => Submodule.sum_mem _ fun k _ => ?_
  generalize X (leftInj ν' ν'' (U j) * rightInj ν' ν'' (U' k)) = p
  induction p using split_induction ν' ν'' with
  | h a b =>
    rw [← juxt_mulLeft, juxt_mul_juxt]
    refine Submodule.subset_span (Set.mem_image2_of_mem ⟨fun s hs p => ?_, fun _ => one_dvd _⟩
      ⟨fun s hs p => ?_, fun _ => one_dvd _⟩)
    · simp [h4 j s hs, mul_left_comm]
    · simp [k4 k s hs, mul_left_comm]
  | hadd p q hp hq =>
    have e : LinearMap.mulLeft ℝ (p + q) * juxt ν' ν'' (c j) (c' k) =
        LinearMap.mulLeft ℝ p * juxt ν' ν'' (c j) (c' k) +
          LinearMap.mulLeft ℝ q * juxt ν' ν'' (c j) (c' k) :=
            LinearMap.ext fun x => by simp [add_mul]
    rw [e]
    exact add_mem hp hq

/-- The operators linear over the polynomials symmetric in both parts that keep the divisibility by
products are the sums of juxtapositions of operators keeping the divisibility by the factors. -/
theorem mem_span_juxt_iff {d e : Pol ν'} {d' e' : Pol ν''} (hd : d ≠ 0) (hd' : d' ≠ 0)
    {X : Module.End ℝ (Pol (ν' + ν''))} :
    X ∈ Submodule.span ℝ (Set.image2 (fun f g => juxt ν' ν'' f g)
        (divOperators ν' d e : Set (Module.End ℝ (Pol ν')))
        (divOperators ν'' d' e' : Set (Module.End ℝ (Pol ν'')))) ↔
      (∀ s, (∀ σ τ, permLevels (glueLevels ν' ν'' σ τ) s = s) → ∀ x, X (s * x) = s * X x) ∧
        ∀ x, leftInj ν' ν'' e * rightInj ν' ν'' e' ∣
          X (leftInj ν' ν'' d * rightInj ν' ν'' d' * x) := by
  constructor
  · intro hX
    obtain ⟨m, f, g, hf, hg, rfl⟩ := exists_sum_of_mem_span_juxt ν' ν'' _ _ hX
    refine ⟨fun s hs x => ?_, fun x => ?_⟩
    · simp only [LinearMap.sum_apply, Finset.mul_sum, juxt_mul ν' ν'' (hf _).1 (hg _).1 hs]
    · rw [LinearMap.sum_apply]
      exact Finset.dvd_sum fun l _ => juxt_dvd ν' ν'' (hf l).2 (hg l).2 x
  rintro ⟨hlin, hdvd⟩
  obtain ⟨m, f, g, hf, hg, rfl⟩ :=
    exists_sum_of_mem_span_juxt ν' ν'' _ _ (mem_span_juxt_of_linear ν' ν'' hlin)
  obtain ⟨r, f₁, g₁, hg₁i, hf₁, hg₁, hsum⟩ :=
    exists_sum_bilinear_linearIndependent (juxt ν' ν'') f g
  have hspan : ∀ {ν : I → ℕ} {a b : Pol ν} {k : ℕ} {h : Fin k → Module.End ℝ (Pol ν)},
      (∀ l, h l ∈ divOperators ν a b) → Submodule.span ℝ (Set.range h) ≤ divOperators ν a b :=
    fun h => Submodule.span_le.2 (Set.range_subset_iff.2 h)
  rw [hsum] at hdvd ⊢
  have hgood : ∀ k, f₁ k ∈ divOperators ν' d e := fun k => ⟨(hspan hf (hf₁ k)).1,
    dvd_left_of_dvd_sum ν' ν'' hg₁i (fun l => (hspan hg (hg₁ l)).1) hd' (fun a b => by
      refine (dvd_mul_right _ (rightInj ν' ν'' e')).trans ((hdvd
        (leftInj ν' ν'' a * rightInj ν' ν'' b)).trans (dvd_of_eq ?_))
      rw [mul_mul_mul_comm, ← map_mul, ← map_mul, LinearMap.sum_apply]
      simp only [juxt_apply_mul]) k⟩
  obtain ⟨r', g₂, f₂, hf₂i, hg₂, hf₂, hsum'⟩ :=
    exists_sum_bilinear_linearIndependent (juxt ν' ν'').flip g₁ f₁
  simp only [LinearMap.flip_apply] at hsum'
  rw [hsum'] at hdvd ⊢
  have hg₂' : ∀ l, g₂ l ∈ divOperators ν'' 1 1 := fun l =>
    hspan (fun k => hspan hg (hg₁ k)) (hg₂ l)
  refine Submodule.sum_mem _ fun k _ => Submodule.subset_span
    (Set.mem_image2_of_mem (hspan hgood (hf₂ k)) ⟨(hg₂' k).1, ?_⟩)
  exact dvd_right_of_dvd_sum ν' ν'' hf₂i (fun l => (hspan hgood (hf₂ l)).1) hd (fun a b => by
    refine (dvd_mul_left _ (leftInj ν' ν'' e)).trans ((hdvd
      (leftInj ν' ν'' a * rightInj ν' ν'' b)).trans (dvd_of_eq ?_))
    rw [mul_mul_mul_comm, ← map_mul, ← map_mul, LinearMap.sum_apply]
    simp only [juxt_apply_mul]) k

end PositivityRoute

end QuantumGroup
