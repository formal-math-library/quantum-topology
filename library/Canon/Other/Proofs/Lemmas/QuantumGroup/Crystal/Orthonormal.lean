import Canon.Other.Proofs.Lemmas.QuantumGroup.Crystal.Regular
import Mathlib.LinearAlgebra.BilinearForm.Basic
import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.RingTheory.TensorProduct.IsBaseChangeFree

/-!
# Families that are orthonormal modulo `q`

For a bilinear form on a vector space over `ℚ(q)`: the lattice spanned over `A₀` by a family whose
Gram matrix is the identity modulo `q` consists of the vectors of regular norm, and its classes
are a basis modulo `q`. A finite family whose Gram matrix is zero-or-one modulo `q` spans the
lattice of such a family.

## Main definitions

* `Canon.CrystalLattice.IsNearlyOrthonormal`, `Canon.CrystalLattice.IsOrthonormalModQ`.
-/

noncomputable section

open Finsupp

namespace Canon.CrystalLattice

variable {M : Type*} [AddCommGroup M] [Module (RatFunc ℚ) M]
  {B : LinearMap.BilinForm (RatFunc ℚ) M}

/-! ### Families with the identity as Gram matrix -/

/-- The Gram matrix of `e` is the identity modulo `q`. -/
structure IsNearlyOrthonormal (B : LinearMap.BilinForm (RatFunc ℚ) M) {σ : Type*}
    (e : σ → M) : Prop where
  diag : ∀ s, IsSmall (B (e s) (e s) - 1)
  offDiag : ∀ s t, s ≠ t → IsSmall (B (e s) (e t))

/-- A vector of the `ℚ(q)`-span has a multiple by a power of `q` in the `A₀`-span. -/
lemma exists_X_pow_smul_mem_span {T : Set M} {v : M}
    (hv : v ∈ Submodule.span (RatFunc ℚ) T) :
    ∃ k : ℕ, (RatFunc.X : RatFunc ℚ) ^ k • v ∈ Submodule.span regularAtZero T := by
  induction hv using Submodule.span_induction with
  | mem v hv => exact ⟨0, by simpa using Submodule.subset_span hv⟩
  | zero => exact ⟨0, by simp⟩
  | add v w _ _ hv hw =>
    obtain ⟨k, hk⟩ := hv
    obtain ⟨l, hl⟩ := hw
    refine ⟨k + l, ?_⟩
    rw [smul_add]
    refine add_mem ?_ ?_
    · rw [add_comm, pow_add, mul_smul]
      exact smul_mem_of_mem (X_pow_mem_regularAtZero l) hk
    · rw [pow_add, mul_smul]
      exact smul_mem_of_mem (X_pow_mem_regularAtZero k) hl
  | smul a v _ hv =>
    obtain ⟨k, hk⟩ := hv
    obtain ⟨l, hl⟩ := exists_X_pow_mul_mem a
    refine ⟨l + k, ?_⟩
    rw [smul_smul, pow_add, show RatFunc.X ^ l * RatFunc.X ^ k * a =
      RatFunc.X ^ l * a * RatFunc.X ^ k by ring, mul_smul]
    exact smul_mem_of_mem hl hk

/-- Two vectors of the span of a family with regular Gram matrix pair regularly. -/
lemma bilin_mem_of_mem_span {σ τ : Type*} {e : σ → M} {f : τ → M}
    (h : ∀ s t, B (e s) (f t) ∈ regularAtZero) {v w : M}
    (hv : v ∈ Submodule.span regularAtZero (Set.range e))
    (hw : w ∈ Submodule.span regularAtZero (Set.range f)) : B v w ∈ regularAtZero := by
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨s, rfl⟩ := hv
    induction hw using Submodule.span_induction with
    | mem w hw => obtain ⟨t, rfl⟩ := hw; exact h s t
    | zero => simp
    | add _ _ _ _ ha hb => rw [map_add]; exact add_mem ha hb
    | smul a w _ ha =>
      rw [show a • w = (a : RatFunc ℚ) • w from rfl, map_smul]
      exact mul_mem a.2 ha
  | zero => simp
  | add _ _ _ _ ha hb => rw [map_add, LinearMap.add_apply]; exact add_mem ha hb
  | smul a u _ ha =>
    rw [show a • u = (a : RatFunc ℚ) • u from rfl, map_smul, LinearMap.smul_apply]
    exact mul_mem a.2 ha

namespace IsNearlyOrthonormal

variable {σ : Type*} {e : σ → M} (h : IsNearlyOrthonormal B e) {c : σ →₀ RatFunc ℚ}
include h

lemma regular (s t : σ) : B (e s) (e t) ∈ regularAtZero := by
  rcases eq_or_ne s t with rfl | hst
  · exact mem_of_sub_one (h.diag s)
  · exact (h.offDiag s t hst).mem

/-- Pairing with the family reads off the coefficients modulo `q`. -/
lemma isSmall_bilin_sub_coeff (hc : ∀ s, c s ∈ regularAtZero) (t : σ) :
    IsSmall (B (linearCombination (RatFunc ℚ) e c) (e t) - c t) := by
  classical
  have h1 : B (linearCombination (RatFunc ℚ) e c) (e t) - c t =
      (∑ s ∈ c.support, c s * B (e s) (e t)) - ∑ s ∈ c.support, if s = t then c s else 0 := by
    rw [Finsupp.linearCombination_apply, Finsupp.sum]
    congr 1
    · simp [LinearMap.sum_apply]
    · rw [Finset.sum_ite_eq']
      split_ifs with ht
      · rfl
      · exact Finsupp.notMem_support_iff.1 ht
  rw [h1, ← Finset.sum_sub_distrib]
  refine IsSmall.sum fun s _ => ?_
  split_ifs with hst
  · subst hst
    simpa [mul_sub] using (h.diag s).mul_left (hc s)
  · simpa using (h.offDiag s t hst).mul_left (hc s)

/-- The norm is the sum of the squares of the coefficients modulo `q`. -/
lemma isSmall_norm_sub_sum_sq (hc : ∀ s, c s ∈ regularAtZero) :
    IsSmall (B (linearCombination (RatFunc ℚ) e c) (linearCombination (RatFunc ℚ) e c) -
      ∑ t ∈ c.support, c t ^ 2) := by
  have h1 : B (linearCombination (RatFunc ℚ) e c) (linearCombination (RatFunc ℚ) e c) =
      ∑ t ∈ c.support, c t * B (linearCombination (RatFunc ℚ) e c) (e t) := by
    conv_lhs => arg 2; rw [Finsupp.linearCombination_apply, Finsupp.sum]
    simp
  rw [h1, ← Finset.sum_sub_distrib]
  refine IsSmall.sum fun t _ => ?_
  simpa [pow_two, mul_sub] using (h.isSmall_bilin_sub_coeff hc t).mul_left (hc t)

omit h in
private lemma regular_of_support (hc : ∀ s ∈ c.support, c s ∈ regularAtZero) (s : σ) :
    c s ∈ regularAtZero := by
  by_cases hs : s ∈ c.support
  · exact hc s hs
  · rw [Finsupp.notMem_support_iff.1 hs]
    exact zero_mem _

/-- A combination of regular norm has regular coefficients. -/
lemma regular_coeff (hv : B (linearCombination (RatFunc ℚ) e c)
    (linearCombination (RatFunc ℚ) e c) ∈ regularAtZero) (s : σ) : c s ∈ regularAtZero := by
  refine regular_of_support (mem_of_forall_isSmall_pow_mul fun m hm => ?_) s
  set a : RatFunc ℚ := RatFunc.X ^ (m + 1)
  have hy : ∀ t, (a • c) t ∈ regularAtZero := fun t => by
    by_cases ht : t ∈ c.support
    · simpa using hm t ht
    · simp [Finsupp.notMem_support_iff.1 ht]
  have h1 := h.isSmall_norm_sub_sum_sq hy
  have h2 : IsSmall (B (linearCombination (RatFunc ℚ) e (a • c))
      (linearCombination (RatFunc ℚ) e (a • c))) := by
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, ← mul_assoc]
    rw [show a * a = RatFunc.X ^ (m + 1 + (m + 1)) from (pow_add _ _ _).symm]
    exact isSmall_X_pow_mul (by omega) hv
  have h3 : IsSmall (∑ t ∈ (a • c).support, 1 * (a • c) t ^ 2) := by
    simpa using h2.sub h1
  intro t ht
  refine isSmall_of_sum_sq (fun _ _ => by simp) h3 t ?_ |> fun h4 => by simpa using h4
  simpa [Finsupp.mem_support_iff, a, RatFunc.X_ne_zero] using ht

/-- A combination of norm divisible by `q` has coefficients divisible by `q`. -/
lemma isSmall_coeff (hv : IsSmall (B (linearCombination (RatFunc ℚ) e c)
    (linearCombination (RatFunc ℚ) e c))) (s : σ) : IsSmall (c s) := by
  by_cases hs : s ∈ c.support
  · have h3 : IsSmall (∑ t ∈ c.support, 1 * c t ^ 2) := by
      simpa using hv.sub (h.isSmall_norm_sub_sum_sq (h.regular_coeff hv.mem))
    exact isSmall_of_sum_sq (fun _ _ => by simp) h3 s hs
  · rw [Finsupp.notMem_support_iff.1 hs]
    exact isSmall_zero

/-- The norm vanishes at zero only. -/
lemma coeff_eq_zero (hv : B (linearCombination (RatFunc ℚ) e c)
    (linearCombination (RatFunc ℚ) e c) = 0) : c = 0 := by
  ext s
  refine eq_zero_of_forall_pow_mul_mem fun k => ?_
  simpa using h.regular_coeff (c := ((RatFunc.X : RatFunc ℚ)⁻¹ ^ k) • c) (by simp [hv]) s

lemma linearIndependent : LinearIndependent (RatFunc ℚ) e :=
  linearIndependent_iff.2 fun c hc => h.coeff_eq_zero (by simp [hc])

omit h in
lemma linearCombination_mem (hc : ∀ s, c s ∈ regularAtZero) :
    linearCombination (RatFunc ℚ) e c ∈ Submodule.span regularAtZero (Set.range e) :=
  Submodule.sum_mem _ fun s _ => smul_mem_of_mem (hc s) (Submodule.subset_span ⟨s, rfl⟩)

omit h in
lemma exists_linearCombination {v : M} (hv : v ∈ Submodule.span regularAtZero (Set.range e)) :
    ∃ c : σ →₀ RatFunc ℚ, (∀ s, c s ∈ regularAtZero) ∧ linearCombination (RatFunc ℚ) e c = v := by
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hv
  refine ⟨c.mapRange (↑) rfl, fun s => by simp, ?_⟩
  rw [Finsupp.linearCombination_apply, Finsupp.sum_mapRange_index (by simp)]
  rfl

/-- The lattice consists of the vectors of regular norm. -/
lemma mem_iff {v : M} (hv : v ∈ Submodule.span (RatFunc ℚ) (Set.range e)) :
    v ∈ Submodule.span regularAtZero (Set.range e) ↔ B v v ∈ regularAtZero := by
  refine ⟨fun hm => bilin_mem_of_mem_span h.regular hm hm, fun hm => ?_⟩
  obtain ⟨c, rfl⟩ := (Finsupp.mem_span_range_iff_exists_finsupp.1 hv)
  rw [← Finsupp.linearCombination_apply] at hm ⊢
  exact linearCombination_mem (h.regular_coeff hm)

omit h in
lemma linearCombination_mem_qMul (hc : ∀ s, IsSmall (c s)) :
    linearCombination (RatFunc ℚ) e c ∈ qMul (Submodule.span regularAtZero (Set.range e)) :=
  Submodule.sum_mem _ fun s _ => smul_mem_qMul_of_isSmall (hc s) (Submodule.subset_span ⟨s, rfl⟩)

/-- Norms of lattice vectors have nonnegative value, zero exactly on multiples of `q`. -/
lemma valueAtZero_norm {v : M} (hv : v ∈ Submodule.span regularAtZero (Set.range e)) :
    0 ≤ valueAtZero ⟨B v v, bilin_mem_of_mem_span h.regular hv hv⟩ ∧
      (IsSmall (B v v) ↔ v ∈ qMul (Submodule.span regularAtZero (Set.range e))) := by
  obtain ⟨c, hc, rfl⟩ := exists_linearCombination hv
  refine ⟨?_, fun hs => linearCombination_mem_qMul (h.isSmall_coeff hs), fun hs => ?_⟩
  · obtain ⟨hm, h0⟩ := isSmall_iff.1 (h.isSmall_norm_sub_sum_sq hc)
    have e1 : valueAtZero ⟨B (linearCombination (RatFunc ℚ) e c)
          (linearCombination (RatFunc ℚ) e c), bilin_mem_of_mem_span h.regular hv hv⟩ =
        valueAtZero (∑ t ∈ c.support, (⟨c t, hc t⟩ : regularAtZero) ^ 2) := by
      rw [← sub_eq_zero, ← map_sub, ← h0]
      exact congrArg valueAtZero (Subtype.ext (by simp))
    rw [e1, map_sum]
    exact Finset.sum_nonneg fun t _ => by rw [map_pow]; exact sq_nonneg _
  · obtain ⟨w, hw, hwe⟩ : ∃ w ∈ Submodule.span regularAtZero (Set.range e),
        linearCombination (RatFunc ℚ) e c = (RatFunc.X : RatFunc ℚ) • w :=
      ⟨_, hs, (smul_inv_smul₀ RatFunc.X_ne_zero _).symm⟩
    simp only [hwe, map_smul, LinearMap.smul_apply, smul_eq_mul]
    exact isSmall_X_mul (mul_mem X_mem_regularAtZero (bilin_mem_of_mem_span h.regular hw hw))

lemma mem_qMul_of_isSmall {v : M} (hv : v ∈ Submodule.span (RatFunc ℚ) (Set.range e))
    (hs : IsSmall (B v v)) : v ∈ qMul (Submodule.span regularAtZero (Set.range e)) :=
  (h.valueAtZero_norm ((h.mem_iff hv).2 hs.mem)).2.1 hs

end IsNearlyOrthonormal

/-! ### Families with a zero-or-one Gram matrix -/

/-- A family spanning `L` whose Gram matrix is zero or one modulo `q`, the norm-zero members
being multiples of `q` and members with pairing one being congruent. -/
structure IsOrthonormalModQ (B : LinearMap.BilinForm (RatFunc ℚ) M)
    (L : Submodule regularAtZero M) {ι : Type*} (x : ι → M) : Prop where
  span_eq : Submodule.span regularAtZero (Set.range x) = L
  zeroOrOne : ∀ a b, IsSmall (B (x a) (x b)) ∨ IsSmall (B (x a) (x b) - 1)
  null : ∀ a, IsSmall (B (x a) (x a)) → x a ∈ qMul L
  congr : ∀ a b, IsSmall (B (x a) (x b) - 1) → x a - x b ∈ qMul L

namespace IsOrthonormalModQ

variable {ι : Type*} {x : ι → M} {L : Submodule regularAtZero M} (h : IsOrthonormalModQ B L x)
include h

lemma regular (a b : ι) : B (x a) (x b) ∈ regularAtZero :=
  (h.zeroOrOne a b).elim IsSmall.mem mem_of_sub_one

lemma mem (a : ι) : x a ∈ L := h.span_eq ▸ Submodule.subset_span ⟨a, rfl⟩

lemma bilin_mem {v w : M} (hv : v ∈ L) (hw : w ∈ L) : B v w ∈ regularAtZero := by
  rw [← h.span_eq] at hv hw
  exact bilin_mem_of_mem_span h.regular hv hw

lemma bilin_isSmall_left {v w : M} (hv : v ∈ qMul L) (hw : w ∈ L) : IsSmall (B v w) := by
  change B v w / RatFunc.X ∈ regularAtZero
  have := h.bilin_mem hv hw
  rwa [map_smul, LinearMap.smul_apply, smul_eq_mul, ← div_eq_inv_mul] at this

lemma bilin_isSmall_right {v w : M} (hv : v ∈ L) (hw : w ∈ qMul L) : IsSmall (B v w) := by
  change B v w / RatFunc.X ∈ regularAtZero
  have := h.bilin_mem hv hw
  rwa [map_smul, smul_eq_mul, ← div_eq_inv_mul] at this

variable [Finite ι]

/-- A finite zero-or-one family has a subfamily that is nearly orthonormal and spans the same
lattice, and every member is a multiple of `q` or congruent to a member of it. -/
lemma exists_subfamily : ∃ S : Set ι, IsNearlyOrthonormal B (fun s : S => x s) ∧
    Submodule.span regularAtZero (Set.range fun s : S => x s) = L ∧
    ∀ a, x a ∈ qMul L ∨ ∃ s ∈ S, x a - x s ∈ qMul L := by
  classical
  let P : Set ι → Prop := fun S =>
    (∀ a ∈ S, IsSmall (B (x a) (x a) - 1)) ∧ ∀ a ∈ S, ∀ b ∈ S, a ≠ b → IsSmall (B (x a) (x b))
  obtain ⟨S, hS⟩ := (Set.toFinite {S : Set ι | P S}).exists_maximal
    ⟨∅, fun a ha => ha.elim, fun a ha => ha.elim⟩
  have hcover : ∀ a, x a ∈ qMul L ∨ ∃ s ∈ S, x a - x s ∈ qMul L := fun a => by
    rcases h.zeroOrOne a a with ha | ha
    · exact .inl (h.null a ha)
    by_cases haS : a ∈ S
    · exact .inr ⟨a, haS, by simp⟩
    by_contra! hc
    refine haS (hS.2 (y := insert a S) ⟨?_, ?_⟩ (Set.subset_insert a S) (Set.mem_insert a S))
    · rintro b (rfl | hb)
      exacts [ha, hS.1.1 b hb]
    · rintro b (rfl | hb) c (rfl | hc') hbc
      · exact absurd rfl hbc
      · exact (h.zeroOrOne b c).resolve_right fun e => hc.2 c hc' (h.congr b c e)
      · exact (h.zeroOrOne b c).resolve_right fun e =>
          hc.2 b hb (by simpa using neg_mem (h.congr b c e))
      · exact hS.1.2 b hb c hc' hbc
  refine ⟨S, ⟨fun s => hS.1.1 s s.2, fun s t hst => hS.1.2 s s.2 t t.2 (Subtype.coe_ne_coe.2 hst)⟩,
    le_antisymm ?_ ?_, hcover⟩
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨s, rfl⟩
    exact h.mem s
  · refine le_of_le_sup_qMul (h.span_eq ▸ Submodule.fg_span (Set.finite_range x)) ?_
    conv_lhs => rw [← h.span_eq]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨a, rfl⟩
    rcases hcover a with ha | ⟨s, hs, ha⟩
    · exact Submodule.mem_sup_right ha
    · rw [← sub_add_cancel (x a) (x s), add_comm]
      exact Submodule.add_mem_sup (Submodule.subset_span ⟨⟨s, hs⟩, rfl⟩) ha

/-- A nearly orthonormal family with the same lattice and the same span over `ℚ(q)`. -/
lemma exists_nearlyOrthonormal : ∃ (S : Set ι), IsNearlyOrthonormal B (fun s : S => x s) ∧
    Submodule.span regularAtZero (Set.range fun s : S => x s) = L ∧
    Submodule.span (RatFunc ℚ) (Set.range fun s : S => x s) =
      Submodule.span (RatFunc ℚ) (Set.range x) := by
  obtain ⟨S, hS, hL, -⟩ := h.exists_subfamily
  refine ⟨S, hS, hL, le_antisymm (Submodule.span_mono (Set.range_comp_subset_range _ x)) ?_⟩
  refine Submodule.span_le.2 ?_
  rintro _ ⟨a, rfl⟩
  exact Submodule.span_le_restrictScalars regularAtZero (RatFunc ℚ) _ (hL.symm ▸ h.mem a)

variable {v : M}

lemma mem_qMul_of_isSmall (hv : v ∈ Submodule.span (RatFunc ℚ) (Set.range x))
    (hs : IsSmall (B v v)) : v ∈ qMul L := by
  obtain ⟨S, hS, rfl, hK⟩ := h.exists_nearlyOrthonormal
  exact hS.mem_qMul_of_isSmall (hK ▸ hv) hs

lemma valueAtZero_norm (hv : v ∈ L) : 0 ≤ valueAtZero ⟨B v v, h.bilin_mem hv hv⟩ ∧
    (valueAtZero ⟨B v v, h.bilin_mem hv hv⟩ = 0 ↔ v ∈ qMul L) := by
  obtain ⟨S, hS, rfl, -⟩ := h.exists_nearlyOrthonormal
  obtain ⟨h0, h1⟩ := hS.valueAtZero_norm hv
  exact ⟨h0, fun e => h1.1 (isSmall_iff.2 ⟨_, e⟩), fun e => (isSmall_iff.1 (h1.2 e)).2⟩

end IsOrthonormalModQ

/-! ### Sums of norms -/

section Sum

variable {κ : Type*} {N : κ → Type*} [∀ m, AddCommGroup (N m)] [∀ m, Module (RatFunc ℚ) (N m)]
  {B : ∀ m, LinearMap.BilinForm (RatFunc ℚ) (N m)} {L : ∀ m, Submodule regularAtZero (N m)}
  {τ : κ → Type*} [∀ m, Finite (τ m)] {x : ∀ m, τ m → N m} {s : Finset κ} {c : κ → RatFunc ℚ}
  {v : ∀ m, N m}

lemma mem_qMul_of_sum_of_mem (h : ∀ m ∈ s, IsOrthonormalModQ (B m) (L m) (x m))
    (hc : ∀ m ∈ s, IsSmall (c m - 1)) (hv : ∀ m ∈ s, v m ∈ L m)
    (hs : IsSmall (∑ m ∈ s, c m * B m (v m) (v m))) : ∀ m ∈ s, v m ∈ qMul (L m) := by
  have h1 : IsSmall (∑ m ∈ s, B m (v m) (v m)) := by
    have h2 := hs.sub (IsSmall.sum fun m hm =>
      (hc m hm).mul_right ((h m hm).bilin_mem (hv m hm) (hv m hm)))
    rw [← Finset.sum_sub_distrib] at h2
    simpa [sub_mul] using h2
  obtain ⟨hm1, h0⟩ := isSmall_iff.1 h1
  intro m hm
  have hsum : ∑ m ∈ s.attach,
      valueAtZero ⟨B m (v m) (v m), (h m m.2).bilin_mem (hv m m.2) (hv m m.2)⟩ = 0 := by
    rw [← map_sum, ← h0]
    exact congrArg valueAtZero (Subtype.ext (by
      rw [AddSubmonoidClass.coe_finsetSum]
      exact Finset.sum_attach s fun m => B m (v m) (v m)))
  exact ((h m hm).valueAtZero_norm (hv m hm)).2.1
    ((Finset.sum_eq_zero_iff_of_nonneg (s := s.attach) fun l _ =>
      ((h l.1 l.2).valueAtZero_norm (hv l.1 l.2)).1).1 hsum ⟨m, hm⟩ (Finset.mem_attach _ _))

/-- If a weighted sum of norms is regular, every summand lies in its lattice. -/
lemma mem_of_sum (h : ∀ m ∈ s, IsOrthonormalModQ (B m) (L m) (x m))
    (hc : ∀ m ∈ s, IsSmall (c m - 1))
    (hv : ∀ m ∈ s, v m ∈ Submodule.span (RatFunc ℚ) (Set.range (x m)))
    (hs : ∑ m ∈ s, c m * B m (v m) (v m) ∈ regularAtZero) : ∀ m ∈ s, v m ∈ L m := by
  suffices key : ∀ k : ℕ, (∀ m ∈ s, (RatFunc.X : RatFunc ℚ) ^ k • v m ∈ L m) →
      ∀ m ∈ s, v m ∈ L m by
    have hp : ∀ m, ∃ k : ℕ, m ∈ s → (RatFunc.X : RatFunc ℚ) ^ k • v m ∈ L m := fun m => by
      by_cases hm : m ∈ s
      · obtain ⟨k, hk⟩ := exists_X_pow_smul_mem_span (hv m hm)
        exact ⟨k, fun _ => (h m hm).span_eq ▸ hk⟩
      · exact ⟨0, fun e => absurd e hm⟩
    choose p hp using hp
    refine key (s.sup p) fun m hm => ?_
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Finset.le_sup (f := p) hm)
    rw [hd, add_comm, pow_add, mul_smul]
    exact smul_mem_of_mem (X_pow_mem_regularAtZero d) (hp m hm)
  intro k
  induction k with
  | zero => exact fun hk m hm => by simpa using hk m hm
  | succ k ih =>
    refine fun hk => ih fun m hm => ?_
    have hq := mem_qMul_of_sum_of_mem h hc hk (by
      rw [show ∑ m ∈ s, c m * B m ((RatFunc.X : RatFunc ℚ) ^ (k + 1) • v m)
          ((RatFunc.X : RatFunc ℚ) ^ (k + 1) • v m) =
          RatFunc.X ^ (k + 1 + (k + 1)) * ∑ m ∈ s, c m * B m (v m) (v m) by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun m _ => by simp; ring]
      exact isSmall_X_pow_mul (by omega) hs) m hm
    rwa [mem_qMul, pow_succ', mul_smul, inv_smul_smul₀ RatFunc.X_ne_zero] at hq

end Sum

end Canon.CrystalLattice

end
