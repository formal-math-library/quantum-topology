import Canon.Lemmas.VonNeumann.ElementInstances
import Canon.Lemmas.VonNeumann.FiniteFactor.IndependentSites
import Canon.Lemmas.VonNeumann.FiniteFactor.Halving
import Canon.Lemmas.VonNeumann.NormalMap
import Mathlib.Analysis.CStarAlgebra.Unitary.Span

/-!
# The trace of a finite factor with asymptotically scalar copies of itself

Let `α n` be homomorphisms of a finite factor `M` into itself with commuting images for different
`n`, such that along an ultrafilter every `α n x` tends weakly to a scalar `τ x`. Then `τ` gives
each member of a uniform partition the same weight, so it depends on a projection only through its
equivalence class, is tracial, and is continuous along decreasing sequences of projections.

## Main results

* `VonNeumannAlgebra.TailHoms.tail_mul_comm`: `τ` is tracial.
* `VonNeumannAlgebra.TailHoms.tendsto_tail_zero`: `τ` is continuous at zero along decreasing
  sequences of projections.
-/

open Filter Topology
open scoped InnerProductSpace ComplexOrder

namespace VonNeumannAlgebra

attribute [local instance] opSort elementsStar elementsModule elementsAddCommMonoid elementsRing
  elementsSemiring elementsStarRing elementsAlgebra homCoe actCoe

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {M : VonNeumannAlgebra H}

section CStar

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- A positive element of a C⋆-algebra is a square, of an element that commutes with all that
commutes with it. -/
private theorem exists_square {a : A} (ha : 0 ≤ a) :
    ∃ b : A, star b * b = a ∧ ∀ y, Commute a y → Commute b y := by
  refine ⟨CFC.sqrt a, ?_, fun y hy => ?_⟩
  · rw [(CFC.sqrt_nonneg _).isSelfAdjoint.star_eq, CFC.sqrt_mul_sqrt_self _ ha]
  · rw [CFC.sqrt_eq_real_sqrt _ ha, cfcₙ_eq_cfc]
    exact hy.cfc_real _

/-- A self-adjoint contraction of a C⋆-algebra is the mean of a unitary element and its adjoint. -/
private theorem exists_unitary_mean {a : A} (ha : IsSelfAdjoint a) (ha1 : ‖a‖ ≤ 1) :
    ∃ u : A, star u * u = 1 ∧ u * star u = 1 ∧ a = (2 : ℂ)⁻¹ • (u + star u) ∧
      ∀ y, Commute a y → Commute u y := by
  have hu := Unitary.mem_iff.1 (ha.self_add_I_smul_cfcSqrt_sub_sq_mem_unitary a ha1)
  have h0 : 0 ≤ 1 - a ^ 2 := by
    rwa [sub_nonneg, ← CStarAlgebra.norm_le_one_iff_of_nonneg (a ^ 2), sq, ha.norm_mul_self,
      sq_le_one_iff₀ (norm_nonneg _)]
  have hs : star (CFC.sqrt (1 - a ^ 2)) = CFC.sqrt (1 - a ^ 2) :=
    (CFC.sqrt_nonneg (1 - a ^ 2)).isSelfAdjoint.star_eq
  refine ⟨_, hu.1, hu.2, ?_, fun y hy => ?_⟩
  · rw [star_add, star_smul, ha.star_eq, hs, Complex.star_def, Complex.conj_I]
    module
  · rw [CFC.sqrt_eq_real_sqrt _ h0, cfcₙ_eq_cfc]
    exact hy.add_left ((((Commute.one_left y).sub_left (hy.pow_left 2)).cfc_real _).smul_left _)

/-- A positive contraction of a C⋆-algebra is the mean of a descending staircase of functions of
it. -/
private theorem exists_stairs {x : A} (h0 : 0 ≤ x) (h1 : x ≤ 1) (N : ℕ) :
    ∃ g : ℕ → A, (∀ k, 0 ≤ g k ∧ g k ≤ 1) ∧ (∀ k, g k * g (k + 1) = g (k + 1)) ∧
      ∑ k : Fin N, g k = (N : ℂ) • x ∧ ∀ k y, Commute x y → Commute (g k) y := by
  have hsa : IsSelfAdjoint x := h0.isSelfAdjoint
  set φ : ℕ → ℝ → ℝ := fun k t => max 0 (min 1 (N * t - k)) with hφ
  have hφc : ∀ k, Continuous (φ k) := fun k => by fun_prop
  refine ⟨fun k => cfc (φ k) x, fun k => ⟨cfc_nonneg fun t _ => le_max_left _ _,
    cfc_le_one (φ k) x fun t _ => by simp [hφ]⟩, fun k => ?_, ?_, fun k y hy => hy.cfc_real _⟩
  · rw [← cfc_mul _ _ x (hφc k).continuousOn (hφc (k + 1)).continuousOn]
    refine cfc_congr fun t _ => ?_
    simp only [hφ, Nat.cast_succ]
    rcases le_total ((N : ℝ) * t - (k + 1)) 0 with h | h
    · rw [min_eq_right (h.trans zero_le_one), max_eq_left h, mul_zero]
    · have : (1 : ℝ) ≤ N * t - k := by linarith
      rw [min_eq_left this, max_eq_right zero_le_one, one_mul]
  have key : ∀ t ∈ spectrum ℝ x, ∑ k ∈ Finset.range N, φ k t = (N : ℝ) * t := by
    intro t ht
    have ht0 : 0 ≤ t := spectrum_nonneg_of_nonneg h0 ht
    have ht1 : t ≤ 1 := (CFC.le_one_iff (R := ℝ) x hsa).1 h1 t ht
    have : ∀ n : ℕ, ∑ k ∈ Finset.range n, φ k t = min (n : ℝ) (N * t) := by
      intro n
      induction n with
      | zero => simp [mul_nonneg (Nat.cast_nonneg N) ht0]
      | succ n ih =>
        rw [Finset.sum_range_succ, ih, Nat.cast_succ]
        simp only [hφ]
        rcases le_total ((N : ℝ) * t) n with h | h
        · rw [min_eq_right h, min_eq_right (h.trans (by linarith)),
            min_eq_right (by linarith : (N : ℝ) * t - n ≤ 1), max_eq_left (sub_nonpos.2 h),
            add_zero]
        · rw [min_eq_left h]
          rcases le_total ((n : ℝ) + 1) (N * t) with h' | h'
          · rw [min_eq_left h', min_eq_left (by linarith), max_eq_right zero_le_one]
          · rw [min_eq_right h', min_eq_right (by linarith), max_eq_right (by linarith)]
            ring
    rw [this, min_eq_right (mul_le_of_le_one_right (Nat.cast_nonneg N) ht1)]
  rw [Fin.sum_univ_eq_sum_range (fun k => cfc (φ k) x), ← cfc_sum _ _ _ fun k _ =>
    (hφc k).continuousOn]
  rw [show (∑ k ∈ Finset.range N, φ k) = fun t => ∑ k ∈ Finset.range N, φ k t from
    funext fun t => Finset.sum_apply t _ _, cfc_congr key, cfc_const_mul_id (N : ℝ) x]
  exact (Complex.coe_smul (N : ℝ) x).symm.trans (by norm_num)

/-- Projections between the steps of a staircase have nearly the same mean. -/
private theorem norm_sub_mean_le {x : A} {g P : ℕ → A} (hg : ∀ k, 0 ≤ g k ∧ g k ≤ 1)
    (hP : ∀ k, IsStarProjection (P k)) (hfix : ∀ k, P k * g k = g k)
    (hfix' : ∀ k, g k * P (k + 1) = P (k + 1)) {N : ℕ} (hN : 0 < N)
    (hsum : ∑ k : Fin N, g k = (N : ℂ) • x) :
    ‖x - (N : ℂ)⁻¹ • ∑ k : Fin N, P k‖ ≤ (N : ℝ)⁻¹ := by
  have hs : ∀ k, star (g k) = g k := fun k => (hg k).1.isSelfAdjoint.star_eq
  have hle : ∀ k, g k ≤ P k := fun k => by
    have h2 : g k * P k = g k := by
      simpa [hs, (hP k).isSelfAdjoint.star_eq] using congrArg star (hfix k)
    have := (hP k).isSelfAdjoint.conjugate_le_conjugate (hg k).2
    rwa [mul_one, (hP k).isIdempotentElem.eq, mul_assoc, h2, hfix] at this
  have hge : ∀ k, P (k + 1) ≤ g k := fun k => by
    have hpg : P (k + 1) * g k = P (k + 1) := by
      simpa [hs, (hP (k + 1)).isSelfAdjoint.star_eq] using congrArg star (hfix' k)
    have := (hP (k + 1)).one_sub.isSelfAdjoint.conjugate_nonneg (hg k).1
    rw [sub_mul, one_mul, hpg, mul_sub, mul_one, sub_mul (g k), hfix',
      (hP (k + 1)).isIdempotentElem.eq, sub_self, sub_zero] at this
    exact sub_nonneg.1 this
  have hb0 : 0 ≤ ∑ k : Fin N, P k - (N : ℂ) • x := by
    rw [sub_nonneg, ← hsum]; exact Finset.sum_le_sum fun k _ => hle k
  have hb1 : ∑ k : Fin N, P k - (N : ℂ) • x ≤ P 0 := by
    rw [← hsum, sub_le_iff_le_add', Fin.sum_univ_eq_sum_range P, Fin.sum_univ_eq_sum_range g]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
    rw [Finset.sum_range_succ']
    gcongr
    refine (Finset.sum_le_sum fun k _ => hge k).trans ?_
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 m.le_succ)
      fun k _ _ => (hg k).1
  have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  rw [show x - (N : ℂ)⁻¹ • ∑ k : Fin N, P k =
      -((N : ℂ)⁻¹ • (∑ k : Fin N, P k - (N : ℂ) • x)) by
    rw [smul_sub, smul_smul, inv_mul_cancel₀ hNc, one_smul, neg_sub],
    norm_neg, norm_smul, norm_inv, Complex.norm_natCast]
  exact mul_le_of_le_one_right (by positivity)
    ((CStarAlgebra.norm_le_norm_of_nonneg_of_le hb0 hb1).trans (hP 0).norm_le)

omit [PartialOrder A] [StarOrderedRing A] in
/-- Conjugation with an isometry does not increase the norm. -/
private theorem norm_conj_le {u : A} (hu : star u * u = 1) (z : A) : ‖u * z * star u‖ ≤ ‖z‖ := by
  have hu1 : ‖u‖ ≤ 1 := by
    have h1 : ‖u‖ * ‖u‖ = ‖(1 : A)‖ := by rw [← hu, CStarRing.norm_star_mul_self]
    have h2 : ‖(1 : A)‖ ≤ 1 := (IsStarProjection.one A).norm_le
    nlinarith [norm_nonneg u]
  calc ‖u * z * star u‖ ≤ ‖u‖ * ‖z‖ * ‖u‖ := by
        refine (norm_mul_le _ _).trans ?_
        rw [norm_star]
        gcongr
        exact norm_mul_le _ _
    _ ≤ 1 * ‖z‖ * 1 := by gcongr
    _ = ‖z‖ := by ring

/-- A self-adjoint element is moved to a positive contraction by an affine map. -/
private theorem affine_mem_Icc {a : A} (ha : IsSelfAdjoint a) {r : ℂ}
    (hr : r = ((‖a‖ + 1 : ℝ) : ℂ)) :
    0 ≤ (2 * r)⁻¹ • (a + r • 1) ∧ (2 * r)⁻¹ • (a + r • 1) ≤ 1 := by
  have hr0 : (0 : ℝ) < ‖a‖ + 1 := by positivity
  have hmap : algebraMap ℝ A (‖a‖ + 1) = r • 1 := by
    rw [Algebra.algebraMap_eq_smul_one, hr, Complex.coe_smul]
  have hmono : algebraMap ℝ A ‖a‖ ≤ algebraMap ℝ A (‖a‖ + 1) := algebraMap_mono _ (by linarith)
  have hb0 : 0 ≤ a + r • 1 := by
    rw [← hmap, ← neg_le_iff_add_nonneg]
    exact (neg_le_neg hmono).trans ha.neg_algebraMap_norm_le_self
  have hb2 : a + r • 1 ≤ ((2 : ℝ) * (‖a‖ + 1)) • (1 : A) := by
    rw [two_mul, add_smul, show (‖a‖ + 1) • (1 : A) = r • 1 from
      (Algebra.algebraMap_eq_smul_one _).symm.trans hmap]
    exact add_le_add ((ha.le_algebraMap_norm_self.trans hmono).trans_eq hmap) le_rfl
  have hcoe : (2 * r)⁻¹ • (a + r • 1) = ((2 : ℝ) * (‖a‖ + 1))⁻¹ • (a + r • 1) := by
    rw [hr, ← Complex.coe_smul]; push_cast; rfl
  rw [hcoe]
  exact ⟨smul_nonneg (by positivity) hb0, (smul_le_smul_of_nonneg_left hb2 (by positivity)).trans_eq
    (inv_smul_smul₀ (by positivity) _)⟩

end CStar

/-- An element of the algebra has its real and imaginary part there. -/
private theorem exists_selfAdjoint_parts {x : H →L[ℂ] H} (hxM : x ∈ M) : ∃ a b, a ∈ M ∧ b ∈ M ∧
    IsSelfAdjoint a ∧ IsSelfAdjoint b ∧ x = a + Complex.I • b := by
  refine ⟨realPart x, imaginaryPart x, ?_, ?_, (realPart x).2, (imaginaryPart x).2,
    (realPart_add_I_smul_imaginaryPart x).symm⟩
  · rw [realPart_apply_coe, ← Complex.coe_smul]
    exact M.toStarSubalgebra.smul_mem (add_mem hxM (star_mem hxM)) _
  · rw [imaginaryPart_apply_coe, ← Complex.coe_smul]
    exact M.toStarSubalgebra.smul_mem
      (M.toStarSubalgebra.smul_mem (sub_mem hxM (star_mem hxM)) _) _

/-- A positive element below a multiple of the identity is a square. -/
theorem exists_star_mul_self_of_le (M : VonNeumannAlgebra H) {x : H →L[ℂ] H} (hx : x ∈ M)
    {r : ℝ} (hr : x ≤ (r : ℂ) • 1) : ∃ y ∈ M, star y * y = (r : ℂ) • 1 - x := by
  obtain ⟨b, hb, hbc⟩ := exists_square (sub_nonneg.2 hr)
  refine ⟨b, (mem_iff_forall_commutant M).2 fun y hy => ((hbc y ?_).eq).symm, hb⟩
  exact ((mem_iff_forall_commutant M).1
    (sub_mem (M.toStarSubalgebra.smul_mem (one_mem M) _) hx) y hy).symm

/-- An operator `star a * a` is at most the square of the norm. -/
theorem star_mul_self_le_norm_sq (a : H →L[ℂ] H) :
    star a * a ≤ ((‖a‖ ^ 2 : ℝ) : ℂ) • 1 := by
  refine CStarAlgebra.star_mul_le_algebraMap_norm_sq.trans_eq ?_
  rw [Algebra.algebraMap_eq_smul_one, ← Complex.coe_smul]

/-- A positive contraction is close in norm to an average of projections of the algebra. -/
theorem exists_projections_near (M : VonNeumannAlgebra H) {x : H →L[ℂ] H} (hx : x ∈ M)
    (h0 : 0 ≤ x) (h1 : x ≤ 1) {N : ℕ} (hN : 0 < N) :
    ∃ P : Fin N → H →L[ℂ] H, (∀ k, P k ∈ M ∧ IsStarProjection (P k)) ∧
      ‖x - (N : ℂ)⁻¹ • ∑ k, P k‖ ≤ (N : ℝ)⁻¹ := by
  obtain ⟨g, hg, hgg, hsum, hgc⟩ := exists_stairs h0 h1 N
  set P : ℕ → H →L[ℂ] H := fun k =>
    (LinearMap.range ((g k : H →L[ℂ] H) : H →ₗ[ℂ] H)).topologicalClosure.starProjection
  have hPM : ∀ k, P k ∈ M := fun k => closureProj_mem _ M (by
    rintro y hy _ ⟨η, rfl⟩
    exact ⟨y η, DFunLike.congr_fun (hgc k y ((mem_iff_forall_commutant M).1 hx y hy).symm) η⟩)
  have hP : ∀ k, IsStarProjection (P k) := fun k => isStarProjection_closureProj _
  have hfix : ∀ k, P k * g k = g k := fun k => closureProj_mul_eq_self _ fun ξ => ⟨ξ, rfl⟩
  have hfix' : ∀ k, g k * P (k + 1) = P (k + 1) := fun k => mul_closureProj_eq_self _ (by
    rintro _ ⟨η, rfl⟩
    exact DFunLike.congr_fun (hgg k) η)
  exact ⟨fun k => P k, fun k => ⟨hPM k, hP k⟩, norm_sub_mean_le hg hP hfix hfix' hN hsum⟩

/-- Homomorphisms with commuting images into `M` whose values tend weakly to scalars along an
ultrafilter. -/
structure TailHoms (M : VonNeumannAlgebra H) (α : ℕ → M.toStarSubalgebra →⋆ₐ[ℂ] (H →L[ℂ] H))
    (U : Ultrafilter ℕ) : Prop where
  /-- The values lie in the algebra. -/
  mem : ∀ n x, α n x ∈ M
  /-- Different images commute. -/
  comm : ∀ n m, n ≠ m → ∀ x y, α n x * α m y = α m y * α n x
  /-- The ultrafilter lives at infinity. -/
  le_cofinite : (U : Filter ℕ) ≤ Filter.cofinite
  /-- The weak limits are scalars. -/
  exists_scalar : ∀ x, ∃ c : ℂ, ∀ ξ η : H,
    Tendsto (fun n => ⟪ξ, α n x η⟫_ℂ) U (𝓝 (c * ⟪ξ, η⟫_ℂ))

namespace TailHoms

variable {α : ℕ → M.toStarSubalgebra →⋆ₐ[ℂ] (H →L[ℂ] H)} {U : Ultrafilter ℕ}
  (h : TailHoms M α U) {x y p q : H →L[ℂ] H}

include h

open scoped Classical in
/-- The scalar to which the copies of an element tend. -/
noncomputable def tail (x : H →L[ℂ] H) : ℂ :=
  if hx : x ∈ M then Classical.choose (h.exists_scalar ⟨x, hx⟩) else 0

/-- The defining limit. -/
theorem tendsto_tail (hx : x ∈ M) (ξ η : H) :
    Tendsto (fun n => ⟪ξ, α n ⟨x, hx⟩ η⟫_ℂ) U (𝓝 (h.tail x * ⟪ξ, η⟫_ℂ)) := by
  rw [tail, dif_pos hx]
  exact Classical.choose_spec (h.exists_scalar ⟨x, hx⟩) ξ η

variable [Nontrivial H]

/-- A scalar limit determines the value. -/
theorem tail_eq (hx : x ∈ M) {c : ℂ}
    (hc : ∀ ξ η : H, Tendsto (fun n => ⟪ξ, α n ⟨x, hx⟩ η⟫_ℂ) U (𝓝 (c * ⟪ξ, η⟫_ℂ))) :
    h.tail x = c := by
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  exact mul_right_cancel₀ (inner_self_ne_zero.2 hv)
    (tendsto_nhds_unique (h.tendsto_tail hx v v) (hc v v))

/-- The value is additive. -/
theorem tail_add (hx : x ∈ M) (hy : y ∈ M) : h.tail (x + y) = h.tail x + h.tail y := by
  refine h.tail_eq (add_mem hx hy) fun ξ η => ?_
  rw [add_mul]
  refine ((h.tendsto_tail hx ξ η).add (h.tendsto_tail hy ξ η)).congr fun n => ?_
  rw [← inner_add_right, ← add_apply, ← map_add]
  rfl

/-- The value is homogeneous. -/
theorem tail_smul (c : ℂ) (hx : x ∈ M) : h.tail (c • x) = c * h.tail x := by
  refine h.tail_eq (M.toStarSubalgebra.smul_mem hx c) fun ξ η => ?_
  rw [mul_assoc]
  refine ((h.tendsto_tail hx ξ η).const_mul c).congr fun n => ?_
  rw [← inner_smul_right, ← smul_apply, ← map_smul]
  rfl

/-- The value at one is one. -/
theorem tail_one : h.tail 1 = 1 := by
  refine h.tail_eq (one_mem M) fun ξ η => ?_
  rw [one_mul]
  refine tendsto_const_nhds.congr fun n => ?_
  rw [show (⟨1, one_mem M⟩ : M.toStarSubalgebra) = 1 from rfl, map_one, one_apply_eq_self]

/-- The value at zero is zero. -/
theorem tail_zero : h.tail 0 = 0 := by
  simpa using h.tail_smul 0 (zero_mem M)

/-- The value of a difference. -/
theorem tail_sub (hx : x ∈ M) (hy : y ∈ M) : h.tail (x - y) = h.tail x - h.tail y := by
  rw [eq_sub_iff_add_eq, ← h.tail_add (sub_mem hx hy) hy, sub_add_cancel]

/-- The value of a sum. -/
theorem tail_sum {κ : Type*} (s : Finset κ) {f : κ → H →L[ℂ] H} (hf : ∀ i ∈ s, f i ∈ M) :
    h.tail (∑ i ∈ s, f i) = ∑ i ∈ s, h.tail (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using h.tail_zero
  | @insert a t hat ih =>
    rw [Finset.sum_insert hat, Finset.sum_insert hat, h.tail_add (hf a (Finset.mem_insert_self a t))
      (sum_mem fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

/-- The value commutes with adjoints. -/
theorem tail_star (hx : x ∈ M) : h.tail (star x) = star (h.tail x) := by
  refine h.tail_eq (star_mem hx) fun ξ η => ?_
  have := (h.tendsto_tail hx η ξ).star
  rw [star_mul', show star ⟪η, ξ⟫_ℂ = ⟪ξ, η⟫_ℂ from inner_conj_symm ξ η] at this
  refine this.congr fun n => ?_
  rw [show (⟨star x, star_mem hx⟩ : M.toStarSubalgebra) = star ⟨x, hx⟩ from rfl, map_star,
    ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
  exact inner_conj_symm _ _

/-- The value is positive. -/
theorem tail_star_mul_self_nonneg (hy : y ∈ M) : 0 ≤ h.tail (star y * y) := by
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  have h1 := h.tendsto_tail (mul_mem (star_mem hy) hy) v v
  have h2 : 0 ≤ h.tail (star y * y) * ⟪v, v⟫_ℂ := by
    refine ge_of_tendsto' h1 fun n => ?_
    rw [show (⟨star y * y, mul_mem (star_mem hy) hy⟩ : M.toStarSubalgebra) =
      star ⟨y, hy⟩ * ⟨y, hy⟩ from rfl, map_mul, map_star, mul_apply_eq_comp,
      ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
      inner_self_eq_norm_sq_to_K]
    rw [← RCLike.ofReal_pow]
    exact Complex.zero_le_real.2 (sq_nonneg _)
  have hvv : 0 < ⟪v, v⟫_ℂ := by
    rw [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow]
    exact Complex.zero_lt_real.2 (by have := norm_pos_iff.2 hv; positivity)
  obtain ⟨hre, him⟩ := Complex.lt_def.1 hvv
  obtain ⟨h3, h4⟩ := Complex.nonneg_iff.1 h2
  simp only [Complex.mul_re, Complex.mul_im, ← him, Complex.zero_im, mul_zero, sub_zero,
    zero_add] at h3 h4
  exact Complex.nonneg_iff.2 ⟨nonneg_of_mul_nonneg_left h3 hre,
    ((mul_eq_zero.1 h4.symm).resolve_right hre.ne').symm⟩

/-- The value is bounded by the norm. -/
theorem norm_tail_le (hx : x ∈ M) : ‖h.tail x‖ ≤ ‖x‖ := by
  obtain ⟨v, hv⟩ := exists_norm_eq H zero_le_one
  have h1 := (h.tendsto_tail hx v v).norm
  rw [inner_self_eq_norm_sq_to_K, hv, RCLike.ofReal_one, one_pow, mul_one] at h1
  refine le_of_tendsto' h1 fun n => (norm_inner_le_norm _ _).trans ?_
  rw [hv, one_mul]
  refine ((α n ⟨x, hx⟩).le_opNorm v).trans ?_
  rw [hv, mul_one]
  exact norm_starAlgHom_le (α n) _

omit [Nontrivial H] in
/-- The copies of a uniform partition are independent. -/
private theorem independentSites {ι : Type*} [Fintype ι] {e : ι → H →L[ℂ] H}
    (he : IsUniformPartition M.toStarSubalgebra e) :
    IndependentSites M (fun n => (α n).range) fun n a => α n ⟨e a, he.mem a⟩ := by
  refine ⟨fun n => ?_, fun n m hnm => ?_, fun n => he.map (α n)⟩
  · rintro _ ⟨y, rfl⟩; exact h.mem n y
  · rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩; exact h.comm n m hnm x y

/-- A sum of members of a uniform partition has the weight of its size. -/
theorem tail_sum_partition [TopologicalSpace.SeparableSpace H] (hM : M.IsFiniteFactor)
    {ι : Type*} [Fintype ι] {e : ι → H →L[ℂ] H}
    (he : IsUniformPartition M.toStarSubalgebra e) (s : Finset ι) :
    h.tail (∑ a ∈ s, e a) = (s.card : ℂ) / Fintype.card ι := by
  classical
  have hsite := h.independentSites he
  have hone : ∀ a, h.tail (e a) = (Fintype.card ι : ℂ)⁻¹ := fun a =>
    hM.eq_inv_card hsite h.le_cofinite a fun ξ η => h.tendsto_tail (he.mem a) ξ η
  rw [h.tail_sum s fun a _ => he.mem a, Finset.sum_congr rfl fun a _ => hone a,
    Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]

/-- A finite factor other than the scalars has uniform partitions of arbitrarily many members. -/
theorem exists_large_partition (hM : M.IsFiniteFactor)
    (hns : ∃ x ∈ M, ∀ c : ℂ, x ≠ c • (1 : H →L[ℂ] H)) (n : ℕ) :
    ∃ N, n < N ∧ ∃ e : Fin N → H →L[ℂ] H, IsUniformPartition M.toStarSubalgebra e := by
  obtain ⟨m, hm, e, he⟩ := hM.exists_isUniformPartition hns
  have hsite := h.independentSites he
  exact ⟨m ^ n, Nat.lt_pow_self hm, _,
    (hsite.atom_partition (fun i : Fin n => (i : ℕ)) Fin.val_injective M.toStarSubalgebra
      fun i => hsite.le _).1.reindex
      ((finCongr (by simp)).trans (Fintype.equivFin (Fin n → Fin m)).symm)⟩

omit [Nontrivial H] in
/-- The real part of the value at a projection. -/
theorem re_tail_nonneg [Nontrivial H] (hpM : p ∈ M) (hp : IsStarProjection p) :
    0 ≤ (h.tail p).re := by
  have := h.tail_star_mul_self_nonneg hpM
  rw [hp.isSelfAdjoint.star_eq, hp.isIdempotentElem.eq] at this
  exact (Complex.nonneg_iff.1 this).1

/-- The value is monotone on projections. -/
theorem re_tail_mono (hpM : p ∈ M) (hqM : q ∈ M) (hp : IsStarProjection p)
    (hq : IsStarProjection q) (hle : q * p = p) : (h.tail p).re ≤ (h.tail q).re := by
  have hle' : p * q = p := by
    simpa [hp.isSelfAdjoint.star_eq, hq.isSelfAdjoint.star_eq] using congrArg star hle
  have hd : IsStarProjection (q - p) := by
    refine ⟨?_, hq.isSelfAdjoint.sub hp.isSelfAdjoint⟩
    rw [IsIdempotentElem, mul_sub, sub_mul, sub_mul, hq.isIdempotentElem.eq, hle, hle',
      hp.isIdempotentElem.eq, sub_self, sub_zero]
  have h1 := h.re_tail_nonneg (sub_mem hqM hpM) hd
  rw [h.tail_sub hqM hpM, Complex.sub_re] at h1
  linarith

section Tracial

variable [TopologicalSpace.SeparableSpace H] (hM : M.IsFiniteFactor)
  (hns : ∃ x ∈ M, ∀ c : ℂ, x ≠ c • (1 : H →L[ℂ] H))

include hM

/-- A projection under some members of a partition weighs at most as much. -/
theorem re_tail_le_of_projLE {ι : Type*} [Fintype ι] {e : ι → H →L[ℂ] H}
    (he : IsUniformPartition M.toStarSubalgebra e) (s : Finset ι) (hp : IsStarProjection p)
    (hle : ProjLE M.toStarSubalgebra p (∑ a ∈ s, e a)) :
    (h.tail p).re ≤ (s.card : ℝ) / Fintype.card ι := by
  have hS := he.isStarProjection_sum s
  obtain ⟨r, hr, hr1, hr2⟩ := hle.exists_projEquiv hp
  obtain ⟨u, huM, u1, u2, hu⟩ := hM.exists_unitary hp hr1
  have he' := he.conj (u := star u) (star_mem huM) (by rw [star_star]; exact u2)
    (by rw [star_star]; exact u1)
  have h1 := h.tail_sum_partition hM he' s
  have hp' : star u * r * u = p := by
    rw [← hu, show star u * (u * p * star u) * u = star u * u * p * (star u * u) by
      simp only [mul_assoc], u1, one_mul, mul_one]
  have h2 := h.re_tail_mono (p := p) hr1.mem_left (sum_mem fun a _ => he'.mem a) hp
    (he'.isStarProjection_sum s) (by
      rw [← Finset.sum_mul, ← Finset.mul_sum, star_star, ← hp',
        show star u * (∑ a ∈ s, e a) * u * (star u * r * u) =
          star u * (∑ a ∈ s, e a) * (u * star u) * r * u by simp only [mul_assoc],
        u2, mul_one, mul_assoc (star u), hr2])
  rw [h1] at h2
  simpa using h2

/-- A projection over some members of a partition weighs at least as much. -/
theorem le_re_tail_of_projLE {ι : Type*} [Fintype ι] {e : ι → H →L[ℂ] H}
    (he : IsUniformPartition M.toStarSubalgebra e) (s : Finset ι) (hp : IsStarProjection p)
    (hpM : p ∈ M) (hle : ProjLE M.toStarSubalgebra (∑ a ∈ s, e a) p) :
    (s.card : ℝ) / Fintype.card ι ≤ (h.tail p).re := by
  have hS := he.isStarProjection_sum s
  obtain ⟨r, hr, hr1, hr2⟩ := hle.exists_projEquiv hS
  obtain ⟨u, huM, u1, u2, hu⟩ := hM.exists_unitary hS hr1
  have he' := he.conj huM u1 u2
  have h1 := h.tail_sum_partition hM he' s
  have h2 := h.re_tail_mono (p := r) (q := p) hr1.mem_right hpM hr hp hr2
  rw [← Finset.sum_mul, ← Finset.mul_sum, hu] at h1
  rw [h1] at h2
  simpa using h2

include hns

/-- Equivalent projections have the same value. -/
theorem tail_eq_of_projEquiv (hp : IsStarProjection p)
    (hpq : ProjEquiv M.toStarSubalgebra p q) : h.tail p = h.tail q := by
  classical
  have hq := hpq.isStarProjection hp
  have him : ∀ {r}, IsStarProjection r → r ∈ M → (h.tail r).im = 0 := fun {r} hr hrM => by
    have := h.tail_star hrM
    rw [hr.isSelfAdjoint.star_eq, Complex.star_def] at this
    exact Complex.conj_eq_iff_im.1 this.symm
  refine Complex.ext ?_ (by rw [him hp hpq.mem_left, him hq hpq.mem_right])
  refine eq_of_forall_dist_le fun ε hε => ?_
  obtain ⟨n, hn⟩ := exists_nat_gt ε⁻¹
  obtain ⟨N, hN, e, he⟩ := h.exists_large_partition hM hns n
  set s : ℕ → Finset (Fin N) := fun i => Finset.univ.filter fun a : Fin N => (a : ℕ) < i
  have hs : ∀ i ≤ N, (s i).card = i := fun i hi => by
    rw [Fin.card_filter_val_lt, min_eq_right hi]
  set g : ℕ → Prop := fun i => ProjLE M.toStarSubalgebra (∑ a ∈ s i, e a) p
  have hg0 : g 0 := by
    have : s 0 = ∅ := by simp [s]
    show ProjLE _ _ _
    rw [this, Finset.sum_empty]
    exact ProjLE.of_mul_eq (.zero _) (zero_mem M) (mul_zero p)
  set i := Nat.findGreatest g N with hi
  have hiN : i ≤ N := Nat.findGreatest_le N
  have hgi : g i := Nat.findGreatest_spec (Nat.zero_le N) hg0
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (Nat.zero_le n).trans_lt hN
  have hb : ∀ r, IsStarProjection r → ProjEquiv M.toStarSubalgebra p r →
      (h.tail r).re ∈ Set.Icc ((i : ℝ) / N) ((i + 1 : ℝ) / N) := fun r hr hpr => by
    refine ⟨?_, ?_⟩
    · have := h.le_re_tail_of_projLE hM he (s i) hr hpr.mem_right
        (hgi.trans (hpr.projLE hp))
      rwa [hs i hiN, Fintype.card_fin] at this
    rcases hiN.eq_or_lt with hiN' | hiN'
    · have h1 : (∑ a ∈ s i, e a) = 1 := by
        rw [show s i = Finset.univ from
          Finset.filter_true_of_mem fun a _ => lt_of_lt_of_eq a.2 hiN'.symm, he.sum_eq_one]
      have hp1 : p = 1 := hM.eq_one_of_projLE (h1 ▸ hgi)
      have hr1 : r = 1 := hM.eq_one_of_projLE (hp1 ▸ hpr.projLE hp)
      rw [hr1, h.tail_one, Complex.one_re, le_div_iff₀ hNpos, one_mul, hiN']
      linarith
    · have hng : ¬ g (i + 1) := Nat.findGreatest_is_greatest (lt_add_one i) hiN'
      have hle : ProjLE M.toStarSubalgebra p (∑ a ∈ s (i + 1), e a) :=
        (hM.projLE_total hpq.mem_left (sum_mem fun a _ => he.mem a) hp
          (he.isStarProjection_sum _)).resolve_right hng
      have := h.re_tail_le_of_projLE hM he (s (i + 1)) hr
        (((hpr.symm).projLE hr).trans hle)
      rw [hs _ hiN', Fintype.card_fin] at this
      push_cast at this
      exact this
  have hp' := hb p hp (.refl hp hpq.mem_left)
  have hq' := hb q hq hpq
  refine (Real.dist_le_of_mem_Icc hp' hq').trans ?_
  rw [← sub_div, add_sub_cancel_left, div_le_iff₀ hNpos]
  have h1 : (n : ℝ) < N := by exact_mod_cast hN
  have h2 : ε⁻¹ * ε = 1 := inv_mul_cancel₀ hε.ne'
  nlinarith

/-- The value is invariant under unitary conjugation. -/
theorem tail_conj {u : H →L[ℂ] H} (huM : u ∈ M) (hu : star u * u = 1) (hu' : u * star u = 1)
    (hxM : x ∈ M) : h.tail (u * x * star u) = h.tail x := by
  have hconjM : ∀ {z}, z ∈ M → u * z * star u ∈ M := fun {z} hz =>
    mul_mem (mul_mem huM hz) (star_mem huM)
  -- projections
  have hproj : ∀ r ∈ M, IsStarProjection r → h.tail (u * r * star u) = h.tail r := by
    intro r hrM hr
    refine (h.tail_eq_of_projEquiv hM hns hr ⟨u * r, mul_mem huM hrM, ?_, ?_⟩).symm
    · rw [star_mul, mul_assoc, ← mul_assoc (star u), hu, one_mul, hr.isSelfAdjoint.star_eq,
        hr.isIdempotentElem.eq]
    · rw [star_mul, hr.isSelfAdjoint.star_eq, mul_assoc, ← mul_assoc r, hr.isIdempotentElem.eq,
        mul_assoc]
  -- positive contractions
  have hpos : ∀ a ∈ M, 0 ≤ a → a ≤ 1 → h.tail (u * a * star u) = h.tail a := by
    intro a haM ha0 ha1
    refine eq_of_forall_dist_le fun ε hε => ?_
    obtain ⟨N, hN⟩ := exists_nat_gt (2 / ε)
    have hN0 : 0 < N := by exact_mod_cast (div_pos two_pos hε).trans hN
    obtain ⟨P, hP, hPn⟩ := exists_projections_near M haM ha0 ha1 hN0
    set b := (N : ℂ)⁻¹ • ∑ k, P k with hb
    have hbM : b ∈ M := M.toStarSubalgebra.smul_mem (sum_mem fun k _ => (hP k).1) _
    have hb' : h.tail (u * b * star u) = h.tail b := by
      rw [hb, mul_smul_comm, smul_mul_assoc, Finset.mul_sum, Finset.sum_mul,
        h.tail_smul _ (sum_mem fun k _ => hconjM (hP k).1),
        h.tail_smul _ (sum_mem fun k _ => (hP k).1), h.tail_sum _ (fun k _ => hconjM (hP k).1),
        h.tail_sum _ (fun k _ => (hP k).1)]
      exact congrArg _ (Finset.sum_congr rfl fun k _ => hproj _ (hP k).1 (hP k).2)
    have hnu : ‖u * (a - b) * star u‖ ≤ ‖a - b‖ := norm_conj_le hu _
    have h3 : h.tail (u * a * star u) - h.tail a =
        h.tail (u * (a - b) * star u) - h.tail (a - b) := by
      rw [mul_sub, sub_mul, h.tail_sub (hconjM haM) (hconjM hbM), h.tail_sub haM hbM, hb']
      ring
    rw [dist_eq_norm, h3]
    calc _ ≤ ‖h.tail (u * (a - b) * star u)‖ + ‖h.tail (a - b)‖ := norm_sub_le _ _
      _ ≤ (N : ℝ)⁻¹ + (N : ℝ)⁻¹ :=
          add_le_add (((h.norm_tail_le (hconjM (sub_mem haM hbM))).trans hnu).trans hPn)
            ((h.norm_tail_le (sub_mem haM hbM)).trans hPn)
      _ ≤ ε := by
          rw [div_lt_iff₀ hε] at hN
          rw [← two_mul, ← div_eq_mul_inv, div_le_iff₀ (by exact_mod_cast hN0)]
          linarith
  -- self-adjoint elements
  have hsa : ∀ a ∈ M, IsSelfAdjoint a → h.tail (u * a * star u) = h.tail a := by
    intro a haM hsa
    set r : ℂ := ((‖a‖ + 1 : ℝ) : ℂ) with hr
    have hr0 : (0 : ℝ) < ‖a‖ + 1 := by positivity
    have h1M : r • (1 : H →L[ℂ] H) ∈ M := M.toStarSubalgebra.smul_mem (one_mem M) r
    obtain ⟨hb0, hb1⟩ := affine_mem_Icc hsa hr
    have hbpos := hpos _ (M.toStarSubalgebra.smul_mem (add_mem haM h1M) _) hb0 hb1
    have hr' : (2 * r) ≠ 0 := mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.2 hr0.ne')
    rw [mul_smul_comm, smul_mul_assoc, h.tail_smul _ (hconjM (add_mem haM h1M)),
      h.tail_smul _ (add_mem haM h1M), mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one,
      hu', h.tail_add (hconjM haM) h1M, h.tail_add haM h1M] at hbpos
    exact add_right_cancel (mul_left_cancel₀ (inv_ne_zero hr') hbpos)
  -- the general case
  obtain ⟨a, b, haM, hbM, ha, hb, rfl⟩ := exists_selfAdjoint_parts hxM
  have hbI := M.toStarSubalgebra.smul_mem hbM Complex.I
  rw [mul_add, add_mul, mul_smul_comm, smul_mul_assoc,
    h.tail_add (hconjM haM) (M.toStarSubalgebra.smul_mem (hconjM hbM) _),
    h.tail_smul _ (hconjM hbM), h.tail_add haM hbI, h.tail_smul _ hbM, hsa a haM ha, hsa b hbM hb]

/-- **The value is tracial.** -/
theorem tail_mul_comm (hxM : x ∈ M) (hyM : y ∈ M) : h.tail (x * y) = h.tail (y * x) := by
  have hu : ∀ u ∈ M, star u * u = 1 → u * star u = 1 → h.tail (u * y) = h.tail (y * u) :=
    fun u huM u1 u2 => by
      have := h.tail_conj hM hns huM u1 u2 (mul_mem hyM huM)
      rwa [← mul_assoc u, mul_assoc _ u, u2, mul_one] at this
  have hsa : ∀ a ∈ M, IsSelfAdjoint a → ‖a‖ ≤ 1 → h.tail (a * y) = h.tail (y * a) := by
    intro a haM hsa ha1
    obtain ⟨u, u1, u2, hua, huc⟩ := exists_unitary_mean hsa ha1
    have huM : u ∈ M := (mem_iff_forall_commutant M).2 fun z hz =>
      ((huc z ((mem_iff_forall_commutant M).1 haM z hz).symm).eq).symm
    have h1 := hu u huM u1 u2
    have h2 := hu (star u) (star_mem huM) (by rw [star_star]; exact u2)
      (by rw [star_star]; exact u1)
    have huy := mul_mem huM hyM
    have huy' := mul_mem (star_mem huM) hyM
    have hyu := mul_mem hyM huM
    have hyu' := mul_mem hyM (star_mem huM)
    rw [hua, smul_mul_assoc, mul_smul_comm, add_mul, mul_add, h.tail_smul _ (add_mem huy huy'),
      h.tail_smul _ (add_mem hyu hyu'), h.tail_add huy huy', h.tail_add hyu hyu', h1, h2]
  have hall : ∀ a ∈ M, IsSelfAdjoint a → h.tail (a * y) = h.tail (y * a) := by
    intro a haM ha
    set c : ℂ := ((‖a‖ + 1 : ℝ) : ℂ)
    have hc : c ≠ 0 := Complex.ofReal_ne_zero.2 (by positivity)
    have h1 := hsa (c⁻¹ • a) (M.toStarSubalgebra.smul_mem haM _) (by
      rw [IsSelfAdjoint, star_smul, ha.star_eq, star_inv₀, Complex.star_def,
        Complex.conj_ofReal]) (by
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity),
        inv_mul_le_one₀ (by positivity)]
      linarith)
    rw [smul_mul_assoc, mul_smul_comm, h.tail_smul _ (mul_mem haM hyM),
      h.tail_smul _ (mul_mem hyM haM)] at h1
    exact mul_left_cancel₀ (inv_ne_zero hc) h1
  obtain ⟨a, b, haM, hbM, ha, hb, rfl⟩ := exists_selfAdjoint_parts hxM
  have h1 := mul_mem haM hyM
  have h2 := mul_mem hbM hyM
  have h3 := mul_mem hyM haM
  have h4 := mul_mem hyM hbM
  rw [add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
    h.tail_add h1 (M.toStarSubalgebra.smul_mem h2 _), h.tail_smul _ h2,
    h.tail_add h3 (M.toStarSubalgebra.smul_mem h4 _), h.tail_smul _ h4, hall a haM ha,
    hall b hbM hb]

/-- Subequivalence is monotone for the value. -/
theorem re_tail_le (hp : IsStarProjection p) (hq : IsStarProjection q) (hqM : q ∈ M)
    (hle : ProjLE M.toStarSubalgebra p q) : (h.tail p).re ≤ (h.tail q).re := by
  obtain ⟨r, hr, hr1, hr2⟩ := hle.exists_projEquiv hp
  rw [h.tail_eq_of_projEquiv hM hns hp hr1]
  exact h.re_tail_mono hr1.mem_right hqM hr hq hr2

/-- **The value is continuous at zero along decreasing sequences of projections.** -/
theorem tendsto_tail_zero (Q : ℕ → H →L[ℂ] H) (hQM : ∀ n, Q n ∈ M)
    (hQ : ∀ n, IsStarProjection (Q n)) (hdec : ∀ n, Q n * Q (n + 1) = Q (n + 1))
    (hlim : ∀ ξ, Tendsto (fun n => Q n ξ) atTop (𝓝 0)) :
    Tendsto (fun n => (h.tail (Q n)).re) atTop (𝓝 0) := by
  classical
  set t : ℕ → ℝ := fun n => (h.tail (Q n)).re
  have ht : Antitone t := antitone_nat_of_succ_le fun n =>
    h.re_tail_mono (hQM (n + 1)) (hQM n) (hQ (n + 1)) (hQ n) (hdec n)
  have ht0 : ∀ n, 0 ≤ t n := fun n => h.re_tail_nonneg (hQM n) (hQ n)
  have hbdd : BddBelow (Set.range t) := ⟨0, by rintro _ ⟨n, rfl⟩; exact ht0 n⟩
  have hL := tendsto_atTop_ciInf ht hbdd
  suffices hL0 : ⨅ n, t n = 0 by rwa [hL0] at hL
  set L := ⨅ n, t n with hLdef
  refine le_antisymm ?_ (le_ciInf ht0)
  by_contra hpos
  push Not at hpos
  obtain ⟨n₁, hn₁⟩ := exists_nat_gt L⁻¹
  obtain ⟨N, hN, e, he⟩ := h.exists_large_partition hM hns n₁
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (Nat.zero_le n₁).trans_lt hN
  have hNL : (N : ℝ)⁻¹ < L := by
    rw [inv_lt_comm₀ hNpos hpos]
    exact hn₁.trans (by exact_mod_cast hN)
  let a₀ : Fin N := ⟨0, (Nat.zero_le n₁).trans_lt hN⟩
  set d := e a₀ with hd
  have hdp : IsStarProjection d := he.isStarProjection a₀
  have hdM : d ∈ M := he.mem a₀
  have htd : (h.tail d).re = (N : ℝ)⁻¹ := by
    have := h.tail_sum_partition hM he {a₀}
    rw [Finset.sum_singleton, Finset.card_singleton, Fintype.card_fin, Nat.cast_one,
      one_div] at this
    rw [this, ← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.ofReal_re]
  obtain ⟨n₀, hn₀⟩ := exists_lt_of_ciInf_lt (show L < L + (N : ℝ)⁻¹ by
    have : (0 : ℝ) < (N : ℝ)⁻¹ := inv_pos.2 hNpos
    linarith)
  -- the blocks
  set b : ℕ → H →L[ℂ] H := fun j => Q (n₀ + j) - Q (n₀ + j + 1) with hb
  have hdec' : ∀ n, Q (n + 1) * Q n = Q (n + 1) := fun n => by
    simpa [(hQ n).isSelfAdjoint.star_eq, (hQ (n + 1)).isSelfAdjoint.star_eq]
      using congrArg star (hdec n)
  have hmono : ∀ i j, i ≤ j → Q i * Q j = Q j := fun i j hij => by
    induction j, hij using Nat.le_induction with
    | base => exact (hQ i).isIdempotentElem.eq
    | succ k _ ih => rw [← hdec k, ← mul_assoc, ih]
  have hmono' : ∀ i j, i ≤ j → Q j * Q i = Q j := fun i j hij => by
    simpa [(hQ i).isSelfAdjoint.star_eq, (hQ j).isSelfAdjoint.star_eq]
      using congrArg star (hmono i j hij)
  have hbp : ∀ j, IsStarProjection (b j) := fun j => by
    refine ⟨?_, (hQ _).isSelfAdjoint.sub (hQ _).isSelfAdjoint⟩
    rw [IsIdempotentElem, hb, mul_sub, sub_mul, sub_mul, (hQ _).isIdempotentElem.eq, hdec,
      hdec', (hQ _).isIdempotentElem.eq, sub_self, sub_zero]
  have hbM : ∀ j, b j ∈ M := fun j => sub_mem (hQM _) (hQM _)
  have hbb : ∀ i j, i ≠ j → b i * b j = 0 := by
    have hlt : ∀ i j, i < j → b i * b j = 0 := fun i j hij => by
      rw [hb, mul_sub, sub_mul, sub_mul, hmono (n₀ + i) (n₀ + j) (by omega),
        hmono (n₀ + i + 1) (n₀ + j) (by omega), hmono (n₀ + i) (n₀ + j + 1) (by omega),
        hmono (n₀ + i + 1) (n₀ + j + 1) (by omega), sub_self, sub_self, sub_self]
    intro i j hij
    rcases hij.lt_or_gt with h' | h'
    · exact hlt i j h'
    · simpa [(hbp i).isSelfAdjoint.star_eq, (hbp j).isSelfAdjoint.star_eq]
        using congrArg star (hlt j i h')
  -- placing the blocks under `d`
  have hstep : ∀ j D, D ∈ M → IsStarProjection D → d * D = D →
      (h.tail D).re = (N : ℝ)⁻¹ - (t n₀ - t (n₀ + j)) →
      ∃ v ∈ M, star v * v = b j ∧ D * v = v := by
    intro j D hDM hD _ hDt
    rcases hM.projLE_total (hbM j) hDM (hbp j) hD with h' | h'
    · exact h'
    · exfalso
      have h1 := h.re_tail_le hM hns hD (hbp j) (hbM j) h'
      rw [hb, h.tail_sub (hQM _) (hQM _), Complex.sub_re, hDt] at h1
      have h2 : L ≤ t (n₀ + j + 1) := ciInf_le hbdd _
      change (N : ℝ)⁻¹ - (t n₀ - t (n₀ + j)) ≤ t (n₀ + j) - t (n₀ + j + 1) at h1
      linarith
  let next : ℕ → (H →L[ℂ] H) → (H →L[ℂ] H) := fun j D =>
    if hv : ∃ v ∈ M, star v * v = b j ∧ D * v = v then Classical.choose hv else 0
  let D : ℕ → H →L[ℂ] H := fun n => Nat.rec d (fun j Dj => Dj - next j Dj * star (next j Dj)) n
  let v : ℕ → H →L[ℂ] H := fun j => next j (D j)
  have hDs : ∀ j, D (j + 1) = D j - v j * star (v j) := fun _ => rfl
  have hv_of : ∀ j, (∃ v ∈ M, star v * v = b j ∧ D j * v = v) →
      v j ∈ M ∧ star (v j) * v j = b j ∧ D j * v j = v j := fun j hv => by
    simp only [v, next, dif_pos hv]
    exact Classical.choose_spec hv
  have inv : ∀ j, D j ∈ M ∧ IsStarProjection (D j) ∧ d * D j = D j ∧
      (h.tail (D j)).re = (N : ℝ)⁻¹ - (t n₀ - t (n₀ + j)) := by
    intro j
    induction j with
    | zero => exact ⟨hdM, hdp, hdp.isIdempotentElem.eq, by simp [D, htd]⟩
    | succ j ih =>
      obtain ⟨hDM, hDp, hdD, hDt⟩ := ih
      obtain ⟨hvM, hv1, hv2⟩ := hv_of j (hstep j _ hDM hDp hdD hDt)
      have hr := isStarProjection_mul_star (hbp j) hv1
      have hrM : v j * star (v j) ∈ M := mul_mem hvM (star_mem hvM)
      have hDr : D j * (v j * star (v j)) = v j * star (v j) := by rw [← mul_assoc, hv2]
      have hrD : v j * star (v j) * D j = v j * star (v j) := by
        simpa [hr.isSelfAdjoint.star_eq, hDp.isSelfAdjoint.star_eq] using congrArg star hDr
      refine ⟨by rw [hDs]; exact sub_mem hDM hrM, ?_, ?_, ?_⟩
      · rw [hDs]
        refine ⟨?_, hDp.isSelfAdjoint.sub hr.isSelfAdjoint⟩
        rw [IsIdempotentElem, mul_sub, sub_mul, sub_mul, hDp.isIdempotentElem.eq, hrD, hDr,
          hr.isIdempotentElem.eq, sub_self, sub_zero]
      · rw [hDs, mul_sub, hdD, ← hDr, ← mul_assoc d, hdD]
      · rw [hDs, h.tail_sub hDM hrM,
          ← h.tail_eq_of_projEquiv hM hns (hbp j) ⟨v j, hvM, hv1, rfl⟩, hb,
          h.tail_sub (hQM _) (hQM _), Complex.sub_re, Complex.sub_re, hDt, ← add_assoc]
        show _ - (t (n₀ + j) - t (n₀ + j + 1)) = _
        ring
  have hv : ∀ j, v j ∈ M ∧ star (v j) * v j = b j ∧ D j * v j = v j := fun j =>
    hv_of j (hstep j _ (inv j).1 (inv j).2.1 (inv j).2.2.1 (inv j).2.2.2)
  have hpi : ∀ j, v j * star (v j) * v j = v j := fun j =>
    mul_star_mul_of_isStarProjection ((hv j).2.1.symm ▸ hbp j)
  have hDle : ∀ i j, i ≤ j → D i * D j = D j := fun i j hij => by
    induction j, hij using Nat.le_induction with
    | base => exact (inv i).2.1.isIdempotentElem.eq
    | succ k _ ih =>
      have h1 : D k * D (k + 1) = D (k + 1) := by
        rw [hDs, mul_sub, (inv k).2.1.isIdempotentElem.eq, ← mul_assoc, (hv k).2.2]
      rw [← h1, ← mul_assoc, ih]
  have hout : ∀ i j, i ≠ j → star (v i) * v j = 0 := by
    have hlt : ∀ i j, i < j → star (v i) * v j = 0 := fun i j hij => by
      have h1 : D (i + 1) * v j = v j := by
        rw [← (hv j).2.2, ← mul_assoc, hDle (i + 1) j hij]
      have h2 : star (v i) * D (i + 1) = 0 := by
        have hs : star (v i) * D i = star (v i) := by
          simpa [(inv i).2.1.isSelfAdjoint.star_eq] using congrArg star (hv i).2.2
        have hpi' : star (v i) * (v i * star (v i)) = star (v i) := by
          simpa [mul_assoc] using congrArg star (hpi i)
        rw [hDs, mul_sub, hs, hpi', sub_self]
      rw [← h1, ← mul_assoc, h2, zero_mul]
    intro i j hij
    rcases hij.lt_or_gt with h' | h'
    · exact hlt i j h'
    · simpa using congrArg star (hlt j i h')
  have hvb : ∀ j, v j * b j = v j := fun j => mul_eq_of_star_mul_self (hbp j) (hv j).2.1
  obtain ⟨S, hSM, hS, hSinv⟩ := exists_orthogonal_sum M v (fun j => (hv j).1) hpi
    (fun i j hij => by
      rw [← hvb i, ← hvb j, star_mul, (hbp j).isSelfAdjoint.star_eq, mul_assoc,
        ← mul_assoc (b i), hbb i j hij, zero_mul, mul_zero])
    hout
  have hSS : star S * S = Q n₀ := ContinuousLinearMap.ext fun w => by
    have h1 := ((hS w).mapL (star S)).tendsto_sum_nat
    simp only [hSinv] at h1
    have h2 : ∀ k, ∑ j ∈ Finset.range k, star (v j) (v j w) = Q n₀ w - Q (n₀ + k) w := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, ih, ← mul_apply_eq_comp, (hv k).2.1, hb, sub_apply, ← add_assoc]
        abel
    simp only [h2] at h1
    rw [mul_apply_eq_comp]
    refine tendsto_nhds_unique h1 ?_
    simpa using (tendsto_const_nhds (x := Q n₀ w)).sub
      ((hlim w).comp (tendsto_atTop_mono (fun k => Nat.le_add_left k n₀) tendsto_id))
  have hdS : d * S = S := ContinuousLinearMap.ext fun w => by
    refine ((hS w).mapL d).unique ?_
    convert hS w using 2 with j
    rw [← mul_apply_eq_comp, ← (hv j).2.2, ← mul_assoc, (inv j).2.2.1]
  have h1 := h.re_tail_le hM hns (hQ n₀) hdp hdM ⟨S, hSM, hSS, hdS⟩
  rw [htd] at h1
  have h2 : L ≤ t n₀ := ciInf_le hbdd _
  have h3 : t n₀ ≤ (N : ℝ)⁻¹ := h1
  linarith

end Tracial

end TailHoms

end VonNeumannAlgebra
