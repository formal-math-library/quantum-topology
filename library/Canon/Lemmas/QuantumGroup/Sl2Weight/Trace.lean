import Canon.Lemmas.QuantumGroup.Sl2Weight.Casimir
import Mathlib.LinearAlgebra.Trace

/-!
# Weight representations of quantum `sl₂` by matrices: traces on weight spaces

Let `E`, `F` be a weight representation of quantum `sl₂` by matrices
(`QuantumGroup.Sl2Weight.IsRep`) and `M` a matrix that commutes with `E`, `F` and `K`.  Then `M`
preserves the weight spaces and the spaces of highest weight vectors, and its traces on these
spaces are related as the dimensions are in the classical theory of characters.

## Main results

* `QuantumGroup.Sl2Weight.trace_restrict_weightSpace`: the trace on the vectors of weight `μ`
  is the sum of the diagonal entries at the indices of weight `μ`.
* `QuantumGroup.Sl2Weight.sum_diag_sub_sum_diag`: the trace on the vectors of weight `l ≥ 0`
  minus the trace on the vectors of weight `l + 2` is the trace on the highest weight vectors of
  weight `l`.
* `QuantumGroup.Sl2Weight.sum_diag_neg`: the traces on the vectors of weight `l` and `-l` agree.
* `QuantumGroup.Sl2Weight.sum_diag_mul_zpow`: the character formula for the graded trace.
-/

namespace QuantumGroup.Sl2Weight

variable {𝕜 : Type*} [Field 𝕜] {I : Type*} [Fintype I] [DecidableEq I]
variable {v : 𝕜ˣ} {d : 𝕜} {wt : I → ℤ} {E F : Matrix I I 𝕜}

/-! ### The trace on a weight space -/

/-- The restriction to the indices of weight `μ`, as a linear equivalence from the vectors of
weight `μ` to the functions on these indices. -/
def weightSpaceEquiv (𝕜 : Type*) [Field 𝕜] (wt : I → ℤ) (μ : ℤ) :
    weightSpace 𝕜 wt μ ≃ₗ[𝕜] ({a // wt a = μ} → 𝕜) where
  toFun x a := x.1 a.1
  invFun y := ⟨fun a => if ha : wt a = μ then y ⟨a, ha⟩ else 0, fun a ha => dif_neg ha⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv x := by
    ext a
    by_cases ha : wt a = μ
    · simp [ha]
    · simp [ha, x.2 a ha]
  right_inv y := by
    ext a
    simp [a.2]

/-- The trace of a matrix on the vectors of weight `μ`, when it preserves them, is the sum of
its diagonal entries at the indices of weight `μ`. -/
theorem trace_restrict_weightSpace {M : Matrix I I 𝕜} {μ : ℤ}
    (hM : ∀ x ∈ weightSpace 𝕜 wt μ, M.mulVecLin x ∈ weightSpace 𝕜 wt μ) :
    LinearMap.trace 𝕜 _ (M.mulVecLin.restrict hM) =
      ∑ a ∈ Finset.univ.filter (fun a => wt a = μ), M a a := by
  have hconj : (weightSpaceEquiv 𝕜 wt μ).conj (M.mulVecLin.restrict hM) =
      Matrix.toLin' (M.submatrix Subtype.val Subtype.val) := by
    refine LinearMap.ext fun y => ?_
    obtain ⟨x, rfl⟩ := (weightSpaceEquiv 𝕜 wt μ).surjective y
    rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply]
    funext a
    have h1 : ∑ b, M a.1 b * x.1 b =
        ∑ b ∈ Finset.univ.filter (fun b => wt b = μ), M a.1 b * x.1 b := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun b _ => ?_
      split_ifs with hb
      · rfl
      · rw [x.2 b hb, mul_zero]
    have h2 : ∑ b ∈ Finset.univ.filter (fun b => wt b = μ), M a.1 b * x.1 b =
        ∑ b : {b // wt b = μ}, M a.1 b.1 * x.1 b.1 :=
      Finset.sum_subtype _ (by simp) _
    exact h1.trans h2
  rw [← LinearMap.trace_conj' _ (weightSpaceEquiv 𝕜 wt μ), hconj, Matrix.trace_toLin'_eq,
    Matrix.trace]
  have h3 : ∑ b ∈ Finset.univ.filter (fun b => wt b = μ), M b b =
      ∑ b : {b // wt b = μ}, M b.1 b.1 :=
    Finset.sum_subtype _ (by simp) _
  exact h3.symm

/-- Two endomorphisms that are intertwined by a linear equivalence have the same trace. -/
theorem trace_eq_of_intertwine {U V : Type*} [AddCommGroup U] [Module 𝕜 U] [AddCommGroup V]
    [Module 𝕜 V] (e : U ≃ₗ[𝕜] V) (f : U →ₗ[𝕜] U) (g : V →ₗ[𝕜] V)
    (hfg : ∀ u, e (f u) = g (e u)) : LinearMap.trace 𝕜 V g = LinearMap.trace 𝕜 U f := by
  rw [← LinearMap.trace_conj' f e]
  congr 1
  refine LinearMap.ext fun y => ?_
  rw [LinearEquiv.conj_apply_apply, hfg, LinearEquiv.apply_symm_apply]

/-! ### The trace on the highest weight vectors -/

/-- (M2b) The trace on a weight space minus the trace on the next weight space is the trace on
the highest weight vectors. -/
theorem sum_diag_sub_sum_diag (h : IsRep v d wt E F) {M : Matrix I I 𝕜} (_hME : Commute M E)
    (hMF : Commute M F) (hMK : Commute M (kMat v wt)) (l : ℕ)
    (hinv : ∀ x ∈ hwSpace wt E l, M.mulVecLin x ∈ hwSpace wt E l) :
    (∑ a ∈ Finset.univ.filter (fun a => wt a = l), M a a) -
        ∑ a ∈ Finset.univ.filter (fun a => wt a = (l : ℤ) + 2), M a a =
      LinearMap.trace 𝕜 _ (M.mulVecLin.restrict hinv) := by
  have hW : ∀ μ : ℤ, ∀ x ∈ weightSpace 𝕜 wt μ, M.mulVecLin x ∈ weightSpace 𝕜 wt μ :=
    fun μ x hx => mulVec_mem_weightSpace_of_commute h.generic hMK hx
  obtain ⟨hdisj, hsup⟩ := isCompl_hwSpace_map_F h (μ := l) (by omega)
  rw [← trace_restrict_weightSpace (hW l), ← trace_restrict_weightSpace (hW (l + 2)),
    sub_eq_iff_eq_add, ← LinearMap.trace_prodMap']
  -- the linear map `(x, y) ↦ x + F y` onto the vectors of weight `l`
  have hmem : ∀ p : hwSpace wt E l × weightSpace 𝕜 wt (l + 2),
      ((Submodule.subtype _).coprod (F.mulVecLin ∘ₗ Submodule.subtype _)) p ∈
        weightSpace 𝕜 wt l := by
    intro p
    rw [← hsup]
    exact Submodule.add_mem_sup p.1.2 (Submodule.mem_map_of_mem p.2.2)
  have hinj : Function.Injective (LinearMap.codRestrict (weightSpace 𝕜 wt l) _ hmem) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_codRestrict, LinearMap.ker_eq_bot,
      injective_iff_map_eq_zero]
    intro p hp
    change (p.1 : I → 𝕜) + F.mulVec (p.2 : I → 𝕜) = 0 at hp
    have hx : (p.1 : I → 𝕜) ∈
        hwSpace wt E l ⊓ (weightSpace 𝕜 wt (l + 2)).map F.mulVecLin := by
      refine ⟨p.1.2, ?_⟩
      rw [eq_neg_of_add_eq_zero_left hp]
      exact neg_mem (Submodule.mem_map_of_mem p.2.2)
    rw [hdisj, Submodule.mem_bot] at hx
    rw [hx, zero_add] at hp
    have hy : (p.2 : I → 𝕜) = 0 :=
      eq_zero_of_mulVec_F_eq_zero h (μ := l + 2) (by omega) p.2.2 hp
    exact Prod.ext (Subtype.ext hx) (Subtype.ext hy)
  have hsurj : Function.Surjective (LinearMap.codRestrict (weightSpace 𝕜 wt l) _ hmem) := by
    rintro ⟨w, hw⟩
    rw [← hsup] at hw
    obtain ⟨x, hx, z, hz, rfl⟩ := Submodule.mem_sup.mp hw
    obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.mp hz
    exact ⟨(⟨x, hx⟩, ⟨y, hy⟩), Subtype.ext rfl⟩
  refine trace_eq_of_intertwine (LinearEquiv.ofBijective _ ⟨hinj, hsurj⟩) _ _ fun p => ?_
  refine Subtype.ext ?_
  change M.mulVec p.1.1 + F.mulVec (M.mulVec p.2.1) = M.mulVec (p.1.1 + F.mulVec p.2.1)
  rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hMF.eq]

/-! ### The symmetry of the traces under the change of sign of the weight -/

/-- A matrix that commutes with `K` commutes with the operator `K` of the opposite weights. -/
theorem IsRep.commute_kMat_neg (h : IsRep v d wt E F) {M : Matrix I I 𝕜}
    (hMK : Commute M (kMat v wt)) : Commute M (kMat v fun a => -wt a) := by
  rw [kMat_neg]
  calc M * kMat v⁻¹ wt = kMat v⁻¹ wt * kMat v wt * M * kMat v⁻¹ wt := by
        rw [h.rel.Kinv_mul_K, one_mul]
    _ = kMat v⁻¹ wt * (M * kMat v wt) * kMat v⁻¹ wt := by
        rw [hMK.eq, mul_assoc (kMat v⁻¹ wt)]
    _ = kMat v⁻¹ wt * M * (kMat v wt * kMat v⁻¹ wt) := by
        simp only [mul_assoc]
    _ = kMat v⁻¹ wt * M := by
        rw [h.rel.K_mul_Kinv, mul_one]

/-- The trace on the vectors of weight `-l`, for `l ≥ 0`, minus the trace on the vectors of
weight `-l - 2` is the trace on the highest weight vectors of weight `l`: the power `F ^ l` maps
them isomorphically onto the vectors of weight `-l` killed by `F`. -/
theorem sum_diag_neg_sub_sum_diag_neg (h : IsRep v d wt E F) {M : Matrix I I 𝕜}
    (hME : Commute M E) (hMF : Commute M F) (hMK : Commute M (kMat v wt)) (l : ℕ)
    (hinv : ∀ x ∈ hwSpace wt E l, M.mulVecLin x ∈ hwSpace wt E l) :
    (∑ a ∈ Finset.univ.filter (fun a => wt a = -(l : ℤ)), M a a) -
        ∑ a ∈ Finset.univ.filter (fun a => wt a = -(l : ℤ) - 2), M a a =
      LinearMap.trace 𝕜 _ (M.mulVecLin.restrict hinv) := by
  have h' := h.swap
  have hMK' := h.commute_kMat_neg hMK
  have hinv' := mulVec_mem_hwSpace h' hMF hMK' l
  have key := sum_diag_sub_sum_diag h' hMF hME hMK' l hinv'
  have e1 : Finset.univ.filter (fun a => -wt a = (l : ℤ)) =
      Finset.univ.filter (fun a => wt a = -(l : ℤ)) :=
    Finset.filter_congr fun a _ => neg_eq_iff_eq_neg
  have e2 : Finset.univ.filter (fun a => -wt a = (l : ℤ) + 2) =
      Finset.univ.filter (fun a => wt a = -(l : ℤ) - 2) :=
    Finset.filter_congr fun a _ => by constructor <;> intro h0 <;> omega
  rw [e1, e2] at key
  rw [key]
  have hc : qFactorial v l ^ 2 ≠ 0 := pow_ne_zero 2 (h.qFactorial_ne_zero l)
  have hF : ∀ x ∈ hwSpace wt E l, (F ^ l).mulVecLin x ∈ hwSpace (fun a => -wt a) F l := by
    intro x hx
    refine Submodule.mem_inf.mpr ⟨?_, ?_⟩
    · have h1 := mulVec_F_pow_mem h l hx.1
      have e3 : (l : ℤ) - 2 * l = -(l : ℤ) := by ring
      rw [e3, ← weightSpace_neg, neg_neg] at h1
      exact h1
    · rw [LinearMap.mem_ker]
      change F.mulVec ((F ^ l).mulVec x) = 0
      rw [Matrix.mulVec_mulVec, ← pow_succ']
      exact (mulVec_E_pow_mul_F_pow h hx).2
  have hE : ∀ y ∈ hwSpace (fun a => -wt a) F l, (E ^ l).mulVecLin y ∈ hwSpace wt E l := by
    intro y hy
    refine Submodule.mem_inf.mpr ⟨?_, ?_⟩
    · have hy1 : y ∈ weightSpace 𝕜 wt (-(l : ℤ)) := by
        rw [← weightSpace_neg, neg_neg]
        exact hy.1
      have h1 := mulVec_E_pow_mem h l hy1
      have e3 : -(l : ℤ) + 2 * l = l := by ring
      rw [e3] at h1
      exact h1
    · rw [LinearMap.mem_ker]
      change E.mulVec ((E ^ l).mulVec y) = 0
      rw [Matrix.mulVec_mulVec, ← pow_succ']
      exact (mulVec_E_pow_mul_F_pow h' hy).2
  refine trace_eq_of_intertwine
    (LinearEquiv.ofLinearMap ((F ^ l).mulVecLin.restrict hF)
      ((qFactorial v l ^ 2)⁻¹ • (E ^ l).mulVecLin.restrict hE) ?_ ?_) _ _ fun x => ?_
  · refine LinearMap.ext fun y => Subtype.ext ?_
    change (F ^ l).mulVec ((qFactorial v l ^ 2)⁻¹ • (E ^ l).mulVec y.1) = y.1
    rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, (mulVec_E_pow_mul_F_pow h' y.2).1,
      smul_smul, inv_mul_cancel₀ hc, one_smul]
  · refine LinearMap.ext fun x => Subtype.ext ?_
    change (qFactorial v l ^ 2)⁻¹ • (E ^ l).mulVec ((F ^ l).mulVec x.1) = x.1
    rw [Matrix.mulVec_mulVec, (mulVec_E_pow_mul_F_pow h x.2).1, smul_smul, inv_mul_cancel₀ hc,
      one_smul]
  · refine Subtype.ext ?_
    change (F ^ l).mulVec (M.mulVec x.1) = M.mulVec ((F ^ l).mulVec x.1)
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, (hMF.pow_right l).eq]

/-- The traces on the vectors of weight `l` and of weight `-l` agree. -/
theorem sum_diag_neg (h : IsRep v d wt E F) {M : Matrix I I 𝕜} (hME : Commute M E)
    (hMF : Commute M F) (hMK : Commute M (kMat v wt)) (l : ℕ) :
    ∑ a ∈ Finset.univ.filter (fun a => wt a = -(l : ℤ)), M a a =
      ∑ a ∈ Finset.univ.filter (fun a => wt a = l), M a a := by
  -- the difference of the two sides has period two in `l` and vanishes for large `l`
  obtain ⟨c, hc⟩ : ∃ c : ℕ → 𝕜, c = fun l : ℕ =>
      (∑ a ∈ Finset.univ.filter (fun a => wt a = -(l : ℤ)), M a a) -
        ∑ a ∈ Finset.univ.filter (fun a => wt a = l), M a a := ⟨_, rfl⟩
  have hstep : ∀ l : ℕ, c l = c (l + 2) := by
    intro l
    have h1 := sum_diag_sub_sum_diag h hME hMF hMK l (mulVec_mem_hwSpace h hME hMK l)
    have h2 := sum_diag_neg_sub_sum_diag_neg h hME hMF hMK l (mulVec_mem_hwSpace h hME hMK l)
    have e1 : -((l + 2 : ℕ) : ℤ) = -(l : ℤ) - 2 := by
      push_cast
      ring
    have e2 : ((l + 2 : ℕ) : ℤ) = (l : ℤ) + 2 := by
      push_cast
      ring
    rw [hc]
    simp only [e1]
    simp only [e2]
    linear_combination h2 - h1
  have hper : ∀ j : ℕ, c l = c (l + 2 * j) := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih => rw [ih, hstep (l + 2 * j)]; rfl
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ a, (wt a).natAbs ≤ N :=
    ⟨Finset.univ.sup fun a => (wt a).natAbs,
      fun a => Finset.le_sup (f := fun a => (wt a).natAbs) (Finset.mem_univ a)⟩
  have hbig : c (l + 2 * (N + 1)) = 0 := by
    rw [hc]
    have h1 : ∀ μ : ℤ, (N : ℤ) < μ ∨ μ < -(N : ℤ) →
        ∑ a ∈ Finset.univ.filter (fun a => wt a = μ), M a a = 0 := by
      intro μ hμ
      refine Finset.sum_eq_zero fun a ha => absurd (Finset.mem_filter.mp ha).2 ?_
      have h2 := hN a
      omega
    change (∑ a ∈ Finset.univ.filter (fun a => wt a = -((l + 2 * (N + 1) : ℕ) : ℤ)), M a a) -
        ∑ a ∈ Finset.univ.filter (fun a => wt a = ((l + 2 * (N + 1) : ℕ) : ℤ)), M a a = 0
    rw [h1 _ (Or.inr (by push_cast; omega)), h1 _ (Or.inl (by push_cast; omega)), sub_zero]
  have h0 : c l = 0 := (hper (N + 1)).trans hbig
  rw [hc] at h0
  exact sub_eq_zero.mp h0

/-! ### The character formula -/

/-- Summation by parts with step two. -/
theorem sum_range_sub_add_two_mul {R : Type*} [CommRing R] (t s : ℕ → R) (N : ℕ) :
    ∑ l ∈ Finset.range N, (t l - t (l + 2)) * s l =
      t 0 * s 0 + t 1 * s 1 + ∑ l ∈ Finset.range N, t (l + 2) * (s (l + 2) - s l) -
        t N * s N - t (N + 1) * s (N + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
    ring

/-- The sum `z ^ (l + 2) + z ^ l + ⋯ + z ^ (-(l + 2))` is the sum `z ^ l + ⋯ + z ^ (-l)` with
the two extreme terms added. -/
theorem sum_range_zpow_add_two (z : 𝕜ˣ) (l : ℕ) :
    ∑ i ∈ Finset.range (l + 2 + 1), ((z ^ (((l + 2 : ℕ) : ℤ) - 2 * i) : 𝕜ˣ) : 𝕜) =
      (∑ i ∈ Finset.range (l + 1), ((z ^ ((l : ℤ) - 2 * i) : 𝕜ˣ) : 𝕜)) +
        (((z ^ ((l + 2 : ℕ) : ℤ) : 𝕜ˣ) : 𝕜) + ((z ^ (-((l + 2 : ℕ) : ℤ)) : 𝕜ˣ) : 𝕜)) := by
  have e1 : ∀ i : ℕ, ((l + 2 : ℕ) : ℤ) - 2 * ((i + 1 : ℕ) : ℤ) = (l : ℤ) - 2 * i := fun i => by
    push_cast
    ring
  have e2 : (l : ℤ) - 2 * ((l + 1 : ℕ) : ℤ) = -((l + 2 : ℕ) : ℤ) := by
    push_cast
    ring
  have e3 : ((l + 2 : ℕ) : ℤ) - 2 * ((0 : ℕ) : ℤ) = ((l + 2 : ℕ) : ℤ) := by simp
  rw [Finset.sum_range_succ']
  simp only [e1, e3]
  rw [Finset.sum_range_succ, e2]
  ring

/-- (M2b) The character formula: the graded trace of an operator that commutes with `E`, `F`,
`K` is the sum over the weights `l ≥ 0` of its trace on the highest weight vectors of weight
`l` times `z ^ l + z ^ (l - 2) + ⋯ + z ^ (-l)`. -/
theorem sum_diag_mul_zpow (h : IsRep v d wt E F) {M : Matrix I I 𝕜} (hME : Commute M E)
    (hMF : Commute M F) (hMK : Commute M (kMat v wt)) (z : 𝕜ˣ) (L : ℕ) (hL : ∀ a, wt a ≤ L)
    (hinv : ∀ l : ℕ, ∀ x ∈ hwSpace wt E l, M.mulVecLin x ∈ hwSpace wt E l) :
    ∑ a, M a a * ((z ^ wt a : 𝕜ˣ) : 𝕜) =
      ∑ l ∈ Finset.range (L + 1), LinearMap.trace 𝕜 _ (M.mulVecLin.restrict (hinv l)) *
        ∑ i ∈ Finset.range (l + 1), ((z ^ ((l : ℤ) - 2 * i) : 𝕜ˣ) : 𝕜) := by
  -- `t l` is the trace on the vectors of weight `l`, `w m = z ^ m + z ^ (-m)`, and `s l` is
  -- the sum `z ^ l + z ^ (l - 2) + ⋯ + z ^ (-l)`
  obtain ⟨τ, hτ⟩ : ∃ τ : ℤ → 𝕜,
      τ = fun μ => ∑ a ∈ Finset.univ.filter (fun a => wt a = μ), M a a := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t : ℕ → 𝕜, t = fun l : ℕ => τ l := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w : ℕ → 𝕜, w = fun m : ℕ =>
      ((z ^ (m : ℤ) : 𝕜ˣ) : 𝕜) + ((z ^ (-(m : ℤ)) : 𝕜ˣ) : 𝕜) := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s : ℕ → 𝕜, s = fun l : ℕ =>
      ∑ i ∈ Finset.range (l + 1), ((z ^ ((l : ℤ) - 2 * i) : 𝕜ˣ) : 𝕜) := ⟨_, rfl⟩
  have h1 : ∀ l : ℕ, LinearMap.trace 𝕜 _ (M.mulVecLin.restrict (hinv l)) = t l - t (l + 2) := by
    intro l
    rw [← sum_diag_sub_sum_diag h hME hMF hMK l (hinv l), ht, hτ]
    have e : ((l + 2 : ℕ) : ℤ) = (l : ℤ) + 2 := by
      push_cast
      ring
    simp only [e]
  have h2 : ∀ l : ℕ, τ (-(l : ℤ)) = t l := by
    intro l
    rw [ht, hτ]
    exact sum_diag_neg h hME hMF hMK l
  have h3 : ∀ l : ℕ, L < l → t l = 0 := by
    intro l hl
    rw [ht, hτ]
    refine Finset.sum_eq_zero fun a ha => absurd (Finset.mem_filter.mp ha).2 ?_
    have h4 := hL a
    omega
  obtain ⟨N, hN, hLN⟩ : ∃ N : ℕ, (∀ a, (wt a).natAbs < N + 2) ∧ L + 1 ≤ N :=
    ⟨(Finset.univ.sup fun a => (wt a).natAbs) + (L + 1), fun a => by
      have h4 := Finset.le_sup (f := fun a => (wt a).natAbs) (Finset.mem_univ a)
      omega, Nat.le_add_left _ _⟩
  -- the right-hand side, by summation by parts
  have hs0 : s 0 = 1 := by
    rw [hs]
    simp
  have hs1 : s 1 = w 1 := by
    rw [hs, hw]
    simp [Finset.sum_range_succ]
  have hs2 : ∀ l : ℕ, s (l + 2) - s l = w (l + 2) := by
    intro l
    rw [hs, hw]
    change ∑ i ∈ Finset.range (l + 2 + 1), ((z ^ (((l + 2 : ℕ) : ℤ) - 2 * i) : 𝕜ˣ) : 𝕜) - _ = _
    rw [sum_range_zpow_add_two, add_sub_cancel_left]
  have hR : ∑ l ∈ Finset.range (L + 1), LinearMap.trace 𝕜 _ (M.mulVecLin.restrict (hinv l)) *
        ∑ i ∈ Finset.range (l + 1), ((z ^ ((l : ℤ) - 2 * i) : 𝕜ˣ) : 𝕜) =
      t 0 + t 1 * w 1 + ∑ l ∈ Finset.range N, t (l + 2) * w (l + 2) := by
    have h4 : ∑ l ∈ Finset.range (L + 1), LinearMap.trace 𝕜 _ (M.mulVecLin.restrict (hinv l)) *
          ∑ i ∈ Finset.range (l + 1), ((z ^ ((l : ℤ) - 2 * i) : 𝕜ˣ) : 𝕜) =
        ∑ l ∈ Finset.range N, (t l - t (l + 2)) * s l := by
      rw [← Finset.sum_subset (Finset.range_subset_range.mpr hLN) fun l _ hl => by
        rw [Finset.mem_range, not_lt] at hl
        rw [h3 l (by omega), h3 (l + 2) (by omega), sub_zero, zero_mul]]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [h1, hs]
    rw [h4, sum_range_sub_add_two_mul, h3 N (by omega), h3 (N + 1) (by omega), hs0, hs1]
    simp only [hs2]
    ring
  -- the left-hand side, sorted by the absolute value of the weight
  have hfib : ∀ μ : ℤ, ∑ a ∈ Finset.univ.filter (fun a => wt a = μ),
      M a a * ((z ^ wt a : 𝕜ˣ) : 𝕜) = τ μ * ((z ^ μ : 𝕜ˣ) : 𝕜) := by
    intro μ
    rw [hτ, Finset.sum_mul]
    exact Finset.sum_congr rfl fun a ha => by rw [(Finset.mem_filter.mp ha).2]
  have hfib0 : ∑ a ∈ Finset.univ.filter (fun a => (wt a).natAbs = 0),
      M a a * ((z ^ wt a : 𝕜ˣ) : 𝕜) = t 0 := by
    have e : Finset.univ.filter (fun a => (wt a).natAbs = 0) =
        Finset.univ.filter (fun a => wt a = 0) :=
      Finset.filter_congr fun a _ => Int.natAbs_eq_zero
    rw [e, hfib, ht]
    simp
  have hfibs : ∀ m : ℕ, ∑ a ∈ Finset.univ.filter (fun a => (wt a).natAbs = m + 1),
      M a a * ((z ^ wt a : 𝕜ˣ) : 𝕜) = t (m + 1) * w (m + 1) := by
    intro m
    have e : Finset.univ.filter (fun a => (wt a).natAbs = m + 1) =
        Finset.univ.filter (fun a => wt a = ((m + 1 : ℕ) : ℤ)) ∪
          Finset.univ.filter (fun a => wt a = -((m + 1 : ℕ) : ℤ)) := by
      rw [← Finset.filter_or]
      exact Finset.filter_congr fun a _ => Int.natAbs_eq_iff
    rw [e, Finset.sum_union (Finset.disjoint_filter.mpr fun a _ h5 h6 => by omega), hfib, hfib,
      h2, hw, ht]
    ring
  rw [hR, ← Finset.sum_fiberwise_of_maps_to (g := fun a => (wt a).natAbs)
    (t := Finset.range (N + 2)) (fun a _ => Finset.mem_range.mpr (hN a)),
    Finset.sum_range_succ', Finset.sum_range_succ', hfib0, hfibs 0]
  simp only [hfibs]
  ring

end QuantumGroup.Sl2Weight
