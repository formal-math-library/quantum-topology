import Canon.Lemmas.VonNeumann.Comparison
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Bases

/-!
# An infinite factor is properly infinite

A factor that contains a non-unitary isometry contains two isometries with orthogonal ranges. The
proof takes a maximal family of partial isometries from `f = 1 - v v⋆` with orthogonal ranges, which
is infinite, and sends these copies of `f` together with the rest of the identity in two ways into
the copies. So a factor with a positive tracial functional that does not vanish at the identity,
which need be neither faithful nor continuous, is covered by finitely many copies of any nonzero
projection.

## Main results

* `VonNeumannAlgebra.exists_orthogonal_sum`: strong sums of partial isometries with orthogonal
  initial and final projections.
* `VonNeumannAlgebra.exists_two_isometries`: the two isometries.
* `VonNeumannAlgebra.exists_finset_sum_eq_one`: the finitely many copies.
-/

open scoped InnerProductSpace

namespace VonNeumannAlgebra

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A family of partial isometries of `M` with orthogonal initial and orthogonal final projections
has a strong sum `S` in `M`, and `S⋆` inverts each of them. -/
theorem exists_orthogonal_sum {ι : Type*} (M : VonNeumannAlgebra H) (a : ι → H →L[ℂ] H)
    (haM : ∀ n, a n ∈ M)
    (hpi : ∀ n, a n * star (a n) * a n = a n) (hin : ∀ i j, i ≠ j → a i * star (a j) = 0)
    (hout : ∀ i j, i ≠ j → star (a i) * a j = 0) :
    ∃ S ∈ M, (∀ v, HasSum (fun n => a n v) (S v)) ∧
      ∀ n v, star S (a n v) = star (a n) (a n v) := by
  classical
  have horth : ∀ i j, i ≠ j → ∀ v w : H, ⟪a i v, a j w⟫_ℂ = 0 := fun i j hij v w => by
    rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
      ← mul_apply_eq_comp, hout i j hij, zero_apply, inner_zero_right]
  have hsq : ∀ (t : Finset ι) (c : ι → H),
      ‖∑ i ∈ t, a i (c i)‖ ^ 2 = ∑ i ∈ t, ‖a i (c i)‖ ^ 2 := fun t c => by
    have h : ⟪∑ i ∈ t, a i (c i), ∑ i ∈ t, a i (c i)⟫_ℂ =
        ∑ i ∈ t, ((‖a i (c i)‖ ^ 2 : ℝ) : ℂ) := by
      rw [sum_inner]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [inner_sum, Finset.sum_eq_single i (fun j _ hji => horth i j hji.symm _ _)
        (fun h => absurd hi h), inner_self_eq_norm_sq_to_K]
      norm_cast
    rw [inner_self_eq_norm_sq_to_K] at h
    simpa [← Complex.ofReal_pow, ← Complex.ofReal_sum] using congrArg Complex.re h
  have hbessel : ∀ (t : Finset ι) (v : H), ∑ i ∈ t, ‖a i v‖ ^ 2 ≤ ‖v‖ ^ 2 := fun t v => by
    have hP : ∀ n, IsStarProjection (star (a n) * a n) := fun n =>
      isStarProjection_star_mul_self_of_partialIsometry (hpi n)
    have hsum : IsStarProjection (∑ i ∈ t, star (a i) * a i) := by
      refine ⟨?_, ?_⟩
      · rw [IsIdempotentElem, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [Finset.sum_eq_single i (fun j _ hji => by
          rw [mul_assoc, ← mul_assoc (a i), hin i j hji.symm, zero_mul, mul_zero])
          (fun h => absurd hi h), (hP i).isIdempotentElem.eq]
      · rw [isSelfAdjoint_iff, star_sum]
        exact Finset.sum_congr rfl fun i _ => (hP i).isSelfAdjoint.star_eq
    have h1 : ∑ i ∈ t, ‖a i v‖ ^ 2 = (⟪v, (∑ i ∈ t, star (a i) * a i) v⟫_ℂ).re := by
      rw [sum_apply, inner_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
        ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]
      norm_cast
    rw [h1, sq]
    refine (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
    exact mul_le_mul_of_nonneg_left (((ContinuousLinearMap.le_opNorm _ _)).trans
      (mul_le_of_le_one_left (norm_nonneg _) hsum.norm_le)) (norm_nonneg _)
  have hbound : ∀ (t : Finset ι) (v : H), ‖∑ i ∈ t, a i v‖ ≤ 1 * ‖v‖ := fun t v => by
    rw [one_mul]
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp ?_
    rw [hsq t fun _ => v]
    exact hbessel t v
  have hsummable : ∀ v : H, Summable fun n => a n v := fun v => by
    rw [summable_iff_vanishing_norm]
    intro ε hε
    obtain ⟨s, hs⟩ := summable_iff_vanishing_norm.mp
      (summable_of_sum_le (fun n => sq_nonneg _) fun t => hbessel t v) _ (pow_pos hε 2)
    refine ⟨s, fun t ht => lt_of_pow_lt_pow_left₀ 2 hε.le ?_⟩
    rw [hsq t fun _ => v]
    exact (le_abs_self _).trans_lt (hs t ht)
  let S₀ : H →ₗ[ℂ] H :=
    { toFun := fun v => ∑' n, a n v
      map_add' := fun v w => by simp only [map_add]; exact (hsummable v).tsum_add (hsummable w)
      map_smul' := fun c v => by
        simp only [map_smul, RingHom.id_apply]; exact (hsummable v).tsum_const_smul c }
  let S : H →L[ℂ] H := S₀.mkContinuous 1 fun v =>
    le_of_tendsto ((hsummable v).hasSum.norm) (Filter.Eventually.of_forall fun t => hbound t v)
  have hS : ∀ v, HasSum (fun n => a n v) (S v) := fun v => (hsummable v).hasSum
  refine ⟨S, ?_, hS, fun n v => ?_⟩
  · rw [← M.commutant_commutant, mem_commutant_iff]
    intro g hg
    ext v
    rw [mul_apply_eq_comp, mul_apply_eq_comp]
    refine ((hS v).mapL g).unique ?_
    convert hS (g v) using 2 with n
    exact congrArg (fun T : H →L[ℂ] H => T v) (mem_commutant_iff.mp hg _ (haM n)).symm
  · refine ext_inner_right ℂ fun w => ?_
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left,
      ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
    exact (((hS w).mapL (innerSL ℂ (a n v))).unique
      (hasSum_single n fun m hm => horth n m hm.symm v w))

/-- **Copies of a projection in a factor.** Partial isometries from a nonzero projection `f` with
orthogonal ranges belong to a larger family of the same kind, whose final projections sum to a
projection `R` with complement equivalent to a part of `f`. -/
theorem exists_maximal_copies (M : VonNeumannAlgebra H)
    (hM : ∀ z ∈ M, z ∈ M.commutant → ∃ c : ℂ, z = c • (1 : H →L[ℂ] H)) {f : H →L[ℂ] H}
    (hfM : f ∈ M) (hf : IsStarProjection f) (hf0 : f ≠ 0) {W₀ : Set (H →L[ℂ] H)}
    (h₀ : ∀ w ∈ W₀, w ∈ M ∧ star w * w = f)
    (h₀' : ∀ w ∈ W₀, ∀ w' ∈ W₀, w ≠ w' → star w * w' = 0) :
    ∃ W, W₀ ⊆ W ∧ (∀ w ∈ W, w ∈ M ∧ star w * w = f ∧ w * f = w) ∧
      (∀ w ∈ W, ∀ w' ∈ W, w ≠ w' → star w * w' = 0) ∧
      ∃ R ∈ M, IsStarProjection R ∧
        (∀ v, HasSum (fun w : W => (w * star (w : H →L[ℂ] H)) v) (R v)) ∧ (∀ w ∈ W, R * w = w) ∧
        ∃ x ∈ M, x * (1 - R) = x ∧ f * x = x ∧ star x * x = 1 - R := by
  have hff : f * f = f := hf.isIdempotentElem.eq
  have hfs : star f = f := hf.isSelfAdjoint.star_eq
  -- families of partial isometries from `f` with orthogonal ranges
  let good : Set (Set (H →L[ℂ] H)) := {W | (∀ w ∈ W, w ∈ M ∧ star w * w = f) ∧
    ∀ w ∈ W, ∀ w' ∈ W, w ≠ w' → star w * w' = 0}
  obtain ⟨W, hW₀W, hW, hmax⟩ := zorn_subset_nonempty good
    (fun c hc hchain _ => ⟨⋃₀ c, ⟨fun w ⟨s, hs, hws⟩ => (hc hs).1 w hws,
      fun w ⟨s, hs, hws⟩ w' ⟨s', hs', hws'⟩ h => (hchain.total hs hs').elim
        (fun hle => (hc hs').2 w (hle hws) w' hws' h)
        fun hle => (hc hs).2 w hws w' (hle hws') h⟩,
      fun s hs => Set.subset_sUnion_of_mem hs⟩) W₀ ⟨h₀, h₀'⟩
  have hwf : ∀ w ∈ W, w * f = w := fun w hwW => by
    have hw := (hW.1 w hwW).2
    refine (sub_eq_zero.mp ((CStarRing.star_mul_self_eq_zero_iff _).mp ?_)).symm
    simp only [star_sub, star_mul, sub_mul, mul_sub, mul_assoc, hfs]
    rw [← mul_assoc (star w) w f, hw, hff, hff]
    simp
  have hfw : ∀ w ∈ W, f * star w = star w := fun w hwW => by
    simpa [star_mul, hfs] using congrArg star (hwf w hwW)
  -- the part covered by the family
  have hq : ∀ w : W, star (w * star (w : H →L[ℂ] H)) = w * star (w : H →L[ℂ] H) := fun w =>
    (IsSelfAdjoint.mul_star_self (w : H →L[ℂ] H)).star_eq
  have hqq : ∀ w : W, w * star (w : H →L[ℂ] H) * (w * star (w : H →L[ℂ] H)) =
      w * star (w : H →L[ℂ] H) := fun w => by
    rw [mul_assoc, ← mul_assoc (star (w : H →L[ℂ] H)), (hW.1 w w.2).2, hfw w w.2]
  have hqij : ∀ i j : W, i ≠ j → i * star (i : H →L[ℂ] H) * (j * star (j : H →L[ℂ] H)) = 0 :=
    fun i j h => by
      rw [mul_assoc, ← mul_assoc (star (i : H →L[ℂ] H)),
        hW.2 i i.2 j j.2 fun e => h (Subtype.ext e), zero_mul, mul_zero]
  obtain ⟨R, hRM, hR, hR'⟩ := exists_orthogonal_sum M (fun w : W => w * star (w : H →L[ℂ] H))
    (fun w => mul_mem (hW.1 w w.2).1 (star_mem (hW.1 w w.2).1)) (fun w => by rw [hq, hqq, hqq])
    (fun i j h => by rw [hq]; exact hqij i j h) (fun i j h => by rw [hq]; exact hqij i j h)
  have hRR : star R * R = R := by
    ext u
    rw [mul_apply_eq_comp]
    refine ((hR u).mapL (star R)).unique ?_
    convert hR u using 2 with w
    rw [hR', hq, ← mul_apply_eq_comp (w * star (w : H →L[ℂ] H)), hqq]
  have hRsa : star R = R := by rw [← hRR, star_mul, star_star]
  have hRp : IsStarProjection R := ⟨by rw [IsIdempotentElem]; nth_rw 1 [← hRsa]; exact hRR, hRsa⟩
  have hRw : ∀ w ∈ W, R * w = w := fun w hwW => by
    ext u
    have h1 := hR' ⟨w, hwW⟩ (w u)
    have h2 : (w * star w) (w u) = w u := by
      rw [← mul_apply_eq_comp, mul_assoc, (hW.1 w hwW).2, hwf w hwW]
    rw [hRsa, hq, h2, h2] at h1
    exact h1
  have hrp : IsStarProjection (1 - R) := hRp.one_sub
  have hrw : ∀ w ∈ W, (1 - R) * w = 0 := fun w hwW => by
    rw [sub_mul, one_mul, hRw w hwW, sub_self]
  have hwr : ∀ w ∈ W, star w * (1 - R) = 0 := fun w hwW => by
    simpa [star_mul, hrp.isSelfAdjoint.star_eq] using congrArg star (hrw w hwW)
  obtain ⟨x, hxM, -, hxr, hfx, hcase⟩ := exists_partialIsometry_comparison M hM
    (sub_mem (one_mem M) hRM) hfM hrp hf
  refine ⟨W, hW₀W, fun w hwW => ⟨(hW.1 w hwW).1, (hW.1 w hwW).2, hwf w hwW⟩, hW.2, R, hRM, hRp, hR,
    hRw, x, hxM, hxr, hfx, hcase.resolve_right fun hxf => ?_⟩
  -- otherwise the family grows
  have hrx : (1 - R) * star x = star x := by
    simpa [star_mul, hrp.isSelfAdjoint.star_eq] using congrArg star hxr
  have hxW : star x ∉ W := fun h => hf0 (by rw [← hxf, ← hrx, ← mul_assoc, ← star_star x, hwr _ h,
    zero_mul])
  refine hxW (hmax (y := insert (star x) W) ⟨fun y hy => ?_, fun y hy y' hy' hyy' => ?_⟩
    (Set.subset_insert _ _) (Set.mem_insert _ _))
  · rcases hy with rfl | hy
    · exact ⟨star_mem hxM, by rw [star_star, hxf]⟩
    · exact hW.1 y hy
  · have key : ∀ z ∈ W, star z * star x = 0 := fun z hz => by
      rw [← hrx, ← mul_assoc, hwr z hz, zero_mul]
    rcases hy with rfl | hy <;> rcases hy' with rfl | hy'
    · exact absurd rfl hyy'
    · simpa using congrArg star (key y' hy')
    · exact key y hy
    · exact hW.2 y hy y' hy' hyy'

/-- A factor with infinitely many partial isometries from a nonzero projection `f` with orthogonal
ranges contains two isometries with orthogonal ranges. -/
theorem exists_two_isometries_of_infinite (M : VonNeumannAlgebra H)
    (hM : ∀ z ∈ M, z ∈ M.commutant → ∃ c : ℂ, z = c • (1 : H →L[ℂ] H)) {f : H →L[ℂ] H}
    (hfM : f ∈ M) (hf : IsStarProjection f) (hf0 : f ≠ 0) {W₀ : Set (H →L[ℂ] H)}
    (hinf : W₀.Infinite) (h₀ : ∀ w ∈ W₀, w ∈ M ∧ star w * w = f)
    (h₀' : ∀ w ∈ W₀, ∀ w' ∈ W₀, w ≠ w' → star w * w' = 0) :
    ∃ s ∈ M, ∃ t ∈ M, star s * s = 1 ∧ star t * t = 1 ∧ star s * t = 0 := by
  obtain ⟨W, hW₀W, hW, hW', R, hRM, hRp, hR, hRw, x, hxM, hxr, hfx, hxx⟩ :=
    exists_maximal_copies M hM hfM hf hf0 h₀ h₀'
  have : Infinite W := (hinf.mono hW₀W).to_subtype
  have hfw (w : W) : f * star (w : H →L[ℂ] H) = star (w : H →L[ℂ] H) := by
    simpa [star_mul, hf.isSelfAdjoint.star_eq] using congrArg star (hW w w.2).2.2
  have hxw (w : W) : x * (w : H →L[ℂ] H) = 0 := by
    rw [← hxr, mul_assoc, sub_mul, one_mul, hRw w w.2, sub_self, mul_zero]
  have hww {w w' : W} (h : w ≠ w') : star (w : H →L[ℂ] H) * w' = 0 :=
    hW' w w.2 w' w'.2 fun e => h (Subtype.ext e)
  let b : Unit ⊕ W → H →L[ℂ] H := Sum.elim (fun _ => x) fun w => star (w : H →L[ℂ] H)
  have hfb : ∀ k, f * b k = b k := by rintro (_ | w); exacts [hfx, hfw w]
  have hbb : ∀ k, b k * (star (b k) * b k) = b k := by
    rintro (_ | w)
    · exact (congrArg (x * ·) hxx).trans hxr
    · change star (w : H →L[ℂ] H) * (star (star (w : H →L[ℂ] H)) * star (w : H →L[ℂ] H)) = _
      rw [star_star, ← mul_assoc, (hW w w.2).2.1, hfw]
      rfl
  have hbij : ∀ i j, i ≠ j → b i * star (b j) = 0 := by
    rintro (_ | w) (_ | w') h
    · exact absurd rfl h
    · exact (congrArg (x * ·) (star_star _)).trans (hxw w')
    · have h := congrArg star (hxw w)
      rwa [star_mul, star_zero] at h
    · exact (congrArg (star (w : H →L[ℂ] H) * ·) (star_star _)).trans
        (hww fun e => h (by rw [e]))
  -- the isometry into the copies selected by `g`
  have hbuild : ∀ g : Unit ⊕ W → W, Function.Injective g → ∃ S ∈ M, star S * S = 1 ∧
      ∀ u y : H, (∀ k z, ⟪y, (g k : H →L[ℂ] H) z⟫_ℂ = 0) → ⟪y, S u⟫_ℂ = 0 := by
    intro g hg
    have haa (k : Unit ⊕ W) : star (g k * b k) * (g k * b k) = star (b k) * b k := by
      rw [star_mul, mul_assoc, ← mul_assoc (star (g k : H →L[ℂ] H)), (hW _ (g k).2).2.1, hfb]
    obtain ⟨S, hSM, hS, hS'⟩ := exists_orthogonal_sum M (fun k => g k * b k)
      (by rintro (_ | w)
          exacts [mul_mem (hW _ (g _).2).1 hxM, mul_mem (hW _ (g _).2).1 (star_mem (hW w w.2).1)])
      (fun k => by rw [mul_assoc, haa, mul_assoc, hbb])
      (fun i j h => by rw [star_mul, mul_assoc, ← mul_assoc (b i), hbij i j h, zero_mul, mul_zero])
      fun i j h => by
        rw [star_mul, mul_assoc, ← mul_assoc (star (g i : H →L[ℂ] H)), hww (hg.ne h), zero_mul,
          mul_zero]
    refine ⟨S, hSM, ?_, fun u y hy => ?_⟩
    · ext u
      have h1 := (hS u).mapL (star S)
      simp only [hS', ← mul_apply_eq_comp, haa] at h1
      refine h1.unique ?_
      convert HasSum.sum (f := fun k => (star (b k) * b k) u) (hasSum_unique _)
        (b := R u) (by convert hR u using 2 with w; simp [b]) using 1
      change u = (star x * x) u + R u
      rw [hxx, sub_apply, one_apply_eq_self, sub_add_cancel]
    · refine ((hS u).mapL (innerSL ℂ y)).unique ?_
      convert hasSum_zero with k
      exact hy k _
  obtain ⟨φ⟩ : Nonempty ((Unit ⊕ W) ⊕ (Unit ⊕ W) ≃ W) := by
    refine Cardinal.eq.1 ?_
    have h := Cardinal.aleph0_le_mk W
    simp [Cardinal.add_eq_right h (Cardinal.one_le_aleph0.trans h), Cardinal.add_eq_self h]
  obtain ⟨s, hsM, hss, hsw⟩ := hbuild (φ ∘ Sum.inl) (φ.injective.comp Sum.inl_injective)
  obtain ⟨t, htM, htt, htw⟩ := hbuild (φ ∘ Sum.inr) (φ.injective.comp Sum.inr_injective)
  refine ⟨s, hsM, t, htM, hss, htt, ?_⟩
  ext u
  refine ext_inner_left ℂ fun z => ?_
  rw [mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right, zero_apply, inner_zero_right]
  refine htw u _ fun k y => inner_eq_zero_symm.1 (hsw z _ fun l v => ?_)
  rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
    ← mul_apply_eq_comp, Function.comp_apply, Function.comp_apply,
    hww (φ.injective.ne Sum.inr_ne_inl), zero_apply, inner_zero_right]

/-- A factor with a non-unitary isometry contains two isometries with orthogonal ranges. -/
theorem exists_two_isometries (M : VonNeumannAlgebra H)
    (hM : ∀ z ∈ M, z ∈ M.commutant → ∃ c : ℂ, z = c • (1 : H →L[ℂ] H))
    {v : H →L[ℂ] H} (hvM : v ∈ M) (hv : star v * v = 1) (hv' : v * star v ≠ 1) :
    ∃ s ∈ M, ∃ t ∈ M, star s * s = 1 ∧ star t * t = 1 ∧ star s * t = 0 := by
  set f : H →L[ℂ] H := 1 - v * star v with hf
  have hvv : IsStarProjection (v * star v) :=
    ⟨by rw [IsIdempotentElem, mul_assoc, ← mul_assoc (star v), hv, one_mul],
      IsSelfAdjoint.mul_star_self v⟩
  have hfp : IsStarProjection f := hvv.one_sub
  have hf0 : f ≠ 0 := fun h => hv' (sub_eq_zero.mp h).symm
  have hfs : star f = f := hfp.isSelfAdjoint.star_eq
  have hpow : ∀ n : ℕ, star (v ^ n) * v ^ n = 1 := fun n => by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', star_mul, mul_assoc, ← mul_assoc (star v), hv, one_mul, ih]
  have hfv : f * v = 0 := by rw [hf, sub_mul, one_mul, mul_assoc, hv, mul_one, sub_self]
  have hlt : ∀ i j, i < j → star (v ^ i * f) * (v ^ j * f) = 0 := fun i j hij => by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hij
    rw [star_mul, show i + k + 1 = i + (k + 1) from add_assoc i k 1, pow_add, pow_succ', mul_assoc,
      mul_assoc (v ^ i), ← mul_assoc (star (v ^ i)), hpow, one_mul, mul_assoc v, ← mul_assoc, hfs,
      hfv, zero_mul]
  have hne : ∀ i j, i ≠ j → star (v ^ i * f) * (v ^ j * f) = 0 := fun i j hij => by
    rcases hij.lt_or_gt with h | h
    · exact hlt i j h
    · simpa using congrArg star (hlt j i h)
  have hfn : ∀ n : ℕ, star (v ^ n * f) * (v ^ n * f) = f := fun n => by
    rw [star_mul, mul_assoc, ← mul_assoc (star (v ^ n)), hpow, one_mul, hfs,
      hfp.isIdempotentElem.eq]
  have hfM : f ∈ M := sub_mem (one_mem M) (mul_mem hvM (star_mem hvM))
  refine exists_two_isometries_of_infinite M hM hfM hfp hf0
    (W₀ := Set.range fun n : ℕ => v ^ n * f) (Set.infinite_range_of_injective fun i j h => ?_)
    (by rintro _ ⟨n, rfl⟩; exact ⟨mul_mem (pow_mem hvM n) hfM, hfn n⟩)
    (by rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ h; exact hne i j fun e => h (by rw [e]))
  by_contra hij
  have h1 := hne i j hij
  rw [← show v ^ i * f = v ^ j * f from h, hfn] at h1
  exact hf0 h1

/-- **Finitely many copies.** In a factor with a positive tracial functional that does not vanish at
the identity, finitely many partial isometries from any nonzero projection `f` have final
projections that sum to the identity. -/
theorem exists_finset_sum_eq_one (M : VonNeumannAlgebra H)
    (hM : ∀ z ∈ M, z ∈ M.commutant → ∃ c : ℂ, z = c • (1 : H →L[ℂ] H)) (τ : (H →L[ℂ] H) → ℝ)
    (hadd : ∀ x ∈ M, ∀ y ∈ M, τ (x + y) = τ x + τ y)
    (htr : ∀ x ∈ M, τ (star x * x) = τ (x * star x)) (hpos : ∀ x ∈ M, 0 ≤ τ (star x * x))
    (h1 : τ 1 ≠ 0) {f : H →L[ℂ] H} (hfM : f ∈ M) (hf : IsStarProjection f) (hf0 : f ≠ 0) :
    ∃ W : Finset (H →L[ℂ] H), (∀ w ∈ W, w ∈ M ∧ w * f = w) ∧ ∑ w ∈ W, w * star w = 1 := by
  classical
  obtain ⟨W, -, hW, hW', R, -, hRp, hR, hRw, x, hxM, hxr, hfx, hxx⟩ :=
    exists_maximal_copies M hM hfM hf hf0 (W₀ := ∅) (by simp) (by simp)
  have hfin : W.Finite := by
    by_contra hinf
    obtain ⟨s, hs, t, ht, hss, htt, hst⟩ := exists_two_isometries_of_infinite M hM hfM hf hf0 hinf
      (fun w hw => ⟨(hW w hw).1, (hW w hw).2.1⟩) hW'
    have hts : star t * s = 0 := by simpa [star_mul] using congrArg star hst
    let q : H →L[ℂ] H := 1 - s * star s - t * star t
    have hsM := mul_mem hs (star_mem hs)
    have htM := mul_mem ht (star_mem ht)
    have hqM : q ∈ M := sub_mem (sub_mem (one_mem M) hsM) htM
    have hq : star q * q + (s * star s + t * star t) = 1 := by
      simp only [q, star_sub, star_one, star_mul, star_star, sub_mul, mul_sub, one_mul, mul_one,
        mul_assoc]
      simp only [← mul_assoc (star s), ← mul_assoc (star t), hss, htt, hst, hts, one_mul, zero_mul,
        mul_zero]
      abel
    have h2 := congrArg τ hq
    rw [hadd _ (mul_mem (star_mem hqM) hqM) _ (add_mem hsM htM), hadd _ hsM _ htM, ← htr s hs,
      ← htr t ht, hss, htt] at h2
    have h3 := hpos _ (one_mem M)
    rw [star_one, one_mul] at h3
    exact h1 (by linarith [hpos q hqM])
  lift W to Finset (H →L[ℂ] H) using hfin
  have hxW : star x ∉ W := fun h => hf0 (by
    have h2 : (1 - R) * star x = star x := by
      simpa [star_mul, hRp.one_sub.isSelfAdjoint.star_eq] using congrArg star hxr
    rw [sub_mul, one_mul, hRw _ h, sub_self] at h2
    rw [← (hW _ h).2.1, ← h2, mul_zero])
  refine ⟨insert (star x) W, fun w hw => ?_, ?_⟩
  · rcases Finset.mem_insert.1 hw with rfl | hw
    · exact ⟨star_mem hxM, by
        simpa [star_mul, hf.isSelfAdjoint.star_eq] using congrArg star hfx⟩
    · exact ⟨(hW w hw).1, (hW w hw).2.2⟩
  · rw [Finset.sum_insert hxW, star_star, hxx, sub_add_eq_add_sub, sub_eq_iff_eq_add, add_right_inj]
    ext v
    rw [(hR v).unique (W.hasSum fun w => (w * star w) v), sum_apply]

end VonNeumannAlgebra
