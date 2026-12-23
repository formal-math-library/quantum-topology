/-
Isometries with orthogonal ranges in an infinite factor.
-/
import Canon.Lemmas.VonNeumann.FiniteFactor.AdjointContinuity
import Canon.Subfactor.Factor

/-!
# Many isometries in an infinite factor

A factor with a non-unitary isometry has isometries with orthogonal ranges for every index set of
nonzero positive elements whose values on each vector are summable. A maximal family of copies of a
cyclic projection is infinite, and each of its members meets only countably many of the elements,
so there are as many copies as are needed.

## Main results

* `VonNeumannAlgebra.exists_isometries_of_copies`: isometries from copies of a projection.
* `VonNeumannAlgebra.exists_isometry_family`: isometries for a summable family.
-/

open scoped InnerProductSpace

namespace VonNeumannAlgebra

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {M : VonNeumannAlgebra H} {f x R : H →L[ℂ] H} {W : Set (H →L[ℂ] H)}

/-- Let the final projections of the partial isometries `w ∈ W` from `f`, with orthogonal ranges,
sum to `R`, and let `x` carry `1 - R` into `f`. Then an injection of the copies and `x` into the
copies, for each index, gives isometries with orthogonal ranges. -/
theorem exists_isometries_of_copies (hf : IsStarProjection f)
    (hW : ∀ w ∈ W, w ∈ M ∧ star w * w = f ∧ w * f = w)
    (hW' : ∀ w ∈ W, ∀ w' ∈ W, w ≠ w' → star w * w' = 0)
    (hR : ∀ v, HasSum (fun w : W => (w * star (w : H →L[ℂ] H)) v) (R v))
    (hRw : ∀ w ∈ W, R * w = w) (hxM : x ∈ M) (hxr : x * (1 - R) = x) (hfx : f * x = x)
    (hxx : star x * x = 1 - R) {κ : Type*} (φ : κ → Unit ⊕ W → W)
    (hφ : Function.Injective (Function.uncurry φ)) :
    ∃ u : κ → H →L[ℂ] H, (∀ i, u i ∈ M ∧ star (u i) * u i = 1) ∧
      ∀ i j, i ≠ j → star (u i) * u j = 0 := by
  have hfw (w : W) : f * star (w : H →L[ℂ] H) = star (w : H →L[ℂ] H) := by
    simpa [star_mul, hf.isSelfAdjoint.star_eq] using congrArg star (hW w w.2).2.2
  have hxw (w : W) : x * (w : H →L[ℂ] H) = 0 := by
    rw [← hxr, mul_assoc, sub_mul, one_mul, hRw w w.2, sub_self, mul_zero]
  have hww {w w' : W} (h : w ≠ w') : star (w : H →L[ℂ] H) * w' = 0 :=
    hW' w w.2 w' w'.2 fun e => h (Subtype.ext e)
  let b : Unit ⊕ W → H →L[ℂ] H := Sum.elim (fun _ => x) fun w => star (w : H →L[ℂ] H)
  have hfb : ∀ k, f * b k = b k := by rintro (_ | w); exacts [hfx, hfw w]
  have hbM : ∀ k, b k ∈ M := by rintro (_ | w); exacts [hxM, star_mem (hW w w.2).1]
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
  have hinj (i : κ) : Function.Injective (φ i) := fun k l h => congrArg Prod.snd (@hφ (i, k) (i, l) h)
  have haa (i : κ) (k : Unit ⊕ W) : star (φ i k * b k) * (φ i k * b k) = star (b k) * b k := by
    rw [star_mul, mul_assoc, ← mul_assoc (star (φ i k : H →L[ℂ] H)), (hW _ (φ i k).2).2.1, hfb]
  choose S hSM _ _ hSa hS _ using fun i : κ => exists_partialIsometry_sum M
    (fun k => φ i k * b k) (fun k => mul_mem (hW _ (φ i k).2).1 (hbM k))
    (fun k => by rw [mul_assoc, haa, mul_assoc, hbb])
    (fun k l h => by rw [star_mul, mul_assoc, ← mul_assoc (b k), hbij k l h, zero_mul, mul_zero])
    fun k l h => by
      rw [star_mul, mul_assoc, ← mul_assoc (star (φ i k : H →L[ℂ] H)), hww ((hinj i).ne h),
        zero_mul, mul_zero]
  refine ⟨S, fun i => ⟨hSM i, ContinuousLinearMap.ext fun u => ?_⟩, fun i j hij =>
    ContinuousLinearMap.ext fun u => ext_inner_left ℂ fun y => ?_⟩
  · have h1 := (hS i u).mapL (star (S i))
    simp only [← mul_apply_eq_comp, hSa, haa] at h1
    refine h1.unique ?_
    convert HasSum.sum (f := fun k => (star (b k) * b k) u) (hasSum_unique _)
      (b := R u) (by convert hR u using 2 with w; simp [b]) using 1
    change u = (star x * x) u + R u
    rw [hxx, sub_apply, one_apply_eq_self, sub_add_cancel]
  · rw [mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right, zero_apply, inner_zero_right]
    refine ((hS j u).mapL (innerSL ℂ (S i y))).unique ?_
    convert hasSum_zero with k
    refine inner_eq_zero_symm.1 (((hS i y).mapL (innerSL ℂ ((φ j k * b k) u))).unique ?_)
    convert hasSum_zero with l
    rw [innerSL_apply_apply, mul_apply_eq_comp, mul_apply_eq_comp,
      ← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
      ← mul_apply_eq_comp, hww (show φ j k ≠ φ i l from fun e =>
        hij (congrArg Prod.fst (@hφ (j, k) (i, l) e)).symm), zero_apply, inner_zero_right]

/-- **Isometries for a summable family.** An infinite factor has isometries with orthogonal ranges
for the indices of every family of nonzero positive elements that is summable on each vector. -/
theorem exists_isometry_family (M : VonNeumannAlgebra H) (hM : M.IsFactorB) {v : H →L[ℂ] H}
    (hvM : v ∈ M) (hv : star v * v = 1) (hv' : v * star v ≠ 1) {ι : Type*} (X : ι → H →L[ℂ] H)
    (hX : ∀ i, X i ∈ M) (h0 : ∀ i, 0 ≤ X i) (hne : ∀ i, X i ≠ 0)
    (hsum : ∀ z, Summable fun i => RCLike.re ⟪z, X i z⟫_ℂ) :
    ∃ u : ι → H →L[ℂ] H, (∀ i, u i ∈ M ∧ star (u i) * u i = 1) ∧
      ∀ i j, i ≠ j → star (u i) * u j = 0 := by
  obtain ⟨s, hs, t, ht, hss, htt, hst⟩ := exists_two_isometries M hM hvM hv hv'
  have : Nontrivial H := not_subsingleton_iff_nontrivial.1 fun _ =>
    hv' (ContinuousLinearMap.ext fun _ => Subsingleton.elim _ _)
  obtain ⟨z, hz⟩ := exists_ne (0 : H)
  obtain ⟨f, hfM, hf, hfz, hfX⟩ := exists_cyclicProj M z
  have hf0 : f ≠ 0 := fun h => hz (by rw [← hfz, h, zero_apply])
  have hff := hf.isIdempotentElem.eq
  have hfs := hf.isSelfAdjoint.star_eq
  -- infinitely many copies of the cyclic projection
  have hpow : ∀ n : ℕ, star (s ^ n) * s ^ n = 1 := fun n => by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', star_mul, mul_assoc, ← mul_assoc (star s), hss, one_mul, ih]
  have hts : star t * s = 0 := by simpa [star_mul] using congrArg star hst
  have hcopy : ∀ n : ℕ, star (s ^ n * t * f) * (s ^ n * t * f) = f := fun n => by
    rw [star_mul, star_mul, mul_assoc, mul_assoc, mul_assoc (s ^ n), ← mul_assoc (star (s ^ n)),
      hpow, one_mul, ← mul_assoc (star t), htt, one_mul, hfs, hff]
  have hlt : ∀ i j : ℕ, i < j → star (s ^ i * t * f) * (s ^ j * t * f) = 0 := fun i j hij => by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hij
    rw [show i + k + 1 = i + (k + 1) from add_assoc i k 1, pow_add, pow_succ', star_mul, star_mul]
    simp only [mul_assoc]
    rw [← mul_assoc (star (s ^ i)), hpow, one_mul, ← mul_assoc (star t), hts, zero_mul, mul_zero]
  have hne' : ∀ i j : ℕ, i ≠ j → star (s ^ i * t * f) * (s ^ j * t * f) = 0 := fun i j hij => by
    rcases hij.lt_or_gt with h | h
    · exact hlt i j h
    · simpa only [star_mul, star_star, star_zero] using congrArg star (hlt j i h)
  have hinj : Function.Injective fun n : ℕ => s ^ n * t * f := fun i j h => by
    by_contra hij
    have h1 := hne' i j hij
    rw [← show s ^ i * t * f = s ^ j * t * f from h, hcopy] at h1
    exact hf0 h1
  obtain ⟨W, hW₀W, hW, hW', R, hRM, hRp, hR, hRw, x, hxM, hxr, hfx, hxx⟩ :=
    exists_maximal_copies M hM hfM hf hf0 (W₀ := Set.range fun n : ℕ => s ^ n * t * f)
      (by rintro _ ⟨n, rfl⟩
          exact ⟨mul_mem (mul_mem (pow_mem hs n) ht) hfM, hcopy n⟩)
      (by rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ h; exact hne' i j fun e => h (by rw [e]))
  have : Infinite W := ((Set.infinite_range_of_injective hinj).mono hW₀W).to_subtype
  -- the vectors of the copies
  let b : Unit ⊕ W → H →L[ℂ] H := Sum.elim (fun _ => star x) fun w => w
  have hbf : ∀ k, b k * f = b k := by
    rintro (_ | w)
    · exact show star x * f = star x by simpa [star_mul, hfs] using congrArg star hfx
    · exact (hW w w.2).2.2
  have hbM : ∀ k, b k ∈ M := by rintro (_ | w); exacts [star_mem hxM, (hW w w.2).1]
  have hmeet : ∀ i, ∃ k, RCLike.re ⟪b k z, X i (b k z)⟫_ℂ ≠ 0 := fun i => by
    by_contra! h
    have h1 : ∀ k, X i * b k = 0 := fun k => by
      rw [← hbf k, ← mul_assoc]
      refine hfX _ (mul_mem (hX i) (hbM k)) ?_
      obtain ⟨y, hy⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 (h0 i)
      have e : (⟪b k z, X i (b k z)⟫_ℂ).re = 0 := h k
      rw [hy, ← norm_apply_sq_eq, sq_eq_zero_iff, norm_eq_zero] at e
      rw [mul_apply_eq_comp, hy, mul_apply_eq_comp, e, map_zero]
    refine hne i (ContinuousLinearMap.ext fun y => ?_)
    have h2 := (hR y).mapL (X i)
    have h3 : X i (R y) = 0 := h2.unique (by
      convert hasSum_zero with w
      rw [← mul_apply_eq_comp, ← mul_assoc]
      exact (congrArg (fun T : H →L[ℂ] H => (T * star (w : H →L[ℂ] H)) y) (h1 (.inr w))).trans
        (by simp))
    have h4 : X i ((1 - R) y) = 0 := by
      rw [← hxx, ← mul_apply_eq_comp, ← mul_assoc]
      exact (congrArg (fun T : H →L[ℂ] H => (T * x) y) (h1 (.inl ()))).trans (by simp)
    rw [sub_apply, one_apply_eq_self, map_sub, h3, sub_zero] at h4
    exact h4
  choose k hk using hmeet
  have hcount : ∀ l, {i | RCLike.re ⟪b l z, X i (b l z)⟫_ℂ ≠ 0}.Countable := fun l =>
    (hsum (b l z)).countable_support
  choose e he using fun l => Set.countable_iff_exists_injOn.1 (hcount l)
  obtain ⟨φ⟩ : Nonempty (((Unit ⊕ W) × ℕ) × (Unit ⊕ W) ≃ W) := by
    refine Cardinal.eq.1 ?_
    have h := Cardinal.aleph0_le_mk W
    have h' : Cardinal.mk (Unit ⊕ W) = Cardinal.mk W := by
      simp [Cardinal.add_eq_right h (Cardinal.one_le_aleph0.trans h)]
    rw [Cardinal.mk_prod, Cardinal.mk_prod]
    simp [h', Cardinal.mul_aleph0_eq h, Cardinal.mul_eq_self h]
  obtain ⟨u, hu, hu'⟩ := exists_isometries_of_copies hf hW hW' hR hRw hxM hxr hfx hxx
    (fun q l => φ (q, l)) fun p q h => φ.injective h
  refine ⟨fun i => u (k i, e (k i) i), fun i => hu _, fun i j hij => hu' _ _ fun h => hij ?_⟩
  obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
  exact he (k i) (hk i) (show _ ≠ _ by rw [show k i = k j from h₁]; exact hk j)
    (h₂.trans (by rw [show k i = k j from h₁]))

end VonNeumannAlgebra
