import Canon.Lemmas.Subfactor.TowerFourier
import Canon.Lemmas.Subfactor.TowerCentre
import Canon.Lemmas.VonNeumann.FiniteDimSqrt

/-!
# Positivity of the expectations on the relative commutants of a Jones tower

On the lattice of relative commutants `(T i)' ∩ T j` of a Jones tower, the horizontal
expectations `Subfactor.Tower.cexp` and the vertical expectations `Subfactor.Tower.lexp` are
positive and faithful: the expectation of `star x * x` is of the form `star y * y` with `y` in
the smaller algebra, and it vanishes only for `x = 0`. For the horizontal expectations this
follows from the trace; the vertical ones do not preserve the trace, and the proof uses dual
bases of the form `a`, `star a`, which the Jones tower of a subfactor has at every level
(`Subfactor.Tower.exists_isBasisPairAt_star`). Positivity inside the relative commutants, which
are finite-dimensional, is `exists_star_eq_self_mul_self_eq`.

## Main results

* `Subfactor.Tower.cexp_star`, `Subfactor.Tower.cexp_star_mul_self_eq_zero`,
  `Subfactor.Tower.exists_cexp_star_mul_self_eq`: the horizontal expectations.
* `Subfactor.Tower.exists_isBasisPairAt_star`: dual bases `a`, `star a` at every level.
* `Subfactor.Tower.lexp_star_mul_self_eq_zero`, `Subfactor.Tower.exists_lexp_star_mul_self_eq`:
  the vertical expectations.
-/

open scoped ComplexOrder

namespace Subfactor

namespace Tower

universe u v

variable {B : Type v} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
  {T : ℕ → StarSubalgebra ℂ B} {e : ℕ → B} {tr : B →ₗ[ℂ] ℂ}

/-! ### The horizontal expectations -/

/-- The conditional expectation onto `T k` preserves adjoints. -/
theorem cexp_star (h : IsAlgebraicJonesTower T e tr) {k : ℕ} {x : B} (hx : x ∈ T (k + 1)) :
    cexp T tr k (star x) = star (cexp T tr k x) :=
  cexp_eq h (star_mem hx) (star_mem (cexp_mem T tr k x)) fun z hz => by
    have h1 : star (cexp T tr k x) * z = star (star z * cexp T tr k x) := by
      rw [star_mul, star_star]
    have h2 : star x * z = star (star z * x) := by rw [star_mul, star_star]
    rw [h1, h2, h.tr_star (mul_mem (star_mem hz) (cexp_mem T tr k x)),
      h.tr_star (mul_mem (h.mono k (star_mem hz)) hx), tr_mul_cexp h hx (star_mem hz)]

/-- The conditional expectation onto `T k` is faithful. -/
theorem cexp_star_mul_self_eq_zero (h : IsAlgebraicJonesTower T e tr) {k : ℕ} {x : B}
    (hx : x ∈ T (k + 1)) (h0 : cexp T tr k (star x * x) = 0) : x = 0 := by
  refine h.eq_zero_of_tr_star_mul_self hx ?_
  rw [← tr_cexp h (mul_mem (star_mem hx) hx), h0, map_zero]

/-- The restriction of the trace to a star-subalgebra of a level of the tower. -/
private def trOn (tr : B →ₗ[ℂ] ℂ) (A : StarSubalgebra ℂ B) : A →ₗ[ℂ] ℂ where
  toFun a := tr (a : B)
  map_add' a b := map_add tr (a : B) b
  map_smul' c a := map_smul tr c (a : B)

/-- In a finite-dimensional star-subalgebra `A` of a level of the tower, a self-adjoint element
`p` with `tr (star z * (p * z)) ≥ 0` for all `z` in `A` is the square of a self-adjoint element
of `A`. -/
private theorem exists_star_eq_self_mul_self_eq_of_le (h : IsAlgebraicJonesTower T e tr)
    {k : ℕ} {A : StarSubalgebra ℂ B} (hA : A ≤ T k) [Module.Finite ℂ A] {p : B} (hpA : p ∈ A)
    (hp : star p = p) (hp' : ∀ z ∈ A, 0 ≤ (tr (star z * (p * z))).re) :
    ∃ y ∈ A, star y = y ∧ y * y = p := by
  have hpos : ∀ a : A, 0 ≤ trOn tr A (star a * a) := fun a => by
    obtain ⟨r, hr, hr'⟩ := h.exists_tr_star_mul_self (hA a.2)
    show 0 ≤ tr (star (a : B) * (a : B))
    rw [hr']
    exact Complex.zero_le_real.2 hr
  have hfaith : ∀ a : A, trOn tr A (star a * a) = 0 → a = 0 := fun a ha =>
    Subtype.ext (h.eq_zero_of_tr_star_mul_self (hA a.2) ha)
  obtain ⟨c, hc, hcc⟩ := exists_star_eq_self_mul_self_eq (trOn tr A) hpos hfaith
    (p := ⟨p, hpA⟩) (Subtype.ext hp) fun z => hp' z z.2
  exact ⟨c, c.2, congrArg Subtype.val hc, congrArg Subtype.val hcc⟩

/-- **The horizontal expectations are positive.** For `i ≤ j` and `x` in `(T i)' ∩ T (j + 1)`,
the conditional expectation of `star x * x` onto `T j` is the square of a self-adjoint element
of `(T i)' ∩ T j`, when this algebra is finite-dimensional. -/
theorem exists_cexp_star_mul_self_eq (h : IsAlgebraicJonesTower T e tr) {i j : ℕ}
    (hij : i ≤ j) [Module.Finite ℂ (relativeCommutant (T i) (T j))] {x : B}
    (hx : x ∈ relativeCommutant (T i) (T (j + 1))) :
    ∃ y ∈ relativeCommutant (T i) (T j), star y = y ∧ y * y = cexp T tr j (star x * x) := by
  have hx1 : x ∈ T (j + 1) := mem_of_mem_relativeCommutant hx
  have hxx : star x * x ∈ T (j + 1) := mul_mem (star_mem hx1) hx1
  refine exists_star_eq_self_mul_self_eq_of_le h (k := j)
    (fun y hy => mem_of_mem_relativeCommutant hy)
    (cexp_mem_relativeCommutant h hij (mul_mem (star_mem hx) hx)) ?_ fun z hz => ?_
  · rw [← cexp_star h hxx, star_mul, star_star]
  · have hz1 : z ∈ T j := mem_of_mem_relativeCommutant hz
    have h1 : star z * (cexp T tr j (star x * x) * z) = star z * cexp T tr j (star x * x * z) := by
      rw [cexp_mul_right h hz1 hxx]
    have h2 : star z * (star x * x * z) = star (x * z) * (x * z) := by
      rw [star_mul]
      simp only [mul_assoc]
    rw [h1, tr_mul_cexp h (mul_mem hxx (h.mono j hz1)) (star_mem hz1), h2]
    exact h.re_tr_star_mul_self_nonneg (mul_mem hx1 (h.mono j hz1))

/-! ### Dual bases of the form `a`, `star a` -/

/-- Dual bases `a`, `star a` of `T (i + 1)` over `T i` give dual bases of the same form of
`T (i + 2)` over `T (i + 1)`. -/
theorem IsBasisPairAt.exists_succ_star (h : IsAlgebraicJonesTower T e tr) {i n : ℕ}
    {a : Fin n → B} (hab : IsBasisPairAt T e i a fun k => star (a k)) :
    ∃ a' : Fin n → B, IsBasisPairAt T e (i + 1) a' fun k => star (a' k) := by
  obtain ⟨r, hr, hr'⟩ := h.exists_tau_pos
  have hcd : ((Real.sqrt r : ℝ) : ℂ)⁻¹ * ((Real.sqrt r : ℝ) : ℂ)⁻¹ * tr (e 1) = 1 := by
    rw [hr', ← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt hr.le,
      inv_mul_cancel₀ (Complex.ofReal_ne_zero.2 hr.ne')]
  have h1 := hab.succ h hcd
  have h2 : (fun k => ((Real.sqrt r : ℝ) : ℂ)⁻¹ • (e (i + 1) * star (a k))) =
      fun k => star (((Real.sqrt r : ℝ) : ℂ)⁻¹ • (a k * e (i + 1))) := funext fun k => by
    rw [star_smul, star_mul, h.star_e i, Complex.star_def, map_inv₀, Complex.conj_ofReal]
  rw [h2] at h1
  exact ⟨_, h1⟩

/-! ### The vertical expectations -/

/-- The vertical expectation of `star w * w`, for dual bases `a`, `star a`, is a sum of elements
of the same form. -/
theorem lexp_star_mul_self (h : IsAlgebraicJonesTower T e tr) {i n : ℕ} {a : Fin n → B}
    (hab : IsBasisPairAt T e i a fun k => star (a k)) {w : B} (hw : ∀ s ∈ T i, s * w = w * s) :
    lexp T e tr i (star w * w) =
      tr (e 1) • ∑ k, star (w * star (a k)) * (w * star (a k)) := by
  have hww : ∀ s ∈ T i, s * (star w * w) = star w * w * s := fun s hs => by
    have h1 := congrArg Star.star (hw (star s) (star_mem hs))
    rw [star_mul, star_mul, star_star] at h1
    rw [← mul_assoc, ← h1, mul_assoc, hw s hs, mul_assoc]
  rw [lexp_apply h hab hww]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [star_mul, star_star]
  simp only [mul_assoc]

/-- **The vertical expectations are faithful**, at a level with dual bases `a`, `star a`: if
`x` commutes with `T i` and the vertical expectation of `star x * x` vanishes, then `x = 0`. -/
theorem lexp_star_mul_self_eq_zero (h : IsAlgebraicJonesTower T e tr) {i n : ℕ}
    {a : Fin n → B} (hab : IsBasisPairAt T e i a fun k => star (a k)) {j : ℕ} {x : B}
    (hx : x ∈ T j) (hxc : ∀ s ∈ T i, s * x = x * s)
    (h0 : lexp T e tr i (star x * x) = 0) : x = 0 := by
  rw [lexp_star_mul_self h hab hxc] at h0
  have h1 : ∑ k, star (x * star (a k)) * (x * star (a k)) = 0 :=
    (smul_eq_zero.1 h0).resolve_left h.tau_ne_zero
  have hu : ∀ k, x * star (a k) ∈ T (max j (i + 1)) := fun k =>
    mul_mem (h.mono_le (le_max_left _ _) hx) (h.mono_le (le_max_right _ _) (star_mem (hab.1 k)))
  choose r hr hr' using fun k => h.exists_tr_star_mul_self (hu k)
  have h2 : ∑ k, r k = 0 := by
    have h3 := congrArg tr h1
    rw [map_sum, map_zero] at h3
    simp only [hr'] at h3
    exact_mod_cast h3
  have h4 : ∀ k, x * star (a k) = 0 := fun k => by
    refine h.eq_zero_of_tr_star_mul_self (hu k) ?_
    rw [hr', (Finset.sum_eq_zero_iff_of_nonneg fun k _ => hr k).1 h2 k (Finset.mem_univ k),
      Complex.ofReal_zero]
  have h5 := hab.sum_cexp_mul h (one_mem (T (i + 1)))
  calc x = x * ∑ k, cexp T tr i (1 * a k) * star (a k) := by rw [h5, mul_one]
    _ = ∑ k, cexp T tr i (1 * a k) * (x * star (a k)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← mul_assoc, ← hxc _ (cexp_mem T tr i _), mul_assoc]
    _ = 0 := Finset.sum_eq_zero fun k _ => by rw [h4 k, mul_zero]

/-- **The vertical expectations are positive**, at a level with dual bases `a`, `star a`: for
`i + 1 ≤ j` and `x` in `(T i)' ∩ T j`, the vertical expectation of `star x * x` is the square of
a self-adjoint element of `(T (i + 1))' ∩ T j`, when this algebra is finite-dimensional. -/
theorem exists_lexp_star_mul_self_eq (h : IsAlgebraicJonesTower T e tr) {i j n : ℕ}
    (hij : i + 1 ≤ j) [Module.Finite ℂ (relativeCommutant (T (i + 1)) (T j))] {a : Fin n → B}
    (hab : IsBasisPairAt T e i a fun k => star (a k)) {x : B}
    (hx : x ∈ relativeCommutant (T i) (T j)) :
    ∃ y ∈ relativeCommutant (T (i + 1)) (T j),
      star y = y ∧ y * y = lexp T e tr i (star x * x) := by
  have hx' := mem_relativeCommutant_iff.1 hx
  have hxx : star x * x ∈ relativeCommutant (T i) (T j) := mul_mem (star_mem hx) hx
  have hxx' := mem_relativeCommutant_iff.1 hxx
  refine exists_star_eq_self_mul_self_eq_of_le h (k := j)
    (fun y hy => mem_of_mem_relativeCommutant hy) (lexp_mem_relativeCommutant h hij hxx) ?_
    fun z hz => ?_
  · rw [← lexp_star h hxx'.2, star_mul, star_star]
  · have hz' := mem_relativeCommutant_iff.1 hz
    have hsz := (mem_relativeCommutant_iff.1 (star_mem hz)).2
    have hxz : ∀ s ∈ T i, s * (x * z) = x * z * s := fun s hs => by
      rw [← mul_assoc, hx'.2 s hs, mul_assoc, hz'.2 s (h.mono i hs), mul_assoc]
    have hxxz : ∀ s ∈ T i, s * (star x * x * z) = star x * x * z * s := fun s hs => by
      rw [← mul_assoc, hxx'.2 s hs, mul_assoc (star x * x), hz'.2 s (h.mono i hs), ← mul_assoc]
    have h1 : star z * (lexp T e tr i (star x * x) * z) =
        lexp T e tr i (star (x * z) * (x * z)) := by
      rw [← lexp_mul_right h hz'.2 hxx'.2, ← lexp_mul_left h hsz hxxz, star_mul]
      simp only [mul_assoc]
    obtain ⟨r, hr, hr'⟩ := h.exists_tau_pos
    choose q hq hq' using fun k => h.exists_tr_star_mul_self (k := j) (x := x * z * star (a k))
      (mul_mem (mul_mem hx'.1 hz'.1) (h.mono_le hij (star_mem (hab.1 k))))
    rw [h1, lexp_star_mul_self h hab hxz, map_smul, map_sum, smul_eq_mul]
    simp only [hq']
    rw [hr', ← Complex.ofReal_sum, ← Complex.ofReal_mul, Complex.ofReal_re]
    exact mul_nonneg hr.le (Finset.sum_nonneg fun k _ => hq k)

/-! ### The Jones tower of a subfactor -/

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N M : VonNeumannAlgebra H}

/-- The Jones tower of a subfactor has dual bases of `T 1` over `T 0` of the form `a`,
`star a`: the image of a Pimsner–Popa basis of `M` over `N`. -/
theorem exists_isBasisPair_star (hJ : IsJonesTower N M T e tr) :
    ∃ (n : ℕ) (a : Fin n → B), IsBasisPair T e a fun k => star (a k) := by
  have h := hJ.isAlgebraic
  obtain ⟨ι, hι0, hιtr⟩ := hJ.exists_equiv
  obtain ⟨τ, hτ⟩ := hJ.isIIOneFactor_snd.2.2
  have hM := hJ.isIIOneFactor_snd.1
  have hNM := hJ.le
  obtain ⟨n, b, hbM, hb⟩ :=
    VonNeumannAlgebra.exists_isQuasiBasis_of_jonesIndex_ne_top hM hNM hτ hJ.index_ne_top
  -- the star-homomorphism of `M` into the ambient algebra
  let φ : M.toStarSubalgebra →⋆ₐ[ℂ] B :=
    (T 1).subtype.comp (ι : M.toStarSubalgebra →⋆ₐ[ℂ] T 1)
  have hφ1 : ∀ x, φ x ∈ T 1 := fun x => (ι x).2
  have hφ0 : ∀ x : M.toStarSubalgebra, φ x ∈ T 0 ↔ (x : H →L[ℂ] H) ∈ N := hι0
  have hφtr : ∀ x : M.toStarSubalgebra, tr (φ x) = τ x := hιtr τ hτ
  have hφsurj : ∀ y ∈ T 1, ∃ x, φ x = y := fun y hy =>
    ⟨ι.symm ⟨y, hy⟩, congrArg Subtype.val (ι.apply_symm_apply ⟨y, hy⟩)⟩
  have hEN : ∀ x ∈ M, VonNeumannAlgebra.traceExpectation N τ x ∈ N := fun x hx =>
    hτ.traceExpectation_mem hNM hx
  -- the conditional expectation of the tower is the trace-preserving expectation of `M`
  have hcexp : ∀ m : M.toStarSubalgebra, cexp T tr 0 (φ m) =
      φ ⟨VonNeumannAlgebra.traceExpectation N τ m, hNM (hEN m m.2)⟩ := by
    intro m
    refine cexp_eq h (hφ1 m) ((hφ0 _).2 (hEN m m.2)) fun z hz => ?_
    obtain ⟨w, rfl⟩ := hφsurj z (h.mono 0 hz)
    have hwN : (w : H →L[ℂ] H) ∈ N := (hφ0 w).1 hz
    rw [← map_mul, ← map_mul, hφtr, hφtr]
    exact hτ.traceExpectation_mul hNM m.2 hwN
  -- the expansion in the basis, transported
  have hexp : ∀ m : M.toStarSubalgebra,
      ∑ j, φ ⟨b j, hbM j⟩ * cexp T tr 0 (φ ⟨star (b j), star_mem (hbM j)⟩ * φ m) = φ m := by
    intro m
    have h1 : ∀ j, φ ⟨b j, hbM j⟩ * cexp T tr 0 (φ ⟨star (b j), star_mem (hbM j)⟩ * φ m) =
        φ (⟨b j, hbM j⟩ * ⟨VonNeumannAlgebra.traceExpectation N τ (star (b j) * m),
          hNM (hEN _ (mul_mem (star_mem (hbM j)) m.2))⟩) := by
      intro j
      rw [map_mul, ← map_mul φ ⟨star (b j), star_mem (hbM j)⟩ m, hcexp]
      rfl
    rw [Finset.sum_congr rfl fun j _ => h1 j, ← map_sum]
    congr 1
    apply Subtype.ext
    rw [AddSubmonoidClass.coe_finsetSum]
    exact hb m m.2
  have hstar : (fun j => φ ⟨star (b j), star_mem (hbM j)⟩) =
      fun j => star (φ ⟨b j, hbM j⟩) := funext fun j => by
    rw [← map_star]
    rfl
  refine ⟨n, fun j => φ ⟨b j, hbM j⟩, ?_⟩
  rw [← hstar]
  refine ⟨fun j => hφ1 _, fun j => hφ1 _, ?_⟩
  obtain ⟨n₀, a₀, b₀, ha₀, hb₀, hab₀⟩ := exists_isBasisPair h
  have key : ∀ x ∈ T 1, (∑ j, φ ⟨b j, hbM j⟩ * e 1 * φ ⟨star (b j), star_mem (hbM j)⟩) *
      (x * e 1) = x * e 1 := by
    intro x hx
    obtain ⟨m, rfl⟩ := hφsurj x hx
    rw [Finset.sum_mul]
    have h1 : ∀ j, φ ⟨b j, hbM j⟩ * e 1 * φ ⟨star (b j), star_mem (hbM j)⟩ * (φ m * e 1) =
        φ ⟨b j, hbM j⟩ * cexp T tr 0 (φ ⟨star (b j), star_mem (hbM j)⟩ * φ m) * e 1 := by
      intro j
      have h2 := e_mul_mul_e_eq_cexp h (k := 0) (mul_mem (hφ1 ⟨star (b j), star_mem (hbM j)⟩)
        (hφ1 m))
      simp only [zero_add] at h2
      rw [mul_assoc (φ ⟨b j, hbM j⟩) _ (e 1), ← h2]
      simp only [mul_assoc]
    rw [Finset.sum_congr rfl fun j _ => h1 j, ← Finset.sum_mul, hexp]
  calc ∑ j, φ ⟨b j, hbM j⟩ * e 1 * φ ⟨star (b j), star_mem (hbM j)⟩
      = (∑ j, φ ⟨b j, hbM j⟩ * e 1 * φ ⟨star (b j), star_mem (hbM j)⟩) *
          ∑ i, a₀ i * e 1 * b₀ i := by rw [hab₀, mul_one]
    _ = ∑ i, a₀ i * e 1 * b₀ i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← mul_assoc, ← mul_assoc, mul_assoc _ (a₀ i) (e 1), key _ (ha₀ i)]
    _ = 1 := hab₀

/-- The Jones tower of a subfactor has, at every level `i`, dual bases of `T (i + 1)` over `T i`
of the form `a`, `star a`. -/
theorem exists_isBasisPairAt_star (hJ : IsJonesTower N M T e tr) (i : ℕ) :
    ∃ (n : ℕ) (a : Fin n → B), IsBasisPairAt T e i a fun k => star (a k) := by
  induction i with
  | zero => exact exists_isBasisPair_star hJ
  | succ i ih =>
    obtain ⟨n, a, hab⟩ := ih
    obtain ⟨a', hab'⟩ := hab.exists_succ_star hJ.isAlgebraic
    exact ⟨n, a', hab'⟩

/-- Every relative commutant `(T i)' ∩ T j` of a tower is finite-dimensional when
`(T 0)' ∩ T j` is. -/
theorem finite_relativeCommutant_of_zero (h : IsAlgebraicJonesTower T e tr) {j : ℕ}
    (hfin : Module.Finite ℂ (relativeCommutant (T 0) (T j))) (i : ℕ) :
    Module.Finite ℂ (relativeCommutant (T i) (T j)) := by
  have hle : relativeCommutant (T i) (T j) ≤ relativeCommutant (T 0) (T j) := fun x hx =>
    mem_relativeCommutant_of_le (h.mono_le (Nat.zero_le i)) le_rfl hx
  exact FiniteDimensional.of_injective (StarSubalgebra.inclusion hle).toAlgHom.toLinearMap
    (StarSubalgebra.inclusion_injective hle)

/-- In the Jones tower of a subfactor the conditional expectation onto `T j` maps
`(T i)' ∩ T (j + 1)` into `(T i)' ∩ T j`, for all `i` and `j`: for `j < i` both consist of the
scalars. -/
theorem cexp_mem_relativeCommutant_of_isJonesTower (hJ : IsJonesTower N M T e tr) (i j : ℕ)
    {x : B} (hx : x ∈ relativeCommutant (T i) (T (j + 1))) :
    cexp T tr j x ∈ relativeCommutant (T i) (T j) := by
  have h := hJ.isAlgebraic
  rcases Nat.lt_or_ge j i with hji | hij
  · obtain ⟨c, rfl⟩ := exists_eq_smul_one_of_mem_relativeCommutant hJ hji hx
    rw [cexp_of_mem h ((T j).smul_mem (one_mem _) c)]
    exact (relativeCommutant (T i) (T j)).smul_mem (one_mem _) c
  · exact cexp_mem_relativeCommutant h hij hx

/-- In the Jones tower of a subfactor the vertical expectation at the level `i` maps
`(T i)' ∩ T j` into `(T (i + 1))' ∩ T j`, for all `i` and `j`: for `j ≤ i` both consist of the
scalars. -/
theorem lexp_mem_relativeCommutant_of_isJonesTower (hJ : IsJonesTower N M T e tr) (i j : ℕ)
    {x : B} (hx : x ∈ relativeCommutant (T i) (T j)) :
    lexp T e tr i x ∈ relativeCommutant (T (i + 1)) (T j) := by
  have h := hJ.isAlgebraic
  rcases Nat.lt_or_ge i j with hij | hji
  · exact lexp_mem_relativeCommutant h hij hx
  · obtain ⟨c, rfl⟩ := exists_eq_smul_one_of_mem_relativeCommutant hJ hji hx
    rw [lexp_of_comm h fun s _ => by rw [mul_smul_comm, mul_one, smul_mul_assoc, one_mul]]
    exact (relativeCommutant (T (i + 1)) (T j)).smul_mem (one_mem _) c

/-- **The horizontal expectations of the standard invariant are positive.** In the Jones tower
of a subfactor, for `x` in `(T i)' ∩ T (j + 1)` the conditional expectation of `star x * x` onto
`T j` is `star y * y` for some `y` in `(T i)' ∩ T j`. -/
theorem exists_cexp_star_mul_self_eq_of_isJonesTower (hJ : IsJonesTower N M T e tr)
    (hfin : ∀ k, Module.Finite ℂ (relativeCommutant (T 0) (T k))) (i j : ℕ) {x : B}
    (hx : x ∈ relativeCommutant (T i) (T (j + 1))) :
    ∃ y ∈ relativeCommutant (T i) (T j), cexp T tr j (star x * x) = star y * y := by
  have h := hJ.isAlgebraic
  rcases Nat.lt_or_ge j i with hji | hij
  · obtain ⟨c, rfl⟩ := exists_eq_smul_one_of_mem_relativeCommutant hJ hji hx
    have hc : c • (1 : B) ∈ T j := (T j).smul_mem (one_mem _) c
    exact ⟨c • (1 : B), (relativeCommutant (T i) (T j)).smul_mem (one_mem _) c,
      cexp_of_mem h (mul_mem (star_mem hc) hc)⟩
  · have := finite_relativeCommutant_of_zero h (hfin j) i
    obtain ⟨y, hy, hys, hyy⟩ := exists_cexp_star_mul_self_eq h hij hx
    exact ⟨y, hy, by rw [hys, hyy]⟩

/-- **The vertical expectations of the standard invariant are positive.** In the Jones tower of
a subfactor, for `x` in `(T i)' ∩ T j` the vertical expectation of `star x * x` at the level `i`
is `star y * y` for some `y` in `(T (i + 1))' ∩ T j`. -/
theorem exists_lexp_star_mul_self_eq_of_isJonesTower (hJ : IsJonesTower N M T e tr)
    (hfin : ∀ k, Module.Finite ℂ (relativeCommutant (T 0) (T k))) (i j : ℕ) {x : B}
    (hx : x ∈ relativeCommutant (T i) (T j)) :
    ∃ y ∈ relativeCommutant (T (i + 1)) (T j), lexp T e tr i (star x * x) = star y * y := by
  have h := hJ.isAlgebraic
  rcases Nat.lt_or_ge i j with hij | hji
  · have := finite_relativeCommutant_of_zero h (hfin j) (i + 1)
    obtain ⟨n, a, hab⟩ := exists_isBasisPairAt_star hJ i
    obtain ⟨y, hy, hys, hyy⟩ := exists_lexp_star_mul_self_eq h hij hab hx
    exact ⟨y, hy, by rw [hys, hyy]⟩
  · obtain ⟨c, rfl⟩ := exists_eq_smul_one_of_mem_relativeCommutant hJ hji hx
    refine ⟨c • (1 : B), (relativeCommutant (T (i + 1)) (T j)).smul_mem (one_mem _) c,
      lexp_of_comm h fun s _ => ?_⟩
    rw [star_smul, star_one, smul_mul_smul_comm, mul_one, mul_smul_comm, mul_one,
      smul_mul_assoc, one_mul]

/-- **The vertical expectations of the standard invariant are faithful.** In the Jones tower of
a subfactor, if `x` in `(T i)' ∩ T j` has vertical expectation of `star x * x` equal to `0`,
then `x = 0`. -/
theorem lexp_star_mul_self_eq_zero_of_isJonesTower (hJ : IsJonesTower N M T e tr) {i j : ℕ}
    {x : B} (hx : x ∈ relativeCommutant (T i) (T j))
    (h0 : lexp T e tr i (star x * x) = 0) : x = 0 := by
  obtain ⟨n, a, hab⟩ := exists_isBasisPairAt_star hJ i
  rw [mem_relativeCommutant_iff] at hx
  exact lexp_star_mul_self_eq_zero hJ.isAlgebraic hab hx.1 hx.2 h0

end Tower

end Subfactor
