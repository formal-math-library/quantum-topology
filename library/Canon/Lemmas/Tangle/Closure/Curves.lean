import Canon.Knot.Basic
import Canon.Lemmas.Knot.CurveFamily
import Canon.Lemmas.Knot.Isotopy
import Canon.Tangle.StringLinkClosure
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Links by their coordinate functions, and a general position

A link of `ℝ³` is handled by its three coordinate functions, so that an isotopy can be given by a
family of coordinate functions.  Every link is isotopic to one whose component `i` has near the
parameter `0` a short arc on which `y` is strictly monotone, the ranges of `y` on these arcs
being disjoint, and such that every line parallel to the `x`-axis through one of these arcs
meets the link once.

## Main results

* `TangleB.exists_isotopicB_of_coordFamily`: a family of coordinate functions gives an isotopy.
* `TangleB.exists_coords_general_position`: the general position described above.
-/

open Set Filter
open scoped Manifold ContDiff Topology

namespace TangleB

variable {n : ℕ}

/-- Three families of functions are the coordinates of a link of `ℝ³`: smooth, periodic, with a
velocity that vanishes nowhere, and injective up to the period. -/
structure IsCoordLink (X Y Z : Fin n → ℝ → ℝ) : Prop where
  contX : ∀ i, ContDiff ℝ ∞ (X i)
  contY : ∀ i, ContDiff ℝ ∞ (Y i)
  contZ : ∀ i, ContDiff ℝ ∞ (Z i)
  perX : ∀ i, Function.Periodic (X i) (2 * Real.pi)
  perY : ∀ i, Function.Periodic (Y i) (2 * Real.pi)
  perZ : ∀ i, Function.Periodic (Z i) (2 * Real.pi)
  immersed : ∀ i t, deriv (X i) t = 0 → deriv (Y i) t = 0 → deriv (Z i) t ≠ 0
  inj : ∀ i j s t, X i s = X j t → Y i s = Y j t → Z i s = Z j t →
    i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi)

/-- The link `L` is isotopic to a link with the coordinate functions `X`, `Y`, `Z`. -/
def HasCoords (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (X Y Z : Fin n → ℝ → ℝ) : Prop :=
  ∃ K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n, L.IsotopicB K ∧
    ∀ i t, K i t = toSpace (X i t, Y i t, Z i t)

/-- A point of space is given by its coordinates. -/
theorem toSpace_coords (v : EuclideanSpace ℝ (Fin 3)) : toSpace (v 0, v 1, v 2) = v := by
  ext j
  fin_cases j <;> rfl

/-- A curve given by smooth coordinate functions is smooth. -/
theorem contDiff_toSpace_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g h : E → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h) :
    ContDiff ℝ ∞ fun p => toSpace (f p, g p, h p) := by
  rw [contDiff_euclidean]
  intro j
  fin_cases j
  · exact hf
  · exact hg
  · exact hh

/-- The coordinates of the velocity of a curve given by its coordinate functions. -/
theorem deriv_toSpace_comp_apply {f g h : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hh : ContDiff ℝ ∞ h) (t : ℝ) (j : Fin 3) :
    deriv (fun s => toSpace (f s, g s, h s)) t j = ![deriv f t, deriv g t, deriv h t] j := by
  have h1 := (((contDiff_toSpace_comp hf hg hh).differentiable (by simp)) t).hasDerivAt
  have h2 := (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp_hasDerivAt t h1
  refine (h2.deriv).symm.trans ?_
  fin_cases j <;> rfl

/-- A link has coordinate functions. -/
theorem exists_hasCoords (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) :
    ∃ X Y Z, IsCoordLink X Y Z ∧ HasCoords L X Y Z := by
  have hL : ∀ i, ContDiff ℝ ∞ fun t => L i t := fun i => contMDiff_iff_contDiff.1 (L.contMDiff i)
  have hc : ∀ i (j : Fin 3), ContDiff ℝ ∞ fun t => L i t j :=
    fun i j => (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp (hL i)
  have hd : ∀ i t (j : Fin 3), deriv (fun s => L i s j) t = deriv (L i) t j := fun i t j =>
    ((EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp_hasDerivAt t
      ((hL i).differentiable (by simp) t).hasDerivAt).deriv
  refine ⟨fun i t => L i t 0, fun i t => L i t 1, fun i t => L i t 2,
    ⟨fun i => hc i 0, fun i => hc i 1, fun i => hc i 2,
      fun i t => congrArg (· 0) (L.periodic i t), fun i t => congrArg (· 1) (L.periodic i t),
      fun i t => congrArg (· 2) (L.periodic i t), fun i t h0 h1 h2 => ?_,
      fun i j s t h0 h1 h2 => ?_⟩,
    L, Knot.Link.IsotopicB.refl L, fun i t => (toSpace_coords _).symm⟩
  · rw [hd] at h0 h1 h2
    have h : deriv (L i) t = 0 := by
      ext j
      fin_cases j
      exacts [h0, h1, h2]
    refine L.mfderiv_ne_zero i t ?_
    rw [mfderiv_eq_fderiv]
    refine ContinuousLinearMap.ext_ring ?_
    show fderiv ℝ (L i) t 1 = 0
    rw [fderiv_apply_one_eq_deriv, h]
  · exact L.injective (by rw [← toSpace_coords (L i s), h0, h1, h2, toSpace_coords])

/-- A jointly smooth family of coordinate functions of links carries a link isotopic to the
first member to one isotopic to the last. -/
theorem exists_isotopicB_of_coordFamily {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    (X Y Z : ℝ → Fin n → ℝ → ℝ)
    (hX : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => X p.1 i p.2)
    (hY : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => Y p.1 i p.2)
    (hZ : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => Z p.1 i p.2)
    (hsys : ∀ u ∈ Icc (0 : ℝ) 1, IsCoordLink (X u) (Y u) (Z u))
    (h0 : HasCoords L (X 0) (Y 0) (Z 0)) : HasCoords L (X 1) (Y 1) (Z 1) := by
  obtain ⟨K, hLK, hK⟩ := h0
  set Γ : ℝ → Fin n → ℝ → EuclideanSpace ℝ (Fin 3) :=
    fun u i t => toSpace (X u i t, Y u i t, Z u i t) with hΓ
  have hsm : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => Γ p.1 i p.2 :=
    fun i => contDiff_toSpace_comp (hX i) (hY i) (hZ i)
  have hper : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i, Function.Periodic (Γ u i) (2 * Real.pi) := by
    intro u hu i t
    simp only [hΓ, (hsys u hu).perX i t, (hsys u hu).perY i t, (hsys u hu).perZ i t]
  have hderiv : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i t, deriv (Γ u i) t ≠ 0 := by
    intro u hu i t h
    have hS := hsys u hu
    have h' : ∀ j, ![deriv (X u i) t, deriv (Y u i) t, deriv (Z u i) t] j = 0 := fun j => by
      rw [← deriv_toSpace_comp_apply (hS.contX i) (hS.contY i) (hS.contZ i) t j]
      exact congrArg (· j) h
    exact hS.immersed i t (h' 0) (h' 1) (h' 2)
  have hinj : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i j s t, Γ u i s = Γ u j t →
      i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi) := fun u hu i j s t h =>
    (hsys u hu).inj i j s t (congrArg (· 0) h) (congrArg (· 1) h) (congrArg (· 2) h)
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  refine ⟨Knot.Link.ofContDiff (Γ 1) (fun i => (hsm i).comp (contDiff_const.prodMk contDiff_id))
    (hper 1 h1) (hderiv 1 h1) (hinj 1 h1), hLK.trans ?_, fun i t => rfl⟩
  exact Knot.Link.isotopic_of_curveFamily K _ Γ hsm hper hderiv hinj (fun i t => (hK i t).symm)
    fun i t => rfl

/-- Finitely many triples, none of them zero, are not zero on some point `(1, k, k²)` with `k` a
natural number. -/
theorem exists_nat_quadratic_ne_zero {ι : Type*} [Finite ι] (a b c : ι → ℝ)
    (h : ∀ i, a i ≠ 0 ∨ b i ≠ 0 ∨ c i ≠ 0) :
    ∃ k : ℕ, ∀ i, a i + k * b i + (k : ℝ) ^ 2 * c i ≠ 0 := by
  have hfin : (⋃ i, {k : ℕ | a i + k * b i + (k : ℝ) ^ 2 * c i = 0}).Finite := by
    refine Set.finite_iUnion fun i => ?_
    set p : Polynomial ℝ :=
      Polynomial.C (a i) + Polynomial.C (b i) * Polynomial.X +
        Polynomial.C (c i) * Polynomial.X ^ 2 with hp
    have hp0 : p ≠ 0 := by
      intro h0
      have e : ∀ k, p.coeff k = 0 := fun k => by rw [h0, Polynomial.coeff_zero]
      rcases h i with h' | h' | h'
      · exact h' (by simpa [hp, Polynomial.coeff_X, Polynomial.coeff_C] using e 0)
      · exact h' (by simpa [hp, Polynomial.coeff_X, Polynomial.coeff_C] using e 1)
      · exact h' (by simpa [hp, Polynomial.coeff_X, Polynomial.coeff_C] using e 2)
    refine Set.Finite.subset ((Polynomial.finite_setOfPred_isRoot hp0).preimage
      (f := fun k : ℕ => (k : ℝ)) Nat.cast_injective.injOn) fun k hk => ?_
    simp only [mem_preimage, mem_ofPred_eq, Polynomial.IsRoot, hp, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_pow] at hk ⊢
    linarith
  obtain ⟨k, hk⟩ := hfin.infinite_compl.nonempty
  exact ⟨k, fun i hi => hk (mem_iUnion.2 ⟨i, hi⟩)⟩

/-- The parameters near the multiples of `2π` that a large `k` singles out: the cosine is
positive and `|k sin t| < r`. -/
def InCurveWindow (k r t : ℝ) : Prop := 0 < Real.cos t ∧ |k * Real.sin t| < r

/-- Two parameters with positive cosines and the same sine differ by a multiple of `2π`. -/
theorem exists_sub_eq_of_sin_eq {s t : ℝ} (hs : 0 < Real.cos s) (ht : 0 < Real.cos t)
    (h : Real.sin s = Real.sin t) : ∃ m : ℤ, s - t = m * (2 * Real.pi) := by
  have hc : Real.cos s = Real.cos t := by
    have e1 := Real.sin_sq_add_cos_sq s
    have e2 := Real.sin_sq_add_cos_sq t
    rw [h] at e1
    exact (pow_left_inj₀ hs.le ht.le two_ne_zero).1 (by linarith)
  have : Real.cos (s - t) = 1 := by
    rw [Real.cos_sub, h, hc]
    nlinarith [Real.sin_sq_add_cos_sq t]
  obtain ⟨m, hm⟩ := (Real.cos_eq_one_iff _).1 this
  exact ⟨m, hm.symm⟩

/-- For `k` large, a parameter in the window of width `r` is near a multiple of `2π`. -/
theorem InCurveWindow.exists_abs_sub_lt {k r δ t : ℝ} (hδ : 0 < δ) (hr : 0 < r)
    (hk : Real.pi / 2 * r / δ ≤ k) (h : InCurveWindow k r t) :
    ∃ m : ℤ, |t - m * (2 * Real.pi)| < δ := by
  obtain ⟨hc, hs⟩ := h
  have hp : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
  refine ⟨toIocDiv hp (-Real.pi) t, ?_⟩
  have hmem := toIocMod_mem_Ioc hp (-Real.pi) t
  have hrw : t - (toIocDiv hp (-Real.pi) t : ℝ) * (2 * Real.pi) = toIocMod hp (-Real.pi) t := by
    rw [← self_sub_toIocDiv_zsmul hp (-Real.pi) t, zsmul_eq_mul]
  rw [hrw]
  set t' := toIocMod hp (-Real.pi) t with ht'
  have hcos : Real.cos t' = Real.cos t := by rw [← hrw, Real.cos_sub_int_mul_two_pi]
  have hsin : Real.sin t' = Real.sin t := by rw [← hrw, Real.sin_sub_int_mul_two_pi]
  have habs : |t'| ≤ Real.pi / 2 := by
    by_contra hgt
    push Not at hgt
    have hle : |t'| ≤ Real.pi := abs_le.2 ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
    have := Real.cos_nonpos_of_pi_div_two_le_of_le hgt.le (by linarith [Real.pi_pos])
    rw [Real.cos_abs, hcos] at this
    linarith
  have hj := Real.mul_abs_le_abs_sin habs
  rw [hsin] at hj
  have hk0 : 0 < k := lt_of_lt_of_le (by positivity) hk
  rw [abs_mul, abs_of_pos hk0] at hs
  have hpi := Real.pi_pos
  have h1 : |t'| ≤ Real.pi / 2 * |Real.sin t| := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hpi] at hj
    linarith
  have h2 : Real.pi / 2 * r ≤ k * δ := (div_le_iff₀ hδ).1 hk
  have h3 : Real.pi / 2 * (k * |Real.sin t|) < k * δ :=
    lt_of_lt_of_le (mul_lt_mul_of_pos_left hs (by positivity)) h2
  nlinarith

/-- The shear `(x, y, z) ↦ (x, y + p x + q z, z + r x)` carries the coordinates of a link to those
of an isotopic link. -/
theorem hasCoords_shear {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    {X Y Z : Fin n → ℝ → ℝ} (hS : IsCoordLink X Y Z) (hL : HasCoords L X Y Z) (p q r : ℝ) :
    IsCoordLink X (fun i t => Y i t + p * X i t + q * Z i t) (fun i t => Z i t + r * X i t) ∧
      HasCoords L X (fun i t => Y i t + p * X i t + q * Z i t) fun i t => Z i t + r * X i t := by
  have hu : ∀ u : ℝ, IsCoordLink X (fun i t => Y i t + u * (p * X i t + q * Z i t))
      fun i t => Z i t + u * (r * X i t) := by
    intro u
    refine ⟨hS.contX, fun i => ?_, fun i => ?_, hS.perX, fun i t => ?_, fun i t => ?_,
      fun i t h0 h1 h2 => ?_, fun i j s t h0 h1 h2 => ?_⟩
    · exact (hS.contY i).add (contDiff_const.mul ((contDiff_const.mul (hS.contX i)).add
        (contDiff_const.mul (hS.contZ i))))
    · exact (hS.contZ i).add (contDiff_const.mul (contDiff_const.mul (hS.contX i)))
    · simp only [hS.perX i t, hS.perY i t, hS.perZ i t]
    · simp only [hS.perX i t, hS.perZ i t]
    · have dX := ((hS.contX i).differentiable (by simp) t).hasDerivAt
      have dY := ((hS.contY i).differentiable (by simp) t).hasDerivAt
      have dZ := ((hS.contZ i).differentiable (by simp) t).hasDerivAt
      rw [((dZ.fun_add ((dX.const_mul r).const_mul u))).deriv, h0] at h2
      rw [((dY.fun_add (((dX.const_mul p).fun_add (dZ.const_mul q)).const_mul u))).deriv, h0] at h1
      have hz : deriv (Z i) t = 0 := by linarith
      rw [hz] at h1
      exact hS.immersed i t h0 (by linarith) hz
    · simp only [h0] at h1 h2
      have hz : Z i s = Z j t := by linarith
      rw [hz] at h1
      exact hS.inj i j s t h0 (by linarith) hz
  have e1 : (fun i t => Y i t + (1 : ℝ) * (p * X i t + q * Z i t)) =
      fun i t => Y i t + p * X i t + q * Z i t := by funext i t; ring
  have e2 : (fun i t => Z i t + (1 : ℝ) * (r * X i t)) = fun i t => Z i t + r * X i t := by
    funext i t; ring
  refine ⟨by simpa only [e1, e2] using hu 1, ?_⟩
  have h := exists_isotopicB_of_coordFamily (L := L) (fun _ => X)
    (fun u i t => Y i t + u * (p * X i t + q * Z i t)) (fun u i t => Z i t + u * (r * X i t))
    (fun i => (hS.contX i).comp contDiff_snd)
    (fun i => ((hS.contY i).comp contDiff_snd).add (contDiff_fst.mul
      ((contDiff_const.mul ((hS.contX i).comp contDiff_snd)).add
        (contDiff_const.mul ((hS.contZ i).comp contDiff_snd)))))
    (fun i => ((hS.contZ i).comp contDiff_snd).add (contDiff_fst.mul
      (contDiff_const.mul ((hS.contX i).comp contDiff_snd))))
    (fun u _ => hu u) (by simpa using hL)
  simpa only [e1, e2] using h

/-- The pairs of slopes of the chords of a smooth curve with a fixed point do not fill the
plane: the complement of these pairs is dense. -/
theorem dense_compl_slopes {ι : Type*} [Finite ι] (D E F : ι → ℝ → ℝ)
    (hD : ∀ i, ContDiff ℝ ∞ (D i)) (hE : ∀ i, ContDiff ℝ ∞ (E i)) (hF : ∀ i, ContDiff ℝ ∞ (F i)) :
    Dense (⋃ i, (fun t => (E i t / D i t, F i t / D i t)) '' {t | D i t ≠ 0})ᶜ := by
  refine dense_compl_of_dimH_lt_finrank ?_
  rw [dimH_iUnion]
  refine lt_of_le_of_lt (iSup_le fun i => ?_) (by norm_num : (1 : ENNReal) < _)
  refine (dimH_image_le_of_locally_lipschitzOn fun t ht => ?_).trans
    ((dimH_mono (subset_univ _)).trans Real.dimH_univ.le)
  have h : ContDiffAt ℝ 1 (fun t => (E i t / D i t, F i t / D i t)) t :=
    (((hE i).of_le (by simp)).contDiffAt.div ((hD i).of_le (by simp)).contDiffAt ht).prodMk
      (((hF i).of_le (by simp)).contDiffAt.div ((hD i).of_le (by simp)).contDiffAt ht)
  obtain ⟨C, U, hU, hlip⟩ := h.exists_lipschitzOnWith
  exact ⟨C, U, mem_nhdsWithin_of_mem_nhds hU, hlip⟩

/-- **General position.**  Every link is isotopic to a link with coordinates `X`, `Y`, `Z` such
that on the windows `|k sin t| < 32`, `cos t > 0` the function `Y` has no critical point and takes
different values at different points, and such that the lines parallel to the `x`-axis through
these points of the link meet it nowhere else. -/
theorem exists_coords_general_position (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) :
    ∃ (k : ℝ) (X Y Z : Fin n → ℝ → ℝ), 64 ≤ k ∧ IsCoordLink X Y Z ∧ HasCoords L X Y Z ∧
      (∀ i t, InCurveWindow k 32 t → deriv (Y i) t ≠ 0) ∧
      (∀ i j s t, InCurveWindow k 32 s → InCurveWindow k 32 t → Y i s = Y j t →
        i = j ∧ ∃ m : ℤ, s - t = m * (2 * Real.pi)) ∧
      ∀ i j s t, InCurveWindow k 32 s → Y i s = Y j t → Z i s = Z j t →
        i = j ∧ ∃ m : ℤ, s - t = m * (2 * Real.pi) := by
  obtain ⟨X, Y₀, Z₀, hS₀, hL₀⟩ := exists_hasCoords L
  -- a shear making the velocities and the points at the parameter `0` distinguished by `y`
  obtain ⟨c, hc⟩ := exists_nat_quadratic_ne_zero
    (ι := Fin n ⊕ {p : Fin n × Fin n // p.1 ≠ p.2})
    (Sum.elim (fun i => deriv (Y₀ i) 0) fun p => Y₀ p.1.1 0 - Y₀ p.1.2 0)
    (Sum.elim (fun i => deriv (X i) 0) fun p => X p.1.1 0 - X p.1.2 0)
    (Sum.elim (fun i => deriv (Z₀ i) 0) fun p => Z₀ p.1.1 0 - Z₀ p.1.2 0) (by
      rintro (i | ⟨⟨i, j⟩, hij⟩)
      · by_contra h
        push Not at h
        exact hS₀.immersed i 0 h.2.1 h.1 h.2.2
      · by_contra h
        push Not at h
        exact hij (hS₀.inj i j 0 0 (sub_eq_zero.1 h.2.1) (sub_eq_zero.1 h.1)
          (sub_eq_zero.1 h.2.2)).1)
  obtain ⟨hS₁, hL₁⟩ := hasCoords_shear hS₀ hL₀ (c : ℝ) ((c : ℝ) ^ 2) 0
  set Y₁ : Fin n → ℝ → ℝ := fun i t => Y₀ i t + c * X i t + (c : ℝ) ^ 2 * Z₀ i t with hY₁
  have hZ₁ : (fun i t => Z₀ i t + 0 * X i t) = Z₀ := by funext i t; ring
  rw [hZ₁] at hS₁ hL₁
  have hdY₁ : ∀ i, deriv (Y₁ i) 0 ≠ 0 := by
    intro i
    rw [hY₁, ((((hS₀.contY i).differentiable (by simp) 0).hasDerivAt.fun_add
      (((hS₀.contX i).differentiable (by simp) 0).hasDerivAt.const_mul (c : ℝ))).fun_add
      (((hS₀.contZ i).differentiable (by simp) 0).hasDerivAt.const_mul ((c : ℝ) ^ 2))).deriv]
    exact hc (Sum.inl i)
  have hY₁ne : ∀ i j, i ≠ j → Y₁ i 0 - Y₁ j 0 ≠ 0 := by
    intro i j hij
    convert hc (Sum.inr ⟨(i, j), hij⟩) using 1
    simp only [hY₁, Sum.elim_inr]
    ring
  -- a small generic direction of projection
  obtain ⟨⟨a, b⟩, ⟨h1, h2⟩, hgen⟩ : ∃ ab : ℝ × ℝ,
      ((∀ i, deriv (Y₁ i) 0 - ab.1 * deriv (X i) 0 ≠ 0) ∧
        ∀ i j, i ≠ j → Y₁ i 0 - Y₁ j 0 - ab.1 * (X i 0 - X j 0) ≠ 0) ∧
      ab ∈ (⋃ q : Fin n × Fin n,
        (fun t => ((Y₁ q.2 t - Y₁ q.1 0) / (X q.2 t - X q.1 0),
          (Z₀ q.2 t - Z₀ q.1 0) / (X q.2 t - X q.1 0))) '' {t | X q.2 t - X q.1 0 ≠ 0})ᶜ := by
    have hev : ∀ᶠ ab : ℝ × ℝ in 𝓝 0, (∀ i, deriv (Y₁ i) 0 - ab.1 * deriv (X i) 0 ≠ 0) ∧
        ∀ i j, i ≠ j → Y₁ i 0 - Y₁ j 0 - ab.1 * (X i 0 - X j 0) ≠ 0 := by
      refine (eventually_all.2 fun i => ?_).and
        (eventually_all.2 fun i => eventually_all.2 fun j => ?_)
      · refine ContinuousAt.eventually_ne (by fun_prop) ?_
        simpa using hdY₁ i
      · by_cases hij : i = j
        · exact Eventually.of_forall fun _ h => absurd hij h
        · refine (ContinuousAt.eventually_ne (by fun_prop) ?_).mono fun _ h _ => h
          simpa using hY₁ne i j hij
    obtain ⟨U, hU, hUo, h0U⟩ := eventually_nhds_iff.1 hev
    obtain ⟨ab, hab1, hab2⟩ := (dense_compl_slopes
      (fun q : Fin n × Fin n => fun t => X q.2 t - X q.1 0)
      (fun q t => Y₁ q.2 t - Y₁ q.1 0) (fun q t => Z₀ q.2 t - Z₀ q.1 0)
      (fun q => (hS₁.contX _).sub contDiff_const) (fun q => (hS₁.contY _).sub contDiff_const)
      (fun q => (hS₁.contZ _).sub contDiff_const)).inter_open_nonempty U hUo ⟨0, h0U⟩
    exact ⟨ab, hU ab hab1, hab2⟩
  obtain ⟨hS, hLc⟩ := hasCoords_shear hS₁ hL₁ (-a) 0 (-b)
  set Y : Fin n → ℝ → ℝ := fun i t => Y₁ i t + -a * X i t + 0 * Z₀ i t with hY
  set Z : Fin n → ℝ → ℝ := fun i t => Z₀ i t + -b * X i t with hZ
  have hdY : ∀ i, deriv (Y i) 0 ≠ 0 := by
    intro i
    rw [hY, ((((hS₁.contY i).differentiable (by simp) 0).hasDerivAt.fun_add
      (((hS₁.contX i).differentiable (by simp) 0).hasDerivAt.const_mul (-a))).fun_add
      (((hS₁.contZ i).differentiable (by simp) 0).hasDerivAt.const_mul (0 : ℝ))).deriv]
    simpa [← sub_eq_add_neg] using h1 i
  have hYne : ∀ i j, i ≠ j → Y i 0 ≠ Y j 0 := by
    intro i j hij h
    refine h2 i j hij ?_
    simp only [hY] at h
    linarith
  have hline : ∀ i j t, Y i 0 = Y j t → Z i 0 = Z j t →
      i = j ∧ ∃ m : ℤ, (0 : ℝ) - t = m * (2 * Real.pi) := by
    intro i j t hy hz
    have hy' : Y₁ j t - Y₁ i 0 = a * (X j t - X i 0) := by simp only [hY] at hy; linarith
    have hz' : Z₀ j t - Z₀ i 0 = b * (X j t - X i 0) := by simp only [hZ] at hz; linarith
    by_cases hx : X j t - X i 0 = 0
    · rw [hx, mul_zero, sub_eq_zero] at hy' hz'
      exact hS₁.inj i j 0 t (sub_eq_zero.1 hx).symm hy'.symm hz'.symm
    · refine absurd ⟨(i, j), t, hx, ?_⟩ (fun h => hgen (mem_iUnion.2 h))
      show ((Y₁ j t - Y₁ i 0) / (X j t - X i 0), (Z₀ j t - Z₀ i 0) / (X j t - X i 0)) = (a, b)
      rw [hy', hz', mul_div_cancel_right₀ _ hx, mul_div_cancel_right₀ _ hx]
  -- a radius of monotonicity and separation of `Y` near the parameter `0`
  obtain ⟨η, hη, hηd⟩ : ∃ η > 0, ∀ s, |s| < η → ∀ i, deriv (Y i) s ≠ 0 := by
    have : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ i, deriv (Y i) s ≠ 0 := eventually_all.2 fun i =>
      ((hS.contY i).continuous_deriv (by simp)).continuousAt.eventually_ne (hdY i)
    obtain ⟨η, hη, h⟩ := Metric.eventually_nhds_iff.1 this
    exact ⟨η, hη, fun s hs => h (by rwa [Real.dist_0_eq_abs])⟩
  obtain ⟨δ, hδ, hδη, hδπ, hsep⟩ : ∃ δ > 0, δ ≤ η ∧ δ ≤ Real.pi ∧ ∀ i j s t, |s| < δ → |t| < δ →
      Y i s = Y j t → i = j ∧ s = t := by
    have : ∀ᶠ p in 𝓝 ((0, 0) : ℝ × ℝ), ∀ i j, i ≠ j → Y i p.1 ≠ Y j p.2 := by
      refine eventually_all.2 fun i => eventually_all.2 fun j => ?_
      by_cases hij : i = j
      · exact Eventually.of_forall fun _ h => absurd hij h
      · have hc : Continuous fun p : ℝ × ℝ => Y i p.1 - Y j p.2 :=
          ((hS.contY i).continuous.comp continuous_fst).sub
            ((hS.contY j).continuous.comp continuous_snd)
        exact (hc.continuousAt.eventually_ne (sub_ne_zero.2 (hYne i j hij))).mono
          fun _ h _ => sub_ne_zero.1 h
    obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.1 this
    refine ⟨min δ (min η Real.pi), lt_min hδ (lt_min hη Real.pi_pos),
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _),
      fun i j s t hs ht he => ?_⟩
    simp only [lt_min_iff] at hs ht
    have hij : i = j := by
      by_contra hij
      refine h (y := (s, t)) ?_ i j hij he
      simpa [Prod.dist_eq, Real.dist_0_eq_abs] using And.intro hs.1 ht.1
    subst hij
    refine ⟨rfl, ?_⟩
    by_contra hst
    rcases lt_or_gt_of_ne hst with hlt | hlt
    · obtain ⟨x, hx, hx0⟩ := exists_deriv_eq_zero hlt (hS.contY i).continuous.continuousOn he
      exact hηd x (abs_lt.2 ⟨by linarith [hx.1, neg_abs_le s], by linarith [hx.2, le_abs_self t]⟩)
        i hx0
    · obtain ⟨x, hx, hx0⟩ := exists_deriv_eq_zero hlt (hS.contY i).continuous.continuousOn he.symm
      exact hηd x (abs_lt.2 ⟨by linarith [hx.1, neg_abs_le t], by linarith [hx.2, le_abs_self s]⟩)
        i hx0
  -- a smaller radius on which the lines meet the link only once
  set S : Set ℝ := Icc (-Real.pi) Real.pi ∩ {t | δ ≤ |t|} with hSdef
  have hScomp : IsCompact S :=
    isCompact_Icc.inter_right (isClosed_le continuous_const continuous_abs)
  obtain ⟨ε, hε, hεsep⟩ : ∃ ε > 0, ∀ s, |s| < ε → ∀ t ∈ S, ∀ i j,
      (Y i s, Z i s) ≠ (Y j t, Z j t) := by
    have : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ t ∈ S, ∀ i j, (Y i s, Z i s) ≠ (Y j t, Z j t) := by
      refine hScomp.eventually_forall_of_forall_eventually fun t ht => ?_
      refine eventually_all.2 fun i => eventually_all.2 fun j => ?_
      have hc1 : Continuous fun p : ℝ × ℝ => (Y i p.1, Z i p.1) :=
        ((hS.contY i).continuous.comp continuous_fst).prodMk
          ((hS.contZ i).continuous.comp continuous_fst)
      have hc2 : Continuous fun p : ℝ × ℝ => (Y j p.2, Z j p.2) :=
        ((hS.contY j).continuous.comp continuous_snd).prodMk
          ((hS.contZ j).continuous.comp continuous_snd)
      refine (isOpen_ne_fun hc1 hc2).mem_nhds (x := ((0 : ℝ), t)) fun he => ?_
      obtain ⟨-, m, hm⟩ := hline i j t (Prod.mk.inj he).1 (Prod.mk.inj he).2
      have hπ := Real.pi_pos
      have hm1 : |(m : ℝ) * (2 * Real.pi)| ≤ Real.pi := by
        rw [← hm, zero_sub, abs_neg]; exact abs_le.2 ⟨ht.1.1, ht.1.2⟩
      have hm0 : m = 0 := by
        by_contra hm0
        have : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm0
        rw [abs_mul, abs_of_pos Real.two_pi_pos] at hm1
        nlinarith
      have hδt : δ ≤ |t| := ht.2
      rw [hm0, Int.cast_zero, zero_mul, zero_sub, neg_eq_zero] at hm
      rw [hm, abs_zero] at hδt
      linarith
    obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff.1 this
    exact ⟨ε, hε, fun s hs => h (by rwa [Real.dist_0_eq_abs])⟩
  set ρ := min ε δ with hρ
  have hρ0 : 0 < ρ := lt_min hε hδ
  set k := max 64 (Real.pi / 2 * 32 / ρ) with hk
  have hwin : ∀ t, InCurveWindow k 32 t → ∃ m : ℤ, |t - m * (2 * Real.pi)| < ρ :=
    fun t ht => ht.exists_abs_sub_lt hρ0 (by norm_num) (le_max_right _ _)
  have hpY : ∀ i (m : ℤ) t, Y i (t - m * (2 * Real.pi)) = Y i t :=
    fun i m t => (hS.perY i).sub_int_mul_eq m
  have hpZ : ∀ i (m : ℤ) t, Z i (t - m * (2 * Real.pi)) = Z i t :=
    fun i m t => (hS.perZ i).sub_int_mul_eq m
  refine ⟨k, X, Y, Z, le_max_left _ _, hS, hLc, fun i t ht => ?_,
    fun i j s t hs ht he => ?_, fun i j s t hs hy hz => ?_⟩
  · obtain ⟨m, hm⟩ := hwin t ht
    have h := hηd _ (hm.trans_le ((min_le_right _ _).trans hδη)) i
    rwa [← deriv_comp_sub_const (f := Y i) (m * (2 * Real.pi)) t, funext (hpY i m)] at h
  · obtain ⟨m, hm⟩ := hwin s hs
    obtain ⟨m', hm'⟩ := hwin t ht
    obtain ⟨hij, hst⟩ := hsep i j _ _ (hm.trans_le (min_le_right _ _))
      (hm'.trans_le (min_le_right _ _)) (by rw [hpY, hpY, he])
    refine ⟨hij, m - m', ?_⟩
    push_cast
    linarith
  · obtain ⟨m, hm⟩ := hwin s hs
    have hπ := Real.two_pi_pos
    obtain ⟨t', l, htI, ht'⟩ : ∃ (t' : ℝ) (l : ℤ), t' ∈ Icc (-Real.pi) Real.pi ∧
        t' = t - l * (2 * Real.pi) := by
      refine ⟨_, toIocDiv hπ (-Real.pi) t, ?_, rfl⟩
      rw [← zsmul_eq_mul, self_sub_toIocDiv_zsmul]
      have := toIocMod_mem_Ioc hπ (-Real.pi) t
      exact ⟨this.1.le, by linarith [this.2]⟩
    by_cases hlt : |t'| < δ
    · obtain ⟨hij, hst⟩ := hsep i j _ _ (hm.trans_le (min_le_right _ _)) hlt
        (by rw [ht', hpY, hpY, hy])
      refine ⟨hij, m - l, ?_⟩
      push_cast
      linarith
    · exact absurd (Prod.ext (by rw [ht', hpY, hpY, hy]) (by rw [ht', hpZ, hpZ, hz]))
        (hεsep _ (hm.trans_le (min_le_left _ _)) t' ⟨htI, not_lt.1 hlt⟩ i j)

end TangleB
