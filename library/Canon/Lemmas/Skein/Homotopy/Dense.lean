/-
Embedded smooth knots are dense among the loops in the interior of a three-manifold.
-/
import Canon.Lemmas.Skein.Homotopy.ChartChain
import Canon.Lemmas.Skein.Homotopy.DenseStart
import Canon.Lemmas.Skein.Homotopy.DenseStep
import Canon.Lemmas.Skein.CoreTube
import Canon.Lemmas.Skein.Fibred.Basic

/-!
# Embedded smooth knots are dense

Let `M` be a smooth manifold of dimension three, possibly with boundary, `γ` a loop through
interior points of `M`, and `N` an open set of loops (for the compact-open topology) containing
`γ`.  Then `N` contains an embedded smooth knot, a core system with one curve, which moreover
misses finitely many given smooth curves (`Skein.Homotopy.exists_knot_mem_forall_ne`,
`Skein.Homotopy.exists_knot_mem_of_isOpen`).

The proof cuts the circle into `m` equal arcs each of which `γ` maps into the domain of a chart
onto the whole of `ℝ³`, in such a way that every loop doing the same lies in `N`
(`Skein.Homotopy.exists_chart_chain`); joins the junction points by segments of the charts into a
smooth closed curve which is stationary near the junctions (`Skein.Homotopy.exists_start_loop`);
and perturbs this curve generically inside one chart at a time, over periodic windows which
cover the circle (`Skein.Homotopy.exists_perturb_step`, `Skein.Homotopy.exists_perturb_windows`).
A parameter is good (immersed, not a double point, off the given curves) from the first window
containing it on.
-/

open Set Filter Topology Module
open scoped Manifold ContDiff

noncomputable section

namespace Skein.Homotopy

/-! ### Periodic windows -/

/-- The window function does not vanish exactly where the cosine exceeds its threshold. -/
theorem windowBump_ne_zero_iff {s₀ δ s : ℝ} :
    CoreTube.windowBump s₀ δ s ≠ 0 ↔
      Real.cos (2 * Real.pi * δ) < Real.cos (2 * Real.pi * (s - s₀)) :=
  ⟨fun h => by_contra fun hlt => h (CoreTube.windowBump_eq_zero (not_lt.1 hlt)),
    fun h => (CoreTube.windowBump_pos h).ne'⟩

/-- On the closure of the set where the window function does not vanish the cosine is at least
its threshold. -/
theorem closure_windowBump_ne_zero_subset (s₀ δ : ℝ) :
    closure {s | CoreTube.windowBump s₀ δ s ≠ 0} ⊆
      {s | Real.cos (2 * Real.pi * δ) ≤ Real.cos (2 * Real.pi * (s - s₀))} :=
  closure_minimal (fun _ hs => (windowBump_ne_zero_iff.1 hs).le)
    (isClosed_le continuous_const (by fun_prop))

/-- A point within `δ ≤ 1/2` of an integer is above the threshold of a window of half-width
`δ`. -/
theorem cos_lt_cos_of_abs_sub_intCast_lt {δ x : ℝ} (hδ : δ ≤ 1 / 2) (k : ℤ)
    (h : |x - k| < δ) : Real.cos (2 * Real.pi * δ) < Real.cos (2 * Real.pi * x) := by
  have hpi := Real.pi_pos
  have h1 : Real.cos (2 * Real.pi * x) = Real.cos (2 * Real.pi * |x - k|) := by
    have e1 : 2 * Real.pi * |x - k| = |2 * Real.pi * (x - k)| := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
    rw [e1, Real.cos_abs, show 2 * Real.pi * (x - k) = 2 * Real.pi * x - k * (2 * Real.pi) by ring,
      Real.cos_sub_int_mul_two_pi]
  rw [h1]
  exact Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) (by nlinarith) (by nlinarith)

/-- Two parameters at which `cos (2πx)` is positive and `sin (2πx)` takes the same value differ
by an integer. -/
theorem exists_int_eq_add_of_sin_eq {x y : ℝ} (hx : 0 < Real.cos (2 * Real.pi * x))
    (hy : 0 < Real.cos (2 * Real.pi * y))
    (h : Real.sin (2 * Real.pi * x) = Real.sin (2 * Real.pi * y)) : ∃ k : ℤ, y = x + k := by
  have hpi := Real.pi_pos
  obtain ⟨k, hk | hk⟩ := Real.sin_eq_sin_iff.1 h
  · refine ⟨k, ?_⟩
    have h1 : 2 * Real.pi * (y - x - k) = 0 := by linarith
    have h2 := (mul_eq_zero.1 h1).resolve_left (by positivity)
    linarith
  · exfalso
    have h1 : Real.cos (2 * Real.pi * y) = -Real.cos (2 * Real.pi * x) := by
      rw [hk, show (2 * (k : ℝ) + 1) * Real.pi - 2 * Real.pi * x =
        (Real.pi - 2 * Real.pi * x) + k * (2 * Real.pi) by ring, Real.cos_add_int_mul_two_pi,
        Real.cos_pi_sub]
    linarith

/-- The velocity of the function `t ↦ sin (2π (t - s₀))`. -/
theorem hasDerivAt_sin_two_pi_mul_sub (s₀ t : ℝ) :
    HasDerivAt (fun t => Real.sin (2 * Real.pi * (t - s₀)))
      (2 * Real.pi * Real.cos (2 * Real.pi * (t - s₀))) t := by
  have h := (Real.hasDerivAt_sin (2 * Real.pi * (t - s₀))).comp t
    (((hasDerivAt_id' t).sub_const s₀).const_mul (2 * Real.pi))
  have e : Real.cos (2 * Real.pi * (t - s₀)) * (2 * Real.pi * 1) =
      2 * Real.pi * Real.cos (2 * Real.pi * (t - s₀)) := by ring
  rw [e] at h
  exact h

/-- The windows of half-width `3 / (4 m)` about the points `(a + 1/2) / m`, `a < m`, cover the
line modulo the integers. -/
theorem exists_windowBump_ne_zero {m : ℕ} (hm : 3 ≤ m) (t : ℝ) :
    ∃ a : Fin m, CoreTube.windowBump (((a : ℕ) + 1 / 2) / m) (3 / (4 * m)) t ≠ 0 := by
  have hm3 : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  have hx0 : 0 ≤ Int.fract t := Int.fract_nonneg t
  have hx1 : Int.fract t < 1 := Int.fract_lt_one t
  have hxt : Int.fract t = t - ⌊t⌋ := rfl
  set j : ℕ := ⌊(m : ℝ) * Int.fract t⌋₊ with hj
  have hj1 : (j : ℝ) ≤ m * Int.fract t := Nat.floor_le (by positivity)
  have hj2 : (m : ℝ) * Int.fract t < j + 1 := Nat.lt_floor_add_one _
  have hjm : j < m := by
    have h1 : (j : ℝ) < m := by nlinarith
    exact_mod_cast h1
  refine ⟨⟨j, hjm⟩, windowBump_ne_zero_iff.2
    (cos_lt_cos_of_abs_sub_intCast_lt (δ := 3 / (4 * m)) ?_ ⌊t⌋ ?_)⟩
  · rw [div_le_iff₀ (by positivity)]
    linarith
  · have e1 : t - ((j : ℝ) + 1 / 2) / m - ⌊t⌋ = (m * Int.fract t - j - 1 / 2) / m := by
      rw [hxt]
      field_simp
      ring
    have e2 : (3 : ℝ) / (4 * m) = 3 / 4 / m := by
      field_simp
    rw [show ((⟨j, hjm⟩ : Fin m) : ℕ) = j from rfl, e1, e2, abs_div, abs_of_pos hm0,
      div_lt_div_iff_of_pos_right hm0, abs_lt]
    constructor <;> linarith

/-! ### Closed curves and loops -/

/-- A continuous curve of period one is traced by a loop. -/
theorem exists_loop_of_periodic {X : Type*} [TopologicalSpace X] {k : ℝ → X}
    (hk : Continuous k) (hk1 : ∀ t, k (t + 1) = k t) :
    ∃ κ : C(Circle, X), ∀ s, κ (Circle.exp (2 * Real.pi * s)) = k s := by
  have hp : Function.Periodic k 1 := hk1
  have hc : Continuous (hp.lift : AddCircle (1 : ℝ) → X) := continuous_quot_lift _ hk
  refine ⟨⟨hp.lift ∘ (AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0)).symm,
    hc.comp (Homeomorph.continuous _)⟩, fun s => ?_⟩
  have e : Circle.exp (2 * Real.pi * s) =
      AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0) (s : AddCircle (1 : ℝ)) := by
    rw [AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk, div_one]
  change hp.lift ((AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0)).symm
    (Circle.exp (2 * Real.pi * s))) = k s
  rw [e, Homeomorph.symm_apply_apply]
  rfl

/-! ### Perturbing the windows -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

omit [TopologicalSpace M] in
/-- A curve of period one which maps the closed interval of half-width `3 / (4 m)` about
`(a + 1/2) / m` into a set `S` maps all parameters of the closed periodic window there into
`S`. -/
theorem mem_of_cos_le {m : ℕ} (hm3 : 3 ≤ m) {S : Set M} {c : ℝ → M}
    (hc1 : ∀ t, c (t + 1) = c t) (a : ℕ)
    (hca : ∀ t ∈ Icc (((a : ℝ) - 1 / 4) / m) (((a : ℝ) + 5 / 4) / m), c t ∈ S) {t : ℝ}
    (ht : Real.cos (2 * Real.pi * (3 / (4 * m))) ≤
      Real.cos (2 * Real.pi * (t - ((a : ℝ) + 1 / 2) / m))) : c t ∈ S := by
  have hm3' : (3 : ℝ) ≤ m := by exact_mod_cast hm3
  have hm0 : (0 : ℝ) < m := by linarith
  have hh0 : (0 : ℝ) < 3 / (4 * m) := by positivity
  have hh2 : (3 : ℝ) / (4 * m) ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  obtain ⟨k, hk⟩ := CoreTube.exists_int_abs_sub_le_of_cos_le hh0 hh2 ht
  rw [abs_le] at hk
  have e1 : ((a : ℝ) + 1 / 2) / m - 3 / (4 * m) = ((a : ℝ) - 1 / 4) / m := by
    field_simp
    ring
  have e2 : ((a : ℝ) + 1 / 2) / m + 3 / (4 * m) = ((a : ℝ) + 5 / 4) / m := by
    field_simp
    ring
  have h1 : c (t - k) ∈ S := hca _ ⟨by linarith, by linarith⟩
  have h2 : c (t - k) = c t := by
    have h3 := (show Function.Periodic c 1 from hc1).sub_int_mul_eq k (x := t)
    rwa [mul_one] at h3
  rwa [h2] at h1

/-- **Perturbing the windows.**  Let `m ≥ 3`, let `e j` be smooth charts of a manifold of
dimension three onto the whole of `V`, and let `c₀` be a smooth closed curve which maps the
closed window of half-width `3 / (4 m)` about `(a + 1/2) / m` into the domain of `e a`, for
every `a < m`.  Let `A` be a set of windows.  Then there is a smooth closed curve `k` with the
same property which is good, with respect to finitely many given smooth curves, on all windows
of `A`, and which at the parameters outside the windows of `A` agrees with `c₀` and is immersed
if `c₀` is. -/
theorem exists_perturb_windows {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (hV : 2 < finrank ℝ V) {m : ℕ} (hm3 : 3 ≤ m)
    {e : ℤ → OpenPartialHomeomorph M V}
    (hechart : ∀ j, (e j).target = univ ∧ ContMDiffOn I 𝓘(ℝ, V) ∞ (e j) (e j).source ∧
      ContMDiff 𝓘(ℝ, V) I ∞ (e j).symm)
    {c₀ : ℝ → M} (hc₀ : ContMDiff 𝓘(ℝ, ℝ) I ∞ c₀) (hc₀1 : ∀ t, c₀ (t + 1) = c₀ t)
    (hc₀e : ∀ a : Fin m, ∀ t ∈ Icc ((((a : ℕ) : ℝ) - 1 / 4) / m) ((((a : ℕ) : ℝ) + 5 / 4) / m),
      c₀ t ∈ (e (a : ℕ)).source)
    {n : ℕ} (f : Fin n → ℝ → M) (hf : ∀ j, ContMDiff 𝓘(ℝ, ℝ) I ∞ (f j)) (A : Fin m → Prop) :
    ∃ k : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) I ∞ k ∧ (∀ t, k (t + 1) = k t) ∧
      (∀ a : Fin m, ∀ t ∈ Icc ((((a : ℕ) : ℝ) - 1 / 4) / m) ((((a : ℕ) : ℝ) + 5 / 4) / m),
        k t ∈ (e (a : ℕ)).source) ∧
      (∀ a, A a → ∀ t,
        CoreTube.windowBump ((((a : ℕ) : ℝ) + 1 / 2) / m) (3 / (4 * m)) t ≠ 0 →
          IsGoodAt I f k t) ∧
      ∀ t, (∀ a, A a →
          CoreTube.windowBump ((((a : ℕ) : ℝ) + 1 / 2) / m) (3 / (4 * m)) t = 0) →
        k t = c₀ t ∧ (Function.Injective (mfderiv 𝓘(ℝ, ℝ) I c₀ t) →
          Function.Injective (mfderiv 𝓘(ℝ, ℝ) I k t)) := by
  classical
  have hm3' : (3 : ℝ) ≤ m := by exact_mod_cast hm3
  have hm0 : (0 : ℝ) < m := by linarith
  set h : ℝ := 3 / (4 * m) with hhdef
  have hh4 : h ≤ 1 / 4 := by
    rw [hhdef, div_le_iff₀ (by positivity)]
    linarith
  have hh0 : 0 < h := by positivity
  set τ : ℕ → ℝ := fun a => ((a : ℝ) + 1 / 2) / m with hτdef
  have hcos0 : 0 ≤ Real.cos (2 * Real.pi * h) :=
    Real.cos_nonneg_of_mem_Icc ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
  -- the induction over the windows
  have key : ∀ i : ℕ, i ≤ m → ∃ c : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) I ∞ c ∧ (∀ t, c (t + 1) = c t) ∧
      (∀ a : Fin m, ∀ t ∈ Icc ((((a : ℕ) : ℝ) - 1 / 4) / m) ((((a : ℕ) : ℝ) + 5 / 4) / m),
        c t ∈ (e (a : ℕ)).source) ∧
      (∀ a : Fin m, A a → (a : ℕ) < i → ∀ t, CoreTube.windowBump (τ a) h t ≠ 0 →
        IsGoodAt I f c t) ∧
      ∀ t, (∀ a : Fin m, A a → (a : ℕ) < i → CoreTube.windowBump (τ a) h t = 0) →
        c t = c₀ t ∧ (Function.Injective (mfderiv 𝓘(ℝ, ℝ) I c₀ t) →
          Function.Injective (mfderiv 𝓘(ℝ, ℝ) I c t)) := by
    intro i
    induction i with
    | zero =>
      intro _
      exact ⟨c₀, hc₀, hc₀1, hc₀e, fun a _ ha => absurd ha (Nat.not_lt_zero _),
        fun t _ => ⟨rfl, id⟩⟩
    | succ i ih =>
      intro hi
      obtain ⟨c, hc, hc1, hce, hcg, hck⟩ := ih (by omega)
      have him : i < m := by omega
      by_cases hA : A ⟨i, him⟩
      · obtain ⟨hei1, hei2, hei3⟩ := hechart (i : ℕ)
        obtain ⟨c', hc', hc'1, hc'e, hc'g, hc'g', hc'k, hc'k'⟩ :=
          exists_perturb_step (I := I) (f := f)
          (e := e (i : ℕ)) (c := c) (ρ := CoreTube.windowBump (τ i) h)
          (lam := fun t => Real.sin (2 * Real.pi * (t - τ i)))
          (K := fun a : Fin m => Icc ((((a : ℕ) : ℝ) - 1 / 4) / m) ((((a : ℕ) : ℝ) + 5 / 4) / m))
          (U := fun a : Fin m => (e (a : ℕ)).source)
          hV hei2 hei3 hei1 hc hc1 (CoreTube.contDiff_windowBump _ _)
          (Real.contDiff_sin.comp (by fun_prop)) (CoreTube.windowBump_nonneg _ _)
          (CoreTube.windowBump_add_one _ _)
          (fun t => by
            rw [show 2 * Real.pi * (t + 1 - τ i) = 2 * Real.pi * (t - τ i) + 2 * Real.pi by ring,
              Real.sin_add_two_pi])
          (fun t ht => by
            rw [(hasDerivAt_sin_two_pi_mul_sub (τ i) t).deriv]
            have h1 := windowBump_ne_zero_iff.1 ht
            have hpi := Real.pi_pos
            have h2 : 0 < Real.cos (2 * Real.pi * (t - τ i)) := lt_of_le_of_lt hcos0 h1
            positivity)
          (fun t t' ht ht' hs => by
            have h1 := lt_of_le_of_lt hcos0 (windowBump_ne_zero_iff.1 ht)
            have h2 := lt_of_le_of_lt hcos0 (windowBump_ne_zero_iff.1 ht')
            obtain ⟨k, hk⟩ := exists_int_eq_add_of_sin_eq h1 h2 hs
            exact ⟨k, by linarith⟩)
          (fun t ht => mem_of_cos_le hm3 hc1 i (hce ⟨i, him⟩)
            (closure_windowBump_ne_zero_subset _ _ ht))
          hf (fun a => isCompact_Icc) (fun a => (e (a : ℕ)).open_source) hce
        refine ⟨c', hc', hc'1, hc'e, fun a haA ha t ht => ?_, fun t ht => ?_⟩
        · rcases Nat.lt_succ_iff_lt_or_eq.1 ha with ha' | ha'
          · exact hc'g' t (hcg a haA ha' t ht)
          · rw [ha'] at ht
            exact hc'g t ht
        · have hti : CoreTube.windowBump (τ i) h t = 0 := ht ⟨i, him⟩ hA (Nat.lt_succ_self i)
          obtain ⟨h1, h2⟩ := hck t fun a haA ha => ht a haA (Nat.lt_succ_of_lt ha)
          exact ⟨(hc'k t hti).trans h1, fun h3 => hc'k' t hti (h2 h3)⟩
      · refine ⟨c, hc, hc1, hce, fun a haA ha t ht => ?_, fun t ht => ?_⟩
        · rcases Nat.lt_succ_iff_lt_or_eq.1 ha with ha' | ha'
          · exact hcg a haA ha' t ht
          · exact absurd (show A ⟨i, him⟩ from (Fin.ext ha' : a = ⟨i, him⟩) ▸ haA) hA
        · exact hck t fun a haA ha => ht a haA (Nat.lt_succ_of_lt ha)
  obtain ⟨k, hk, hk1, hke, hkg, hkk⟩ := key m le_rfl
  exact ⟨k, hk, hk1, hke, fun a haA t ht => hkg a haA a.2 t ht,
    fun t ht => hkk t fun a haA _ => ht a haA⟩

/-! ### Density -/

variable [IsManifold I ∞ M]

/-- **Embedded smooth knots are dense.**  Let `γ` be a loop through interior points of a smooth
manifold `M` of dimension three, `N` an open set of loops containing `γ`, and `f j` finitely many
smooth curves in `M`.  Then there is a smooth closed curve `k` of period one, immersed, without
double points and through interior points (a core system with one curve), which is traced by a
loop `κ` of `N` and meets none of the curves `f j`. -/
theorem exists_knot_mem_forall_ne (hE : finrank ℝ E = 3) (γ : C(Circle, M))
    (hγ : ∀ z, I.IsInteriorPoint (γ z)) {N : Set C(Circle, M)} (hN : IsOpen N) (hγN : γ ∈ N)
    {n : ℕ} (f : Fin n → ℝ → M) (hf : ∀ j, ContMDiff 𝓘(ℝ, ℝ) I ∞ (f j)) :
    ∃ (k : ℝ → M) (κ : C(Circle, M)), Fibred.IsCoreSystem I (fun _ : Fin 1 => k) ∧
      (∀ s, κ (Circle.exp (2 * Real.pi * s)) = k s) ∧ κ ∈ N ∧ ∀ j s t, k t ≠ f j s := by
  have hEfin : FiniteDimensional ℝ E := .of_finrank_pos (by omega)
  have hVE : finrank ℝ (EuclideanSpace ℝ (Fin 3)) = finrank ℝ E := by
    rw [finrank_euclideanSpace, Fintype.card_fin, hE]
  have hV : 2 < finrank ℝ (EuclideanSpace ℝ (Fin 3)) := by
    rw [finrank_euclideanSpace, Fintype.card_fin]
    norm_num
  obtain ⟨m, e, hm3, -, hem, hechart, hγe, hNe⟩ :=
    exists_chart_chain (ContinuousLinearEquiv.ofFinrankEq hVE) γ hγ (hN.mem_nhds hγN) 0
  have hm : 0 < m := by omega
  have hm3' : (3 : ℝ) ≤ m := by exact_mod_cast hm3
  have hm0 : (0 : ℝ) < m := by linarith
  -- the junction points and the first curve
  set u : ℤ → M := fun j => γ (Circle.exp (2 * Real.pi * ((j : ℝ) / m))) with hudef
  have hum : ∀ j, u (j + m) = u j := fun j => by
    simp only [hudef]
    rw [show (((j + (m : ℤ) : ℤ) : ℝ)) / m = (j : ℝ) / m + ((1 : ℤ) : ℝ) by
      push_cast
      field_simp, exp_two_pi_mul_add_intCast]
  have hu : ∀ j, u j ∈ (e j).source := fun j =>
    hγe j _ ⟨div_le_div_of_nonneg_right (by linarith) hm0.le,
      div_le_div_of_nonneg_right (by linarith) hm0.le⟩
  have hu' : ∀ j, u (j + 1) ∈ (e j).source := fun j => by
    have h := hγe j (((j : ℝ) + 1) / m) ⟨div_le_div_of_nonneg_right (by linarith) hm0.le,
      div_le_div_of_nonneg_right (by linarith) hm0.le⟩
    simpa only [hudef, Int.cast_add, Int.cast_one] using h
  obtain ⟨c₀, hc₀, hc₀1, hc₀e, -, -⟩ := exists_start_loop (I := I) (J := fun j _ => u j) hm hem
    (fun j => (hechart j).1) (fun j => (hechart j).2.1) (fun j => (hechart j).2.2.1)
    (fun j _ => hum j) (fun _ _ _ _ => contMDiffAt_const) (fun j _ _ _ => hu j)
    (fun j _ _ _ => hu' j)
  -- all windows are perturbed
  obtain ⟨k, hk, hk1, hke, hkg, -⟩ := exists_perturb_windows (I := I) hV hm3
    (fun j => ⟨(hechart j).1, (hechart j).2.1, (hechart j).2.2.1⟩) hc₀ hc₀1
    (fun a t ht => hc₀e (a : ℕ) t (by simpa only [Int.cast_natCast] using ht)) f hf
    (fun _ => True)
  have hgood : ∀ t, IsGoodAt I f k t := fun t => by
    obtain ⟨a, ha⟩ := exists_windowBump_ne_zero hm3 t
    exact hkg a trivial t ha
  obtain ⟨κ, hκ⟩ := exists_loop_of_periodic hk.continuous hk1
  refine ⟨k, κ, ⟨fun _ => hk, fun _ => hk1, fun _ s => (hgood s).1, fun i j s s' hss' =>
    ⟨Subsingleton.elim i j, (hgood s).2.2 s' hss'⟩, fun _ s => ?_⟩, hκ, ?_,
    fun j s t => (hgood t).2.1 j s⟩
  · obtain ⟨a, ha⟩ := exists_windowBump_ne_zero hm3 s
    exact (hechart (a : ℕ)).2.2.2 _
      (mem_of_cos_le hm3 hk1 a (hke a) (windowBump_ne_zero_iff.1 ha).le)
  · refine hNe κ fun j hj0 hjm t ht => ?_
    rw [hκ]
    obtain ⟨a, rfl⟩ := Int.eq_ofNat_of_zero_le hj0
    have ham : a < m := by exact_mod_cast hjm
    have h1 := hke ⟨a, ham⟩ t
    have e1 : ((a : ℝ) - 1 / 4) / m ≤ (a : ℝ) / m :=
      div_le_div_of_nonneg_right (by linarith) hm0.le
    have e2 : ((a : ℝ) + 1) / m ≤ ((a : ℝ) + 5 / 4) / m :=
      div_le_div_of_nonneg_right (by linarith) hm0.le
    have ht' : (a : ℝ) / m ≤ t ∧ t ≤ ((a : ℝ) + 1) / m := by
      simpa only [Int.cast_natCast, mem_Icc] using ht
    exact h1 ⟨e1.trans ht'.1, ht'.2.trans e2⟩

/-- **Embedded smooth knots are dense**, in the form used for closed curves: near every loop `γ`
through interior points of a smooth manifold of dimension three there is an embedded smooth knot
`k`, traced by a loop `κ` of the given open set `N`, which does not meet the arcs `f j [0, 1]` of
finitely many given smooth curves. -/
theorem exists_knot_mem_of_isOpen (hE : finrank ℝ E = 3) (γ : C(Circle, M))
    (hγ : ∀ z, I.IsInteriorPoint (γ z)) {N : Set C(Circle, M)} (hN : IsOpen N) (hγN : γ ∈ N)
    {n : ℕ} (f : Fin n → ℝ → M) (hf : ∀ j, ContMDiff 𝓘(ℝ, ℝ) I ∞ (f j)) :
    ∃ (k : ℝ → M) (κ : C(Circle, M)), Fibred.IsCoreSystem I (fun _ : Fin 1 => k) ∧
      (∀ s, κ (Circle.exp (2 * Real.pi * s)) = k s) ∧ κ ∈ N ∧
      ∀ j, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t, k t ≠ f j s := by
  obtain ⟨k, κ, hk, hκ, hκN, hmiss⟩ := exists_knot_mem_forall_ne hE γ hγ hN hγN f hf
  exact ⟨k, κ, hk, hκ, hκN, fun j s _ t => hmiss j s t⟩

end Skein.Homotopy
