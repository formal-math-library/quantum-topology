import Canon.Lemmas.Analysis.MonotoneInterpolation
import Canon.Lemmas.Links3.Proofs.Tangle.BoundarySign
import Canon.Lemmas.Tangle.Ext
import Canon.Published3.Tangle.Oriented

/-!
# A tangle in the slab as an oriented tangle in a box

The tangles `Canon.Tangle n m` lie in the slab `ℝ² × [0, 1]`. A compression of the plane to the
rectangle `(0, w) × (-1, 1)`, where `w` is one more than the larger of `n` and `m`, carries the slab
into the box of the official tangles `Published3.OrientedTangle n m`. It keeps the heights and the
end points.

## Main definitions

* `Published3.Links.Slab.chart n m`: the compression of space.
* `Published3.Links.Slab.place`: the image of a tangle under an embedding of the slab in a box.
* `Published3.Links.Slab.toOriented`: the oriented tangle in a box.

## Main results

* `Published3.Links.Slab.toOriented_reverseComponents`: the two reversals of components agree.
-/

noncomputable section

open Set Function MonotoneInterpolation
open scoped ContDiff

namespace Published3.Links.Slab

/-! ### Compression of the line -/

/-- The line is mapped onto the interval `(a, b)` by a smooth function with positive derivative that
is the identity on a given closed subinterval. -/
theorem exists_compression {a a' b' b : ℝ} (ha : a < a') (hab : a' ≤ b') (hb : b' < b) :
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ (∀ t, 0 < deriv f t) ∧ (∀ t ∈ Icc a' b', f t = t) ∧
      range f = Ioo a b := by
  obtain ⟨m, hm, hm'⟩ := exists_between ha
  obtain ⟨l, hl, hl'⟩ := exists_between hb
  have h₀ : ∀ t, HasDerivAt (fun t => a + (m - a) * Real.exp (t - a'))
      ((m - a) * Real.exp (t - a')) t := fun t => by
    simpa using ((((hasDerivAt_id t).sub_const a').exp).const_mul (m - a)).const_add a
  have h₁ : ∀ t, HasDerivAt (fun t => b - (b - l) * Real.exp (b' - t))
      ((b - l) * Real.exp (b' - t)) t := fun t => by
    simpa using ((((hasDerivAt_id t).const_sub b').exp).const_mul (b - l)).const_sub b
  have e₀ : ∀ t, 0 < (m - a) * Real.exp (t - a') := fun t =>
    mul_pos (by linarith) (Real.exp_pos _)
  have e₁ : ∀ t, 0 < (b - l) * Real.exp (b' - t) := fun t =>
    mul_pos (by linarith) (Real.exp_pos _)
  obtain ⟨φ, hφ, hφd, hφl, hφr⟩ := exists_contDiff_deriv_pos_of_le hm' isOpen_univ isOpen_univ
    (subset_univ _) (subset_univ _) (f₀ := fun t => a + (m - a) * Real.exp (t - a')) (f₁ := id)
    (by fun_prop) contDiff_id.contDiffOn (fun t _ => by rw [(h₀ t).deriv]; exact e₀ t)
    (fun t _ => by simp) fun t ht => by
      have : Real.exp (t - a') ≤ 1 := Real.exp_le_one_iff.2 (by linarith [ht.2])
      simp only [id]
      nlinarith [ht.1]
  obtain ⟨f, hf, hfd, hfl, hfr⟩ := exists_contDiff_deriv_pos_of_le hl isOpen_univ isOpen_univ
    (subset_univ _) (subset_univ _) (f₀ := φ) (f₁ := fun t => b - (b - l) * Real.exp (b' - t))
    hφ.contDiffOn (by fun_prop) (fun t _ => hφd t)
    (fun t _ => by rw [(h₁ t).deriv]; exact e₁ t) fun t ht => by
      have : Real.exp (b' - t) ≤ 1 := Real.exp_le_one_iff.2 (by linarith [ht.1])
      rw [hφr t (hab.trans ht.1), id]
      nlinarith [ht.2]
  have hlow : ∀ t ≤ m, f t = a + (m - a) * Real.exp (t - a') := fun t ht => by
    rw [hfl t (by linarith), hφl t ht]
  have hmono := strictMono_of_deriv_pos hfd
  refine ⟨f, hf, hfd, fun t ht => by rw [hfl t ht.2, hφr t ht.1, id],
    Subset.antisymm (range_subset_iff.2 fun t => ⟨?_, ?_⟩) fun y hy => ?_⟩
  · have h := hmono.monotone (min_le_left t m)
    rw [hlow _ (min_le_right t m)] at h
    linarith [e₀ (min t m)]
  · have h := hmono.monotone (le_max_left t l)
    rw [hfr _ (le_max_right t l)] at h
    linarith [e₁ (max t l)]
  · have key : ∀ {c d : ℝ}, 0 < c → 0 < d → ∃ s : ℝ, ∀ u ≤ s, c * Real.exp u ≤ d := by
      refine fun {c d} hc hd => ⟨Real.log (d / c), fun u hu => ?_⟩
      have := (Real.le_log_iff_exp_le (div_pos hd hc)).1 hu
      rwa [le_div_iff₀' hc] at this
    obtain ⟨s, hs⟩ := key (sub_pos.2 hm) (sub_pos.2 hy.1)
    obtain ⟨r, hr⟩ := key (sub_pos.2 hl') (sub_pos.2 hy.2)
    refine mem_range_of_exists_le_of_exists_ge hf.continuous ⟨min m (s + a'), ?_⟩
      ⟨max l (b' - r), ?_⟩
    · rw [hlow _ (min_le_left _ _)]
      linarith [hs (min m (s + a') - a') (by linarith [min_le_right m (s + a')])]
    · rw [hfr _ (le_max_left _ _)]
      linarith [hr (b' - max l (b' - r)) (by linarith [le_max_right l (b' - r)])]

/-- A compression of the line to the interval `(a, b)` that is the identity on `[a', b']`. -/
def compression {a a' b' b : ℝ} (ha : a < a') (hab : a' ≤ b') (hb : b' < b) : ℝ → ℝ :=
  (exists_compression ha hab hb).choose

/-- The defining properties of the compression. -/
theorem compression_spec {a a' b' b : ℝ} (ha : a < a') (hab : a' ≤ b') (hb : b' < b) :
    ContDiff ℝ ∞ (compression ha hab hb) ∧ (∀ t, 0 < deriv (compression ha hab hb) t) ∧
      (∀ t ∈ Icc a' b', compression ha hab hb t = t) ∧
        range (compression ha hab hb) = Ioo a b :=
  (exists_compression ha hab hb).choose_spec

/-! ### The chart -/

/-- The compression of the `x`-axis to the interval `(0, w)`, for `w` one more than the larger of
`n` and `m`. It fixes the numbers between `1 / 2` and `w - 1 / 2`. -/
def chartX (n m : ℕ) : ℝ → ℝ :=
  compression (a := 0) (a' := 1 / 2) (b' := max (n : ℝ) m + 1 / 2) (b := max (n : ℝ) m + 1)
    (by norm_num) (by simp) (by linarith)

/-- The compression of the `y`-axis to the interval `(-1, 1)`. It fixes `0`. -/
def chartY : ℝ → ℝ :=
  compression (a := -1) (a' := 0) (b' := 0) (b := 1) (by norm_num) le_rfl (by norm_num)

/-- The properties of the compression of the `x`-axis. -/
theorem chartX_spec (n m : ℕ) : ContDiff ℝ ∞ (chartX n m) ∧ (∀ t, 0 < deriv (chartX n m) t) ∧
    (∀ t ∈ Icc (1 / 2) (max (n : ℝ) m + 1 / 2), chartX n m t = t) ∧
      range (chartX n m) = Ioo 0 (max (n : ℝ) m + 1) :=
  compression_spec _ _ _

/-- The properties of the compression of the `y`-axis. -/
theorem chartY_spec : ContDiff ℝ ∞ chartY ∧ (∀ t, 0 < deriv chartY t) ∧
    (∀ t ∈ Icc (0 : ℝ) 0, chartY t = t) ∧ range chartY = Ioo (-1) 1 :=
  compression_spec _ _ _

/-- The compression of space: it compresses the plane to the rectangle `(0, w) × (-1, 1)`, for `w`
one more than the larger of `n` and `m`, and keeps the heights. -/
def chart (n m : ℕ) (p : EuclideanSpace ℝ (Fin 3)) : ℝ × ℝ × ℝ :=
  (chartX n m (p 0), chartY (p 1), p 2)

/-- The inverse of the compression. -/
def chartInv (n m : ℕ) (q : ℝ × ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[invFun (chartX n m) q.1, invFun chartY q.2.1, q.2.2]

/-- The compressed space. -/
def region (n m : ℕ) : Set (ℝ × ℝ × ℝ) :=
  {q | q.1 ∈ Ioo 0 (max (n : ℝ) m + 1) ∧ q.2.1 ∈ Ioo (-1 : ℝ) 1}

variable {n m : ℕ}

/-- The compression is smooth. -/
theorem contDiff_chart : ContDiff ℝ ∞ (chart n m) := by
  have h : ∀ i : Fin 3, ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => p i := fun i => by fun_prop
  exact ((chartX_spec n m).1.comp (h 0)).prodMk ((chartY_spec.1.comp (h 1)).prodMk (h 2))

/-- The inverse takes a compressed point back. -/
theorem chartInv_chart (p : EuclideanSpace ℝ (Fin 3)) : chartInv n m (chart n m p) = p := by
  ext i
  fin_cases i
  exacts [invFun_apply (chartX_spec n m).2.1 _, invFun_apply chartY_spec.2.1 _, rfl]

/-- The compression is injective. -/
theorem chart_injective : Injective (chart n m) :=
  LeftInverse.injective chartInv_chart

/-- The compression maps into the compressed space. -/
theorem chart_mem_region (p : EuclideanSpace ℝ (Fin 3)) : chart n m p ∈ region n m := by
  refine ⟨?_, ?_⟩
  · rw [← (chartX_spec n m).2.2.2]
    exact mem_range_self _
  · rw [← chartY_spec.2.2.2]
    exact mem_range_self _

/-- Every point of the compressed space is the image of its inverse. -/
theorem chart_chartInv {q : ℝ × ℝ × ℝ} (hq : q ∈ region n m) : chart n m (chartInv n m q) = q := by
  obtain ⟨h0, h1⟩ := hq
  rw [← (chartX_spec n m).2.2.2] at h0
  rw [← chartY_spec.2.2.2] at h1
  exact Prod.ext (apply_invFun h0) (Prod.ext (apply_invFun h1) rfl)

/-- The compressed space is open. -/
theorem isOpen_region : IsOpen (region n m) :=
  (isOpen_Ioo.preimage continuous_fst).inter
    (isOpen_Ioo.preimage (continuous_fst.comp continuous_snd))

/-- The inverse of the compression is smooth on the compressed space. -/
theorem contDiffAt_chartInv {q : ℝ × ℝ × ℝ} (hq : q ∈ region n m) :
    ContDiffAt ℝ ∞ (chartInv n m) q := by
  obtain ⟨h0, h1⟩ := hq
  rw [← (chartX_spec n m).2.2.2] at h0
  rw [← chartY_spec.2.2.2] at h1
  refine contDiffAt_euclidean.2 fun i => ?_
  fin_cases i
  · exact (contDiffAt_invFun (chartX_spec n m).1 (chartX_spec n m).2.1 h0).comp q contDiffAt_fst
  · exact (contDiffAt_invFun chartY_spec.1 chartY_spec.2.1 h1).comp q
      (contDiffAt_fst.comp q contDiffAt_snd)
  · exact contDiffAt_snd.comp q contDiffAt_snd

/-- The compression keeps the end points in place. -/
theorem chart_tangleBoundaryPoint (k : Fin n ⊕ Fin m) :
    chart n m (Canon.tangleBoundaryPoint k) =
      Sum.elim (fun i : Fin n => ((i : ℝ) + 1, (0 : ℝ), (0 : ℝ)))
        (fun j : Fin m => ((j : ℝ) + 1, 0, 1)) k := by
  have hy : chartY 0 = 0 := chartY_spec.2.2.1 0 ⟨le_rfl, le_rfl⟩
  have hx : ∀ i : ℕ, i < n ∨ i < m → chartX n m ((i : ℝ) + 1) = (i : ℝ) + 1 := fun i hi => by
    refine (chartX_spec n m).2.2.1 _ ⟨by linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)], ?_⟩
    rcases hi with h | h
    · have : (i : ℝ) + 1 ≤ n := by exact_mod_cast h
      linarith [le_max_left (n : ℝ) m]
    · have : (i : ℝ) + 1 ≤ m := by exact_mod_cast h
      linarith [le_max_right (n : ℝ) m]
  rcases k with i | j
  · simp [chart, Canon.tangleBoundaryPoint, hy, hx i (Or.inl i.2)]
  · simp [chart, Canon.tangleBoundaryPoint, hy, hx j (Or.inr j.2)]

/-- The standard end points in the box. -/
theorem range_chart_tangleBoundaryPoint :
    range (fun k : Fin n ⊕ Fin m => chart n m (Canon.tangleBoundaryPoint k)) =
      (fun k : ℕ => ((k : ℝ), (0 : ℝ), (0 : ℝ))) '' Icc 1 n ∪
        (fun k : ℕ => ((k : ℝ), (0 : ℝ), (1 : ℝ))) '' Icc 1 m := by
  ext p
  simp only [mem_range, chart_tangleBoundaryPoint, Sum.exists, Sum.elim_inl, Sum.elim_inr,
    mem_union, mem_image, mem_Icc]
  refine or_congr ⟨?_, ?_⟩ ⟨?_, ?_⟩
  · rintro ⟨i, rfl⟩
    exact ⟨i + 1, ⟨by omega, i.2⟩, by simp⟩
  · rintro ⟨k, ⟨h1, h2⟩, rfl⟩
    exact ⟨⟨k - 1, by omega⟩, by simp [Nat.cast_sub h1]⟩
  · rintro ⟨i, rfl⟩
    exact ⟨i + 1, ⟨by omega, i.2⟩, by simp⟩
  · rintro ⟨k, ⟨h1, h2⟩, rfl⟩
    exact ⟨⟨k - 1, by omega⟩, by simp [Nat.cast_sub h1]⟩

/-! ### Tangles placed in a box -/

/-- The map `Φ` is a smooth embedding of space with differentiable inverse that carries the open
slab into the open box of width `w` and height `1` and the standard end points to its end lines. It
may reverse the orientation or exchange the two lines and so turn a tangle into its mirror image. -/
structure IsPlacement (n m : ℕ) (w : ℝ) (Φ : EuclideanSpace ℝ (Fin 3) → ℝ × ℝ × ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ Φ
  exists_inverse : ∃ K : ℝ × ℝ × ℝ → EuclideanSpace ℝ (Fin 3),
    (∀ p, K (Φ p) = p) ∧ ∀ p, DifferentiableAt ℝ K (Φ p)
  mem_openBox : ∀ p : EuclideanSpace ℝ (Fin 3), p 2 ∈ Ioo (0 : ℝ) 1 → Φ p ∈ TangleB.openBox w 1
  mem_endLines : ∀ k : Fin n ⊕ Fin m, Φ (Canon.tangleBoundaryPoint k) ∈ TangleB.endLines w 1

namespace IsPlacement

variable {w : ℝ} {Φ : EuclideanSpace ℝ (Fin 3) → ℝ × ℝ × ℝ}

/-- A placement is injective. -/
theorem injective (h : IsPlacement n m w Φ) : Injective Φ :=
  let ⟨_, hK, _⟩ := h.exists_inverse
  LeftInverse.injective hK

/-- Regular curves go to regular curves. -/
theorem deriv_comp_ne_zero (h : IsPlacement n m w Φ) {γ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hγ : ContDiff ℝ ∞ γ) {t : ℝ} (h0 : deriv γ t ≠ 0) : deriv (fun s => Φ (γ s)) t ≠ 0 := by
  obtain ⟨K, hK, hKd⟩ := h.exists_inverse
  intro e
  have h1 := ((h.contDiff.comp hγ).differentiable (by simp) t).hasDerivAt
  have h2 := (hKd (γ t)).hasFDerivAt.comp_hasDerivAt t h1
  rw [show K ∘ (Φ ∘ γ) = γ from funext fun s => hK _, show deriv (Φ ∘ γ) t = 0 from e,
    map_zero] at h2
  exact h0 h2.deriv

end IsPlacement

/-- The image of a tangle in the slab under an embedding of the slab in a box. -/
def place (T : Canon.Tangle n m) {w : ℝ} {Φ : EuclideanSpace ℝ (Fin 3) → ℝ × ℝ × ℝ}
    (h : IsPlacement n m w Φ) : TangleB T.numArcs T.numCircles where
  width := w
  height := 1
  width_pos := by
    have := h.mem_openBox !₂[0, 0, 1 / 2] (by simp; norm_num)
    exact this.1.trans this.2.1
  height_pos := one_pos
  arc i t := Φ (T.arc i t)
  circle j t := Φ (T.circle j t)
  arc_contDiff i := h.contDiff.comp (T.contDiff_arc i)
  circle_contDiff j := h.contDiff.comp (T.contDiff_circle j)
  circle_periodic j t := congrArg Φ (T.periodic_circle j t)
  arc_deriv_ne_zero i t ht := h.deriv_comp_ne_zero (T.contDiff_arc i) (T.deriv_arc_ne_zero i t ht)
  circle_deriv_ne_zero j t :=
    h.deriv_comp_ne_zero (T.contDiff_circle j) (T.deriv_circle_ne_zero j t)
  arc_injective i i' t ht t' ht' e := by
    have := T.injOn (x₁ := (Sum.inl i, t)) (x₂ := (Sum.inl i', t')) ht ht' (h.injective e)
    simpa using this
  circle_injective j j' t ht t' ht' e := by
    have := T.injOn (x₁ := (Sum.inr j, t)) (x₂ := (Sum.inr j', t')) ht ht' (h.injective e)
    simpa using this
  arc_ne_circle i j t ht t' e := by
    have := T.injOn (x₁ := (Sum.inl i, t)) (x₂ := (Sum.inr j, Int.fract t')) ht
      ⟨Int.fract_nonneg t', Int.fract_lt_one t'⟩
      ((h.injective e).trans (circle_fract T j t').symm)
    simp at this
  arc_mem_openBox i t ht := h.mem_openBox _ (T.arc_mem_slab i t ht)
  circle_mem_openBox j t := h.mem_openBox _ (T.circle_mem_slab j t)
  arc_zero_mem i := by
    have := h.mem_endLines (T.endpoint (i, 0))
    rwa [← T.arc_endpoint, Fin.val_zero, Nat.cast_zero] at this
  arc_one_mem i := by
    have := h.mem_endLines (T.endpoint (i, 1))
    rwa [← T.arc_endpoint, Fin.val_one, Nat.cast_one] at this

/-- The compression of space places the tangles in the box of width one more than the larger of `n`
and `m`. -/
theorem isPlacement_chart : IsPlacement n m (max (n : ℝ) m + 1) (chart n m) where
  contDiff := contDiff_chart
  exists_inverse := ⟨chartInv n m, chartInv_chart, fun p =>
    (contDiffAt_chartInv (chart_mem_region p)).differentiableAt (by simp)⟩
  mem_openBox p hp :=
    have h := chart_mem_region (n := n) (m := m) p
    ⟨h.1.1, h.1.2, h.2.1, h.2.2, hp.1, hp.2⟩
  mem_endLines k := by
    have h := chart_mem_region (n := n) (m := m) (Canon.tangleBoundaryPoint k)
    refine ⟨h.1.1, h.1.2, ?_, ?_⟩ <;> rw [chart_tangleBoundaryPoint] <;> rcases k with k | k <;>
      simp

/-- The oriented tangle in a box that a tangle in the slab becomes when the plane is compressed to
the rectangle `(0, w) × (-1, 1)`, for `w` one more than the larger of `n` and `m`. -/
def toOriented (T : Canon.Tangle n m) : OrientedTangle n m where
  arcs := T.numArcs
  circles := T.numCircles
  tangle := place T isPlacement_chart
  height_eq := rfl
  range_endPoint := by
    have h : (place T isPlacement_chart).endPoint =
        (fun k => chart n m (Canon.tangleBoundaryPoint k)) ∘ endEquiv T := funext fun ⟨i, b⟩ => by
      refine congrArg (chart n m) (Eq.trans ?_ (T.arc_endpoint i (finTwoEquiv.symm b)))
      cases b <;> simp [finTwoEquiv]
    rw [h, (endEquiv T).surjective.range_comp, range_chart_tangleBoundaryPoint]

/-- The tangle in a box determines the oriented tangle. -/
private theorem toSigma_injective : Injective (OrientedTangle.toSigma (n := n) (m := m)) := by
  rintro ⟨a, c, S, h, h'⟩ ⟨a', c', S', h₁, h₁'⟩ e
  cases e
  rfl

/-- **Reversal of components.** The reversal of some components of a tangle in the slab is the
official reversal of the same components of the oriented tangle in a box. -/
theorem toOriented_reverseComponents (T : Canon.Tangle n m) (r : Fin T.numArcs → Bool)
    (s : Fin T.numCircles → Bool) :
    toOriented (T.reverseComponents r s) = (toOriented T).reverseComponents r s := by
  refine toSigma_injective ?_
  have h : place (T.reverseComponents r s) isPlacement_chart =
      (place T isPlacement_chart).reverse r s := by
    refine TangleB.ext_of rfl rfl (fun i t => ?_) fun j t => ?_
    · show chart n m (if r i then T.arc i (1 - t) else T.arc i t) =
        chart n m (T.arc i (TangleB.revParam (r i) t))
      cases r i <;> rfl
    · show chart n m (if s j then T.circle j (-t) else T.circle j t) =
        chart n m (T.circle j (TangleB.negParam (s j) t))
      cases s j <;> rfl
  exact congrArg (fun S : TangleB T.numArcs T.numCircles =>
    (⟨T.numArcs, T.numCircles, S⟩ : Σ a c : ℕ, TangleB a c)) h

end Published3.Links.Slab
