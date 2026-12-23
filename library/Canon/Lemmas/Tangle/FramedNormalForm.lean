import Canon.Lemmas.Tangle.FramedCarried
import Canon.Lemmas.Tangle.FramedProductIsotopy
import Canon.Lemmas.Tangle.JunctionPull
import Canon.Lemmas.Tangle.JunctionTilt
import Canon.Lemmas.Tangle.Straighten

/-!
# The normal form of a framed tangle at the faces of its box

Every framed tangle is fixed-end isotopic to a framed tangle whose arcs are vertical and whose
framing is `(0, -1, 0)` near the end points of the arcs
(`FramedTangleB.exists_fixedEndIsotopic_normal`).  The deformation has three steps.

* A small vertical shear `(x, y, z) ↦ (x, y, z + l g (x, y, z))` pushes the arcs off the faces;
  the framing is carried along by the differential.  Near an end point the function `g` depends
  on `x` only, so that the framing vector `(0, -1, 0)` there is kept; this is enough, since an
  arc tangent to a face at an end point is not tangent to the framing vector there.
* The framing is moved to `(0, -1, 0)` near the end points, on the fixed tangle.
* The arcs are pulled onto the vertical lines through their end points, by maps of space that
  keep the heights; the framing vectors are not changed.
-/

open Set Filter Topology
open scoped ContDiff

namespace FramedTangleB

variable {a c : ℕ}

/-! ### Vertical shears -/

/-- The derivative of a vertical shear `(x, y, z) ↦ (x, y, z + k g (x, y, z))`. -/
theorem fderiv_zShear_apply {g : ℝ × ℝ × ℝ → ℝ} {p : ℝ × ℝ × ℝ} (hg : DifferentiableAt ℝ g p)
    (k : ℝ) (w : ℝ × ℝ × ℝ) :
    fderiv ℝ (fun q : ℝ × ℝ × ℝ => (q.1, q.2.1, q.2.2 + k * g q)) p w =
      (w.1, w.2.1, w.2.2 + k * fderiv ℝ g p w) := by
  have h1 : HasFDerivAt (fun q : ℝ × ℝ × ℝ => q.1) (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)) p :=
    hasFDerivAt_fst
  have h2 : HasFDerivAt (fun q : ℝ × ℝ × ℝ => q.2.1)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) p :=
    hasFDerivAt_fst.comp p hasFDerivAt_snd
  have h3 : HasFDerivAt (fun q : ℝ × ℝ × ℝ => q.2.2)
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) p :=
    hasFDerivAt_snd.comp p hasFDerivAt_snd
  have h4 : HasFDerivAt (fun q : ℝ × ℝ × ℝ => q.2.2 + k * g q)
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)) +
        k • fderiv ℝ g p) p := h3.add (hg.hasFDerivAt.const_mul k)
  have h5 : HasFDerivAt (fun q : ℝ × ℝ × ℝ => (q.1, q.2.1, q.2.2 + k * g q))
      ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
        (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod
          ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)) +
            k • fderiv ℝ g p))) p := h1.prodMk (h2.prodMk h4)
  rw [h5.fderiv]
  rfl

/-- The derivative of a vertical shear `(x, y, z) ↦ (x, y, z + k g (x, y, z))` is injective
when `g` has a Lipschitz constant `C` with `|k| C < 1`. -/
theorem eq_zero_of_fderiv_zShear_eq_zero {g : ℝ × ℝ × ℝ → ℝ} (hg : ContDiff ℝ ∞ g) {C : ℝ}
    (hC0 : 0 ≤ C) (hC : ∀ p q, |g p - g q| ≤ C * dist p q) {k : ℝ} (hk : |k| * C < 1)
    {p w : ℝ × ℝ × ℝ}
    (h : fderiv ℝ (fun q : ℝ × ℝ × ℝ => (q.1, q.2.1, q.2.2 + k * g q)) p w = 0) : w = 0 := by
  rw [fderiv_zShear_apply ((hg.differentiable (by simp)) p)] at h
  obtain ⟨h1, h23⟩ := Prod.mk.inj h
  obtain ⟨h2, h3⟩ := Prod.mk.inj h23
  have hlip : LipschitzWith C.toNNReal g := LipschitzWith.of_dist_le_mul fun x y => by
    rw [Real.dist_eq, Real.coe_toNNReal C hC0]
    exact hC x y
  have hbound : |fderiv ℝ g p w| ≤ C * ‖w‖ := by
    have := (fderiv ℝ g p).le_opNorm w
    have h5 := norm_fderiv_le_of_lipschitz ℝ hlip (x₀ := p)
    rw [Real.coe_toNNReal C hC0] at h5
    rw [Real.norm_eq_abs] at this
    exact this.trans (mul_le_mul_of_nonneg_right h5 (norm_nonneg w))
  have hnorm : ‖w‖ = |w.2.2| := by
    rw [Prod.norm_def, Prod.norm_def, h1, h2]
    simp
  rw [hnorm] at hbound
  have hz : w.2.2 = 0 := by
    by_contra hne
    have hpos : 0 < |w.2.2| := abs_pos.2 hne
    have e : w.2.2 = -(k * fderiv ℝ g p w) := by linarith
    have h6 : |w.2.2| ≤ |k| * (C * |w.2.2|) := by
      conv_lhs => rw [e, abs_neg, abs_mul]
      exact mul_le_mul_of_nonneg_left hbound (abs_nonneg k)
    nlinarith
  exact Prod.ext h1 (Prod.ext h2 hz)

/-! ### First step: off the faces -/

/-- **A framed tangle can be pushed off the faces.**  Every framed tangle is fixed-end isotopic
to a framed tangle none of whose arcs is tangent, at an end point, to the face of the box on
which it ends. -/
theorem exists_fixedEndIsotopic_transversal (T : FramedTangleB a c) :
    ∃ T' : FramedTangleB a c, T.FixedEndIsotopic T' ∧
      ∀ i, (deriv (T'.arc i) 0).2.2 ≠ 0 ∧ (deriv (T'.arc i) 1).2.2 ≠ 0 := by
  -- the velocities at the end points; where they are horizontal they are not along `y`
  obtain ⟨V, hV⟩ : ∃ V : Fin a × Bool → ℝ × ℝ × ℝ,
      ∀ e, V e = deriv (T.arc e.1) (if e.2 then 1 else 0) := ⟨_, fun _ => rfl⟩
  have hτ : ∀ e : Fin a × Bool, (if e.2 then (1 : ℝ) else 0) ∈ Icc (0 : ℝ) 1 := fun e => by
    split_ifs
    · exact ⟨zero_le_one, le_rfl⟩
    · exact ⟨le_rfl, zero_le_one⟩
  have hframe : ∀ e : Fin a × Bool, T.arcFrame e.1 (if e.2 then 1 else 0) = (0, -1, 0) := by
    rintro ⟨i, b⟩
    cases b
    · simpa using T.arcFrame_zero i
    · simpa using T.arcFrame_one i
  have hVx : ∀ e, (V e).2.2 = 0 → (V e).1 ≠ 0 := by
    intro e hz hx
    have hne : V e ≠ 0 := by
      rw [hV]
      exact T.arc_deriv_ne_zero e.1 _ (hτ e)
    have hy : (V e).2.1 ≠ 0 := fun hy => hne (Prod.ext hx (Prod.ext hy hz))
    refine T.arcFrame_not_tangent e.1 _ (hτ e) (-(V e).2.1⁻¹) ?_
    rw [hframe e, ← hV]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp [hx]
    · simp only [Prod.smul_snd, Prod.smul_fst, smul_eq_mul]
      field_simp
    · simp [hz]
  -- the push field: near each end point a function of `x` only
  obtain ⟨g, hg, ⟨C, hC0, hC⟩, hgE, hgD⟩ := TangleB.exists_linearField
    T.toTangleB.endPoint_injective fun e => (T.toTangleB.inSign e * (V e).1, (0 : ℝ))
  have hgd : ∀ p, DifferentiableAt ℝ g p := fun p => (hg.differentiable (by simp)) p
  have hderiv : ∀ e : Fin a × Bool,
      deriv (fun t => g (T.arc e.1 t)) (if e.2 then 1 else 0) =
        T.toTangleB.inSign e * (V e).1 * (V e).1 := by
    intro e
    rw [hgD e (T.arc e.1) _ (((T.arc_contDiff e.1).differentiable (by simp)) _) rfl, ← hV]
    ring
  have hD : ∀ e : Fin a × Bool,
      0 ≤ T.toTangleB.inSign e * deriv (fun t => g (T.arc e.1 t)) (if e.2 then 1 else 0) ∧
      ((deriv (T.arc e.1) (if e.2 then 1 else 0)).2.2 = 0 →
        0 < T.toTangleB.inSign e *
          deriv (fun t => g (T.arc e.1 t)) (if e.2 then 1 else 0)) := by
    intro e
    have e1 : T.toTangleB.inSign e * (T.toTangleB.inSign e * (V e).1 * (V e).1) =
        (V e).1 * (V e).1 := by
      have := T.toTangleB.inSign_mul_self e
      linear_combination (V e).1 * (V e).1 * this
    rw [hderiv, e1]
    refine ⟨mul_self_nonneg _, fun hz => ?_⟩
    rw [← hV] at hz
    exact mul_self_pos.2 (hVx e hz)
  -- the framing vector at an end point is not moved by the shear
  have hgy : ∀ e, fderiv ℝ g (T.toTangleB.endPoint e) (0, -1, 0) = 0 := by
    intro e
    obtain ⟨γ, hγ⟩ : ∃ γ : ℝ → ℝ × ℝ × ℝ,
        γ = fun s => T.toTangleB.endPoint e + s • ((0 : ℝ), (-1 : ℝ), (0 : ℝ)) := ⟨_, rfl⟩
    have hγd : HasDerivAt γ (0, -1, 0) 0 := by
      rw [hγ]
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ((0 : ℝ), (-1 : ℝ), (0 : ℝ))).const_add
        (T.toTangleB.endPoint e)
    have hγ0 : γ 0 = T.toTangleB.endPoint e := by
      rw [hγ]
      simp
    have h1 := hgD e γ 0 hγd.differentiableAt hγ0
    rw [hγd.deriv] at h1
    have h2 : HasDerivAt (fun s => g (γ s)) (fderiv ℝ g (γ 0) (0, -1, 0)) 0 :=
      (hgd (γ 0)).hasFDerivAt.comp_hasDerivAt 0 hγd
    rw [h2.deriv, hγ0] at h1
    rw [h1]
    simp
  -- the size of the shear
  obtain ⟨l₀, hl₀, hshear⟩ := TangleB.exists_isCarriedBy_shear T.toTangleB hg hC0 hC hgE hD
  obtain ⟨l, hl⟩ : ∃ l : ℝ, l = min l₀ (1 / (2 * (C + 1))) := ⟨_, rfl⟩
  have hlpos : 0 < l := by
    rw [hl]
    exact lt_min hl₀ (by positivity)
  have hlC : l * C < 1 := by
    have h1 : l ≤ 1 / (2 * (C + 1)) := by
      rw [hl]
      exact min_le_right _ _
    have h2 : l * C ≤ 1 / (2 * (C + 1)) * C := mul_le_mul_of_nonneg_right h1 hC0
    have h3 : 1 / (2 * (C + 1)) * C < 1 := by
      rw [div_mul_eq_mul_div, div_lt_one (by positivity)]
      linarith
    linarith
  obtain ⟨hcar, hne⟩ := hshear l ⟨hlpos, by rw [hl]; exact min_le_left _ _⟩
  obtain ⟨H, hH⟩ : ∃ H : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ,
      H = fun u p => (p.1, p.2.1, p.2.2 + u * l * g p) := ⟨_, rfl⟩
  have hHs : ContDiff ℝ ∞ fun p : ℝ × (ℝ × ℝ × ℝ) => H p.1 p.2 := by
    rw [hH]
    exact (contDiff_fst.comp contDiff_snd).prodMk
      (((contDiff_fst.comp (contDiff_snd.comp contDiff_snd)).prodMk
        ((contDiff_snd.comp (contDiff_snd.comp contDiff_snd)).add
          ((contDiff_fst.mul contDiff_const).mul (hg.comp contDiff_snd)))))
  have hc : ∀ u ∈ Icc (0 : ℝ) 1, T.toTangleB.IsCarriedBy (H u) := fun u hu => by
    rw [hH]
    exact hcar u hu
  have hk : ∀ u ∈ Icc (0 : ℝ) 1, |u * l| * C < 1 := by
    intro u hu
    rw [abs_of_nonneg (mul_nonneg hu.1 hlpos.le)]
    have : u * l * C ≤ 1 * (l * C) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right hu.2 (mul_nonneg hlpos.le hC0)
    linarith
  have hHu : ∀ u, H u = fun q : ℝ × ℝ × ℝ => (q.1, q.2.1, q.2.2 + u * l * g q) := fun u => by
    rw [hH]
  have hinj : ∀ u ∈ Icc (0 : ℝ) 1, ∀ p ν v : ℝ × ℝ × ℝ, ∀ r : ℝ,
      fderiv ℝ (H u) p ν = r • fderiv ℝ (H u) p v → ν = r • v := by
    intro u hu p ν v r he
    have h0 : fderiv ℝ (H u) p (ν - r • v) = 0 := by
      rw [map_sub, map_smul, he, sub_self]
    rw [hHu u] at h0
    exact sub_eq_zero.1 (eq_zero_of_fderiv_zShear_eq_zero hg hC0 hC (hk u hu) h0)
  have hH0 : H 0 = fun p => p := by
    rw [hH]
    funext p
    simp
  obtain ⟨T', hT't, -, -, hiso⟩ := T.exists_fixedEndIsotopic_of_isCarriedBy hHs
    (fun p _ => by rw [hH0]) hc
    (A := fun i u t => fderiv ℝ (H u) (T.arc i t) (T.arcFrame i t))
    (C := fun j u t => fderiv ℝ (H u) (T.circle j t) (T.circleFrame j t))
    (fun i => contDiff_fderiv_stage hHs contDiff_fst ((T.arc_contDiff i).comp contDiff_snd)
      ((T.arcFrame_contDiff i).comp contDiff_snd))
    (fun j => contDiff_fderiv_stage hHs contDiff_fst ((T.circle_contDiff j).comp contDiff_snd)
      ((T.circleFrame_contDiff j).comp contDiff_snd))
    (fun j u _ t => by
      show fderiv ℝ (H u) (T.circle j (t + 1)) (T.circleFrame j (t + 1)) = _
      rw [T.circle_periodic j t, T.circleFrame_periodic j t])
    (fun i t _ => by
      show fderiv ℝ (H 0) (T.arc i t) (T.arcFrame i t) = T.arcFrame i t
      rw [hH0, fderiv_fun_id]
      rfl)
    (fun j t => by
      show fderiv ℝ (H 0) (T.circle j t) (T.circleFrame j t) = T.circleFrame j t
      rw [hH0, fderiv_fun_id]
      rfl)
    (fun i u _ => by
      show fderiv ℝ (H u) (T.arc i 0) (T.arcFrame i 0) = (0, -1, 0)
      rw [T.arcFrame_zero i, hHu u, fderiv_zShear_apply (hgd _)]
      have := hgy (i, false)
      rw [TangleB.endPoint_false] at this
      rw [this]
      simp)
    (fun i u _ => by
      show fderiv ℝ (H u) (T.arc i 1) (T.arcFrame i 1) = (0, -1, 0)
      rw [T.arcFrame_one i, hHu u, fderiv_zShear_apply (hgd _)]
      have := hgy (i, true)
      rw [TangleB.endPoint_true] at this
      rw [this]
      simp)
    (fun i u hu t ht r he => T.arcFrame_not_tangent i t ht r (hinj u hu _ _ _ r he))
    (fun j u hu t r he => T.circleFrame_not_tangent j t r (hinj u hu _ _ _ r he))
  refine ⟨T', hiso, fun i => ?_⟩
  have hΦ : ∀ p, (H 1 p).2.2 = p.2.2 + l * g p := fun p => by
    rw [hH]
    simp
  have key : ∀ τ, (deriv (T'.arc i) τ).2.2 =
      (deriv (T.arc i) τ).2.2 + l * deriv (fun t => g (T.arc i t)) τ := by
    intro τ
    have e : T'.arc i = (hc 1 ⟨zero_le_one, le_rfl⟩).image.arc i := by
      show T'.toTangleB.arc i = _
      rw [hT't]
    rw [e]
    exact TangleB.IsCarriedBy.deriv_image_arc_snd_snd _ hg hΦ i τ
  rw [key, key]
  exact ⟨by simpa using hne (i, false), by simpa using hne (i, true)⟩

/-! ### Second step: the blackboard framing near the end points -/

/-- The identity carries every tangle. -/
theorem _root_.TangleB.isCarriedBy_id (T : TangleB a c) : T.IsCarriedBy fun p => p where
  contDiff := contDiff_id
  injOn := fun _ _ _ _ h => h
  fderiv_ne_zero := fun q hq => by
    rw [fderiv_fun_id]
    exact T.snd_ne_zero_of_mem_orientedCarrier hq
  mem_openBox := fun _ _ h => h
  arc_zero := fun _ => rfl
  arc_one := fun _ => rfl

/-- **The framing can be made the blackboard framing near the end points.**  A framed tangle
none of whose arcs is tangent to a face at an end point is fixed-end isotopic to a framed
tangle with the same underlying tangle whose framing is `(0, -1, 0)` near the end points of the
arcs. -/
theorem exists_fixedEndIsotopic_hasBlackboardEnds {T : FramedTangleB a c}
    (ht : ∀ i, (deriv (T.arc i) 0).2.2 ≠ 0 ∧ (deriv (T.arc i) 1).2.2 ≠ 0) :
    ∃ T' : FramedTangleB a c, T'.toTangleB = T.toTangleB ∧ T.FixedEndIsotopic T' ∧
      T'.HasBlackboardEnds := by
  -- near the end points the segment from the framing vector to `(0, -1, 0)` avoids the tangent
  obtain ⟨P, hP⟩ : ∃ P : Fin a → ℝ → Prop, ∀ i t, P i t ↔
      (|(T.arcFrame i t).2.1 + 1| < 1 / 2 ∧
        |(T.arcFrame i t).2.2| * |(deriv (T.arc i) t).2.1| <
          1 / 2 * |(deriv (T.arc i) t).2.2|) := ⟨_, fun _ _ => Iff.rfl⟩
  have hcont : ∀ i, Continuous fun t => deriv (T.arc i) t := fun i =>
    (T.arc_contDiff i).continuous_deriv (by simp)
  have hopen : ∀ i, IsOpen {t | P i t} := by
    intro i
    have e : {t | P i t} = {t | |(T.arcFrame i t).2.1 + 1| < 1 / 2} ∩
        {t | |(T.arcFrame i t).2.2| * |(deriv (T.arc i) t).2.1| <
          1 / 2 * |(deriv (T.arc i) t).2.2|} := by
      ext t
      exact hP i t
    rw [e]
    have hν : Continuous (T.arcFrame i) := (T.arcFrame_contDiff i).continuous
    exact (isOpen_lt (by fun_prop) continuous_const).inter
      (isOpen_lt (by fun_prop) (by fun_prop))
  have hP0 : ∀ i, P i 0 := fun i => by
    rw [hP, T.arcFrame_zero i]
    refine ⟨by norm_num, ?_⟩
    have := abs_pos.2 (ht i).1
    simp only [abs_zero, zero_mul]
    linarith
  have hP1 : ∀ i, P i 1 := fun i => by
    rw [hP, T.arcFrame_one i]
    refine ⟨by norm_num, ?_⟩
    have := abs_pos.2 (ht i).2
    simp only [abs_zero, zero_mul]
    linarith
  have key : ∀ i, ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ t : ℝ, t < 2 * η ∨ 1 - 2 * η < t →
      t ∈ Icc (0 : ℝ) 1 → P i t := by
    intro i
    obtain ⟨ε₀, hε₀, h0⟩ := Metric.isOpen_iff.1 (hopen i) 0 (hP0 i)
    obtain ⟨ε₁, hε₁, h1⟩ := Metric.isOpen_iff.1 (hopen i) 1 (hP1 i)
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < min ε₀ ε₁ / 2 by positivity)] with η hη t ht
      htI
    have hη0 : 2 * η < ε₀ := by
      have := min_le_left ε₀ ε₁
      linarith [hη.2]
    have hη1 : 2 * η < ε₁ := by
      have := min_le_right ε₀ ε₁
      linarith [hη.2]
    rcases ht with ht | ht
    · exact h0 (by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg htI.1]
        linarith)
    · exact h1 (by
        rw [Metric.mem_ball, Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith [htI.2])]
        linarith)
  obtain ⟨η, ⟨hηP, hη4⟩, hη⟩ := ((((eventually_all.2 key).and
    (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 4 by norm_num))).and self_mem_nhdsWithin)).exists
  have hη : 0 < η := hη
  have hη4' : 4 * η ≤ 1 := by linarith [hη4.2]
  -- the cut-off function along the arcs
  obtain ⟨β, hβ⟩ : ∃ β : ℝ → ℝ,
      β = fun t => TangleB.Curve.endBump η t + TangleB.Curve.endBump η (1 - t) := ⟨_, rfl⟩
  have hβs : ContDiff ℝ ∞ β := by
    rw [hβ]
    exact (TangleB.Curve.contDiff_endBump η).add
      ((TangleB.Curve.contDiff_endBump η).comp (contDiff_const.sub contDiff_id))
  have hβ01 : ∀ t ∈ Icc (0 : ℝ) 1, β t ∈ Icc (0 : ℝ) 1 := by
    intro t ht
    rw [hβ]
    rcases le_total t (1 / 2) with h | h
    · have e : TangleB.Curve.endBump η (1 - t) = 0 :=
        TangleB.Curve.endBump_of_ge hη (by linarith)
      simp only [e, add_zero]
      exact ⟨TangleB.Curve.endBump_nonneg _ _, TangleB.Curve.endBump_le_one _ _⟩
    · have e : TangleB.Curve.endBump η t = 0 := TangleB.Curve.endBump_of_ge hη (by linarith)
      simp only [e, zero_add]
      exact ⟨TangleB.Curve.endBump_nonneg _ _, TangleB.Curve.endBump_le_one _ _⟩
  have hβne : ∀ t, β t ≠ 0 → t < 2 * η ∨ 1 - 2 * η < t := by
    intro t hne
    by_contra hcon
    rw [not_or, not_lt, not_lt] at hcon
    apply hne
    rw [hβ]
    simp only
    rw [TangleB.Curve.endBump_of_ge hη hcon.1, TangleB.Curve.endBump_of_ge hη (by linarith),
      add_zero]
  have hβ1 : ∀ t ∈ Icc (0 : ℝ) η ∪ Icc (1 - η) 1, β t = 1 := by
    intro t ht
    rw [hβ]
    simp only
    rcases ht with ht | ht
    · rw [TangleB.Curve.endBump_of_le hη ht.2, TangleB.Curve.endBump_of_ge hη (by linarith [ht.2]),
        add_zero]
    · rw [TangleB.Curve.endBump_of_ge hη (by linarith [ht.1]),
        TangleB.Curve.endBump_of_le hη (by linarith [ht.1]), zero_add]
  have hβ0 : β 0 = 1 := hβ1 0 (Or.inl ⟨le_rfl, hη.le⟩)
  have hβo : β 1 = 1 := hβ1 1 (Or.inr ⟨by linarith, le_rfl⟩)
  have hend : ∀ (k : ℝ) (e : ℝ × ℝ × ℝ), (1 - k) • e + k • e = e := fun k e => by
    rw [← add_smul, sub_add_cancel, one_smul]
  obtain ⟨T', hT't, hT'A, -, hiso⟩ := T.exists_fixedEndIsotopic_of_isCarriedBy
    (H := fun _ p => p) contDiff_snd (fun _ _ => rfl) (fun _ _ => T.toTangleB.isCarriedBy_id)
    (A := fun i u t => (1 - u * β t) • T.arcFrame i t + (u * β t) • ((0 : ℝ), (-1 : ℝ), (0 : ℝ)))
    (C := fun j _ t => T.circleFrame j t)
    (fun i => ((contDiff_const.sub (contDiff_fst.mul (hβs.comp contDiff_snd))).smul
      ((T.arcFrame_contDiff i).comp contDiff_snd)).add
      ((contDiff_fst.mul (hβs.comp contDiff_snd)).smul contDiff_const))
    (fun j => (T.circleFrame_contDiff j).comp contDiff_snd)
    (fun j _ _ => T.circleFrame_periodic j)
    (fun i t _ => by simp)
    (fun j t => rfl)
    (fun i u _ => by
      show (1 - u * β 0) • T.arcFrame i 0 + (u * β 0) • ((0 : ℝ), (-1 : ℝ), (0 : ℝ)) = (0, -1, 0)
      rw [T.arcFrame_zero i, hend])
    (fun i u _ => by
      show (1 - u * β 1) • T.arcFrame i 1 + (u * β 1) • ((0 : ℝ), (-1 : ℝ), (0 : ℝ)) = (0, -1, 0)
      rw [T.arcFrame_one i, hend])
    (fun i u hu t ht r he => by
      rw [fderiv_fun_id] at he
      have he : (1 - u * β t) • T.arcFrame i t + (u * β t) • ((0 : ℝ), (-1 : ℝ), (0 : ℝ)) =
          r • deriv (T.arc i) t := he
      by_cases hb : β t = 0
      · rw [hb, mul_zero, sub_zero, one_smul, zero_smul, add_zero] at he
        exact T.arcFrame_not_tangent i t ht r he
      · obtain ⟨p1, p2⟩ := (hP i t).1 (hηP i t (hβne t hb) ht)
        obtain ⟨k, hk⟩ : ∃ k : ℝ, k = 1 - u * β t := ⟨_, rfl⟩
        have hk01 : 0 ≤ k ∧ k ≤ 1 := by
          have b := hβ01 t ht
          rw [hk]
          exact ⟨by nlinarith [hu.1, hu.2, b.1, b.2], by nlinarith [hu.1, hu.2, b.1, b.2]⟩
        have e1 : u * β t = 1 - k := by rw [hk]; ring
        rw [← hk, e1] at he
        have hy : k * (T.arcFrame i t).2.1 + (1 - k) * (-1) = r * (deriv (T.arc i) t).2.1 := by
          simpa using congrArg (fun q : ℝ × ℝ × ℝ => q.2.1) he
        have hz : k * (T.arcFrame i t).2.2 = r * (deriv (T.arc i) t).2.2 := by
          simpa using congrArg (fun q : ℝ × ℝ × ℝ => q.2.2) he
        have hcomb : (deriv (T.arc i) t).2.2 =
            k * (((T.arcFrame i t).2.1 + 1) * (deriv (T.arc i) t).2.2 -
              (T.arcFrame i t).2.2 * (deriv (T.arc i) t).2.1) := by
          linear_combination (deriv (T.arc i) t).2.1 * hz - (deriv (T.arc i) t).2.2 * hy
        have h3 : |(deriv (T.arc i) t).2.2| ≤
            |(T.arcFrame i t).2.1 + 1| * |(deriv (T.arc i) t).2.2| +
              |(T.arcFrame i t).2.2| * |(deriv (T.arc i) t).2.1| := by
          conv_lhs => rw [hcomb]
          rw [abs_mul, abs_of_nonneg hk01.1]
          calc k * |((T.arcFrame i t).2.1 + 1) * (deriv (T.arc i) t).2.2 -
                  (T.arcFrame i t).2.2 * (deriv (T.arc i) t).2.1|
              ≤ 1 * |((T.arcFrame i t).2.1 + 1) * (deriv (T.arc i) t).2.2 -
                  (T.arcFrame i t).2.2 * (deriv (T.arc i) t).2.1| :=
                mul_le_mul_of_nonneg_right hk01.2 (abs_nonneg _)
            _ ≤ _ := by
                rw [one_mul, ← abs_mul, ← abs_mul]
                exact abs_sub _ _
        have h4 : |(T.arcFrame i t).2.1 + 1| * |(deriv (T.arc i) t).2.2| ≤
            1 / 2 * |(deriv (T.arc i) t).2.2| :=
          mul_le_mul_of_nonneg_right p1.le (abs_nonneg _)
        linarith)
    (fun j _ _ t r he => by
      rw [fderiv_fun_id] at he
      exact T.circleFrame_not_tangent j t r he)
  refine ⟨T', hT't, hiso, fun i => ⟨η, hη, fun t ht => ?_⟩⟩
  rw [hT'A, hβ1 t ht]
  simp

/-! ### Third step: vertical arcs near the end points -/

/-- **The arcs can be pulled onto vertical lines near their end points.**  A framed tangle none
of whose arcs is tangent to a face at an end point, and whose framing is `(0, -1, 0)` near the
end points of the arcs, is fixed-end isotopic to a framed tangle whose arcs are vertical, and
whose framing is `(0, -1, 0)`, near the end points of the arcs. -/
theorem exists_fixedEndIsotopic_hasVerticalEnds_of_transversal {T : FramedTangleB a c}
    (ht : ∀ i, (deriv (T.arc i) 0).2.2 ≠ 0 ∧ (deriv (T.arc i) 1).2.2 ≠ 0)
    (hb : T.HasBlackboardEnds) :
    ∃ T' : FramedTangleB a c, T.FixedEndIsotopic T' ∧ T'.toTangleB.HasVerticalEnds ∧
      T'.HasBlackboardEnds := by
  classical
  obtain ⟨δ, hδ, hsep⟩ := TangleB.exists_pos_forall_le_dist_of_injective
    T.toTangleB.endPoint_injective
  obtain ⟨ρ, hρ, hR⟩ := TangleB.exists_pull_radius T.toTangleB ht
  obtain ⟨ρb, hρb, hB⟩ := hb.exists_pos_forall_mem_framing
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = min (δ / 6) (min (ρ / 3) (ρb / 3)) := ⟨_, rfl⟩
  have hr0 : 0 < r := by
    rw [hr]
    exact lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hr6 : 6 * r ≤ δ := by
    have : r ≤ δ / 6 := by rw [hr]; exact min_le_left _ _
    linarith
  have hr3 : 3 * r ≤ ρ := by
    have : r ≤ ρ / 3 := by rw [hr]; exact (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hrb : 3 * r ≤ ρb := by
    have : r ≤ ρb / 3 := by rw [hr]; exact (min_le_right _ _).trans (min_le_right _ _)
    linarith
  obtain ⟨H, hH⟩ := TangleB.exists_isPull T.toTangleB.endPoint hr0
    (fun e e' hne => hr6.trans (hsep e e' hne))
  have hE : ∀ e, (T.toTangleB.endPoint e).1 ∈ Ioo 0 T.width ∧
      (T.toTangleB.endPoint e).2.1 ∈ Ioo (-1 : ℝ) 1 := by
    intro e
    obtain ⟨b1, b2, b3, -⟩ := T.toTangleB.endPoint_mem_endLines e
    exact ⟨⟨b1, b2⟩, by rw [b3]; norm_num⟩
  have hend : ∀ i, (∃ e, T.arc i 0 = T.toTangleB.endPoint e) ∧
      ∃ e, T.arc i 1 = T.toTangleB.endPoint e := fun i =>
    ⟨⟨(i, false), (T.toTangleB.endPoint_false i).symm⟩,
      ⟨(i, true), (T.toTangleB.endPoint_true i).symm⟩⟩
  have hc : ∀ u ∈ Icc (0 : ℝ) 1, T.toTangleB.IsCarriedBy (H u) := fun u hu =>
    hH.isCarriedBy T.toTangleB hE hend
      (fun e q hq q' hq' hd hd' => (hR e).1 q hq q' hq' (hd.trans_le hr3) (hd'.trans_le hr3))
      (fun e q hq hd => (hR e).2 q hq (hd.trans_le hr3)) hu
  -- near the end points the framing vector is `(0, -1, 0)` and the velocity is not horizontal;
  -- away from them the pull is the identity
  have hnear : ∀ q ∈ T.framing, (∃ e, dist q.1 (T.toTangleB.endPoint e) < 3 * r) →
      q.2 = (0, -1, 0) := by
    rintro q hq ⟨e, he⟩
    refine hB q hq ?_
    have hz := (TangleB.dist_lt_iff.1 he).2.2
    rw [abs_lt] at hz
    rcases (T.toTangleB.endPoint_mem_endLines e).2.2.2 with h0 | h1
    · rw [h0] at hz
      exact Or.inl (by linarith [hz.2])
    · rw [h1] at hz
      exact Or.inr (by linarith [hz.1])
  have hfar : ∀ (u : ℝ) (p v : ℝ × ℝ × ℝ), (¬ ∃ e, dist p (T.toTangleB.endPoint e) < 3 * r) →
      fderiv ℝ (H u) p v = v := by
    intro u p v hp
    have hp' : ∀ e, 3 * r ≤ dist p (T.toTangleB.endPoint e) := fun e =>
      not_lt.1 fun hlt => hp ⟨e, hlt⟩
    have hev : H u =ᶠ[𝓝 p] fun q => q := by
      filter_upwards [Metric.ball_mem_nhds p hr0] with q hq
      refine hH.off u q fun e => ?_
      have h1 := dist_triangle p q (T.toTangleB.endPoint e)
      have h2 : dist p q < r := by rwa [Metric.mem_ball, dist_comm] at hq
      linarith [hp' e]
    rw [hev.fderiv_eq, fderiv_fun_id]
    rfl
  have hnt : ∀ (u : ℝ) (q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) (v : ℝ × ℝ × ℝ), q ∈ T.framing →
      (q.1, v) ∈ T.toTangleB.orientedCarrier → (∀ k : ℝ, q.2 ≠ k • v) → ∀ k : ℝ,
      q.2 ≠ k • fderiv ℝ (H u) q.1 v := by
    intro u q v hq hv hntv k he
    by_cases hp : ∃ e, dist q.1 (T.toTangleB.endPoint e) < 3 * r
    · have hfr := hnear q hq hp
      obtain ⟨e, hd⟩ := hp
      have hvz : v.2.2 ≠ 0 := (hR e).2 (q.1, v) hv (hd.trans_le hr3)
      have hz := congrArg (fun x : ℝ × ℝ × ℝ => x.2.2) he
      simp only [Prod.smul_snd, smul_eq_mul, hH.fderiv_snd_snd] at hz
      rw [hfr] at hz
      have hk0 : k = 0 := by
        rcases mul_eq_zero.1 hz.symm with h | h
        · exact h
        · exact absurd h hvz
      rw [hk0, zero_smul, hfr] at he
      have := congrArg (fun x : ℝ × ℝ × ℝ => x.2.1) he
      norm_num at this
    · rw [hfar u _ _ hp] at he
      exact hntv k he
  obtain ⟨T', hT't, hT'A, -, hiso⟩ := T.exists_fixedEndIsotopic_of_isCarriedBy hH.contDiff
    (fun p _ => hH.zero p) hc
    (A := fun i _ t => T.arcFrame i t) (C := fun j _ t => T.circleFrame j t)
    (fun i => (T.arcFrame_contDiff i).comp contDiff_snd)
    (fun j => (T.circleFrame_contDiff j).comp contDiff_snd)
    (fun j _ _ => T.circleFrame_periodic j) (fun i t _ => rfl) (fun j t => rfl)
    (fun i _ _ => T.arcFrame_zero i) (fun i _ _ => T.arcFrame_one i)
    (fun i u _ t ht k => hnt u (T.arc i t, T.arcFrame i t) _ (T.mem_framing_arc i ht)
      (by simpa using T.toTangleB.mem_orientedCarrier_arc i ht one_pos)
      (T.arcFrame_not_tangent i t ht) k)
    (fun j u _ t k => hnt u (T.circle j t, T.circleFrame j t) _ (T.mem_framing_circle j t)
      (by simpa using T.toTangleB.mem_orientedCarrier_circle j t one_pos)
      (T.circleFrame_not_tangent j t) k)
  refine ⟨T', hiso, ?_, fun i => ?_⟩
  · rw [hT't]
    exact hH.hasVerticalEnds_image hend _
  · obtain ⟨ε, hε, h⟩ := hb i
    exact ⟨ε, hε, fun t ht => by rw [hT'A]; exact h t ht⟩

/-! ### The normal form -/

/-- **The normal form of a framed tangle at the faces of its box.**  Every framed tangle is
fixed-end isotopic to a framed tangle whose arcs are vertical, and whose framing is
`(0, -1, 0)`, near the end points of the arcs. -/
theorem exists_fixedEndIsotopic_normal (T : FramedTangleB a c) :
    ∃ T' : FramedTangleB a c, T.FixedEndIsotopic T' ∧ T'.toTangleB.HasVerticalEnds ∧
      T'.HasBlackboardEnds := by
  obtain ⟨T₁, h₁, ht₁⟩ := T.exists_fixedEndIsotopic_transversal
  obtain ⟨T₂, e₂, h₂, hb₂⟩ := exists_fixedEndIsotopic_hasBlackboardEnds ht₁
  have ht₂ : ∀ i, (deriv (T₂.arc i) 0).2.2 ≠ 0 ∧ (deriv (T₂.arc i) 1).2.2 ≠ 0 := by
    intro i
    have e : T₂.arc i = T₁.arc i := by
      show T₂.toTangleB.arc i = _
      rw [e₂]
    rw [e]
    exact ht₁ i
  obtain ⟨T₃, h₃, hv₃, hb₃⟩ := exists_fixedEndIsotopic_hasVerticalEnds_of_transversal ht₂ hb₂
  exact ⟨T₃, h₁.trans (h₂.trans h₃), hv₃, hb₃⟩

end FramedTangleB
