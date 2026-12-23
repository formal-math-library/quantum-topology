/-
The normal form of a product of framed tangles: the two factors are made vertical near their
end points and given the framing `(0, -1, 0)` there, together with the product.
-/
import Canon.Lemmas.Tangle.FramedMapImage
import Canon.Lemmas.Tangle.FramedNormalForm

/-!
# The normal form of a product of framed tangles

Where two framed tangles are stacked, the arcs of the factors may be slanted or tangent to the
faces of the boxes, and the framing is `(0, -1, 0)` only at the end points themselves.  This
file brings the two factors of a product, together with the product, into the normal form in
which the arcs are vertical near their end points (`TangleB.HasVerticalEnds`) and the framing is
`(0, -1, 0)` there (`FramedTangleB.HasBlackboardEnds`), by three fixed-end isotopies of the kind
of `Canon.Lemmas.Tangle.FramedMapImage`:

* a vertical shear `(x, y, z) ↦ (x, y, z + l g (x, y, z))` with its differential as the rule
  for the framing, where `g` is near each end point a multiple of the `x`-coordinate, so that the
  differential keeps the vector `(0, -1, 0)` there: an arc of a framed tangle that is tangent to
  a face has a velocity with nonzero `x`-coordinate, because `(0, -1, 0)` is not tangent to it
  (`FramedTangleB.IsProduct.exists_transversal`);
* the identity of space with the rule `ν ↦ ν + χ ((0, -1, 0) - ν)`, where `χ` is a bump function
  at the end points (`FramedTangleB.IsProduct.exists_fixedEndIsotopic_hasBlackboardEnds`);
* the pull of `Canon.Lemmas.Tangle.JunctionPull` onto the vertical lines through the end points,
  with the framing vectors kept (`FramedTangleB.IsProduct.exists_hasVerticalEnds_of_transversal`).

## Main results

* `FramedTangleB.IsProduct.exists_normal`: the factors of a product of framed tangles and the
  product are fixed-end isotopic to framed tangles that form a product, with factors in normal
  form.  There are no hypotheses, and the factors may have closed components.
-/

open Set Filter Topology
open scoped ContDiff

namespace TangleB

/-- The derivative of a function on space in a direction is its derivative along the line in
that direction. -/
theorem fderiv_eq_deriv_line {g : ℝ × ℝ × ℝ → ℝ} (hg : Differentiable ℝ g) (p w : ℝ × ℝ × ℝ) :
    fderiv ℝ g p w = deriv (fun s : ℝ => g (p + s • w)) 0 := by
  have hγ : HasDerivAt (fun s : ℝ => p + s • w) w 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add p
  have hp : p + (0 : ℝ) • w = p := by rw [zero_smul, add_zero]
  have h1 : HasFDerivAt g (fderiv ℝ g p) (p + (0 : ℝ) • w) := by
    rw [hp]
    exact (hg p).hasFDerivAt
  exact (h1.comp_hasDerivAt (0 : ℝ) hγ).deriv.symm

variable {a c : ℕ}

/-- The points of an arc at the parameters near `0` and near `1` are near its end points. -/
theorem exists_pos_forall_dist_arc_lt (T : TangleB a c) (i : Fin a) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ ε : ℝ, 0 < ε ∧ (∀ t ∈ Icc 0 ε, dist (T.arc i t) (T.arc i 0) < ρ) ∧
      ∀ t ∈ Icc (1 - ε) 1, dist (T.arc i t) (T.arc i 1) < ρ := by
  have hcont : Continuous (T.arc i) := (T.arc_contDiff i).continuous
  obtain ⟨ε₀, hε₀, h0⟩ := Metric.continuous_iff.1 hcont 0 ρ hρ
  obtain ⟨ε₁, hε₁, h1⟩ := Metric.continuous_iff.1 hcont 1 ρ hρ
  have hl0 := min_le_left ε₀ ε₁
  have hl1 := min_le_right ε₀ ε₁
  have hpos : 0 < min ε₀ ε₁ := lt_min hε₀ hε₁
  refine ⟨min ε₀ ε₁ / 2, by positivity, fun t ht => h0 t ?_, fun t ht => h1 t ?_⟩
  · rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
    linarith [ht.2]
  · rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith [ht.2])]
    linarith [ht.1]

end TangleB

namespace FramedTangleB

variable {a c : ℕ}

/-! ### Tilting the arcs off the faces -/

/-- An arc of a framed tangle that is tangent to a face at an end point does not arrive there
in the direction of the `y`-axis, since the framing vector `(0, -1, 0)` is not tangent to it:
its velocity has a nonzero `x`-coordinate. -/
theorem fst_deriv_arc_ne_zero_of_snd_snd_eq_zero (S : FramedTangleB a c) (e : Fin a × Bool)
    (hz : (deriv (S.arc e.1) (if e.2 then 1 else 0)).2.2 = 0) :
    (deriv (S.arc e.1) (if e.2 then 1 else 0)).1 ≠ 0 := by
  obtain ⟨i, b⟩ := e
  intro hx
  have hτ : (if b then (1 : ℝ) else 0) ∈ Icc (0 : ℝ) 1 := by
    cases b
    · exact ⟨le_rfl, zero_le_one⟩
    · exact ⟨zero_le_one, le_rfl⟩
  have hfr : S.arcFrame i (if b then 1 else 0) = (0, -1, 0) := by
    cases b
    · exact S.arcFrame_zero i
    · exact S.arcFrame_one i
  obtain ⟨V, hV⟩ : ∃ V : ℝ × ℝ × ℝ, V = deriv (S.arc i) (if b then 1 else 0) := ⟨_, rfl⟩
  have hx' : V.1 = 0 := by rw [hV]; exact hx
  have hz' : V.2.2 = 0 := by rw [hV]; exact hz
  have hne : V ≠ 0 := by
    rw [hV]
    exact S.arc_deriv_ne_zero i _ hτ
  have hy : V.2.1 ≠ 0 := fun hy => hne (Prod.ext hx' (Prod.ext hy hz'))
  refine S.arcFrame_not_tangent i _ hτ (-1 / V.2.1) ?_
  rw [hfr, ← hV]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp [hx']
  · simp only [Prod.smul_snd, Prod.smul_fst, smul_eq_mul]
    field_simp
  · simp [hz']

/-- **A vertical shear carries a framed tangle, with its differential as the rule for the
framing.**  Let `g` be a smooth function on space with Lipschitz constant `C`, let `|k| C < 1`,
suppose that the shear `(x, y, z) ↦ (x, y, z + k g (x, y, z))` carries the underlying tangle of
`S`, and that the derivative of `g` in the direction `(0, -1, 0)` vanishes at the end points of
the arcs.  Then the shear and its differential carry `S`. -/
theorem isCarriedBy_shear (S : FramedTangleB a c) {g : ℝ × ℝ × ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ p q, |g p - g q| ≤ C * dist p q) {k : ℝ} (hk : |k| * C < 1)
    (hc : S.toTangleB.IsCarriedBy fun p => (p.1, p.2.1, p.2.2 + k * g p))
    (h0 : ∀ e, fderiv ℝ g (S.toTangleB.endPoint e) (0, -1, 0) = 0) :
    S.IsCarriedBy (fun p => (p.1, p.2.1, p.2.2 + k * g p))
      fun q => (q.2.1, q.2.2.1, q.2.2.2 + k * fderiv ℝ g q.1 q.2) := by
  have hgd : ∀ p, DifferentiableAt ℝ g p := fun p => (hg.differentiable (by simp)) p
  refine ⟨hc, ?_, fun p ν v hν hv r heq => ?_, fun i => ?_, fun i => ?_⟩
  · have h1 : ContDiff ℝ ∞ (fderiv ℝ g) := hg.fderiv_right (by simp)
    have h2 : ContDiff ℝ ∞ fun q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => fderiv ℝ g q.1 q.2 :=
      (h1.comp contDiff_fst).clm_apply contDiff_snd
    exact (contDiff_fst.comp contDiff_snd).prodMk
      ((contDiff_fst.comp (contDiff_snd.comp contDiff_snd)).prodMk
        ((contDiff_snd.comp (contDiff_snd.comp contDiff_snd)).add (contDiff_const.mul h2)))
  · -- the rule is the differential of the shear, which is injective
    have h1 : fderiv ℝ (fun q : ℝ × ℝ × ℝ => (q.1, q.2.1, q.2.2 + k * g q)) p (ν - r • v) =
        0 := by
      rw [map_sub, map_smul, fderiv_zShear_apply (hgd p) k ν]
      exact sub_eq_zero.2 heq
    exact S.ne_smul_of_mem_framing hν hv r
      (sub_eq_zero.1 (eq_zero_of_fderiv_zShear_eq_zero hg hC0 hC hk h1))
  · have := h0 (i, false)
    rw [S.toTangleB.endPoint_false] at this
    show ((0 : ℝ), (-1 : ℝ), (0 : ℝ) + k * fderiv ℝ g (S.arc i 0) (0, -1, 0)) = (0, -1, 0)
    rw [this, mul_zero, add_zero]
  · have := h0 (i, true)
    rw [S.toTangleB.endPoint_true] at this
    show ((0 : ℝ), (-1 : ℝ), (0 : ℝ) + k * fderiv ℝ g (S.arc i 1) (0, -1, 0)) = (0, -1, 0)
    rw [this, mul_zero, add_zero]

/-! ### The blackboard framing near the end points -/

/-- A framing vector at a point of an arc is the framing vector of the arc there. -/
theorem eq_arcFrame_of_mem_framing (S : FramedTangleB a c) {i : Fin a} {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) {ν : ℝ × ℝ × ℝ} (h : (S.arc i t, ν) ∈ S.framing) :
    ν = S.arcFrame i t := by
  rcases h with ⟨i', t', ht', e⟩ | ⟨j, t', e⟩
  · obtain ⟨e1, rfl⟩ := Prod.mk.inj e
    obtain ⟨rfl, rfl⟩ := S.arc_injective i i' t ht t' ht' e1
    rfl
  · exact absurd (Prod.mk.inj e).1 (S.arc_ne_circle i j t ht t')

/-- **Near the end points the framing can be moved to `(0, -1, 0)` along segments.**  Within
some distance of each end point of an arc of a framed tangle, no vector on the segment from a
framing vector to `(0, -1, 0)` is tangent to the tangle. -/
theorem exists_collar_radius (S : FramedTangleB a c) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ e : Fin a × Bool, ∀ p ν v, (p, ν) ∈ S.framing →
      (p, v) ∈ S.toTangleB.orientedCarrier → dist p (S.toTangleB.endPoint e) < ρ →
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ r : ℝ, ν + s • (((0 : ℝ), (-1 : ℝ), (0 : ℝ)) - ν) ≠ r • v := by
  have key : ∀ e : Fin a × Bool, ∃ ρ : ℝ, 0 < ρ ∧ ∀ p ν v, (p, ν) ∈ S.framing →
      (p, v) ∈ S.toTangleB.orientedCarrier → dist p (S.toTangleB.endPoint e) < ρ →
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ r : ℝ,
        ν + s • (((0 : ℝ), (-1 : ℝ), (0 : ℝ)) - ν) ≠ r • v := by
    rintro ⟨i, b⟩
    obtain ⟨τ, hτ⟩ : ∃ τ : ℝ, τ = if b then 1 else 0 := ⟨_, rfl⟩
    have hτI : τ ∈ Icc (0 : ℝ) 1 := by
      rw [hτ]
      cases b
      · exact ⟨le_rfl, zero_le_one⟩
      · exact ⟨zero_le_one, le_rfl⟩
    have hpt : S.toTangleB.endPoint (i, b) = S.arc i τ := by rw [hτ]; rfl
    have hfr : S.arcFrame i τ = (0, -1, 0) := by
      rw [hτ]
      cases b
      · exact S.arcFrame_zero i
      · exact S.arcFrame_one i
    obtain ⟨V, hV⟩ : ∃ V : ℝ × ℝ × ℝ, V = deriv (S.arc i) τ := ⟨_, rfl⟩
    have hVpos : 0 < V.1 * V.1 + V.2.2 * V.2.2 := by
      by_cases hz : V.2.2 = 0
      · have hx : V.1 ≠ 0 := by
          have := S.fst_deriv_arc_ne_zero_of_snd_snd_eq_zero (i, b)
            (by rw [hV, hτ] at hz; exact hz)
          rw [hV, hτ]
          exact this
        have := mul_self_pos.2 hx
        nlinarith [mul_self_nonneg V.2.2]
      · have := mul_self_pos.2 hz
        nlinarith [mul_self_nonneg V.1]
    -- two functions of the parameter that are positive near the end
    obtain ⟨f₁, hf₁⟩ : ∃ f₁ : ℝ → ℝ, ∀ t, f₁ t =
        V.1 * ((S.arcFrame i t).1 * (deriv (S.arc i) t).2.1 -
          (S.arcFrame i t).2.1 * (deriv (S.arc i) t).1) +
        V.2.2 * ((S.arcFrame i t).2.2 * (deriv (S.arc i) t).2.1 -
          (S.arcFrame i t).2.1 * (deriv (S.arc i) t).2.2) := ⟨_, fun _ => rfl⟩
    obtain ⟨f₂, hf₂⟩ : ∃ f₂ : ℝ → ℝ, ∀ t, f₂ t =
        V.1 * (deriv (S.arc i) t).1 + V.2.2 * (deriv (S.arc i) t).2.2 := ⟨_, fun _ => rfl⟩
    have hdc : Continuous (deriv (S.arc i)) := (S.arc_contDiff i).continuous_deriv (by simp)
    have hνc : Continuous (S.arcFrame i) := (S.arcFrame_contDiff i).continuous
    have hc₁ : Continuous f₁ := by
      rw [funext hf₁]
      exact (continuous_const.mul ((hνc.fst.mul hdc.snd.fst).sub (hνc.snd.fst.mul hdc.fst))).add
        (continuous_const.mul ((hνc.snd.snd.mul hdc.snd.fst).sub (hνc.snd.fst.mul hdc.snd.snd)))
    have hc₂ : Continuous f₂ := by
      rw [funext hf₂]
      exact (continuous_const.mul hdc.fst).add (continuous_const.mul hdc.snd.snd)
    have h1τ : 0 < f₁ τ := by
      rw [hf₁, hfr, ← hV]
      simpa using hVpos
    have h2τ : 0 < f₂ τ := by
      rw [hf₂, ← hV]
      exact hVpos
    have hopen : IsOpen {t : ℝ | 0 < f₁ t ∧ 0 < f₂ t} :=
      (isOpen_lt continuous_const hc₁).inter (isOpen_lt continuous_const hc₂)
    obtain ⟨η, hη, hball⟩ := Metric.isOpen_iff.1 hopen τ ⟨h1τ, h2τ⟩
    obtain ⟨ρ, hρ, hnear⟩ := Metric.eventually_nhds_iff.1
      (S.toTangleB.eventually_mem_carrier_imp_arc i hτI (Metric.ball_mem_nhds τ hη))
    refine ⟨ρ, hρ, fun p ν v hν hv hd s hs r heq => ?_⟩
    rw [hpt] at hd
    obtain ⟨t, ⟨ht1, ht2⟩, rfl⟩ := hnear hd (S.toTangleB.mem_carrier_iff_exists.2 ⟨v, hv⟩)
    have hνe := S.eq_arcFrame_of_mem_framing ht2 hν
    have h1 : (S.arc i t, deriv (S.arc i) t) ∈ S.toTangleB.orientedCarrier := by
      simpa using S.toTangleB.mem_orientedCarrier_arc i ht2 one_pos
    obtain ⟨k, hk, rfl⟩ := S.toTangleB.exists_pos_smul_eq_of_mem_orientedCarrier h1 hv
    obtain ⟨hp1, hp2⟩ := hball ht1
    rw [hf₁] at hp1
    rw [hf₂] at hp2
    rw [hνe] at heq
    have ex := congrArg Prod.fst heq
    have ey := congrArg (fun x : ℝ × ℝ × ℝ => x.2.1) heq
    have ez := congrArg (fun x : ℝ × ℝ × ℝ => x.2.2) heq
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub,
      Prod.snd_sub, smul_eq_mul] at ex ey ez
    have hzero : (1 - s) * (V.1 * ((S.arcFrame i t).1 * (deriv (S.arc i) t).2.1 -
          (S.arcFrame i t).2.1 * (deriv (S.arc i) t).1) +
        V.2.2 * ((S.arcFrame i t).2.2 * (deriv (S.arc i) t).2.1 -
          (S.arcFrame i t).2.1 * (deriv (S.arc i) t).2.2)) +
        s * (V.1 * (deriv (S.arc i) t).1 + V.2.2 * (deriv (S.arc i) t).2.2) = 0 := by
      linear_combination (V.1 * (deriv (S.arc i) t).2.1) * ex -
        (V.1 * (deriv (S.arc i) t).1 + V.2.2 * (deriv (S.arc i) t).2.2) * ey +
        (V.2.2 * (deriv (S.arc i) t).2.1) * ez
    have hA := mul_nonneg (sub_nonneg.2 hs.2) hp1.le
    rcases hs.1.eq_or_lt with h0 | h0
    · rw [← h0] at hzero
      linarith
    · have hB := mul_pos h0 hp2
      linarith
  choose ρ hρ hP using key
  obtain ⟨ρ₀, hρ₀, hle⟩ := NormalBand.exists_pos_forall_le ρ hρ
  exact ⟨ρ₀, hρ₀, fun e p ν v hν hv hd => hP e p ν v hν hv (hd.trans_le (hle e))⟩

/-- **Moving the framing towards `(0, -1, 0)` carries a framed tangle.**  Let `χ` be a smooth
function on space such that, at the points of `S` where `χ` does not vanish, the vector
`ν + χ ((0, -1, 0) - ν)` made from the framing vector `ν` is not tangent to `S`.  Then the
identity of space, with the rule that replaces `ν` by this vector, carries `S`. -/
theorem isCarriedBy_collar (S : FramedTangleB a c) {Φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hΦ : ∀ p, Φ p = p) {χ : ℝ × ℝ × ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hS : ∀ p ν v, (p, ν) ∈ S.framing → (p, v) ∈ S.toTangleB.orientedCarrier → χ p ≠ 0 →
      ∀ r : ℝ, ν + χ p • (((0 : ℝ), (-1 : ℝ), (0 : ℝ)) - ν) ≠ r • v) :
    S.IsCarriedBy Φ fun q => q.2 + χ q.1 • ((0, -1, 0) - q.2) := by
  obtain rfl : Φ = fun p => p := funext hΦ
  refine ⟨S.toTangleB.isCarriedBy_id, ?_, fun p ν v hν hv r => ?_, fun i => ?_, fun i => ?_⟩
  · exact contDiff_snd.add ((hχ.comp contDiff_fst).smul (contDiff_const.sub contDiff_snd))
  · rw [fderiv_fun_id, ContinuousLinearMap.id_apply]
    by_cases h0 : χ p = 0
    · show ν + χ p • (((0 : ℝ), (-1 : ℝ), (0 : ℝ)) - ν) ≠ r • v
      rw [h0, zero_smul, add_zero]
      exact S.ne_smul_of_mem_framing hν hv r
    · exact hS p ν v hν hv h0 r
  · show ((0 : ℝ), (-1 : ℝ), (0 : ℝ)) + χ (S.arc i 0) • (((0 : ℝ), (-1 : ℝ), (0 : ℝ)) -
      (0, -1, 0)) = (0, -1, 0)
    rw [sub_self, smul_zero, add_zero]
  · show ((0 : ℝ), (-1 : ℝ), (0 : ℝ)) + χ (S.arc i 1) • (((0 : ℝ), (-1 : ℝ), (0 : ℝ)) -
      (0, -1, 0)) = (0, -1, 0)
    rw [sub_self, smul_zero, add_zero]

section Product

variable {a₁ c₁ a₂ c₂ : ℕ} {S₁ : FramedTangleB a₁ c₁} {S₂ : FramedTangleB a₂ c₂}
  {T : FramedTangleB a c}

/-- **The factors of a product of framed tangles can be made transversal to the faces
together.**  Let `T` be a product of the framed tangles `S₁` and `S₂`.  Then `S₁`, `S₂` and `T`
are fixed-end isotopic to framed tangles `S₁'`, `S₂'` and `T'` such that `T'` is a product of
`S₁'` and `S₂'` and no arc of `S₁'` or `S₂'` is tangent, at an end point, to the face of the box
on which it ends. -/
theorem IsProduct.exists_transversal (h : S₁.IsProduct S₂ T) :
    ∃ (S₁' : FramedTangleB a₁ c₁) (S₂' : FramedTangleB a₂ c₂) (T' : FramedTangleB a c),
      S₁.FixedEndIsotopic S₁' ∧ S₂.FixedEndIsotopic S₂' ∧ T.FixedEndIsotopic T' ∧
      S₁'.IsProduct S₂' T' ∧
      (∀ i, (deriv (S₁'.arc i) 0).2.2 ≠ 0 ∧ (deriv (S₁'.arc i) 1).2.2 ≠ 0) ∧
      ∀ i, (deriv (S₂'.arc i) 0).2.2 ≠ 0 ∧ (deriv (S₂'.arc i) 1).2.2 ≠ 0 := by
  obtain ⟨g, hg, ⟨C, hC0, hC⟩, hz₂, hD₂, hz₁, hD₁⟩ := h.1.exists_pushField_of_weight 0
  obtain ⟨v, hv⟩ : ∃ v : ℝ × ℝ × ℝ, v = (0, 0, S₂.height) := ⟨_, rfl⟩
  rw [← hv] at hz₁ hD₁
  obtain ⟨g₁, hg₁e⟩ : ∃ g₁ : ℝ × ℝ × ℝ → ℝ, g₁ = fun p => g (p + v) := ⟨_, rfl⟩
  have hg₁ : ContDiff ℝ ∞ g₁ := by
    rw [hg₁e]
    exact hg.comp (contDiff_id.add contDiff_const)
  have hC₁ : ∀ p q, |g₁ p - g₁ q| ≤ C * dist p q := fun p q => by
    have := hC (p + v) (q + v)
    rw [dist_add_right] at this
    rw [hg₁e]
    exact this
  have hgd : Differentiable ℝ g := hg.differentiable (by simp)
  have hfd₁ : ∀ p w, fderiv ℝ g₁ p w = fderiv ℝ g (p + v) w := fun p w => by
    rw [hg₁e, fderiv_comp_add_right]
  -- the derivative of the push field along the arcs at their end points
  have hD₂' : ∀ e : Fin a₂ × Bool,
      0 ≤ S₂.toTangleB.inSign e * deriv (fun t => g (S₂.arc e.1 t)) (if e.2 then 1 else 0) ∧
      ((deriv (S₂.arc e.1) (if e.2 then 1 else 0)).2.2 = 0 →
        0 < S₂.toTangleB.inSign e *
          deriv (fun t => g (S₂.arc e.1 t)) (if e.2 then 1 else 0)) := by
    intro e
    obtain ⟨k, hk, hkd⟩ := hD₂ e (S₂.arc e.1) _
      ((S₂.arc_contDiff e.1).differentiable (by simp)).differentiableAt rfl
    rw [hkd, zero_mul, add_zero]
    exact ⟨mul_nonneg hk.le (mul_self_nonneg _), fun hz =>
      mul_pos hk (mul_self_pos.2 (S₂.fst_deriv_arc_ne_zero_of_snd_snd_eq_zero e hz))⟩
  have hD₁' : ∀ e : Fin a₁ × Bool,
      0 ≤ S₁.toTangleB.inSign e * deriv (fun t => g₁ (S₁.arc e.1 t)) (if e.2 then 1 else 0) ∧
      ((deriv (S₁.arc e.1) (if e.2 then 1 else 0)).2.2 = 0 →
        0 < S₁.toTangleB.inSign e *
          deriv (fun t => g₁ (S₁.arc e.1 t)) (if e.2 then 1 else 0)) := by
    intro e
    obtain ⟨k, hk, hkd⟩ := hD₁ e (fun t => S₁.arc e.1 t + v) _
      ((((S₁.arc_contDiff e.1).differentiable (by simp)).differentiableAt).add_const _) rfl
    have hderiv : deriv (fun t => S₁.arc e.1 t + v) (if e.2 then 1 else 0) =
        deriv (S₁.arc e.1) (if e.2 then 1 else 0) := deriv_add_const _
    rw [hderiv, zero_mul, add_zero] at hkd
    rw [hg₁e]
    rw [hkd]
    exact ⟨mul_nonneg hk.le (mul_self_nonneg _), fun hz =>
      mul_pos hk (mul_self_pos.2 (S₁.fst_deriv_arc_ne_zero_of_snd_snd_eq_zero e hz))⟩
  -- the push field does not change in the direction of the framing at the end points
  have hline : ∀ p : ℝ × ℝ × ℝ, deriv (fun s : ℝ => p + s • ((0 : ℝ), (-1 : ℝ), (0 : ℝ))) 0 =
      (0, -1, 0) := fun p => by
    have : HasDerivAt (fun s : ℝ => p + s • ((0 : ℝ), (-1 : ℝ), (0 : ℝ))) (0, -1, 0) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ((0 : ℝ), (-1 : ℝ), (0 : ℝ))).const_add p
    exact this.deriv
  have hldiff : ∀ p : ℝ × ℝ × ℝ,
      DifferentiableAt ℝ (fun s : ℝ => p + s • ((0 : ℝ), (-1 : ℝ), (0 : ℝ))) 0 := fun p =>
    (differentiableAt_id.smul_const _).const_add p
  have hfd₂0 : ∀ e, fderiv ℝ g (S₂.toTangleB.endPoint e) (0, -1, 0) = 0 := by
    intro e
    obtain ⟨k, hk, hkd⟩ := hD₂ e (fun s : ℝ => S₂.toTangleB.endPoint e + s • (0, -1, 0)) 0
      (hldiff _) (by simp)
    rw [hline] at hkd
    simp only [mul_zero, zero_mul, add_zero] at hkd
    rw [TangleB.fderiv_eq_deriv_line hgd]
    have hs := S₂.toTangleB.inSign_mul_self e
    rcases mul_eq_zero.1 hkd with h1 | h1
    · rw [h1, zero_mul] at hs
      exact absurd hs zero_ne_one
    · exact h1
  have hfd₁0 : ∀ e, fderiv ℝ g₁ (S₁.toTangleB.endPoint e) (0, -1, 0) = 0 := by
    intro e
    obtain ⟨k, hk, hkd⟩ := hD₁ e (fun s : ℝ => (S₁.toTangleB.endPoint e + v) + s • (0, -1, 0)) 0
      (hldiff _) (by simp)
    rw [hline] at hkd
    simp only [mul_zero, zero_mul, add_zero] at hkd
    rw [hfd₁, TangleB.fderiv_eq_deriv_line hgd]
    have hs := S₁.toTangleB.inSign_mul_self e
    rcases mul_eq_zero.1 hkd with h1 | h1
    · rw [h1, zero_mul] at hs
      exact absurd hs zero_ne_one
    · exact h1
  obtain ⟨l₂, hl₂, hS₂⟩ := TangleB.exists_isCarriedBy_shear S₂.toTangleB hg hC0 hC hz₂ hD₂'
  obtain ⟨l₁, hl₁, hS₁⟩ := TangleB.exists_isCarriedBy_shear S₁.toTangleB hg₁ hC0 hC₁
    (fun e => by rw [hg₁e]; exact hz₁ e) hD₁'
  obtain ⟨l, hl⟩ : ∃ l : ℝ, l = min (min l₁ l₂) (1 / (C + 1)) := ⟨_, rfl⟩
  have hl0 : 0 < l := by
    rw [hl]
    exact lt_min (lt_min hl₁ hl₂) (by positivity)
  have hlm₁ : l ∈ Ioc 0 l₁ := ⟨hl0, hl ▸ (min_le_left _ _).trans (min_le_left _ _)⟩
  have hlm₂ : l ∈ Ioc 0 l₂ := ⟨hl0, hl ▸ (min_le_left _ _).trans (min_le_right _ _)⟩
  have hlC : l * C < 1 := by
    have h1 : l ≤ 1 / (C + 1) := hl ▸ min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith
  have hkC : ∀ u ∈ Icc (0 : ℝ) 1, |u * l| * C < 1 := fun u hu => by
    rw [abs_of_nonneg (mul_nonneg hu.1 hl0.le)]
    nlinarith [mul_nonneg hl0.le hC0, hu.2, hu.1]
  obtain ⟨H, hH⟩ : ∃ H : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ,
      ∀ u p, H u p = (p.1, p.2.1, p.2.2 + u * l * g p) := ⟨_, fun _ _ => rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : ℝ → (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) → ℝ × ℝ × ℝ,
      ∀ u q, G u q = (q.2.1, q.2.2.1, q.2.2.2 + u * l * fderiv ℝ g q.1 q.2) :=
    ⟨_, fun _ _ => rfl⟩
  have hHs : ContDiff ℝ ∞ fun p : ℝ × (ℝ × ℝ × ℝ) => H p.1 p.2 := by
    have e : (fun p : ℝ × (ℝ × ℝ × ℝ) => H p.1 p.2) =
        fun p : ℝ × (ℝ × ℝ × ℝ) => (p.2.1, p.2.2.1, p.2.2.2 + p.1 * l * g p.2) :=
      funext fun p => hH _ _
    rw [e]
    exact (contDiff_fst.comp contDiff_snd).prodMk
      ((contDiff_fst.comp (contDiff_snd.comp contDiff_snd)).prodMk
        ((contDiff_snd.comp (contDiff_snd.comp contDiff_snd)).add
          ((contDiff_fst.mul contDiff_const).mul (hg.comp contDiff_snd))))
  have hGs : ContDiff ℝ ∞ fun p : ℝ × ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) => G p.1 p.2 := by
    have e : (fun p : ℝ × ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) => G p.1 p.2) =
        fun p : ℝ × ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) =>
          (p.2.2.1, p.2.2.2.1, p.2.2.2.2 + p.1 * l * fderiv ℝ g p.2.1 p.2.2) :=
      funext fun p => hG _ _
    rw [e]
    have h1 : ContDiff ℝ ∞ (fderiv ℝ g) := hg.fderiv_right (by simp)
    have h2 : ContDiff ℝ ∞ fun p : ℝ × ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) =>
        fderiv ℝ g p.2.1 p.2.2 :=
      (h1.comp (contDiff_fst.comp contDiff_snd)).clm_apply (contDiff_snd.comp contDiff_snd)
    have hν : ContDiff ℝ ∞ fun p : ℝ × ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) => p.2.2 :=
      contDiff_snd.comp contDiff_snd
    exact (contDiff_fst.comp hν).prodMk
      (((contDiff_fst.comp contDiff_snd).comp hν).prodMk
        (((contDiff_snd.comp contDiff_snd).comp hν).add
          ((contDiff_fst.mul contDiff_const).mul h2)))
  have hH0 : ∀ p, H 0 p = p := fun p => by
    rw [hH]
    simp
  have hG0 : ∀ q, G 0 q = q.2 := fun q => by
    rw [hG]
    simp
  have hc₂ : ∀ u ∈ Icc (0 : ℝ) 1, S₂.IsCarriedBy (H u) (G u) := fun u hu => by
    have e : H u = fun p => (p.1, p.2.1, p.2.2 + u * l * g p) := funext fun p => hH u p
    have e' : G u = fun q => (q.2.1, q.2.2.1, q.2.2.2 + u * l * fderiv ℝ g q.1 q.2) :=
      funext fun q => hG u q
    rw [e, e']
    exact S₂.isCarriedBy_shear hg hC0 hC (hkC u hu) ((hS₂ l hlm₂).1 u hu) hfd₂0
  have hconj : ∀ u p, H u (p + v) - v = (p.1, p.2.1, p.2.2 + u * l * g₁ p) := by
    intro u p
    rw [hH, hg₁e, hv]
    refine Prod.ext (by simp) (Prod.ext (by simp) ?_)
    show (p + (0, 0, S₂.height)).2.2 + u * l * g (p + (0, 0, S₂.height)) - S₂.height = _
    have : (p + ((0 : ℝ), (0 : ℝ), S₂.height)).2.2 = p.2.2 + S₂.height := rfl
    rw [this]
    ring
  have hc₁ : ∀ u ∈ Icc (0 : ℝ) 1, S₁.IsCarriedBy (fun p => H u (p + v) - v)
      fun q => G u (q.1 + v, q.2) := fun u hu => by
    have e : (fun p => H u (p + v) - v) = fun p => (p.1, p.2.1, p.2.2 + u * l * g₁ p) :=
      funext fun p => hconj u p
    have e' : (fun q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => G u (q.1 + v, q.2)) =
        fun q => (q.2.1, q.2.2.1, q.2.2.2 + u * l * fderiv ℝ g₁ q.1 q.2) :=
      funext fun q => by rw [hG, hfd₁]
    rw [e, e']
    exact S₁.isCarriedBy_shear hg₁ hC0 hC₁ (hkC u hu) ((hS₁ l hlm₁).1 u hu) hfd₁0
  rw [hv] at hc₁
  obtain ⟨T', hT, hi₁, hi₂, hprod⟩ := h.exists_fixedEndIsotopic_image hHs hGs hH0 hG0 hc₂ hc₁
  refine ⟨_, _, T', hi₁, hi₂, hT, hprod, fun i => ?_, fun i => ?_⟩
  · have key : ∀ τ, (deriv ((hc₁ 1 ⟨zero_le_one, le_rfl⟩).image.arc i) τ).2.2 =
        (deriv (S₁.arc i) τ).2.2 + l * deriv (fun t => g₁ (S₁.arc i t)) τ :=
      fun τ => (hc₁ 1 ⟨zero_le_one, le_rfl⟩).toTangleB.deriv_image_arc_snd_snd hg₁
        (fun p => by rw [← hv, hconj]; ring) i τ
    rw [key, key]
    exact ⟨(hS₁ l hlm₁).2 (i, false), (hS₁ l hlm₁).2 (i, true)⟩
  · have key : ∀ τ, (deriv ((hc₂ 1 ⟨zero_le_one, le_rfl⟩).image.arc i) τ).2.2 =
        (deriv (S₂.arc i) τ).2.2 + l * deriv (fun t => g (S₂.arc i t)) τ :=
      fun τ => (hc₂ 1 ⟨zero_le_one, le_rfl⟩).toTangleB.deriv_image_arc_snd_snd hg
        (fun p => by rw [hH]; ring) i τ
    rw [key, key]
    exact ⟨(hS₂ l hlm₂).2 (i, false), (hS₂ l hlm₂).2 (i, true)⟩

/-- **The framing of the factors of a product can be made `(0, -1, 0)` near their end points
together.**  Let `T` be a product of the framed tangles `S₁` and `S₂`.  Then `S₁`, `S₂` and `T`
are fixed-end isotopic to framed tangles `S₁'`, `S₂'` and `T'` such that `T'` is a product of
`S₁'` and `S₂'`, the arcs of `S₁'` and `S₂'` are those of `S₁` and `S₂`, and the framing of
`S₁'` and `S₂'` is `(0, -1, 0)` near the end points of their arcs. -/
theorem IsProduct.exists_fixedEndIsotopic_hasBlackboardEnds (h : S₁.IsProduct S₂ T) :
    ∃ (S₁' : FramedTangleB a₁ c₁) (S₂' : FramedTangleB a₂ c₂) (T' : FramedTangleB a c),
      S₁.FixedEndIsotopic S₁' ∧ S₂.FixedEndIsotopic S₂' ∧ T.FixedEndIsotopic T' ∧
      S₁'.IsProduct S₂' T' ∧ (∀ i, S₁'.arc i = S₁.arc i) ∧ (∀ i, S₂'.arc i = S₂.arc i) ∧
      S₁'.HasBlackboardEnds ∧ S₂'.HasBlackboardEnds := by
  classical
  have hp₁ := S₁.height_pos
  have hp₂ := S₂.height_pos
  obtain ⟨ρ₁, hρ₁, hR₁⟩ := S₁.exists_collar_radius
  obtain ⟨ρ₂, hρ₂, hR₂⟩ := S₂.exists_collar_radius
  obtain ⟨ρ, hρe⟩ : ∃ ρ : ℝ, ρ = min (min ρ₁ ρ₂) (min S₁.height S₂.height) := ⟨_, rfl⟩
  have hρ : 0 < ρ := by
    rw [hρe]
    exact lt_min (lt_min hρ₁ hρ₂) (lt_min hp₁ hp₂)
  have hρ1 : ρ ≤ ρ₁ := hρe ▸ (min_le_left _ _).trans (min_le_left _ _)
  have hρ2 : ρ ≤ ρ₂ := hρe ▸ (min_le_left _ _).trans (min_le_right _ _)
  have hρh1 : ρ ≤ S₁.height := hρe ▸ (min_le_right _ _).trans (min_le_left _ _)
  have hρh2 : ρ ≤ S₂.height := hρe ▸ (min_le_right _ _).trans (min_le_right _ _)
  -- a function that is `1` near the points where the factors end and vanishes away from them
  have : Fintype (TangleB.stackPoints S₁.toTangleB S₂.toTangleB) :=
    (TangleB.finite_stackPoints S₁.toTangleB S₂.toTangleB).fintype
  obtain ⟨φ, hφi, hφo⟩ : ∃ φ : ∀ E : TangleB.stackPoints S₁.toTangleB S₂.toTangleB,
      ContDiffBump (E : ℝ × ℝ × ℝ), (∀ E, (φ E).rIn = ρ / 2) ∧ ∀ E, (φ E).rOut = ρ :=
    ⟨fun E => ⟨ρ / 2, ρ, by positivity, by linarith⟩, fun E => rfl, fun E => rfl⟩
  obtain ⟨χ, hχe⟩ : ∃ χ : ℝ × ℝ × ℝ → ℝ, χ = fun p => 1 - ∏ E, (1 - φ E p) := ⟨_, rfl⟩
  have hχs : ContDiff ℝ ∞ χ := by
    rw [hχe]
    exact contDiff_const.sub (contDiff_prod fun E _ => contDiff_const.sub (φ E).contDiff)
  have hχ01 : ∀ p, χ p ∈ Icc (0 : ℝ) 1 := by
    intro p
    rw [hχe]
    have h0 : 0 ≤ ∏ E, (1 - φ E p) := Finset.prod_nonneg fun E _ => sub_nonneg.2 (φ E).le_one
    have h1 : ∏ E, (1 - φ E p) ≤ 1 := Finset.prod_le_one
      (fun E _ => sub_nonneg.2 (φ E).le_one) (fun E _ => sub_le_self _ (φ E).nonneg)
    exact ⟨by linarith, by linarith⟩
  have hχne : ∀ p, χ p ≠ 0 →
      ∃ E ∈ TangleB.stackPoints S₁.toTangleB S₂.toTangleB, dist p E < ρ := by
    intro p hp
    by_contra hcon
    apply hp
    have h0 : ∀ E : TangleB.stackPoints S₁.toTangleB S₂.toTangleB, φ E p = 0 := fun E =>
      (φ E).zero_of_le_dist (by rw [hφo]; exact not_lt.1 fun hlt => hcon ⟨E, E.2, hlt⟩)
    rw [hχe]
    simp [h0]
  have hχ1 : ∀ p, ∀ E ∈ TangleB.stackPoints S₁.toTangleB S₂.toTangleB, dist p E ≤ ρ / 2 →
      χ p = 1 := by
    intro p E hE hd
    have h1 : φ ⟨E, hE⟩ p = 1 :=
      (φ ⟨E, hE⟩).one_of_mem_closedBall (Metric.mem_closedBall.2 (by rw [hφi]; exact hd))
    have h2 : ∏ E', (1 - φ E' p) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ (⟨E, hE⟩ : TangleB.stackPoints S₁.toTangleB S₂.toTangleB))
        (by rw [h1, sub_self])
    rw [hχe]
    show 1 - ∏ E', (1 - φ E' p) = 1
    rw [h2, sub_zero]
  obtain ⟨G, hG⟩ : ∃ G : ℝ → (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) → ℝ × ℝ × ℝ,
      ∀ u q, G u q = q.2 + (u * χ q.1) • ((0, -1, 0) - q.2) := ⟨_, fun _ _ => rfl⟩
  have hGs : ContDiff ℝ ∞ fun p : ℝ × ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) => G p.1 p.2 := by
    have e : (fun p : ℝ × ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) => G p.1 p.2) =
        fun p : ℝ × ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) =>
          p.2.2 + (p.1 * χ p.2.1) • ((0, -1, 0) - p.2.2) := funext fun p => hG _ _
    rw [e]
    exact (contDiff_snd.comp contDiff_snd).add
      ((contDiff_fst.mul (hχs.comp (contDiff_fst.comp contDiff_snd))).smul
        (contDiff_const.sub (contDiff_snd.comp contDiff_snd)))
  have hu01 : ∀ u ∈ Icc (0 : ℝ) 1, ∀ p, u * χ p ∈ Icc (0 : ℝ) 1 := fun u hu p =>
    ⟨mul_nonneg hu.1 (hχ01 p).1, mul_le_one₀ hu.2 (hχ01 p).1 (hχ01 p).2⟩
  have hc₂ : ∀ u ∈ Icc (0 : ℝ) 1, S₂.IsCarriedBy (fun p => p) (G u) := fun u hu => by
    have e : G u = fun q => q.2 + (fun p => u * χ p) q.1 • ((0, -1, 0) - q.2) :=
      funext fun q => hG u q
    rw [e]
    refine S₂.isCarriedBy_collar (fun p => rfl) (contDiff_const.mul hχs)
      fun p ν w hν hw hne r => ?_
    have hχp : χ p ≠ 0 := fun h0 => hne (by show u * χ p = 0; rw [h0, mul_zero])
    obtain ⟨E, hE, hd⟩ := hχne p hχp
    obtain ⟨e₂, rfl⟩ := h.1.exists_endPoint_eq_of_dist_lt hE hρh1
      (S₂.toTangleB.mem_carrier_iff_exists.2 ⟨w, hw⟩) hd
    exact hR₂ e₂ p ν w hν hw (hd.trans_le hρ2) (u * χ p) (hu01 u hu p) r
  have hc₁ : ∀ u ∈ Icc (0 : ℝ) 1,
      S₁.IsCarriedBy (fun p => (fun p => p) (p + (0, 0, S₂.height)) - (0, 0, S₂.height))
        fun q => G u (q.1 + (0, 0, S₂.height), q.2) := fun u hu => by
    have e : (fun q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => G u (q.1 + (0, 0, S₂.height), q.2)) =
        fun q => q.2 + (fun p => u * χ (p + (0, 0, S₂.height))) q.1 • ((0, -1, 0) - q.2) :=
      funext fun q => hG u _
    rw [e]
    refine S₁.isCarriedBy_collar (fun p => add_sub_cancel_right p _)
      (contDiff_const.mul (hχs.comp (contDiff_id.add contDiff_const)))
      fun p ν w hν hw hne r => ?_
    have hχp : χ (p + (0, 0, S₂.height)) ≠ 0 := fun h0 =>
      hne (by show u * χ (p + (0, 0, S₂.height)) = 0; rw [h0, mul_zero])
    obtain ⟨E, hE, hd⟩ := hχne _ hχp
    have hd' : dist p (E - (0, 0, S₂.height)) < ρ := by
      rwa [← dist_add_right p (E - (0, 0, S₂.height)) (0, 0, S₂.height), sub_add_cancel]
    obtain ⟨e₁, he₁⟩ := h.1.exists_endPoint_eq_sub_of_dist_lt hE hρh2
      (S₁.toTangleB.mem_carrier_iff_exists.2 ⟨w, hw⟩) hd'
    rw [he₁] at hd'
    exact hR₁ e₁ p ν w hν hw (hd'.trans_le hρ1) _ (hu01 u hu _) r
  obtain ⟨T', hT, hi₁, hi₂, hprod⟩ := h.exists_fixedEndIsotopic_image (H := fun _ p => p)
    contDiff_snd hGs (fun p => rfl) (fun q => by rw [hG, zero_mul, zero_smul, add_zero]) hc₂ hc₁
  refine ⟨_, _, T', hi₁, hi₂, hT, hprod, fun i => ?_, fun i => rfl, fun i => ?_, fun i => ?_⟩
  · funext t
    show S₁.arc i t + (0, 0, S₂.height) - (0, 0, S₂.height) = S₁.arc i t
    rw [add_sub_cancel_right]
  · obtain ⟨ε, hε, h0, h1⟩ := S₁.toTangleB.exists_pos_forall_dist_arc_lt i (half_pos hρ)
    refine ⟨ε, hε, fun t ht => ?_⟩
    show G 1 (S₁.arc i t + (0, 0, S₂.height), S₁.arcFrame i t) = (0, -1, 0)
    have hχt : χ (S₁.arc i t + (0, 0, S₂.height)) = 1 := by
      rcases ht with ht | ht
      · refine hχ1 _ (S₁.arc i 0 + (0, 0, S₂.height)) (Or.inr ⟨(i, false), ?_⟩) ?_
        · show S₁.toTangleB.endPoint (i, false) + (0, 0, S₂.height) = _
          rw [S₁.toTangleB.endPoint_false]
        · rw [dist_add_right]
          exact (h0 t ht).le
      · refine hχ1 _ (S₁.arc i 1 + (0, 0, S₂.height)) (Or.inr ⟨(i, true), ?_⟩) ?_
        · show S₁.toTangleB.endPoint (i, true) + (0, 0, S₂.height) = _
          rw [S₁.toTangleB.endPoint_true]
        · rw [dist_add_right]
          exact (h1 t ht).le
    rw [hG, hχt, mul_one, one_smul, add_sub_cancel]
  · obtain ⟨ε, hε, h0, h1⟩ := S₂.toTangleB.exists_pos_forall_dist_arc_lt i (half_pos hρ)
    refine ⟨ε, hε, fun t ht => ?_⟩
    show G 1 (S₂.arc i t, S₂.arcFrame i t) = (0, -1, 0)
    have hχt : χ (S₂.arc i t) = 1 := by
      rcases ht with ht | ht
      · exact hχ1 _ (S₂.arc i 0) (Or.inl ⟨(i, false), S₂.toTangleB.endPoint_false i⟩)
          (h0 t ht).le
      · exact hχ1 _ (S₂.arc i 1) (Or.inl ⟨(i, true), S₂.toTangleB.endPoint_true i⟩)
          (h1 t ht).le
    rw [hG, hχt, mul_one, one_smul, add_sub_cancel]

/-! ### Pulling the ends onto vertical lines -/

/-- **The stages of a pull carry a framed tangle, with the framing vectors kept.**  Suppose
that a stage of a pull carries the underlying tangle of `S` and that, within the distance `3 r`
of the points of the pull, the framing vectors of `S` are `(0, -1, 0)` and no velocity of `S` is
horizontal.  Then the stage, with the rule that keeps the framing vectors, carries `S`. -/
theorem _root_.TangleB.IsPull.isCarriedBy_framed {ι : Type*} {E : ι → ℝ × ℝ × ℝ} {r : ℝ}
    {H : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hH : TangleB.IsPull E r H) (S : FramedTangleB a c) {u : ℝ}
    (hc : S.toTangleB.IsCarriedBy (H u))
    (hfr : ∀ e, ∀ q ∈ S.framing, dist q.1 (E e) < 3 * r → q.2 = (0, -1, 0))
    (hreg : ∀ e, ∀ q ∈ S.toTangleB.orientedCarrier, dist q.1 (E e) < 3 * r → q.2.2.2 ≠ 0) :
    S.IsCarriedBy (H u) fun q => q.2 := by
  refine ⟨hc, contDiff_snd, fun p ν v hν hv k heq => ?_, fun i => rfl, fun i => rfl⟩
  by_cases hnear : ∃ e, dist p (E e) < 3 * r
  · -- near a point of the pull: the framing vector is horizontal, the velocity is not
    obtain ⟨e, he⟩ := hnear
    have hν0 : ν = (0, -1, 0) := hfr e (p, ν) hν he
    have hv0 : v.2.2 ≠ 0 := hreg e (p, v) hv he
    have hz := congrArg (fun x : ℝ × ℝ × ℝ => x.2.2) heq
    simp only [Prod.smul_snd, smul_eq_mul, hH.fderiv_snd_snd] at hz
    rw [hν0] at hz
    have hk : k = 0 := by
      rcases mul_eq_zero.1 hz.symm with h1 | h1
      · exact h1
      · exact absurd h1 hv0
    have hy := congrArg (fun x : ℝ × ℝ × ℝ => x.2.1) heq
    simp only [hν0, hk, zero_smul] at hy
    norm_num at hy
  · -- away from the points of the pull the stage is the identity
    have hev : H u =ᶠ[𝓝 p] id := by
      filter_upwards [Metric.ball_mem_nhds p hH.pos] with q hq
      refine hH.off u q fun e => ?_
      have h1 : 3 * r ≤ dist p (E e) := not_lt.1 fun hlt => hnear ⟨e, hlt⟩
      have h2 := dist_triangle p q (E e)
      rw [Metric.mem_ball] at hq
      rw [dist_comm p q] at h2
      linarith
    rw [hev.fderiv_eq, fderiv_id, ContinuousLinearMap.id_apply] at heq
    exact S.ne_smul_of_mem_framing hν hv k heq

/-- **A product of framed tangles with transversal ends and the framing `(0, -1, 0)` near the
ends has a normal form with vertical ends.**  Let `T` be a product of the framed tangles `S₁`
and `S₂`, no arc of which is tangent to a face of its box at an end point, and whose framing is
`(0, -1, 0)` near the end points of the arcs.  Then `S₁`, `S₂` and `T` are fixed-end isotopic to
framed tangles `S₁'`, `S₂'` and `T'` such that `T'` is a product of `S₁'` and `S₂'`, the arcs of
`S₁'` and `S₂'` are vertical near their end points, and their framing is `(0, -1, 0)` there. -/
theorem IsProduct.exists_hasVerticalEnds_of_transversal (h : S₁.IsProduct S₂ T)
    (ht₁ : ∀ i, (deriv (S₁.arc i) 0).2.2 ≠ 0 ∧ (deriv (S₁.arc i) 1).2.2 ≠ 0)
    (ht₂ : ∀ i, (deriv (S₂.arc i) 0).2.2 ≠ 0 ∧ (deriv (S₂.arc i) 1).2.2 ≠ 0)
    (hb₁ : S₁.HasBlackboardEnds) (hb₂ : S₂.HasBlackboardEnds) :
    ∃ (S₁' : FramedTangleB a₁ c₁) (S₂' : FramedTangleB a₂ c₂) (T' : FramedTangleB a c),
      S₁.FixedEndIsotopic S₁' ∧ S₂.FixedEndIsotopic S₂' ∧ T.FixedEndIsotopic T' ∧
      S₁'.IsProduct S₂' T' ∧ S₁'.toTangleB.HasVerticalEnds ∧ S₂'.toTangleB.HasVerticalEnds ∧
      S₁'.HasBlackboardEnds ∧ S₂'.HasBlackboardEnds := by
  obtain ⟨ρ₁, hρ₁, hB₁⟩ := hb₁.exists_pos_forall_mem_framing
  obtain ⟨ρ₂, hρ₂, hB₂⟩ := hb₂.exists_pos_forall_mem_framing
  obtain ⟨r, H, hrr, hrh1, hrh2, hH, hc₂, hc₁, hreg₂, hreg₁⟩ :=
    h.1.exists_isPull ht₁ ht₂ (r₀ := min ρ₁ ρ₂ / 3) (by have := lt_min hρ₁ hρ₂; positivity)
  have hr1 : 3 * r ≤ ρ₁ := by linarith [min_le_left ρ₁ ρ₂]
  have hr2 : 3 * r ≤ ρ₂ := by linarith [min_le_right ρ₁ ρ₂]
  have hfr₂ : ∀ e : TangleB.stackPoints S₁.toTangleB S₂.toTangleB, ∀ q ∈ S₂.framing,
      dist q.1 (e : ℝ × ℝ × ℝ) < 3 * r → q.2 = (0, -1, 0) := by
    intro e q hq hd
    obtain ⟨q₀, hq₀, hq₀e⟩ := S₂.exists_orientedCarrier_fst_eq_of_mem_framing hq
    have hqc : q.1 ∈ S₂.toTangleB.carrier :=
      S₂.toTangleB.mem_carrier_iff_exists.2 ⟨q₀.2, by rw [← hq₀e]; exact hq₀⟩
    obtain ⟨e₂, he₂⟩ := h.1.exists_endPoint_eq_of_dist_lt e.2 hrh1 hqc hd
    rw [he₂, TangleB.dist_lt_iff] at hd
    have hz := abs_lt.1 hd.2.2
    refine hB₂ q hq ?_
    rcases (S₂.toTangleB.endPoint_mem_endLines e₂).2.2.2 with h0 | h0
    · exact Or.inl (by rw [h0] at hz; linarith [hz.2])
    · exact Or.inr (by rw [h0] at hz; linarith [hz.1])
  have hfr₁ : ∀ e : TangleB.stackPoints S₁.toTangleB S₂.toTangleB, ∀ q ∈ S₁.framing,
      dist q.1 ((e : ℝ × ℝ × ℝ) - (0, 0, S₂.height)) < 3 * r → q.2 = (0, -1, 0) := by
    intro e q hq hd
    obtain ⟨q₀, hq₀, hq₀e⟩ := S₁.exists_orientedCarrier_fst_eq_of_mem_framing hq
    have hqc : q.1 ∈ S₁.toTangleB.carrier :=
      S₁.toTangleB.mem_carrier_iff_exists.2 ⟨q₀.2, by rw [← hq₀e]; exact hq₀⟩
    obtain ⟨e₁, he₁⟩ := h.1.exists_endPoint_eq_sub_of_dist_lt e.2 hrh2 hqc hd
    rw [he₁, TangleB.dist_lt_iff] at hd
    have hz := abs_lt.1 hd.2.2
    refine hB₁ q hq ?_
    rcases (S₁.toTangleB.endPoint_mem_endLines e₁).2.2.2 with h0 | h0
    · exact Or.inl (by rw [h0] at hz; linarith [hz.2])
    · exact Or.inr (by rw [h0] at hz; linarith [hz.1])
  have hf₂ : ∀ u ∈ Icc (0 : ℝ) 1, S₂.IsCarriedBy (H u) fun q => q.2 := fun u hu =>
    hH.isCarriedBy_framed S₂ (hc₂ u hu) hfr₂ fun e => hreg₂ e e.2
  have hf₁ : ∀ u ∈ Icc (0 : ℝ) 1,
      S₁.IsCarriedBy (fun p => H u (p + (0, 0, S₂.height)) - (0, 0, S₂.height))
        fun q => (fun q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => q.2) (q.1 + (0, 0, S₂.height), q.2) :=
    fun u hu => (hH.conj (0, 0, S₂.height)).isCarriedBy_framed S₁ (hc₁ u hu) hfr₁
      fun e => hreg₁ e e.2
  obtain ⟨T', hT, hi₁, hi₂, hprod⟩ := h.exists_fixedEndIsotopic_image
    (G := fun _ q => q.2) hH.contDiff (contDiff_snd.comp contDiff_snd) hH.zero (fun q => rfl)
    hf₂ hf₁
  exact ⟨(hf₁ 1 ⟨zero_le_one, le_rfl⟩).image, (hf₂ 1 ⟨zero_le_one, le_rfl⟩).image, T', hi₁, hi₂,
    hT, hprod,
    (hH.conj (0, 0, S₂.height)).hasVerticalEnds_image
      (TangleB.exists_arc_eq_stackPoint_sub S₁.toTangleB S₂.toTangleB)
      (hf₁ 1 ⟨zero_le_one, le_rfl⟩).toTangleB,
    hH.hasVerticalEnds_image (TangleB.exists_arc_eq_stackPoint S₁.toTangleB S₂.toTangleB)
      (hf₂ 1 ⟨zero_le_one, le_rfl⟩).toTangleB,
    hb₁, hb₂⟩

/-! ### The normal form -/

/-- **The normal form of a product of framed tangles.**  Let `T` be a product of the framed
tangles `S₁` and `S₂`.  Then `S₁`, `S₂` and `T` are fixed-end isotopic to framed tangles `S₁'`,
`S₂'` and `T'` such that `T'` is a product of `S₁'` and `S₂'`, the arcs of `S₁'` and `S₂'` are
vertical near their end points, and the framing of `S₁'` and `S₂'` is `(0, -1, 0)` there.
Nothing is assumed on the way the arcs of `S₁` and `S₂` meet the faces of their boxes, nor on
their framing, and the factors may have closed components. -/
theorem IsProduct.exists_normal (h : S₁.IsProduct S₂ T) :
    ∃ (S₁' : FramedTangleB a₁ c₁) (S₂' : FramedTangleB a₂ c₂) (T' : FramedTangleB a c),
      S₁.FixedEndIsotopic S₁' ∧ S₂.FixedEndIsotopic S₂' ∧ T.FixedEndIsotopic T' ∧
      S₁'.IsProduct S₂' T' ∧ S₁'.toTangleB.HasVerticalEnds ∧ S₂'.toTangleB.HasVerticalEnds ∧
      S₁'.HasBlackboardEnds ∧ S₂'.HasBlackboardEnds := by
  obtain ⟨R₁, R₂, R, j₁, j₂, j, hR, ht₁, ht₂⟩ := h.exists_transversal
  obtain ⟨Q₁, Q₂, Q, k₁, k₂, k, hQ, ha₁, ha₂, hb₁, hb₂⟩ :=
    hR.exists_fixedEndIsotopic_hasBlackboardEnds
  obtain ⟨P₁, P₂, P, l₁, l₂, l, hP, hv₁, hv₂, hb₁', hb₂'⟩ :=
    hQ.exists_hasVerticalEnds_of_transversal (fun i => by rw [ha₁]; exact ht₁ i)
      (fun i => by rw [ha₂]; exact ht₂ i) hb₁ hb₂
  exact ⟨P₁, P₂, P, (j₁.trans k₁).trans l₁, (j₂.trans k₂).trans l₂, (j.trans k).trans l, hP,
    hv₁, hv₂, hb₁', hb₂'⟩

end Product

end FramedTangleB
