import Canon.Lemmas.Manifold3.SeifertFibred.BundleMap
import Canon.Lemmas.Manifold3.SeifertFibred.Invariants

/-!
# Matched tubes of two Seifert fibrations

Given a homeomorphism of the spaces of fibres and two sections of equal index at a point and at its
image, where the multiplicities agree, the two fibrations have positive tubes of one type over a
chart and its image: a tube is adapted to the image of the chart, its type is fixed modulo the
multiplicity by the index, and a twist of the solid torus makes the types equal.

* `Manifold3.SeifertFibration.IsTubeChart.exists_positive`, `exists_shrink`, `exists_twist`:
  changes of a tube over a chart.
* `Manifold3.SeifertFibration.exists_matched_tubes`: the matched tubes.
-/

open Set Filter Topology
open scoped Manifold

namespace Manifold3

variable {M : Type*} [TopologicalSpace M] {S : SeifertFibration M} {p : ℤ} {q : ℕ}
  {φ : ℂ × Circle → M} {j : ℂ → Quotient S.fibres}

/-- A tube over a chart gives one over the chart composed with a shrinking of the plane into a
disc. -/
theorem SeifertFibration.IsTubeChart.exists_shrink (h : S.IsTubeChart p q φ j) {ρ : ℝ}
    (hρ : 0 < ρ) : ∃ φ', S.IsTubeChart p q φ' (fun v => j (discMap 0 ρ v)) := by
  have hq := h.isTube.ne_zero
  have hr : ∀ v : ℂ, 0 < ρ * (√(1 + ‖v‖ ^ 2))⁻¹ := fun v => by positivity
  obtain ⟨Z, hZ, hZp, hZa⟩ := exists_tubeMap (p := p) hq (isOpenEmbedding_discMap 0 hρ)
    (discMap_zero 0 ρ) (c := fun v => (((ρ * (√(1 + ‖v‖ ^ 2))⁻¹) ^ (q⁻¹ : ℝ) : ℝ) : ℂ))
    (Complex.continuous_ofReal.comp ((continuous_const.mul
      (Continuous.inv₀ (by fun_prop) fun v : ℂ => (Real.sqrt_pos.2 (by positivity)).ne')).rpow_const
        fun v => Or.inl (hr v).ne')).continuousOn
    fun v _ => by
      rw [← Complex.ofReal_pow, Real.rpow_inv_natCast_pow (hr v).le hq]
      simp [discMap]
  refine ⟨φ ∘ Z, ⟨h.isTube.isOpenEmbedding.comp hZ, h.isTube.isCoprime, hq, fun a x => ?_⟩,
    h.isOpenEmbedding.comp (isOpenEmbedding_discMap 0 hρ), fun a => ?_⟩
  · simp only [Function.comp_apply, h.isTube.rel_iff, hZa]
  · show j (discMap 0 ρ (tubeProj p q a)) = S.fibreMk (φ (Z a))
    rw [← hZp, h.fibreMk_eq]

variable [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M]
  {o : Manifold.Orientation (𝓡 3) M}

/-- Over every chart of a tube there is a positive tube of the same multiplicity. -/
theorem SeifertFibration.IsTubeChart.exists_positive (o : Manifold.Orientation (𝓡 3) M)
    (h : S.IsTubeChart p q φ j) :
    ∃ p' φ', S.IsTubeChart p' q φ' j ∧ IsPositiveAt o φ' (0, 1) := by
  rcases forall_isPositiveAt_or_invTorus o h.isTube.isOpenEmbedding with hp | hp
  · exact ⟨p, φ, h, hp _⟩
  · exact ⟨-p, _, h.inv, hp _⟩

/-- A twist of the solid torus changes `p` by any multiple of `q`, over the same chart, and keeps
positivity. -/
theorem SeifertFibration.IsTubeChart.exists_twist (h : S.IsTubeChart p q φ j)
    (hpos : IsPositiveAt o φ (0, 1)) (k : ℤ) :
    ∃ φ', S.IsTubeChart (p - k * q) q φ' j ∧ IsPositiveAt o φ' (0, 1) := by
  let Z : ℂ × Circle ≃ₜ ℂ × Circle :=
    { toFun := fun a => (((a.2 ^ k : Circle) : ℂ) * a.1, a.2)
      invFun := fun a => (((a.2 ^ (-k) : Circle) : ℂ) * a.1, a.2)
      left_inv := fun a => by simp [zpow_ne_zero k (Circle.coe_ne_zero a.2)]
      right_inv := fun a => by simp [zpow_ne_zero k (Circle.coe_ne_zero a.2)]
      continuous_toFun := ((continuous_circleCoe.comp ((continuous_zpow k).comp continuous_snd)).mul
        continuous_fst).prodMk continuous_snd
      continuous_invFun :=
        ((continuous_circleCoe.comp ((continuous_zpow (-k)).comp continuous_snd)).mul
        continuous_fst).prodMk continuous_snd }
  have hZ : ∀ a, Z a = (((a.2 ^ k : Circle) : ℂ) * a.1, a.2) := fun a => rfl
  refine ⟨φ ∘ Z, ⟨⟨h.isTube.isOpenEmbedding.comp Z.isOpenEmbedding,
    h.isTube.isCoprime.add_mul_right_left (-k) |> fun e => by
      rwa [neg_mul, ← sub_eq_add_neg] at e, h.isTube.ne_zero, fun a x => ?_⟩,
    h.isOpenEmbedding, fun a => ?_⟩, ?_⟩
  · have key : ∀ θ, Z (tubeAct (p - k * q) q θ a) = tubeAct p q θ (Z a) := fun θ => by
      simp only [hZ, tubeAct, Prod.mk.injEq, and_true, ← mul_assoc, ← Circle.coe_mul]
      rw [mul_zpow, ← zpow_natCast, ← zpow_mul]
      congr 2
      rw [mul_right_comm, ← zpow_add, mul_comm (q : ℤ), add_sub_cancel]
    simp only [Function.comp_apply, h.isTube.rel_iff, key]
  · rw [Function.comp_apply, ← h.fibreMk_eq]
    congr 1
    simp only [hZ, tubeProj, mul_pow, ← Circle.coe_pow]
    rw [mul_comm ((↑((a.2 ^ k) ^ q) : ℂ)), mul_assoc, ← Circle.coe_mul]
    congr 2
    rw [← zpow_natCast, ← zpow_mul, ← zpow_add]
    congr 1
    ring
  · refine IsPositiveAt.comp_cover (Z := Z)
      (f := fun x : ℂ × ℝ => (((Circle.exp x.2) ^ k : Circle) * x.1, x.2))
      (by simpa [hZ] using hpos) (by simp) ?_ ?_
    · filter_upwards with x
      simp [hZ, coverMap]
    · refine isOrientationPreservingAt_of_homotopy (Continuous.continuousAt
        (((continuous_circleCoe.comp ((continuous_zpow k).comp
          (Circle.exp.continuous.comp continuous_snd))).mul continuous_fst).prodMk continuous_snd))
        one_pos (fun s x => ((Circle.exp ((1 - s) * (k * x.2)) : ℂ) * x.1, x.2))
        (Continuous.continuousOn (by fun_prop))
        (fun x _ => by simp [← Circle.exp_intCast_mul]) (fun x _ => by simp)
        fun s _ x hx h0 => hx.2 ?_
      simp only [Prod.ext_iff, Prod.fst_zero, Prod.snd_zero] at h0
      exact Prod.ext ((mul_eq_zero.1 h0.1).resolve_left (Circle.coe_ne_zero _)) h0.2

variable {M' : Type*} [TopologicalSpace M'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M']
  [IsManifold (𝓡 3) 1 M'] {S' : SeifertFibration M'} {o' : Manifold.Orientation (𝓡 3) M'}

/-- **Matched tubes.** Where a homeomorphism of the spaces of fibres relates points of one
multiplicity and one index of two sections, positive tubes of one type lie over a chart at the
point and over its image. -/
theorem SeifertFibration.exists_matched_tubes (f : Quotient S.fibres ≃ₜ Quotient S'.fibres)
    {p₀ p₀' : ℤ} {φ₀ : ℂ × Circle → M} {j₀ : ℂ → Quotient S.fibres} {φ₀' : ℂ × Circle → M'}
    {j₀' : ℂ → Quotient S'.fibres} (h₀ : S.IsTubeChart p₀ q φ₀ j₀)
    (h₀' : S'.IsTubeChart p₀' q φ₀' j₀') (hb : f (j₀ 0) = j₀' 0)
    {F : Set (Quotient S.fibres)} {F' : Set (Quotient S'.fibres)} {s : Quotient S.fibres → M}
    {s' : Quotient S'.fibres → M'} (hs : S.IsSectionOn univ F s) (hs' : S'.IsSectionOn univ F' s')
    {d : ℤ} (hd : S.HasIndex o s (j₀ 0) d) (hd' : S'.HasIndex o' s' (j₀' 0) d) :
    ∃ (p : ℤ) (φ : ℂ × Circle → M) (φ' : ℂ × Circle → M') (j : ℂ → Quotient S.fibres),
      S.IsTubeChart p q φ j ∧ IsPositiveAt o φ (0, 1) ∧ j 0 = j₀ 0 ∧
        S'.IsTubeChart p q φ' (f ∘ j) ∧ IsPositiveAt o' φ' (0, 1) := by
  obtain ⟨p₁, q₁, φ₁, ρ, hρ, hφ₁, hfib⟩ := S'.exists_adapted_tube
    TopManifold.boundary_eq_empty_of_chartedSpace (f.isOpenEmbedding.comp h₀.isOpenEmbedding)
  have h₁ : S'.IsTubeChart p₁ q₁ φ₁ (f ∘ fun v => j₀ (discMap 0 ρ v)) :=
    ⟨hφ₁, f.isOpenEmbedding.comp (h₀.isOpenEmbedding.comp (isOpenEmbedding_discMap 0 hρ)),
      fun a => (hfib a).symm⟩
  obtain rfl : q₁ = q := h₁.multiplicity_eq h₀' (by simp [discMap_zero, hb])
  obtain ⟨φ₂, h₂⟩ := h₀.exists_shrink hρ
  obtain ⟨p, φ, h, hpos⟩ := h₂.exists_positive o
  obtain ⟨p', φ', h', hpos'⟩ := h₁.exists_positive o'
  obtain ⟨a, ha⟩ := h.exists_det_index hpos hs (by simpa [discMap_zero] using hd)
  obtain ⟨a', ha'⟩ := h'.exists_det_index hpos' hs' (by simpa [discMap_zero, hb] using hd')
  have hcop : IsCoprime (q₁ : ℤ) d := ⟨a, -p, by linarith⟩
  obtain ⟨k, hk⟩ : (q₁ : ℤ) ∣ p' - p :=
    hcop.dvd_of_dvd_mul_left ⟨a' - a, by linear_combination ha - ha'⟩
  obtain ⟨φ'', h'', hpos''⟩ := h'.exists_twist hpos' k
  rw [show p' - k * q₁ = p by linear_combination hk] at h''
  exact ⟨p, φ, φ'', _, h, hpos, by simp [discMap_zero], h'', hpos''⟩

end Manifold3
