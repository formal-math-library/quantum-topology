import Canon.Lemmas.Skein.SLnCut.TwistStrand

/-!
# Profiles of turns along a strand

An angle `φ` that turns the framing upright along a strand, a cut-off `ρ` near the strand and a
profile `g` of turns along it change a turning into one whose angle on the strand is `φ + 2πg`
and which does not contract where the profile is no integer.

## Main definitions

* `Skein.SLnCut.bendContr β ρ γ`, `Skein.SLnCut.bendAngle θ ρ φ g`.

## Main results

* `Skein.SLnCut.IsStrand.exists_uprightAngle`: upright angles exist.
* `Skein.SLnCut.IsStrand.isTurning_bend`: the changed turning.
* `Skein.SLnCut.IsStrand.bendAngle_congr`: profiles agreeing up to full turns.
-/

open scoped Manifold ContDiff Topology
open Set Filter Bundle Real

noncomputable section

namespace Skein.SLnCut

open Fibred KRel

/-- The contraction `β`, switched off along the strand where `γ = 1`. -/
def bendContr (β ρ : Coords → ℝ) (γ : ℝ → ℝ) (q : Coords) : ℝ :=
  β q * (1 - γ (q 0) * ρ q)

/-- The angle `θ`, changed to `φ` plus `g` turns along the strand. -/
def bendAngle (θ ρ : Coords → ℝ) (φ g : ℝ → ℝ) (q : Coords) : ℝ :=
  θ q + ρ q * (φ (q 0) - θ q) + 2 * π * g (q 0) * ρ q

/-- Turning a part with positive second coordinate upright. -/
theorem exists_turnLin_arctan {θ : ℝ} {z : ℝ × ℝ} (hz : 0 < (turnLin 0 θ z).2) :
    ∃ m : ℝ, 0 < m ∧ ∀ a, turnLin 0 (θ + arctan ((turnLin 0 θ z).1 / (turnLin 0 θ z).2) + a) z =
      m • (-sin a, cos a) := by
  set A := (turnLin 0 θ z).1 with hA
  set R := (turnLin 0 θ z).2 with hR
  set d := arctan (A / R)
  have hs : sin d * R = cos d * A := by
    have h := Real.tan_arctan (A / R)
    rw [tan_eq_sin_div_cos, div_eq_div_iff (cos_arctan_pos _).ne' hz.ne'] at h
    linarith
  refine ⟨sin d * A + cos d * R, ?_, fun a => ?_⟩
  · have hc : 0 < cos d := cos_arctan_pos _
    have h2 : sin d = cos d * A / R := by rw [eq_div_iff hz.ne', hs]
    rw [h2]
    have : cos d * A / R * A + cos d * R = cos d * (A * A + R * R) / R := by field_simp
    rw [this]
    have : 0 < A * A + R * R := by nlinarith [mul_pos hz hz]
    positivity
  · have e1 : A = cos θ * z.1 - sin θ * z.2 := by simp [hA, turnLin]
    have e2 : R = sin θ * z.1 + cos θ * z.2 := by simp [hR, turnLin]
    refine Prod.ext ?_ ?_
    · simp only [turnLin, cos_add, sin_add, Prod.smul_mk, smul_eq_mul, sub_zero, one_mul]
      linear_combination (-(cos a)) * hs - (cos a * cos d - sin a * sin d) * e1 +
        (cos a * sin d + sin a * cos d) * e2
    · simp only [turnLin, cos_add, sin_add, Prod.smul_mk, smul_eq_mul]
      linear_combination (-(sin a)) * hs - (cos a * sin d + sin a * cos d) * e1 -
        (cos a * cos d - sin a * sin d) * e2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
  [ChartedSpace H S] [IsManifold I ∞ S] {n : ℕ}
  {o : Manifold.Orientation I S} {A : Set S}
  {ch : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))} {ψ : Coords → S × ℝ}
  {W : FramedWeb I S n} {q₀ : Coords} {N : Set Coords} {Γ : ℝ → Coords} {z : ℝ → ℝ × ℝ}
  {σ l : ℝ} (hS : IsStrand ψ W q₀ N Γ z σ l)
  {K : Set Coords} {β θ : Coords → ℝ} (h : IsTurning A ψ K β θ W.frames W.vertices)
  (hβN : ∀ q ∈ N, β q = 1)
include hS h hβN

omit [FiniteDimensional ℝ E] in
/-- **An upright angle along the strand**, less than a quarter turn from the given one. -/
theorem IsStrand.exists_uprightAngle :
    ∃ φ : ℝ → ℝ, Continuous φ ∧ |φ 0 - θ q₀| < π / 2 ∧ ∀ x ∈ Icc (-l) l, ∃ m : ℝ, 0 < m ∧
      ∀ a, turnLin 0 (φ x + a) (z x) = m • (-sin a, cos a) := by
  have hl := hS.pos
  set cl : ℝ → ℝ := fun x => max (-l) (min l x)
  have hclm : ∀ x, cl x ∈ Icc (-l) l := fun x =>
    ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hcl1 : ∀ x ∈ Icc (-l) l, cl x = x := fun x hx => by
    show max (-l) (min l x) = x
    rw [min_eq_right hx.2, max_eq_right hx.1]
  have hclc : Continuous cl := continuous_const.max (continuous_const.min continuous_id)
  have hup : ∀ x, 0 < (turnLin 0 (θ (Γ (cl x))) (z (cl x))).2 := by
    intro x
    obtain ⟨hm, y, hy, hyx⟩ := hS.mem _ (hclm x)
    obtain ⟨a, b, ha, hb, -, hz⟩ := hS.frames _ (hclm x) y hy hyx
    have hK : Γ (cl x) ∈ K := by_contra fun hn' => by
      have := hβN _ hm
      rw [(h.eq_zero _ hn').1] at this
      exact zero_ne_one this
    have h1 := (h.frames y hy _ hK hyx.symm).2 (hβN _ hm)
    rw [upPart, hz, turnLin_smul] at h1
    exact pos_of_mul_pos_right h1 hb.le
  have hθΓ : Continuous fun x => θ (Γ (cl x)) :=
    h.continuous_θ.comp (hS.contDiff.continuous.comp hclc)
  have hzc : Continuous fun x => z (cl x) := hS.continuous.comp hclc
  refine ⟨fun x => θ (Γ (cl x)) + arctan ((turnLin 0 (θ (Γ (cl x))) (z (cl x))).1 /
    (turnLin 0 (θ (Γ (cl x))) (z (cl x))).2), ?_, ?_, fun x hx => ?_⟩
  · refine hθΓ.add (continuous_arctan.comp (Continuous.div ?_ ?_ fun x => (hup x).ne'))
    · exact continuous_const.mul (((continuous_cos.comp hθΓ).mul hzc.fst).sub
        ((continuous_sin.comp hθΓ).mul hzc.snd))
    · exact ((continuous_sin.comp hθΓ).mul hzc.fst).add ((continuous_cos.comp hθΓ).mul hzc.snd)
  · simp only [hcl1 0 ⟨by linarith, hl.le⟩, hS.eq_center, add_sub_cancel_left]
    exact abs_lt.2 (arctan_mem_Ioo _)
  · simpa only [hcl1 x hx] using exists_turnLin_arctan (hup x)

variable {ρ : Coords → ℝ} (hρN : ∀ q, ρ q ≠ 0 → q ∈ N)
  (hρΓ : ∀ x ∈ Icc (-l) l, ρ (Γ x) = 1)
include hρN hρΓ

omit [FiniteDimensional ℝ E] h hβN in
/-- Where the cut-off is not zero on the web, the web is the strand. -/
theorem IsStrand.eq_and_eq_one {q : Coords} (hq : ψ q ∈ W.carrier) (hr : ρ q ≠ 0)
    (hx : q 0 ∈ Icc (-l) l) : q = Γ (q 0) ∧ ρ q = 1 := by
  have h1 := hS.eq q (hρN q hr) hq
  exact ⟨h1.symm, h1 ▸ hρΓ _ hx⟩

omit [FiniteDimensional ℝ E] h hβN in
/-- Profiles which agree up to full turns give angles which do. -/
theorem IsStrand.bendAngle_congr {φ g g' : ℝ → ℝ} {q : Coords} (hq : ψ q ∈ W.carrier)
    (hout : q 0 ∉ Icc (-l) l → g (q 0) = g' (q 0))
    (hint : ρ q ≠ 0 → ∃ k : ℤ, g (q 0) - g' (q 0) = k) :
    cos (bendAngle θ ρ φ g q) = cos (bendAngle θ ρ φ g' q) ∧
      sin (bendAngle θ ρ φ g q) = sin (bendAngle θ ρ φ g' q) := by
  by_cases hr : ρ q = 0
  · simp [bendAngle, hr]
  by_cases hx : q 0 ∈ Icc (-l) l
  · obtain ⟨k, hk⟩ := hint hr
    have e : bendAngle θ ρ φ g q = bendAngle θ ρ φ g' q + k * (2 * π) := by
      simp [bendAngle, (hS.eq_and_eq_one hρN hρΓ hq hr hx).2, ← hk]
      ring
    rw [e]
    exact ⟨cos_add_int_mul_two_pi _ k, sin_add_int_mul_two_pi _ k⟩
  · simp [bendAngle, hout hx]

/-- **The turning bent along the strand.** -/
theorem IsStrand.isTurning_bend (hψ : IsWallChart o A ch ψ) (hρ : Continuous ρ)
    (hρI : ∀ q, ρ q ∈ Icc (0 : ℝ) 1) {γ φ g : ℝ → ℝ} (hγ : Continuous γ)
    (hγI : ∀ x, γ x ∈ Icc (0 : ℝ) 1) (hγ0 : ∀ᶠ x in 𝓝 0, γ x = 0) (hφ : Continuous φ)
    (hφup : ∀ x ∈ Icc (-l) l, ∃ m : ℝ, 0 < m ∧
      ∀ a, turnLin 0 (φ x + a) (z x) = m • (-sin a, cos a))
    (hg : Continuous g) (hγg : ∀ x, γ x = 0 → x ∈ Icc (-l) l ∧ ∃ k : ℤ, g x = k) :
    IsTurning A ψ K (bendContr β ρ γ) (bendAngle θ ρ φ g) W.frames W.vertices := by
  have hF := hψ.isFibreChart
  have hc0 : Continuous fun q : Coords => q 0 := PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0
  refine ⟨h.isCompact, h.continuous_β.mul (continuous_const.sub ((hγ.comp hc0).mul hρ)),
    (h.continuous_θ.add (hρ.mul ((hφ.comp hc0).sub h.continuous_θ))).add
      ((continuous_const.mul (hg.comp hc0)).mul hρ), fun q => ?_, fun q hq => ?_,
    h.notMem_vertices, fun x hx q hq hqx => ⟨(h.frames x hx q hq hqx).1, fun h1 => ?_⟩,
    fun p hp hA => ?_⟩
  · obtain ⟨h1, h2⟩ := h.mem_Icc q
    have h7 : γ (q 0) * ρ q ≤ 1 := mul_le_one₀ (hγI _).2 (hρI q).1 (hρI q).2
    have h8 := mul_nonneg (hγI (q 0)).1 (hρI q).1
    exact ⟨mul_nonneg h1 (by linarith), mul_le_one₀ h2 (by linarith) (by linarith)⟩
  · have hr : ρ q = 0 := by_contra fun hr => by
      have := hβN q (hρN q hr)
      rw [(h.eq_zero q hq).1] at this
      exact zero_ne_one this
    simp [bendContr, bendAngle, (h.eq_zero q hq).1, (h.eq_zero q hq).2, hr]
  · have h8 : γ (q 0) * ρ q = 0 ∧ β q = 1 := by
      have h1' : β q * (1 - γ (q 0) * ρ q) = 1 := h1
      have h8 := mul_nonneg (hγI (q 0)).1 (hρI q).1
      have h7 : γ (q 0) * ρ q ≤ 1 := mul_le_one₀ (hγI _).2 (hρI q).1 (hρI q).2
      constructor <;> nlinarith [(h.mem_Icc q).2, (h.mem_Icc q).1]
    rcases mul_eq_zero.1 h8.1 with hg0 | hr0
    · by_cases hr : ρ q = 0
      · simpa [bendAngle, hr] using (h.frames x hx q hq hqx).2 h8.2
      obtain ⟨hxl, k, hk⟩ := hγg _ hg0
      obtain ⟨hqΓ, hr1⟩ := hS.eq_and_eq_one hρN hρΓ (hqx ▸ ⟨x, hx, rfl⟩) hr hxl
      obtain ⟨a, b, ha, hb, -, hz⟩ := hS.frames _ hxl x hx (by rw [← hqΓ, hqx])
      obtain ⟨m, hm, hrot⟩ := hφup _ hxl
      have e : bendAngle θ ρ φ g q = φ (q 0) + k * (2 * π) := by
        simp [bendAngle, hr1, hk]
        ring
      show 0 < (turnLin 1 (bendAngle θ ρ φ g q) _).2
      rw [hz, turnLin_smul, e]
      refine mul_pos hb (show 0 < (turnLin 0 (φ (q 0) + k * (2 * π)) (z (q 0))).2 from ?_)
      rw [hrot]
      simp [cos_int_mul_two_pi, hm]
    · simpa [bendAngle, hr0] using (h.frames x hx q hq hqx).2 h8.2
  · obtain ⟨q, hq, h1⟩ := h.one p hp hA
    refine ⟨q, hq, ?_⟩
    have hq0 : q 0 = 0 := by
      have := (hψ.mem_wall_iff _ (hF.proj_mem_source q)).1 (hq ▸ hA)
      rw [hF.chart_proj] at this
      simpa using this
    have hev : ∀ᶠ q' in 𝓝 q, γ (q' 0) = 0 :=
      (show Tendsto (fun q' : Coords => q' 0) (𝓝 q) (𝓝 0) from
        hq0 ▸ hc0.continuousAt.tendsto).eventually hγ0
    filter_upwards [h1, hev] with q' h2 h3
    simp [bendContr, h2, h3]

end Skein.SLnCut
