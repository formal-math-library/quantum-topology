/-
Tangles with the same image: two tangles in one box with the same image differ by reversals of
components and a change of parametrisation, and fixed-end isotopy of unoriented tangles is
symmetric and transitive.
-/
import Canon.Lemmas.Tangle.Isotopy
import Canon.Lemmas.Tangle.Product
import Canon.Lemmas.Tangle.ReverseArcs
import Canon.Lemmas.Knot.OrientedImage
import Canon.Lemmas.IsotopyExtension.Ambient
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Connected.Clopen
import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# Tangles with the same image

* `TangleB.exists_isIncrDiffeo_of_image_subset`: two smooth embedded arcs with the same end
  points, one inside the image of the other, differ by an increasing diffeomorphism of the
  parameter interval.
* `TangleB.exists_isIncrDiffeo_of_range_subset`: the same for closed curves of period `1`, up to
  running the first curve backwards.
* `TangleB.reverse`: the tangle with some arcs and some closed curves run backwards; it has the
  same box and the same image.
* `TangleB.exists_isReparam_reverse_of_carrier_eq`: two tangles in one box with the same image
  become reparametrisations of each other after reversing suitable components of the first.
* `TangleB.isReparam_iff_orientedCarrier_eq`: two tangles are reparametrisations of each other
  exactly when they lie in the same box and have the same oriented image.
* `TangleB.FixedEndIsotopic.exists_reverse`: a fixed-end isotopy can be run with any components
  reversed.
* `TangleB.exists_fixedEndIsotopic_carrier_symm`, `TangleB.exists_fixedEndIsotopic_carrier_trans`:
  the relation that `T` is fixed-end isotopic to a tangle with the image of `T'` is symmetric and
  transitive on the tangles of one box.
-/

open Set
open scoped ContDiff Topology

namespace TangleB

section Arc

/-- If the restriction to `[0, 1]` of a continuous curve `β` runs inside the image of `[0, 1]`
under a continuous curve `α` that is injective there, then the parameter of `α` at which the
point `β t` is attained depends continuously on `t ∈ [0, 1]`. -/
theorem continuousOn_invFunOn_comp {X : Type*} [TopologicalSpace X] [T2Space X] {α β : ℝ → X}
    (hα : Continuous α) (hβ : Continuous β) (hαi : InjOn α (Icc (0 : ℝ) 1))
    (hsub : β '' Icc (0 : ℝ) 1 ⊆ α '' Icc (0 : ℝ) 1) :
    ContinuousOn (fun t => Function.invFunOn α (Icc (0 : ℝ) 1) (β t)) (Icc (0 : ℝ) 1) := by
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, Function.invFunOn α (Icc (0 : ℝ) 1) (β t) ∈ Icc (0 : ℝ) 1 :=
    fun t ht => Function.invFunOn_mem (hsub (mem_image_of_mem β ht))
  have heq : ∀ t ∈ Icc (0 : ℝ) 1, α (Function.invFunOn α (Icc (0 : ℝ) 1) (β t)) = β t :=
    fun t ht => Function.invFunOn_eq (hsub (mem_image_of_mem β ht))
  rw [continuousOn_iff_isClosed]
  intro C hC
  have hK : IsCompact (α '' (C ∩ Icc (0 : ℝ) 1)) :=
    (isCompact_Icc.inter_left hC).image hα
  refine ⟨β ⁻¹' (α '' (C ∩ Icc (0 : ℝ) 1)), hK.isClosed.preimage hβ, ?_⟩
  ext t
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨⟨_, ⟨h1, hmem t h2⟩, heq t h2⟩, h2⟩
  · rintro ⟨⟨u, ⟨huC, hu⟩, hue⟩, h2⟩
    refine ⟨?_, h2⟩
    have : Function.invFunOn α (Icc (0 : ℝ) 1) (β t) = u :=
      hαi (hmem t h2) hu ((heq t h2).trans hue.symm)
    show Function.invFunOn α (Icc (0 : ℝ) 1) (β t) ∈ C
    rw [this]
    exact huC

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Two smooth arcs with the same end points, without double points and with nonvanishing
velocities on `[0, 1]`, one of which runs inside the image of the other, differ by an increasing
change of parameter: the second is the first composed with an increasing diffeomorphism of the
line that fixes `0` and `1`. -/
theorem exists_isIncrDiffeo_of_image_subset {α β : ℝ → E} (hα : ContDiff ℝ ∞ α)
    (hβ : ContDiff ℝ ∞ β) (hαi : InjOn α (Icc (0 : ℝ) 1)) (hβi : InjOn β (Icc (0 : ℝ) 1))
    (hαd : ∀ t ∈ Icc (0 : ℝ) 1, deriv α t ≠ 0) (hβd : ∀ t ∈ Icc (0 : ℝ) 1, deriv β t ≠ 0)
    (hsub : β '' Icc (0 : ℝ) 1 ⊆ α '' Icc (0 : ℝ) 1) (h0 : β 0 = α 0) (h1 : β 1 = α 1) :
    ∃ φ : ℝ → ℝ, IsIncrDiffeo φ ∧ φ 0 = 0 ∧ φ 1 = 1 ∧ ∀ t ∈ Icc (0 : ℝ) 1, β t = α (φ t) := by
  classical
  have z0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have z1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  -- the change of parameter on `[0, 1]`
  set φ₀ : ℝ → ℝ := fun t => Function.invFunOn α (Icc (0 : ℝ) 1) (β t) with hφ₀
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, φ₀ t ∈ Icc (0 : ℝ) 1 :=
    fun t ht => Function.invFunOn_mem (hsub (mem_image_of_mem β ht))
  have heq : ∀ t ∈ Icc (0 : ℝ) 1, α (φ₀ t) = β t :=
    fun t ht => Function.invFunOn_eq (hsub (mem_image_of_mem β ht))
  have hcont : ContinuousOn φ₀ (Icc (0 : ℝ) 1) :=
    continuousOn_invFunOn_comp hα.continuous hβ.continuous hαi hsub
  have hφ0 : φ₀ 0 = 0 := hαi (hmem 0 z0) z0 ((heq 0 z0).trans h0)
  have hφ1 : φ₀ 1 = 1 := hαi (hmem 1 z1) z1 ((heq 1 z1).trans h1)
  have hinj : InjOn φ₀ (Icc (0 : ℝ) 1) := by
    intro t ht t' ht' h
    apply hβi ht ht'
    rw [← heq t ht, ← heq t' ht', h]
  have hmono : StrictMonoOn φ₀ (Icc (0 : ℝ) 1) :=
    hcont.strictMonoOn_of_injOn_Icc zero_le_one (by rw [hφ0, hφ1]; exact zero_le_one) hinj
  -- near every parameter the change of parameter is the restriction of a smooth function
  have hloc : ∀ t₀ ∈ Icc (0 : ℝ) 1, ∃ W : Set ℝ, IsOpen W ∧ t₀ ∈ W ∧ ∃ ψ : ℝ → ℝ,
      ContDiffOn ℝ ∞ ψ W ∧ ∀ t ∈ W ∩ Icc (0 : ℝ) 1, ψ t = φ₀ t := by
    intro t₀ ht₀
    have hv : ‖deriv α (φ₀ t₀)‖ ≠ 0 := norm_ne_zero_iff.2 (hαd _ (hmem t₀ ht₀))
    obtain ⟨ℓ, -, hℓ⟩ := exists_dual_vector ℝ (deriv α (φ₀ t₀)) hv
    have hu : ContDiff ℝ ∞ fun x => ℓ (α x) := ℓ.contDiff.comp hα
    have hd : deriv (fun x => ℓ (α x)) (φ₀ t₀) ≠ 0 := by
      have h : HasDerivAt (fun x => ℓ (α x)) (ℓ (deriv α (φ₀ t₀))) (φ₀ t₀) :=
        ℓ.hasFDerivAt.comp_hasDerivAt _
          ((hα.differentiable (by simp)).differentiableAt.hasDerivAt)
      rw [h.deriv, hℓ]
      simpa using hv
    obtain ⟨ε, hε, V, hV, ρ, hρ, hρu⟩ :=
      IsotopyExtension.exists_local_inverse_of_deriv_ne_zero hu hd
    obtain ⟨O, hO, hOeq⟩ := continuousOn_iff'.1 hcont (Metric.ball (φ₀ t₀) ε) Metric.isOpen_ball
    have hℓβ : Continuous fun t => ℓ (β t) := ℓ.continuous.comp hβ.continuous
    refine ⟨(fun t => ℓ (β t)) ⁻¹' V ∩ O, (hV.preimage hℓβ).inter hO, ⟨?_, ?_⟩,
      fun t => ρ (ℓ (β t)), ?_, ?_⟩
    · show ℓ (β t₀) ∈ V
      rw [← heq t₀ ht₀]
      exact (hρu (φ₀ t₀) (by simpa using hε)).1
    · have : t₀ ∈ φ₀ ⁻¹' Metric.ball (φ₀ t₀) ε ∩ Icc (0 : ℝ) 1 :=
        ⟨Metric.mem_ball_self hε, ht₀⟩
      rw [hOeq] at this
      exact this.1
    · exact hρ.comp (ℓ.contDiff.comp hβ).contDiffOn (fun t ht => ht.1)
    · rintro t ⟨⟨-, htO⟩, ht⟩
      have : t ∈ φ₀ ⁻¹' Metric.ball (φ₀ t₀) ε ∩ Icc (0 : ℝ) 1 := by
        rw [hOeq]
        exact ⟨htO, ht⟩
      have hdist : |φ₀ t - φ₀ t₀| < ε := by
        have := this.1
        rwa [mem_preimage, Metric.mem_ball, Real.dist_eq] at this
      show ρ (ℓ (β t)) = φ₀ t
      rw [← heq t ht]
      exact (hρu (φ₀ t) hdist).2
  -- a smooth function on a neighbourhood of `[0, 1]` that restricts to the change of parameter
  obtain ⟨W₀, hW₀, h0W₀, ψ₀, hψ₀, hψ₀e⟩ := hloc 0 z0
  obtain ⟨W₁, hW₁, h1W₁, ψ₁, hψ₁, hψ₁e⟩ := hloc 1 z1
  set f : ℝ → ℝ := fun t => if t < 0 then ψ₀ t else if t ≤ 1 then φ₀ t else ψ₁ t with hf
  have hfφ : ∀ t ∈ Icc (0 : ℝ) 1, f t = φ₀ t := by
    intro t ht
    simp only [hf, not_lt.2 ht.1, if_false, ht.2, if_true]
  set U : Set ℝ := (W₀ ∩ Iio 1) ∪ Ioo 0 1 ∪ (W₁ ∩ Ioi 0) with hU
  have hUopen : IsOpen U := ((hW₀.inter isOpen_Iio).union isOpen_Ioo).union (hW₁.inter isOpen_Ioi)
  have hIU : Icc (0 : ℝ) 1 ⊆ U := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with h | h
    · subst h
      exact Or.inl (Or.inl ⟨h0W₀, mem_Iio.2 zero_lt_one⟩)
    · rcases eq_or_lt_of_le ht.2 with h' | h'
      · subst h'
        exact Or.inr ⟨h1W₁, mem_Ioi.2 zero_lt_one⟩
      · exact Or.inl (Or.inr ⟨h, h'⟩)
  have hfU : ∀ t ∈ U, ContDiffAt ℝ ∞ f t := by
    rintro t ((⟨htW, ht1⟩ | ht) | ⟨htW, ht0⟩)
    · have hev : f =ᶠ[𝓝 t] ψ₀ := by
        filter_upwards [(hW₀.inter isOpen_Iio).mem_nhds ⟨htW, ht1⟩] with y hy
        by_cases hy0 : y < 0
        · simp only [hf, hy0, if_true]
        · have hyI : y ∈ Icc (0 : ℝ) 1 := ⟨not_lt.1 hy0, hy.2.le⟩
          rw [hfφ y hyI, hψ₀e y ⟨hy.1, hyI⟩]
      exact ((hψ₀ t htW).contDiffAt (hW₀.mem_nhds htW)).congr_of_eventuallyEq hev
    · obtain ⟨W, hW, htW, ψ, hψ, hψe⟩ := hloc t ⟨ht.1.le, ht.2.le⟩
      have hev : f =ᶠ[𝓝 t] ψ := by
        filter_upwards [(hW.inter isOpen_Ioo).mem_nhds ⟨htW, ht⟩] with y hy
        have hyI : y ∈ Icc (0 : ℝ) 1 := ⟨hy.2.1.le, hy.2.2.le⟩
        rw [hfφ y hyI, hψe y ⟨hy.1, hyI⟩]
      exact ((hψ t htW).contDiffAt (hW.mem_nhds htW)).congr_of_eventuallyEq hev
    · have hev : f =ᶠ[𝓝 t] ψ₁ := by
        filter_upwards [(hW₁.inter isOpen_Ioi).mem_nhds ⟨htW, ht0⟩] with y hy
        by_cases hy1 : y ≤ 1
        · have hyI : y ∈ Icc (0 : ℝ) 1 := ⟨(mem_Ioi.1 hy.2).le, hy1⟩
          rw [hfφ y hyI, hψ₁e y ⟨hy.1, hyI⟩]
        · simp only [hf, not_lt.2 (mem_Ioi.1 hy.2).le, if_false, hy1]
      exact ((hψ₁ t htW).contDiffAt (hW₁.mem_nhds htW)).congr_of_eventuallyEq hev
  have hfsmooth : ContDiffOn ℝ ∞ f U := fun t ht => (hfU t ht).contDiffWithinAt
  -- its derivative is positive on `[0, 1]`
  have hfmono : MonotoneOn f (Icc (0 : ℝ) 1) := by
    intro t ht t' ht' h
    rw [hfφ t ht, hfφ t' ht']
    exact hmono.monotoneOn ht ht' h
  have hfd : ∀ t ∈ Icc (0 : ℝ) 1, 0 < deriv f t := by
    intro t ht
    have hdf : DifferentiableAt ℝ f t := (hfU t (hIU ht)).differentiableAt (by simp)
    have hu : UniqueDiffWithinAt ℝ (Icc (0 : ℝ) 1) t := uniqueDiffOn_Icc zero_lt_one t ht
    have hnn : 0 ≤ deriv f t := by
      rw [← hdf.derivWithin hu]
      exact hfmono.derivWithin_nonneg
    have hne : deriv f t ≠ 0 := by
      intro h
      have hcomp : HasDerivAt (fun x => α (f x)) (deriv f t • deriv α (f t)) t :=
        ((hα.differentiable (by simp)).differentiableAt.hasDerivAt).scomp t hdf.hasDerivAt
      have h2 : deriv β t = deriv (fun x => α (f x)) t :=
        deriv_eq_of_eqOn_Icc ht ((hβ.differentiable (by simp)).differentiableAt)
          hcomp.differentiableAt (fun x hx => by
            show β x = α (f x)
            rw [hfφ x hx, heq x hx])
      rw [hcomp.deriv, h, zero_smul] at h2
      exact hβd t ht h2
    exact lt_of_le_of_ne hnn (Ne.symm hne)
  obtain ⟨g, hg, hgf⟩ := IsIncrDiffeo.exists_extension zero_le_one hUopen hIU hfsmooth hfd
  refine ⟨g, hg, ?_, ?_, fun t ht => ?_⟩
  · rw [hgf z0, hfφ 0 z0, hφ0]
  · rw [hgf z1, hfφ 1 z1, hφ1]
  · rw [hgf ht, hfφ t ht, heq t ht]

end Arc

section Closed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A smooth map of the line with positive derivative that commutes with the shift by `1` is an
increasing diffeomorphism of the line. -/
theorem isIncrDiffeo_of_add_one {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hd : ∀ t, 0 < deriv ψ t)
    (h1 : ∀ t, ψ (t + 1) = ψ t + 1) : IsIncrDiffeo ψ := by
  refine ⟨hψ, hd, fun y => ?_⟩
  have hnat : ∀ (n : ℕ) (t : ℝ), ψ (t + n) = ψ t + n := by
    intro n
    induction n with
    | zero => intro t; simp
    | succ n ih =>
      intro t
      rw [Nat.cast_succ, ← add_assoc, h1, ih]
      ring
  have hint : ∀ (n : ℤ) (t : ℝ), ψ (t + n) = ψ t + n := by
    intro n t
    rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
    · exact_mod_cast hnat m t
    · have h := hnat m (t + ((-(m : ℤ) : ℤ) : ℝ))
      have e : t + ((-(m : ℤ) : ℤ) : ℝ) + (m : ℝ) = t := by push_cast; ring
      rw [e] at h
      rw [h]
      push_cast
      ring
  set n : ℤ := ⌊y - ψ 0⌋ with hn
  have hle : ψ 0 + n ≤ y := by
    have := Int.floor_le (y - ψ 0)
    linarith
  have hlt : y < ψ 0 + n + 1 := by
    have := Int.lt_floor_add_one (y - ψ 0)
    linarith
  have ha : ψ (n : ℝ) = ψ 0 + n := by
    have := hint n 0
    rwa [zero_add] at this
  have hb : ψ ((n : ℝ) + 1) = ψ 0 + n + 1 := by rw [h1, ha]
  have hy : y ∈ Icc (ψ (n : ℝ)) (ψ ((n : ℝ) + 1)) := by
    rw [ha, hb]
    exact ⟨hle, hlt.le⟩
  obtain ⟨t, -, ht⟩ := intermediate_value_Icc (by linarith : (n : ℝ) ≤ (n : ℝ) + 1)
    hψ.continuous.continuousOn hy
  exact ⟨t, ht⟩

/-- A smooth closed curve of period `1` without double points modulo the period, read with the
parameter `θ / (2π)`: it is smooth of period `2π`, its velocity is that of the original curve
divided by `2π`, and it has no double points modulo `2π`. -/
theorem period_two_pi {δ : ℝ → E} (hδ : ContDiff ℝ ∞ δ) (hp : Function.Periodic δ 1)
    (hi : ∀ s t, δ s = δ t → ∃ k : ℤ, s - t = k) :
    ContDiff ℝ ∞ (fun θ : ℝ => δ (θ / (2 * Real.pi))) ∧
    Function.Periodic (fun θ : ℝ => δ (θ / (2 * Real.pi))) (2 * Real.pi) ∧
    (∀ θ, deriv (fun θ : ℝ => δ (θ / (2 * Real.pi))) θ =
      (2 * Real.pi)⁻¹ • deriv δ (θ / (2 * Real.pi))) ∧
    (∀ s t, δ (s / (2 * Real.pi)) = δ (t / (2 * Real.pi)) →
      ∃ k : ℤ, s - t = k * (2 * Real.pi)) := by
  have hκ' : (2 * Real.pi : ℝ) ≠ 0 := Real.two_pi_pos.ne'
  refine ⟨hδ.comp (contDiff_id.div_const _), fun θ => ?_, fun θ => ?_, fun s t h => ?_⟩
  · show δ ((θ + 2 * Real.pi) / (2 * Real.pi)) = δ (θ / (2 * Real.pi))
    rw [add_div, div_self hκ', hp]
  · have h1 : HasDerivAt (fun θ : ℝ => θ / (2 * Real.pi)) ((2 * Real.pi)⁻¹) θ := by
      simpa using (hasDerivAt_id θ).div_const (2 * Real.pi)
    exact (((hδ.differentiable (by simp)).differentiableAt.hasDerivAt).scomp θ h1).deriv
  · obtain ⟨k, hk⟩ := hi _ _ h
    refine ⟨k, ?_⟩
    field_simp at hk
    linarith

/-- Let `γ` and `γ'` be smooth closed curves of period `1`, without double points modulo the
period and with nowhere vanishing velocities.  If `γ'` runs inside the image of `γ` and has the
direction of `γ` at one point, then `γ'` is `γ` composed with an increasing diffeomorphism of the
line that commutes with the shift by `1`. -/
theorem exists_isIncrDiffeo_of_range_subset_of_direction {γ γ' : ℝ → E} (hγ : ContDiff ℝ ∞ γ)
    (hper : Function.Periodic γ 1) (hderiv : ∀ t, deriv γ t ≠ 0)
    (hinj : ∀ s t, γ s = γ t → ∃ k : ℤ, s - t = k)
    (hγ' : ContDiff ℝ ∞ γ') (hper' : Function.Periodic γ' 1) (hderiv' : ∀ t, deriv γ' t ≠ 0)
    (hinj' : ∀ s t, γ' s = γ' t → ∃ k : ℤ, s - t = k) (hrange : range γ' ⊆ range γ)
    (horient : ∃ s t, γ' s = γ t ∧ ∃ c : ℝ, 0 < c ∧ deriv γ' s = c • deriv γ t) :
    ∃ ψ : ℝ → ℝ, IsIncrDiffeo ψ ∧ (∀ t, ψ (t + 1) = ψ t + 1) ∧ ∀ t, γ' t = γ (ψ t) := by
  have hκ' : (2 * Real.pi : ℝ) ≠ 0 := Real.two_pi_pos.ne'
  obtain ⟨c1, c2, c3, c4⟩ := period_two_pi hγ hper hinj
  obtain ⟨d1, d2, d3, d4⟩ := period_two_pi hγ' hper' hinj'
  obtain ⟨s, t, hst, c, hc, hcd⟩ := horient
  obtain ⟨Φ, hΦ, hΦd, hΦs, hΦe⟩ := Knot.Link.exists_reparam_of_range_subset c1 c2
    (fun θ => by rw [c3]; exact smul_ne_zero (inv_ne_zero hκ') (hderiv _)) c4 d1 d2
    (fun θ => by rw [d3]; exact smul_ne_zero (inv_ne_zero hκ') (hderiv' _)) d4
    (by
      rintro _ ⟨θ, rfl⟩
      obtain ⟨u, hu⟩ := hrange (mem_range_self (θ / (2 * Real.pi)))
      refine ⟨u * (2 * Real.pi), ?_⟩
      show γ (u * (2 * Real.pi) / (2 * Real.pi)) = γ' (θ / (2 * Real.pi))
      rw [mul_div_cancel_right₀ _ hκ', hu])
    ⟨s * (2 * Real.pi), t * (2 * Real.pi), by
      show γ' (s * (2 * Real.pi) / (2 * Real.pi)) = γ (t * (2 * Real.pi) / (2 * Real.pi))
      rw [mul_div_cancel_right₀ _ hκ', mul_div_cancel_right₀ _ hκ', hst], c, hc, by
      rw [c3, d3, mul_div_cancel_right₀ _ hκ', mul_div_cancel_right₀ _ hκ', hcd, smul_comm]⟩
  -- back to period `1`
  have hΦd' : ∀ θ, HasDerivAt Φ (deriv Φ θ) θ := fun θ =>
    (hΦ.differentiable (by simp)).differentiableAt.hasDerivAt
  have hψd : ∀ t, HasDerivAt (fun t : ℝ => Φ (2 * Real.pi * t) / (2 * Real.pi))
      (deriv Φ (2 * Real.pi * t)) t := by
    intro t
    have h1 : HasDerivAt (fun t : ℝ => 2 * Real.pi * t) (2 * Real.pi) t := by
      simpa using (hasDerivAt_id t).const_mul (2 * Real.pi)
    have h2 := ((hΦd' (2 * Real.pi * t)).comp t h1).div_const (2 * Real.pi)
    have e : deriv Φ (2 * Real.pi * t) * (2 * Real.pi) / (2 * Real.pi) =
        deriv Φ (2 * Real.pi * t) := mul_div_cancel_right₀ _ hκ'
    rw [e] at h2
    exact h2
  have hshift : ∀ t : ℝ, Φ (2 * Real.pi * (t + 1)) / (2 * Real.pi) =
      Φ (2 * Real.pi * t) / (2 * Real.pi) + 1 := by
    intro t
    rw [mul_add, mul_one, hΦs, add_div, div_self hκ']
  refine ⟨fun t => Φ (2 * Real.pi * t) / (2 * Real.pi), isIncrDiffeo_of_add_one
    ((hΦ.comp (contDiff_const.mul contDiff_id)).div_const _)
    (fun t => by rw [(hψd t).deriv]; exact hΦd _) hshift, hshift, fun t => ?_⟩
  have h : γ' (2 * Real.pi * t / (2 * Real.pi)) = γ (Φ (2 * Real.pi * t) / (2 * Real.pi)) :=
    hΦe (2 * Real.pi * t)
  rw [mul_div_cancel_left₀ _ hκ'] at h
  exact h

/-- The parameter change of a closed curve that runs it backwards when `b` is true and is the
identity otherwise. -/
def negParam (b : Bool) (t : ℝ) : ℝ :=
  if b then -t else t

/-- The parameter change is an involution. -/
theorem negParam_negParam (b : Bool) (t : ℝ) : negParam b (negParam b t) = t := by
  cases b <;> simp [negParam]

/-- The parameter change is smooth. -/
theorem negParam_contDiff (b : Bool) : ContDiff ℝ ∞ (negParam b) := by
  cases b
  · exact contDiff_id
  · exact contDiff_id.neg

/-- Let `γ` and `γ'` be smooth closed curves of period `1`, without double points modulo the
period and with nowhere vanishing velocities.  If `γ'` runs inside the image of `γ`, then `γ'` is
`γ`, run forwards or backwards, composed with an increasing diffeomorphism of the line that
commutes with the shift by `1`. -/
theorem exists_isIncrDiffeo_of_range_subset {γ γ' : ℝ → E} (hγ : ContDiff ℝ ∞ γ)
    (hper : Function.Periodic γ 1) (hderiv : ∀ t, deriv γ t ≠ 0)
    (hinj : ∀ s t, γ s = γ t → ∃ k : ℤ, s - t = k)
    (hγ' : ContDiff ℝ ∞ γ') (hper' : Function.Periodic γ' 1) (hderiv' : ∀ t, deriv γ' t ≠ 0)
    (hinj' : ∀ s t, γ' s = γ' t → ∃ k : ℤ, s - t = k) (hrange : range γ' ⊆ range γ) :
    ∃ (b : Bool) (ψ : ℝ → ℝ), IsIncrDiffeo ψ ∧ (∀ t, ψ (t + 1) = ψ t + 1) ∧
      ∀ t, γ' t = γ (negParam b (ψ t)) := by
  have hκ' : (2 * Real.pi : ℝ) ≠ 0 := Real.two_pi_pos.ne'
  -- the velocity of `γ'` at `0` is a nonzero multiple of a velocity of `γ`
  obtain ⟨t₀, c, h0, hc, hcd⟩ : ∃ t₀ c : ℝ, γ' 0 = γ t₀ ∧ c ≠ 0 ∧
      deriv γ' 0 = c • deriv γ t₀ := by
    obtain ⟨c1, c2, c3, c4⟩ := period_two_pi hγ hper hinj
    obtain ⟨d1, d2, d3, d4⟩ := period_two_pi hγ' hper' hinj'
    obtain ⟨θ, c, h1, hc, h2⟩ := Knot.Link.exists_ne_zero_smul_deriv_of_range_subset c1 c2
      (fun θ => by rw [c3]; exact smul_ne_zero (inv_ne_zero hκ') (hderiv _)) c4 d1
      (by
        rintro _ ⟨θ, rfl⟩
        obtain ⟨u, hu⟩ := hrange (mem_range_self (θ / (2 * Real.pi)))
        refine ⟨u * (2 * Real.pi), ?_⟩
        show γ (u * (2 * Real.pi) / (2 * Real.pi)) = γ' (θ / (2 * Real.pi))
        rw [mul_div_cancel_right₀ _ hκ', hu]) (s := 0)
      (by rw [d3]; exact smul_ne_zero (inv_ne_zero hκ') (hderiv' _))
    refine ⟨θ / (2 * Real.pi), c, ?_, hc, ?_⟩
    · have h1' : γ' (0 / (2 * Real.pi)) = γ (θ / (2 * Real.pi)) := h1
      rwa [zero_div] at h1'
    · rw [c3, d3, zero_div, smul_comm] at h2
      exact smul_right_injective E (inv_ne_zero hκ') h2
  rcases lt_or_gt_of_ne hc with hneg | hpos
  · -- opposite directions: compare with `γ` run backwards
    have hdneg : ∀ t, deriv (fun t => γ (-t)) t = -deriv γ (-t) := fun t => deriv_comp_neg _ _
    obtain ⟨ψ, hψ, hψs, hψe⟩ := exists_isIncrDiffeo_of_range_subset_of_direction
      (γ := fun t => γ (-t)) (hγ.comp contDiff_neg)
      (fun t => by
        show γ (-(t + 1)) = γ (-t)
        rw [neg_add, ← sub_eq_add_neg, hper.sub_eq])
      (fun t => by rw [hdneg]; exact neg_ne_zero.2 (hderiv _))
      (fun s t h => by
        obtain ⟨k, hk⟩ := hinj _ _ h
        exact ⟨-k, by push_cast; linarith⟩)
      hγ' hper' hderiv' hinj'
      (by
        rintro _ ⟨t, rfl⟩
        obtain ⟨u, hu⟩ := hrange (mem_range_self t)
        exact ⟨-u, by show γ (- -u) = γ' t; rw [neg_neg, hu]⟩)
      ⟨0, -t₀, by show γ' 0 = γ (- -t₀); rw [neg_neg, h0], -c, neg_pos.2 hneg, by
        rw [hdneg, neg_neg, smul_neg, neg_smul, neg_neg, hcd]⟩
    exact ⟨true, ψ, hψ, hψs, fun t => hψe t⟩
  · obtain ⟨ψ, hψ, hψs, hψe⟩ := exists_isIncrDiffeo_of_range_subset_of_direction hγ hper hderiv
      hinj hγ' hper' hderiv' hinj' hrange ⟨0, t₀, h0, c, hpos, hcd⟩
    exact ⟨false, ψ, hψ, hψs, fun t => hψe t⟩

end Closed
/-! ### Reversing components of a tangle -/

section Reverse

variable {a c : ℕ}

/-- The tangle obtained from `T` by reversing the orientation of the arcs `i` with `s i` true and
of the closed curves `j` with `r j` true: these components are run backwards, the others are
unchanged. -/
def reverse (T : TangleB a c) (s : Fin a → Bool) (r : Fin c → Bool) : TangleB a c where
  width := T.width
  height := T.height
  width_pos := T.width_pos
  height_pos := T.height_pos
  arc := fun i t => T.arc i (revParam (s i) t)
  circle := fun j t => T.circle j (negParam (r j) t)
  arc_contDiff := (T.reverseArcs s).arc_contDiff
  circle_contDiff := fun j => (T.circle_contDiff j).comp (negParam_contDiff (r j))
  circle_periodic := fun j t => by
    show T.circle j (negParam (r j) (t + 1)) = T.circle j (negParam (r j) t)
    cases r j
    · exact T.circle_periodic j t
    · show T.circle j (-(t + 1)) = T.circle j (-t)
      rw [neg_add, ← sub_eq_add_neg, (T.circle_periodic j).sub_eq]
  arc_deriv_ne_zero := (T.reverseArcs s).arc_deriv_ne_zero
  circle_deriv_ne_zero := fun j t => by
    cases r j
    · exact T.circle_deriv_ne_zero j t
    · show deriv (fun t => T.circle j (-t)) t ≠ 0
      rw [deriv_comp_neg]
      exact neg_ne_zero.2 (T.circle_deriv_ne_zero j _)
  arc_injective := (T.reverseArcs s).arc_injective
  circle_injective := fun j j' t ht t' ht' h => by
    obtain ⟨rfl, n, hn⟩ := T.circle_eq_imp h
    refine ⟨rfl, ?_⟩
    have hn' : (n : ℝ) = t - t' ∨ (n : ℝ) = t' - t := by
      cases hr : r j
      · left
        simpa [negParam, hr] using hn.symm
      · right
        have : -t - -t' = (n : ℝ) := by simpa [negParam, hr] using hn
        linarith
    have h1 : (n : ℝ) < 1 := by
      rcases hn' with e | e <;> rw [e] <;> linarith [ht.1, ht.2, ht'.1, ht'.2]
    have h2 : (-1 : ℝ) < n := by
      rcases hn' with e | e <;> rw [e] <;> linarith [ht.1, ht.2, ht'.1, ht'.2]
    have h3 : n < 1 := by exact_mod_cast h1
    have h4 : -1 < n := by exact_mod_cast h2
    have h5 : n = 0 := by omega
    rw [h5, Int.cast_zero] at hn'
    rcases hn' with e | e <;> linarith
  arc_ne_circle := fun i j t ht t' => T.arc_ne_circle i j _ (revParam_mem_Icc (s i) ht) _
  arc_mem_openBox := (T.reverseArcs s).arc_mem_openBox
  circle_mem_openBox := fun j t => T.circle_mem_openBox j _
  arc_zero_mem := (T.reverseArcs s).arc_zero_mem
  arc_one_mem := (T.reverseArcs s).arc_one_mem

/-- Reversing components does not change the width of the box. -/
@[simp] theorem reverse_width (T : TangleB a c) (s : Fin a → Bool) (r : Fin c → Bool) :
    (T.reverse s r).width = T.width := rfl

/-- Reversing components does not change the height of the box. -/
@[simp] theorem reverse_height (T : TangleB a c) (s : Fin a → Bool) (r : Fin c → Bool) :
    (T.reverse s r).height = T.height := rfl

/-- The arcs of the reversed tangle. -/
theorem reverse_arc (T : TangleB a c) (s : Fin a → Bool) (r : Fin c → Bool) (i : Fin a) (t : ℝ) :
    (T.reverse s r).arc i t = T.arc i (revParam (s i) t) := rfl

/-- The closed curves of the reversed tangle. -/
theorem reverse_circle (T : TangleB a c) (s : Fin a → Bool) (r : Fin c → Bool) (j : Fin c)
    (t : ℝ) : (T.reverse s r).circle j t = T.circle j (negParam (r j) t) := rfl

/-- The image of `[0, 1]` under a reversed arc is that under the arc. -/
theorem reverse_arc_image (T : TangleB a c) (s : Fin a → Bool) (r : Fin c → Bool) (i : Fin a) :
    (T.reverse s r).arc i '' Icc (0 : ℝ) 1 = T.arc i '' Icc (0 : ℝ) 1 := by
  ext x
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨_, revParam_mem_Icc (s i) ht, rfl⟩
  · rintro ⟨t, ht, rfl⟩
    refine ⟨revParam (s i) t, revParam_mem_Icc (s i) ht, ?_⟩
    show T.arc i (revParam (s i) (revParam (s i) t)) = T.arc i t
    rw [revParam_revParam]

/-- The image of a reversed closed curve is that of the curve. -/
theorem reverse_circle_range (T : TangleB a c) (s : Fin a → Bool) (r : Fin c → Bool)
    (j : Fin c) : range ((T.reverse s r).circle j) = range (T.circle j) := by
  ext x
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨_, rfl⟩
  · rintro ⟨t, rfl⟩
    refine ⟨negParam (r j) t, ?_⟩
    show T.circle j (negParam (r j) (negParam (r j) t)) = T.circle j t
    rw [negParam_negParam]

/-- Reversing components does not change the image of the tangle. -/
theorem carrier_reverse (T : TangleB a c) (s : Fin a → Bool) (r : Fin c → Bool) :
    (T.reverse s r).carrier = T.carrier := by
  unfold carrier
  rw [iUnion_congr (reverse_arc_image T s r), iUnion_congr (reverse_circle_range T s r)]

/-- Reversing the same components twice gives the tangle back. -/
theorem reverse_reverse (T : TangleB a c) (s : Fin a → Bool) (r : Fin c → Bool) :
    (T.reverse s r).reverse s r = T :=
  ext_of rfl rfl (fun i t => by
    show T.arc i (revParam (s i) (revParam (s i) t)) = T.arc i t
    rw [revParam_revParam]) (fun j t => by
    show T.circle j (negParam (r j) (negParam (r j) t)) = T.circle j t
    rw [negParam_negParam])

end Reverse
/-! ### The components of a tangle as sets -/

section Components

variable {a c : ℕ}

/-- A preconnected set inside a finite union of closed, pairwise disjoint sets lies in each of
them that it meets. -/
theorem subset_of_isPreconnected_of_subset_iUnion {ι X : Type*} [Finite ι] [TopologicalSpace X]
    {K : ι → Set X} (hK : ∀ m, IsClosed (K m))
    (hdisj : ∀ m m', (K m ∩ K m').Nonempty → m = m') {S : Set X} (hS : IsPreconnected S)
    (hsub : S ⊆ ⋃ m, K m) {m₀ : ι} (hm₀ : (S ∩ K m₀).Nonempty) : S ⊆ K m₀ := by
  have hv : IsClosed (⋃ m ∈ {m | m ≠ m₀}, K m) :=
    (Set.toFinite _).isClosed_biUnion fun m _ => hK m
  have hcover : S ⊆ K m₀ ∪ ⋃ m ∈ {m | m ≠ m₀}, K m := by
    intro x hx
    obtain ⟨m, hm⟩ := mem_iUnion.1 (hsub hx)
    by_cases h : m = m₀
    · left
      rw [← h]
      exact hm
    · right
      exact mem_iUnion₂.2 ⟨m, h, hm⟩
  have hempty : S ∩ (K m₀ ∩ ⋃ m ∈ {m | m ≠ m₀}, K m) = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    rintro x ⟨-, hx, hx'⟩
    obtain ⟨m, hm, hxm⟩ := mem_iUnion₂.1 hx'
    exact hm (hdisj m m₀ ⟨x, hxm, hx⟩)
  rcases isPreconnected_iff_subset_of_disjoint_closed.1 hS (K m₀) _ (hK m₀) hv hcover hempty
    with h | h
  · exact h
  · obtain ⟨x, hxS, hx⟩ := hm₀
    obtain ⟨m, hm, hxm⟩ := mem_iUnion₂.1 (h hxS)
    exact absurd (hdisj m m₀ ⟨x, hxm, hx⟩) hm

/-- The components of a tangle as sets: the images of its arcs and of its closed curves. -/
def component (T : TangleB a c) : Fin a ⊕ Fin c → Set (ℝ × ℝ × ℝ)
  | Sum.inl i => T.arc i '' Icc (0 : ℝ) 1
  | Sum.inr j => range (T.circle j)

/-- The image of a tangle is the union of its components. -/
theorem carrier_eq_iUnion_component (T : TangleB a c) : T.carrier = ⋃ m, T.component m := by
  rw [iUnion_sum]
  rfl

/-- A closed curve of a tangle takes all its values on `[0, 1]`. -/
theorem range_circle_eq_image (T : TangleB a c) (j : Fin c) :
    range (T.circle j) = T.circle j '' Icc (0 : ℝ) 1 := by
  ext x
  constructor
  · rintro ⟨t, rfl⟩
    refine ⟨Int.fract t, ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩, ?_⟩
    have h1 := (T.circle_periodic j).sub_int_mul_eq (x := t) ⌊t⌋
    rw [mul_one] at h1
    exact h1
  · rintro ⟨t, -, rfl⟩
    exact ⟨t, rfl⟩

/-- The components of a tangle are closed sets. -/
theorem isClosed_component (T : TangleB a c) (m : Fin a ⊕ Fin c) : IsClosed (T.component m) := by
  rcases m with i | j
  · exact (isCompact_Icc.image (T.arc_contDiff i).continuous).isClosed
  · show IsClosed (range (T.circle j))
    rw [range_circle_eq_image]
    exact (isCompact_Icc.image (T.circle_contDiff j).continuous).isClosed

/-- The components of a tangle are connected. -/
theorem isPreconnected_component (T : TangleB a c) (m : Fin a ⊕ Fin c) :
    IsPreconnected (T.component m) := by
  rcases m with i | j
  · exact isPreconnected_Icc.image _ (T.arc_contDiff i).continuous.continuousOn
  · exact isPreconnected_range (T.circle_contDiff j).continuous

/-- The components of a tangle are nonempty. -/
theorem component_nonempty (T : TangleB a c) (m : Fin a ⊕ Fin c) : (T.component m).Nonempty := by
  rcases m with i | j
  · exact ⟨T.arc i 0, 0, left_mem_Icc.2 zero_le_one, rfl⟩
  · exact ⟨T.circle j 0, 0, rfl⟩

/-- Distinct components of a tangle are disjoint. -/
theorem eq_of_component_inter_nonempty (T : TangleB a c) {m m' : Fin a ⊕ Fin c}
    (h : (T.component m ∩ T.component m').Nonempty) : m = m' := by
  obtain ⟨x, hx, hx'⟩ := h
  rcases m with i | j <;> rcases m' with i' | j'
  · obtain ⟨t, ht, rfl⟩ := hx
    obtain ⟨t', ht', h'⟩ := hx'
    rw [(T.arc_injective i' i t' ht' t ht h').1]
  · obtain ⟨t, ht, rfl⟩ := hx
    obtain ⟨t', h'⟩ := hx'
    exact absurd h'.symm (T.arc_ne_circle i j' t ht t')
  · obtain ⟨t, rfl⟩ := hx
    obtain ⟨t', ht', h'⟩ := hx'
    exact absurd h' (T.arc_ne_circle i' j t' ht' t)
  · obtain ⟨t, rfl⟩ := hx
    obtain ⟨t', h'⟩ := hx'
    rw [(T.circle_eq_imp h').1]

/-- No point lies both in the open box and on the lines that carry the end points. -/
theorem notMem_endLines_of_mem_openBox {w h : ℝ} {p : ℝ × ℝ × ℝ} (hp : p ∈ openBox w h) :
    p ∉ endLines w h := by
  rintro ⟨-, -, -, h0 | h1⟩
  · exact lt_irrefl _ (h0 ▸ hp.2.2.2.2.1)
  · exact lt_irrefl _ (h1 ▸ hp.2.2.2.2.2)

/-- Two tangles with the same image have the same components, whatever their numbers of arcs and
of closed curves. -/
theorem exists_component_eq {a' c' : ℕ} {T : TangleB a c} {T' : TangleB a' c'}
    (hc : T.carrier = T'.carrier) (m : Fin a ⊕ Fin c) :
    ∃ m' : Fin a' ⊕ Fin c', T'.component m' = T.component m := by
  obtain ⟨x, hx⟩ := T.component_nonempty m
  have hxT' : x ∈ ⋃ m', T'.component m' := by
    rw [← carrier_eq_iUnion_component, ← hc, carrier_eq_iUnion_component]
    exact mem_iUnion.2 ⟨m, hx⟩
  obtain ⟨m', hm'⟩ := mem_iUnion.1 hxT'
  refine ⟨m', Subset.antisymm ?_ ?_⟩
  · refine subset_of_isPreconnected_of_subset_iUnion T.isClosed_component
      (fun _ _ => T.eq_of_component_inter_nonempty) (T'.isPreconnected_component m') ?_
      ⟨x, hm', hx⟩
    rw [← carrier_eq_iUnion_component, hc, carrier_eq_iUnion_component]
    exact subset_iUnion _ m'
  · refine subset_of_isPreconnected_of_subset_iUnion T'.isClosed_component
      (fun _ _ => T'.eq_of_component_inter_nonempty) (T.isPreconnected_component m) ?_
      ⟨x, hx, hm'⟩
    rw [← carrier_eq_iUnion_component, ← hc, carrier_eq_iUnion_component]
    exact subset_iUnion _ m

/-- Two tangles in one box with the same image have the same arcs, as sets, up to a
permutation. -/
theorem exists_perm_arc_image_eq {T T' : TangleB a c} (hw : T.width = T'.width)
    (hh : T.height = T'.height) (hc : T.carrier = T'.carrier) :
    ∃ σ : Equiv.Perm (Fin a), ∀ i,
      T'.arc (σ i) '' Icc (0 : ℝ) 1 = T.arc i '' Icc (0 : ℝ) 1 := by
  have hex : ∀ i, ∃ i', T'.arc i' '' Icc (0 : ℝ) 1 = T.arc i '' Icc (0 : ℝ) 1 := by
    intro i
    obtain ⟨m', hm'⟩ := exists_component_eq hc (Sum.inl i)
    rcases m' with i' | j'
    · exact ⟨i', hm'⟩
    · exfalso
      have h0 : T.arc i 0 ∈ T'.component (Sum.inr j') := by
        rw [hm']
        exact ⟨0, left_mem_Icc.2 zero_le_one, rfl⟩
      obtain ⟨t, ht⟩ := h0
      have hbox := T'.circle_mem_openBox j' t
      rw [ht, ← hw, ← hh] at hbox
      exact notMem_endLines_of_mem_openBox hbox (T.arc_zero_mem i)
  choose f hf using hex
  have hinj : Function.Injective f := by
    intro i i₂ h
    have e : T.arc i '' Icc (0 : ℝ) 1 = T.arc i₂ '' Icc (0 : ℝ) 1 := by rw [← hf i, ← hf i₂, h]
    have hmem : T.arc i 0 ∈ T.arc i₂ '' Icc (0 : ℝ) 1 := by
      rw [← e]
      exact ⟨0, left_mem_Icc.2 zero_le_one, rfl⟩
    obtain ⟨t, ht, h'⟩ := hmem
    exact (T.arc_injective i₂ i t ht 0 (left_mem_Icc.2 zero_le_one) h').1.symm
  exact ⟨Equiv.ofBijective f ⟨hinj, Finite.injective_iff_surjective.1 hinj⟩, fun i => hf i⟩

/-- Two tangles in one box with the same image have the same closed curves, as sets, up to a
permutation. -/
theorem exists_perm_circle_range_eq {T T' : TangleB a c} (hw : T.width = T'.width)
    (hh : T.height = T'.height) (hc : T.carrier = T'.carrier) :
    ∃ τ : Equiv.Perm (Fin c), ∀ j, range (T'.circle (τ j)) = range (T.circle j) := by
  have hex : ∀ j, ∃ j', range (T'.circle j') = range (T.circle j) := by
    intro j
    obtain ⟨m', hm'⟩ := exists_component_eq hc (Sum.inr j)
    rcases m' with i' | j'
    · exfalso
      have h0 : T'.arc i' 0 ∈ T.component (Sum.inr j) := by
        rw [← hm']
        exact ⟨0, left_mem_Icc.2 zero_le_one, rfl⟩
      obtain ⟨t, ht⟩ := h0
      have hbox := T.circle_mem_openBox j t
      rw [ht, hw, hh] at hbox
      exact notMem_endLines_of_mem_openBox hbox (T'.arc_zero_mem i')
    · exact ⟨j', hm'⟩
  choose f hf using hex
  have hinj : Function.Injective f := by
    intro j j₂ h
    have e : range (T.circle j) = range (T.circle j₂) := by rw [← hf j, ← hf j₂, h]
    have hmem : T.circle j 0 ∈ range (T.circle j₂) := by
      rw [← e]
      exact ⟨0, rfl⟩
    obtain ⟨t, h'⟩ := hmem
    exact (T.circle_eq_imp h').1.symm
  exact ⟨Equiv.ofBijective f ⟨hinj, Finite.injective_iff_surjective.1 hinj⟩, fun j => hf j⟩

end Components
/-! ### Tangles with the same image -/

section Main

variable {a c : ℕ}

/-- Two tangles in one box with the same image differ by reversals of some components and a
change of parametrisation: after reversing suitable arcs and closed curves of the first, the
second is obtained from it by an orientation-preserving change of parametrisation. -/
theorem exists_isReparam_reverse_of_carrier_eq {T T' : TangleB a c} (hw : T.width = T'.width)
    (hh : T.height = T'.height) (hc : T.carrier = T'.carrier) :
    ∃ (s : Fin a → Bool) (r : Fin c → Bool), (T.reverse s r).IsReparam T' := by
  classical
  have z0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have z1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  obtain ⟨σ, hσ⟩ := exists_perm_arc_image_eq hw hh hc
  obtain ⟨τ, hτ⟩ := exists_perm_circle_range_eq hw hh hc
  -- the end points of matching arcs agree, in one order or the other
  have hends : ∀ i, (T'.arc (σ i) 0 = T.arc i 0 ∧ T'.arc (σ i) 1 = T.arc i 1) ∨
      (T'.arc (σ i) 0 = T.arc i 1 ∧ T'.arc (σ i) 1 = T.arc i 0) := by
    intro i
    have key : ∀ t ∈ Icc (0 : ℝ) 1, T'.arc (σ i) t ∈ endLines T'.width T'.height →
        T'.arc (σ i) t = T.arc i 0 ∨ T'.arc (σ i) t = T.arc i 1 := by
      intro t ht hmem
      have hin : T'.arc (σ i) t ∈ T.arc i '' Icc (0 : ℝ) 1 := by
        rw [← hσ i]
        exact ⟨t, ht, rfl⟩
      obtain ⟨u, hu, hue⟩ := hin
      rcases eq_or_lt_of_le hu.1 with h | h
      · left
        rw [← hue, ← h]
      · rcases eq_or_lt_of_le hu.2 with h' | h'
        · right
          rw [← hue, h']
        · exfalso
          have hbox := T.arc_mem_openBox i u ⟨h, h'⟩
          rw [hue, hw, hh] at hbox
          exact notMem_endLines_of_mem_openBox hbox hmem
    have hne : T'.arc (σ i) 0 ≠ T'.arc (σ i) 1 := fun h =>
      zero_ne_one (T'.arc_injective _ _ 0 z0 1 z1 h).2
    rcases key 0 z0 (T'.arc_zero_mem _) with h0 | h0 <;>
      rcases key 1 z1 (T'.arc_one_mem _) with h1 | h1
    · exact absurd (h0.trans h1.symm) hne
    · exact Or.inl ⟨h0, h1⟩
    · exact Or.inr ⟨h0, h1⟩
    · exact absurd (h0.trans h1.symm) hne
  set s : Fin a → Bool := fun i => decide (T'.arc (σ i) 0 = T.arc i 1) with hs
  -- the closed curves
  have hcirc : ∀ j, ∃ (b : Bool) (ψ : ℝ → ℝ), IsIncrDiffeo ψ ∧ (∀ t, ψ (t + 1) = ψ t + 1) ∧
      ∀ t, T'.circle (τ j) t = T.circle j (negParam b (ψ t)) := fun j =>
    exists_isIncrDiffeo_of_range_subset (T.circle_contDiff j) (T.circle_periodic j)
      (T.circle_deriv_ne_zero j) (fun _ _ h => (T.circle_eq_imp h).2)
      (T'.circle_contDiff _) (T'.circle_periodic _) (T'.circle_deriv_ne_zero _)
      (fun _ _ h => (T'.circle_eq_imp h).2) (hτ j).le
  choose r ψ hψ hψs hψe using hcirc
  -- the arcs
  have harc : ∀ i, ∃ φ : ℝ → ℝ, IsIncrDiffeo φ ∧ φ 0 = 0 ∧ φ 1 = 1 ∧
      ∀ t ∈ Icc (0 : ℝ) 1, T'.arc (σ i) t = (T.reverse s r).arc i (φ t) := by
    intro i
    have hT01 : T.arc i 0 ≠ T.arc i 1 := fun h =>
      zero_ne_one (T.arc_injective i i 0 z0 1 z1 h).2
    refine exists_isIncrDiffeo_of_image_subset ((T.reverse s r).arc_contDiff i)
      (T'.arc_contDiff (σ i))
      (fun t ht t' ht' h => ((T.reverse s r).arc_injective i i t ht t' ht' h).2)
      (fun t ht t' ht' h => (T'.arc_injective _ _ t ht t' ht' h).2)
      ((T.reverse s r).arc_deriv_ne_zero i) (T'.arc_deriv_ne_zero (σ i))
      (by rw [reverse_arc_image, hσ i]) ?_ ?_
    · show T'.arc (σ i) 0 = T.arc i (revParam (s i) 0)
      rcases hends i with ⟨h0, h1⟩ | ⟨h0, h1⟩
      · have hsi : s i = false := by
          simp only [hs, decide_eq_false_iff_not]
          exact fun h => hT01 (h0.symm.trans h)
        rw [hsi]
        exact h0
      · have hsi : s i = true := by
          simp only [hs, decide_eq_true_eq]
          exact h0
        rw [hsi]
        show T'.arc (σ i) 0 = T.arc i (1 - 0)
        rw [sub_zero]
        exact h0
    · show T'.arc (σ i) 1 = T.arc i (revParam (s i) 1)
      rcases hends i with ⟨h0, h1⟩ | ⟨h0, h1⟩
      · have hsi : s i = false := by
          simp only [hs, decide_eq_false_iff_not]
          exact fun h => hT01 (h0.symm.trans h)
        rw [hsi]
        exact h1
      · have hsi : s i = true := by
          simp only [hs, decide_eq_true_eq]
          exact h0
        rw [hsi]
        show T'.arc (σ i) 1 = T.arc i (1 - 1)
        rw [sub_self]
        exact h1
  choose φ hφ hφ0 hφ1 hφe using harc
  exact ⟨s, r, σ, τ, φ, ψ, IsReparamVia.of_forall hw hh
    (fun i => ⟨hφ i, hφ0 i, hφ1 i, hφe i⟩) (fun j => ⟨hψ j, hψs j, fun t => hψe j t⟩)⟩

/-- An increasing diffeomorphism of the line conjugated by the reversal of `[0, 1]` is an
increasing diffeomorphism. -/
theorem IsIncrDiffeo.revParam_conj {φ : ℝ → ℝ} (h : IsIncrDiffeo φ) (b : Bool) :
    IsIncrDiffeo fun t => revParam b (φ (revParam b t)) := by
  cases b
  · exact h
  · show IsIncrDiffeo fun t => 1 - φ (1 - t)
    have hd : ∀ t, HasDerivAt (fun t => 1 - φ (1 - t)) (deriv φ (1 - t)) t := by
      intro t
      have h1 : HasDerivAt (fun t : ℝ => 1 - t) (-1) t := by
        simpa using (hasDerivAt_id' t).const_sub 1
      have h2 := ((h.hasDerivAt (1 - t)).comp t h1).const_sub 1
      have e : -(deriv φ (1 - t) * -1) = deriv φ (1 - t) := by ring
      rw [e] at h2
      exact h2
    refine ⟨contDiff_const.sub (h.contDiff.comp (contDiff_const.sub contDiff_id)), fun t => ?_,
      fun y => ?_⟩
    · rw [(hd t).deriv]
      exact h.deriv_pos _
    · obtain ⟨u, hu⟩ := h.surjective (1 - y)
      exact ⟨1 - u, by show 1 - φ (1 - (1 - u)) = y; rw [sub_sub_cancel, hu, sub_sub_cancel]⟩

/-- An increasing diffeomorphism of the line conjugated by `t ↦ -t` is an increasing
diffeomorphism. -/
theorem IsIncrDiffeo.negParam_conj {φ : ℝ → ℝ} (h : IsIncrDiffeo φ) (b : Bool) :
    IsIncrDiffeo fun t => negParam b (φ (negParam b t)) := by
  cases b
  · exact h
  · show IsIncrDiffeo fun t => -φ (-t)
    have hd : ∀ t, HasDerivAt (fun t => -φ (-t)) (deriv φ (-t)) t := by
      intro t
      have h1 : HasDerivAt (fun t : ℝ => -t) (-1) t := (hasDerivAt_id' t).neg
      have h2 := ((h.hasDerivAt (-t)).comp t h1).neg
      have e : -(deriv φ (-t) * -1) = deriv φ (-t) := by ring
      rw [e] at h2
      exact h2
    refine ⟨(h.contDiff.comp contDiff_neg).neg, fun t => ?_, fun y => ?_⟩
    · rw [(hd t).deriv]
      exact h.deriv_pos _
    · obtain ⟨u, hu⟩ := h.surjective (-y)
      exact ⟨-u, by show -φ (- -u) = y; rw [neg_neg, hu, neg_neg]⟩

/-- A change of parametrisation between two tangles remains one after reversing components of
the first, if the matching components of the second are reversed as well. -/
theorem IsReparam.exists_reverse {T T' : TangleB a c} (h : T.IsReparam T') (s : Fin a → Bool)
    (r : Fin c → Bool) :
    ∃ (s' : Fin a → Bool) (r' : Fin c → Bool), (T.reverse s r).IsReparam (T'.reverse s' r') := by
  obtain ⟨σ, τ, φ, ψ, h⟩ := h
  refine ⟨fun i => s (σ.symm i), fun j => r (τ.symm j), σ, τ,
    fun i t => revParam (s i) (φ i (revParam (s i) t)),
    fun j t => negParam (r j) (ψ j (negParam (r j) t)),
    IsReparamVia.of_forall h.width_eq h.height_eq (fun i => ⟨(h.arc_diffeo i).revParam_conj _,
      ?_, ?_, fun t ht => ?_⟩) (fun j => ⟨(h.circle_diffeo j).negParam_conj _, fun t => ?_,
      fun t => ?_⟩)⟩
  · cases s i
    · exact h.arc_zero i
    · show 1 - φ i (1 - 0) = 0
      rw [sub_zero, h.arc_one i, sub_self]
  · cases s i
    · exact h.arc_one i
    · show 1 - φ i (1 - 1) = 1
      rw [sub_self, h.arc_zero i, sub_zero]
  · show T'.arc (σ i) (revParam (s (σ.symm (σ i))) t) =
      T.arc i (revParam (s i) (revParam (s i) (φ i (revParam (s i) t))))
    rw [Equiv.symm_apply_apply, revParam_revParam]
    exact h.arc_eq i (revParam_mem_Icc (s i) ht)
  · cases r j
    · exact h.circle_add_one j t
    · show -ψ j (-(t + 1)) = -ψ j (-t) + 1
      have e := h.circle_add_one j (-(t + 1))
      have e' : -(t + 1) + 1 = -t := by ring
      rw [e'] at e
      rw [e]
      ring
  · show T'.circle (τ j) (negParam (r (τ.symm (τ j))) t) =
      T.circle j (negParam (r j) (negParam (r j) (ψ j (negParam (r j) t))))
    rw [Equiv.symm_apply_apply, negParam_negParam]
    exact h.circle_eq j _

/-- Reversing the same components in all members of a smooth family of tangles gives a smooth
family. -/
theorem IsSmoothFamily.reverse {F : ℝ → TangleB a c} (hF : IsSmoothFamily F) (s : Fin a → Bool)
    (r : Fin c → Bool) : IsSmoothFamily fun u => (F u).reverse s r :=
  IsSmoothFamily.of_forall (fun u => hF.width_eq u 0) (fun u => hF.height_eq u 0)
    (fun i => (hF.contDiff_arc i).comp
      (contDiff_fst.prodMk ((revParam_contDiff (s i)).comp contDiff_snd)))
    (fun j => (hF.contDiff_circle j).comp
      (contDiff_fst.prodMk ((negParam_contDiff (r j)).comp contDiff_snd)))

/-- Reversing the same components in all members of a family of tangles with fixed end points
gives a family with fixed end points. -/
theorem HasFixedEnds.reverse {F : ℝ → TangleB a c} (hE : HasFixedEnds F) (s : Fin a → Bool)
    (r : Fin c → Bool) : HasFixedEnds fun u => (F u).reverse s r := by
  refine HasFixedEnds.of_forall (fun u i => ?_) (fun u i => ?_)
  · show (F u).arc i (revParam (s i) 0) = (F 0).arc i (revParam (s i) 0)
    cases s i
    · exact hE.arc_zero u 0 i
    · show (F u).arc i (1 - 0) = (F 0).arc i (1 - 0)
      rw [sub_zero]
      exact hE.arc_one u 0 i
  · show (F u).arc i (revParam (s i) 1) = (F 0).arc i (revParam (s i) 1)
    cases s i
    · exact hE.arc_one u 0 i
    · show (F u).arc i (1 - 1) = (F 0).arc i (1 - 1)
      rw [sub_self]
      exact hE.arc_zero u 0 i

/-- A fixed-end isotopy between two tangles can be run with any components of the first
reversed: it ends at the second tangle with the matching components reversed. -/
theorem FixedEndIsotopic.exists_reverse {T T' : TangleB a c} (h : T.FixedEndIsotopic T')
    (s : Fin a → Bool) (r : Fin c → Bool) :
    ∃ (s' : Fin a → Bool) (r' : Fin c → Bool),
      (T.reverse s r).FixedEndIsotopic (T'.reverse s' r') := by
  obtain ⟨F, hF, hE, h0, h1⟩ := h
  obtain ⟨s₁, r₁, h0'⟩ := h0.exists_reverse s r
  obtain ⟨s₂, r₂, h1'⟩ := h1.exists_reverse s₁ r₁
  exact ⟨s₂, r₂, fun u => (F u).reverse s₁ r₁, hF.reverse s₁ r₁, hE.reverse s₁ r₁, h0', h1'⟩

/-- If `T₁` and `T₂` are tangles in one box with the same image and `T₂` is fixed-end isotopic to
`T₃`, then `T₁` is fixed-end isotopic to a tangle with the image of `T₃`. -/
theorem exists_fixedEndIsotopic_of_carrier_eq {T₁ T₂ T₃ : TangleB a c}
    (hw : T₁.width = T₂.width) (hh : T₁.height = T₂.height) (hc : T₁.carrier = T₂.carrier)
    (h : T₂.FixedEndIsotopic T₃) :
    ∃ D : TangleB a c, D.carrier = T₃.carrier ∧ T₁.FixedEndIsotopic D := by
  obtain ⟨s, r, hre⟩ := exists_isReparam_reverse_of_carrier_eq hw hh hc
  obtain ⟨s', r', h'⟩ := (hre.fixedEndIsotopic.trans h).exists_reverse s r
  rw [reverse_reverse] at h'
  exact ⟨T₃.reverse s' r', carrier_reverse _ _ _, h'⟩

/-- Fixed-end isotopy of unoriented tangles is symmetric: if `T` is fixed-end isotopic to a
tangle with the image of `T'`, a tangle in the same box, then `T'` is fixed-end isotopic to a
tangle with the image of `T`. -/
theorem exists_fixedEndIsotopic_carrier_symm {T T' : TangleB a c} (hw : T.width = T'.width)
    (hh : T.height = T'.height)
    (h : ∃ D : TangleB a c, D.carrier = T'.carrier ∧ T.FixedEndIsotopic D) :
    ∃ D : TangleB a c, D.carrier = T.carrier ∧ T'.FixedEndIsotopic D := by
  obtain ⟨D, hD, hTD⟩ := h
  exact exists_fixedEndIsotopic_of_carrier_eq (hw.symm.trans hTD.width_eq)
    (hh.symm.trans hTD.height_eq) hD.symm hTD.symm

/-- Fixed-end isotopy of unoriented tangles is transitive: if `T` is fixed-end isotopic to a
tangle with the image of `T'`, a tangle in the same box, and `T'` to a tangle with the image of
`T''`, then `T` is fixed-end isotopic to a tangle with the image of `T''`. -/
theorem exists_fixedEndIsotopic_carrier_trans {T T' T'' : TangleB a c} (hw : T.width = T'.width)
    (hh : T.height = T'.height)
    (h : ∃ D : TangleB a c, D.carrier = T'.carrier ∧ T.FixedEndIsotopic D)
    (h' : ∃ D : TangleB a c, D.carrier = T''.carrier ∧ T'.FixedEndIsotopic D) :
    ∃ D : TangleB a c, D.carrier = T''.carrier ∧ T.FixedEndIsotopic D := by
  obtain ⟨D₁, hD₁, h₁⟩ := h
  obtain ⟨D₂, hD₂, h₂⟩ := h'
  obtain ⟨D, hD, h₃⟩ := exists_fixedEndIsotopic_of_carrier_eq (h₁.width_eq.symm.trans hw)
    (h₁.height_eq.symm.trans hh) hD₁ h₂
  exact ⟨D, hD.trans hD₂, h₁.trans h₃⟩

end Main

/-! ### Tangles with the same oriented image -/

section Oriented

variable {a c : ℕ}

/-- Reversing no component gives the tangle back. -/
theorem reverse_false (T : TangleB a c) : T.reverse (fun _ => false) (fun _ => false) = T :=
  ext_of rfl rfl (fun _ _ => rfl) (fun _ _ => rfl)

/-- Two tangles in one box with the same oriented image are obtained from each other by an
orientation-preserving change of parametrisation. -/
theorem isReparam_of_orientedCarrier_eq {T T' : TangleB a c} (hw : T.width = T'.width)
    (hh : T.height = T'.height) (hc : T.orientedCarrier = T'.orientedCarrier) :
    T.IsReparam T' := by
  have hcar : T.carrier = T'.carrier := by
    rw [← image_fst_orientedCarrier, ← image_fst_orientedCarrier, hc]
  obtain ⟨s, r, hsr⟩ := exists_isReparam_reverse_of_carrier_eq hw hh hcar
  have hoc : (T.reverse s r).orientedCarrier = T.orientedCarrier := by
    rw [hc]
    exact hsr.orientedCarrier_eq.symm
  have key : ∀ {p v : ℝ × ℝ × ℝ}, v ≠ 0 → (p, v) ∈ T.orientedCarrier →
      (p, -v) ∉ T.orientedCarrier := by
    intro p v hv h h'
    obtain ⟨k, hk, e⟩ := T.exists_pos_smul_eq_of_mem_orientedCarrier h h'
    have h2 : (1 + k) • v = 0 := by
      rw [add_smul, one_smul, ← e, add_neg_cancel]
    rcases smul_eq_zero.1 h2 with h3 | h3
    · linarith
    · exact hv h3
  have hs : s = fun _ => false := by
    funext i
    by_contra hsi
    have hsi' : s i = true := by simpa using hsi
    have hmem : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have h1 : (T.arc i (1 / 2), deriv (T.arc i) (1 / 2)) ∈ T.orientedCarrier :=
      Or.inl ⟨i, 1 / 2, hmem, 1, one_pos, by rw [one_smul]⟩
    have e : revParam true (1 / 2) = 1 / 2 := by norm_num [revParam]
    have hd : deriv ((T.reverse s r).arc i) (1 / 2) = -deriv (T.arc i) (1 / 2) := by
      have hfun : (T.reverse s r).arc i = fun t => T.arc i (revParam true t) := by
        funext t
        rw [reverse_arc, hsi']
      rw [hfun, deriv_comp_revParam true ((T.arc_contDiff i).differentiable (by simp)), e]
      simp
    have h2 : ((T.reverse s r).arc i (1 / 2), deriv ((T.reverse s r).arc i) (1 / 2)) ∈
        (T.reverse s r).orientedCarrier :=
      Or.inl ⟨i, 1 / 2, hmem, 1, one_pos, by rw [one_smul]⟩
    rw [hoc, hd, reverse_arc, hsi', e] at h2
    exact key (T.arc_deriv_ne_zero i _ hmem) h1 h2
  have hr : r = fun _ => false := by
    funext j
    by_contra hrj
    have hrj' : r j = true := by simpa using hrj
    have h1 : (T.circle j 0, deriv (T.circle j) 0) ∈ T.orientedCarrier :=
      Or.inr ⟨j, 0, 1, one_pos, by rw [one_smul]⟩
    have hd : deriv ((T.reverse s r).circle j) 0 = -deriv (T.circle j) 0 := by
      have hfun : (T.reverse s r).circle j = fun t => T.circle j (-t) := by
        funext t
        rw [reverse_circle, hrj']
        rfl
      rw [hfun]
      have h1 : HasDerivAt (fun t : ℝ => -t) (-1) 0 := hasDerivAt_neg' 0
      have h2 : HasDerivAt (fun t => T.circle j (-t)) ((-1 : ℝ) • deriv (T.circle j) (-0)) 0 :=
        ((T.circle_contDiff j).differentiable (by simp) (-0)).hasDerivAt.scomp 0 h1
      rw [h2.deriv]
      simp
    have h2 : ((T.reverse s r).circle j 0, deriv ((T.reverse s r).circle j) 0) ∈
        (T.reverse s r).orientedCarrier :=
      Or.inr ⟨j, 0, 1, one_pos, by rw [one_smul]⟩
    rw [hoc, hd, reverse_circle, hrj'] at h2
    have e : negParam true 0 = 0 := by norm_num [negParam]
    rw [e] at h2
    exact key (T.circle_deriv_ne_zero j 0) h1 h2
  rw [hs, hr, reverse_false] at hsr
  exact hsr

/-- Two tangles with the same numbers of components are obtained from each other by an
orientation-preserving change of parametrisation exactly when they lie in the same box and have
the same oriented image. -/
theorem isReparam_iff_orientedCarrier_eq {T T' : TangleB a c} :
    T.IsReparam T' ↔
      T.width = T'.width ∧ T.height = T'.height ∧ T.orientedCarrier = T'.orientedCarrier :=
  ⟨fun h => ⟨h.width_eq, h.height_eq, h.orientedCarrier_eq.symm⟩,
    fun h => isReparam_of_orientedCarrier_eq h.1 h.2.1 h.2.2⟩

end Oriented

end TangleB
