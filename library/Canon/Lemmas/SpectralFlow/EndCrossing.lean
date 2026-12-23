/-
A segment that ends in a kernel the perturbation moves only at second order.
-/
import Canon.Lemmas.SpectralFlow.AffineFamily
import Canon.Lemmas.SpectralFlow.TrialSpaces

/-!
# An end with a kernel of second order

Let `F` and `G` be orthogonal finite-dimensional spaces of the same dimension, killed by `A`, and
exchanged injectively by `B`. Let `R` be a small symmetric operator which kills `F` and is definite
on `G`, and let `A + t • B` be bounded below on the orthogonal complement of `F ⊔ G`. Along
`A + R + t • B` only `F` is a kernel, at `t = 0`, and `B` moves it at second order, against the
sign of `R` on `G`. So the flow from `t = 1` to `t = 0` is the dimension of `F` if `R` is positive
on `G` and zero if it is negative.

The eigenvalues are counted by trial spaces on which the quadratic form beats the square of the
operator, so no preimage of the image of `F` under `B` is needed.

## Main results

* `SpectralFlow.AffineFamily.IsEndCrossing.eq_zero_of_model_eq_zero`: the kernel is at the end only.
* `SpectralFlow.AffineFamily.IsEndCrossing.flow_end_of_pos`,
  `SpectralFlow.AffineFamily.IsEndCrossing.flow_end_of_neg`: the
  flow at the end.
-/

open Module Filter Topology AffineMap
open scoped RealInnerProductSpace

noncomputable section

namespace SpectralFlow

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S]

namespace AffineFamily

variable {X : Type*} [AddCommGroup X] [Module ℝ X] {V : Type*} [AddCommGroup V] [Module ℝ V]
  (Φ : AffineFamily X S V) {x w : X} {R : End ℝ S} {F G : Submodule ℝ S} {C m r : ℝ}

/-- The hypotheses of an end of second order with the correction `R`. -/
structure IsEndCrossing (x w : X) (R : End ℝ S) (F G : Submodule ℝ S) (C m : ℝ) : Prop where
  /-- The two spaces are orthogonal. -/
  isOrtho : F ⟂ G
  /-- The two spaces have the same dimension. -/
  finrank_eq : finrank ℝ G = finrank ℝ F
  /-- The operator is the correction on the two spaces. -/
  apply_eq : ∀ v ∈ F ⊔ G, Φ.model x v = R v
  /-- The correction is symmetric. -/
  isSymmetric : R.IsSymmetric
  /-- The correction kills the kernel. -/
  apply_kernel : ∀ f ∈ F, R f = 0
  /-- The bound of the correction is positive. -/
  pos : 0 < C
  /-- The correction is small. -/
  norm_le : ∀ v, ‖R v‖ ≤ C * ‖v‖
  /-- The correction is small against the gap. -/
  small : 18 * C < m
  /-- The direction maps the kernel to the second space. -/
  linear_mem_right : ∀ f ∈ F, Φ.model.linear w f ∈ G
  /-- The direction maps the second space to the kernel. -/
  linear_mem_left : ∀ g ∈ G, Φ.model.linear w g ∈ F
  /-- The direction is injective on the kernel. -/
  linear_injective : ∀ f ∈ F, Φ.model.linear w f = 0 → f = 0
  /-- The gap off the two spaces without the correction. -/
  gap : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ v ∈ (F ⊔ G)ᗮ,
    m * ‖v‖ ≤ ‖Φ.model x v - R v + t • Φ.model.linear w v‖

variable {Φ}

/-- The operators along the line. -/
private theorem model_add_smul (t : ℝ) :
    Φ.model (x + t • w) = Φ.model x + t • Φ.model.linear w := by
  have := Φ.model.map_vadd x (t • w)
  simpa [add_comm] using this

/-- The direction is symmetric. -/
private theorem isSymmetric_linear (x w : X) : (Φ.model.linear w).IsSymmetric := fun u v => by
  have h1 := (Φ.regular (x + (1 : ℝ) • w)).isSymmetric u v
  have h2 := (Φ.regular x).isSymmetric u v
  rw [model_add_smul] at h1
  simp only [one_smul, LinearMap.add_apply, inner_add_left, inner_add_right] at h1
  linarith

namespace IsEndCrossing

variable [FiniteDimensional ℝ F] [FiniteDimensional ℝ G]

variable (h : Φ.IsEndCrossing x w R F G C m)
include h

/-- The direction maps the kernel onto the second space. -/
private theorem exists_linear_eq {g : S} (hg : g ∈ G) : ∃ f ∈ F, Φ.model.linear w f = g := by
  let L : F →ₗ[ℝ] G := ((Φ.model.linear w).comp F.subtype).codRestrict G fun f =>
    h.linear_mem_right f f.2
  have hL : Function.Injective L := (injective_iff_map_eq_zero L).mpr fun f hf =>
    Subtype.ext (h.linear_injective f f.2 (congrArg Subtype.val hf))
  obtain ⟨f, hf⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    h.finrank_eq.symm).mp hL ⟨g, hg⟩
  exact ⟨f, f.2, congrArg Subtype.val hf⟩

omit [FiniteDimensional ℝ F] [FiniteDimensional ℝ G] in
/-- Off the two spaces the uncorrected operators stay in the complement. -/
private theorem uncorrected_mem_orthogonal (t : ℝ) {v : S} (hv : v ∈ (F ⊔ G)ᗮ) :
    Φ.model x v - R v + t • Φ.model.linear w v ∈ (F ⊔ G)ᗮ := by
  refine (Submodule.mem_orthogonal _ _).mpr fun u hu => ?_
  obtain ⟨f, hf, g, hg, rfl⟩ := Submodule.mem_sup.mp hu
  have hB : Φ.model.linear w (f + g) ∈ F ⊔ G := by
    rw [map_add]
    exact add_mem (Submodule.mem_sup_right (h.linear_mem_right f hf))
      (Submodule.mem_sup_left (h.linear_mem_left g hg))
  rw [inner_add_right, inner_sub_right, ← (Φ.regular x).isSymmetric, ← h.isSymmetric,
    h.apply_eq _ hu, sub_self, zero_add, real_inner_smul_right,
    ← isSymmetric_linear x w, Submodule.inner_right_of_mem_orthogonal hB hv, mul_zero]

omit h in
/-- The part of a sum in a space is no longer than the sum. -/
private theorem norm_le_norm_add {U : Submodule ℝ S} {u v : S} (hu : u ∈ U) (hv : v ∈ Uᗮ) :
    ‖v‖ ≤ ‖v + u‖ ∧ ‖u‖ ≤ ‖v + u‖ := by
  have e : ‖v + u‖ * ‖v + u‖ = ‖v‖ * ‖v‖ + ‖u‖ * ‖u‖ :=
    norm_add_sq_eq_norm_sq_add_norm_sq_real (Submodule.inner_left_of_mem_orthogonal hu hv)
  exact ⟨by nlinarith [norm_nonneg (v + u), norm_nonneg u, norm_nonneg v],
    by nlinarith [norm_nonneg (v + u), norm_nonneg u, norm_nonneg v]⟩

/-- On the line the operators have a kernel only at the end. -/
theorem eq_zero_of_model_eq_zero {t : ℝ}
    (ht : t ∈ Set.Ioc (0 : ℝ) 1) {v : S} (hv : Φ.model (x + t • w) v = 0) : v = 0 := by
  obtain ⟨u, hu, q, hq, rfl⟩ := (F ⊔ G).exists_add_mem_mem_orthogonal v
  obtain ⟨f, hf, g, hg, rfl⟩ := Submodule.mem_sup.mp hu
  have hFG : ∀ {f' g'}, f' ∈ F → g' ∈ G → ⟪g', f'⟫ = 0 := fun hf' hg' =>
    Submodule.isOrtho_iff_inner_eq.mp h.isOrtho.symm _ hg' _ hf'
  have hproj : ∀ f' ∈ F, ⟪Φ.model.linear w f', g⟫ = 0 := fun f' hf' => by
    have e := (Φ.regular (x + t • w)).isSymmetric f' (f + g + q)
    rw [hv, inner_zero_right, model_add_smul, LinearMap.add_apply, LinearMap.smul_apply,
      h.apply_eq _ (Submodule.mem_sup_left hf'), h.apply_kernel _ hf', zero_add,
      real_inner_smul_left, inner_add_right, inner_add_right,
      hFG hf (h.linear_mem_right f' hf'),
      Submodule.inner_right_of_mem_orthogonal
        (Submodule.mem_sup_right (h.linear_mem_right f' hf')) hq] at e
    simpa [ht.1.ne'] using e
  obtain ⟨f₀, hf₀, rfl⟩ := h.exists_linear_eq hg
  have hg0 : Φ.model.linear w f₀ = 0 := inner_self_eq_zero.mp (hproj f₀ hf₀)
  simp only [hg0, add_zero] at hv hu ⊢
  have hsplit : (Φ.model x q - R q + t • Φ.model.linear w q) + t • Φ.model.linear w f = -R q := by
    rw [model_add_smul, LinearMap.add_apply, LinearMap.smul_apply, map_add, map_add,
      h.apply_eq f hu, h.apply_kernel f hf, zero_add, smul_add] at hv
    linear_combination (norm := module) hv
  have hn := norm_le_norm_add (Submodule.smul_mem _ t
    (Submodule.mem_sup_right (S := F) (h.linear_mem_right f hf)))
    (h.uncorrected_mem_orthogonal t hq)
  rw [hsplit, norm_neg] at hn
  have hq0 : q = 0 := by
    have := h.gap t ⟨ht.1.le, ht.2⟩ q hq
    by_contra hq0
    nlinarith [norm_pos_iff.mpr hq0, h.norm_le q, h.small, h.pos, hn.1]
  simp only [hq0, map_zero, norm_zero] at hn
  have hf0 : f = 0 := h.linear_injective f hf <| by
    simpa [ht.1.ne'] using norm_le_zero_iff.mp hn.2
  simp [hq0, hf0]

/-- Near the end no eigenvalue is at the level `m / 2`, and the window holds at most twice the
dimension of the kernel. -/
private theorem window {t K : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hK : ∀ v, ‖Φ.model.linear w v‖ ≤ K * ‖v‖) (htK : t * K ≤ C) :
    (∀ μ : ℝ, |μ| = m / 2 → eigenspace ((Φ.model (x + t • w)).toPMap ⊤) μ = ⊥) ∧
      eigenCount ((Φ.model (x + t • w)).toPMap ⊤) (Set.Icc (-(m / 2)) (m / 2)) ≤
        2 * finrank ℝ F := by
  have hC := h.pos
  have hT : ∀ v, Φ.model (x + t • w) v = Φ.model x v + t • Φ.model.linear w v := fun v => by
    simp [model_add_smul]
  refine ⟨fun μ hμ => (Submodule.eq_bot_iff _).mpr fun v hv => ?_, ?_⟩
  · obtain ⟨u, hu, q, hq, rfl⟩ := (F ⊔ G).exists_add_mem_mem_orthogonal v
    have hv' := mem_eigenspace_toPMap_iff.mp hv
    rw [hT] at hv'
    have hBu : Φ.model.linear w u ∈ F ⊔ G := by
      obtain ⟨f, hf, g, hg, rfl⟩ := Submodule.mem_sup.mp hu
      rw [map_add]
      exact add_mem (Submodule.mem_sup_right (h.linear_mem_right f hf))
        (Submodule.mem_sup_left (h.linear_mem_left g hg))
    have hsplit : (Φ.model x q - R q + t • Φ.model.linear w q - μ • q) +
        (t • Φ.model.linear w u - μ • u) = -R (u + q) := by
      simp only [map_add, smul_add, h.apply_eq u hu] at hv' ⊢
      linear_combination (norm := module) hv'
    have hn := norm_le_norm_add (sub_mem (Submodule.smul_mem _ t hBu) (Submodule.smul_mem _ μ hu))
      (sub_mem (h.uncorrected_mem_orthogonal t hq) (Submodule.smul_mem _ μ hq))
    rw [hsplit, norm_neg] at hn
    have h1 := norm_sub_norm_le (Φ.model x q - R q + t • Φ.model.linear w q) (μ • q)
    have h2 := norm_sub_norm_le (μ • u) (t • Φ.model.linear w u)
    rw [norm_sub_rev (μ • u)] at h2
    simp only [norm_smul, Real.norm_eq_abs, hμ, abs_of_nonneg ht.1] at h1 h2
    have h3 := h.norm_le (u + q)
    have h4 := norm_add_le u q
    have h5 := mul_le_mul_of_nonneg_left (hK u) ht.1
    rw [← mul_assoc] at h5
    have h6 := h.gap t ht q hq
    have h7 : ‖u‖ = 0 ∧ ‖q‖ = 0 := by
      constructor <;> nlinarith [norm_nonneg u, norm_nonneg q, h.small, hn.1, hn.2,
        mul_le_mul_of_nonneg_right htK (norm_nonneg u), mul_le_mul_of_nonneg_left h4 hC.le]
    rw [norm_eq_zero.mp h7.1, norm_eq_zero.mp h7.2, add_zero]
  · set T := Φ.model (x + t • w) with hTdef
    refine le_trans (finrank_le_of_forall_mem_orthogonal_eq_zero
      (L := F ⊔ G) fun v hv hvo => ?_).2 ?_
    · have h1 := norm_sub_smul_le_of_mem_spectralSubspace (Φ.regular _).isSymmetric
        (c := 0) (ρ := m / 2) (fun μ hμ _ => by rw [sub_zero]; exact abs_le.mpr hμ) hv
      rw [zero_smul, sub_zero, abs_of_pos (by linarith [h.small]), hT] at h1
      have h2 := h.gap t ht v hvo
      have h3 : Φ.model x v - R v + t • Φ.model.linear w v =
          (Φ.model x v + t • Φ.model.linear w v) - R v := by abel
      rw [h3] at h2
      have h4 := norm_sub_le (Φ.model x v + t • Φ.model.linear w v) (R v)
      by_contra hv0
      nlinarith [norm_pos_iff.mpr hv0, h.norm_le v, h.small]
    · have := Submodule.finrank_sup_add_finrank_inf_eq F G
      rw [h.isOrtho.disjoint.eq_bot, finrank_bot, add_zero, h.finrank_eq] at this
      omega

omit [FiniteDimensional ℝ F] [FiniteDimensional ℝ G] in
/-- The trial space of the kernel at a parameter `t > 0`, for the sign `c` of the correction. -/
private theorem trial {t K c : ℝ} (ht : 0 < t) (hc : |c| = 1)
    (hK : ∀ v, ‖Φ.model.linear w v‖ ≤ K * ‖v‖) (htK : t * K ≤ C) :
    ∃ Y : Submodule ℝ S, finrank ℝ Y = finrank ℝ F ∧ ∀ v ∈ Y, v ≠ 0 →
      ‖Φ.model (x + t • w) v‖ ^ 2 < -(m / 2 * (c * ⟪Φ.model (x + t • w) v, v⟫)) := by
  have hC := h.pos
  set B := Φ.model.linear w
  let L : F →ₗ[ℝ] S := ((LinearMap.id : S →ₗ[ℝ] S) + (-(c * t / C)) • B).comp F.subtype
  have hFG : ∀ {f' g'}, f' ∈ F → g' ∈ G → ⟪f', g'⟫ = 0 := fun hf' hg' =>
    Submodule.isOrtho_iff_inner_eq.mp h.isOrtho _ hf' _ hg'
  have hLi : Function.Injective L := (injective_iff_map_eq_zero L).mpr fun f hf => by
    have e := congrArg (fun y => ⟪(f : S), y⟫) hf
    simp only [L, LinearMap.comp_apply, LinearMap.add_apply, LinearMap.id_apply,
      LinearMap.smul_apply, Submodule.subtype_apply, inner_add_right, real_inner_smul_right,
      inner_zero_right] at e
    rw [hFG f.2 (h.linear_mem_right f f.2), mul_zero, add_zero] at e
    exact Subtype.ext (inner_self_eq_zero.mp e)
  refine ⟨LinearMap.range L, LinearMap.finrank_range_of_inj hLi, ?_⟩
  rintro _ ⟨f, rfl⟩ hne
  set g := B f with hg
  have hgG : g ∈ G := h.linear_mem_right f f.2
  have hg0 : g ≠ 0 := fun e => hne <| by
    rw [show f = 0 from Subtype.ext (h.linear_injective f f.2 e), map_zero]
  set k := -(c * t / C) with hk
  have hLf : L f = (f : S) + k • g := rfl
  have hTv : Φ.model (x + t • w) (L f) = k • R g + t • g + (t * k) • B g := by
    rw [hLf, model_add_smul, LinearMap.add_apply, LinearMap.smul_apply, map_add, map_add,
      map_smul, map_smul, h.apply_eq _ (Submodule.mem_sup_left f.2), h.apply_kernel f f.2,
      h.apply_eq _ (Submodule.mem_sup_right hgG), zero_add, smul_add, smul_smul, add_assoc]
  have hBg : B g ∈ F := h.linear_mem_left g hgG
  have e1 : ⟪R g, (f : S)⟫ = 0 := by rw [h.isSymmetric, h.apply_kernel f f.2, inner_zero_right]
  have e2 : ⟪g, (f : S)⟫ = 0 := by rw [real_inner_comm, hFG f.2 hgG]
  have e3 : ⟪B g, (f : S)⟫ = ‖g‖ ^ 2 := by
    rw [isSymmetric_linear x w, ← real_inner_self_eq_norm_sq]
  have e4 : ⟪B g, g⟫ = 0 := hFG hBg hgG
  have hform : ⟪Φ.model (x + t • w) (L f), L f⟫ = 2 * t * k * ‖g‖ ^ 2 + k ^ 2 * ⟪R g, g⟫ := by
    rw [hTv, hLf]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      e1, e2, e3, e4, real_inner_self_eq_norm_sq]
    ring
  have hk2 : |k| = t / C := by rw [hk, abs_neg, abs_div, abs_mul, hc, one_mul, abs_of_pos ht,
    abs_of_pos hC]
  have hck : c * k = -(t / C) := by
    have hcc : c * c = 1 := by rw [← abs_mul_abs_self c, hc, one_mul]
    rw [hk, show c * -(c * t / C) = -(c * c * t / C) by ring, hcc, one_mul]
  have hRg : |c * ⟪R g, g⟫| ≤ C * ‖g‖ ^ 2 := by
    rw [abs_mul, hc, one_mul]
    refine (abs_real_inner_le_norm _ _).trans ?_
    nlinarith [h.norm_le g, norm_nonneg g]
  have hval : c * ⟪Φ.model (x + t • w) (L f), L f⟫ ≤ -(t ^ 2 / C * ‖g‖ ^ 2) := by
    rw [hform]
    have e : k ^ 2 = t ^ 2 / C ^ 2 := by rw [← sq_abs, hk2, div_pow]
    calc c * (2 * t * k * ‖g‖ ^ 2 + k ^ 2 * ⟪R g, g⟫)
        = 2 * t * (c * k) * ‖g‖ ^ 2 + k ^ 2 * (c * ⟪R g, g⟫) := by ring
      _ ≤ 2 * t * (c * k) * ‖g‖ ^ 2 + k ^ 2 * (C * ‖g‖ ^ 2) := by
          nlinarith [(abs_le.mp hRg).2, sq_nonneg k]
      _ = _ := by rw [hck, e]; field_simp; ring
  have hnorm : ‖Φ.model (x + t • w) (L f)‖ ≤ 3 * t * ‖g‖ := by
    rw [hTv]
    refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
    simp only [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos ht, hk2]
    have h1 : t / C * ‖R g‖ ≤ t * ‖g‖ := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hC]
      nlinarith [h.norm_le g]
    have h2 : t * (t / C) * ‖B g‖ ≤ t * ‖g‖ := by
      rw [← mul_div_assoc, div_mul_eq_mul_div, div_le_iff₀ hC]
      calc t * t * ‖B g‖ ≤ t * t * (K * ‖g‖) :=
            mul_le_mul_of_nonneg_left (hK g) (mul_nonneg ht.le ht.le)
        _ ≤ t * ‖g‖ * C := by
          nlinarith [mul_le_mul_of_nonneg_left htK (mul_nonneg ht.le (norm_nonneg g))]
    linarith
  have hgpos : 0 < ‖g‖ ^ 2 := by positivity
  have h9 : ‖Φ.model (x + t • w) (L f)‖ ^ 2 ≤ 9 * t ^ 2 * ‖g‖ ^ 2 := by
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) hnorm 2]
  refine h9.trans_lt ?_
  have hm2 : (0 : ℝ) ≤ m / 2 := by linarith [h.small]
  refine lt_of_lt_of_le ?_ (neg_le_neg (mul_le_mul_of_nonneg_left hval hm2))
  have h18 : 9 < m / 2 / C := by rw [lt_div_iff₀ hC]; linarith [h.small]
  have e : -(m / 2 * -(t ^ 2 / C * ‖g‖ ^ 2)) = m / 2 / C * (t ^ 2 * ‖g‖ ^ 2) := by ring
  rw [e]
  nlinarith [mul_lt_mul_of_pos_right h18 (by positivity : (0 : ℝ) < t ^ 2 * ‖g‖ ^ 2)]

omit [FiniteDimensional ℝ F] [FiniteDimensional ℝ G] in
/-- The second space as a trial space near the end. -/
private theorem trialRight {t K c : ℝ} (ht : 0 ≤ t)
    (hK : ∀ v, ‖Φ.model.linear w v‖ ≤ K * ‖v‖) (hr : 0 < r)
    (hRg : ∀ g ∈ G, r * ‖g‖ ^ 2 ≤ c * ⟪R g, g⟫)
    (hrm : 2 * (t * K + C) ^ 2 < r * m) {g : S} (hg : g ∈ G) (hg0 : g ≠ 0) :
    ‖Φ.model (x + t • w) g‖ ^ 2 < m / 2 * (c * ⟪Φ.model (x + t • w) g, g⟫) := by
  have hBg : ⟪Φ.model.linear w g, g⟫ = 0 :=
    Submodule.isOrtho_iff_inner_eq.mp h.isOrtho _ (h.linear_mem_left g hg) _ hg
  rw [model_add_smul, LinearMap.add_apply, LinearMap.smul_apply,
    h.apply_eq g (Submodule.mem_sup_right hg), inner_add_left, real_inner_smul_left, hBg,
    mul_zero, add_zero]
  have h1 : ‖R g + t • Φ.model.linear w g‖ ≤ (t * K + C) * ‖g‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht]
    nlinarith [h.norm_le g, mul_le_mul_of_nonneg_left (hK g) ht]
  have hpos : 0 < ‖g‖ ^ 2 := by positivity
  calc _ ≤ (t * K + C) ^ 2 * ‖g‖ ^ 2 := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ < r * m / 2 * ‖g‖ ^ 2 := mul_lt_mul_of_pos_right (by linarith) hpos
    _ ≤ _ := by nlinarith [hRg g hg, h.small, h.pos]

/-- The flow from a point near the end to the end, by the counts in the window. -/
private theorem exists_flow_eq {b : ℝ} (hb : 0 < b) :
    ∃ t K, 0 < t ∧ 0 ≤ K ∧ t * K ≤ b ∧ t * K ≤ C ∧ (∀ v, ‖Φ.model.linear w v‖ ≤ K * ‖v‖) ∧ t ≤ 1 ∧
      Φ.flow (x + w) x =
        (eigenCount ((Φ.model x).toPMap ⊤) (Set.Icc 0 (m / 2)) : ℤ) -
          eigenCount ((Φ.model (x + t • w)).toPMap ⊤) (Set.Icc 0 (m / 2)) := by
  obtain ⟨K, hK⟩ := Φ.bounded x (x + (1 : ℝ) • w)
  have hK' : ∀ v, ‖Φ.model.linear w v‖ ≤ |K| * ‖v‖ := fun v => by
    have := hK v
    rw [model_add_smul, LinearMap.add_apply, add_sub_cancel_left, LinearMap.smul_apply,
      one_smul] at this
    exact this.trans (mul_le_mul_of_nonneg_right (le_abs_self K) (norm_nonneg v))
  set d := min b C with hd
  have hd0 : 0 < d := lt_min hb h.pos
  obtain ⟨t, ht0, ht1, htd⟩ : ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ t * |K| ≤ d := by
    refine ⟨min 1 (d / (|K| + 1)), lt_min one_pos (by positivity), min_le_left _ _, ?_⟩
    have h1 : min 1 (d / (|K| + 1)) * (|K| + 1) ≤ d := by
      rw [← le_div_iff₀ (by positivity)]
      exact min_le_right _ _
    nlinarith [lt_min one_pos (show (0 : ℝ) < d / (|K| + 1) by positivity)]
  refine ⟨t, |K|, ht0, abs_nonneg K, htd.trans (min_le_left _ _),
    htd.trans (min_le_right _ _), hK', ht1, ?_⟩
  have h1 : Φ.flow (x + w) (x + t • w) = 0 :=
    Φ.flow_eq_zero_of_injective fun s hs => (Submodule.eq_bot_iff _).mpr fun v hv => by
      have he : lineMap (x + w) (x + t • w) s = x + (1 - s + s * t) • w := by
        rw [lineMap_apply_module']
        module
      rw [he] at hv
      have hpos : 0 < 1 - s + s * t := by
        rcases hs.2.eq_or_lt with rfl | hlt
        · linarith
        · nlinarith [hs.1]
      exact h.eq_zero_of_model_eq_zero ⟨hpos, by nlinarith [hs.1]⟩
        (by simpa using mem_eigenspace_toPMap_iff.mp hv)
  rw [← Φ.flow_add_flow _ (x + t • w), h1, zero_add]
  have hseg : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      lineMap (x + t • w) x s = x + ((1 - s) * t) • w ∧ (1 - s) * t ∈ Set.Icc (0 : ℝ) 1 ∧
        (1 - s) * t * |K| ≤ C := fun s hs => by
    refine ⟨by rw [lineMap_apply_module']; module,
      ⟨by nlinarith [hs.2], by nlinarith [hs.1]⟩, ?_⟩
    have : (1 - s) * t * |K| ≤ 1 * (t * |K|) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right (by linarith [hs.1]) (mul_nonneg ht0.le (abs_nonneg K))
    linarith [htd.trans (min_le_right _ _)]
  have hgap : IsGapLevel (fun s => (Φ.model (lineMap (x + t • w) x s)).toPMap ⊤) 0 1 (m / 2) := by
    refine isGapLevel_of_regularOperator (T := fun s => Φ.model (lineMap (x + t • w) x s))
      (by linarith [h.small, h.pos]) (fun _ _ => Φ.regular _)
      (fun s _ _ hε => Φ.eventually_norm_lineMap_sub_le _ _ _ s hε) fun s hs => ?_
    obtain ⟨he, hI, hCb⟩ := hseg s hs
    rw [he]
    have hw := (h.window hI hK' hCb).1
    exact ⟨hw _ (abs_of_pos (by linarith [h.small, h.pos])),
      hw _ (by rw [abs_neg, abs_of_pos]; linarith [h.small, h.pos])⟩
  exact Φ.flow_eq_sub hgap

omit [FiniteDimensional ℝ F] [FiniteDimensional ℝ G] in
/-- The kernel is in the zero eigenspace at the end. -/
private theorem finrank_le_eigenCount_zero :
    finrank ℝ F ≤ eigenCount ((Φ.model x).toPMap ⊤) {0} := by
  have := (Φ.regular x).finiteDimensional_spectralSubspace 0 0
  rw [eigenCount, ← Set.Icc_self]
  refine Submodule.finrank_mono fun f hf => ?_
  rw [spectralSubspace_Icc_self, mem_eigenspace_toPMap_iff, zero_smul,
    h.apply_eq f (Submodule.mem_sup_left hf), h.apply_kernel f hf]

/-- **An end with positive correction.** The flow is the dimension of the kernel. -/
theorem flow_end_of_pos (hr : 0 < r) (hrm : 2 * C ^ 2 < r * m)
    (hRg : ∀ g ∈ G, r * ‖g‖ ^ 2 ≤ ⟪R g, g⟫) : Φ.flow (x + w) x = finrank ℝ F := by
  obtain ⟨d, hd, hd2⟩ : ∃ d, 0 < d ∧ 2 * (d + C) ^ 2 < r * m := by
    have : ∀ᶠ d in 𝓝[>] (0 : ℝ), 2 * (d + C) ^ 2 < r * m :=
      (((((continuous_id.add continuous_const).pow 2).const_mul 2).tendsto' (0 : ℝ) _
        (by simp)).mono_left nhdsWithin_le_nhds).eventually_lt_const hrm
    exact ((eventually_mem_nhdsWithin).and this).exists
  obtain ⟨t, K, ht, hK', htd, htC, hK, ht1, hflow⟩ := h.exists_flow_eq hd
  have hsq : 2 * (t * K + C) ^ 2 < r * m := by
    nlinarith [pow_le_pow_left₀ (by nlinarith [h.pos] : 0 ≤ t * K + C)
      (by linarith : t * K + C ≤ d + C) 2]
  have ha : (0 : ℝ) < m / 2 := by linarith [h.small, h.pos]
  have w0 : eigenCount ((Φ.model x).toPMap ⊤) (Set.Icc (-(m / 2)) (m / 2)) ≤
      2 * finrank ℝ F := by
    simpa using (h.window (t := 0) ⟨le_rfl, zero_le_one⟩ hK (by simpa using h.pos.le)).2
  have wt := (h.window ⟨ht.le, ht1⟩ hK htC).2
  have p0 : finrank ℝ G ≤ eigenCount ((Φ.model x).toPMap ⊤) (Set.Ioc 0 (m / 2)) :=
    (Φ.regular x).finrank_le_eigenCount_Ioc ha fun g hg hg0 => by
      simpa using h.trialRight (t := 0) (c := 1) le_rfl hK hr
        (fun g hg => by simpa using hRg g hg) (by simpa using hrm) hg hg0
  have pt : finrank ℝ G ≤
      eigenCount ((Φ.model (x + t • w)).toPMap ⊤) (Set.Ioc 0 (m / 2)) :=
    (Φ.regular _).finrank_le_eigenCount_Ioc ha fun g hg hg0 => by
      rw [← one_mul (inner ℝ _ g)]
      exact h.trialRight ht.le hK hr (fun g hg => by simpa using hRg g hg) hsq hg hg0
  obtain ⟨Y, hY, hYv⟩ := h.trial (c := 1) ht abs_one hK htC
  have nt : finrank ℝ F ≤
      eigenCount ((Φ.model (x + t • w)).toPMap ⊤) (Set.Ico (-(m / 2)) 0) :=
    hY ▸ (Φ.regular _).finrank_le_eigenCount_Ico ha fun v hv hv0 => by
      linarith [hYv v hv hv0, one_mul ⟪Φ.model (x + t • w) v, v⟫]
  have z0 := h.finrank_le_eigenCount_zero
  obtain ⟨s0, s0'⟩ := (Φ.regular x).eigenCount_Icc_eq_add_add ha.le
  obtain ⟨st, st'⟩ := (Φ.regular (x + t • w)).eigenCount_Icc_eq_add_add ha.le
  rw [h.finrank_eq] at p0 pt
  rw [hflow]
  omega

/-- **An end with negative correction.** The flow vanishes. -/
theorem flow_end_of_neg (hr : 0 < r) (hrm : 2 * C ^ 2 < r * m)
    (hRg : ∀ g ∈ G, ⟪R g, g⟫ ≤ -(r * ‖g‖ ^ 2)) : Φ.flow (x + w) x = 0 := by
  obtain ⟨d, hd, hd2⟩ : ∃ d, 0 < d ∧ 2 * (d + C) ^ 2 < r * m := by
    have : ∀ᶠ d in 𝓝[>] (0 : ℝ), 2 * (d + C) ^ 2 < r * m :=
      (((((continuous_id.add continuous_const).pow 2).const_mul 2).tendsto' (0 : ℝ) _
        (by simp)).mono_left nhdsWithin_le_nhds).eventually_lt_const hrm
    exact ((eventually_mem_nhdsWithin).and this).exists
  obtain ⟨t, K, ht, hK', htd, htC, hK, ht1, hflow⟩ := h.exists_flow_eq hd
  have hsq : 2 * (t * K + C) ^ 2 < r * m := by
    nlinarith [pow_le_pow_left₀ (by nlinarith [h.pos] : 0 ≤ t * K + C)
      (by linarith : t * K + C ≤ d + C) 2]
  have ha : (0 : ℝ) < m / 2 := by linarith [h.small, h.pos]
  have hRg' : ∀ g ∈ G, r * ‖g‖ ^ 2 ≤ -1 * ⟪R g, g⟫ := fun g hg => by linarith [hRg g hg]
  have w0 : eigenCount ((Φ.model x).toPMap ⊤) (Set.Icc (-(m / 2)) (m / 2)) ≤
      2 * finrank ℝ F := by
    simpa using (h.window (t := 0) ⟨le_rfl, zero_le_one⟩ hK (by simpa using h.pos.le)).2
  have wt := (h.window ⟨ht.le, ht1⟩ hK htC).2
  have n0 : finrank ℝ G ≤ eigenCount ((Φ.model x).toPMap ⊤) (Set.Ico (-(m / 2)) 0) :=
    (Φ.regular x).finrank_le_eigenCount_Ico ha fun g hg hg0 => by
      have := h.trialRight (t := 0) (c := -1) le_rfl hK hr hRg' (by simpa using hrm)
        hg hg0
      rw [zero_smul, add_zero] at this
      linarith
  have nt : finrank ℝ G ≤
      eigenCount ((Φ.model (x + t • w)).toPMap ⊤) (Set.Ico (-(m / 2)) 0) :=
    (Φ.regular _).finrank_le_eigenCount_Ico ha fun g hg hg0 => by
      have := h.trialRight (t := t) (c := -1) ht.le hK hr hRg' hsq hg hg0
      linarith
  obtain ⟨Y, hY, hYv⟩ := h.trial (c := -1) ht (by simp) hK htC
  have pt : finrank ℝ F ≤
      eigenCount ((Φ.model (x + t • w)).toPMap ⊤) (Set.Ioc 0 (m / 2)) :=
    hY ▸ (Φ.regular _).finrank_le_eigenCount_Ioc ha fun v hv hv0 => by
      linarith [hYv v hv hv0]
  have z0 := h.finrank_le_eigenCount_zero
  obtain ⟨s0, s0'⟩ := (Φ.regular x).eigenCount_Icc_eq_add_add ha.le
  obtain ⟨st, st'⟩ := (Φ.regular (x + t • w)).eigenCount_Icc_eq_add_add ha.le
  rw [h.finrank_eq] at n0 nt
  rw [hflow]
  omega

end IsEndCrossing

end AffineFamily

end SpectralFlow

end
