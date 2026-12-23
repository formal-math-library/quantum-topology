import Canon.Lemmas.Hyperbolic.IsometryClassification
import Canon.Lemmas.Links5.Proofs.ConeDeformation.CuspChart

/-!
# A cusp of a structure has a chart

At a cusp of a hyperbolic structure the developing map is injective on a neighbourhood of the end
and sends it onto a horoball. The holonomy of the group of the end keeps this horoball and acts on
it freely and discretely, so it consists of translations: a rotation would fix a point, and the
square of a glide reflection is a translation along its axis, as is the square of every element that
commutes with it. The inverse of the developing map is a chart.

## Main results

* `exists_eq_of_image_setOf_one_lt`: the isometries that keep a horoball.
* `exists_isCuspChart_of_isCuspEnd`: a cusp of a structure has a chart, all of whose deep parts are
  neighbourhoods of the cusp.
-/

noncomputable section

open Hyperbolic Set Topology Filter
open scoped MatrixGroups ComplexConjugate

namespace Links5.ConeDeformation

/-- An isometry that keeps the horoball of height one about the point at infinity is an isometry of
the boundary plane at every height. -/
theorem exists_eq_of_image_setOf_one_lt {f : UpperHalfSpace ≃ᵢ UpperHalfSpace}
    (hf : f '' {p | 1 < p.t} = {p | 1 < p.t}) : ∃ α β : ℂ, ‖α‖ = 1 ∧
      ((∀ p, f p = UpperHalfSpace.mk (α * p.z + β) p.t p.t_pos) ∨
        ∀ p, f p = UpperHalfSpace.mk (α * conj p.z + β) p.t p.t_pos) := by
  -- a matrix with the same property
  have key : ∀ A : SL(2, ℂ), (fun p : UpperHalfSpace => A • p) '' {p | 1 < p.t} = {p | 1 < p.t} →
      ∃ α β : ℂ, ‖α‖ = 1 ∧
        ∀ p : UpperHalfSpace, A • p = UpperHalfSpace.mk (α * p.z + β) p.t p.t_pos := by
    intro A hA
    have h0 : A 1 0 = 0 := lower_left_eq_zero_of_forall_one_lt_smul_t A fun p hp =>
      hA.subset (mem_image_of_mem _ hp)
    have hpos : 0 < Complex.normSq (A 0 0) := by
      refine Complex.normSq_pos.2 fun h => ?_
      have := diag_mul_eq_one_of_lower_left_eq_zero A h0
      rw [h, zero_mul] at this
      exact zero_ne_one this
    have hν : Complex.normSq (A 0 0) = 1 := by
      refine le_antisymm (not_lt.1 fun hlt => ?_) (not_lt.1 fun hlt => ?_)
      · obtain ⟨p, hp, hpq⟩ := hA.superset (show UpperHalfSpace.mk 0
          ((1 + Complex.normSq (A 0 0)) / 2) (by positivity) ∈ {p : UpperHalfSpace | 1 < p.t} by
            show 1 < (1 + Complex.normSq (A 0 0)) / 2
            linarith)
        have h1 := congrArg UpperHalfSpace.t hpq
        beta_reduce at h1
        rw [smul_t_of_lower_left_eq_zero A h0, UpperHalfSpace.mk_t] at h1
        have hp' : 1 < p.t := hp
        nlinarith
      · have h1 : 1 < (A • UpperHalfSpace.mk 0 (Complex.normSq (A 0 0))⁻¹ (inv_pos.2 hpos)).t :=
          hA.subset (mem_image_of_mem _ (show 1 < (Complex.normSq (A 0 0))⁻¹ from
            (one_lt_inv₀ hpos).2 hlt))
        rw [smul_t_of_lower_left_eq_zero A h0, UpperHalfSpace.mk_t, mul_inv_cancel₀ hpos.ne'] at h1
        exact lt_irrefl _ h1
    refine ⟨A 0 0 ^ 2, A 0 0 * A 0 1, ?_, fun p => UpperHalfSpace.ext ?_ ?_⟩
    · rw [norm_pow, ← Complex.normSq_eq_norm_sq, hν]
    · rw [smul_z_of_lower_left_eq_zero A h0, UpperHalfSpace.mk_z]
    · rw [smul_t_of_lower_left_eq_zero A h0, hν, one_mul, UpperHalfSpace.mk_t]
  obtain ⟨A, rfl | rfl⟩ := exists_moebius_eq_or_eq_mul_reflection f
  · obtain ⟨α, β, hα, hA⟩ := key A hf
    exact ⟨α, β, hα, Or.inl hA⟩
  · have hr : reflection '' {p | 1 < p.t} = {p | 1 < p.t} := by
      refine Subset.antisymm ?_ fun p hp => ⟨reflection p, hp, ?_⟩
      · rintro _ ⟨p, hp, rfl⟩
        exact hp
      · exact congrArg (fun f : UpperHalfSpace ≃ᵢ UpperHalfSpace => f p) reflection_mul_reflection
    obtain ⟨α, β, hα, hA⟩ := key A (by
      conv_lhs => rw [← hr, image_image]
      exact hf)
    exact ⟨α, β, hα, Or.inr fun p => hA (reflection p)⟩

/-- Two complex numbers are the values of a real linear map at the unit vectors. -/
theorem exists_linearMap_apply_eq (u v : ℂ) :
    ∃ L : ℝ × ℝ →ₗ[ℝ] ℂ, ∀ x y : ℝ, L (x, y) = x * u + y * v :=
  ⟨(LinearMap.toSpanSingleton ℝ ℂ u).coprod (LinearMap.toSpanSingleton ℝ ℂ v), by simp⟩

/-- Two complex numbers that are linearly independent over `ℝ` have no small combinations. -/
theorem exists_pos_forall_norm_lt {a b : ℂ} (hab : LinearIndependent ℝ ![a, b]) :
    ∃ e > 0, ∀ i j : ℤ, ‖(i * a + j * b : ℂ)‖ < e → i = 0 ∧ j = 0 := by
  obtain ⟨A, hA'⟩ := exists_linearMap_apply_eq a b
  have hA : Function.Injective A := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨x, y⟩ hxy
    have h := LinearIndependent.pair_iff.1 hab x y (by simpa [hA'] using hxy)
    exact Prod.ext h.1 h.2
  obtain ⟨K, hK, hAK⟩ := A.exists_antilipschitzWith (LinearMap.ker_eq_bot.2 hA)
  have hK' : 0 < (K : ℝ) := NNReal.coe_pos.2 hK
  refine ⟨(K : ℝ)⁻¹, inv_pos.2 hK', fun i j hij => ?_⟩
  have h1 := hAK.le_mul_norm_sub ((i : ℝ), (j : ℝ)) 0
  rw [map_zero, add_zero, add_zero, norm_neg, norm_neg] at h1
  have h2 : A ((i : ℝ), (j : ℝ)) = i * a + j * b := by simp [hA']
  rw [h2] at h1
  have h3 : ‖((i : ℝ), (j : ℝ))‖ < 1 := h1.trans_lt (by rwa [← lt_inv_mul_iff₀ hK', mul_one])
  rw [Prod.norm_def, max_lt_iff, Real.norm_eq_abs, Real.norm_eq_abs] at h3
  obtain ⟨h4, h5⟩ : |(i : ℝ)| < 1 ∧ |(j : ℝ)| < 1 := h3
  exact ⟨Int.abs_lt_one_iff.1 (by exact_mod_cast h4), Int.abs_lt_one_iff.1 (by exact_mod_cast h5)⟩

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X}
  {P : DevelopingPair S.homeomorph} {m l : S.Γ} {g₀ : SL(2, ℂ)} {a b : ℂ}

/-- **The holonomy of a cusp is discrete**: an element of the group of the cusp whose holonomy is a
small translation in the frame `g` is trivial. -/
theorem exists_pos_forall_hol (hc : IsCuspFrame S m l g₀ a b) {T : ℝ}
    (hinj : InjOn P.dev {p | T < height g₀ p}) (g : SL(2, ℂ)) :
    ∃ δ > 0, ∀ (i j : ℤ) (z : ℂ), ‖z‖ < δ →
      (∀ p, P.hol (m ^ i * l ^ j) (g • p) = g • UpperHalfSpace.shift z p) → i = 0 ∧ j = 0 := by
  obtain ⟨e, he, hab⟩ := exists_pos_forall_norm_lt hc.linearIndependent
  obtain ⟨y, hy⟩ := nonempty_setOf_lt_t T
  have hz : Continuous fun p : UpperHalfSpace => (g₀⁻¹ • p).z :=
    (continuous_fst.comp UpperHalfSpace.continuous_coords).comp (moebius g₀⁻¹).continuous
  set U : Set UpperHalfSpace := {p | T < height g₀ p} ∩ {p | ‖(g₀⁻¹ • p).z - y.z‖ < e} with hU
  have hUo : IsOpen U := (isOpen_lt continuous_const (continuous_height g₀)).inter
    (isOpen_lt (hz.sub continuous_const).norm continuous_const)
  have hyU : g₀ • y ∈ U := by
    refine ⟨?_, ?_⟩
    · show T < height g₀ _
      rwa [height_smul]
    · show ‖(g₀⁻¹ • g₀ • y).z - y.z‖ < e
      rwa [inv_smul_smul, sub_self, norm_zero]
  have hcont : Continuous fun z : ℂ => g • UpperHalfSpace.shift z (g⁻¹ • P.dev (g₀ • y)) := by
    refine (moebius g).continuous.comp ?_
    rw [UpperHalfSpace.isOpenEmbedding_coords.isInducing.continuous_iff]
    exact (continuous_const.add continuous_id).prodMk continuous_const
  have hmem : ∀ᶠ z : ℂ in 𝓝 0, g • UpperHalfSpace.shift z (g⁻¹ • P.dev (g₀ • y)) ∈ P.dev '' U := by
    refine hcont.continuousAt.eventually_mem
      (((isLocalHomeomorph_dev P).isOpenMap _ hUo).mem_nhds ⟨_, hyU, ?_⟩)
    rw [show UpperHalfSpace.shift 0 (g⁻¹ • P.dev (g₀ • y)) = g⁻¹ • P.dev (g₀ • y) from
      UpperHalfSpace.ext (add_zero _) rfl, smul_inv_smul]
  obtain ⟨δ, hδ, hδU⟩ := Metric.eventually_nhds_iff.1 hmem
  refine ⟨δ, hδ, fun i j z hzδ hhol => ?_⟩
  obtain ⟨p, hp, hpz⟩ := hδU (by rwa [dist_zero_right] : dist z 0 < δ)
  have h1 : P.dev (((m ^ i * l ^ j : S.Γ) : UpperHalfSpace ≃ᵢ UpperHalfSpace) (g₀ • y)) =
      P.dev p := by
    rw [hpz, ← hhol, smul_inv_smul]
    exact P.dev_apply _ _
  have h2 := hinj (show T < height g₀ _ by rw [hc.height_apply, height_smul]; exact hy) hp.1 h1
  have h3 := hp.2
  rw [← h2, hc.zpow_mul_zpow_apply] at h3
  refine hab i j ?_
  have h4 : ‖(g₀⁻¹ • g₀ • UpperHalfSpace.shift (i * a + j * b) y).z - y.z‖ < e := h3
  rw [inv_smul_smul] at h4
  simpa [UpperHalfSpace.shift] using h4

/-- Discrete translations of the group of a cusp are linearly independent. -/
theorem linearIndependent_of_hol (hc : IsCuspFrame S m l g₀ a b) {T : ℝ}
    (hinj : InjOn P.dev {p | T < height g₀ p}) {g : SL(2, ℂ)} {k : ℤ} (hk : k ≠ 0) {u v : ℂ}
    (hu : ∀ p, P.hol (m ^ k) (g • p) = g • UpperHalfSpace.shift u p)
    (hv : ∀ p, P.hol (l ^ k) (g • p) = g • UpperHalfSpace.shift v p) :
    LinearIndependent ℝ ![u, v] := by
  obtain ⟨δ, hδ, hδh⟩ := exists_pos_forall_hol hc hinj g
  rw [LinearIndependent.pair_iff]
  intro x y hxy
  by_contra hne
  obtain ⟨L, hL⟩ := exists_linearMap_apply_eq u v
  obtain ⟨w, hw, hwδ⟩ := exists_ne_zero_norm_lt_of_map_eq_zero L (v := (x, y))
    (fun h => hne (Prod.ext_iff.1 h)) (by simpa [hL, Complex.real_smul] using hxy) hδ
  have h1 := hδh (k * w.1) (k * w.2) (L ((w.1 : ℝ), (w.2 : ℝ))) hwδ fun p => by
    rw [zpow_mul, zpow_mul, map_mul, map_zpow, map_zpow, hL]
    simpa using zpow_mul_zpow_apply_smul hu hv w.1 w.2 p
  simp only [mul_eq_zero, hk, false_or] at h1
  exact hw (Prod.ext h1.1 h1.2)

/-- An element that commutes with the group of a cusp does not act as a glide reflection: the
squares of the generators would be translations along its axis. -/
theorem false_of_hol_eq_conj (hc : IsCuspFrame S m l g₀ a b) {T : ℝ}
    (hinj : InjOn P.dev {p | T < height g₀ p}) {g : SL(2, ℂ)} {γ : S.Γ} (hγm : Commute γ m)
    (hγl : Commute γ l) {α β u v : ℂ} (hα : ‖α‖ = 1)
    (hγ : ∀ p, P.hol γ (g • p) = g • UpperHalfSpace.mk (α * conj p.z + β) p.t p.t_pos)
    (hu : ∀ p, P.hol (m ^ (2 : ℤ)) (g • p) = g • UpperHalfSpace.shift u p)
    (hv : ∀ p, P.hol (l ^ (2 : ℤ)) (g • p) = g • UpperHalfSpace.shift v p) : False := by
  have key : ∀ (δ : S.Γ) (w : ℂ), Commute γ δ →
      (∀ p, P.hol δ (g • p) = g • UpperHalfSpace.shift w p) → α * conj w = w := by
    intro δ w hδ hw
    have h1 : P.hol γ (P.hol δ (g • UpperHalfSpace.mk 0 1 one_pos)) =
        P.hol δ (P.hol γ (g • UpperHalfSpace.mk 0 1 one_pos)) := by
      rw [← IsometryEquiv.mul_apply, ← IsometryEquiv.mul_apply, ← map_mul, ← map_mul, hδ.eq]
    rw [hw, hγ, hγ, hw] at h1
    have h2 := congrArg UpperHalfSpace.z (smul_left_cancel g h1)
    simpa [UpperHalfSpace.shift, add_comm] using h2
  have h1 := key _ u (hγm.zpow_right 2) hu
  have h2 := key _ v (hγl.zpow_right 2) hv
  have hli := linearIndependent_of_hol hc hinj two_ne_zero hu hv
  have hv0 : v ≠ 0 := hli.ne_zero 1
  have hα0 : α ≠ 0 := norm_ne_zero_iff.1 (by rw [hα]; exact one_ne_zero)
  obtain ⟨r, hr⟩ : ∃ r : ℝ, (r : ℂ) = u / v := Complex.conj_eq_iff_real.1 (by
    rw [map_div₀]
    have hcv : conj v ≠ 0 := by simpa using hv0
    rw [div_eq_div_iff hcv hv0]
    apply mul_left_cancel₀ hα0
    calc α * (conj u * v) = α * conj u * v := by ring
      _ = u * v := by rw [h1]
      _ = u * (α * conj v) := by rw [h2]
      _ = α * (u * conj v) := by ring) |>.imp fun r hr => hr.symm
  have h3 := LinearIndependent.pair_iff.1 hli 1 (-r) (by
    rw [Complex.real_smul, Complex.real_smul]
    push_cast
    rw [hr]
    field_simp
    ring)
  exact one_ne_zero h3.1

/-- **The holonomy of a cusp of a structure consists of translations.** -/
theorem exists_hol_eq_shift (hc : IsCuspFrame S m l g₀ a b) {T : ℝ}
    (hinj : InjOn P.dev {p | T < height g₀ p}) {g : SL(2, ℂ)}
    (hhol : ∀ i j : ℤ, P.hol (m ^ i * l ^ j) '' horoball g = horoball g)
    (hfree : ∀ i j : ℤ, ∀ p ∈ horoball g, P.hol (m ^ i * l ^ j) p = p → i = 0 ∧ j = 0) :
    ∃ u v : ℂ, LinearIndependent ℝ ![u, v] ∧
      (∀ p, P.hol m (g • p) = g • UpperHalfSpace.shift u p) ∧
      ∀ p, P.hol l (g • p) = g • UpperHalfSpace.shift v p := by
  -- an element is a translation or a glide reflection
  have key : ∀ i j : ℤ, ¬ (i = 0 ∧ j = 0) →
      (∃ w, ∀ p, P.hol (m ^ i * l ^ j) (g • p) = g • UpperHalfSpace.shift w p) ∨
      ∃ α β : ℂ, ‖α‖ = 1 ∧ ∀ p, P.hol (m ^ i * l ^ j) (g • p) =
        g • UpperHalfSpace.mk (α * conj p.z + β) p.t p.t_pos := by
    intro i j hij
    have hf : ((moebius g)⁻¹ * P.hol (m ^ i * l ^ j) * moebius g) '' {p | 1 < p.t} =
        {p | 1 < p.t} := by
      have h1 : moebius g '' {p | 1 < p.t} = horoball g := rfl
      rw [IsometryEquiv.coe_mul, IsometryEquiv.coe_mul, image_comp, image_comp, h1, hhol, ← h1,
        ← image_comp, ← IsometryEquiv.coe_mul, inv_mul_cancel]
      exact image_id _
    have hconv : ∀ p q, ((moebius g)⁻¹ * P.hol (m ^ i * l ^ j) * moebius g) p = q →
        P.hol (m ^ i * l ^ j) (g • p) = g • q := by
      rintro p _ rfl
      exact ((moebius g).apply_symm_apply _).symm
    obtain ⟨α, β, hα, h | h⟩ := exists_eq_of_image_setOf_one_lt hf
    · left
      by_cases hα1 : α = 1
      · refine ⟨β, fun p => hconv p _ ((h p).trans (UpperHalfSpace.ext ?_ rfl))⟩
        simp [hα1, UpperHalfSpace.shift]
      refine absurd (hfree i j (g • UpperHalfSpace.mk (β / (1 - α)) 2 two_pos)
        ⟨_, show (1 : ℝ) < 2 from one_lt_two, rfl⟩
          (hconv _ _ ((h _).trans (UpperHalfSpace.ext ?_ rfl)))) hij
      have h1 : 1 - α ≠ 0 := sub_ne_zero.2 (Ne.symm hα1)
      rw [UpperHalfSpace.mk_z, UpperHalfSpace.mk_z]
      field_simp
      ring
    · exact Or.inr ⟨α, β, hα, fun p => hconv p _ (h p)⟩
  -- its square is a translation
  have hsq : ∀ δ : S.Γ, ((∃ w, ∀ p, P.hol δ (g • p) = g • UpperHalfSpace.shift w p) ∨
      ∃ α β : ℂ, ‖α‖ = 1 ∧ ∀ p, P.hol δ (g • p) =
        g • UpperHalfSpace.mk (α * conj p.z + β) p.t p.t_pos) →
      ∃ w, ∀ p, P.hol (δ ^ (2 : ℤ)) (g • p) = g • UpperHalfSpace.shift w p := by
    rintro δ (⟨w, hw⟩ | ⟨α, β, hα, h⟩)
    · refine ⟨w + w, fun p => ?_⟩
      rw [zpow_two, map_mul, IsometryEquiv.mul_apply, hw, hw]
      exact congrArg _ (UpperHalfSpace.ext (add_assoc _ _ _) rfl)
    · refine ⟨α * conj β + β, fun p => ?_⟩
      rw [zpow_two, map_mul, IsometryEquiv.mul_apply, h, h]
      refine congrArg _ (UpperHalfSpace.ext ?_ rfl)
      have h1 : α * conj α = 1 := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hα]
        norm_num
      show α * conj (α * conj p.z + β) + β = p.z + (α * conj β + β)
      rw [map_add, map_mul, Complex.conj_conj]
      linear_combination p.z * h1
  have hm := key 1 0 (by simp)
  have hl := key 0 1 (by simp)
  simp only [zpow_one, zpow_zero, mul_one, one_mul] at hm hl
  obtain ⟨σ, hσ⟩ := hsq m hm
  obtain ⟨τ, hτ⟩ := hsq l hl
  have hcomm := hc.commute
  obtain ⟨u, hu⟩ := hm.resolve_right fun ⟨α, β, hα, h⟩ =>
    false_of_hol_eq_conj hc hinj (Commute.refl m) hcomm hα h hσ hτ
  obtain ⟨v, hv⟩ := hl.resolve_right fun ⟨α, β, hα, h⟩ =>
    false_of_hol_eq_conj hc hinj hcomm.symm (Commute.refl l) hα h hσ hτ
  exact ⟨u, v, linearIndependent_of_hol hc hinj one_ne_zero (by simpa using hu) (by simpa using hv),
    hu, hv⟩

/-- **A cusp of a structure has a chart**, which lies in a horoball of the cusp and all of whose
deep parts are neighbourhoods of the cusp. -/
theorem exists_isCuspChart_of_isCuspEnd (hc : IsCuspFrame S m l g₀ a b) (h : P.IsCuspEnd m l) :
    ∃ (g : SL(2, ℂ)) (u v : ℂ) (d : ℝ) (ψ : UpperHalfSpace → UpperHalfSpace),
      IsCuspChart P m l g u v d ψ ∧ LinearIndependent ℝ ![u, v] ∧
      ψ '' {p | d < p.t} ⊆ {p | 1 < height g₀ p} ∧
      ∀ t ≥ d, ∃ T, {p | T < height g₀ p} ⊆ ψ '' {p | t < p.t} := by
  obtain ⟨g₁, g₂, g, N, h1, h2, h3, h4, hinj, himg⟩ := h
  obtain ⟨c, hc0, T₀, -, hTN, hNc⟩ := hc.exists_subset_subset h1 h2 h3
  set T := max T₀ 1 with hT
  have hT0 : 0 < T := by positivity
  have hHN : {p | T < height g₀ p} ⊆ N := (setOf_lt_height_subset g₀ (le_max_left _ _)).trans hTN
  have hinjH := hinj.mono hHN
  have hdγ : ∀ (γ : S.Γ) p, P.dev ((γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) p) = P.hol γ (P.dev p) :=
    fun γ p => P.dev_apply γ p
  have hNN := image_zpow_mul_zpow h3 h4
  -- the holonomy
  obtain ⟨u, v, huv, hu, hv⟩ := exists_hol_eq_shift hc hinjH (g := g) (fun i j => by
    rw [← himg, ← image_comp]
    conv_rhs => rw [← hNN i j, ← image_comp]
    exact image_congr fun p _ => (hdγ _ p).symm) (fun i j p hp hfix => by
    rw [← himg] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    rw [← hdγ] at hfix
    exact hc.eq_zero_of_apply_eq (hinj ((hNN i j).subset (mem_image_of_mem _ hq)) hq hfix))
  have hinv := height_dev_zpow_mul_zpow hu hv
  have hsc : Continuous fun p => height g (P.dev p) := (continuous_height g).comp P.continuous_dev
  -- the chart
  obtain ⟨C, hC⟩ := hc.exists_bound (f := fun p => height g (P.dev p)) (d := T) hc0 hsc.continuousOn
    hinv
  have hex : ∀ q : UpperHalfSpace, max C 1 < q.t → ∃ p, T < height g₀ p ∧ P.dev p = g • q := by
    intro q hq
    obtain ⟨p, hp, hpq⟩ : g • q ∈ P.dev '' N := by
      rw [himg]
      exact ⟨q, (le_max_right _ _).trans_lt hq, rfl⟩
    refine ⟨p, not_le.1 fun hle => ?_, hpq⟩
    have h5 := hC p ⟨(hNc hp).le, hle⟩
    beta_reduce at h5
    rw [hpq, height_smul] at h5
    exact ((le_max_left _ _).trans_lt hq).not_ge h5
  choose! ψ hψT hψd using hex
  have hHo : IsOpen {p | T < height g₀ p} := isOpen_lt continuous_const (continuous_height g₀)
  have hemb : IsOpenEmbedding ({p | T < height g₀ p}.domRestrict P.dev) :=
    ((isLocalHomeomorph_dev P).comp
      hHo.isOpenEmbedding_subtypeVal.isLocalHomeomorph).isOpenEmbedding_of_injective
      (injOn_iff_injective.1 hinjH)
  have hheight : ∀ (i j : ℤ) p,
      height g₀ (((m ^ i * l ^ j : S.Γ) : UpperHalfSpace ≃ᵢ UpperHalfSpace) p) =
    height g₀ p := hc.height_apply
  have hchart : IsCuspChart P m l g u v (max C 1) ψ := by
    refine ⟨by positivity, ?_, hψd, fun p hp => ?_, fun p hp => ?_⟩
    · rw [continuousOn_iff_continuous_domRestrict]
      have h5 : Continuous fun q : {p : UpperHalfSpace | max C 1 < p.t} =>
          (⟨ψ q, hψT q q.2⟩ : {p | T < height g₀ p}) := by
        rw [hemb.isInducing.continuous_iff]
        have h6 : {p | T < height g₀ p}.domRestrict P.dev ∘
            (fun q : {p : UpperHalfSpace | max C 1 < p.t} =>
              (⟨ψ q, hψT q q.2⟩ : {p | T < height g₀ p})) = fun q => moebius g q.1 :=
          funext fun q => hψd q.1 q.2
        rw [h6]
        exact (moebius g).continuous.comp continuous_subtype_val
      exact continuous_subtype_val.comp h5
    · have hp' : max C 1 < (UpperHalfSpace.shift u p).t := hp
      refine hinjH (hψT _ hp') ?_ ?_
      · show T < _
        have := hheight 1 0 (ψ p)
        simp only [zpow_one, zpow_zero, mul_one] at this
        rw [this]
        exact hψT p hp
      · rw [hψd _ hp', hdγ, hψd p hp, hu]
    · have hp' : max C 1 < (UpperHalfSpace.shift v p).t := hp
      refine hinjH (hψT _ hp') ?_ ?_
      · show T < _
        have := hheight 0 1 (ψ p)
        simp only [zpow_one, zpow_zero, one_mul] at this
        rw [this]
        exact hψT p hp
      · rw [hψd _ hp', hdγ, hψd p hp, hv]
  refine ⟨g, u, v, max C 1, ψ, hchart, huv, ?_, fun t ht => ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact (le_max_right _ _).trans_lt (hψT p hp)
  -- the level at height `t + 1` lies at bounded heights over the cusp
  have ht0 : 0 < t + 1 := by linarith [le_max_right C 1]
  have htd : max C 1 < t + 1 := by linarith
  have hcont : Continuous fun z : ℂ => height g₀ (ψ (UpperHalfSpace.mk z (t + 1) ht0)) := by
    refine (continuous_height g₀).comp (hchart.continuousOn.comp_continuous ?_ fun z => htd)
    rw [UpperHalfSpace.isOpenEmbedding_coords.isInducing.continuous_iff]
    exact continuous_id.prodMk continuous_const
  obtain ⟨D, hD⟩ := (isCompact_closedBall (0 : ℂ) (‖u‖ + ‖v‖)).bddAbove_image hcont.continuousOn
  have hbound : ∀ p : UpperHalfSpace, p.t = t + 1 → height g₀ (ψ p) ≤ D := by
    intro p hp
    obtain ⟨i, j, hij⟩ := exists_int_norm_sub_le huv p.z
    set q := UpperHalfSpace.mk (p.z - (i * u + j * v)) (t + 1) ht0 with hq
    have h5 : ψ p = ((m ^ i * l ^ j : S.Γ) : UpperHalfSpace ≃ᵢ UpperHalfSpace) (ψ q) := by
      refine hinjH (hψT p (hp ▸ htd)) (by rw [mem_ofPred_eq, hheight]; exact hψT q htd) ?_
      rw [hdγ, hψd q htd, hψd p (hp ▸ htd), map_mul, map_zpow, map_zpow,
        Hyperbolic.zpow_mul_zpow_apply_smul hu hv]
      exact congrArg _ (UpperHalfSpace.ext (sub_add_cancel _ _).symm hp)
    rw [h5, hheight]
    exact hD ⟨_, by rwa [mem_closedBall_zero_iff], rfl⟩
  have hsec : ∀ p, T < height g₀ p → max C 1 < height g (P.dev p) → ψ (g⁻¹ • P.dev p) = p :=
    fun p hp hpd => hinjH (hψT _ hpd) hp (by rw [hψd _ hpd, smul_inv_smul])
  have hne : ∀ p ∈ {p | max T D < height g₀ p}, height g (P.dev p) ≠ t + 1 := by
    intro p hp hpt
    have h5 := hbound (g⁻¹ • P.dev p) hpt
    rw [hsec p ((le_max_left _ _).trans_lt hp) (hpt ▸ htd)] at h5
    exact ((le_max_right _ _).trans_lt hp).not_ge h5
  have hpre := isPreconnected_setOf_lt_height g₀ (T := max T D) (hT0.le.trans (le_max_left _ _))
  by_cases hfar : ∃ p ∈ {p | max T D < height g₀ p}, t + 1 < height g (P.dev p)
  · obtain ⟨p₁, hp₁, hlt⟩ := hfar
    refine ⟨max T D, fun p hp => ?_⟩
    have hpt : t + 1 < height g (P.dev p) := by
      by_contra hge
      obtain ⟨q, hq, hqs⟩ := hpre.intermediate_value hp hp₁ hsc.continuousOn ⟨not_lt.1 hge, hlt.le⟩
      exact hne q hq hqs
    exact ⟨g⁻¹ • P.dev p, by
      show t < height g (P.dev p)
      linarith, hsec p ((le_max_left _ _).trans_lt hp) (htd.trans hpt)⟩
  push Not at hfar
  exfalso
  obtain ⟨E, hE⟩ := hc.exists_bound (f := fun p => height g (P.dev p)) (d := max T D) hT0
    hsc.continuousOn hinv
  have hq : max C 1 < max (t + 1) E + 1 := by linarith [le_max_left (t + 1) E]
  set q := UpperHalfSpace.mk 0 (max (t + 1) E + 1) (by positivity) with hqdef
  have hqt : height g (P.dev (ψ q)) = max (t + 1) E + 1 := by
    rw [hψd q hq, height_smul]
    rfl
  have h5 : height g₀ (ψ q) ≤ max T D := by
    by_contra hgt
    have h6 := hfar _ (not_le.1 hgt)
    rw [hqt] at h6
    linarith [le_max_left (t + 1) E]
  have h6 := hE (ψ q) ⟨(hψT q hq).le, h5⟩
  beta_reduce at h6
  rw [hqt] at h6
  linarith [le_max_right (t + 1) E]

end Links5.ConeDeformation

end
