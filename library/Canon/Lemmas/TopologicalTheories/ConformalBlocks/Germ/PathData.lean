/-
Data of lifts of the sewing parameter along a path with fixed points, with uniform bounds.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Germ.PathFields

/-!
# Data of lifts along a path

Near a time of a smooth path with fixed points, two of them singled out as branches, there are
discs of one radius, a field without zero or pole at the branches, the fields with one pole made
from it and motions of the path without pole or constant at the branches, all with bounds which
do not depend on the time.

## Main results

* `FarTopology.ConformalBlocks.PointedCurve.eventually_exists_exactParts`: the functions with
  one exact pole or jet.
* `FarTopology.ConformalBlocks.eventually_exists_fieldKernels`: the data.
-/

noncomputable section

open BordismB CFT Metric Set Filter
open scoped Manifold ContDiff Topology

namespace FarTopology.ConformalBlocks

variable {S : MarkedSurface} {m : ℕ} {p q : S.points}

namespace PointedCurve

/-- **Exact parts near a time**: the functions which up to degree `1` are one monomial of degree
at most `1` at one branch and zero at the other, with bounds uniform in time. -/
theorem eventually_exists_exactParts {c : ℝ → PointedCurve S m} (hc : IsSmoothPath c)
    (hpt : ∀ s, (c s).point = (c 0).point) (hpq : p ≠ q)
    (hp : ∀ s x, ∃ k, (c s).point (Sum.inr k) ∈ connectedComponent (α := S.surface.carrier) x)
    (s₀ : ℝ) {ρ : ℝ} {K : Set S.surface.carrier} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hK : IsCompact K)
    (hKp : ∀ i, (c s₀).point i ∉ K)
    (hev : ∀ᶠ s in 𝓝 s₀,
      IsDiscRadius (c s).insertion ρ ∧ discExterior (c s).insertion ρ ⊆ K) :
    ∃ (n : ℕ) (M R : ℝ), 0 ≤ M ∧ 1 ≤ R ∧ ∀ᶠ s in 𝓝 s₀,
      ∃ g F : Bool → ℕ → markedFunctions (c s).insertion,
        (∀ b (k : ℕ), 1 ≤ k → HasExactPart (c s) p q (-(k : ℤ)) b n ρ (M * R ^ k) (g b k)) ∧
        ∀ b (d : ℕ), d ≤ 1 → HasExactPart (c s) p q (d : ℤ) b n ρ M (F b d) := by
  classical
  obtain ⟨n₁, B, hB, hjev⟩ := eventually_exists_jetFunctions hc hpq (hp 0) hpt s₀ hK hKp
  choose n₂ M₂ R₂ hM₂ hR₂ hgev using fun b : Bool =>
    eventually_exists_polarFunctions hc hpt hp s₀ (cond b q p) (ρ := ρ) hK hKp
  set Mg : ℝ := M₂ false + M₂ true
  set R : ℝ := max (R₂ false) (R₂ true)
  have hMg : 0 ≤ Mg := add_nonneg (hM₂ _) (hM₂ _)
  have hR : 1 ≤ R := (hR₂ false).trans (le_max_left _ _)
  refine ⟨max n₁ (max (n₂ false) (n₂ true)), Mg + 4 * (Mg * ρ⁻¹ * B) + B, R,
    add_nonneg (add_nonneg hMg (by positivity)) hB, hR, ?_⟩
  filter_upwards [hjev, eventually_all.2 hgev, hev] with s hj hg hdisc
  let P := (c s).insertion
  let br : Bool → PointIndex S m := fun b => Sum.inl (cond b q p)
  choose F hF hFn hFb using hj
  choose g hg₀ hgq hgn hgb using fun b k hk => hg b k hk hdisc.2
  let F' : Bool → ℕ → markedFunctions P := fun b d => if hd : d ≤ 1 then F b d hd else 0
  let g' : Bool → ℕ → markedFunctions P := fun b k => if hk : 1 ≤ k then
    g b k hk - ∑ t : Bool × Fin 2,
      (expansionHom P (g b k hk) (br t.1)).coeff (t.2 : ℤ) • F t.1 t.2 (by omega) else 0
  refine ⟨g', F', fun b k hk => ?_, fun b d hd => ?_⟩
  swap
  · simp only [F', dif_pos hd]
    exact ⟨hF b d hd, fun i _ _ j hj => hFn b d hd i j (by omega), fun y hy =>
      (hFb b d hd y (hdisc.2 hy)).trans (le_add_of_nonneg_left (by positivity))⟩
  have hgk : ∀ y ∈ discExterior P ρ, ‖(g b k hk).1 y‖ ≤ Mg * R ^ k := fun y hy =>
    (hgb b k hk y hy).trans (mul_le_mul
      (by cases b <;> simp only [Mg] <;> linarith [hM₂ false, hM₂ true])
      (pow_le_pow_left₀ (zero_le_one.trans (hR₂ b))
        (by cases b <;> [exact le_max_left _ _; exact le_max_right _ _]) k)
      (pow_nonneg (zero_le_one.trans (hR₂ b)) k) hMg)
  have hco : ∀ t : Bool × Fin 2,
      ‖(expansionHom P (g b k hk) (br t.1)).coeff (t.2 : ℤ)‖ ≤ Mg * R ^ k * ρ⁻¹ := fun t => by
    refine (norm_coeff_expansionHom_le hdisc.1 hgk le_rfl (by linarith) _ _).trans
      (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [zpow_neg, zpow_natCast, ← inv_pow]
    exact (pow_le_pow_right₀ ((one_le_inv₀ hρ).2 hρ1) (by omega : (t.2 : ℕ) ≤ 1)).trans_eq
      (pow_one _)
  have hexp : ∀ i j, (expansionHom P (g' b k) i).coeff j =
      (expansionHom P (g b k hk) i).coeff j - ∑ t : Bool × Fin 2,
        (expansionHom P (g b k hk) (br t.1)).coeff (t.2 : ℤ) *
          (expansionHom P (F t.1 t.2 (by omega)) i).coeff j := fun i j => by
    simp only [g', dif_pos hk, map_sub, map_sum, map_smul, Pi.sub_apply, Finset.sum_apply,
      Pi.smul_apply, HahnSeries.coeff_sub, HahnSeries.coeff_sum, HahnSeries.coeff_smul,
      smul_eq_mul, P]
  refine ⟨fun b' j hj => ?_, fun i hip hiq j hj => ?_, fun y hy => ?_⟩
  · rw [hexp]
    simp only [br, P, hF _ _ _ b' j hj]
    rcases lt_or_ge j 0 with hj0 | hj0
    · rw [Finset.sum_eq_zero fun t _ => by rw [if_neg fun h => by omega, mul_zero], sub_zero]
      rcases eq_or_ne b' b with rfl | hb
      · rw [hg₀ b' k hk j hj0]
        exact if_congr ⟨fun h => ⟨rfl, h⟩, fun h => h.2⟩ rfl rfl
      · rw [hgq b k hk (cond b' q p) (fun h => hb (by
          cases b <;> cases b' <;> first | rfl | exact absurd h hpq | exact absurd h.symm hpq))
          j hj0, if_neg fun h => hb h.1]
    · rw [Finset.sum_eq_single (b', ⟨j.toNat, by omega⟩) (fun t _ ht => ?_)
        (fun h => absurd (Finset.mem_univ _) h)]
      · rw [if_pos ⟨rfl, (Int.toNat_of_nonneg hj0).symm⟩, mul_one,
          if_neg fun h => by omega]
        simp only [Int.toNat_of_nonneg hj0, sub_self]
      · rw [if_neg fun h => ht (Prod.ext h.1.symm
          (Fin.ext (show (t.2 : ℕ) = j.toNat by have := h.2; omega))), mul_zero]
  · rw [hexp, Finset.sum_eq_zero fun t _ => by rw [hFn _ _ _ i j (by omega), mul_zero],
      sub_zero]
    exact hgn b k hk i (by cases b <;> assumption) j (by cases b <;> omega)
  · simp only [g', dif_pos hk, Submodule.coe_sub, Submodule.coe_sum]
    erw [Pi.sub_apply, Finset.sum_apply]
    refine (norm_sub_le _ _).trans ((add_le_add (hgk y hy) (norm_sum_le_of_le _ fun t _ =>
      ((norm_mul _ _).trans_le (mul_le_mul (hco t) (hFb _ _ _ y (hdisc.2 hy)) (norm_nonneg _)
        (by positivity))))).trans ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_bool,
      Fintype.card_fin, nsmul_eq_mul]
    have : 0 ≤ B * R ^ k := by positivity
    push_cast
    nlinarith

end PointedCurve

open PointedCurve

/-- **Data of lifts with bounds uniform along a path with fixed points.** -/
theorem eventually_exists_fieldKernels {c : ℝ → PointedCurve S m}
    (hc : PointedCurve.IsSmoothPath c) (hpt : ∀ s, (c s).point = (c 0).point) (hpq : p ≠ q)
    (hp : ∀ s x, ∃ k, (c s).point (Sum.inr k) ∈ connectedComponent (α := S.surface.carrier) x)
    (s₀ : ℝ) :
    ∃ (ρ : ℝ) (n : ℕ) (M R : ℝ), 0 ≤ M ∧ 1 ≤ R ∧ R⁻¹ ≤ ρ ∧ ρ ≤ R ∧ ∀ᶠ s in 𝓝 s₀,
      IsDiscRadius (c s).insertion ρ ∧
      ∃ (v : PointIndex S m → LaurentSeries ℂ) (Vv V₀ : ∀ y, TangentSpace (𝓡 2) y)
        (ℓ₀ : PointIndex S m → LaurentSeries ℂ) (E : Bool → ℕ → markedFunctions (c s).insertion),
        PointedCurve.IsMotion (fun _ => c s) 0 Vv v ∧
        (∀ e ∈ (c s).insertion.expansions, ∀ t, ∃ V,
          PointedCurve.IsMotion (fun _ => c s) t V (e * v)) ∧
        IsFieldKernels (c s) p q v ρ n M R E ∧
        PointedCurve.IsMotion c s V₀ ℓ₀ ∧
        (∀ b, ∀ j < (1 : ℤ), (ℓ₀ (Sum.inl (cond b q p))).coeff j = 0) ∧
        (∀ i, i ≠ Sum.inl p → i ≠ Sum.inl q → ∀ j < -(n : ℤ), (ℓ₀ i).coeff j = 0) ∧
        ∀ i (j : ℤ), ‖(ℓ₀ i).coeff j‖ ≤ M * R ^ j.natAbs := by
  classical
  obtain ⟨ρ, K, hρ, hρ1, hK, hKp, hev⟩ := eventually_isDiscRadius hc hpt s₀
  obtain ⟨n₁, M₁, R₁, hM₁, hR₁, hev₁⟩ :=
    eventually_exists_exactParts hc hpt hpq hp s₀ hρ hρ1 hK hKp hev
  obtain ⟨n₂, M₂, R₂, hM₂, hR₂, hev₂⟩ :=
    eventually_exists_unitField hc hpt hpq (hp 0) s₀ hρ hρ1 hK hKp hev
  obtain ⟨n₃, M₃, R₃, hM₃, hR₃, hev₃⟩ := eventually_exists_motion_bound hc s₀
  set Ra : ℝ := max ρ⁻¹ (max R₁ R₂)
  have hRa : 1 ≤ Ra := hR₁.trans ((le_max_left _ _).trans (le_max_right _ _))
  obtain ⟨n', M', R', hM', hR', hker⟩ :=
    exists_fieldKernels (max n₁ n₂) (le_max_of_le_left hM₁ : 0 ≤ max M₁ M₂) hRa
  set C : ℝ := ∑ _b : Bool, ∑ k ∈ Finset.range (n₃ + 1), M₃ * R₃ ^ k * (M' * R' ^ (k + 1))
  have hC : 0 ≤ C := Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun k _ => by positivity
  set Rf : ℝ := max ρ⁻¹ (max R' R₃)
  have hRf : 1 ≤ Rf := hR'.trans ((le_max_left _ _).trans (le_max_right _ _))
  have hR'f : R' ≤ Rf := (le_max_left _ _).trans (le_max_right _ _)
  have hR₃f : R₃ ≤ Rf := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨ρ, max n' n₃, max M' (M₃ + C), Rf, le_max_of_le_left hM', hRf,
    inv_le_of_inv_le₀ hρ (le_max_left _ _), hρ1.trans hRf, ?_⟩
  filter_upwards [hev, hev₁, hev₂, hev₃] with s hdisc ⟨g, F, hg, hF⟩ ⟨v, w, hv, hmot⟩
    ⟨V, ℓ, hV, hℓn, hℓb⟩
  let br : Bool → PointIndex S m := fun b => Sum.inl (cond b q p)
  have hRb : R₁ ≤ Ra := (le_max_left _ _).trans (le_max_right _ _)
  have hRc : R₂ ≤ Ra := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨E, hE, -⟩ := hker (c s) g F (v := v) (w := w) hdisc.1
    (inv_le_of_inv_le₀ hρ (le_max_left _ _)) (hρ1.trans hRa)
    ⟨fun i j hj => hv.poles i j (by omega), hv.regular, hv.inverse_regular, hv.inverse,
      fun i j => (hv.growth i j).trans (mul_le_mul (le_max_right _ _)
        (pow_le_pow_left₀ (zero_le_one.trans hR₂) hRc _) (by positivity)
        (le_max_of_le_left hM₁)),
      fun b j => (hv.inverse_growth b j).trans (mul_le_mul (le_max_right _ _)
        (pow_le_pow_left₀ (zero_le_one.trans hR₂) hRc _) (by positivity)
        (le_max_of_le_left hM₁))⟩
    (fun b k hk => ⟨(hg b k hk).exact_part,
      fun i hi hi' j hj => (hg b k hk).poles i hi hi' j (by omega),
      fun y hy => ((hg b k hk).bound y hy).trans (mul_le_mul (le_max_left _ _)
        (pow_le_pow_left₀ (zero_le_one.trans hR₁) hRb _) (by positivity)
        (le_max_of_le_left hM₁))⟩)
    fun b d hd => ⟨(hF b d hd).exact_part,
      fun i hi hi' j hj => (hF b d hd).poles i hi hi' j (by omega),
      fun y hy => ((hF b d hd).bound y hy).trans (le_max_left _ _)⟩
  let P := (c s).insertion
  obtain ⟨one, hone⟩ : ∃ f : markedFunctions P, expansionHom P f = 1 :=
    ⟨⟨fun _ => 1, fun y _ => mdifferentiableAt_const, fun i => ⟨HahnSeries.single 0 1,
      (LaurentSeries.isExpansionAtZero_monomial 0 1).of_eventuallyEq
        (Eventually.of_forall fun z => by simp)⟩⟩,
      funext fun i => (isExpansionAtZero_expansionHom P _ i).eq_series
        ((LaurentSeries.isExpansionAtZero_monomial 0 1).of_eventuallyEq
          (Eventually.of_forall fun z => by simp))⟩
  obtain ⟨Vv, hVv⟩ := hmot one 0
  rw [hone, one_mul] at hVv
  -- the correction at the branches
  set f : markedFunctions P := -∑ b : Bool, ∑ k ∈ Finset.range (n₃ + 1),
    (ℓ (br b)).coeff (-(k : ℤ)) • E b (k + 1)
  obtain ⟨W, hW⟩ := hmot f 0
  have hadd : ∀ i (j : ℤ), ((ℓ + expansionHom P f * v) i).coeff j = (ℓ i).coeff j -
      ∑ b : Bool, ∑ k ∈ Finset.range (n₃ + 1),
        (ℓ (br b)).coeff (-(k : ℤ)) * ((expansionHom P (E b (k + 1)) * v) i).coeff j := fun i j => by
    simp only [f, map_neg, map_sum, map_smul, Pi.add_apply, Pi.mul_apply, Pi.neg_apply,
      Finset.sum_apply, Pi.smul_apply, HahnSeries.coeff_add]
    erw [neg_mul, HahnSeries.coeff_neg, Finset.sum_mul, HahnSeries.coeff_sum, ← sub_eq_add_neg]
    refine congrArg (fun z => (ℓ i).coeff j - z) (Finset.sum_congr rfl fun b _ => ?_)
    erw [Finset.sum_mul, HahnSeries.coeff_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    erw [Connection.series_smul_mul, HahnSeries.coeff_smul]
    rfl
  refine ⟨hdisc.1, v, Vv, fun y => V y + W y, ℓ + expansionHom P f * v, E, hVv, fun e he t => ?_,
    ⟨hE.exact_part, fun b N i hi hi' j hj => hE.poles b N i hi hi' j (by omega),
      fun b N i j => (hE.growth b N i j).trans (mul_le_mul (le_max_left _ _)
        (pow_le_pow_left₀ (zero_le_one.trans hR') hR'f _) (by positivity)
        (le_max_of_le_left hM')),
      fun b N y hy => (hE.bound b N y hy).trans (mul_le_mul (le_max_left _ _)
        (pow_le_pow_left₀ (zero_le_one.trans hR') hR'f _) (by positivity)
        (le_max_of_le_left hM'))⟩,
    hV.add_const hW, fun b' j hj => ?_, fun i hi hi' j hj => ?_, fun i j => ?_⟩
  · obtain ⟨fe, rfl⟩ := (mem_expansions_iff_expansionHom (P := P)).1 he
    exact hmot fe t
  · rw [hadd, sub_eq_zero]
    simp only [P, br, fun b k => hE.exact_part b' b (k + 1) j (by omega : j ≤ 1)]
    rw [Finset.sum_eq_single b' (fun b _ hb => Finset.sum_eq_zero fun k _ => by
      rw [if_neg fun h => hb h.1.symm, mul_zero]) (fun h => absurd (Finset.mem_univ _) h)]
    rcases lt_or_ge j (-(n₃ : ℤ)) with h | h
    · rw [hℓn _ j h, Finset.sum_eq_zero fun k hk => by
        rw [Finset.mem_range] at hk
        rw [if_neg fun h' => by omega, mul_zero]]
    · rw [Finset.sum_eq_single (-j).toNat (fun k _ hk => by
          rw [if_neg fun h' => by omega, mul_zero])
        (fun h' => absurd (Finset.mem_range.2 (by omega)) h'),
        if_pos ⟨rfl, by omega⟩, mul_one, show -(((-j).toNat : ℕ) : ℤ) = j by omega]
  · rw [hadd, hℓn i j (by omega), zero_sub, neg_eq_zero]
    exact Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun k _ => by
      rw [hE.poles b _ i hi hi' j (by omega), mul_zero]
  · rw [hadd]
    have hpow : R' ^ j.natAbs ≤ Rf ^ j.natAbs :=
      pow_le_pow_left₀ (zero_le_one.trans hR') hR'f _
    refine (norm_sub_le _ _).trans ((add_le_add ((hℓb i j).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (zero_le_one.trans hR₃) hR₃f _) hM₃))
      (?_ : _ ≤ C * Rf ^ j.natAbs)).trans ?_)
    · refine le_trans ?_ (mul_le_mul_of_nonneg_left hpow hC)
      simp only [C, Finset.sum_mul]
      refine norm_sum_le_of_le _ fun b _ => norm_sum_le_of_le _ fun k _ => ?_
      rw [norm_mul]
      refine (mul_le_mul ((hℓb (br b) (-(k : ℤ)))) (hE.growth b (k + 1) i j) (norm_nonneg _)
        (by positivity)).trans_eq ?_
      rw [Int.natAbs_neg, Int.natAbs_natCast, pow_add R' (k + 1)]
      ring
    · rw [← add_mul]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

end FarTopology.ConformalBlocks

end
