import Canon.Other.Proofs.Lemmas.Manifold.ProductBox

/-!
# Zero sets in a linear family of regular functions

If all functions `g + τ q`, `τ` from zero to one, are regular at their zeros in a compact side
`0 ≤ f` and transversal to its edge there, then the zero sets of the first and of the last in the
side are homeomorphic, edge to edge. Near one parameter the zeros slide along a flow that raises
the function of that parameter at unit speed; the speed of `q` along it being bounded, the sliding
meets each zero set of a nearby parameter once.

## Main results

* `Canon.exists_homeomorph_of_regular_family`
-/

open Set Filter Function Metric
open scoped Manifold ContDiff Topology

noncomputable section

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {f g q : M → ℝ}

/-- Near a regular parameter the zero sets do not change. -/
private theorem exists_forall_near_homeomorph (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f)
    (hS : IsCompact {x | 0 ≤ f x}) (hg : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ g)
    (hq : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ q)
    (hreg : ∀ x, 0 ≤ f x → g x = 0 → Surjective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) g x))
    (hregf : ∀ x, f x = 0 → g x = 0 →
      Surjective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ × ℝ) (fun y => (g y, f y)) x)) :
    ∃ ε > (0 : ℝ), ∀ Δ : ℝ, |Δ| < ε →
      ∃ e : {x | 0 ≤ f x ∧ g x + Δ * q x = 0} ≃ₜ {x | 0 ≤ f x ∧ g x = 0},
        ∀ x, f (e x).1 = 0 ↔ f x.1 = 0 := by
  have hC : IsCompact {x | 0 ≤ f x ∧ g x = 0} :=
    hS.inter_right (isClosed_eq hg.continuous continuous_const)
  obtain ⟨Φ, O, τ, hΦ, hΦ0, hadd, hO, hCO, -, hτ, hflow, hspeed⟩ :=
    exists_flow_tangent isOpen_univ hg.contMDiffOn hf.contMDiffOn hC (subset_univ _)
      (fun x hx => hreg x hx.1 hx.2) (fun x hx h => hregf x h hx.2) (1 : ℝ)
  obtain ⟨B, hB⟩ := hspeed q hq
  obtain ⟨Q, hQ⟩ := hS.exists_bound_of_continuousOn hq.continuous.continuousOn
  have hsign : ∀ x ∈ O, ∀ t, |t| ≤ τ → (0 ≤ f (Φ t x) ↔ 0 ≤ f x) := fun x hx t ht => by
    obtain ⟨-, -, hz, hp⟩ := hflow x hx t ht
    constructor <;> intro h <;> rcases h.eq_or_lt with h | h
    exacts [(hz.1 h.symm).ge, (hp.1 h).le, (hz.2 h.symm).ge, (hp.2 h).le]
  obtain ⟨μ, hμ, hμO⟩ : ∃ μ > (0 : ℝ), ∀ x, 0 ≤ f x → |g x| < μ → x ∈ O := by
    rcases ({x | 0 ≤ f x} \ O).eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, fun x hx _ => by_contra fun h => (he.le ⟨hx, h⟩ :)⟩
    · obtain ⟨z, hz, hmin⟩ := (hS.diff hO).exists_isMinOn hne hg.continuous.abs.continuousOn
      refine ⟨|g z|, abs_pos.2 fun h => hz.2 (hCO ⟨hz.1, h⟩), fun x hx hlt => ?_⟩
      by_contra h
      exact (hmin ⟨hx, h⟩ : |g z| ≤ |g x|).not_gt hlt
  refine ⟨min (min μ τ / (|Q| + 1)) (1 / (|B| + 1)), lt_min (div_pos (lt_min hμ hτ) (by positivity))
    (by positivity), fun Δ hΔ => ?_⟩
  have hΔB : |Δ| * |B| < 1 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg Δ) :
      |Δ| * |B| ≤ |Δ| * (|B| + 1)) ((lt_div_iff₀ (by positivity)).1 (hΔ.trans_le (min_le_right _ _)))
  have hsmall : ∀ x, 0 ≤ f x → |Δ * q x| < min μ τ := fun x hx => by
    refine lt_of_le_of_lt ?_ ((lt_div_iff₀ (by positivity : (0 : ℝ) < |Q| + 1)).1
      (hΔ.trans_le (min_le_left _ _)))
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg Δ)
    linarith [hQ x hx, le_abs_self Q, Real.norm_eq_abs (q x)]
  have hzero : ∀ x, 0 ≤ f x → g x + Δ * q x = 0 → x ∈ O ∧ |g x| ≤ τ := fun x hx h => by
    have : |g x| < min μ τ := by
      rw [eq_neg_of_add_eq_zero_left h, abs_neg]; exact hsmall x hx
    exact ⟨hμO x hx (this.trans_le (min_le_left _ _)), (this.trans_le (min_le_right _ _)).le⟩
  have hdown : ∀ x : {x | 0 ≤ f x ∧ g x + Δ * q x = 0},
      0 ≤ f (Φ (-g x) x) ∧ g (Φ (-g x) x) = 0 := fun ⟨x, hx, h⟩ => by
    obtain ⟨hxO, hgx⟩ := hzero x hx h
    refine ⟨(hsign x hxO _ (by rwa [abs_neg])).2 hx, ?_⟩
    simpa using (hflow x hxO (-g x) (by rwa [abs_neg])).2.1
  let π : {x | 0 ≤ f x ∧ g x + Δ * q x = 0} → {x | 0 ≤ f x ∧ g x = 0} := fun x =>
    ⟨Φ (-g x) x, hdown x⟩
  have hup : ∀ x, Φ (g x.1) (π x).1 = x.1 := fun x => by
    simp only [π, ← hadd, add_neg_cancel, hΦ0]
  have hinj : Injective π := fun x y hxy => by
    have hq' := hB (π x).1 (g x.1) (g y.1)
    rw [hup, congrArg Subtype.val hxy, hup] at hq'
    have hgg : g x.1 - g y.1 = -(Δ * (q x.1 - q y.1)) := by linarith [x.2.2, y.2.2]
    have hg0 : g x.1 = g y.1 := by
      by_contra hne
      have hpos : 0 < |g x.1 - g y.1| := abs_pos.2 (sub_ne_zero.2 hne)
      have hBB : B * |g x.1 - g y.1| ≤ |B| * |g x.1 - g y.1| :=
        mul_le_mul_of_nonneg_right (le_abs_self B) (abs_nonneg _)
      have : |g x.1 - g y.1| ≤ |Δ| * (|B| * |g x.1 - g y.1|) := by
        conv_lhs => rw [hgg, abs_neg, abs_mul]
        exact mul_le_mul_of_nonneg_left (hq'.trans hBB) (abs_nonneg Δ)
      nlinarith [mul_lt_mul_of_pos_right hΔB hpos]
    exact Subtype.ext (by rw [← hup x, ← hup y, hxy, hg0])
  have hsurj : Surjective π := fun ⟨c, hc, hgc⟩ => by
    have hcO := hCO ⟨hc, hgc⟩
    have hcont : ContinuousOn (fun t => t + Δ * q (Φ t c)) (Icc (-τ) τ) :=
      (continuous_id.add (continuous_const.mul (hq.continuous.comp
        (hΦ.comp (continuous_id.prodMk continuous_const))))).continuousOn
    have hbd : ∀ t, |t| ≤ τ → |Δ * q (Φ t c)| < τ := fun t ht =>
      (hsmall _ ((hsign c hcO t ht).2 hc)).trans_le (min_le_right _ _)
    obtain ⟨t, ht, h0⟩ := intermediate_value_Icc (by linarith : -τ ≤ τ) hcont (mem_Icc.2
      ⟨by linarith [(abs_lt.1 (hbd (-τ) (by rw [abs_neg, abs_of_pos hτ]))).2],
        by linarith [(abs_lt.1 (hbd τ (abs_of_pos hτ).le)).1]⟩ : (0 : ℝ) ∈ _)
    have htτ : |t| ≤ τ := abs_le.2 ⟨ht.1, ht.2⟩
    have hgt : g (Φ t c) = t := by simpa [hgc] using (hflow c hcO t htτ).2.1
    refine ⟨⟨Φ t c, (hsign c hcO t htτ).2 hc, by rw [hgt]; exact h0⟩, Subtype.ext ?_⟩
    show Φ (-g (Φ t c)) (Φ t c) = c
    rw [hgt, ← hadd, neg_add_cancel, hΦ0]
  have : CompactSpace {x | 0 ≤ f x ∧ g x + Δ * q x = 0} := isCompact_iff_compactSpace.1
    (hS.inter_right (isClosed_eq (hg.continuous.add (continuous_const.mul hq.continuous))
      continuous_const))
  refine ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective π ⟨hinj, hsurj⟩)
    ((hΦ.comp ((hg.continuous.comp continuous_subtype_val).neg.prodMk
      continuous_subtype_val)).subtype_mk _), fun x => ?_⟩
  obtain ⟨hxO, hgx⟩ := hzero x.1 x.2.1 x.2.2
  exact (hflow x.1 hxO (-g x.1) (by rwa [abs_neg])).2.2.1

/-- The zero sets in a compact side of the two ends of a regular linear family of functions are
homeomorphic, edge to edge. -/
theorem exists_homeomorph_of_regular_family (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f)
    (hS : IsCompact {x | 0 ≤ f x}) (hg : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ g)
    (hq : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ q)
    (hreg : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ x, 0 ≤ f x → g x + τ * q x = 0 →
      Surjective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (fun y => g y + τ * q y) x))
    (hregf : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ x, f x = 0 → g x + τ * q x = 0 →
      Surjective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ × ℝ) (fun y => (g y + τ * q y, f y)) x)) :
    ∃ e : {x | 0 ≤ f x ∧ g x = 0} ≃ₜ {x | 0 ≤ f x ∧ g x + q x = 0},
      ∀ x, f (e x).1 = 0 ↔ f x.1 = 0 := by
  let Z : ℝ → Set M := fun τ => {x | 0 ≤ f x ∧ g x + τ * q x = 0}
  let R : ℝ → ℝ → Prop := fun σ τ => ∃ e : Z σ ≃ₜ Z τ, ∀ x, f (e x).1 = 0 ↔ f x.1 = 0
  have htrans : ∀ {a b c}, R a b → R b c → R a c := fun {a b c} ⟨e, he⟩ ⟨d, hd⟩ =>
    ⟨e.trans d, fun x => (hd (e x)).trans (he x)⟩
  have hsymm : ∀ {a b}, R a b → R b a := fun {a b} ⟨e, he⟩ =>
    ⟨e.symm, fun x => by simpa using (he (e.symm x)).symm⟩
  have hnear : ∀ τ ∈ Icc (0 : ℝ) 1, ∃ ε > (0 : ℝ), ∀ σ, |σ - τ| < ε → R σ τ := fun τ hτ => by
    obtain ⟨ε, hε, hnear⟩ := exists_forall_near_homeomorph hf hS
      (hg.add (contMDiff_const.mul hq)) hq (hreg τ hτ) (hregf τ hτ)
    refine ⟨ε, hε, fun σ hσ => ?_⟩
    obtain ⟨e, he⟩ := hnear (σ - τ) hσ
    have hset : Z σ = {x | 0 ≤ f x ∧ g x + τ * q x + (σ - τ) * q x = 0} := by
      simp only [Z]; ext x; simp only [mem_ofPred_eq]; ring_nf
    exact ⟨(Homeomorph.setCongr hset).trans e, fun x => he (Homeomorph.setCongr hset x)⟩
  let T : Set (Icc (0 : ℝ) 1) := {τ | R 0 τ}
  have hT : IsClopen T := by
    refine ⟨isClosed_iff_nhds.2 fun τ hτ => ?_, isOpen_iff_mem_nhds.2 fun τ hτ => ?_⟩
    all_goals obtain ⟨ε, hε, hR⟩ := hnear τ.1 τ.2
    · obtain ⟨σ, hσ, hσT⟩ := hτ _ (ball_mem_nhds τ hε)
      exact htrans hσT (hR σ.1 hσ)
    · filter_upwards [ball_mem_nhds τ hε] with σ hσ using htrans hτ (hsymm (hR σ.1 hσ))
  have : PreconnectedSpace (Icc (0 : ℝ) 1) :=
    isPreconnected_iff_preconnectedSpace.1 isPreconnected_Icc
  have h0 : (⟨0, left_mem_Icc.2 zero_le_one⟩ : Icc (0 : ℝ) 1) ∈ T :=
    ⟨Homeomorph.refl _, fun _ => Iff.rfl⟩
  obtain ⟨e, he⟩ := (isClopen_iff.1 hT).resolve_left (fun h => (h ▸ h0 :)) |>.ge
    (mem_univ (⟨1, right_mem_Icc.2 zero_le_one⟩ : Icc (0 : ℝ) 1))
  have h1 : Z 0 = {x | 0 ≤ f x ∧ g x = 0} := by simp [Z]
  have h2 : Z 1 = {x | 0 ≤ f x ∧ g x + q x = 0} := by simp [Z]
  exact ⟨((Homeomorph.setCongr h1.symm).trans e).trans (Homeomorph.setCongr h2),
    fun x => he (Homeomorph.setCongr h1.symm x)⟩

end Canon

end
