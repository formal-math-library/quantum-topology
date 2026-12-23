/-
A function of two variables with one simple zero in a rectangle has no square root on its boundary.
-/
import Canon.Lemmas.Topology.SqrtLoop
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Linarith

/-!
# One simple zero in a square

Let `F` be a continuous complex function on the square `[0, 1] × [0, 1]` with a single zero, an
interior point at which the differential of `F` is injective.  Then `F` winds an odd number of
times around the origin along the boundary of the square, so it has no continuous square root
there.

## Main results

* `SqrtSection.hasSqrtOn_Icc_prod_Icc`: a function without zeros on a rectangle has a continuous
  square root on it.
* `SqrtSection.not_hasSqrtOn_boundary_of_simple_zero`: the statement above.
-/

open Set Filter Topology

namespace SqrtSection

/-- A continuous function without zeros on a closed rectangle has a continuous square root on
it. -/
theorem hasSqrtOn_Icc_prod_Icc {F : ℝ × ℝ → ℂ} {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (hF : ContinuousOn F (Icc a b ×ˢ Icc c d)) (hne : ∀ x ∈ Icc a b ×ˢ Icc c d, F x ≠ 0) :
    HasSqrtOn F (Icc a b ×ˢ Icc c d) := by
  set π : ℝ × ℝ → ℝ × ℝ := fun x => (projIcc a b hab x.1, projIcc c d hcd x.2)
  have hπ : ∀ x, π x ∈ Icc a b ×ˢ Icc c d := fun x => ⟨Subtype.prop _, Subtype.prop _⟩
  have hπc : Continuous π :=
    (continuous_subtype_val.comp (continuous_projIcc.comp continuous_fst)).prodMk
      (continuous_subtype_val.comp (continuous_projIcc.comp continuous_snd))
  obtain ⟨G, hG⟩ := exists_continuousMap_sq_eq ⟨fun x => F (π x), hF.comp_continuous hπc hπ⟩
    fun x => hne _ (hπ x)
  refine ⟨G, G.continuous.continuousOn, fun x hx => (hG x).trans ?_⟩
  show F (π x) = F x
  simp only [π, projIcc_of_mem hab hx.1, projIcc_of_mem hcd hx.2]

/-- The boundary of the unit square. -/
def squareBoundary : Set (ℝ × ℝ) :=
  {x | x ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ∧ (x.1 = 0 ∨ x.1 = 1 ∨ x.2 = 0 ∨ x.2 = 1)}

/-- If a function on the square has at most one zero `x₀` and a continuous square root on the
boundary, it has one on the square without a small open square around `x₀`. -/
theorem hasSqrtOn_frame {F : ℝ × ℝ → ℂ} {x₀ : ℝ × ℝ}
    (hF : ContinuousOn F (Icc 0 1 ×ˢ Icc 0 1))
    (hzero : ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, F x = 0 → x = x₀) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ < x₀.1) (hδ1' : δ < 1 - x₀.1) (hδ2 : δ < x₀.2) (hδ2' : δ < 1 - x₀.2)
    (hb : HasSqrtOn F squareBoundary) :
    HasSqrtOn F ((Icc 0 (x₀.1 - δ) ×ˢ Icc 0 1 ∪ Icc 0 1 ×ˢ Icc 0 (x₀.2 - δ)) ∪
      (Icc (x₀.1 + δ) 1 ×ˢ Icc 0 1 ∪ Icc 0 1 ×ˢ Icc (x₀.2 + δ) 1)) := by
  obtain ⟨τ, hτ⟩ := hb
  have hpiece : ∀ a b c d : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 → 0 ≤ c → c ≤ d → d ≤ 1 →
      x₀ ∉ Icc a b ×ˢ Icc c d → IsPreconnected (squareBoundary ∩ Icc a b ×ˢ Icc c d) →
      (squareBoundary ∩ Icc a b ×ˢ Icc c d).Nonempty →
      ∃ σ, IsSqrtOn F σ (Icc a b ×ˢ Icc c d) ∧
        EqOn σ τ (squareBoundary ∩ Icc a b ×ˢ Icc c d) := by
    intro a b c d ha hab hb hc hcd hd' hnot hpre hne'
    have hsub : Icc a b ×ˢ Icc c d ⊆ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 :=
      prod_mono (Icc_subset_Icc ha hb) (Icc_subset_Icc hc hd')
    have hne : ∀ x ∈ Icc a b ×ˢ Icc c d, F x ≠ 0 := fun x hx h =>
      hnot (hzero x (hsub hx) h ▸ hx)
    obtain ⟨σ, hσ⟩ := hasSqrtOn_Icc_prod_Icc hab hcd (hF.mono hsub) hne
    obtain ⟨η, hη, he'⟩ := (hτ.mono inter_subset_left).exists_sign (hσ.mono inter_subset_right)
      hpre fun x hx => hne x hx.2
    exact ⟨fun x => η * σ x, hσ.const_mul hη, fun x hx => (he' hx).symm⟩
  have hu : ∀ {A B : Set (ℝ × ℝ)}, IsPreconnected A → IsPreconnected B → (A ∩ B).Nonempty →
      IsPreconnected (A ∪ B) := fun hA hB ⟨x, hxA, hxB⟩ => hA.union x hxA hxB hB
  have hp : ∀ a b c d : ℝ, IsPreconnected (Icc a b ×ˢ Icc c d : Set (ℝ × ℝ)) :=
    fun a b c d => isPreconnected_Icc.prod isPreconnected_Icc
  set A : Set (ℝ × ℝ) := Icc 0 (x₀.1 - δ) ×ˢ Icc 0 1
  set B : Set (ℝ × ℝ) := Icc (x₀.1 + δ) 1 ×ˢ Icc 0 1
  set C : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Icc 0 (x₀.2 - δ)
  set D : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Icc (x₀.2 + δ) 1
  have hA : squareBoundary ∩ A = Icc 0 0 ×ˢ Icc 0 1 ∪
      (Icc 0 (x₀.1 - δ) ×ˢ Icc 0 0 ∪ Icc 0 (x₀.1 - δ) ×ˢ Icc 1 1) := by
    ext ⟨u, s⟩
    simp only [squareBoundary, A, mem_inter_iff, mem_ofPred_eq, mem_prod, mem_Icc, mem_union]
    grind
  have hB : squareBoundary ∩ B = Icc 1 1 ×ˢ Icc 0 1 ∪
      (Icc (x₀.1 + δ) 1 ×ˢ Icc 0 0 ∪ Icc (x₀.1 + δ) 1 ×ˢ Icc 1 1) := by
    ext ⟨u, s⟩
    simp only [squareBoundary, B, mem_inter_iff, mem_ofPred_eq, mem_prod, mem_Icc, mem_union]
    grind
  have hC : squareBoundary ∩ C = Icc 0 1 ×ˢ Icc 0 0 ∪
      (Icc 0 0 ×ˢ Icc 0 (x₀.2 - δ) ∪ Icc 1 1 ×ˢ Icc 0 (x₀.2 - δ)) := by
    ext ⟨u, s⟩
    simp only [squareBoundary, C, mem_inter_iff, mem_ofPred_eq, mem_prod, mem_Icc, mem_union]
    grind
  have hD : squareBoundary ∩ D = Icc 0 1 ×ˢ Icc 1 1 ∪
      (Icc 0 0 ×ˢ Icc (x₀.2 + δ) 1 ∪ Icc 1 1 ×ˢ Icc (x₀.2 + δ) 1) := by
    ext ⟨u, s⟩
    simp only [squareBoundary, D, mem_inter_iff, mem_ofPred_eq, mem_prod, mem_Icc, mem_union]
    grind
  have hcon : ∀ {P : Set (ℝ × ℝ)}, ∀ p q : ℝ × ℝ, ∀ a b c d a' b' c' d' a'' b'' c'' d'' : ℝ,
      P = Icc a b ×ˢ Icc c d ∪ (Icc a' b' ×ˢ Icc c' d' ∪ Icc a'' b'' ×ˢ Icc c'' d'') →
      p ∈ Icc a b ×ˢ Icc c d → p ∈ Icc a' b' ×ˢ Icc c' d' →
      q ∈ Icc a b ×ˢ Icc c d → q ∈ Icc a'' b'' ×ˢ Icc c'' d'' →
      IsPreconnected P ∧ P.Nonempty := by
    rintro P p q a b c d a' b' c' d' a'' b'' c'' d'' rfl hp1 hp2 hq1 hq2
    rw [← union_assoc]
    exact ⟨hu (hu (hp _ _ _ _) (hp _ _ _ _) ⟨p, hp1, hp2⟩) (hp _ _ _ _) ⟨q, Or.inl hq1, hq2⟩,
      ⟨p, Or.inl (Or.inl hp1)⟩⟩
  have cA := hcon (0, 0) (0, 1) _ _ _ _ _ _ _ _ _ _ _ _ hA (by simp) (by simp; linarith)
    (by simp) (by simp; linarith)
  have cB := hcon (1, 0) (1, 1) _ _ _ _ _ _ _ _ _ _ _ _ hB (by simp) (by simp; linarith)
    (by simp) (by simp; linarith)
  have cC := hcon (0, 0) (1, 0) _ _ _ _ _ _ _ _ _ _ _ _ hC (by simp) (by simp; linarith)
    (by simp) (by simp; linarith)
  have cD := hcon (0, 1) (1, 1) _ _ _ _ _ _ _ _ _ _ _ _ hD (by simp) (by simp; linarith)
    (by simp) (by simp; linarith)
  obtain ⟨σA, hσA, hAτ⟩ := hpiece 0 (x₀.1 - δ) 0 1 le_rfl (by linarith) (by linarith) le_rfl
    zero_le_one le_rfl (fun h => by linarith [h.1.2]) cA.1 cA.2
  obtain ⟨σB, hσB, hBτ⟩ := hpiece (x₀.1 + δ) 1 0 1 (by linarith) (by linarith) le_rfl le_rfl
    zero_le_one le_rfl (fun h => by linarith [h.1.1]) cB.1 cB.2
  obtain ⟨σC, hσC, hCτ⟩ := hpiece 0 1 0 (x₀.2 - δ) le_rfl zero_le_one le_rfl le_rfl
    (by linarith) (by linarith) (fun h => by linarith [h.2.2]) cC.1 cC.2
  obtain ⟨σD, hσD, hDτ⟩ := hpiece 0 1 (x₀.2 + δ) 1 le_rfl zero_le_one le_rfl (by linarith)
    (by linarith) le_rfl (fun h => by linarith [h.2.1]) cD.1 cD.2
  -- two of them agree where they meet, as they do at a corner
  have hag : ∀ {σ σ' : ℝ × ℝ → ℂ} {P Q : Set (ℝ × ℝ)} (p : ℝ × ℝ),
      IsSqrtOn F σ P → IsSqrtOn F σ' Q → Convex ℝ P → Convex ℝ Q → p ∈ squareBoundary →
      p ∈ P ∩ Q → EqOn σ τ (squareBoundary ∩ P) → EqOn σ' τ (squareBoundary ∩ Q) →
      (∀ x ∈ P ∩ Q, F x ≠ 0) → EqOn σ σ' (P ∩ Q) := by
    intro σ σ' P Q p hσ hσ' hP hQ hp0 hpPQ e1 e2 hne
    obtain ⟨η, -, hη⟩ := (hσ.mono inter_subset_left).exists_sign (hσ'.mono inter_subset_right)
      (hP.inter hQ).isPreconnected hne
    have h := hη hpPQ
    simp only [e1 ⟨hp0, hpPQ.1⟩, e2 ⟨hp0, hpPQ.2⟩] at h
    have hτp : τ p ≠ 0 := hτ.ne_zero hp0 (hne p hpPQ)
    have hη1 : η = 1 := (mul_right_cancel₀ hτp (by rw [one_mul]; exact h)).symm
    intro x hx
    simpa [hη1] using hη hx
  have cv : ∀ a b c d : ℝ, Convex ℝ (Icc a b ×ˢ Icc c d : Set (ℝ × ℝ)) :=
    fun a b c d => (convex_Icc a b).prod (convex_Icc c d)
  have hneA : ∀ x ∈ A, F x ≠ 0 := fun x hx h => by
    have := hzero x (prod_mono (Icc_subset_Icc le_rfl (by linarith)) subset_rfl hx) h
    subst this
    linarith [hx.1.2]
  have hneB : ∀ x ∈ B, F x ≠ 0 := fun x hx h => by
    have := hzero x (prod_mono (Icc_subset_Icc (by linarith) le_rfl) subset_rfl hx) h
    subst this
    linarith [hx.1.1]
  have hcl : ∀ a b c d : ℝ, IsClosed (Icc a b ×ˢ Icc c d : Set (ℝ × ℝ)) :=
    fun a b c d => isClosed_Icc.prod isClosed_Icc
  obtain ⟨σ₁, hσ₁, e1A, e1C⟩ := hσA.exists_union hσC (hcl _ _ _ _) (hcl _ _ _ _)
    (hag (0, 0) hσA hσC (cv _ _ _ _) (cv _ _ _ _) (by simp [squareBoundary])
      (by simp; constructor <;> linarith) hAτ hCτ fun x hx => hneA x hx.1)
  obtain ⟨σ₂, hσ₂, e2B, e2D⟩ := hσB.exists_union hσD (hcl _ _ _ _) (hcl _ _ _ _)
    (hag (1, 1) hσB hσD (cv _ _ _ _) (cv _ _ _ _) (by simp [squareBoundary])
      (by simp; constructor <;> linarith) hBτ hDτ fun x hx => hneB x hx.1)
  have hAB : ∀ x ∈ A, x ∉ B := fun x hx hx' => by linarith [hx.1.2, hx'.1.1]
  have hCD : ∀ x ∈ C, x ∉ D := fun x hx hx' => by linarith [hx.2.2, hx'.2.1]
  have h12 : EqOn σ₁ σ₂ ((A ∪ C) ∩ (B ∪ D)) := by
    rintro x ⟨hxA | hxC, hxB | hxD⟩
    · exact absurd hxB (hAB x hxA)
    · rw [e1A hxA, e2D hxD]
      exact hag (0, 1) hσA hσD (cv _ _ _ _) (cv _ _ _ _) (by simp [squareBoundary])
        (by simp; constructor <;> linarith) hAτ hDτ (fun y hy => hneA y hy.1) ⟨hxA, hxD⟩
    · rw [e1C hxC, e2B hxB]
      exact hag (1, 0) hσC hσB (cv _ _ _ _) (cv _ _ _ _) (by simp [squareBoundary])
        (by simp; constructor <;> linarith) hCτ hBτ (fun y hy => hneB y hy.2) ⟨hxC, hxB⟩
    · exact absurd hxD (hCD x hxC)
  obtain ⟨σ, hσ, -, -⟩ := hσ₁.exists_union hσ₂ ((hcl _ _ _ _).union (hcl _ _ _ _))
    ((hcl _ _ _ _).union (hcl _ _ _ _)) h12
  exact ⟨σ, hσ⟩

/-- A continuous function on the square with one zero, in the interior and with injective
differential there, has no continuous square root on the boundary of the square. -/
theorem not_hasSqrtOn_boundary_of_simple_zero {F : ℝ × ℝ → ℂ} {x₀ : ℝ × ℝ}
    (hx₀ : x₀ ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1)
    (hF : ContinuousOn F (Icc 0 1 ×ˢ Icc 0 1))
    (hzero : ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, F x = 0 → x = x₀) (h0 : F x₀ = 0)
    {T : ℝ × ℝ →L[ℝ] ℂ} (hT : Function.Injective T) (hd : HasFDerivAt F T x₀) :
    ¬ HasSqrtOn F squareBoundary := by
  intro hb
  obtain ⟨⟨h1, h1'⟩, h2, h2'⟩ := hx₀
  -- a small loop around the zero
  obtain ⟨K, hK0, hK⟩ := T.toLinearMap.exists_antilipschitzWith (LinearMap.ker_eq_bot.2 hT)
  have hlow : ∀ v, ‖v‖ ≤ K * ‖T v‖ := fun v => by
    simpa [dist_eq_norm] using hK.le_mul_dist v 0
  have ho := (hasFDerivAt_iff_isLittleO_nhds_zero.1 hd).bound
    (show (0 : ℝ) < 1 / (2 * K) by positivity)
  obtain ⟨e, he, hball⟩ := Metric.eventually_nhds_iff.1 ho
  set r : ℝ := min (e / 2) (min (min x₀.1 (1 - x₀.1)) (min x₀.2 (1 - x₀.2)))
  have hr0 : 0 < r :=
    lt_min (by linarith) (lt_min (lt_min h1 (by linarith)) (lt_min h2 (by linarith)))
  have hre : r ≤ e / 2 := min_le_left _ _
  have hr1 : r ≤ x₀.1 ∧ r ≤ 1 - x₀.1 ∧ r ≤ x₀.2 ∧ r ≤ 1 - x₀.2 := by
    simp only [r, min_le_iff, le_refl, true_or, or_true, and_self]
  set δ : ℝ := r / 2
  have hδ0 : 0 < δ := by positivity
  have hδ : δ < x₀.1 ∧ δ < 1 - x₀.1 ∧ δ < x₀.2 ∧ δ < 1 - x₀.2 := by
    simp only [δ]
    exact ⟨by linarith [hr1.1], by linarith [hr1.2.1], by linarith [hr1.2.2.1],
      by linarith [hr1.2.2.2]⟩
  obtain ⟨hδ1, hδ1', hδ2, hδ2'⟩ := hδ
  obtain ⟨σ, hσ⟩ := hasSqrtOn_frame hF hzero hδ0 hδ1 hδ1' hδ2 hδ2' hb
  set A : Set (ℝ × ℝ) := Icc 0 (x₀.1 - δ) ×ˢ Icc 0 1
  set B : Set (ℝ × ℝ) := Icc (x₀.1 + δ) 1 ×ˢ Icc 0 1
  set C : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Icc 0 (x₀.2 - δ)
  set D : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Icc (x₀.2 + δ) 1
  -- but on the loop there is none
  set γ : ℝ → ℝ × ℝ := fun s => (r * Real.cos (2 * Real.pi * s), r * Real.sin (2 * Real.pi * s))
  have hγ : Continuous γ := by fun_prop
  have hγmem : ∀ s, x₀ + γ s ∈ (A ∪ C) ∪ (B ∪ D) := by
    intro s
    have hc := Real.abs_cos_le_one (2 * Real.pi * s)
    have hs := Real.abs_sin_le_one (2 * Real.pi * s)
    have hcs := Real.cos_sq_add_sin_sq (2 * Real.pi * s)
    rw [abs_le] at hc hs
    have hbig : 1 / 2 ≤ Real.cos (2 * Real.pi * s) ∨ Real.cos (2 * Real.pi * s) ≤ -(1 / 2) ∨
        1 / 2 ≤ Real.sin (2 * Real.pi * s) ∨ Real.sin (2 * Real.pi * s) ≤ -(1 / 2) := by
      by_contra hh
      push Not at hh
      nlinarith
    have hc1 : -r ≤ r * Real.cos (2 * Real.pi * s) ∧ r * Real.cos (2 * Real.pi * s) ≤ r :=
      ⟨by nlinarith [hc.1], by nlinarith [hc.2]⟩
    have hs1 : -r ≤ r * Real.sin (2 * Real.pi * s) ∧ r * Real.sin (2 * Real.pi * s) ≤ r :=
      ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩
    obtain ⟨q1, q1', q2, q2'⟩ := hr1
    simp only [γ, A, B, C, D, mem_union, mem_prod, mem_Icc, Prod.fst_add, Prod.snd_add, δ]
    rcases hbig with h | h | h | h
    · have := mul_le_mul_of_nonneg_left h hr0.le
      exact Or.inr (Or.inl ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩)
    · have := mul_le_mul_of_nonneg_left h hr0.le
      exact Or.inl (Or.inl ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩)
    · have := mul_le_mul_of_nonneg_left h hr0.le
      exact Or.inr (Or.inr ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩)
    · have := mul_le_mul_of_nonneg_left h hr0.le
      exact Or.inl (Or.inr ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩)
  have hTne : ∀ v, v ≠ 0 → T v ≠ 0 := fun v hv h => hv (hT (h.trans (map_zero T).symm))
  have hγ0 : ∀ s, γ s ≠ 0 := fun s h => by
    simp [γ, Prod.ext_iff, hr0.ne'] at h
    have := Real.cos_sq_add_sin_sq (2 * Real.pi * s)
    rw [h.1, h.2] at this
    norm_num at this
  have hγn : ∀ s, dist (γ s) 0 < e := fun s => by
    rw [dist_zero_right]
    refine lt_of_le_of_lt ?_ (by linarith : r < e)
    rw [norm_prod_le_iff]
    constructor <;> simp only [γ, Real.norm_eq_abs, abs_mul, abs_of_pos hr0] <;>
      exact mul_le_of_le_one_right hr0.le (by first | exact Real.abs_cos_le_one _ |
        exact Real.abs_sin_le_one _)
  have hratio : ∀ s, F (x₀ + γ s) / T (γ s) ∈ Complex.slitPlane := by
    intro s
    have hv := hTne _ (hγ0 s)
    have hb := hball (hγn s)
    rw [h0, sub_zero] at hb
    have hlt : ‖F (x₀ + γ s) / T (γ s) - 1‖ < 1 := by
      rw [div_sub_one hv, norm_div, div_lt_one (norm_pos_iff.2 hv)]
      refine hb.trans_lt ?_
      have h3 := hlow (γ s)
      rw [div_mul_eq_mul_div, one_mul, div_lt_iff₀ (by positivity)]
      nlinarith [norm_pos_iff.2 hv, hK0, (NNReal.coe_pos.2 hK0)]
    left
    have := (abs_le.1 (Complex.abs_re_le_norm (F (x₀ + γ s) / T (γ s) - 1))).1
    simp only [Complex.sub_re, Complex.one_re] at this
    linarith
  refine not_hasSqrtOn_of_half_period (u := T) (Y := range γ) hγ (mem_range_self) (fun s => ?_)
    (fun s => ?_) (fun s => hTne _ (hγ0 s)) ?_
  · simp [γ, mul_add, Real.cos_add_two_pi, Real.sin_add_two_pi]
  · rw [← map_neg]
    congr 1
    have he : 2 * Real.pi * (s + 1 / 2) = 2 * Real.pi * s + Real.pi := by ring
    simp only [γ, he, Real.cos_add_pi, Real.sin_add_pi, Prod.neg_mk, mul_neg]
  set q : ℝ × ℝ → ℂ := fun v => Complex.exp (Complex.log (F (x₀ + v) / T v) / 2)
  have hmem : ∀ v ∈ range γ, x₀ + v ∈ (A ∪ C) ∪ (B ∪ D) := by
    rintro _ ⟨s, rfl⟩
    exact hγmem s
  have hsq : (A ∪ C) ∪ (B ∪ D) ⊆ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := by
    rintro x ((h | h) | h | h) <;>
      exact ⟨⟨by linarith [h.1.1], by linarith [h.1.2]⟩, by linarith [h.2.1], by linarith [h.2.2]⟩
  have hadd : ContinuousOn (fun v => x₀ + v) (range γ) := (continuous_const.add continuous_id).continuousOn
  have hqc : ContinuousOn q (range γ) := by
    refine ((ContinuousOn.clog ((hF.comp hadd fun v hv => hsq (hmem v hv)).div
      T.continuous.continuousOn ?_) ?_).div_const 2).cexp
    · rintro _ ⟨s, rfl⟩
      exact hTne _ (hγ0 s)
    · rintro _ ⟨s, rfl⟩
      exact hratio s
  refine ⟨fun v => σ (x₀ + v) / q v, (hσ.1.comp hadd hmem).div hqc fun v _ => Complex.exp_ne_zero _,
    ?_⟩
  rintro _ ⟨s, rfl⟩
  have hF0 : F (x₀ + γ s) ≠ 0 := fun h => by
    have := hratio s
    rw [h, zero_div] at this
    exact Complex.zero_notMem_slitPlane this
  have hq2 : q (γ s) ^ 2 = F (x₀ + γ s) / T (γ s) := by
    rw [← Complex.exp_nat_mul]
    norm_num
    rw [show 2 * (Complex.log (F (x₀ + γ s) / T (γ s)) / 2) =
      Complex.log (F (x₀ + γ s) / T (γ s)) by ring,
      Complex.exp_log (Complex.slitPlane_ne_zero (hratio s))]
  rw [div_pow, hσ.2 _ (hmem _ (mem_range_self s)), hq2, div_div_cancel₀ hF0]

end SqrtSection
