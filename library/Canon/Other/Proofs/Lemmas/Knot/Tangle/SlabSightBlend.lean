import Canon.Other.Proofs.Lemmas.Knot.Tangle.SlabBox
import Canon.Other.Proofs.Lemmas.Analysis.SmoothExtension
import Canon.Other.Proofs.Lemmas.Knot.Tangle.SlabField
import Canon.Other.Proofs.Lemmas.Knot.Tangle.SlabFramedPoints

/-!
# Turning fields towards the line of sight near levels

Where a slab band crosses levels transversally with horizontal fields in the half plane of the
ends, its fields can be turned towards the line of sight by any weight of the level supported
near them.

## Main definitions

* `Canon.sightBlend`, `Canon.IsSightLevel`

## Main results

* `Canon.IsSlabBand.eventually_sightBlend`
-/

noncomputable section

open scoped ContDiff
open Set Filter Topology Function

namespace Canon

private abbrev E := EuclideanSpace ℝ (Fin 3)

variable {n m a l : ℕ} {e : Fin a × Fin 2 ≃ Fin n ⊕ Fin m} {γ W : Fin a ⊕ Fin l → ℝ → E}

/-- A framed point with its vector moved towards the line of sight by a weight of the level. -/
def sightBlend (χ : ℝ → ℝ) (x : E × E) : E × E :=
  (x.1, (1 - χ (x.1 2)) • x.2 + χ (x.1 2) • sightVector)

/-- The curves cross the level `c` transversally, with horizontal fields in the half plane of the
ends. -/
def IsSightLevel (γ W : Fin a ⊕ Fin l → ℝ → E) (c : ℝ) : Prop :=
  ∀ d, ∀ t ∈ slabTimes d, γ d t 2 = c → derivWithin (γ d) (slabTimes d) t 2 ≠ 0 ∧
    W d t 2 = 0 ∧ W d t 1 < W d t 0

/-- The faces of a slab band are crossed in this way. -/
lemma IsSlabBand.isSightLevel (h : IsSlabBand e γ W) {c : ℝ} (hc : c = 0 ∨ c = 1) :
    IsSightLevel γ W c := by
  intro d t ht hz
  rcases d with i | i
  swap
  · have := h.circle_mem_slab i t
    rcases hc with rfl | rfl <;> linarith [this.1, this.2]
  rcases eq_endpoints_or_mem_Ioo_of_mem_Icc (show t ∈ Icc (0 : ℝ) 1 from ht) with rfl | rfl | ht'
  · refine ⟨fun h0 => ?_, by simpa using h.end_field i 0⟩
    have := h.transverse i 0
    simp [slabTimes] at h0
    simp [h0] at this
  · refine ⟨fun h0 => ?_, by simpa using h.end_field i 1⟩
    have := h.transverse i 1
    simp [slabTimes] at h0
    simp [h0] at this
  · have := h.arc_mem_slab i t ht'
    rcases hc with rfl | rfl <;> linarith [this.1, this.2]

/-- **The field turned towards the line of sight near levels.** Every weight of the level that is
supported close to such levels turns the field of a band by a homotopy. -/
theorem IsSlabBand.eventually_sightBlend (h : IsSlabBand e γ W) {S : Finset ℝ}
    (hs : ∀ c ∈ S, IsSightLevel γ W c) :
    ∀ᶠ w in 𝓝[>] (0 : ℝ), ∀ χ : ℝ → ℝ, ContDiff ℝ ∞ χ → (∀ z, χ z ∈ Icc (0 : ℝ) 1) →
      (∀ z ∈ Icc (0 : ℝ) 1, (∀ c ∈ S, w ≤ |z - c|) → χ z = 0) →
      ∃ W', IsSlabBand e γ W' ∧ SlabHomotopic e (γ, W) (γ, W') ∧
        slabFramedPoints γ W' = sightBlend χ '' slabFramedPoints γ W := by
  choose g hg hgγ hgd using fun d => h.exists_extension d
  choose V hV hVW using fun d =>
    exists_contDiff_eqOn_Icc one_pos ((h.smooth_field d).mono (Icc_subset_slabTimes d))
  -- near the level the segments to the line of sight miss the tangents
  have hloc : ∀ d, ∀ᶠ w in 𝓝 (0 : ℝ), ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      (∃ c ∈ S, |g d p.1 2 - c| ≤ w) →
        LinearIndependent ℝ ![deriv (g d) p.1, (1 - p.2) • V d p.1 + p.2 • sightVector] := by
    intro d
    refine (isCompact_Icc.prod isCompact_Icc).eventually_forall_of_forall_eventually
      fun p hp => ?_
    by_cases hz : g d p.1 2 ∈ S
    · have ht := Icc_subset_slabTimes d hp.1
      obtain ⟨h1, h2, h3⟩ := hs _ hz d p.1 ht (by rw [hgγ d ht])
      rw [← derivWithin_congr (hgγ d) (hgγ d ht), ((hg d).differentiable (by simp) _).derivWithin
        (uniqueDiffOn_slabTimes d _ ht)] at h1
      have hli : LinearIndependent ℝ
          ![deriv (g d) p.1, (1 - p.2) • V d p.1 + p.2 • sightVector] := by
        refine LinearIndependent.pair_iff.2 fun x y he => ?_
        have e0 := congrArg (fun v : E => v 0) he
        have e1 := congrArg (fun v : E => v 1) he
        have e2 := congrArg (fun v : E => v 2) he
        simp [hVW d hp.1, h2, sightVector] at e0 e1 e2
        have hx : x = 0 := e2.resolve_right h1
        subst hx
        refine ⟨rfl, by_contra fun hy => ?_⟩
        have f0 : (1 - p.2) * W d p.1 0 = 0 := mul_left_cancel₀ hy (by linarith)
        have f1 : (1 - p.2) * W d p.1 1 - p.2 = 0 := mul_left_cancel₀ hy (by linarith)
        rcases hp.2.2.lt_or_eq with hr | hr
        · have := mul_lt_mul_of_pos_left h3 (sub_pos.2 hr)
          linarith [hp.2.1]
        · rw [hr] at f1
          linarith
      have hcont : Continuous fun q : ℝ × (ℝ × ℝ) =>
          (![deriv (g d) q.2.1, (1 - q.2.2) • V d q.2.1 + q.2.2 • sightVector] : Fin 2 → E) := by
        have h1 : Continuous fun q : ℝ × (ℝ × ℝ) => deriv (g d) q.2.1 :=
          ((hg d).continuous_deriv (by simp)).comp (continuous_fst.comp continuous_snd)
        have h2 : Continuous fun q : ℝ × (ℝ × ℝ) =>
            (1 - q.2.2) • V d q.2.1 + q.2.2 • sightVector := by
          have := (hV d).continuous
          fun_prop
        refine continuous_pi fun i => ?_
        fin_cases i
        exacts [h1, h2]
      have hopen : IsOpen {v : Fin 2 → E | LinearIndependent ℝ v} :=
        isOpen_setOfPred_linearIndependent
      exact Filter.mem_of_superset ((hopen.preimage hcont).mem_nhds
        (show (0, p) ∈ _ from hli)) fun q hq _ => hq
    · have hc1 : ∀ c, Continuous fun q : ℝ × (ℝ × ℝ) => |g d q.2.1 2 - c| := fun c =>
        (((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp ((hg d).continuous.comp
          (continuous_fst.comp continuous_snd))).sub continuous_const).abs
      refine ((S.eventually_all).2 fun c hc => continuous_fst.continuousAt.eventually_lt
        (hc1 c).continuousAt (show (0 : ℝ) < |g d p.1 2 - c| from abs_pos.2
          (sub_ne_zero.2 fun e => hz (e ▸ hc)))).mono ?_
      rintro q hq ⟨c, hc, hle⟩
      exact absurd hle (not_le.2 (hq c hc))
  filter_upwards [(eventually_all.2 hloc).filter_mono nhdsWithin_le_nhds]
    with w hw χ hχ hχI hχ0
  have hred : ∀ d, ∀ t ∈ slabTimes d, ∃ t' ∈ Icc (0 : ℝ) 1, g d t' = γ d t ∧
      deriv (g d) t' = derivWithin (γ d) (slabTimes d) t ∧ V d t' = W d t := by
    intro d t ht
    rcases d with i | i
    · refine ⟨t, ht, hgγ _ ht, ?_, hVW _ ht⟩
      rw [← derivWithin_congr (hgγ (.inl i)) (hgγ _ ht),
        ((hg (.inl i)).differentiable (by simp) _).derivWithin
          (uniqueDiffOn_slabTimes (.inl i) _ ht)]
    · have hg' : g (.inr i) = γ (.inr i) := funext fun s => hgγ (.inr i) (mem_univ s)
      have hf : Int.fract t ∈ Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
      have hshift : ∀ {f : ℝ → E}, Periodic f 1 → f (Int.fract t) = f t := fun {f} hf' => by
        have := hf'.sub_int_mul_eq (x := t) ⌊t⌋
        rwa [mul_one] at this
      refine ⟨Int.fract t, hf, by rw [hg']; exact hshift (h.periodic i), ?_,
        (hVW _ hf).trans (hshift (h.periodic_field i))⟩
      rw [show slabTimes (.inr i : Fin a ⊕ Fin l) = univ from rfl, derivWithin_univ, hg']
      refine hshift fun s => ?_
      rw [← deriv_comp_add_const, show (fun x => γ (.inr i) (x + 1)) = γ (.inr i) from
        funext (h.periodic i)]
  set W' : Fin a ⊕ Fin l → ℝ → E := fun d t =>
    (1 - χ (γ d t 2)) • W d t + χ (γ d t 2) • sightVector
  have hseg : ∀ d, ∀ t ∈ slabTimes d, ∀ r ∈ Icc (0 : ℝ) 1,
      LinearIndependent ℝ ![derivWithin (γ d) (slabTimes d) t,
        (1 - r * χ (γ d t 2)) • W d t + (r * χ (γ d t 2)) • sightVector] := by
    intro d t ht r hr
    by_cases h0 : χ (γ d t 2) = 0
    · simpa [h0] using h.independent d t ht
    have hz : ∃ c ∈ S, |γ d t 2 - c| ≤ w := by
      by_contra hlt
      push Not at hlt
      refine h0 (hχ0 _ ?_ fun c hc => (hlt c hc).le)
      rcases d with i | i
      · rcases eq_endpoints_or_mem_Ioo_of_mem_Icc (show t ∈ Icc (0 : ℝ) 1 from ht) with
          rfl | rfl | ht'
        · have := h.end_height i 0
          simp only [Fin.val_zero, Nat.cast_zero] at this
          rw [this]
          rcases e (i, 0) with j | j <;> simp [tangleBoundaryPoint]
        · have := h.end_height i 1
          simp only [Fin.val_one, Nat.cast_one] at this
          rw [this]
          rcases e (i, 1) with j | j <;> simp [tangleBoundaryPoint]
        · exact Ioo_subset_Icc_self (h.arc_mem_slab i t ht')
      · exact Ioo_subset_Icc_self (h.circle_mem_slab i t)
    obtain ⟨t', ht', e1, e2, e3⟩ := hred d t ht
    have := hw d (t', r * χ (γ d t 2)) ⟨ht', mul_nonneg hr.1 (hχI _).1,
      mul_le_one₀ hr.2 (hχI _).1 (hχI _).2⟩ (by rwa [e1])
    rwa [e2, e3] at this
  have hsm : ∀ d, ContDiffOn ℝ ∞ (fun t => χ (γ d t 2)) (slabTimes d) := fun d =>
    hχ.comp_contDiffOn
      ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.comp_contDiffOn (h.smooth d))
  have hband : IsSlabBand e γ W' :=
    { h with
      smooth_field := fun d => ((contDiffOn_const.sub (hsm d)).smul (h.smooth_field d)).add
        ((hsm d).smul contDiffOn_const)
      periodic_field := fun i t => by simp only [W', h.periodic i t, h.periodic_field i t]
      independent := fun d t ht => by simpa [W'] using hseg d t ht 1 ⟨zero_le_one, le_rfl⟩
      end_field := fun i b => by
        obtain ⟨h2, h1⟩ := h.end_field i b
        obtain ⟨hx0, hx1⟩ := hχI (γ (.inl i) ((b : ℕ) : ℝ) 2)
        refine ⟨by simp [W', h2, sightVector], ?_⟩
        simp [W', sightVector]
        rcases hx1.lt_or_eq with hx | hx
        · nlinarith [mul_lt_mul_of_pos_left h1 (sub_pos.2 hx)]
        · rw [hx]; norm_num }
  refine ⟨W', hband, SlabHomotopic.of_fields h hband fun d t ht r hr => ?_, ?_⟩
  · refine (congrArg (fun v => LinearIndependent ℝ ![derivWithin (γ d) (slabTimes d) t, v])
      ?_).mpr (hseg d t ht r ⟨hr.1.le, hr.2.le⟩)
    simp only [W']
    module
  · ext x
    simp only [slabFramedPoints, mem_iUnion, mem_image]
    exact ⟨fun ⟨d, t, ht, he⟩ => ⟨_, ⟨d, t, ht, rfl⟩, he⟩,
      fun ⟨_, ⟨d, t, ht, rfl⟩, he⟩ => ⟨d, t, ht, he⟩⟩

end Canon
