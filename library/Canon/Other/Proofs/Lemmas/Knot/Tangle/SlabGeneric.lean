import Canon.Other.Proofs.Lemmas.Knot.Tangle.ProjectionReparam
import Canon.Other.Proofs.Lemmas.Knot.Tangle.SlabBand
import Canon.Other.Proofs.Lemmas.Knot.TangleReidemeister.EventSteps
import Canon.Other.Proofs.Lemmas.Knot.TangleReidemeister.GeneralPosition
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Straight slab bands have generic representatives

The tangle of a straight band is moved, away from the ends of its arcs and so little that the
field stays independent of the velocity, to one with a generic projection.
-/

noncomputable section

open scoped ContDiff
open Set Filter Topology Function

namespace Canon

private abbrev E := EuclideanSpace ℝ (Fin 3)

variable {n m a l : ℕ} {e : Fin a × Fin 2 ≃ Fin n ⊕ Fin m} {γ W : Fin a ⊕ Fin l → ℝ → E}

/-- Among members that are generic or at one of the three events one is generic. -/
theorem Tangle.Motion.exists_isGeneric_member {T : Tangle n m} (G : T.Motion)
    (hev : ∀ τ, ∀ hτ : τ ∈ Ioo (0 : ℝ) 1, (G.member (Ioo_subset_Icc_self hτ)).IsGeneric ∨
      (∃ x, G.IsCuspAt τ x) ∨ (∃ a b, G.IsTangencyAt τ a b) ∨ ∃ a, G.IsTripleAt τ a) :
    ∃ τ, ∃ hτ : τ ∈ Icc (0 : ℝ) 1, (G.member hτ).IsGeneric := by
  have key : ∀ U ∈ 𝓝 (1 / 2 : ℝ),
      (∀ u ∈ U, ∀ hu : u ∈ Icc (0 : ℝ) 1, u ≠ 1 / 2 → (G.member hu).IsGeneric) →
      ∃ τ, ∃ hτ : τ ∈ Icc (0 : ℝ) 1, (G.member hτ).IsGeneric := by
    intro U hU hg
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hU
    have hu : 1 / 2 + min (ε / 2) (1 / 4) ∈ Icc (0 : ℝ) 1 := by
      have := lt_min (half_pos hε) (by norm_num : (0 : ℝ) < 1 / 4)
      constructor <;> linarith [min_le_right (ε / 2) (1 / 4 : ℝ)]
    have hpos : 0 < min (ε / 2) (1 / 4 : ℝ) := lt_min (half_pos hε) (by norm_num)
    refine ⟨_, hu, hg _ (hball ?_) hu (by linarith)⟩
    rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos hpos]
    linarith [min_le_left (ε / 2) (1 / 4 : ℝ)]
  rcases hev (1 / 2) ⟨by norm_num, by norm_num⟩ with hg | ⟨x, hx⟩ | ⟨x, y, hx⟩ | ⟨x, hx⟩
  · exact ⟨1 / 2, _, hg⟩
  all_goals
    obtain ⟨U, hU, hg, -⟩ := hx.exists_nhds
    exact key U hU hg

/-- Curves admitted by the tangle of a straight band that equal those of the band near the ends of
the arcs and stay independent of its field make a straight band. -/
theorem IsStraightBand.of_admits (h : IsStraightBand e γ W) {γ' : Fin a ⊕ Fin l → ℝ → E}
    (hadm : h.tangle.Admits γ')
    (hind : ∀ c, ∀ t ∈ Icc (0 : ℝ) 1, LinearIndependent ℝ ![deriv (γ' c) t, W c t]) {δ : ℝ}
    (hδ : 0 < δ)
    (hnear : ∀ i t, t ≤ δ ∨ 1 - δ ≤ t → γ' (.inl i) t = γ (.inl i) t) :
    IsStraightBand e γ' W := by
  have hend : ∀ i (b : Fin 2), γ' (.inl i) ((b : ℕ) : ℝ) = γ (.inl i) ((b : ℕ) : ℝ) ∧
      γ' (.inl i) =ᶠ[𝓝 ((b : ℕ) : ℝ)] γ (.inl i) := by
    intro i b
    have hev : γ' (.inl i) =ᶠ[𝓝 ((b : ℕ) : ℝ)] γ (.inl i) := by
      filter_upwards [Metric.ball_mem_nhds _ hδ] with t ht
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at ht
      refine hnear i t ?_
      fin_cases b <;> simp at ht <;> [left; right] <;> linarith [ht.1, ht.2]
    exact ⟨hev.eq_of_nhds, hev⟩
  have hfr : ∀ i (t : ℝ), γ' (.inr i) (t + ((-⌊t⌋ : ℤ) : ℝ)) = γ' (.inr i) t := fun i t =>
    hadm.add_period (c := .inr i) trivial t
  have hdI : ∀ t : ℝ, t + ((-⌊t⌋ : ℤ) : ℝ) ∈ Icc (0 : ℝ) 1 := fun t => by
    rw [Int.cast_neg, ← sub_eq_add_neg, Int.self_sub_floor]
    exact ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
  have hcd : ∀ c, ContDiff ℝ ∞ (γ' c) := hadm.contDiff
  obtain ⟨η, hη, hstr⟩ := h.straight
  refine
    { smooth := fun c => (hcd c).contDiffOn
      smooth_field := h.smooth_field
      periodic := hadm.periodic
      periodic_field := h.periodic_field
      independent := fun c t ht => ?_
      eq_imp := fun c d s hs t ht he => ?_
      arc_mem_slab := hadm.arc_mem_slab
      circle_mem_slab := hadm.circle_mem_slab
      end_height := fun i b => by rw [(hend i b).1]; exact h.end_height i b
      bottom_strictMono := fun j k hjk => by
        simp only [(hend _ _).1]; exact h.bottom_strictMono hjk
      top_strictMono := fun j k hjk => by
        simp only [(hend _ _).1]; exact h.top_strictMono hjk
      transverse := fun i b => by
        rw [((hend i b).2.filter_mono nhdsWithin_le_nhds).derivWithin_eq (hend i b).1]
        exact h.transverse i b
      end_field := h.end_field
      contDiff := hcd
      contDiff_field := h.contDiff_field
      straight := ⟨min η δ, lt_min hη hδ, fun i b t ht => ?_⟩ }
  · rw [((hcd c).differentiable (by simp) t).derivWithin (uniqueDiffOn_slabTimes c t ht)]
    rcases c with i | i
    · exact hind _ t ht
    · have hd : deriv (γ' (.inr i)) (t + ((-⌊t⌋ : ℤ) : ℝ)) = deriv (γ' (.inr i)) t := by
        rw [← deriv_comp_add_const]
        exact congrArg (deriv · t) (funext fun u => hadm.add_period (c := .inr i) trivial u)
      have hW : W (.inr i) (t + ((-⌊t⌋ : ℤ) : ℝ)) = W (.inr i) t := by
        simpa using (h.periodic_field i).int_mul (-⌊t⌋) t
      rw [← hd, ← hW]
      exact hind _ _ (hdI t)
  · obtain ⟨p, hpI, hp, hp'⟩ : ∃ p, p ∈ Icc (0 : ℝ) 1 ∧ γ' c p = γ' c s ∧
        ∃ k : ℤ, h.tangle.IsPeriod c k ∧ p = s + k := by
      rcases c with i | i
      · exact ⟨s, hs, rfl, 0, Tangle.isPeriod_zero, by simp⟩
      · exact ⟨_, hdI s, hfr i s, -⌊s⌋, trivial, rfl⟩
    obtain ⟨q, hqI, hq, hq'⟩ : ∃ q, q ∈ Icc (0 : ℝ) 1 ∧ γ' d q = γ' d t ∧
        ∃ k : ℤ, h.tangle.IsPeriod d k ∧ q = t + k := by
      rcases d with i | i
      · exact ⟨t, ht, rfl, 0, Tangle.isPeriod_zero, by simp⟩
      · exact ⟨_, hdI t, hfr i t, -⌊t⌋, trivial, rfl⟩
    obtain ⟨rfl, k, hk, hqp⟩ := hadm.eq_imp c d p hpI q hqI (hp.trans (he.trans hq.symm))
    obtain ⟨k₁, hk₁, rfl⟩ := hp'
    obtain ⟨k₂, hk₂, rfl⟩ := hq'
    refine ⟨rfl, ?_⟩
    rcases c with i | i
    · simp only [show k = 0 from hk, show k₁ = 0 from hk₁, show k₂ = 0 from hk₂, Int.cast_zero,
        add_zero] at hqp
      exact .inl hqp.symm
    · exact .inr ⟨⟨i, rfl⟩, k₁ + k - k₂, by push_cast; linarith⟩
  · obtain ⟨h₁, h₂⟩ := hstr i b t (ht.trans_le (min_le_left _ _))
    refine ⟨?_, h₂⟩
    rw [hnear i t ?_, h₁]
    have := abs_lt.1 (ht.trans_le (min_le_right _ _))
    fin_cases b <;> simp at this <;> [left; right] <;> linarith [this.1, this.2]

/-- Every straight band is homotopic to a straight band with a generic projection. -/
theorem IsStraightBand.exists_generic (h : IsStraightBand e γ W) :
    ∃ (γ' W' : Fin a ⊕ Fin l → ℝ → E) (h' : IsStraightBand e γ' W'),
      SlabHomotopic e (γ, W) (γ', W') ∧ h'.tangle.IsGeneric := by
  have hadm : h.tangle.Admits γ := by
    have := h.tangle.admits_curve
    rwa [show h.tangle.curve = γ from funext fun c => by cases c <;> rfl] at this
  let H : h.tangle.Motion :=
    { curve := fun c p => γ c p.2
      contDiff := fun c => (h.contDiff c).comp contDiff_snd
      admits := fun _ _ => hadm
      fixed := ⟨1, one_pos, fun _ _ _ _ _ _ => rfl⟩ }
  obtain ⟨G, hends, hP, hev, δ, hδ, hsame⟩ := H.exists_perturbation
    (P := fun f => ∀ c, ∀ t ∈ Icc (0 : ℝ) 1, LinearIndependent ℝ ![deriv (f c) t, W c t])
    (fun u₀ _ Z L f hf => eventually_all.2 fun c =>
      eventually_forall_of_prod_nhdsWithin isCompact_Icc fun t ht => by
        have hlim : Tendsto (fun x : Z × ℝ => ![deriv (f x.1 c) x.2, W c x.2])
            (L ×ˢ 𝓝[Icc 0 1] t) (𝓝 ![deriv (γ c) t, W c t]) := by
          refine ((hf.tendsto_val ht tendsto_id).snd_nhds).matrixVecCons
            ((((h.contDiff_field c).continuous.tendsto t).mono_left nhdsWithin_le_nhds).comp
              tendsto_snd |>.matrixVecCons tendsto_const_nhds)
        refine hlim.eventually (isOpen_setOfPred_linearIndependent.mem_nhds ?_)
        have := h.independent c t (Icc_subset_slabTimes c ht)
        rwa [h.derivWithin_eq c (Icc_subset_slabTimes c ht)] at this)
  -- a generic time
  obtain ⟨τ, hτ, hgen⟩ := G.exists_isGeneric_member hev
  have hband : ∀ u ∈ Icc (0 : ℝ) 1, IsStraightBand e (fun c t => G.curve c (u, t)) W :=
    fun u hu => h.of_admits (G.admits u hu) (hP u hu) hδ fun i t ht => hsame i u t ht
  refine ⟨_, W, hband τ hτ, ?_, hgen⟩
  have hσI : ∀ u, τ * Real.smoothTransition u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨mul_nonneg hτ.1 (Real.smoothTransition.nonneg u),
      mul_le_one₀ hτ.2 (Real.smoothTransition.nonneg u) (Real.smoothTransition.le_one u)⟩
  refine ⟨fun c p => G.curve c (τ * Real.smoothTransition p.1, p.2), fun c p => W c p.2,
    ⟨fun c => ((G.contDiff c).comp ((contDiff_const.mul
        (Real.smoothTransition.contDiff.comp contDiff_fst)).prodMk contDiff_snd)).contDiffOn,
      fun c => ((h.contDiff_field c).comp contDiff_snd).contDiffOn,
      fun u => (hband _ (hσI u)).toIsSlabBand⟩, fun c t _ => ?_⟩
  simp [hends c 0 t (by simp), H, Real.smoothTransition.zero_of_nonpos,
    Real.smoothTransition.one_of_one_le]

namespace IsStraightBand

variable {n m a l : ℕ} {e : Fin a × Fin 2 ≃ Fin n ⊕ Fin m} {γ W : Fin a ⊕ Fin l → ℝ → E}

lemma tangle_curve (h : IsStraightBand e γ W) : h.tangle.curve = γ :=
  funext fun c => by cases c <;> rfl

/-- A generic straight band has an immersed front projection. -/
lemma frontProjection_deriv_ne_zero (h : IsStraightBand e γ W) (hg : h.tangle.IsGeneric)
    (c : Fin a ⊕ Fin l) {t : ℝ} (ht : t ∈ slabTimes c) : frontProjection (deriv (γ c) t) ≠ 0 := by
  obtain ⟨j, hj, hr⟩ := Tangle.exists_reduce_eq_add (T := h.tangle) c t
  have hd := hg.immersed c _ (Tangle.reduce_mem_domain
    (by cases c <;> exact ht))
  rw [hr, Tangle.deriv_shadow_add_period hj] at hd
  intro h0
  apply hd
  have hcur : h.tangle.curve c = γ c := by cases c <;> rfl
  have hs := ((EuclideanSpace.proj (0 : Fin 3)).prod (EuclideanSpace.proj (2 : Fin 3))
    ).hasFDerivAt.comp_hasDerivAt t ((h.contDiff c).differentiable (by simp) t).hasDerivAt
  show deriv (fun t => (h.tangle.curve c t 0, h.tangle.curve c t 2)) t = 0
  rw [hcur]
  exact hs.deriv.trans h0

end IsStraightBand

end Canon
