import Canon.Other.Proofs.Lemmas.Knot.Tangle.SlabPiece

/-!
# A band with a thin layer at a face removed

For a small level at which the fields of a band are horizontal, the part of the band beyond the
level, stretched onto the slab, is a band homotopic to the whole: the ends of the arcs are cut
back along the levels.

## Main results

* `Canon.IsSlabBand.eventually_slabPiece_bottom`, `Canon.IsSlabBand.eventually_slabPiece_top`
-/

noncomputable section

open scoped ContDiff
open Set Filter Topology Function

namespace Canon

private abbrev E := EuclideanSpace ℝ (Fin 3)

variable {n m a l : ℕ} {e : Fin a × Fin 2 ≃ Fin n ⊕ Fin m} {γ W : Fin a ⊕ Fin l → ℝ → E}

/-- Times at which a band is cut back at small levels: at a bottom end the time of the level, at a
top end the end itself, the band near the bottom ends rising with fields in the half plane of the
ends that stay off the tangents when their vertical parts are reduced. -/
structure IsCutBack (e : Fin a × Fin 2 ≃ Fin n ⊕ Fin m) (γ W : Fin a ⊕ Fin l → ℝ → E)
    (σ : Fin a → Fin 2 → ℝ → ℝ) (η μ : ℝ) : Prop where
  eta_le : η ≤ 1 / 2
  mu_pos : 0 < μ
  mu_le : μ ≤ 1 / 2
  contDiff : ∀ i b, ContDiff ℝ ∞ (σ i b)
  map_zero : ∀ i b, σ i b 0 = 0
  top_eq : ∀ i b, (e (i, b)).isRight = true → ∀ z, σ i b z = 0
  mem_Icc : ∀ i b, ∀ z ∈ Icc (0 : ℝ) η, σ i b z ∈ Icc (0 : ℝ) (μ / 4)
  level_eq : ∀ i b, (e (i, b)).isRight = false → ∀ z ∈ Icc (0 : ℝ) η,
    γ (.inl i) (endTimeAt b (σ i b z)) 2 = z ∧
      ∀ s ∈ Ico (0 : ℝ) (σ i b z), γ (.inl i) (endTimeAt b s) 2 < z
  near : ∀ c, ∀ t ∈ slabTimes c, γ c t 2 ≤ η → ∃ i b, c = .inl i ∧
    (e (i, b)).isRight = false ∧ slabEndParam b t ≤ σ i b (γ c t 2)
  strictMono : ∀ z ∈ Icc (0 : ℝ) η, StrictMono fun j : Fin n =>
    γ (.inl (e.symm (.inl j)).1)
      (endTimeAt (e.symm (.inl j)).2 (σ (e.symm (.inl j)).1 (e.symm (.inl j)).2 z)) 0
  window : ∀ i b, (e (i, b)).isRight = false → ∀ s ∈ Icc (0 : ℝ) μ, ∀ s' ∈ Icc (0 : ℝ) μ,
    0 < endDir b * derivWithin (γ (.inl i)) (Icc 0 1) (endTimeAt b s) 2 ∧
    W (.inl i) (endTimeAt b s) 1 < W (.inl i) (endTimeAt b s) 0 ∧
    ∀ r ∈ Icc (0 : ℝ) 1, LinearIndependent ℝ ![derivWithin (γ (.inl i)) (Icc 0 1) (endTimeAt b s),
      W (.inl i) (endTimeAt b s) -
        (r * W (.inl i) (endTimeAt b s') 2) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)]

/-- The speed of the times of a band cut back at a level. -/
def cutBackSpeed (σ : Fin a → Fin 2 → ℝ → ℝ) : Fin a ⊕ Fin l → ℝ → ℝ :=
  Sum.elim (fun i z => 1 - σ i 0 z - σ i 1 z) fun _ _ => 1

/-- The times of a band cut back at a level. -/
def cutBackTime (σ : Fin a → Fin 2 → ℝ → ℝ) : Fin a ⊕ Fin l → ℝ × ℝ → ℝ :=
  Sum.elim (fun i p => σ i 0 p.1 + p.2 * (1 - σ i 0 p.1 - σ i 1 p.1)) fun _ p => p.2

/-- The curves above a level, stretched onto the slab. -/
def cutBackCurve (σ : Fin a → Fin 2 → ℝ → ℝ) (γ : Fin a ⊕ Fin l → ℝ → E) (c : Fin a ⊕ Fin l)
    (p : ℝ × ℝ) : E :=
  !₂[γ c (cutBackTime σ c p) 0, γ c (cutBackTime σ c p) 1,
    levelStretch p.1 1 (γ c (cutBackTime σ c p) 2)]

/-- What is taken from the vertical parts of the fields, to make them horizontal at the new
ends. -/
def cutBackDrop (σ : Fin a → Fin 2 → ℝ → ℝ) (μ : ℝ) (W : Fin a ⊕ Fin l → ℝ → E) :
    Fin a ⊕ Fin l → ℝ × ℝ → ℝ :=
  Sum.elim (fun i p =>
    ∑ b : Fin 2, shiftWeight μ 1 b p.2 * W (.inl i) (endTimeAt b (σ i b p.1)) 2) fun _ _ => 0

/-- The fields of a band cut back at a level. -/
def cutBackField (σ : Fin a → Fin 2 → ℝ → ℝ) (μ : ℝ) (W : Fin a ⊕ Fin l → ℝ → E)
    (c : Fin a ⊕ Fin l) (p : ℝ × ℝ) : E :=
  !₂[W c (cutBackTime σ c p) 0, W c (cutBackTime σ c p) 1,
    (1 - p.1)⁻¹ * (W c (cutBackTime σ c p) 2 - cutBackDrop σ μ W c p)]

/-- A smooth vector with its vertical part changed affinely and smoothly is smooth. -/
lemma contDiffOn_affineVertical {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {f : X → E}
    {A B : X → ℝ} {s : Set X} (hf : ContDiffOn ℝ ∞ f s) (hA : ContDiffOn ℝ ∞ A s)
    (hB : ContDiffOn ℝ ∞ B s) :
    ContDiffOn ℝ ∞ (fun x => !₂[f x 0, f x 1, A x * f x 2 + B x]) s := by
  have hk := fun k : Fin 3 => (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.comp_contDiffOn hf
  refine (contDiffOn_piLp 2).2 fun k => ?_
  fin_cases k
  exacts [hk 0, hk 1, (hA.mul (hk 2)).add hB]

/-- A rising direction and a horizontal field in the half plane of the ends stay so nearby, also
with the vertical part of the field reduced by a nearby one. -/
lemma eventually_endWindow {v w : ℝ → E} (hv : Continuous v) (hw : Continuous w) {d : ℝ}
    (h0 : 0 < d * v 0 2) (hlt : w 0 1 < w 0 0) (hw2 : w 0 2 = 0)
    (hli : LinearIndependent ℝ ![v 0, w 0]) :
    ∀ᶠ x in 𝓝 ((0 : ℝ), (0 : ℝ)), 0 < d * v x.1 2 ∧ w x.1 1 < w x.1 0 ∧ ∀ r ∈ Icc (0 : ℝ) 1,
      LinearIndependent ℝ
        ![v x.1, w x.1 - (r * w x.2 2) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)] := by
  have hk := fun k : Fin 3 => (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp hw
  have h1 : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < d * v t 2 ∧ w t 1 < w t 0 :=
    (continuousAt_const.eventually_lt (continuous_const.mul
      ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp hv)).continuousAt h0).and
      ((hk 1).continuousAt.eventually_lt (hk 0).continuousAt hlt)
  have hcont : Continuous fun y : (ℝ × ℝ) × ℝ => (![v y.1.1, w y.1.1 - (y.2 * w y.1.2 2) •
      EuclideanSpace.single (2 : Fin 3) (1 : ℝ)] : Fin 2 → E) := by
    have e1 : Continuous fun y : (ℝ × ℝ) × ℝ => v y.1.1 :=
      hv.comp (continuous_fst.comp continuous_fst)
    have e2 : Continuous fun y : (ℝ × ℝ) × ℝ => w y.1.1 :=
      hw.comp (continuous_fst.comp continuous_fst)
    have e3 : Continuous fun y : (ℝ × ℝ) × ℝ => w y.1.2 2 :=
      (hk 2).comp (continuous_snd.comp continuous_fst)
    fun_prop
  have hopen : IsOpen {v : Fin 2 → E | LinearIndependent ℝ v} :=
    isOpen_setOfPred_linearIndependent
  have h2 : ∀ᶠ x in 𝓝 ((0 : ℝ), (0 : ℝ)), ∀ r ∈ Icc (0 : ℝ) 1, LinearIndependent ℝ
      ![v x.1, w x.1 - (r * w x.2 2) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)] := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun r _ => ?_
    have h3 := (hopen.preimage hcont).mem_nhds (x := (((0 : ℝ), (0 : ℝ)), r))
      (show LinearIndependent ℝ ![v 0, w 0 - (r * w 0 2) •
        EuclideanSpace.single (2 : Fin 3) (1 : ℝ)] by
          rw [hw2, mul_zero, zero_smul, sub_zero]; exact hli)
    exact h3
  filter_upwards [(continuous_fst.tendsto ((0 : ℝ), (0 : ℝ))).eventually h1, h2] with x h1 h2
  exact ⟨h1.1, h1.2, h2⟩

namespace IsSlabBand

/-- Small levels are reached only near the bottom ends, at times given by smooth functions of the
level. -/
lemma exists_cutTimes (h : IsSlabBand e γ W) :
    ∃ η > (0 : ℝ), ∃ σ : Fin a → Fin 2 → ℝ → ℝ,
      (∀ i b, ContDiff ℝ ∞ (σ i b) ∧ σ i b 0 = 0) ∧
      (∀ i b, (e (i, b)).isRight = true → ∀ z, σ i b z = 0) ∧
      (∀ i b, (e (i, b)).isRight = false → ∀ z ∈ Icc (0 : ℝ) η, σ i b z ∈ Icc (0 : ℝ) 1 ∧
        γ (.inl i) (endTimeAt b (σ i b z)) 2 = z ∧
        ∀ s ∈ Ico (0 : ℝ) (σ i b z), γ (.inl i) (endTimeAt b s) 2 < z) ∧
      ∀ c, ∀ t ∈ slabTimes c, γ c t 2 ≤ η → ∃ i b, c = .inl i ∧ (e (i, b)).isRight = false ∧
        slabEndParam b t ≤ σ i b (γ c t 2) := by
  classical
  have hex : ∀ i b, ∃ a₀ > (0 : ℝ), ∃ σ H : ℝ → ℝ, ContDiff ℝ ∞ σ ∧ σ 0 = 0 ∧
      ((e (i, b)).isRight = true → ∀ z, σ z = 0) ∧
      ((e (i, b)).isRight = false → StrictMono H ∧ H 0 = 0 ∧ (∀ z, H (σ z) = z) ∧
        ∀ s ∈ Icc (0 : ℝ) a₀, H s = γ (.inl i) (endTimeAt b s) 2) := by
    intro i b
    rcases hp : e (i, b) with j | j
    · obtain ⟨a₀, ha₀, q, H, σ, -, -, -, hH, hH0, hσ, hHσ, hv⟩ := h.exists_levelInverse hp
      exact ⟨a₀, ha₀, σ, H, hσ, hH.injective ((hHσ 0).trans hH0.symm), fun hc => by simp at hc,
        fun _ => ⟨hH, hH0, hHσ, fun s hs => (hv s hs).1⟩⟩
    · exact ⟨1, one_pos, fun _ => 0, id, contDiff_const, rfl, fun _ _ => rfl,
        fun hc => by simp at hc⟩
  choose a₀ ha₀ σ H hσ hσ0 hright hleft using hex
  obtain ⟨η₀, hη₀, q, -, -, -, hmem⟩ := h.exists_endGraph
  obtain ⟨η, ⟨⟨hη, hη1⟩, hηη⟩, hηpos⟩ := ((((eventually_all.2 fun i => eventually_all.2 fun b =>
    show ∀ᶠ η in 𝓝 (0 : ℝ), (e (i, b)).isRight = false → η ≤ H i b (min (a₀ i b) (1 / 2)) from
      (em ((e (i, b)).isRight = false)).elim
        (fun hb => (eventually_le_nhds (by
          obtain ⟨hm, h0, -, -⟩ := hleft i b hb
          exact h0.symm.trans_lt (hm (lt_min (ha₀ i b) one_half_pos)))).mono fun _ hh _ => hh)
        fun hb => .of_forall fun _ hc => absurd hc hb).and
    (eventually_le_nhds (show (0 : ℝ) < 1 by norm_num))).and (eventually_le_nhds hη₀)
    ).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin : ∀ᶠ η : ℝ in 𝓝[>] 0, η ∈ Ioi 0) |>.exists
  have hbelow : ∀ i b, (e (i, b)).isRight = false → ∀ z ∈ Icc (0 : ℝ) η,
      σ i b z ∈ Icc 0 (min (a₀ i b) (1 / 2)) := by
    intro i b hb z hz
    obtain ⟨hm, h0, hHσ, -⟩ := hleft i b hb
    exact ⟨hm.le_iff_le.1 (by rw [h0, hHσ]; exact hz.1),
      hm.le_iff_le.1 (by rw [hHσ]; exact hz.2.trans (hη i b hb))⟩
  refine ⟨η, hηpos, σ, fun i b => ⟨hσ i b, hσ0 i b⟩, hright, fun i b hb z hz => ?_,
    fun c t ht hz => ?_⟩
  · obtain ⟨hm, -, hHσ, hv⟩ := hleft i b hb
    obtain ⟨h1, h2⟩ := hbelow i b hb z hz
    obtain ⟨h3, h4⟩ := le_min_iff.1 h2
    refine ⟨⟨h1, by linarith⟩, (hv _ ⟨h1, h3⟩).symm.trans (hHσ z), fun s hs => ?_⟩
    rw [← hv s ⟨hs.1, hs.2.le.trans h3⟩, ← hHσ z]
    exact hm hs.2
  · obtain ⟨j, hc, hhalf, hq⟩ := hmem c t ht (hz.trans hηη)
    set i := (e.symm (.inl j)).1
    set b := (e.symm (.inl j)).2
    have hb : (e (i, b)).isRight = false := by simp [i, b]
    refine ⟨i, b, hc, hb, ?_⟩
    set z := γ c t 2
    have hzI : z ∈ Icc (0 : ℝ) η := ⟨(h.apply_two_mem_Icc c ht).1, hz⟩
    obtain ⟨hm, -, hHσ, hv⟩ := hleft i b hb
    obtain ⟨h1, h2⟩ := hbelow i b hb z hzI
    obtain ⟨h3, h4⟩ := le_min_iff.1 h2
    have ht' : endTimeAt b (σ i b z) ∈ Icc (0 : ℝ) 1 := endTimeAt_mem_Icc ⟨h1, by linarith⟩
    have hz' : γ (.inl i) (endTimeAt b (σ i b z)) 2 = z := (hv _ ⟨h1, h3⟩).symm.trans (hHσ z)
    obtain ⟨j', hc', hhalf', hq'⟩ := hmem (.inl i) _ ht' (hz'.le.trans (hz.trans hηη))
    have hjj : j' = j := by
      refine Sum.inl_injective (α := Fin n) (β := Fin m) (e.symm.injective ?_)
      refine Prod.ext (Sum.inl_injective hc').symm (by_contra fun hne => ?_)
      have := slabEndParam_add_slabEndParam hne (endTimeAt b (σ i b z))
      rw [show slabEndParam (e.symm (.inl j)).2 (endTimeAt b (σ i b z)) = σ i b z from
        slabEndParam_endTimeAt b _] at this
      linarith
    rw [hjj, hz'] at hq'
    obtain ⟨-, he⟩ := h.eq_imp c (.inl i) t ht _ ht' (hq.trans hq'.symm)
    rcases he with he | ⟨⟨k, hk⟩, -⟩
    · rw [he]; simp
    · simp [hc, i] at hk

/-- A band has times at which it is cut back. -/
lemma exists_isCutBack (h : IsSlabBand e γ W) :
    ∃ η > (0 : ℝ), ∃ σ μ, IsCutBack e γ W σ η μ := by
  classical
  obtain ⟨η, hη, σ, hσ, hright, hleft, hmem⟩ := h.exists_cutTimes
  choose g hg hgγ hgd using fun d => h.exists_extension d
  choose V hV hVW using fun d =>
    exists_contDiff_eqOn_Icc one_pos ((h.smooth_field d).mono (Icc_subset_slabTimes d))
  have hbI : ∀ b : Fin 2, ((b : ℕ) : ℝ) ∈ Icc (0 : ℝ) 1 := fun b => by fin_cases b <;> simp
  have he0 : ∀ b, endTimeAt b 0 = ((b : ℕ) : ℝ) := fun b => by simp [endTimeAt]
  have hd : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1,
      derivWithin (γ (.inl i)) (Icc 0 1) t = deriv (g (.inl i)) t := fun i t ht => by
    rw [derivWithin_congr (s := Icc (0 : ℝ) 1) (f := g (.inl i))
      (fun r (hr : r ∈ Icc (0 : ℝ) 1) => (hgγ (.inl i) hr).symm) (hgγ (.inl i) ht).symm]
    exact ((hg _).differentiable (by simp) t).derivWithin (uniqueDiffOn_Icc_zero_one t ht)
  -- near the bottom ends: rising, in the half plane, the reduced fields off the tangents
  have hend : ∀ i b, ∀ᶠ x in 𝓝 ((0 : ℝ), (0 : ℝ)), (e (i, b)).isRight = false →
      0 < endDir b * deriv (g (.inl i)) (endTimeAt b x.1) 2 ∧
      V (.inl i) (endTimeAt b x.1) 1 < V (.inl i) (endTimeAt b x.1) 0 ∧
      ∀ r ∈ Icc (0 : ℝ) 1, LinearIndependent ℝ ![deriv (g (.inl i)) (endTimeAt b x.1),
        V (.inl i) (endTimeAt b x.1) -
          (r * V (.inl i) (endTimeAt b x.2) 2) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)] := by
    intro i b
    cases hb : (e (i, b)).isRight
    swap
    · exact .of_forall fun _ hc => by simp at hc
    obtain ⟨hW2, hW01⟩ := h.end_field i b
    have hind := h.independent (.inl i) ((b : ℕ) : ℝ) (hbI b)
    rw [show derivWithin (γ (.inl i)) (slabTimes (.inl i : Fin a ⊕ Fin l)) _ = _ from
      hd i _ (hbI b)] at hind
    have hpos : 0 < endDir b * deriv (g (.inl i)) (endTimeAt b 0) 2 := by
      have := h.transverse i b
      rw [hd i _ (hbI b)] at this
      rcases hp : e (i, b) with j | j <;> simp [hp] at hb
      simpa [he0, hp, faceSign] using this
    refine (eventually_endWindow (v := fun t => deriv (g (.inl i)) (endTimeAt b t))
      (w := fun t => V (.inl i) (endTimeAt b t))
      (((hg _).continuous_deriv (by simp)).comp (contDiff_endTimeAt b).continuous)
      ((hV _).continuous.comp (contDiff_endTimeAt b).continuous) hpos ?_ ?_ ?_).mono
        fun x hx _ => hx
    · simpa [he0, hVW (.inl i) (hbI b)] using hW01
    · simpa [he0, hVW (.inl i) (hbI b)] using hW2
    · simpa [he0, hVW (.inl i) (hbI b)] using hind
  obtain ⟨ρ, hρ, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    (eventually_all.2 fun i => eventually_all.2 fun b => hend i b)
  obtain ⟨μ, hμ, hμρ, hμ1⟩ : ∃ μ > (0 : ℝ), μ ≤ ρ ∧ μ ≤ 1 / 2 :=
    ⟨min ρ (1 / 2), lt_min hρ one_half_pos, min_le_left _ _, min_le_right _ _⟩
  have hsmall : ∀ᶠ z in 𝓝 (0 : ℝ), ∀ i b, σ i b z < μ / 4 := eventually_all.2 fun i =>
    eventually_all.2 fun b => (hσ i b).1.continuous.continuousAt.eventually_lt continuousAt_const
      (by rw [(hσ i b).2]; linarith)
  have hmono : ∀ᶠ z in 𝓝 (0 : ℝ), ∀ j k : Fin n, j < k →
      g (.inl (e.symm (.inl j)).1) (endTimeAt (e.symm (.inl j)).2
          (σ (e.symm (.inl j)).1 (e.symm (.inl j)).2 z)) 0 <
        g (.inl (e.symm (.inl k)).1) (endTimeAt (e.symm (.inl k)).2
          (σ (e.symm (.inl k)).1 (e.symm (.inl k)).2 z)) 0 := by
    refine eventually_all.2 fun j => eventually_all.2 fun k => ?_
    by_cases hjk : j < k
    swap
    · exact .of_forall fun _ hc => absurd hc hjk
    have hc : ∀ i b, Continuous fun z => g (.inl i) (endTimeAt b (σ i b z)) 0 := fun i b =>
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.comp ((hg _).continuous.comp
        ((contDiff_endTimeAt b).continuous.comp (hσ i b).1.continuous))
    refine ((hc _ _).continuousAt.eventually_lt (hc _ _).continuousAt ?_).mono fun _ hh _ => hh
    simp only [(hσ _ _).2, he0, hgγ _ (Icc_subset_slabTimes _ (hbI _))]
    exact h.bottom_strictMono hjk
  obtain ⟨η', hη', hball'⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    ((hsmall.and hmono).and (eventually_le_nhds (lt_min hη one_half_pos)))
  obtain ⟨ζ, hζ, hζη', hζη, hζ1⟩ : ∃ ζ > (0 : ℝ), ζ ≤ η' ∧ ζ ≤ η ∧ ζ ≤ 1 / 2 :=
    ⟨min η' (min η (1 / 2)), lt_min hη' (lt_min hη one_half_pos), min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  have hin : ∀ z ∈ Icc (0 : ℝ) ζ, z ∈ Metric.closedBall (0 : ℝ) η' := fun z hz => by
    simpa [abs_of_nonneg hz.1] using hz.2.trans hζη'
  have hmem' : ∀ z ∈ Icc (0 : ℝ) ζ, z ∈ Icc (0 : ℝ) η := fun z hz => ⟨hz.1, hz.2.trans hζη⟩
  have hσI : ∀ i b, ∀ z ∈ Icc (0 : ℝ) ζ, σ i b z ∈ Icc (0 : ℝ) (μ / 4) := fun i b z hz => by
    refine ⟨?_, ((hball' (hin z hz)).1.1 i b).le⟩
    cases hb : (e (i, b)).isRight
    · exact (hleft i b hb z (hmem' z hz)).1.1
    · rw [hright i b hb]
  refine ⟨ζ, hζ, σ, μ, ⟨hζ1, hμ, hμ1, fun i b => (hσ i b).1, fun i b => (hσ i b).2, hright, hσI,
    fun i b hb z hz => (hleft i b hb z (hmem' z hz)).2, fun c t ht hz =>
      hmem c t ht (hz.trans hζη), fun z hz j k hjk => ?_, fun i b hb s hs s' hs' => ?_⟩⟩
  · have hT : ∀ j, endTimeAt (e.symm (.inl j)).2
        (σ (e.symm (.inl j)).1 (e.symm (.inl j)).2 z) ∈ Icc (0 : ℝ) 1 := fun j =>
      endTimeAt_mem_Icc ⟨(hσI _ _ z hz).1, by linarith [(hσI (e.symm (.inl j)).1
        (e.symm (.inl j)).2 z hz).2]⟩
    simpa only [hgγ _ (Icc_subset_slabTimes _ (hT _))] using (hball' (hin z hz)).1.2 j k hjk
  · have hT : ∀ r ∈ Icc (0 : ℝ) μ, endTimeAt b r ∈ Icc (0 : ℝ) 1 := fun r hr =>
      endTimeAt_mem_Icc ⟨hr.1, by linarith [hr.2]⟩
    rw [hd i _ (hT s hs), ← hVW (.inl i) (hT s hs), ← hVW (.inl i) (hT s' hs')]
    refine hball (?_ : ((s, s') : ℝ × ℝ) ∈ Metric.closedBall _ ρ) i b hb
    simp [Prod.dist_eq, abs_of_nonneg hs.1, abs_of_nonneg hs'.1, hs.2.trans hμρ,
      hs'.2.trans hμρ]

end IsSlabBand

namespace IsCutBack

variable {σ : Fin a → Fin 2 → ℝ → ℝ} {η μ z : ℝ}

lemma speed_pos (hcb : IsCutBack e γ W σ η μ) (hz : z ∈ Icc (0 : ℝ) η) (c : Fin a ⊕ Fin l) :
    0 < cutBackSpeed σ c z ∧ cutBackSpeed σ c z ≤ 1 := by
  rcases c with i | i
  · obtain ⟨h1, h2⟩ := hcb.mem_Icc i 0 z hz
    obtain ⟨h3, h4⟩ := hcb.mem_Icc i 1 z hz
    constructor <;> simp only [cutBackSpeed, Sum.elim_inl] <;> linarith [hcb.mu_le]
  · simp [cutBackSpeed]

lemma endParam_time (σ : Fin a → Fin 2 → ℝ → ℝ) (i : Fin a) (b : Fin 2) (t z : ℝ) :
    slabEndParam b (cutBackTime σ (.inl i : Fin a ⊕ Fin l) (z, t)) =
      σ i b z + slabEndParam b t * cutBackSpeed σ (.inl i : Fin a ⊕ Fin l) z := by
  fin_cases b <;> simp [cutBackTime, cutBackSpeed, slabEndParam, endDir]
  ring

lemma time_end (σ : Fin a → Fin 2 → ℝ → ℝ) (i : Fin a) (b : Fin 2) (z : ℝ) :
    cutBackTime σ (.inl i : Fin a ⊕ Fin l) (z, ((b : ℕ) : ℝ)) = endTimeAt b (σ i b z) := by
  fin_cases b <;> simp [cutBackTime, endTimeAt, endDir]
  ring

lemma time_mem (hcb : IsCutBack e γ W σ η μ) (hz : z ∈ Icc (0 : ℝ) η) (c : Fin a ⊕ Fin l)
    {t : ℝ} (ht : t ∈ slabTimes c) : cutBackTime σ c (z, t) ∈ slabTimes c := by
  rcases c with i | i
  swap
  · exact mem_univ _
  have e0 := endParam_time (l := l) σ i 0 t z
  have e1 := endParam_time (l := l) σ i 1 t z
  have := mul_nonneg (slabEndParam_mem_Icc (b := 0) ht).1 (hcb.speed_pos hz (.inl i)).1.le
  have := mul_nonneg (slabEndParam_mem_Icc (b := 1) ht).1 (hcb.speed_pos hz (.inl i)).1.le
  have := (hcb.mem_Icc i 0 z hz).1
  have := (hcb.mem_Icc i 1 z hz).1
  simp [slabEndParam, endDir] at e0 e1
  norm_num at e1
  constructor <;> simp [slabEndParam, endDir] at * <;> linarith

lemma hasDerivAt_time (σ : Fin a → Fin 2 → ℝ → ℝ) (c : Fin a ⊕ Fin l) (z t : ℝ) :
    HasDerivAt (fun t => cutBackTime σ c (z, t)) (cutBackSpeed σ c z) t := by
  rcases c with i | i
  · simpa [cutBackTime, cutBackSpeed] using
      ((hasDerivAt_id' t).mul_const (1 - σ i 0 z - σ i 1 z)).const_add (σ i 0 z)
  · exact hasDerivAt_id' t

lemma contDiff_time (hcb : IsCutBack e γ W σ η μ) (c : Fin a ⊕ Fin l) :
    ContDiff ℝ ∞ (cutBackTime σ c) := by
  rcases c with i | i
  · exact ((hcb.contDiff i 0).comp contDiff_fst).add (contDiff_snd.mul
      (((contDiff_const.sub (hcb.contDiff i 0)).sub (hcb.contDiff i 1)).comp contDiff_fst))
  · exact contDiff_snd

lemma endTime_mem (hcb : IsCutBack e γ W σ η μ) (hz : z ∈ Icc (0 : ℝ) η) (i : Fin a) (b : Fin 2) :
    endTimeAt b (σ i b z) ∈ Icc (0 : ℝ) 1 :=
  endTimeAt_mem_Icc ⟨(hcb.mem_Icc i b z hz).1,
    by linarith [(hcb.mem_Icc i b z hz).2, hcb.mu_le]⟩

lemma drop_end (hcb : IsCutBack e γ W σ η μ) (i : Fin a) (b : Fin 2) (z : ℝ) :
    cutBackDrop σ μ W (.inl i) (z, ((b : ℕ) : ℝ)) = W (.inl i) (endTimeAt b (σ i b z)) 2 := by
  simp only [cutBackDrop, Sum.elim_inl]
  rw [Finset.sum_eq_single b (fun b' _ hne => ?_) (by simp),
    shiftWeight_eq hcb.mu_pos (by simp; linarith [hcb.mu_pos]), one_mul]
  have := slabEndParam_add_slabEndParam hne ((b : ℕ) : ℝ)
  simp at this
  rw [shiftWeight_eq_zero hcb.mu_pos (by linarith [hcb.mu_le]), zero_mul]

/-- A band cut back at a small level, stretched, is a band. -/
theorem isSlabBand (hcb : IsCutBack e γ W σ η μ) (h : IsSlabBand e γ W)
    (hz : z ∈ Icc (0 : ℝ) η) :
    IsSlabBand e (fun c t => cutBackCurve σ γ c (z, t))
      fun c t => cutBackField σ μ W c (z, t) := by
  have hd1 : 0 < 1 - z := by linarith [hz.2, hcb.eta_le]
  have hτ : ∀ c, MapsTo (fun t => cutBackTime σ c (z, t)) (slabTimes c) (slabTimes c) :=
    fun c _ ht => hcb.time_mem hz c ht
  have hτs : ∀ c, ContDiff ℝ ∞ fun t => cutBackTime σ c (z, t) := fun c =>
    (hcb.contDiff_time c).comp (contDiff_const.prodMk contDiff_id)
  have hder : ∀ c, ∀ t ∈ slabTimes c,
      derivWithin (fun t => cutBackCurve σ γ c (z, t)) (slabTimes c) t =
        cutBackSpeed σ c z • !₂[derivWithin (γ c) (slabTimes c) (cutBackTime σ c (z, t)) 0,
          derivWithin (γ c) (slabTimes c) (cutBackTime σ c (z, t)) 1,
          (1 - z)⁻¹ * derivWithin (γ c) (slabTimes c) (cutBackTime σ c (z, t)) 2] := by
    intro c t ht
    let M : E →L[ℝ] E := ContinuousLinearMap.id ℝ E + ((1 - z)⁻¹ - 1) •
      (EuclideanSpace.proj (2 : Fin 3)).smulRight (EuclideanSpace.single 2 (1 : ℝ))
    have hM : ∀ v, M v = !₂[v 0, v 1, (1 - z)⁻¹ * v 2] := fun v => by
      ext r
      fin_cases r <;> simp [M]
      ring
    have h1 := ((h.smooth c).differentiableOn (by simp) _ (hτ c ht)).hasDerivWithinAt.scomp t
      (hasDerivAt_time σ c z t).hasDerivWithinAt (hτ c)
    have h2 := (M.hasFDerivAt.comp_hasDerivWithinAt t h1).add_const
      ((-z * (1 - z)⁻¹) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
    rw [map_smul, hM] at h2
    refine (h2.congr_of_mem (fun r _ => ?_) ht).derivWithin (uniqueDiffOn_slabTimes c t ht)
    ext k
    fin_cases k <;> simp [cutBackCurve, hM, levelStretch]
  have hinj : ∀ (x y : ℝ) (v w : E),
      x • !₂[v 0, v 1, (1 - z)⁻¹ * v 2] + y • !₂[w 0, w 1, (1 - z)⁻¹ * w 2] = 0 →
        x • v + y • w = 0 := fun x y v w he => by
    have := fun k => congrArg (fun u : E => u k) he
    ext k
    fin_cases k
    · simpa using this 0
    · simpa using this 1
    · have h2 : (1 - z)⁻¹ * (x * v 2 + y * w 2) = 0 := by
        have := this 2
        simp at this
        linarith
      simpa using (mul_eq_zero.1 h2).resolve_left (inv_ne_zero hd1.ne')
  exact
  { smooth := fun c => by
      exact (contDiffOn_affineVertical ((h.smooth c).comp (hτs c).contDiffOn (hτ c))
        (contDiffOn_const (c := (1 - z)⁻¹)) (contDiffOn_const (c := -z * (1 - z)⁻¹)) :)
    smooth_field := fun c => by
      have hdr : ContDiff ℝ ∞ fun t => cutBackDrop σ μ W c (z, t) := by
        rcases c with i | i
        · simp only [cutBackDrop, Sum.elim_inl]
          exact ContDiff.sum fun b _ => (contDiff_shiftWeight μ 1 b).mul contDiff_const
        · exact contDiff_const
      refine (contDiffOn_affineVertical ((h.smooth_field c).comp (hτs c).contDiffOn (hτ c))
        (contDiffOn_const (c := (1 - z)⁻¹)) (hdr.contDiffOn.neg.const_smul (1 - z)⁻¹)).congr
          fun t _ => ?_
      simp only [cutBackField, comp_apply, smul_eq_mul]
      ext k
      fin_cases k <;> simp
      ring
    periodic := fun i t => by
      simp [cutBackCurve, cutBackTime, h.periodic i t]
    periodic_field := fun i t => by
      simp [cutBackField, cutBackTime, cutBackDrop, h.periodic_field i t]
    independent := fun c t ht => by
      rw [hder c t ht]
      suffices hli : LinearIndependent ℝ
          ![derivWithin (γ c) (slabTimes c) (cutBackTime σ c (z, t)),
            W c (cutBackTime σ c (z, t)) -
              cutBackDrop σ μ W c (z, t) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)] by
        refine LinearIndependent.pair_iff.2 fun x y hxy => ?_
        have := LinearIndependent.pair_iff.1 hli (x * cutBackSpeed σ c z) y (hinj _ _ _ _ (by
          rw [← smul_smul]
          simpa [cutBackField] using hxy))
        exact ⟨(mul_eq_zero.1 this.1).resolve_right (hcb.speed_pos hz c).1.ne', this.2⟩
      have hbase := h.independent c _ (hτ c ht)
      rcases c with i | i
      swap
      · simpa [cutBackDrop] using hbase
      by_cases hb : ∀ b, μ / 2 ≤ slabEndParam b t
      · simpa [cutBackDrop, fun b => shiftWeight_eq_zero (r := 1) hcb.mu_pos (hb b)] using hbase
      push Not at hb
      obtain ⟨b, hb⟩ := hb
      have hc : cutBackDrop σ μ W (.inl i) (z, t) =
          shiftWeight μ 1 b t * W (.inl i) (endTimeAt b (σ i b z)) 2 := by
        simp only [cutBackDrop, Sum.elim_inl]
        refine Finset.sum_eq_single b (fun b' _ hne => ?_) (by simp)
        rw [shiftWeight_eq_zero hcb.mu_pos
          (by linarith [slabEndParam_add_slabEndParam hne t, hcb.mu_le]), zero_mul]
      cases hbr : (e (i, b)).isRight
      swap
      · have h0 : W (.inl i) (endTimeAt b (σ i b z)) 2 = 0 := by
          simpa [hcb.top_eq i b hbr, endTimeAt] using (h.end_field i b).1
        simpa [hc, h0] using hbase
      obtain ⟨hσ0, hσ1⟩ := hcb.mem_Icc i b z hz
      have hp := slabEndParam_mem_Icc (b := b) (show t ∈ Icc (0 : ℝ) 1 from ht)
      obtain ⟨-, -, h3⟩ := hcb.window i b hbr
        (slabEndParam b (cutBackTime σ (.inl i : Fin a ⊕ Fin l) (z, t)))
        ⟨(slabEndParam_mem_Icc (hτ (.inl i) ht)).1, by
          rw [endParam_time]
          linarith [mul_le_of_le_one_right hp.1 (hcb.speed_pos hz (.inl i)).2, hcb.mu_pos]⟩
        (σ i b z) ⟨hσ0, by linarith [hcb.mu_pos]⟩
      have h4 := h3 (shiftWeight μ 1 b t) ⟨by simp [shiftWeight, Real.smoothTransition.nonneg],
        by simp [shiftWeight, Real.smoothTransition.le_one]⟩
      rw [endTimeAt_slabEndParam] at h4
      rwa [hc]
    eq_imp := fun c d r hr t ht he => by
      have hk := fun k => congrArg (fun u : E => u k) he
      have hγ : γ c (cutBackTime σ c (z, r)) = γ d (cutBackTime σ d (z, t)) := by
        ext k
        fin_cases k
        · simpa [cutBackCurve] using hk 0
        · simpa [cutBackCurve] using hk 1
        · simpa [cutBackCurve, levelStretch, hd1.ne'] using hk 2
      obtain ⟨rfl, hrt⟩ := h.eq_imp c d _ (hτ c hr) _ (hτ d ht) hγ
      refine ⟨rfl, ?_⟩
      rcases c with i | i
      · rcases hrt with hrt | ⟨⟨j, hj⟩, -⟩
        · have := (hcb.speed_pos hz (.inl i)).1
          simp [cutBackSpeed] at this
          simp [cutBackTime] at hrt
          exact .inl (hrt.resolve_right (by linarith))
        · simp at hj
      · exact hrt
    arc_mem_slab := fun i t ht => by
      have hτ' := hτ (.inl i) (Ioo_subset_Icc_self ht)
      have hsp := (hcb.speed_pos hz (.inl i)).1
      have hpos : ∀ b, σ i b z <
          slabEndParam b (cutBackTime σ (.inl i : Fin a ⊕ Fin l) (z, t)) := fun b => by
        rw [endParam_time, lt_add_iff_pos_right]
        refine mul_pos ?_ hsp
        fin_cases b <;> norm_num [slabEndParam, endDir, ht.1, ht.2]
      have hlo : z < γ (.inl i) (cutBackTime σ (.inl i : Fin a ⊕ Fin l) (z, t)) 2 := by
        by_contra hle
        push Not at hle
        obtain ⟨i', b, hi, hb, hp⟩ := hcb.near _ _ hτ' (hle.trans hz.2)
        obtain rfl := Sum.inl_injective hi
        have hI := (h.apply_two_mem_Icc _ hτ').1
        obtain ⟨hl, -⟩ := hcb.level_eq i b hb _ ⟨hI, hle.trans hz.2⟩
        obtain ⟨-, hbel⟩ := hcb.level_eq i b hb z hz
        refine not_lt.2 hp (lt_of_le_of_lt ?_ (hpos b))
        by_contra hlt
        push Not at hlt
        have := (hcb.level_eq i b hb _ ⟨hI, hle.trans hz.2⟩).2 (σ i b z)
          ⟨(hcb.mem_Icc i b z hz).1, hlt⟩
        rw [(hcb.level_eq i b hb z hz).1] at this
        linarith
      have hτo : cutBackTime σ (.inl i : Fin a ⊕ Fin l) (z, t) ∈ Ioo (0 : ℝ) 1 := by
        have h0 := hpos 0
        have h1 := hpos 1
        simp [slabEndParam, endDir] at h0 h1
        norm_num at h1
        constructor <;> linarith [(hcb.mem_Icc i 0 z hz).1, (hcb.mem_Icc i 1 z hz).1]
      have hhi := (h.arc_mem_slab i _ hτo).2
      simp only [cutBackCurve, PiLp.toLp_apply, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons, levelStretch_eq, mem_Ioo, lt_div_iff₀ hd1, div_lt_one hd1]
      constructor <;> linarith
    circle_mem_slab := fun i t => by
      have hlo : z < γ (.inr i) t 2 := by
        by_contra hle
        push Not at hle
        obtain ⟨i', b, hi, -⟩ := hcb.near (.inr i) t (mem_univ t) (hle.trans hz.2)
        simp at hi
      have hhi := (h.circle_mem_slab i t).2
      simp only [cutBackCurve, cutBackTime, Sum.elim_inr, PiLp.toLp_apply, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons, levelStretch_eq, mem_Ioo, lt_div_iff₀ hd1,
        div_lt_one hd1]
      constructor <;> linarith
    end_height := fun i b => by
      cases hb : (e (i, b)).isRight
      · simp [cutBackCurve, time_end, (hcb.level_eq i b hb z hz).1, levelStretch_eq,
          tangleBoundaryPoint_two, hb]
      · have := h.end_height i b
        simp [tangleBoundaryPoint_two, hb] at this
        simp [cutBackCurve, time_end, hcb.top_eq i b hb, endTimeAt, this, levelStretch_eq,
          tangleBoundaryPoint_two, hb, hd1.ne']
    bottom_strictMono := fun j j' hjj => by
      simpa [cutBackCurve, time_end] using hcb.strictMono z hz hjj
    top_strictMono := fun j j' hjj => by
      have hr : ∀ j : Fin m, (e ((e.symm (.inr j)).1, (e.symm (.inr j)).2)).isRight = true :=
        fun j => by simp
      simpa [cutBackCurve, time_end, hcb.top_eq _ _ (hr _), endTimeAt] using h.top_strictMono hjj
    transverse := fun i b => by
      have hbI : ((b : ℕ) : ℝ) ∈ Icc (0 : ℝ) 1 := by fin_cases b <;> simp
      rw [show derivWithin (fun t => cutBackCurve σ γ (.inl i) (z, t)) (Icc 0 1) ((b : ℕ) : ℝ) = _
        from hder (.inl i) _ hbI, time_end]
      obtain ⟨hσ0, hσ1⟩ := hcb.mem_Icc i b z hz
      have hkey : 0 < faceSign (e (i, b)) *
          (endDir b * derivWithin (γ (.inl i)) (Icc 0 1) (endTimeAt b (σ i b z)) 2) := by
        cases hb : (e (i, b)).isRight
        · have := (hcb.window i b hb (σ i b z) ⟨hσ0, by linarith [hcb.mu_pos]⟩ (σ i b z)
            ⟨hσ0, by linarith [hcb.mu_pos]⟩).1
          rcases hp : e (i, b) with j | j <;> simp [hp] at hb
          simpa [hp, faceSign] using this
        · simpa [hcb.top_eq i b hb, endTimeAt] using h.transverse i b
      have := mul_pos (mul_pos (hcb.speed_pos hz (.inl i)).1 (inv_pos.2 hd1)) hkey
      simp [slabTimes]
      nlinarith
    end_field := fun i b => by
      obtain ⟨hσ0, hσ1⟩ := hcb.mem_Icc i b z hz
      simp only [cutBackField, time_end, hcb.drop_end]
      refine ⟨by simp, ?_⟩
      cases hb : (e (i, b)).isRight
      · simpa using (hcb.window i b hb (σ i b z) ⟨hσ0, by linarith [hcb.mu_pos]⟩ (σ i b z)
          ⟨hσ0, by linarith [hcb.mu_pos]⟩).2.1
      · simpa [hcb.top_eq i b hb, endTimeAt] using (h.end_field i b).2 }

end IsCutBack

/-- A thin layer at the bottom, at whose level the fields are horizontal, removed. -/
theorem IsSlabBand.eventually_slabPiece_bottom (h : IsSlabBand e γ W) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), (∀ c, ∀ t ∈ slabTimes c, γ c t 2 = δ → W c t 2 = 0) →
      ∃ γ' W', IsSlabPiece δ 1 (slabFramedPoints γ W) e γ' W' ∧
        SlabHomotopic e (γ, W) (γ', W') := by
  obtain ⟨η, hη, σ, μ, hcb⟩ := h.exists_isCutBack
  filter_upwards [Ioo_mem_nhdsGT hη] with δ hδ hflat
  have hδI : δ ∈ Icc (0 : ℝ) η := ⟨hδ.1.le, hδ.2.le⟩
  set u : ℝ → ℝ := fun r => Real.smoothTransition r * δ with hu
  have huI : ∀ r, u r ∈ Icc (0 : ℝ) η := fun r =>
    ⟨mul_nonneg (Real.smoothTransition.nonneg r) hδ.1.le,
      (mul_le_of_le_one_left hδ.1.le (Real.smoothTransition.le_one r)).trans hδ.2.le⟩
  have hus : ContDiff ℝ ∞ fun p : ℝ × ℝ => u p.1 :=
    (Real.smoothTransition.contDiff.mul contDiff_const).comp contDiff_fst
  have hu1 : ∀ p : ℝ × ℝ, 1 - u p.1 ≠ 0 := fun p => by linarith [(huI p.1).2, hcb.eta_le]
  have hP : ContDiff ℝ ∞ fun p : ℝ × ℝ => (u p.1, p.2) := hus.prodMk contDiff_snd
  have hmaps : ∀ c, MapsTo (fun p : ℝ × ℝ => cutBackTime σ c (u p.1, p.2))
      (univ ×ˢ slabTimes c) (slabTimes c) := fun c p hp => hcb.time_mem (huI p.1) c hp.2
  have hk : ContDiff ℝ ∞ fun p : ℝ × ℝ => (1 - u p.1)⁻¹ := (contDiff_const.sub hus).inv hu1
  have hfam : IsSlabFamily e (fun c p => cutBackCurve σ γ c (u p.1, p.2))
      fun c p => cutBackField σ μ W c (u p.1, p.2) := by
    refine ⟨fun c => ?_, fun c => ?_, fun r => hcb.isSlabBand h (huI r)⟩
    · exact (contDiffOn_affineVertical
        ((h.smooth c).comp ((hcb.contDiff_time c).comp hP).contDiffOn (hmaps c))
        hk.contDiffOn (hus.neg.mul hk).contDiffOn :)
    · have hdr : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => cutBackDrop σ μ W c (u p.1, p.2))
          (univ ×ˢ slabTimes c) := by
        rcases c with i | i
        · simp only [cutBackDrop, Sum.elim_inl]
          exact ContDiffOn.sum fun b _ =>
            (((contDiff_shiftWeight μ 1 b).comp contDiff_snd).contDiffOn).mul
              ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.comp_contDiffOn
                ((h.smooth_field (.inl i)).comp
                  ((contDiff_endTimeAt b).comp ((hcb.contDiff i b).comp hus)).contDiffOn
                  fun p _ => hcb.endTime_mem (huI p.1) i b))
        · exact contDiffOn_const
      refine (contDiffOn_affineVertical
        ((h.smooth_field c).comp ((hcb.contDiff_time c).comp hP).contDiffOn (hmaps c))
        hk.contDiffOn (hk.contDiffOn.mul hdr.neg)).congr fun p _ => ?_
      simp only [cutBackField, comp_apply]
      ext k
      fin_cases k <;> simp
      ring
  set γ' : Fin a ⊕ Fin l → ℝ → E := fun c t => cutBackCurve σ γ c (δ, t)
  set W' : Fin a ⊕ Fin l → ℝ → E := fun c t => cutBackField σ μ W c (δ, t)
  have hdrop : ∀ {z : ℝ}, z ∈ Icc (0 : ℝ) η →
      (∀ i b, (e (i, b)).isRight = false → W (.inl i) (endTimeAt b (σ i b z)) 2 = 0) →
      ∀ c t, cutBackDrop σ μ W c (z, t) = 0 := fun {z} hz h0 c t => by
    rcases c with i | i
    swap
    · rfl
    simp only [cutBackDrop, Sum.elim_inl]
    refine Finset.sum_eq_zero fun b _ => ?_
    cases hb : (e (i, b)).isRight
    · simp [h0 i b hb]
    · have := (h.end_field i b).1
      simp [hcb.top_eq i b hb, endTimeAt, this]
  have hd0 : ∀ c t, cutBackDrop σ μ W c (δ, t) = 0 := hdrop hδI fun i b hb =>
    hflat (.inl i) _ (hcb.endTime_mem hδI i b) (hcb.level_eq i b hb δ hδI).1
  have hpt : ∀ c t, (γ' c t, W' c t) = Canon.levelPoint (levelStretch δ 1)
      (γ c (cutBackTime σ c (δ, t)), W c (cutBackTime σ c (δ, t))) := fun c t => by
    simp [γ', W', cutBackCurve, cutBackField, Canon.levelPoint, hd0, deriv_levelStretch]
  refine ⟨γ', W', ⟨hcb.isSlabBand h hδI, ?_⟩, _, _, hfam, fun c t ht => ?_⟩
  · ext x
    rw [mem_slabFramedPoints]
    constructor
    · rintro ⟨c, t, ht, rfl⟩
      have hb := (hcb.isSlabBand h hδI).apply_two_mem_Icc c ht
      rw [hpt]
      refine mem_slabPiece (mem_slabFramedPoints.2 ⟨c, _, hcb.time_mem hδI c ht, rfl⟩) ?_
      exact (levelStretch_mem_Icc (by linarith [hδI.2, hcb.eta_le])).1
        (by simpa [cutBackCurve] using hb)
    · rintro ⟨y, ⟨hy, hyI⟩, rfl⟩
      obtain ⟨c, s, hs, rfl⟩ := mem_slabFramedPoints.1 hy
      rcases c with i | i
      swap
      · exact ⟨.inr i, s, hs, hpt (.inr i) s⟩
      have hsp := (hcb.speed_pos hδI (.inl i)).1
      have hge : ∀ b, σ i b δ ≤ slabEndParam b s := fun b => by
        cases hb : (e (i, b)).isRight
        · by_contra hlt
          push Not at hlt
          have := (hcb.level_eq i b hb δ hδI).2 _ ⟨(slabEndParam_mem_Icc hs).1, hlt⟩
          rw [endTimeAt_slabEndParam] at this
          linarith [hyI.1]
        · rw [hcb.top_eq i b hb]; exact (slabEndParam_mem_Icc hs).1
      refine ⟨.inl i, (s - σ i 0 δ) / cutBackSpeed σ (.inl i : Fin a ⊕ Fin l) δ, ?_, ?_⟩
      · have h0 := hge 0
        have h1 := hge 1
        simp [slabEndParam, endDir] at h0 h1
        norm_num at h1
        refine ⟨div_nonneg (by linarith) hsp.le, (div_le_one hsp).2 ?_⟩
        simp only [cutBackSpeed, Sum.elim_inl]
        linarith
      · rw [hpt]
        have : cutBackTime σ (.inl i : Fin a ⊕ Fin l)
            (δ, (s - σ i 0 δ) / cutBackSpeed σ (.inl i : Fin a ⊕ Fin l) δ) = s := by
          simp only [cutBackSpeed, Sum.elim_inl] at hsp
          simp [cutBackTime, cutBackSpeed, div_mul_cancel₀ _ hsp.ne']
        rw [this]
  · have h0 : u 0 = 0 := by simp [u]
    have h1 : u 1 = δ := by simp [u]
    have hz0 : ∀ c t, cutBackDrop σ μ W c (0, t) = 0 :=
      hdrop ⟨le_rfl, hη.le⟩ fun i b _ => by
        simpa [hcb.map_zero, endTimeAt] using (h.end_field i b).1
    have ht0 : cutBackTime σ c (0, t) = t := by
      rcases c with i | i <;> simp [cutBackTime, hcb.map_zero]
    refine ⟨⟨?_, ?_⟩, by simp [h1, γ'], by simp [h1, W']⟩ <;> ext k <;> fin_cases k <;>
      simp [cutBackCurve, cutBackField, h0, ht0, hz0, levelStretch]

/-- A thin layer at the top, at whose level the fields are horizontal, removed. -/
theorem IsSlabBand.eventually_slabPiece_top (h : IsSlabBand e γ W) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), (∀ c, ∀ t ∈ slabTimes c, γ c t 2 = 1 - δ → W c t 2 = 0) →
      ∃ γ' W', IsSlabPiece 0 (1 - δ) (slabFramedPoints γ W) e γ' W' ∧
        SlabHomotopic e (γ, W) (γ', W') := by
  filter_upwards [h.flip.eventually_slabPiece_bottom, Ioo_mem_nhdsGT one_pos] with δ hb hδ hflat
  obtain ⟨γ', W', hp, hom⟩ := hb fun c t ht hz => by
    have := hflat c t ht (by simp [flipCurve] at hz; linarith)
    simp [flipField, this]
  have he : (e.trans (Equiv.sumComm _ _)).trans (Equiv.sumComm _ _) = e :=
    Equiv.ext fun p => by simp
  have hom' := hom.flip
  rw [he, flipCurve_flipCurve, flipField_flipField] at hom'
  have hband := hp.band.flip
  rw [he] at hband
  refine ⟨flipCurve γ', flipField W', ⟨hband, ?_⟩, hom'⟩
  rw [slabFramedPoints_flip, hp.framedPoints_eq, slabFramedPoints_flip]
  set F : E × E → E × E := fun x => (slabFlip x.1, slabFlipLinear x.2)
  have hF : ∀ x, F (F x) = x := fun x =>
    Prod.ext (slabFlip_slabFlip _) (slabFlipLinear_slabFlipLinear _)
  have key : ∀ x : E × E, F (Canon.levelPoint (levelStretch δ 1) (F x)) =
      Canon.levelPoint (levelStretch 0 (1 - δ)) x := fun x => by
    have h0 : 1 - δ ≠ 0 := by linarith [hδ.2]
    refine Prod.ext ?_ ?_ <;> ext k <;> fin_cases k <;>
      simp [F, Canon.levelPoint, levelStretch_eq, deriv_levelStretch]
    field_simp
    ring
  have hlev : ∀ x : E × E, (F x).1 2 = 1 - x.1 2 := fun x => by simp [F]
  ext y
  constructor
  · rintro ⟨_, ⟨_, ⟨⟨x, hx, rfl⟩, hz⟩, rfl⟩, rfl⟩
    rw [show F (Canon.levelPoint (levelStretch δ 1) (F x)) = _ from key x]
    simp only [mem_ofPred_eq, hlev] at hz
    exact mem_slabPiece hx ⟨by linarith [hz.2], by linarith [hz.1]⟩
  · rintro ⟨x, ⟨hx, hz⟩, rfl⟩
    refine ⟨_, mem_slabPiece ⟨x, hx, rfl⟩ (show (F x).1 2 ∈ Icc δ 1 from ?_), key x⟩
    rw [hlev]
    exact ⟨by linarith [hz.2], by linarith [hz.1]⟩

end Canon
