import Canon.Other.Proofs.Lemmas.Knot.Tangle.SlabCapLayer

/-!
# Layers between two levels

Graphs over the levels with a gap in their first coordinates and an arc in the gap with both ends
on one level give a layer with one turn, once the levels between this one and another are
stretched onto the slab, the first going to the bottom. The conditions on the graphs hold near a
level as soon as they hold there.

## Main definitions

* `Canon.IsGapGraphs`, `Canon.stretchPath`, `Canon.stretchGraph`, `Canon.stretchField`

## Main results

* `Canon.eventually_isGapGraphs`
* `Canon.IsGapGraphs.isCapLayer`
-/

noncomputable section

open scoped ContDiff
open Set Function Filter Topology

namespace Canon

private abbrev E := EuclideanSpace ℝ (Fin 3)

variable {n : ℕ} {i : Fin (n + 1)} {Q V : Fin n → ℝ → E} {u w a b : ℝ}

/-- Graphs over the levels, with fields, that for levels in `s` are ordered by the first
coordinate, have the gap `i` around `[u, w]` and fields whose horizontal parts along the tangents
are in the half plane of the ends. -/
structure IsGapGraphs (i : Fin (n + 1)) (Q V : Fin n → ℝ → E) (u w : ℝ) (s : Set ℝ) : Prop where
  contDiff : ∀ j, ContDiff ℝ ∞ (Q j)
  contDiff_field : ∀ j, ContDiff ℝ ∞ (V j)
  apply_two : ∀ j z, Q j z 2 = z
  strictMono : ∀ z ∈ s, StrictMono fun j => Q j z 0
  lt_gap : ∀ z ∈ s, ∀ j : Fin n, (j : ℕ) < i → Q j z 0 < u
  gap_lt : ∀ z ∈ s, ∀ j : Fin n, ¬ (j : ℕ) < i → w < Q j z 0
  half_plane : ∀ z ∈ s, ∀ j,
    V j z 1 - V j z 2 * deriv (Q j) z 1 < V j z 0 - V j z 2 * deriv (Q j) z 0

/-- Fewer levels. -/
lemma IsGapGraphs.mono {s s' : Set ℝ} (h : IsGapGraphs i Q V u w s) (hs : s' ⊆ s) :
    IsGapGraphs i Q V u w s' :=
  { h with
    strictMono := fun z hz => h.strictMono z (hs hz)
    lt_gap := fun z hz => h.lt_gap z (hs hz)
    gap_lt := fun z hz => h.gap_lt z (hs hz)
    half_plane := fun z hz => h.half_plane z (hs hz) }

/-- Graphs with a gap and horizontal fields in the half plane of the ends at a level have them
near it. -/
theorem eventually_isGapGraphs {c : ℝ} (hQ : ∀ j, ContDiff ℝ ∞ (Q j))
    (hV : ∀ j, ContDiff ℝ ∞ (V j)) (hQ2 : ∀ j z, Q j z 2 = z)
    (hord : StrictMono fun j => Q j c 0) (hl : ∀ j : Fin n, (j : ℕ) < i → Q j c 0 < u)
    (hr : ∀ j : Fin n, ¬ (j : ℕ) < i → w < Q j c 0)
    (hend : ∀ j, V j c 2 = 0 ∧ V j c 1 < V j c 0) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), IsGapGraphs i Q V u w (Icc (c - δ) (c + δ)) := by
  have hc : ∀ j (r : Fin 3), Continuous fun z => Q j z r := fun j r =>
    (PiLp.continuous_apply 2 _ r).comp (hQ j).continuous
  have hv : ∀ j (r : Fin 3), Continuous fun z => V j z r := fun j r =>
    (PiLp.continuous_apply 2 _ r).comp (hV j).continuous
  have hd : ∀ j (r : Fin 3), Continuous fun z => deriv (Q j) z r := fun j r =>
    (PiLp.continuous_apply 2 _ r).comp ((hQ j).continuous_deriv (by simp))
  have h1 : ∀ᶠ z in 𝓝 c, ∀ j k : Fin n, j < k → Q j z 0 < Q k z 0 :=
    eventually_all.2 fun j => eventually_all.2 fun k => by
      by_cases hjk : j < k
      · exact ((hc j 0).continuousAt.eventually_lt (hc k 0).continuousAt (hord hjk)).mono
          fun z hz _ => hz
      · exact .of_forall fun _ h => absurd h hjk
  have h2 : ∀ᶠ z in 𝓝 c, ∀ j : Fin n, ((j : ℕ) < i → Q j z 0 < u) ∧
      (¬ (j : ℕ) < i → w < Q j z 0) := eventually_all.2 fun j => by
    by_cases hj : (j : ℕ) < i
    · exact ((hc j 0).continuousAt.eventually_lt continuousAt_const (hl j hj)).mono
        fun z hz => ⟨fun _ => hz, fun h => absurd hj h⟩
    · exact (continuousAt_const.eventually_lt (hc j 0).continuousAt (hr j hj)).mono
        fun z hz => ⟨fun h => absurd h hj, fun _ => hz⟩
  have h3 : ∀ᶠ z in 𝓝 c, ∀ j, V j z 1 - V j z 2 * deriv (Q j) z 1 <
      V j z 0 - V j z 2 * deriv (Q j) z 0 := eventually_all.2 fun j =>
    ((hv j 1).sub ((hv j 2).mul (hd j 1))).continuousAt.eventually_lt
      ((hv j 0).sub ((hv j 2).mul (hd j 0))).continuousAt (by simp [(hend j).1, (hend j).2])
  obtain ⟨r, hr0, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (h1.and (h2.and h3))
  filter_upwards [Ioo_mem_nhdsGT hr0] with δ hδ
  have hmem : ∀ z ∈ Icc (c - δ) (c + δ), z ∈ Metric.closedBall c r := fun z hz => by
    rw [Real.closedBall_eq_Icc]
    exact ⟨by linarith [hz.1, hδ.2], by linarith [hz.2, hδ.2]⟩
  exact ⟨hQ, hV, hQ2, fun z hz j k hjk => (hball (hmem z hz)).1 j k hjk,
    fun z hz j => ((hball (hmem z hz)).2.1 j).1, fun z hz j => ((hball (hmem z hz)).2.1 j).2,
    fun z hz => (hball (hmem z hz)).2.2⟩

/-- A point with the levels stretched, `a` going to `0` and `b` to `1`. -/
def stretchPath (a b : ℝ) (g : ℝ → E) (t : ℝ) : E := !₂[g t 0, g t 1, (g t 2 - a) / (b - a)]

/-- Graphs over the stretched levels. -/
def stretchGraph (a b : ℝ) (Q : Fin n → ℝ → E) (j : Fin n) (z : ℝ) : E :=
  stretchPath a b (Q j) (a + (b - a) * z)

/-- Fields over the stretched levels. -/
def stretchField (a b : ℝ) (V : Fin n → ℝ → E) (j : Fin n) (z : ℝ) : E :=
  !₂[V j (a + (b - a) * z) 0, V j (a + (b - a) * z) 1, V j (a + (b - a) * z) 2 / (b - a)]

/-- The levels between two levels. -/
lemma image_stretch (hab : a ≠ b) : (fun z => a + (b - a) * z) '' Icc (0 : ℝ) 1 = uIcc a b := by
  have hne : b - a ≠ 0 := sub_ne_zero.2 hab.symm
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩
    rcases le_total a b with h | h
    · rw [uIcc_of_le h]; constructor <;> nlinarith [hz.1, hz.2]
    · rw [uIcc_of_ge h]; constructor <;> nlinarith [hz.1, hz.2]
  · intro hx
    refine ⟨(x - a) / (b - a), ?_, by field_simp; ring⟩
    rcases lt_or_gt_of_ne hab with h | h
    · rw [uIcc_of_le h.le] at hx
      rw [mem_Icc, le_div_iff₀ (sub_pos.2 h), div_le_iff₀ (sub_pos.2 h)]
      constructor <;> linarith [hx.1, hx.2]
    · rw [uIcc_of_ge h.le] at hx
      rw [mem_Icc, le_div_iff_of_neg (sub_neg.2 h), div_le_iff_of_neg (sub_neg.2 h)]
      constructor <;> linarith [hx.1, hx.2]

/-- The velocity of a stretched curve. -/
lemma derivWithin_stretchPath {g : ℝ → E} (hg : ContDiffOn ℝ ∞ g (Icc 0 1)) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    derivWithin (stretchPath a b g) (Icc 0 1) t = !₂[derivWithin g (Icc 0 1) t 0,
      derivWithin g (Icc 0 1) t 1, derivWithin g (Icc 0 1) t 2 / (b - a)] := by
  have hd := (hg.differentiableOn (by simp) t ht).hasDerivWithinAt
  have hu := uniqueDiffOn_Icc_zero_one t ht
  have hs : ContDiffOn ℝ ∞ (stretchPath a b g) (Icc 0 1) := (contDiffOn_piLp 2).2 fun r => by
    fin_cases r <;> simp [stretchPath]
    exacts [(EuclideanSpace.proj (0 : Fin 3)).contDiff.comp_contDiffOn hg,
      (EuclideanSpace.proj (1 : Fin 3)).contDiff.comp_contDiffOn hg,
      (((EuclideanSpace.proj (2 : Fin 3)).contDiff.comp_contDiffOn hg).sub
        contDiffOn_const).div_const _]
  have hd' := (hs.differentiableOn (by simp) t ht).hasDerivWithinAt
  ext r
  have hr := (EuclideanSpace.proj (𝕜 := ℝ) r).hasFDerivAt.comp_hasDerivWithinAt t hd'
  have hp : ∀ r' : Fin 3, HasDerivWithinAt (fun s => g s r') (derivWithin g (Icc 0 1) t r')
      (Icc 0 1) t := fun r' =>
    (EuclideanSpace.proj (𝕜 := ℝ) r').hasFDerivAt.comp_hasDerivWithinAt t hd
  refine hu.eq_deriv _ hr ?_
  fin_cases r
  · simpa [stretchPath, Function.comp_def] using hp 0
  · simpa [stretchPath, Function.comp_def] using hp 1
  · simpa [stretchPath, Function.comp_def] using ((hp 2).sub_const a).div_const (b - a)

/-- A stretched curve is smooth. -/
lemma contDiffOn_stretchPath {g : ℝ → E} {s : Set ℝ} (hg : ContDiffOn ℝ ∞ g s) :
    ContDiffOn ℝ ∞ (stretchPath a b g) s := (contDiffOn_piLp 2).2 fun r => by
  fin_cases r <;> simp [stretchPath]
  exacts [(EuclideanSpace.proj (0 : Fin 3)).contDiff.comp_contDiffOn hg,
    (EuclideanSpace.proj (1 : Fin 3)).contDiff.comp_contDiffOn hg,
    (((EuclideanSpace.proj (2 : Fin 3)).contDiff.comp_contDiffOn hg).sub
      contDiffOn_const).div_const _]

/-- The stretched fields are horizontal at the stretched faces. -/
lemma stretchField_end (hVa : ∀ j, V j a 2 = 0) (hVb : ∀ j, V j b 2 = 0) (j : Fin n)
    (c : Fin 2) : stretchField a b V j ((c : ℕ) : ℝ) 2 = 0 := by
  fin_cases c <;> simp [stretchField, hVa, hVb]

/-- A curve that leaves a level into one side with velocity across the levels does it towards
that side. -/
lemma transverse_of_level {g : ℝ → E} (hg : ContDiffOn ℝ ∞ g (Icc 0 1))
    (hlev : ∀ t ∈ Ioo (0 : ℝ) 1, (g t 2 - a) / (b - a) ∈ Ioo (0 : ℝ) 1)
    (hend : ∀ c : Fin 2, g ((c : ℕ) : ℝ) 2 = a) (c : Fin 2)
    (hne : derivWithin g (Icc (0 : ℝ) 1) ((c : ℕ) : ℝ) 2 / (b - a) ≠ 0) :
    0 < endDir c * (derivWithin g (Icc (0 : ℝ) 1) ((c : ℕ) : ℝ) 2 / (b - a)) := by
  set t₀ : ℝ := ((c : ℕ) : ℝ)
  have hI : t₀ ∈ Icc (0 : ℝ) 1 := by fin_cases c <;> simp [t₀]
  set f : ℝ → ℝ := fun t => endDir c * ((g t 2 - a) / (b - a))
  have hf : HasDerivWithinAt f (endDir c * (derivWithin g (Icc (0 : ℝ) 1) t₀ 2 / (b - a)))
      (Ioo 0 1) t₀ :=
    (((((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.comp_hasDerivWithinAt t₀
      (hg.differentiableOn (by simp) t₀ hI).hasDerivWithinAt).sub_const a).div_const
        (b - a)).const_mul (endDir c)).mono Ioo_subset_Icc_self
  have hnot : t₀ ∉ Ioo (0 : ℝ) 1 := by fin_cases c <;> simp [t₀]
  rw [hasDerivWithinAt_iff_tendsto_slope' hnot] at hf
  have : (𝓝[Ioo (0 : ℝ) 1] t₀).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.1 (by rwa [closure_Ioo (zero_ne_one' ℝ)])
  refine lt_of_le_of_ne (ge_of_tendsto hf (eventually_nhdsWithin_of_forall fun t ht => ?_))
    (mul_ne_zero (by fin_cases c <;> norm_num [endDir]) hne).symm
  have hpos := (hlev t ht).1
  rw [slope_def_field]
  simp only [f, t₀, hend c, sub_self, zero_div, mul_zero, sub_zero]
  fin_cases c
  · simpa [endDir] using div_nonneg hpos.le ht.1.le
  · simp only [endDir, Nat.cast_one]
    exact div_nonneg_iff.2 (.inr ⟨by linarith, by linarith [ht.2]⟩)

namespace IsGapGraphs

variable (h : IsGapGraphs i Q V u w (uIcc a b))
include h

lemma contDiff_stretchGraph (j : Fin n) : ContDiff ℝ ∞ (stretchGraph a b Q j) := by
  have := (contDiffOn_univ.1 (contDiffOn_stretchPath (a := a) (b := b) (s := univ)
    (h.contDiff j).contDiffOn)).comp
    ((contDiff_const (c := a)).add ((contDiff_const (c := b - a)).mul contDiff_id))
  exact this

lemma contDiff_stretchField (j : Fin n) : ContDiff ℝ ∞ (stretchField a b V j) :=
  (contDiff_piLp 2).2 fun r => by
    have hV := (h.contDiff_field j).comp
      ((contDiff_const (c := a)).add ((contDiff_const (c := b - a)).mul contDiff_id))
    fin_cases r <;> simp [stretchField]
    exacts [(EuclideanSpace.proj (0 : Fin 3)).contDiff.comp hV,
      (EuclideanSpace.proj (1 : Fin 3)).contDiff.comp hV,
      ((EuclideanSpace.proj (2 : Fin 3)).contDiff.comp hV).div_const _]

/-- The stretched fields stay in the half plane of the ends. -/
lemma stretchField_half (hab : a ≠ b) (j : Fin n) {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) :
    stretchField a b V j z 1 - stretchField a b V j z 2 * deriv (stretchGraph a b Q j) z 1 <
      stretchField a b V j z 0 - stretchField a b V j z 2 * deriv (stretchGraph a b Q j) z 0 := by
  have hne : b - a ≠ 0 := sub_ne_zero.2 hab.symm
  have hy : a + (b - a) * z ∈ uIcc a b := image_stretch hab ▸ mem_image_of_mem _ hz
  have hd : ∀ r : Fin 3, r ≠ 2 →
      deriv (stretchGraph a b Q j) z r = (b - a) * deriv (Q j) (a + (b - a) * z) r := by
    intro r hr
    have hq := ((EuclideanSpace.proj (𝕜 := ℝ) r).hasFDerivAt.comp_hasDerivAt (a + (b - a) * z)
      ((h.contDiff j).differentiable (by simp) _).hasDerivAt).comp z
      (((hasDerivAt_id z).const_mul (b - a)).const_add a)
    have hs := (EuclideanSpace.proj (𝕜 := ℝ) r).hasFDerivAt.comp_hasDerivAt z
      ((h.contDiff_stretchGraph j).differentiable (by simp) z).hasDerivAt
    refine (hs.unique (hq.congr_of_eventuallyEq (.of_forall fun y => ?_))).trans ?_
    · fin_cases r <;> simp [stretchGraph, stretchPath] at hr ⊢
    · simp [mul_comm]
  rw [hd 0 (by decide), hd 1 (by decide)]
  have := h.half_plane _ hy j
  simp [stretchField]
  field_simp
  linarith

/-- **A layer between two levels.** Stretched, the graphs and an arc in their gap with both ends
at the level `a` are a layer with one turn. -/
theorem isCapLayer (hab : a ≠ b) {g : ℝ → E} (hg : ContDiffOn ℝ ∞ g (Icc 0 1))
    (hinj : InjOn (fun t => (g t 0, g t 2)) (Icc 0 1))
    (himm : ∀ t ∈ Icc (0 : ℝ) 1, frontProjection (derivWithin g (Icc 0 1) t) ≠ 0)
    (hgap : ∀ t ∈ Icc (0 : ℝ) 1, g t 0 ∈ Icc u w)
    (hlev : ∀ t ∈ Ioo (0 : ℝ) 1, (g t 2 - a) / (b - a) ∈ Ioo (0 : ℝ) 1)
    (hend : ∀ c : Fin 2, g ((c : ℕ) : ℝ) 2 = a)
    (htr : ∀ c : Fin 2, derivWithin g (Icc (0 : ℝ) 1) ((c : ℕ) : ℝ) 2 ≠ 0) :
    IsCapLayer i (stretchGraph a b Q) (stretchPath a b g) := by
  have hne : b - a ≠ 0 := sub_ne_zero.2 hab.symm
  have hmem : ∀ z ∈ Icc (0 : ℝ) 1, a + (b - a) * z ∈ uIcc a b := fun z hz =>
    image_stretch hab ▸ mem_image_of_mem _ hz
  have hI : ∀ c : Fin 2, ((c : ℕ) : ℝ) ∈ Icc (0 : ℝ) 1 := fun c => by fin_cases c <;> simp
  have hg2 : ∀ t ∈ Icc (0 : ℝ) 1, (g t 2 - a) / (b - a) ∈ Icc (0 : ℝ) 1 := fun t ht => by
    rcases eq_endpoints_or_mem_Ioo_of_mem_Icc ht with rfl | rfl | ht'
    · have := hend 0; simp at this; simp [this]
    · have := hend 1; simp at this; simp [this]
    · exact Ioo_subset_Icc_self (hlev t ht')
  have hside : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ uIcc a b, ∀ j : Fin n,
      ((j : ℕ) < i ↔ Q j y 0 < g t 0) ∧ g t 0 ≠ Q j y 0 := fun t ht y hy j => by
    by_cases hj : (j : ℕ) < i
    · have := (h.lt_gap y hy j hj).trans_le (hgap t ht).1
      exact ⟨⟨fun _ => this, fun _ => hj⟩, this.ne'⟩
    · have := (hgap t ht).2.trans_lt (h.gap_lt y hy j hj)
      exact ⟨⟨fun hlt => absurd hlt hj, fun hlt => absurd hlt this.not_gt⟩, this.ne⟩
  refine
  { contDiff := h.contDiff_stretchGraph
    apply_two := fun j z _ => by simp [stretchGraph, stretchPath, h.apply_two, hne]
    strictMono := fun z hz => by
      simpa [stretchGraph, stretchPath] using h.strictMono _ (hmem z hz)
    smooth := contDiffOn_stretchPath hg
    end_two := fun c => by simp [stretchPath, hend]
    mem_slab := fun t ht => by simpa [stretchPath] using hlev t ht
    transverse := fun c => ?_
    injOn := fun s hs t ht he => hinj hs ht ?_
    immersed := fun t ht h0 => himm t ht ?_
    ne_graph := fun j t ht => ?_
    gap := fun j => ?_ }
  · rw [derivWithin_stretchPath hg (hI c)]
    simpa using transverse_of_level hg hlev hend c (div_ne_zero (htr c) hne)
  · simp [stretchPath, Prod.ext_iff, hne] at he ⊢
    exact he
  · rw [derivWithin_stretchPath hg ht] at h0
    simp [frontProjection_apply, Prod.ext_iff, hne] at h0 ⊢
    exact h0
  · simpa [stretchGraph, stretchPath] using (hside t ht _ (hmem _ (hg2 t ht)) j).2
  · simpa [stretchGraph, stretchPath] using
      (hside 0 ⟨le_rfl, zero_le_one⟩ _ (hmem 0 ⟨le_rfl, zero_le_one⟩) j).1

end IsGapGraphs

end Canon
