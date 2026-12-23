import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.BoxMove.Component
import Canon.Other.Proofs.Lemmas.FiniteType.BraidBox.Relink
import Canon.Other.Proofs.Lemmas.Skein.Grading

/-!
# The bar of a move with data

The box of a move with given data, seen from its bar, is a chart in which the middle of each slot
is on the component of the slot. The order of the middles and the directions of the slots along
the components are those of the data, and no component meets the bar away from the middles.

## Main definitions

* `Canon.SlabTangle.IsBarChart`: a chart at a bar with given data.

## Main results

* `Canon.SlabTangle.IsInserted.exists_isBarChart`
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter Function

namespace Canon.SlabTangle

/-- Three-space. -/
private abbrev V := EuclideanSpace ℝ (Fin 3)

variable {n h N : ℕ}

/-- A chart at a bar on the tangle `γ` with the data `d`: the middle of the slot `p` is at the
parameter `r p` of its component, and the middles and directions are ordered as in `d`. -/
structure IsBarChart (d : MoveData n h N) (γ : SlabTangle n h) (e : V → V)
    (r : Fin (N + 2) → ℝ) : Prop where
  isPositiveEmbedding : Skein.IsPositiveEmbedding (standardOrientation 3) e
  mem_slab : ∀ x ∈ Icc (0 : ℝ) (N + 2 + 1), e (barPoint x) 2 ∈ Ioo (0 : ℝ) 1
  root_mem : ∀ p, r p ∈ Ioo (0 : ℝ) 1
  root_eq : ∀ p, γ.component (d.colour p) (r p) = e (barPoint ((p : ℕ) + 1))
  straight : ∃ ε > (0 : ℝ), ∀ (p : Fin (N + 2)) (z : ℝ), |z - 1 / 2| < ε → ∃ t ∈ Ioo (0 : ℝ) 1,
    γ.component (d.colour p) t = e !₂[((p : ℕ) : ℝ) + 1, 0, z]
  root_lt : ∀ p q, d.colour p = d.colour q → p ≠ q →
    (r p < r q ↔ d.le (p, false) (q, false) = true)
  direction : ∀ p : Fin (N + 2), ∃ l : ℝ, HasDerivAt (fun z => e !₂[((p : ℕ) : ℝ) + 1, 0, z])
    (l • deriv (γ.component (d.colour p)) (r p)) (1 / 2) ∧
    (0 < l ↔ d.le (p, false) (p, true) = true)

/-- In a common parameter of the slot and its component the slot runs at a nonzero speed, of the
sign of the monotonicity of the parameter. -/
private theorem hasDerivAt_comp_parameter {c : ℝ → V} {f : ℝ → V} {T : ℝ → ℝ} {v : V} {z₀ : ℝ}
    (hc : HasDerivAt c (deriv c (T z₀)) (T z₀)) (hw : deriv c (T z₀) ≠ 0)
    (hT : ContinuousAt T z₀) (hne : ∀ᶠ z in 𝓝[≠] z₀, T z ≠ T z₀)
    (hf : HasDerivAt f v z₀) (hfT : ∀ᶠ z in 𝓝 z₀, f z = c (T z)) (hv : v ≠ 0) :
    ∃ l : ℝ, l ≠ 0 ∧ v = l • deriv c (T z₀) ∧ Tendsto (slope T z₀) (𝓝[≠] z₀) (𝓝 l) := by
  set w := deriv c (T z₀)
  have hu : Tendsto (fun z => slope c (T z₀) (T z)) (𝓝[≠] z₀) (𝓝 w) :=
    (hasDerivAt_iff_tendsto_slope.1 hc).comp (tendsto_nhdsWithin_iff.2
      ⟨hT.tendsto.mono_left nhdsWithin_le_nhds, hne⟩)
  have hprod : Tendsto (fun z => slope T z₀ z • slope c (T z₀) (T z)) (𝓝[≠] z₀) (𝓝 v) := by
    refine (hasDerivAt_iff_tendsto_slope.1 hf).congr' ?_
    filter_upwards [hne, hfT.filter_mono nhdsWithin_le_nhds] with z hz hzf
    have hsub : T z - T z₀ ≠ 0 := sub_ne_zero.2 hz
    simp only [slope_def_module, smul_smul, smul_eq_mul]
    rw [mul_assoc, mul_inv_cancel₀ hsub, mul_one, hzf, hfT.self_of_nhds]
  have hinn : Tendsto (fun z => @inner ℝ V _ (slope c (T z₀) (T z)) w) (𝓝[≠] z₀)
      (𝓝 (@inner ℝ V _ w w)) := hu.inner tendsto_const_nhds
  have hww : @inner ℝ V _ w w ≠ 0 := inner_self_ne_zero.2 hw
  have hl : Tendsto (slope T z₀) (𝓝[≠] z₀) (𝓝 (@inner ℝ V _ v w / @inner ℝ V _ w w)) := by
    refine ((hprod.inner tendsto_const_nhds).div hinn hww).congr' ?_
    filter_upwards [hinn.eventually_ne hww] with z hz
    simp only [Pi.div_apply]
    rw [real_inner_smul_left, mul_div_assoc, div_self hz, mul_one]
  refine ⟨_, fun h0 => hv ?_, tendsto_nhds_unique hprod (hl.smul hu), hl⟩
  rw [tendsto_nhds_unique hprod (hl.smul hu), h0, zero_smul]

/-- The box of a move with data, seen from its bar, is a chart at a bar with the data, and no
component meets the bar away from the middles of the slots. -/
theorem IsInserted.exists_isBarChart {d : MoveData n h N} {γ γ' : SlabTangle n h} {e : V → V}
    {X : Fin (N + 2) → Set V} (hI : IsInserted e d.obstacles X γ γ')
    {s : Fin (N + 2) × Bool → ℝ}
    (hs : ∀ a, s a ∈ Icc (0 : ℝ) 1 ∧ γ.component (d.colour a.1) (s a) =
      e (BraidWord.strand ([] : BraidWord (N + 2)) a.1 (if a.2 then 2 else -1)))
    (hle : ∀ a b, d.le a b = true ↔ d.colour a.1 = d.colour b.1 ∧ s a ≤ s b) :
    ∃ r, IsBarChart d γ e r ∧ ∀ x ∈ Icc (0 : ℝ) (N + 2 + 1), ∀ k, ∀ t ∈ Icc (0 : ℝ) 1,
      e (barPoint x) = γ.component k t → ∃ p : Fin (N + 2), x = (p : ℕ) + 1 := by
  obtain ⟨hpos, hslab, hlines, hslots, -, -⟩ := id hI
  let σ : Fin (N + 2) → ℝ → V := BraidWord.strand ([] : BraidWord (N + 2))
  have hσ : ∀ p z, σ p z = !₂[((p : ℕ) : ℝ) + 1, 0, z] := fun p z => BraidWord.strand_nil p z
  have hσc : ∀ p, Continuous (σ p) := fun p => (BraidWord.contDiff_strand _ p).continuous
  have hbox : ∀ p, ∀ z ∈ Icc (-1 : ℝ) 2, σ p z ∈ slotBox (N + 2) := fun p z hz => by
    have hp : ((p : ℕ) : ℝ) + 1 ≤ N + 2 := by exact_mod_cast p.isLt
    have hp0 : (0 : ℝ) ≤ ((p : ℕ) : ℝ) := Nat.cast_nonneg _
    simp [slotBox, hσ]
    exact ⟨⟨by linarith, by linarith⟩, hz⟩
  -- a point of the box on a component is on a slot
  have hmeet : ∀ x ∈ slotBox (N + 2), ∀ k, ∀ t ∈ Icc (0 : ℝ) 1, γ.component k t = e x →
      ∃ p, ∃ z ∈ Icc (-1 : ℝ) 2, x = σ p z := fun x hx k t ht he => by
    have key : ∀ S : Set (Fin (N + 2)), e x ∈ e '' ⋃ p ∈ S, slot p →
        ∃ p, ∃ z ∈ Icc (-1 : ℝ) 2, x = σ p z := fun S ⟨y, hy, hye⟩ => by
      obtain ⟨p, -, z, hz, rfl⟩ := mem_iUnion₂.1 hy
      exact ⟨p, z, hz, (hpos.1.injective hye).symm⟩
    rcases k with i | j
    · exact key {p | p ∉ d.obstacles} (hslots ▸
        ⟨γ.mem_image_iff_component.2 ⟨i, t, ht, he⟩, x, hx, rfl⟩)
    · exact key {p | p ∈ d.obstacles} (hlines ▸
        ⟨(γ.mem_fixedLines_iff_component (hslab x hx)).2 ⟨j, t, ht, he⟩, x, hx, rfl⟩)
  have hcl : ∀ k, IsClosed (γ.component k '' Icc 0 1) := fun k =>
    (isCompact_Icc.image (γ.contDiff_component k).continuous).isClosed
  -- each slot runs along its component
  have hpar : ∀ p, ∀ z ∈ Icc (-1 : ℝ) 2, ∃ t ∈ Icc (0 : ℝ) 1,
      γ.component (d.colour p) t = e (σ p z) := by
    intro p z hz
    have hconn : IsPreconnected ((e ∘ σ p) '' Icc (-1 : ℝ) 2) :=
      isPreconnected_Icc.image _ (hpos.1.continuous.comp (hσc p)).continuousOn
    have hfirst : e (σ p (-1)) ∈ γ.component (d.colour p) '' Icc 0 1 :=
      ⟨s (p, false), (hs _).1, by simpa using (hs (p, false)).2⟩
    have hsub : (e ∘ σ p) '' Icc (-1 : ℝ) 2 ⊆ γ.component (d.colour p) '' Icc 0 1 ∪
        ⋃ k : {k // k ≠ d.colour p}, γ.component k '' Icc 0 1 := by
      rintro _ ⟨u, hu, rfl⟩
      have hy : e (σ p u) ∈ e '' slot p := ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      obtain ⟨k, t, ht, he⟩ : ∃ k, ∃ t ∈ Icc (0 : ℝ) 1, γ.component k t = e (σ p u) := by
        by_cases hp : p ∈ d.obstacles
        · obtain ⟨j, t, ht, he⟩ := (γ.mem_fixedLines_iff_component (hslab _ (hbox p u hu))).1
            ((Set.ext_iff.1 hlines _).2 (image_mono (subset_biUnion_of_mem (u := slot) hp) hy)).1
          exact ⟨_, t, ht, he⟩
        · obtain ⟨i, t, ht, he⟩ := γ.mem_image_iff_component.1
            ((Set.ext_iff.1 hslots _).2 (image_mono
              (subset_biUnion_of_mem (u := slot) (s := {p | p ∉ d.obstacles}) hp) hy)).1
          exact ⟨_, t, ht, he⟩
      by_cases hk : k = d.colour p
      · exact Or.inl ⟨t, ht, hk ▸ he⟩
      · exact Or.inr (mem_iUnion.2 ⟨⟨k, hk⟩, t, ht, he⟩)
    have hdisj : (e ∘ σ p) '' Icc (-1 : ℝ) 2 ∩ (γ.component (d.colour p) '' Icc 0 1 ∩
        ⋃ k : {k // k ≠ d.colour p}, γ.component k '' Icc 0 1) = ∅ := by
      refine eq_empty_of_forall_notMem fun y ⟨_, ⟨a, ha, hae⟩, h2⟩ => ?_
      obtain ⟨⟨k, hk⟩, b, hb, hbe⟩ := mem_iUnion.1 h2
      exact hk (γ.component_injective hb ha (hbe.trans hae.symm)).1
    refine ((isPreconnected_iff_subset_of_disjoint_closed.1 hconn _ _ (hcl _)
      (isClosed_iUnion_of_finite fun k : {k // k ≠ d.colour p} => hcl k) hsub hdisj).resolve_right
      fun hh => ?_) ⟨z, hz, rfl⟩
    obtain ⟨⟨k, hk⟩, b, hb, hbe⟩ := mem_iUnion.1 (hh ⟨-1, left_mem_Icc.2 (by norm_num), rfl⟩)
    obtain ⟨a, ha, hae⟩ := hfirst
    exact hk (γ.component_injective hb ha (hbe.trans hae.symm)).1
  choose! T hTm hT using hpar
  have hTc : ∀ p, ContinuousOn (T p) (Icc (-1 : ℝ) 2) := fun p => by
    have hemb : Topology.IsClosedEmbedding
        fun t : Icc (0 : ℝ) 1 => γ.component (d.colour p) t :=
      ((γ.contDiff_component _).continuous.comp continuous_subtype_val).isClosedEmbedding
        fun t t' e => Subtype.ext (γ.component_injective t.2 t'.2 e).2
    have hf : Continuous ((Icc (-1 : ℝ) 2).domRestrict fun z => e (σ p z)) :=
      (hpos.1.continuous.comp (hσc p)).comp continuous_subtype_val
    rw [continuousOn_iff_continuous_domRestrict]
    refine continuous_subtype_val.comp
      (f := fun z : Icc (-1 : ℝ) 2 => (⟨T p z, hTm p z z.2⟩ : Icc (0 : ℝ) 1))
      (hemb.isEmbedding.continuous_iff.2 (hf.congr fun z => (hT p z z.2).symm))
  have hTi : ∀ {p q z z'}, z ∈ Icc (-1 : ℝ) 2 → z' ∈ Icc (-1 : ℝ) 2 →
      d.colour p = d.colour q → T p z = T q z' → p = q ∧ z = z' := fun {p q z z'} hz hz' hpq hTT =>
    BraidWord.strand_injective _ (hpos.1.injective (by
      show e (σ p z) = e (σ q z')
      rw [← hT p z hz, ← hT q z' hz', hpq, hTT]))
  have hend : ∀ p b, T p (if b = true then 2 else -1) = s (p, b) := fun p b => by
    have hzb : (if b = true then (2 : ℝ) else -1) ∈ Icc (-1 : ℝ) 2 := by cases b <;> norm_num
    exact (γ.component_injective (hTm p _ hzb) (hs _).1
      ((hT p _ hzb).trans (hs (p, b)).2.symm)).2
  have hmid : (1 / 2 : ℝ) ∈ Icc (-1 : ℝ) 2 := by norm_num
  have hIoo : ∀ p, ∀ z ∈ Icc (-1 : ℝ) 2, T p z ∈ Ioo (0 : ℝ) 1 := fun p z hz => by
    obtain ⟨h0, h1⟩ := γ.component_two_zero (d.colour p)
    have hm := hslab _ (hbox p z hz)
    rw [← hT p z hz] at hm
    refine ⟨(hTm p z hz).1.lt_of_ne fun h => ?_, (hTm p z hz).2.lt_of_ne fun h => ?_⟩
    · rw [← h, h0] at hm
      exact hm.1.false
    · rw [h, h1] at hm
      exact hm.2.false
  have hbar : ∀ x ∈ Icc (0 : ℝ) (N + 2 + 1), barPoint x ∈ slotBox (N + 2) := fun x hx => by
    simp [slotBox, barPoint]
    exact ⟨hx, by norm_num, by norm_num⟩
  have hroot : ∀ p : Fin (N + 2), e (barPoint ((p : ℕ) + 1)) = e (σ p (1 / 2)) := fun p => by
    rw [hσ]
    rfl
  refine ⟨fun p => T p (1 / 2), ⟨hpos, fun x hx => hslab _ (hbar x hx),
    fun p => hIoo p _ hmid, fun p => (hT p _ hmid).trans (hroot p).symm, ?_, ?_, ?_⟩, ?_⟩
  · refine ⟨1, one_pos, fun p z hz => ⟨T p z, hIoo p z ?_, ?_⟩⟩ <;>
      have hz' : z ∈ Icc (-1 : ℝ) 2 := by
        rw [abs_lt] at hz
        exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
    · exact hz'
    · rw [← hσ]
      exact hT p z hz'
  · intro p q hpq hne
    have hmem : ∀ b : Bool, (if b = true then (2 : ℝ) else -1) ∈ Icc (-1 : ℝ) 2 := fun b => by
      cases b <;> norm_num
    have hsgn : ∀ {u v : ℝ}, u ∈ Icc (-1 : ℝ) 2 → v ∈ Icc (-1 : ℝ) 2 →
        T p (1 / 2) < T q (1 / 2) → T p u < T q v := fun {u v} hu hv hlt => by
      by_contra hcon
      have hc : ContinuousOn (fun w : ℝ × ℝ => T q w.2 - T p w.1)
          (Icc (-1 : ℝ) 2 ×ˢ Icc (-1 : ℝ) 2) :=
        ((hTc q).comp continuousOn_snd fun w hw => hw.2).sub
          ((hTc p).comp continuousOn_fst fun w hw => hw.1)
      obtain ⟨w, hw, hw0⟩ := (isPreconnected_Icc.prod isPreconnected_Icc).intermediate_value
        (a := (u, v)) (b := ((1 / 2 : ℝ), (1 / 2 : ℝ))) ⟨hu, hv⟩ ⟨hmid, hmid⟩ hc
        (show (0 : ℝ) ∈ Icc (T q v - T p u) (T q (1 / 2) - T p (1 / 2)) from
          ⟨by linarith [not_lt.1 hcon], by linarith⟩)
      exact hne (hTi hw.1 hw.2 hpq (by simp only at hw0; linarith)).1
    have hbot : (if false = true then (2 : ℝ) else -1) = -1 := rfl
    rw [hle, ← hend p false, ← hend q false, hbot]
    constructor
    · exact fun hlt => ⟨hpq, (hsgn (hmem false) (hmem false) hlt).le⟩
    · rintro ⟨-, hle'⟩
      by_contra hcon
      rcases (not_lt.1 hcon).lt_or_eq with hlt | heq
      · have hc : ContinuousOn (fun w : ℝ × ℝ => T p w.2 - T q w.1)
            (Icc (-1 : ℝ) 2 ×ˢ Icc (-1 : ℝ) 2) :=
          ((hTc p).comp continuousOn_snd fun w hw => hw.2).sub
            ((hTc q).comp continuousOn_fst fun w hw => hw.1)
        obtain ⟨w, hw, hw0⟩ := (isPreconnected_Icc.prod isPreconnected_Icc).intermediate_value
          (a := ((-1 : ℝ), (-1 : ℝ))) (b := ((1 / 2 : ℝ), (1 / 2 : ℝ)))
          ⟨hmem false, hmem false⟩ ⟨hmid, hmid⟩ hc
          (show (0 : ℝ) ∈ Icc (T p (-1) - T q (-1)) (T p (1 / 2) - T q (1 / 2)) from
            ⟨by linarith, by linarith⟩)
        exact hne (hTi hw.2 hw.1 hpq (by simp only at hw0; linarith)).1
      · exact hne (hTi hmid hmid hpq heq.symm).1
  · intro p
    have he : HasDerivAt (fun z => e (σ p z))
        (fderiv ℝ e (σ p (1 / 2)) (deriv (σ p) (1 / 2))) (1 / 2) :=
      (hpos.2.1.contDiff.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt _
        ((BraidWord.contDiff_strand _ p).differentiable (by simp) _).hasDerivAt
    have hv : fderiv ℝ e (σ p (1 / 2)) (deriv (σ p) (1 / 2)) ≠ 0 := fun h0 => by
      have h1 := hpos.bijective_mfderiv (σ p (1 / 2))
      rw [mfderiv_eq_fderiv] at h1
      have h2 := h1.1 (h0.trans (map_zero _).symm)
      have h3 := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.comp_hasDerivAt (1 / 2)
        ((BraidWord.contDiff_strand ([] : BraidWord (N + 2)) p).differentiable (by simp)
          (1 / 2)).hasDerivAt
      rw [h2] at h3
      have h4 : HasDerivAt
          (fun u => BraidWord.strand ([] : BraidWord (N + 2)) p u 2) 1 (1 / 2) := by
        simpa only [BraidWord.strand_two] using hasDerivAt_id' (1 / 2 : ℝ)
      exact one_ne_zero ((h4.unique h3).trans ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).map_zero))
    have hin : Icc (-1 : ℝ) 2 ∈ 𝓝 (1 / 2 : ℝ) := Icc_mem_nhds (by norm_num) (by norm_num)
    obtain ⟨l, hl0, hl, hlim⟩ := hasDerivAt_comp_parameter
      ((γ.contDiff_component (d.colour p)).differentiable (by simp) _).hasDerivAt
      (γ.deriv_component_ne_zero _ (hTm p _ hmid)) ((hTc p).continuousAt hin)
      (by filter_upwards [nhdsWithin_le_nhds hin, self_mem_nhdsWithin] with z hz hz' hh
          exact hz' (hTi hz hmid rfl hh).2)
      he (eventually_of_mem hin fun z hz => (hT p z hz).symm) hv
    refine ⟨l, hl ▸ he.congr_of_eventuallyEq (.of_forall fun z => congrArg e (hσ p z).symm), ?_⟩
    rw [hle, ← hend p false, ← hend p true]
    simp only [Bool.false_eq_true, if_false, if_true, true_and]
    have h12 : (-1 : ℝ) ∈ Icc (-1 : ℝ) 2 ∧ (2 : ℝ) ∈ Icc (-1 : ℝ) 2 := by norm_num
    rcases (hTc p).strictMonoOn_of_injOn_Icc' (by norm_num)
        (fun z hz z' hz' hh => (hTi hz hz' rfl hh).2) with hm | hm
    · refine iff_of_true (lt_of_le_of_ne (ge_of_tendsto hlim ?_) hl0.symm)
        (hm h12.1 h12.2 (by norm_num)).le
      filter_upwards [nhdsWithin_le_nhds hin, self_mem_nhdsWithin] with z hz hz'
      rw [slope_def_field]
      rcases lt_or_gt_of_ne (hz' : z ≠ 1 / 2) with hlt | hlt
      · exact div_nonneg_of_nonpos (by linarith [hm hz hmid hlt]) (by linarith)
      · exact div_nonneg (by linarith [hm hmid hz hlt]) (by linarith)
    · refine iff_of_false (not_lt.2 (le_of_tendsto hlim ?_))
        (not_le.2 (hm h12.1 h12.2 (by norm_num)))
      filter_upwards [nhdsWithin_le_nhds hin, self_mem_nhdsWithin] with z hz hz'
      rw [slope_def_field]
      rcases lt_or_gt_of_ne (hz' : z ≠ 1 / 2) with hlt | hlt
      · exact div_nonpos_of_nonneg_of_nonpos (by linarith [hm hz hmid hlt]) (by linarith)
      · exact div_nonpos_of_nonpos_of_nonneg (by linarith [hm hmid hz hlt]) (by linarith)
  · intro x hx k t ht he
    obtain ⟨p, z, -, hxz⟩ := hmeet _ (hbar x hx) k t ht he.symm
    exact ⟨p, by simpa [barPoint, hσ] using congrArg (fun y : V => y 0) hxz⟩

end Canon.SlabTangle
