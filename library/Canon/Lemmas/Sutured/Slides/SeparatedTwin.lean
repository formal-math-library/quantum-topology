/-
A compact region of a capped surface bounded by a complete system separates twin centres.
-/
import Canon.Lemmas.Sutured.Slides.CappingBasic

/-!
# Separated twins

Let two complete systems be given and, in the surface capped along the first, a non-empty region
with compact closure whose frontier comes from the second.  The region holds one of the two centres of some circle that is not in the
second system and not the other: otherwise a component of the complement of the second system
would have compact closure.

## Main results

* `Sutured.Slides.Capping.dense_compl_circles`: the complement of the circles is dense.
* `Sutured.Slides.Capping.exists_separated_twin`: the separated pair.
-/

open Set Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace Sutured.Slides.Capping

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] {n m : ℕ} {γ : Fin n → Circle → X}
  {δ : Fin m → Circle → X}

/-- The complement of the circles of a capping is dense. -/
theorem dense_compl_circles (C : Capping γ) : Dense (⋃ i, range (γ i))ᶜ := by
  intro x
  by_cases hx : x ∈ ⋃ i, range (γ i)
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    rw [← C.range_core i] at hi
    obtain ⟨t, rfl⟩ := hi
    have hc : Tendsto (fun r : ℝ => C.band i (t, r)) (𝓝[>] 0) (𝓝 (C.band i (t, 0))) :=
      (((C.contMDiff_band i).continuous.comp (by fun_prop : Continuous fun r : ℝ => (t, r))).tendsto
        0).mono_left nhdsWithin_le_nhds
    exact mem_closure_of_tendsto hc
      (eventually_mem_nhdsWithin.mono fun r (hr : 0 < r) => C.band_notMem i hr.ne')
  · exact subset_closure hx

variable [T2Space X]

/-- A region of the capped surface with compact closure, bounded by circles of a complete system
`δ`, separates the centres of a circle that is not in `δ`. -/
theorem exists_separated_twin (C : Capping γ) (C' : Capping δ) (hδ : IsCompleteSystem δ)
    {K O : Set C.Surface} (hK : IsCompact K) (hO : IsOpen O) (hne : O.Nonempty) (hOK : O ⊆ K)
    (hfr : K \ O ⊆ C.incl '' ((⋃ i, range (γ i))ᶜ ∩ ⋃ j, range (δ j))) :
    ∃ i s, ¬range (γ i) ⊆ ⋃ j, range (δ j) ∧ C.centre (i, s) ∈ O ∧ C.centre (i, !s) ∉ O := by
  by_contra hcon
  push Not at hcon
  have hiff : ∀ i, ¬range (γ i) ⊆ ⋃ j, range (δ j) → ∀ b,
      (C.centre (i, b) ∈ O ↔ C.centre (i, true) ∈ O) := fun i hi b => by
    have h1 := hcon i true hi
    have h2 := hcon i false hi
    simp only [Bool.not_true, Bool.not_false] at h1 h2
    cases b
    · exact ⟨h2, h1⟩
    · exact Iff.rfl
  have hγc := C.isClosed_circles
  have hincl : ∀ x ∉ ⋃ i, range (γ i), x ∉ ⋃ j, range (δ j) → C.incl x ∉ K \ O := by
    intro x hx hxδ h
    obtain ⟨y, hy, hye⟩ := hfr h
    exact hxδ (C.injOn_incl hy.1 hx hye ▸ hy.2)
  have hcentre : ∀ p, C.centre p ∉ K \ O := fun p h => by
    obtain ⟨y, hy, hye⟩ := hfr h
    exact C.image_incl.subset ⟨y, hy.1, hye⟩ ⟨p, rfl⟩
  have hloc : ∀ z, z ∉ K \ O → ∀ᶠ w in 𝓝 z, (w ∈ O ↔ z ∈ O) := fun z hz => by
    by_cases hzO : z ∈ O
    · filter_upwards [hO.mem_nhds hzO] with w hw
      simp [hw, hzO]
    · filter_upwards [hK.isClosed.isOpen_compl.mem_nhds fun h => hz ⟨h, hzO⟩] with w hw
      exact iff_of_false (fun h => hw (hOK h)) hzO
  set A : Set X := {x | x ∉ ⋃ j, range (δ j) ∧ ((x ∉ ⋃ i, range (γ i) ∧ C.incl x ∈ O) ∨
    ∃ i, x ∈ range (γ i) ∧ C.centre (i, true) ∈ O)}
  have hstable : ∀ x ∉ ⋃ j, range (δ j), ∀ᶠ y in 𝓝 x,
      y ∉ ⋃ j, range (δ j) → (y ∈ A ↔ x ∈ A) := by
    intro x hx
    by_cases hxγ : x ∈ ⋃ i, range (γ i)
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hxγ
      have hni : ¬range (γ i) ⊆ ⋃ j, range (δ j) := fun h => hx (h hi)
      obtain ⟨ε, hε, hcap⟩ : ∃ ε > 0, ∀ b, ∀ z : ℂ, ‖z‖ < ε →
          (C.cap (i, b) z ∈ O ↔ C.centre (i, true) ∈ O) := by
        have h : ∀ᶠ z in 𝓝 (0 : ℂ), ∀ b, (C.cap (i, b) z ∈ O ↔ C.centre (i, true) ∈ O) :=
          eventually_all.2 fun b => (((C.contMDiff_cap (i, b)).continuous.tendsto 0).eventually
            (hloc _ (hcentre (i, b)))).mono fun z hz => hz.trans (hiff i hni b)
        obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff.1 h
        exact ⟨ε, hε, fun b z hz => h (by simpa using hz) b⟩
      rw [← C.range_core i] at hi
      obtain ⟨t, rfl⟩ := hi
      have hband : ∀ q : ℝ × ℝ, |q.2| < ε → C.band i q ∉ ⋃ j, range (δ j) →
          (C.band i q ∈ A ↔ C.centre (i, true) ∈ O) := by
        intro q hq hqδ
        constructor
        · rintro ⟨-, ⟨hqγ, hqO⟩ | ⟨l, hl, hlO⟩⟩
          · have hq0 : q.2 ≠ 0 := fun h =>
              hqγ (mem_iUnion.2 ⟨i, (C.band_mem_circle_iff i).2 h⟩)
            rcases lt_or_gt_of_ne hq0 with h | h
            · have he := C.incl_band i false q.1 (-q.2) (neg_pos.2 h)
              simp only [cond_false, neg_neg] at he
              rw [he] at hqO
              exact (hcap false _ (by rw [norm_capPolar, abs_neg]; exact hq)).1 hqO
            · have he := C.incl_band i true q.1 q.2 h
              simp only [cond_true] at he
              rw [he] at hqO
              exact (hcap true _ (by rwa [norm_capPolar])).1 hqO
          · obtain rfl : l = i := by_contra fun hne =>
              disjoint_left.1 (C.disjoint_band hne) (C.circle_subset_band l hl) (mem_range_self q)
            exact hlO
        · intro hO'
          refine ⟨hqδ, ?_⟩
          rcases lt_trichotomy q.2 0 with h | h | h
          · refine Or.inl ⟨C.band_notMem i h.ne, ?_⟩
            have he := C.incl_band i false q.1 (-q.2) (neg_pos.2 h)
            simp only [cond_false, neg_neg] at he
            rw [he]
            exact (hcap false _ (by rw [norm_capPolar, abs_neg]; exact hq)).2 hO'
          · exact Or.inr ⟨i, (C.band_mem_circle_iff i).2 h, hO'⟩
          · refine Or.inl ⟨C.band_notMem i h.ne', ?_⟩
            have he := C.incl_band i true q.1 q.2 h
            simp only [cond_true] at he
            rw [he]
            exact (hcap true _ (by rwa [norm_capPolar])).2 hO'
      filter_upwards [(C.isOpenMap_band i _ (isOpen_lt (continuous_abs.comp continuous_snd)
        continuous_const)).mem_nhds ⟨(t, 0), by simpa using hε, rfl⟩]
      rintro _ ⟨q, hq, rfl⟩ hqδ
      exact (hband q hq hqδ).trans (hband (t, 0) (by simpa using hε) hx).symm
    · have hA : ∀ y ∉ ⋃ i, range (γ i), y ∉ ⋃ j, range (δ j) → (y ∈ A ↔ C.incl y ∈ O) :=
        fun y hy hyδ => ⟨fun h => h.2.elim And.right fun ⟨i, hi, _⟩ =>
          absurd (mem_iUnion.2 ⟨i, hi⟩) hy, fun h => ⟨hyδ, Or.inl ⟨hy, h⟩⟩⟩
      filter_upwards [hγc.isOpen_compl.mem_nhds hxγ,
        (C.contMDiffOn_incl.continuousOn.continuousAt
          (hγc.isOpen_compl.mem_nhds hxγ)).eventually (hloc _ (hincl x hxγ hx))] with y hy hyO hyδ
      rw [hA y hy hyδ, hA x hxγ hx, hyO]
  -- a component in the region
  obtain ⟨x, ⟨hxγ, hxO⟩, hxδ⟩ : (((⋃ i, range (γ i))ᶜ ∩ C.incl ⁻¹' O) ∩
      (⋃ j, range (δ j))ᶜ).Nonempty := by
    refine (C'.dense_compl_circles.inter_open_nonempty _
      (C.contMDiffOn_incl.continuousOn.isOpen_inter_preimage hγc.isOpen_compl hO) ?_)
    obtain ⟨z, hz⟩ := hne
    by_cases hzc : ∃ p, C.centre p = z
    · obtain ⟨⟨i, b⟩, rfl⟩ := hzc
      have hev := ((C.contMDiff_cap (i, b)).continuous.tendsto 0).eventually (hO.mem_nhds hz)
      obtain ⟨r, hr, hr0⟩ := ((((Complex.continuous_ofReal.tendsto 0).mono_left
        nhdsWithin_le_nhds).eventually hev).and
          (eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0))).exists
      refine ⟨C.band i (0, bif b then r else -r), ?_, ?_⟩
      · exact C.band_notMem i (by cases b <;> simp [(show 0 < r from hr0).ne'])
      · show C.incl _ ∈ O
        rw [C.incl_band i b 0 r hr0]
        rwa [show capPolar (0, r) = (r : ℂ) by simp [capPolar]]
    · obtain ⟨y, hy, rfl⟩ := C.image_incl.symm.subset (show z ∈ (range fun p => C.cap p 0)ᶜ from hzc)
      exact ⟨y, hy, hz⟩
  have hxA : x ∈ A := ⟨hxδ, Or.inl ⟨hxγ, hxO⟩⟩
  have hcomp : connectedComponentIn (⋃ j, range (δ j))ᶜ x ⊆ A := by
    have := isPreconnected_connectedComponentIn (F := (⋃ j, range (δ j))ᶜ) (x := x)
    have := Subtype.preconnectedSpace this
    intro y hy
    have hlc : IsLocallyConstant fun z : connectedComponentIn (⋃ j, range (δ j))ᶜ x => (z.1 ∈ A) :=
      (IsLocallyConstant.iff_eventually_eq _).2 fun z =>
        ((continuous_subtype_val.tendsto z).eventually
          (hstable z (connectedComponentIn_subset _ _ z.2))).mono fun w hw =>
            propext (hw (connectedComponentIn_subset _ _ w.2))
    exact (hlc.apply_eq_of_preconnectedSpace ⟨x, mem_connectedComponentIn hxδ⟩ ⟨y, hy⟩).mp hxA
  -- with compact closure
  obtain ⟨L, hL, hγL, hKL⟩ := C.exists_isCompact_preimage hK
  refine hδ.reaches x hxδ (hL.of_isClosed_subset isClosed_closure
    (closure_minimal (fun y hy => ?_) hL.isClosed))
  rcases (hcomp hy).2 with ⟨hyγ, hyO⟩ | ⟨i, hi, -⟩
  · exact hKL ⟨hyγ, hOK hyO⟩
  · exact hγL (mem_iUnion.2 ⟨i, hi⟩)

end Sutured.Slides.Capping

end
