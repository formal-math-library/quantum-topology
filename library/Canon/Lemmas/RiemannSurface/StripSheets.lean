/-
Local sheets of a map of a bordered Riemann surface to the strip over the regular values.
-/
import Canon.Lemmas.RiemannSurface.BorderedInterior
import Canon.Lemmas.RiemannSurface.StripCover
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.InjectiveDeriv

/-!
# Sheets over the open strip

Off finitely many values a map to the strip has over each disc of the open strip as many sheets
as its degree: holomorphic sections, read in charts, with separated images, which exhaust the
fibres.

## Main results

* `StripCover.IsStripMap.exists_sheets`: the sheets.
-/

open scoped Manifold ContDiff Topology
open Set Filter BorderedRiemannSurface EuclideanHalfSpace

noncomputable section

namespace StripCover

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]

/-- A system of sheets of `v` over the disc of radius `r` about `w`: charts `e` and coordinates
`φ` of the sections, with separated images, that exhaust the fibres off the punctures `P`. -/
structure IsSheetSystem (v : X → ℂ) (P : Set X) {d : ℕ} (w : ℂ) (r : ℝ)
    (e : Fin d → OpenPartialHomeomorph X (EuclideanHalfSpace 2)) (φ : Fin d → ℂ → ℂ) : Prop where
  /-- The disc lies in the open strip. -/
  ball_subset : Metric.ball w r ⊆ {z | z.re ∈ Ioo (0 : ℝ) 1}
  /-- The charts are charts of the surface. -/
  chart : ∀ j, e j ∈ atlas (EuclideanHalfSpace 2) X
  /-- The coordinates are holomorphic. -/
  differentiableOn : ∀ j, DifferentiableOn ℂ (φ j) (Metric.ball w r)
  /-- They are coordinates of interior points. -/
  mem_insideTarget : ∀ j, ∀ z ∈ Metric.ball w r, φ j z ∈ insideTarget (e j)
  /-- They are sections. -/
  section_eq : ∀ j, ∀ z ∈ Metric.ball w r, v (insideParam (e j) (φ j z)) = z
  /-- The images are separated. -/
  separated : ∃ W : Fin d → Set X, (∀ j, IsOpen (W j)) ∧ Pairwise (Function.onFun Disjoint W) ∧
    ∀ j, ∀ z ∈ Metric.ball w r, insideParam (e j) (φ j z) ∈ W j
  /-- They exhaust the fibres. -/
  fibre : ∀ z ∈ Metric.ball w r, ∀ q ∉ P, v q = z → ∃ j, q = insideParam (e j) (φ j z)

variable [CompactSpace X] [BorderedRiemannSurface X] {v : X → ℂ} {P Q : Set X}

namespace IsStripMap

/-- **The sheets.** Off a finite set every point of the open strip is the centre of a disc with a
system of as many sheets as the degree. -/
theorem exists_sheets (hv : IsStripMap v P Q) :
    ∃ B : Set ℂ, B.Finite ∧ ∀ w : ℂ, w.re ∈ Ioo (0 : ℝ) 1 → w ∉ B →
      ∃ r > 0, ∃ (e : Fin P.ncard → OpenPartialHomeomorph X (EuclideanHalfSpace 2))
        (φ : Fin P.ncard → ℂ → ℂ), IsSheetSystem v (P ∪ Q) w r e φ := by
  obtain ⟨d, hd, -, hle, -, B₀, hB₀, hdeg⟩ := hv.exists_degree
  subst hd
  have hf := hv.isDiscMap
  have hnc := hv.isNowhereConstant
  refine ⟨B₀ ∪ v '' {q | ¬ DiscBranchedCover.IsSimplePoint (completion v P Q) q},
    hB₀.union ((hf.finite_not_isSimplePoint hnc).image v), fun w hw hwB => ?_⟩
  have hwI : w.re ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hw
  set F := {q | q ∉ P ∪ Q ∧ v q = w}
  have hFfin : F.Finite := (hle w hwI).1
  obtain ⟨pt, hpt, hptinj⟩ : ∃ pt : Fin P.ncard → X, range pt = F ∧ Function.Injective pt := by
    have : Finite F := hFfin.to_subtype
    have hc : Nat.card F = P.ncard := by
      rw [Nat.card_coe_set_eq]
      exact hdeg w hwI fun h => hwB (.inl h)
    let eqv := (Finite.equivFinOfCardEq hc).symm
    exact ⟨fun j => eqv j, by
      rw [show (fun j => (eqv j : X)) = Subtype.val ∘ eqv from rfl, range_comp, eqv.range_eq_univ,
        image_univ, Subtype.range_coe], Subtype.val_injective.comp eqv.injective⟩
  obtain ⟨W₀, hW₀, hWdisj⟩ := hFfin.t2_separation
  have hmem : ∀ j, pt j ∈ F := fun j => hpt.subset (mem_range_self j)
  have hlocal : ∀ j, ∃ r > 0, ∃ e ∈ atlas (EuclideanHalfSpace 2) X, ∃ φ : ℂ → ℂ,
      DifferentiableOn ℂ φ (Metric.ball w r) ∧ ∀ z ∈ Metric.ball w r,
        φ z ∈ insideTarget e ∧ v (insideParam e (φ z)) = z ∧
          insideParam e (φ z) ∈ W₀ (pt j) := by
    intro j
    obtain ⟨hqP, hvq⟩ := hmem j
    set q := pt j
    set e := chartAt (EuclideanHalfSpace 2) q
    have he : e ∈ atlas (EuclideanHalfSpace 2) X := chart_mem_atlas _ q
    have hqs : q ∈ e.source := mem_chart_source _ q
    have hb : q ∉ (𝓡∂ 2).boundary X := fun hb => by
      rcases hv.boundary q hb hqP with h | h <;> rw [hvq] at h
      · exact hw.1.ne' h
      · exact hw.2.ne h
    have hz₀ : toComplex (e q) ∈ insideTarget e := toComplex_mem_insideTarget he hqs
      (by rw [← (𝓡∂ 2).compl_boundary]; exact hb)
    set z₀ := toComplex (e q)
    have hq0 : insideParam e z₀ = q := insideParam_toComplex hqs
    obtain ⟨U, hU, hinj⟩ : DiscBranchedCover.IsSimplePoint (completion v P Q) q :=
      by_contra fun h => hwB (.inr ⟨q, h, hvq⟩)
    obtain ⟨O, hOsub, hO, hz₀O⟩ := _root_.mem_nhds_iff.1 (inter_mem
      ((isOpen_insideTarget e).mem_nhds hz₀) ((continuousAt_insideParam hz₀.2).preimage_mem_nhds
        (t := U ∩ W₀ q) (by rw [hq0]; exact inter_mem hU ((hW₀ q).2.mem_nhds (hW₀ q).1))))
    set f := v ∘ insideParam e
    have hfd : DifferentiableOn ℂ f O := (hv.holomorphic e he).mono fun z hz => (hOsub hz).1
    have hnotP : ∀ z ∈ O, insideParam e z ∉ P ∪ Q := fun z hz h =>
      (𝓡∂ 2).disjoint_interior_boundary.le_bot
        ⟨insideParam_mem_interior he (hOsub hz).1, hv.subset_boundary h⟩
    have hfi : InjOn f O := by
      intro a ha b hb hab
      have h1 := hinj (hOsub ha).2.1 (hOsub hb).2.1 (by
        rw [completion_of_notMem (hnotP a ha), completion_of_notMem (hnotP b hb)]
        exact congrArg toDisc hab)
      rw [← toComplex_insideParam (hOsub ha).1, ← toComplex_insideParam (hOsub hb).1, h1]
    have hne := StableMappingClass.Moduli.deriv_ne_zero_of_injOn hO hfd hfi hz₀O
    have hs : HasStrictDerivAt f (deriv f z₀) z₀ :=
      (hfd.analyticAt (hO.mem_nhds hz₀O)).hasStrictDerivAt
    set φ := hs.localInverse f (deriv f z₀) z₀ hne
    have hfz : f z₀ = w := by simp [f, hq0, hvq]
    have hR : ∀ᶠ z in 𝓝 w, f (φ z) = z := by
      rw [← hfz]
      exact hs.eventually_right_inverse hne
    have hφc : ContinuousAt φ w ∧ φ w = z₀ := by
      rw [← hfz]
      exact ⟨(hs.to_localInverse hne).hasDerivAt.continuousAt,
        (hs.eventually_left_inverse hne).self_of_nhds⟩
    have hφm : ∀ᶠ z in 𝓝 w, φ z ∈ O :=
      hφc.1.eventually_mem (hO.mem_nhds (hφc.2.symm ▸ hz₀O))
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hR.and hφm)
    refine ⟨r, hr, e, he, φ, fun z hz => ?_, fun z hz => ⟨(hOsub (hball z hz).2).1,
      (hball z hz).1, (hOsub (hball z hz).2).2.2⟩⟩
    obtain ⟨hfz', hzO⟩ := hball z hz
    have hd : HasDerivAt f (deriv f (φ z)) (φ z) :=
      (hfd.differentiableAt (hO.mem_nhds hzO)).hasDerivAt
    refine (HasDerivAt.of_local_left_inverse (f := f) (g := φ) ?_ hd
      (StableMappingClass.Moduli.deriv_ne_zero_of_injOn hO hfd hfi hzO)
      (by filter_upwards [Metric.isOpen_ball.mem_nhds hz] with a ha using (hball a ha).1)
      ).differentiableAt.differentiableWithinAt
    -- continuity of the inverse of an open map
    intro N hN
    rw [Filter.mem_map]
    have himg : f '' (N ∩ O) ∈ 𝓝 z := by
      conv => rw [← hfz']
      rcases ((hfd.analyticAt (hO.mem_nhds hzO))).eventually_constant_or_nhds_le_map_nhds with
        h | h
      · exfalso
        obtain ⟨a, ⟨hac, haO⟩, hane⟩ := (((h.and (hO.mem_nhds hzO)).filter_mono
          nhdsWithin_le_nhds).and (eventually_mem_nhdsWithin (s := {φ z}ᶜ))).exists
        exact hane (hfi haO hzO hac)
      · exact h (image_mem_map (inter_mem hN (hO.mem_nhds hzO)))
    filter_upwards [himg, Metric.isOpen_ball.mem_nhds hz] with a ⟨c, ⟨hcN, hcO⟩, hca⟩ ha
    show φ a ∈ N
    rwa [show φ a = c from hfi (hball a ha).2 hcO ((hball a ha).1.trans hca.symm)]
  choose r hr e he φ hφd hφ using hlocal
  obtain ⟨ρ, hρ, hρle⟩ : ∃ ρ > 0, Metric.ball w ρ ⊆ {z | z.re ∈ Ioo (0 : ℝ) 1} \ B₀ ∧
      ∀ j, ρ ≤ r j := by
    obtain ⟨ρ, hρ, hρs⟩ := Metric.isOpen_iff.1
      ((isOpen_Ioo.preimage Complex.continuous_re).sdiff hB₀.isClosed) w ⟨hw, fun h => hwB (.inl h)⟩
    rcases isEmpty_or_nonempty (Fin P.ncard) with h | h
    · exact ⟨ρ, hρ, hρs, fun j => isEmptyElim j⟩
    · obtain ⟨i, hi⟩ := Finite.exists_min r
      exact ⟨min ρ (r i), lt_min hρ (hr i),
        (Metric.ball_subset_ball (min_le_left _ _)).trans hρs,
        fun j => (min_le_right _ _).trans (hi j)⟩
  have hsub : ∀ j, Metric.ball w ρ ⊆ Metric.ball w (r j) := fun j =>
    Metric.ball_subset_ball (hρle.2 j)
  refine ⟨ρ, hρ, e, φ, fun z hz => (hρle.1 hz).1, he, fun j => (hφd j).mono (hsub j),
    fun j z hz => (hφ j z (hsub j hz)).1, fun j z hz => (hφ j z (hsub j hz)).2.1,
    ⟨fun j => W₀ (pt j), fun j => (hW₀ _).2, fun i j hij => hWdisj (hmem i) (hmem j)
      (hptinj.ne hij), fun j z hz => (hφ j z (hsub j hz)).2.2⟩, fun z hz q hq hvq => ?_⟩
  set σ := fun j => insideParam (e j) (φ j z)
  have hσinj : Function.Injective σ := fun i j hij => by
    by_contra hne
    exact disjoint_left.1 (hWdisj (hmem i) (hmem j) (hptinj.ne hne))
      (hφ i z (hsub i hz)).2.2 (by rw [show insideParam (e i) (φ i z) = _ from hij]
                                   exact (hφ j z (hsub j hz)).2.2)
  have hzI : z.re ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self (hρle.1 hz).1
  have hσmem : range σ ⊆ {p | p ∉ P ∪ Q ∧ v p = z} := range_subset_iff.2 fun j =>
    ⟨fun h => (𝓡∂ 2).disjoint_interior_boundary.le_bot
      ⟨insideParam_mem_interior (he j) (hφ j z (hsub j hz)).1, hv.subset_boundary h⟩,
      (hφ j z (hsub j hz)).2.1⟩
  have heq := eq_of_subset_of_ncard_le hσmem (by
    rw [hdeg z hzI (hρle.1 hz).2, ncard_range_of_injective hσinj, Nat.card_fin]) (hle z hzI).1
  obtain ⟨j, hj⟩ := heq.superset ⟨hq, hvq⟩
  exact ⟨j, hj.symm⟩

end IsStripMap

end StripCover
