/-
A branched cover of the disc read over the strip.
-/
import Canon.Lemmas.FloerAnalysis.TRI.TriangleStrip
import Canon.Lemmas.RiemannSurface.StripCover

/-!
# The map to the strip of a cover of the disc

A nowhere constant map `f` of a compact Riemann surface with boundary to the closed disc,
holomorphic inside and sending the boundary to the circle, gives a map to the strip, the points over
`1` and `-1` being the punctures at the two ends; `f` is the completion of that map.

## Main results

* `StripCover.toDisc_stripInv`: the two identifications are inverse.
* `DiscBranchedCover.IsDiscMap.isStripMap_stripInv`: the map to the strip.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric HeegaardFloer FloerAnalysis

noncomputable section

namespace StripCover

/-- A point of the closed disc other than `±1` comes from the point of the strip it goes to. -/
theorem toDisc_stripInv {ζ : ℂ} (hζ : ‖ζ‖ ≤ 1) (h1 : ζ ≠ 1) (h2 : ζ ≠ -1) :
    (stripInv (-Complex.I * ζ)).re ∈ Icc (0 : ℝ) 1 ∧
      toDisc (stripInv (-Complex.I * ζ)) = ζ := by
  have hn : ‖-Complex.I * ζ‖ ≤ 1 := by simpa using hζ
  have e1 : -Complex.I * ζ ≠ -Complex.I := fun e => h1 (by
    linear_combination Complex.I * e + (ζ - 1) * Complex.I_mul_I)
  have e2 : -Complex.I * ζ ≠ Complex.I := fun e => h2 (by
    linear_combination Complex.I * e + (ζ + 1) * Complex.I_mul_I)
  have hd : ∀ z : ℂ, -Complex.I * toDisc z = stripMap z := fun z => by
    rw [toDisc, stripMap, ← mul_div_assoc, mul_comm Complex.I (Real.pi : ℂ)]
  refine ⟨FloerAnalysis.re_stripInv_mem hn e1 e2, mul_left_cancel₀ (by simp : -Complex.I ≠ 0) ?_⟩
  rw [hd, stripMap_stripInv_of_ne hn e1 e2]

end StripCover

namespace DiscBranchedCover

open EuclideanHalfSpace

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  [BorderedRiemannSurface X] [CompactSpace X] {f : X → ℂ} {v : X → ℂ} {P Q : Set X}

namespace IsDiscMap

variable (hf : IsDiscMap f) (hnc : IsNowhereConstant f)
include hf hnc

/-- Every component is mapped onto the closed disc. -/
theorem exists_mem_connectedComponent {ζ : ℂ} (hζ : ‖ζ‖ ≤ 1) (q : X) :
    ∃ p ∈ connectedComponent q, f p = ζ := by
  have : LocallyConnectedSpace X := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) X
  set C := connectedComponent q
  have hC : IsClosed (f '' C) :=
    (isClosed_connectedComponent.isCompact.image hf.continuous).isClosed
  have : PreconnectedSpace (closedBall (0 : ℂ) 1) :=
    Subtype.preconnectedSpace (convex_closedBall (0 : ℂ) 1).isPreconnected
  set K : Set (closedBall (0 : ℂ) 1) := Subtype.val ⁻¹' (f '' C)
  have hK : IsClopen K := by
    refine ⟨hC.preimage continuous_subtype_val, isOpen_iff_mem_nhds.2 ?_⟩
    rintro z ⟨p, hp, hpz⟩
    obtain ⟨n, hn, hU⟩ := hf.exists_local_fibres hnc p
    obtain ⟨U, hUC, -, -, -, -, hev⟩ := hU C (isOpen_connectedComponent.mem_nhds hp)
    rw [hpz] at hev
    filter_upwards [(continuous_subtype_val.tendsto z).eventually hev] with z' hz'
    by_cases hzp : (z' : ℂ) = z
    · exact ⟨p, hp, hpz.trans hzp.symm⟩
    obtain ⟨r, hr, hrz⟩ := nonempty_of_ncard_ne_zero
      ((hz' (mem_closedBall_zero_iff.1 z'.2) hzp).1.symm ▸ hn.ne')
    exact ⟨r, hUC hr, hrz⟩
  have huniv := hK.eq_univ ⟨⟨f q, mem_closedBall_zero_iff.2 (hf.norm_le q)⟩,
    q, mem_connectedComponent, rfl⟩
  exact (huniv ▸ mem_univ _ : (⟨ζ, mem_closedBall_zero_iff.2 hζ⟩ : closedBall (0 : ℂ) 1) ∈ K)

variable (hv : ∀ q, v q = stripInv (-Complex.I * f q)) (hP : ∀ q, q ∈ P ↔ f q = 1)
  (hQ : ∀ q, q ∈ Q ↔ f q = -1)
include hv hP hQ

omit [BorderedRiemannSurface X] [CompactSpace X] hnc in
/-- Off the punctures the map lies over the strip, and over the disc it is the map it came from. -/
theorem re_mem_and_toDisc_eq {q : X} (hq : q ∉ P ∪ Q) :
    (v q).re ∈ Icc (0 : ℝ) 1 ∧ StripCover.toDisc (v q) = f q := by
  rw [hv q]
  exact StripCover.toDisc_stripInv (hf.norm_le q) (fun e => hq (.inl ((hP q).2 e)))
    fun e => hq (.inr ((hQ q).2 e))

/-- **The map to the strip.** -/
theorem isStripMap_stripInv : StripCover.IsStripMap v P Q := by
  have hPQ : P ∪ Q = f ⁻¹' {1} ∪ f ⁻¹' {-1} := by
    ext q
    simp [hP q, hQ q]
  have key : ∀ (q : X) (c : ℂ), f q = c → Tendsto (fun r => -Complex.I * f r) (𝓝[≠] q)
      (𝓝[closedBall 0 1 \ {-Complex.I * c}] (-Complex.I * c)) := fun q c hc => by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · subst hc
      exact ((hf.continuous.const_mul _).tendsto q).mono_left nhdsWithin_le_nhds
    · filter_upwards [nhdsWithin_le_nhds (((hf.finite_fibre hnc c).subset
        (sdiff_subset (t := {q}))).isClosed.isOpen_compl.mem_nhds fun e => e.2 rfl),
        self_mem_nhdsWithin] with r hr hne
      exact ⟨by simpa using hf.norm_le r, fun e => hr ⟨mul_left_cancel₀ (by simp) e, hne⟩⟩
  constructor
  · rw [hPQ]
    exact (hf.finite_fibre hnc 1).union (hf.finite_fibre hnc (-1))
  · rintro q (hq | hq) <;> refine hf.mem_boundary_of_norm_eq_one hnc ?_
    · rw [(hP q).1 hq, norm_one]
    · rw [(hQ q).1 hq, norm_neg, norm_one]
  · refine disjoint_left.2 fun q h1 h2 => ?_
    have := ((hP q).1 h1).symm.trans ((hQ q).1 h2)
    norm_num at this
  · refine (continuousOn_stripInv.comp (hf.continuous.const_mul _).continuousOn
      fun q hq => ⟨by simpa using hf.norm_le q, ?_⟩).congr fun q _ => hv q
    rintro (e | e)
    · exact hq (.inl ((hP q).2 (by linear_combination Complex.I * e + (f q - 1) * Complex.I_mul_I)))
    · exact hq (.inr ((hQ q).2 (by
        rw [mem_singleton_iff] at e
        linear_combination Complex.I * e + (f q + 1) * Complex.I_mul_I)))
  · intro e he
    have hball : ∀ z ∈ {z : ℂ | 0 < z.im ∧ ofComplex z ∈ e.target},
        -Complex.I * f (param e z) ∈ ball (0 : ℂ) 1 := fun z hz => by
      have hzh : z ∈ half e := ⟨hz.1.le, hz.2⟩
      have hn : ‖f (param e z)‖ ≠ 1 := fun e1 => hz.1.ne' (by
        rw [← coord_param e hzh]
        exact (coord_im_eq_zero_iff he (param_mem_source e hzh)).2
          (hf.mem_boundary_of_norm_eq_one hnc e1))
      simpa using (hf.norm_le _).lt_of_ne hn
    exact (differentiableOn_stripInv.comp ((hf.holomorphic e he).const_mul _) hball).congr
      fun z _ => hv _
  · exact fun q hq => (hf.re_mem_and_toDisc_eq hv hP hQ hq).1
  · intro q hb hq
    obtain ⟨hre, hd⟩ := hf.re_mem_and_toDisc_eq hv hP hQ hq
    by_contra! hne
    have h1 := norm_stripMap_lt (hre.1.lt_of_ne' hne.1) (hre.2.lt_of_ne hne.2)
    have he : ‖StripCover.toDisc (v q)‖ = ‖stripMap (v q)‖ := by
      rw [StripCover.toDisc, stripMap, mul_comm Complex.I (Real.pi : ℂ), neg_mul, neg_div,
        norm_neg, mul_div_assoc, norm_mul, Complex.norm_I, one_mul]
    rw [← he, hd, hf.norm_boundary q hb] at h1
    exact lt_irrefl _ h1
  · intro q hq
    have h1 := key q 1 ((hP q).1 hq)
    rw [mul_one] at h1
    have h2 := tendsto_stripInv_inv_mul_atBot (r := 1) one_ne_zero
    simp only [inv_one, one_mul] at h2
    exact ((h2.mono_left (nhdsWithin_mono _ (sdiff_subset_compl _ _))).comp h1).congr
      fun r => by rw [Function.comp_apply, hv r]
  · intro q hq
    have h1 := key q (-1) ((hQ q).1 hq)
    rw [mul_neg_one, neg_neg] at h1
    have h2 := tendsto_stripInv_inv_mul_atTop (r := 1) one_ne_zero
    simp only [inv_one, one_mul, norm_one] at h2
    exact (h2.comp h1).congr fun r => by rw [Function.comp_apply, hv r]
  · exact fun q =>
      let ⟨p, hp, hp1⟩ := hf.exists_mem_connectedComponent hnc (ζ := 1) (by simp) q
      ⟨p, hp, (hP p).2 hp1⟩

end IsDiscMap

end DiscBranchedCover

end
