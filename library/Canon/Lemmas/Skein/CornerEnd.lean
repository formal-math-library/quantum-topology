/-
In a compact marked surface a boundary puncture is a marked point of the boundary.
-/
import Canon.Lemmas.Skein.ThreeEdgesCorner
import Mathlib.Topology.Separation.Hausdorff

/-!
# Boundary punctures of a compact marked surface

Let the surface `S` be a compact Hausdorff space `M` without a finite set of marked points.  A
chart of `S` at a boundary puncture tends to one of the marked points, and this point is a limit
of boundary points of `S`.

## Main statements

* `Skein.IsOrientedCorner.exists_tendsto_marked`: the chart tends to a marked point in the closure
  of the boundary.
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

namespace Skein

open PuncturedHalfPlane

/-- The punctured square `x₀ < δ`, `|x₁| < δ` of the half-plane around the origin is connected:
it is the union of its two quadrants and its open part, which are convex and overlap. -/
theorem isPreconnected_puncturedSquare {δ : ℝ} (hδ : 0 < δ) :
    IsPreconnected {x : EuclideanHalfSpace 2 | x ≠ 0 ∧ x.1 0 < δ ∧ |x.1 1| < δ} := by
  set g : ℝ × ℝ → EuclideanHalfSpace 2 := fun z => pt (max z.1 0) z.2 (le_max_right _ _) with hg
  have hgc : Continuous g := by
    refine Continuous.subtype_mk ?_ _
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact continuous_fst.max continuous_const
    · exact continuous_snd
  have e : {x : EuclideanHalfSpace 2 | x ≠ 0 ∧ x.1 0 < δ ∧ |x.1 1| < δ} =
      g '' (Ico 0 δ ×ˢ Ioo 0 δ ∪ Ioo 0 δ ×ˢ Ioo (-δ) δ ∪ Ico 0 δ ×ˢ Ioo (-δ) 0) := by
    ext x
    constructor
    · rintro ⟨hx, h0, h1⟩
      obtain ⟨h1, h1'⟩ := abs_lt.1 h1
      refine ⟨(x.1 0, x.1 1), ?_, ext_val (by simp [hg, max_eq_left x.2]) (by simp [hg])⟩
      rcases lt_trichotomy (x.1 1) 0 with h | h | h
      · exact Or.inr ⟨⟨x.2, h0⟩, h1, h⟩
      · refine Or.inl (Or.inr ⟨⟨lt_of_le_of_ne x.2 fun e => ?_, h0⟩, h1, h1'⟩)
        rcases val_ne_zero_of_ne hx with h' | h'
        exacts [h' e.symm, h' h]
      · exact Or.inl (Or.inl ⟨⟨x.2, h0⟩, h, h1'⟩)
    · rintro ⟨⟨a, b⟩, (⟨ha, hb⟩ | ⟨ha, hb⟩) | ⟨ha, hb⟩, rfl⟩
      · simp only [mem_Ico, mem_Ioo] at ha hb
        refine ⟨ne_zero_of_val (Or.inr (by simp [hg, hb.1.ne'])), by simp [hg, ha.2, hδ], ?_⟩
        simp only [hg, pt_val_one, abs_lt]
        exact ⟨by linarith [hb.1], hb.2⟩
      · simp only [mem_Ioo] at ha hb
        refine ⟨ne_zero_of_val (Or.inl (by simp [hg, max_eq_left ha.1.le, ha.1.ne'])),
          by simp [hg, ha.2, hδ], ?_⟩
        simpa [hg, abs_lt] using hb
      · simp only [mem_Ico, mem_Ioo] at ha hb
        refine ⟨ne_zero_of_val (Or.inr (by simp [hg, hb.2.ne])), by simp [hg, ha.2, hδ], ?_⟩
        simp only [hg, pt_val_one, abs_lt]
        exact ⟨hb.1, by linarith [hb.2]⟩
  rw [e]
  refine IsPreconnected.image ?_ g hgc.continuousOn
  refine ((isPreconnected_Ico.prod isPreconnected_Ioo).union (δ / 2, δ / 2) ?_ ?_
    (isPreconnected_Ioo.prod isPreconnected_Ioo)).union (δ / 2, -(δ / 2)) ?_ ?_
    (isPreconnected_Ico.prod isPreconnected_Ioo)
  all_goals simp only [mem_union, mem_prod, mem_Ico, mem_Ioo]
  · constructor <;> constructor <;> linarith
  · constructor <;> constructor <;> linarith
  · right
    constructor <;> constructor <;> linarith
  · constructor <;> constructor <;> linarith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

/-- **A boundary puncture of a compact marked surface is a marked point of the boundary.**  Let
the surface `S` lie in the compact Hausdorff space `M` as the complement of a finite set of
points.  Then every chart of `S` at a boundary puncture tends to one of these points, which is a
limit of boundary points of `S`. -/
theorem IsOrientedCorner.exists_tendsto_marked {M : Type*} [TopologicalSpace M] [CompactSpace M]
    [T2Space M] {i : S → M} (hi : Topology.IsEmbedding i) (hP : (range i)ᶜ.Finite)
    {o : Manifold.Orientation I S} {ψ : EuclideanHalfSpace 2 → S} (hψ : IsOrientedCorner o ψ) :
    ∃ p ∈ (range i)ᶜ, p ∈ closure (i '' I.boundary S) ∧
      Tendsto (fun x => i (ψ x)) (𝓝[≠] 0) (𝓝 p) := by
  obtain ⟨V, hV, hVd⟩ := hP.t2_separation
  -- near the puncture the chart is near the marked points
  have hout : ∀ U : Set M, IsOpen U → (range i)ᶜ ⊆ U → ∃ δ : ℝ, 0 < δ ∧
      ∀ x : EuclideanHalfSpace 2, x ≠ 0 → x.1 0 < δ → |x.1 1| < δ → i (ψ x) ∈ U := by
    intro U hU hPU
    have hK : IsCompact (i ⁻¹' Uᶜ) :=
      hi.isInducing.isCompact_preimage' hU.isClosed_compl.isCompact fun y hy => by
        by_contra h
        exact hy (hPU h)
    obtain ⟨δ, hδ, h⟩ := hψ.exists_pos_forall_notMem hK
    exact ⟨δ, hδ, fun x hx h0 h1 => by simpa using h x hx h0 h1⟩
  obtain ⟨δ, hδ, hin⟩ := hout (⋃ q ∈ (range i)ᶜ, V q) (isOpen_biUnion fun q _ => (hV q).2)
    fun q hq => mem_biUnion hq (hV q).1
  set Q := {x : EuclideanHalfSpace 2 | x ≠ 0 ∧ x.1 0 < δ ∧ |x.1 1| < δ} with hQ
  have hb0 : bd (δ / 2) ∈ Q := by
    refine ⟨ne_zero_of_val (Or.inr (by simp [bd, hδ.ne'])), by simp [bd, hδ], ?_⟩
    simp [bd, abs_of_pos (half_pos hδ)]
    linarith
  have hpre : IsPreconnected ((fun x => i (ψ x)) '' Q) :=
    (isPreconnected_puncturedSquare hδ).image _
      (hi.continuous.comp_continuousOn (hψ.1.continuousOn.mono fun x hx => hx.1))
  obtain ⟨p, hp, hp0⟩ : ∃ p ∈ (range i)ᶜ, i (ψ (bd (δ / 2))) ∈ V p := by
    have := hin _ hb0.1 hb0.2.1 hb0.2.2
    simpa only [mem_iUnion, exists_prop] using this
  -- the punctured square goes into the neighbourhood of one marked point
  have hsub : (fun x => i (ψ x)) '' Q ⊆ V p := by
    refine hpre.subset_left_of_subset_union (hV p).2
      (isOpen_biUnion fun q (_ : q ∈ (range i)ᶜ \ {p}) => (hV q).2) ?_ ?_
      ⟨_, mem_image_of_mem _ hb0, hp0⟩
    · refine disjoint_left.2 fun y hy hy' => ?_
      obtain ⟨q, ⟨hq, hqp⟩, hyq⟩ := mem_iUnion₂.1 hy'
      exact disjoint_left.1 (hVd hp hq (Ne.symm hqp)) hy hyq
    · rintro _ ⟨x, hx, rfl⟩
      obtain ⟨q, hq, hxq⟩ := mem_iUnion₂.1 (hin x hx.1 hx.2.1 hx.2.2)
      by_cases hqp : q = p
      · exact Or.inl (hqp ▸ hxq)
      · exact Or.inr (mem_biUnion ⟨hq, hqp⟩ hxq)
  have hev : ∀ ε : ℝ, 0 < ε → ∀ᶠ x in 𝓝[≠] (0 : EuclideanHalfSpace 2),
      x ≠ 0 ∧ x.1 0 < ε ∧ |x.1 1| < ε := by
    intro ε hε
    have hc : ∀ k : Fin 2, Continuous fun x : EuclideanHalfSpace 2 => x.1 k := fun k =>
      (EuclideanSpace.proj k).continuous.comp continuous_subtype_val
    have h : {x : EuclideanHalfSpace 2 | x.1 0 < ε ∧ |x.1 1| < ε} ∈
        𝓝 (0 : EuclideanHalfSpace 2) :=
      ((isOpen_lt (hc 0) continuous_const).inter
        (isOpen_lt (hc 1).abs continuous_const)).mem_nhds ⟨hε, by
          change |(0 : EuclideanHalfSpace 2).1 1| < ε
          rw [show (0 : EuclideanHalfSpace 2).1 1 = 0 from rfl, abs_zero]
          exact hε⟩
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds h] with x hx hx'
    exact ⟨hx, hx'.1, hx'.2⟩
  have htend : Tendsto (fun x => i (ψ x)) (𝓝[≠] 0) (𝓝 p) := by
    refine (nhds_basis_opens p).tendsto_right_iff.2 ?_
    rintro W ⟨hpW, hW⟩
    obtain ⟨ε, hε, hinW⟩ := hout (W ∪ ⋃ q ∈ (range i)ᶜ \ {p}, V q)
      (hW.union (isOpen_biUnion fun q _ => (hV q).2)) (fun q hq => by
        by_cases hqp : q = p
        · exact Or.inl (hqp ▸ hpW)
        · exact Or.inr (mem_biUnion ⟨hq, hqp⟩ (hV q).1))
    filter_upwards [hev δ hδ, hev ε hε] with x hx hx'
    rcases hinW x hx'.1 hx'.2.1 hx'.2.2 with h | h
    · exact h
    · obtain ⟨q, ⟨hq, hqp⟩, hxq⟩ := mem_iUnion₂.1 h
      exact absurd hxq (disjoint_left.1 (hVd hp hq (Ne.symm hqp)) (hsub ⟨x, hx, rfl⟩))
  refine ⟨p, hp, ?_, htend⟩
  have hb : Tendsto bd (𝓝[≠] (0 : ℝ)) (𝓝[≠] (0 : EuclideanHalfSpace 2)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun s hs =>
      ne_zero_of_val (Or.inr (by simpa [bd] using hs))⟩
    have e : bd 0 = (0 : EuclideanHalfSpace 2) :=
      ext_val (by rw [bd, pt_val_zero]; rfl) (by rw [bd, pt_val_one]; rfl)
    rw [← e]
    exact continuous_bd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto (htend.comp hb) (eventually_nhdsWithin_of_forall fun s hs => ?_)
  exact ⟨_, (hψ.2.2.2.1 _ (ne_zero_of_val (Or.inr (by simpa [bd] using hs)))).2 (by simp [bd]),
    rfl⟩

end Skein
