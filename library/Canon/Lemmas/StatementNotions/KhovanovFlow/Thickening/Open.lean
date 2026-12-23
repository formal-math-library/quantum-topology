/-
The tube around an embedded permutohedron fills a neighbourhood in a quadrant.
-/
import Canon.Lemmas.Brouwer.InvarianceOfDomain
import Canon.Lemmas.StatementNotions.KhovanovFlow.Embeddings.Frontier
import Canon.Lemmas.StatementNotions.KhovanovFlow.PermutohedronFaces

/-!
# Tubes around a permutohedron are open in a quadrant

A permutohedron, thickened by a box, is embedded in a vector space of the same dimension.  If its
interior goes to a convex open set `O`, such as the inside of a quadrant, and its boundary goes to
the outside of `O`, then the image contains a neighbourhood in the closure of `O` of the value of
every point that is inside the box.

## Main results

* `StatementNotions.KhovanovFlow.eventually_mem_range_tube`: the image contains a neighbourhood.
-/

open Set Topology Filter Module

namespace StatementNotions.KhovanovFlow

variable {ι κ V : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [NormedAddCommGroup V]
  [NormedSpace ℝ V] [FiniteDimensional ℝ V] {S : Finset ι} {ε : ℝ}
  {F : permutohedron S × (κ → ℝ) → V}

omit [DecidableEq ι] in
/-- The image of a thickened permutohedron is a neighbourhood of the value of every point that lies
in no facet and inside the box. -/
theorem image_mem_nhds_of_slack_pos (hS : S.Nonempty) (hF : Continuous F)
    (hinj : ∀ z z', (∀ k, |z.2 k| ≤ ε) → (∀ k, |z'.2 k| ≤ ε) → F z = F z' → z = z')
    (hdim : S.card + Fintype.card κ = finrank ℝ V + 1) (p : permutohedron S)
    (hp : ∀ T ⊆ S, T ≠ ∅ → T ≠ S → 0 < slack p T) {b : κ → ℝ} (hb : ∀ k, |b k| < ε) :
    F '' {z | ∀ k, |z.2 k| ≤ ε} ∈ 𝓝 (F (p, b)) := by
  classical
  have h1 : ∀ᶠ z : tangent S × (κ → ℝ) in 𝓝 0, (p : ι → ℝ) + z.1 ∈ permutohedron S ∧
      ∀ k, |b k + z.2 k| < ε := by
    refine .and ?_ ?_
    · have hc : Tendsto (fun z : tangent S × (κ → ℝ) => (z.1 : ι → ℝ)) (𝓝 0) (𝓝 0) :=
        (continuous_subtype_val.comp continuous_fst).tendsto' 0 0 rfl
      refine (hc.eventually (eventually_add_mem_permutohedron p.2)).mono fun z hz =>
        hz z.1.2 fun T hT hT0 => ?_
      by_cases h1 : T = ∅
      · simp [h1]
      by_cases h2 : T = S
      · rw [h2, z.1.2.2]
      exact absurd hT0 (hp T hT h1 h2).ne'
    · refine eventually_all.2 fun k => ?_
      have hc : Continuous fun z : tangent S × (κ → ℝ) => |b k + z.2 k| := by fun_prop
      refine hc.continuousAt.eventually_lt_const ?_
      simpa using hb k
  obtain ⟨U, hU, hUo, hU0⟩ := eventually_nhds_iff.1 h1
  set f : tangent S × (κ → ℝ) → V := fun z =>
    if h : (p : ι → ℝ) + z.1 ∈ permutohedron S then F (⟨_, h⟩, b + z.2) else 0 with hf
  have hfU : ∀ z (hz : z ∈ U), f z = F (⟨_, (hU z hz).1⟩, b + z.2) := fun z hz =>
    dif_pos (hU z hz).1
  have hcont : ContinuousOn f U := by
    refine continuousOn_iff_continuous_domRestrict.2 ?_
    have h2 : U.domRestrict f =
        fun z : U => F (⟨_, (hU z z.2).1⟩, b + (z : tangent S × (κ → ℝ)).2) :=
      funext fun z => hfU z z.2
    rw [h2]
    exact hF.comp ((Continuous.subtype_mk (by fun_prop) _).prodMk (by fun_prop))
  have hfinj : InjOn f U := by
    intro z hz z' hz' h
    rw [hfU z hz, hfU z' hz'] at h
    have h2 := hinj _ _ (fun k => ((hU z hz).2 k).le) (fun k => ((hU z' hz').2 k).le) h
    obtain ⟨h3, h4⟩ := Prod.mk.inj h2
    exact Prod.ext (Subtype.ext (add_left_cancel (Subtype.ext_iff.1 h3))) (add_left_cancel h4)
  have hfin : finrank ℝ (tangent S × (κ → ℝ)) = finrank ℝ V := by
    have h2 := finrank_tangent hS
    rw [finrank_prod, finrank_fintype_fun_eq_card]
    omega
  have hopen := Brouwer.isOpen_image_of_injOn_of_finrank_eq hfin hUo hcont hfinj
  have hf0 : f 0 = F (p, b) := by
    rw [hfU 0 hU0]
    congr 2
    · exact Subtype.ext (add_zero _)
    · exact add_zero b
  refine mem_of_superset (hopen.mem_nhds ⟨0, hU0, hf0⟩) ?_
  rintro _ ⟨z, hz, rfl⟩
  exact ⟨_, fun k => ((hU z hz).2 k).le, (hfU z hz).symm⟩

/-- **Tubes are open in a quadrant.**  Let a permutohedron, thickened by a box, be embedded in a
vector space of the same dimension.  If exactly the points in no facet have values in the convex
open set `O`, then the image contains a neighbourhood in the closure of `O` of the value of every
point inside the box. -/
theorem eventually_mem_range_tube (hS : S.Nonempty) (hF : Continuous F)
    (hinj : ∀ z z', (∀ k, |z.2 k| ≤ ε) → (∀ k, |z'.2 k| ≤ ε) → F z = F z' → z = z')
    (hdim : S.card + Fintype.card κ = finrank ℝ V + 1) {O : Set V} (hO : IsOpen O)
    (hOc : Convex ℝ O) (hFO : ∀ p b, (∀ k, |b k| ≤ ε) →
      (F (p, b) ∈ O ↔ ∀ T ⊆ S, T ≠ ∅ → T ≠ S → 0 < slack p T)) (p : permutohedron S)
    {b : κ → ℝ} (hb : ∀ k, |b k| < ε) :
    ∀ᶠ v in 𝓝 (F (p, b)), v ∈ closure O → ∃ p' b', (∀ k, |b' k| ≤ ε) ∧ F (p', b') = v := by
  have hP : CompactSpace (permutohedron S) :=
    isCompact_iff_compactSpace.1 (isCompact_permutohedron S)
  set D : Set (κ → ℝ) := {b | ∀ k, |b k| ≤ ε} with hD
  have hDc : IsCompact D := by
    have : D = Set.pi univ fun _ => Icc (-ε) ε := by
      ext b
      exact ⟨fun h k _ => abs_le.1 (h k), fun h k => abs_le.2 (h k (mem_univ k))⟩
    rw [this]
    exact isCompact_univ_pi fun _ => isCompact_Icc
  have : CompactSpace D := isCompact_iff_compactSpace.1 hDc
  set E : Unit → permutohedron S × D → V := fun _ z => F (z.1, z.2) with hE
  have hEc : Continuous (Function.uncurry E) := by
    change Continuous fun z : Unit × permutohedron S × D => F (z.2.1, z.2.2)
    fun_prop
  set B : Set (permutohedron S × D) := {z | ∃ k, ε ≤ |(z.2 : κ → ℝ) k|} with hB
  have hBc : IsClosed B := by
    have : B = ⋃ k, {z | ε ≤ |(z.2 : κ → ℝ) k|} := by
      ext z
      simp [hB]
    rw [this]
    exact isClosed_iUnion_of_finite fun k => isClosed_le continuous_const
      ((continuous_apply k).comp (continuous_subtype_val.comp continuous_snd)).abs
  have hrange : range (E ()) = F '' {z | ∀ k, |z.2 k| ≤ ε} := by
    ext v
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨_, z.2.2, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨(z.1, ⟨z.2, hz⟩), rfl⟩
  set a : permutohedron S × D := (p, ⟨b, fun k => (hb k).le⟩) with ha
  have hacl : a ∈ closure (E () ⁻¹' O) := by
    -- the points of the segment to the centre are in no facet
    have hc := faceCenter_mem (Finset.empty_subset S)
    have hmem : ∀ s : unitInterval, (1 - (s : ℝ)) • (p : ι → ℝ) + (s : ℝ) • faceCenter S ∅ ∈
        permutohedron S := fun s =>
      convex_permutohedron S p.2 hc (sub_nonneg.2 s.2.2) s.2.1 (by ring)
    set γ : unitInterval → permutohedron S × D := fun s => (⟨_, hmem s⟩, a.2) with hγ
    have hγc : Continuous γ := (Continuous.subtype_mk (by fun_prop) _).prodMk continuous_const
    have hγ0 : γ 0 = a := Prod.ext (Subtype.ext (by simp [hγ, ha])) rfl
    have : (𝓝[>] (0 : unitInterval)).NeBot := nhdsGT_neBot_of_exists_gt ⟨1, zero_lt_one⟩
    rw [← hγ0]
    refine mem_closure_of_tendsto (hγc.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))) ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    refine (hFO _ _ a.2.2).2 fun T hT hT0 hTS => ?_
    change 0 < slack ((1 - (s : ℝ)) • (p : ι → ℝ) + (s : ℝ) • faceCenter S ∅) T
    rw [slack_combo (by ring)]
    have h1 := half_le_slack_faceCenter hT hT0 hT0 hTS
    have h2 : (0 : ℝ) < s := hs
    have h3 : 0 ≤ (1 - (s : ℝ)) * slack p T :=
      mul_nonneg (sub_nonneg.2 s.2.2) (slack_nonneg p.2 hT)
    have h4 : 0 < (s : ℝ) * slack (faceCenter S ∅) T := mul_pos h2 (by linarith)
    linarith
  have haB : E () a ∉ E () '' B := by
    rintro ⟨z, ⟨k, hk⟩, hz⟩
    have h1 := hinj (z.1, z.2) (p, b) z.2.2 (fun k => (hb k).le) hz
    have h2 : (z.2 : κ → ℝ) = b := (Prod.mk.inj h1).2
    rw [h2] at hk
    exact absurd (hb k) (not_lt.2 hk)
  obtain ⟨W, hW, hWE⟩ := exists_nhds_eventually_subset_range hEc hO hOc hBc (l := ())
    (Eventually.of_forall fun _ z hz hzO => by
      rw [hrange]
      refine image_mem_nhds_of_slack_pos hS hF hinj hdim z.1 ((hFO _ _ z.2.2).1 hzO) fun k => ?_
      exact not_le.1 fun h => hz ⟨k, h⟩) hacl haB
  have hWE' := hWE.self_of_nhds
  filter_upwards [hW] with v hv hvO
  obtain ⟨z, hz⟩ := hWE' ⟨hv, hvO⟩
  exact ⟨z.1, z.2, z.2.2, hz⟩

end StatementNotions.KhovanovFlow
