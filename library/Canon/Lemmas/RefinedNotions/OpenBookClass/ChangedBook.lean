/-
Twist annuli of an open book that is changed near its binding.
-/
import Canon.Lemmas.RefinedNotions.OpenBookClass.InnerTube
import Canon.Lemmas.FurtherProofs.ContactClass.Untwist.Monodromy

/-!
# Twist annuli off a tube

An open book with connected binding may be changed inside a tube about its binding.  The twist
annuli off the tube stay twist annuli.

## Main results

* `RefinedNotions.OpenBookClass.isTwistAnnulus_of_eqOn`
-/

open Set Function Filter Topology
open scoped Manifold ContDiff Real ComplexConjugate

noncomputable section

namespace RefinedNotions.OpenBookClass

open FurtherProofs.ContactClass

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {K : Knot.Link (𝓡 3) M 1}
  {T : Knot.Tube K} {ρ : M → ℂ} {H : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M} {A : ℂ → M}

/-- The points of the tube on the page of angle `π`. -/
theorem tube_mem_page (h : IsTurnedBook o T ρ H) (i : Fin 1) (t : ℝ) {r : ℝ} (hr : 0 < r) :
    T i (t, -r) ∈ {q | ρ q = -1} \ K.carrier := by
  have h1 : (-r : ℂ) ≠ 0 := neg_ne_zero.2 (Complex.ofReal_ne_zero.2 hr.ne')
  refine ⟨?_, FarFloer.Contact.notMem_iUnion_range_of_ne_zero T i t h1⟩
  rw [mem_ofPred_eq, h.angle_tube i t _ h1, norm_neg, Complex.norm_real, Real.norm_of_nonneg hr.le,
    neg_div, div_self (Complex.ofReal_ne_zero.2 hr.ne')]

/-- The points of the page of angle `π` in the tube. -/
theorem eq_of_tube_mem_page (h : IsTurnedBook o T ρ H) {i : Fin 1} {t : ℝ} {w : ℂ}
    (hw : T i (t, w) ∈ {q | ρ q = -1} \ K.carrier) : w = -(‖w‖ : ℂ) ∧ 0 < ‖w‖ := by
  have h0 : w ≠ 0 := fun h0 => hw.2 (mem_iUnion.2 ⟨i, t, by rw [h0, T.core]⟩)
  have h1 : ρ (T i (t, w)) = -1 := hw.1
  rw [h.angle_tube i t w h0, div_eq_iff (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 h0)),
    neg_one_mul] at h1
  exact ⟨h1, norm_pos_iff.2 h0⟩

/-- If the binding is connected, the core of a twist annulus off the tube does not separate the
page. -/
theorem isPreconnected_page_sdiff_core (h : IsTurnedBook o T ρ H) (hA : IsTwistAnnulus o K ρ A)
    (hAT : ∀ z ∈ ring, A z ∉ T.closedTube) :
    IsPreconnected (({q | ρ q = -1} \ K.carrier) \ A '' Metric.sphere 0 (3 / 2)) := by
  have hcore : ∀ {x}, x ∈ T.closedTube → x ∉ A '' Metric.sphere 0 (3 / 2) := by
    rintro _ hx ⟨z, hz, rfl⟩
    rw [mem_sphere_zero_iff_norm] at hz
    exact hAT z (by constructor <;> norm_num [hz]) hx
  -- the part of the page near the binding is connected
  let N : Set M := (fun p : ℝ × ℝ => T 0 (p.1, -(p.2 : ℂ))) '' (univ ×ˢ Ioo 0 1)
  have hN : IsPreconnected N := (isPreconnected_univ.prod isPreconnected_Ioo).image _
    ((T.continuous 0).comp (by fun_prop)).continuousOn
  have hNS : N ⊆ ({q | ρ q = -1} \ K.carrier) \ A '' Metric.sphere 0 (3 / 2) := by
    rintro _ ⟨⟨t, r⟩, ⟨-, hr⟩, rfl⟩
    refine ⟨tube_mem_page h 0 t hr.1, hcore (mem_iUnion.2 ⟨0, _, ⟨mem_univ _, ?_⟩, rfl⟩)⟩
    rw [mem_closedBall_zero_iff, norm_neg, Complex.norm_real, Real.norm_of_nonneg hr.1.le]
    exact hr.2.le
  have hx : T 0 (0, -((1 / 2 : ℝ) : ℂ)) ∈ N := ⟨(0, 1 / 2), ⟨mem_univ _, by norm_num⟩, rfl⟩
  refine isPreconnected_of_forall _ fun y hy =>
    ⟨connectedComponentIn _ y ∪ N, union_subset (connectedComponentIn_subset _ _) hNS, Or.inr hx,
      Or.inl (mem_connectedComponentIn hy), ?_⟩
  refine isPreconnected_connectedComponentIn.union' ?_ hN
  obtain ⟨b, hb, hbK⟩ := hA.nonempty_closure_inter y hy
  obtain ⟨x, hxT, hx⟩ := mem_closure_iff.1 hb _ T.isOpen_openTube (carrier_subset_openTube T hbK)
  refine ⟨x, hx, ?_⟩
  obtain ⟨i, ⟨t, w⟩, ⟨-, hw⟩, rfl⟩ := mem_iUnion.1 hxT
  obtain rfl : i = 0 := Subsingleton.elim _ _
  obtain ⟨h1, h2⟩ := eq_of_tube_mem_page h (connectedComponentIn_subset _ _ hx).1
  exact ⟨(t, ‖w‖), ⟨mem_univ _, h2, mem_ball_zero_iff.1 hw⟩, congrArg (fun z => T 0 (t, z)) h1.symm⟩

variable [T2Space M] [CompactSpace M] [ConnectedSpace M] {K' : Knot.Link (𝓡 3) M 1}
  {T' : Knot.Tube K'} {ρ' : M → ℂ} {H' : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M}

/-- **Twist annuli off the tube stay twist annuli** when the open book is changed in the tube. -/
theorem isTwistAnnulus_of_eqOn (h : IsTurnedBook o T ρ H) (hA : IsTwistAnnulus o K ρ A)
    (hAT : ∀ z ∈ ring, A z ∉ T.closedTube) (h' : IsTurnedBook o T' ρ' H')
    (hT' : ∀ i p, T' i p ∈ T.openTube) {C : Set M} (hC : IsClosed C) (hCT : C ⊆ T.openTube)
    (hρ : ∀ x ∉ C, ρ' x = ρ x) : IsTwistAnnulus o K' ρ' A := by
  have hoc := openTube_subset_closedTube T
  have hK' : K'.carrier ⊆ T.openTube := iUnion_subset fun i => by
    rintro _ ⟨t, rfl⟩
    exact T'.core i t ▸ hT' i (t, 0)
  have hAC : ∀ {z}, z ∈ ring → A z ∉ C := fun hz hc => hAT _ hz (hoc (hCT hc))
  have hev : ∀ {z}, z ∈ ring → ρ' =ᶠ[𝓝 (A z)] ρ := fun hz => by
    filter_upwards [hC.isOpen_compl.mem_nhds (hAC hz)] with y hy using hρ y hy
  refine
    { contMDiffOn := hA.contMDiffOn
      injOn := hA.injOn
      mapsTo := fun z hz => ⟨(hρ _ (hAC hz)).trans (hA.mapsTo hz).1,
        fun hc => hAT z hz (hoc (hK' hc))⟩
      injective_mfderiv := hA.injective_mfderiv
      orientation_eq := fun z h1 h2 b hb0 hb1 hb2 => hA.orientation_eq z h1 h2 b hb0 hb1 (by
        rwa [hρ _ (hAC ⟨h1, h2⟩), (hev ⟨h1, h2⟩).mfderiv_eq] at hb2)
      nonempty_closure_inter := fun q hq => ?_ }
  have hcore : ∀ {x}, x ∈ T.closedTube → x ∉ A '' Metric.sphere 0 (3 / 2) := by
    rintro _ hx ⟨z, hz, rfl⟩
    rw [mem_sphere_zero_iff_norm] at hz
    exact hAT z (by constructor <;> norm_num [hz]) hx
  have hoff : ∀ {x}, x ∉ T.openTube →
      (x ∈ {q | ρ' q = -1} \ K'.carrier ↔ x ∈ {q | ρ q = -1} \ K.carrier) := fun {x} hx => by
    have h1 : x ∉ K.carrier := fun hc => hx (carrier_subset_openTube T hc)
    have h2 : ρ' x = ρ x := hρ x fun hc => hx (hCT hc)
    exact and_congr (by rw [mem_ofPred_eq, mem_ofPred_eq, h2])
      (iff_of_true (fun hc => hx (hK' hc)) h1)
  -- the circle in which the page leaves the tube
  let c : Set M := range fun t : ℝ => T 0 (t, -((1 : ℝ) : ℂ))
  have hc : IsPreconnected c := isPreconnected_range ((T.continuous 0).comp (by fun_prop))
  have hcT : ∀ {x}, x ∈ c → x ∈ T.closedTube ∧ x ∉ T.openTube := by
    rintro _ ⟨t, rfl⟩
    refine ⟨mem_iUnion.2 ⟨0, _, ⟨mem_univ _, by simp⟩, rfl⟩, fun h1 => ?_⟩
    obtain ⟨i, p, ⟨-, hp⟩, he⟩ := mem_iUnion.1 h1
    rw [(T.injective he).2.1] at hp
    simp at hp
  have hmem : ∀ {x}, x ∈ {q | ρ q = -1} \ K.carrier → x ∈ T.closedTube → x ∉ T.openTube →
      x ∈ c := fun {x} hx h1 h2 => by
    obtain ⟨i, ⟨t, w⟩, ⟨-, hw⟩, rfl⟩ := mem_iUnion.1 h1
    obtain rfl : i = 0 := Subsingleton.elim _ _
    obtain ⟨h3, -⟩ := eq_of_tube_mem_page h hx
    have h4 : ‖w‖ = 1 := le_antisymm (mem_closedBall_zero_iff.1 hw) (not_lt.1 fun h4 =>
      h2 (mem_iUnion.2 ⟨0, _, ⟨mem_univ _, mem_ball_zero_iff.2 h4⟩, rfl⟩))
    rw [h4] at h3
    exact ⟨t, congrArg (fun z => T 0 (t, z)) h3.symm⟩
  have hcP : ∀ {x}, x ∈ c → x ∈ {q | ρ q = -1} \ K.carrier := by
    rintro _ ⟨t, rfl⟩
    exact tube_mem_page h 0 t one_pos
  have hx₀ : T 0 (0, -((1 : ℝ) : ℂ)) ∈ c := ⟨0, rfl⟩
  -- the new page less the core is connected
  have hS := isPreconnected_page_sdiff_core h hA hAT
  have hP : IsPreconnected ({q | ρ' q = -1} \ K'.carrier) := by
    have h1 : IsPathConnected ({q | ρ' q = ((-1 : Circle) : ℂ)} \ K'.carrier) :=
      FarFloer.Contact.isPathConnected_page one_pos h'.isOpenBook.1 h'.angle_tube (-1)
    simpa using h1.isConnected.isPreconnected
  have key : ∀ u v : Set M, IsOpen u → IsOpen v →
      ({q | ρ' q = -1} \ K'.carrier) \ A '' Metric.sphere 0 (3 / 2) ⊆ u ∪ v →
      (({q | ρ' q = -1} \ K'.carrier) \ A '' Metric.sphere 0 (3 / 2)) ∩ (u ∩ v) = ∅ → c ⊆ u →
      ({q | ρ' q = -1} \ K'.carrier) \ A '' Metric.sphere 0 (3 / 2) ⊆ u := by
    intro u v hu hv huv hdis hcu
    have hclosed := T.isCompact_closedTube.isClosed.isOpen_compl
    have h1 : ({q | ρ q = -1} \ K.carrier) \ A '' Metric.sphere 0 (3 / 2) ⊆ u ∪ T.openTube := by
      refine (isPreconnected_iff_subset_of_disjoint.1 hS _ (v ∩ T.closedTubeᶜ)
        (hu.union T.isOpen_openTube) (hv.inter hclosed) (fun x hx => ?_) ?_).resolve_right
          fun h1 => (h1 ⟨hcP hx₀, hcore (hcT hx₀).1⟩).2 (hcT hx₀).1
      · by_cases h2 : x ∈ T.openTube
        · exact Or.inl (Or.inr h2)
        · by_cases h3 : x ∈ T.closedTube
          · exact Or.inl (Or.inl (hcu (hmem hx.1 h3 h2)))
          · exact (huv ⟨(hoff h2).2 hx.1, hx.2⟩).imp Or.inl fun h4 => ⟨h4, h3⟩
      · refine eq_empty_of_forall_notMem fun x hx => ?_
        have h2 : x ∉ T.openTube := fun h3 => hx.2.2.2 (hoc h3)
        exact notMem_empty x (hdis.subset
          ⟨⟨(hoff h2).2 hx.1.1, hx.1.2⟩, hx.2.1.resolve_right h2, hx.2.2.1⟩)
    have h2 : {q | ρ' q = -1} \ K'.carrier ⊆ u ∪ T.closedTubeᶜ := by
      refine (isPreconnected_iff_subset_of_disjoint.1 hP _ (v ∩ T.openTube)
        (hu.union hclosed) (hv.inter T.isOpen_openTube) (fun x hx => ?_) ?_).resolve_right
          fun h1 => (hcT hx₀).2 (h1 ((hoff (hcT hx₀).2).2 (hcP hx₀))).2
      · by_cases h3 : x ∈ T.closedTube
        · by_cases h2 : x ∈ T.openTube
          · exact (huv ⟨hx, hcore h3⟩).imp Or.inl fun h4 => ⟨h4, h2⟩
          · exact Or.inl (Or.inl (hcu (hmem ((hoff h2).1 hx) h3 h2)))
        · exact Or.inl (Or.inr h3)
      · refine eq_empty_of_forall_notMem fun x hx => ?_
        have h3 := hoc hx.2.2.2
        exact notMem_empty x (hdis.subset
          ⟨⟨hx.1, hcore h3⟩, hx.2.1.resolve_right fun h4 => h4 h3, hx.2.2.1⟩)
    intro x hx
    by_cases h3 : x ∈ T.openTube
    · exact (h2 hx.1).resolve_right fun h4 => h4 (hoc h3)
    · exact (h1 ⟨(hoff h3).1 hx.1, hx.2⟩).resolve_right h3
  have hS' : IsPreconnected (({q | ρ' q = -1} \ K'.carrier) \ A '' Metric.sphere 0 (3 / 2)) := by
    refine isPreconnected_iff_subset_of_disjoint.2 fun u v hu hv huv hdis => ?_
    have hcS : c ⊆ ({q | ρ' q = -1} \ K'.carrier) \ A '' Metric.sphere 0 (3 / 2) := fun x hx =>
      ⟨(hoff (hcT hx).2).2 (hcP hx), hcore (hcT hx).1⟩
    rcases isPreconnected_iff_subset_of_disjoint.1 hc u v hu hv (hcS.trans huv)
      (subset_eq_empty (inter_subset_inter_left _ hcS) hdis) with h1 | h1
    · exact Or.inl (key u v hu hv huv hdis h1)
    · exact Or.inr (key v u hv hu (by rwa [union_comm]) (by rwa [inter_comm v u]) h1)
  -- it reaches the new binding
  have hr : Tendsto (fun r : ℝ => T' 0 (0, -(r : ℂ))) (𝓝[>] 0) (𝓝 (K' 0 0)) := by
    have h1 : Continuous fun r : ℝ => T' 0 (0, -(r : ℂ)) := (T'.continuous 0).comp (by fun_prop)
    have h2 := h1.tendsto 0
    rw [Complex.ofReal_zero, neg_zero, T'.core] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  refine ⟨K' 0 0, mem_closure_of_tendsto hr ?_, mem_iUnion.2 ⟨0, 0, rfl⟩⟩
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact hS'.subset_connectedComponentIn hq subset_rfl
    ⟨tube_mem_page h' 0 0 hr, hcore (hoc (hT' 0 _))⟩

end RefinedNotions.OpenBookClass
