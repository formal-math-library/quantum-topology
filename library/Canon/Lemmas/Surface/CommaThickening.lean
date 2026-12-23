import Canon.Lemmas.Surface.CommaHull
import Canon.Lemmas.Surface.ThickeningIndependence
import Canon.Lemmas.Surface.TrainTrackThickening

/-!
# A thickening with odd pieces

The circle with its S-shaped chord has a thickening with three pieces.  The outer one has no spike;
the two inner ones, each inside a comma, have one spike each, the cusp of the comma.

## Main results

* `CommaTrack.exists_thickening`, `CommaTrack.numEven_eq_one`, `CommaTrack.numOdd_eq_two`.
-/

open Set Topology TopologicalSpace

noncomputable section

namespace CommaTrack

open AxisTrack Surface Surface.TrackDouble Surface.TrainTrack

variable {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {τ : TrainTrack space}

include hσ in
/-- The part of the neighbourhood inside a comma has one spike, the cusp. -/
theorem spikeCount_comma (h : τ.carrier = carrier) : τ.spikeCount (hull ∩ comma σ) = 1 := by
  have hsub : comma σ ⊆ τ.carrierᶜ := h ▸ comma_subset_compl hσ
  have hconn (x : space) (W : Set space) (hW : W ∈ 𝓝 x) := exists_isPreconnected_inter_comma σ x hW
  obtain ⟨g, hg, hgR⟩ := IsEnd.exists_of_mem_closure hsub (cusp_mem_closure hσ) (hconn _)
  have htop (W : OpenNhdsOf (cusp hσ)) : g W ⊆ W ∩ comma σ := by
    obtain ⟨y, hy, hgy⟩ := hg.1 W
    obtain ⟨z, hz, hzR⟩ := hgR W
    rw [hgy] at hz ⊢
    refine subset_inter ((connectedComponentIn_subset _ _).trans inter_subset_left) ?_
    rw [connectedComponentIn_eq hz, ← component_comma hσ hzR, ← h]
    exact connectedComponentIn_mono z inter_subset_right
  have hint : cusp hσ ∈ interior hull := carrier_subset_interior_hull (cusp_mem_carrier hσ)
  let s : {s : τ.Spike // ∃ W, s.1.2 W ⊆ hull ∩ comma σ} :=
    ⟨⟨⟨cusp hσ, g⟩, h ▸ cusp_mem_carrier hσ, hg, fun v _ => ⟨⊤, fun hv =>
      not_startsIn_cusp hσ rfl v (hv.mono fun t ht => (htop ⊤ ht).2)⟩⟩,
      ⟨⟨interior hull, isOpen_interior⟩, hint⟩,
      (htop _).trans (inter_subset_inter_left _ interior_subset)⟩
  rw [spikeCount, Nat.card_eq_one_iff_unique]
  have key (a : {s : τ.Spike // ∃ W, s.1.2 W ⊆ hull ∩ comma σ}) : a = s := by
    obtain ⟨⟨⟨x, f⟩, hx, hf, hspike⟩, W₀, hW₀⟩ := a
    have hW₀' : f W₀ ⊆ comma σ := hW₀.trans inter_subset_right
    have hxc : ‖(x : Plane)‖ ≤ 1 ∧ 0 ≤ σ * (twist (-1) (x : Plane)) 1 :=
      closure_minimal (s := comma σ)
        (t := {x : space | ‖(x : Plane)‖ ≤ 1 ∧ 0 ≤ σ * (twist (-1) (x : Plane)) 1})
        (fun y hy => ⟨hy.1.le, hy.2.le⟩)
        ((isClosed_le continuous_norm_coe continuous_const).inter (isClosed_le continuous_const
          (continuous_const.mul continuous_level))) (hf.mem_closure hW₀')
    obtain rfl : x = cusp hσ := by
      by_contra hne
      obtain ⟨v, hv, hor⟩ := exists_startsIn_comma hσ
        ⟨x, hxc.1, hxc.2, fun e => hne (Subtype.ext e)⟩
      have hv' : IsTransverse τ.carrier x v :=
        h ▸ (hor.resolve_left fun hR => hsub hR hx).2
      obtain ⟨W, hW⟩ := hspike v hv'
      exact hW (hf.startsIn hsub hW₀' (hconn _) hv W)
    obtain rfl : f = g := hf.eq_of_subset hg hsub hW₀' ((htop ⊤).trans inter_subset_right) (hconn _)
    rfl
  exact ⟨⟨fun a b => (key a).trans (key b).symm⟩, ⟨s⟩⟩

/-- The part of the neighbourhood outside the circle has no spike. -/
theorem spikeCount_outside (h : τ.carrier = carrier) : τ.spikeCount (hull ∩ outside) = 0 := by
  have hsub : outside ⊆ τ.carrierᶜ := by
    rw [h, compl_eq]; exact subset_union_left
  have : IsEmpty {s : τ.Spike // ∃ W, s.1.2 W ⊆ hull ∩ outside} := by
    refine ⟨?_⟩
    rintro ⟨⟨⟨x, g⟩, hx, hg, hspike⟩, W₀, hW₀⟩
    have hW₀' : g W₀ ⊆ outside := hW₀.trans inter_subset_right
    have hx1 : x ∈ closedOutside := closure_minimal (fun y hy => le_of_lt (α := ℝ) hy)
      (isClosed_le continuous_const continuous_norm_coe) (hg.mem_closure hW₀')
    have hx1 : 1 ≤ ‖(x : Plane)‖ := hx1
    obtain ⟨W, hW⟩ := hspike _ (h ▸ isTransverse_radial (norm_pos_iff.1 (by linarith)) one_ne_zero)
    exact hW (hg.startsIn hsub hW₀' (fun _ hW => exists_isPreconnected_inter_outside hx1 hW)
      (startsIn_outside hx1) W)
  exact Nat.card_of_isEmpty

/-- The circle with its chord has a thickening with one even and two odd pieces. -/
theorem exists_thickening (τ : TrainTrack space) (h : τ.carrier = carrier) :
    ∃ U : τ.Thickening, U.numEven = 1 ∧ U.numOdd = 2 := by
  obtain ⟨H, h0, h1, h2⟩ := exists_deformation_hull
  let U : τ.Thickening := ⟨hull, isCompact_hull, h ▸ carrier_subset_interior_hull,
    fun x hx => exists_halfPlane_chart_hull hx, H, h0, h ▸ h1, h ▸ h2⟩
  have hpieces : U.pieces = {hull ∩ outside, hull ∩ comma 1, hull ∩ comma (-1)} := by
    rw [Thickening.pieces, h]; exact connectedComponentIn_image_hull
  have hne : hull ∩ comma 1 ≠ hull ∩ comma (-1) := fun e => by
    obtain ⟨x, hx⟩ := hull_inter_comma_nonempty (σ := 1) (Or.inl rfl)
    exact Set.disjoint_left.1 disjoint_comma hx.2 (e ▸ hx).2
  have ho := spikeCount_outside h
  have hp := spikeCount_comma (Or.inl rfl) h
  have hm := spikeCount_comma (Or.inr rfl) h
  refine ⟨U, ?_, ?_⟩
  · rw [Thickening.numEven, hpieces, show {C ∈ ({hull ∩ outside, hull ∩ comma 1,
      hull ∩ comma (-1)} : Set (Set space)) | Even (τ.spikeCount C)} = {hull ∩ outside} from ?_,
      ncard_singleton]
    refine Subset.antisymm ?_ (singleton_subset_iff.2 ⟨Or.inl rfl, by rw [ho]; exact Even.zero⟩)
    rintro _ ⟨rfl | rfl | rfl, h⟩
    · rfl
    · rw [hp] at h; exact absurd h (by decide)
    · rw [hm] at h; exact absurd h (by decide)
  · rw [Thickening.numOdd, hpieces, show {C ∈ ({hull ∩ outside, hull ∩ comma 1,
      hull ∩ comma (-1)} : Set (Set space)) | Odd (τ.spikeCount C)} =
      {hull ∩ comma 1, hull ∩ comma (-1)} from ?_, ncard_pair hne]
    refine Subset.antisymm ?_ (insert_subset_iff.2
      ⟨⟨Or.inr (Or.inl rfl), by rw [hp]; exact odd_one⟩,
        singleton_subset_iff.2 ⟨Or.inr (Or.inr rfl), by rw [hm]; exact odd_one⟩⟩)
    rintro _ ⟨hC, h⟩
    rcases hC with rfl | hC
    · rw [ho] at h; exact absurd h (by decide)
    · exact hC

/-- Every thickening of the circle with its chord has one even piece. -/
theorem numEven_eq_one (h : τ.carrier = carrier) (U : τ.Thickening) : U.numEven = 1 := by
  obtain ⟨V, hV, -⟩ := exists_thickening τ h
  rw [U.numEven_eq V, hV]

/-- Every thickening of the circle with its chord has two odd pieces. -/
theorem numOdd_eq_two (h : τ.carrier = carrier) (U : τ.Thickening) : U.numOdd = 2 := by
  obtain ⟨V, -, hV⟩ := exists_thickening τ h
  rw [U.numOdd_eq V, hV]

end CommaTrack
