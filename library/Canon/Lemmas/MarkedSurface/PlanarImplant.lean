/-
Implanting an isotopy with compact support into a space, through a chart.
-/
import Canon.MarkedSurface.CurveDiagram
import Mathlib.Topology.OpenPartialHomeomorph.Continuity

/-!
# Implanting an isotopy through a chart

A continuous family `G t` of homeomorphisms of a space `Y`, for instance the plane or the closed
upper half-plane, starting at the identity, which do not move the points outside a compact set
`C`, is carried by a chart `e` of a Hausdorff space `S` into `Y` whose target contains `C` to an
isotopy of `S`: conjugate by the chart and extend by the identity.

* `MarkedSurface.exists_isotopy_of_chart`: the implanted isotopy.
* `MarkedSurface.ambientIsotopic_of_chart`: two subsets of `S` that agree outside the chart and
  whose pictures in the chart are exchanged by `G 1` are ambient isotopic, relative to every set
  of marked points that the chart maps outside `C`.
-/

open Set Topology Complex

namespace MarkedSurface

variable {S : Type*} [TopologicalSpace S] {Y : Type*} [TopologicalSpace Y]

/-- Let `F t` be a continuous family of maps of the space `Y`, each fixing every point outside
the compact subset `C` of the target of the chart `e` and mapping `C` into itself.  The maps
that are `e.symm ∘ F t ∘ e` on the source of the chart and the identity elsewhere form a
continuous family of maps of the Hausdorff space `S`. -/
theorem continuous_implant_of_chart [T2Space S] {T : Type*} [TopologicalSpace T]
    (e : OpenPartialHomeomorph S Y) [DecidablePred (· ∈ e.source)] {C : Set Y}
    (hC : IsCompact C) (hCt : C ⊆ e.target) (F : T → Y → Y)
    (hF : Continuous fun x : T × Y => F x.1 x.2) (hsupp : ∀ t z, z ∉ C → F t z = z)
    (hFC : ∀ t z, z ∈ C → F t z ∈ C) :
    Continuous fun x : T × S => if x.2 ∈ e.source then e.symm (F x.1 (e x.2)) else x.2 := by
  have hK : IsClosed (e.symm '' C) :=
    (hC.image_of_continuousOn (e.continuousOn_symm.mono hCt)).isClosed
  have hKs : e.symm '' C ⊆ e.source := by
    rintro _ ⟨z, hz, rfl⟩
    exact e.map_target (hCt hz)
  have hFt : ∀ t z, z ∈ e.target → F t z ∈ e.target := fun t z hz => by
    by_cases h : z ∈ C
    · exact hCt (hFC t z h)
    · rw [hsupp t z h]
      exact hz
  refine continuous_iff_continuousAt.2 fun x => ?_
  by_cases hx : x.2 ∈ e.source
  · have h1 : ContinuousAt (fun y : T × S => e.symm (F y.1 (e y.2))) x := by
      have h2 : ContinuousAt (fun y : T × S => F y.1 (e y.2)) x :=
        ContinuousAt.comp (f := fun y : T × S => (y.1, e y.2))
          (g := fun y : T × Y => F y.1 y.2) hF.continuousAt
          (continuousAt_fst.prodMk ((e.continuousAt hx).comp continuousAt_snd))
      exact ContinuousAt.comp (f := fun y : T × S => F y.1 (e y.2)) (g := e.symm)
        (e.symm.continuousAt (hFt x.1 _ (e.map_source hx))) h2
    refine h1.congr (Filter.eventuallyEq_of_mem
      ((e.open_source.preimage continuous_snd).mem_nhds hx) fun y hy => ?_)
    exact (if_pos hy).symm
  · have hxK : x.2 ∉ e.symm '' C := fun h => hx (hKs h)
    refine continuousAt_snd.congr (Filter.eventuallyEq_of_mem
      ((hK.isOpen_compl.preimage continuous_snd).mem_nhds hxK) fun y hy => ?_)
    by_cases hys : y.2 ∈ e.source
    · have hyC : e y.2 ∉ C := fun h => hy ⟨e y.2, h, e.left_inv hys⟩
      simp only [if_pos hys, hsupp y.1 _ hyC, e.left_inv hys]
    · simp only [if_neg hys]

/-- A continuous family `G t`, `0 ≤ t ≤ 1`, of bijections of the space `Y` with continuous
inverses `G' t`, which is the identity at `t = 0` and fixes every point outside a compact set
`C`, gives through a chart `e` whose target contains `C` a continuous family of homeomorphisms
`h t` of the Hausdorff space `S`: `h t` is `e.symm ∘ G t ∘ e` on the source of the chart and the
identity outside the compact set `e.symm '' C`. -/
theorem exists_isotopy_of_chart [T2Space S] (e : OpenPartialHomeomorph S Y) {C : Set Y}
    (hC : IsCompact C) (hCt : C ⊆ e.target) (G G' : unitInterval → Y → Y)
    (hG : Continuous fun x : unitInterval × Y => G x.1 x.2) (hG' : ∀ t, Continuous (G' t))
    (hl : ∀ t z, G' t (G t z) = z) (hr : ∀ t z, G t (G' t z) = z)
    (hsupp : ∀ t z, z ∉ C → G t z = z) (h0 : ∀ z, G 0 z = z) :
    ∃ h : unitInterval → S ≃ₜ S, Continuous (fun x : unitInterval × S => h x.1 x.2) ∧
      h 0 = Homeomorph.refl S ∧ (∀ t x, x ∉ e.symm '' C → h t x = x) ∧
      ∀ t, ∀ x ∈ e.source, h t x = e.symm (G t (e x)) := by
  classical
  have hsupp' : ∀ t z, z ∉ C → G' t z = z := fun t z hz => by
    have h1 := hl t z
    rwa [hsupp t z hz] at h1
  have hGC : ∀ t z, z ∈ C → G t z ∈ C := fun t z hz => by
    by_contra h
    have h1 := congrArg (G' t) (hsupp t _ h)
    rw [hl, hl] at h1
    exact h (h1.symm ▸ hz)
  have hG'C : ∀ t z, z ∈ C → G' t z ∈ C := fun t z hz => by
    by_contra h
    have h1 := congrArg (G t) (hsupp' t _ h)
    rw [hr, hr] at h1
    exact h (h1.symm ▸ hz)
  have hGt : ∀ t z, z ∈ e.target → G t z ∈ e.target := fun t z hz => by
    by_cases h : z ∈ C
    · exact hCt (hGC t z h)
    · rw [hsupp t z h]
      exact hz
  have hG't : ∀ t z, z ∈ e.target → G' t z ∈ e.target := fun t z hz => by
    by_cases h : z ∈ C
    · exact hCt (hG'C t z h)
    · rw [hsupp' t z h]
      exact hz
  have hcont := continuous_implant_of_chart e hC hCt G hG hsupp hGC
  have hcont' : ∀ t, Continuous fun x : unitInterval × S =>
      if x.2 ∈ e.source then e.symm (G' t (e x.2)) else x.2 := fun t =>
    continuous_implant_of_chart e hC hCt (fun _ : unitInterval => G' t)
      ((hG' t).comp continuous_snd) (fun _ => hsupp' t) (fun _ => hG'C t)
  refine ⟨fun t =>
    { toFun := fun x => if x ∈ e.source then e.symm (G t (e x)) else x
      invFun := fun x => if x ∈ e.source then e.symm (G' t (e x)) else x
      left_inv := fun x => by
        by_cases hx : x ∈ e.source
        · have h1 : G t (e x) ∈ e.target := hGt t _ (e.map_source hx)
          simp only [if_pos hx, if_pos (e.map_target h1), e.right_inv h1, hl, e.left_inv hx]
        · simp only [if_neg hx]
      right_inv := fun x => by
        by_cases hx : x ∈ e.source
        · have h1 : G' t (e x) ∈ e.target := hG't t _ (e.map_source hx)
          simp only [if_pos hx, if_pos (e.map_target h1), e.right_inv h1, hr, e.left_inv hx]
        · simp only [if_neg hx]
      continuous_toFun := hcont.comp (Continuous.prodMk_right t)
      continuous_invFun := (hcont' t).comp (Continuous.prodMk_right t) },
    hcont, Homeomorph.ext fun x => ?_, fun t x hx => ?_, fun t x hx => if_pos hx⟩
  · change (if x ∈ e.source then e.symm (G 0 (e x)) else x) = x
    by_cases hx : x ∈ e.source
    · rw [if_pos hx, h0, e.left_inv hx]
    · rw [if_neg hx]
  · change (if x ∈ e.source then e.symm (G t (e x)) else x) = x
    by_cases hxs : x ∈ e.source
    · have hxC : e x ∉ C := fun h => hx ⟨e x, h, e.left_inv hxs⟩
      rw [if_pos hxs, hsupp t _ hxC, e.left_inv hxs]
    · rw [if_neg hxs]

/-- Let `G t` be a family as in `exists_isotopy_of_chart`, with support in the compact subset
`C` of the target of the chart `e`, and let no marked point be mapped into `C`.  If two
subsets `A`, `A'` of `S` agree outside the source of the chart, and the time-one map `G 1` maps
the picture of `A` in the chart onto the picture of `A'`, then `A` and `A'` are ambient
isotopic. -/
theorem ambientIsotopic_of_chart [T2Space S] (e : OpenPartialHomeomorph S Y) {C : Set Y}
    (hC : IsCompact C) (hCt : C ⊆ e.target) (G G' : unitInterval → Y → Y)
    (hG : Continuous fun x : unitInterval × Y => G x.1 x.2) (hG' : ∀ t, Continuous (G' t))
    (hl : ∀ t z, G' t (G t z) = z) (hr : ∀ t z, G t (G' t z) = z)
    (hsupp : ∀ t z, z ∉ C → G t z = z) (h0 : ∀ z, G 0 z = z)
    {M A A' : Set S} (hM : ∀ x ∈ e.source ∩ M, e x ∉ C)
    (hout : A' \ e.source = A \ e.source)
    (himg : e '' (A' ∩ e.source) = G 1 '' (e '' (A ∩ e.source))) :
    AmbientIsotopic M A A' := by
  obtain ⟨h, hcont, hrefl, hoff, hon⟩ := exists_isotopy_of_chart e hC hCt G G' hG hG' hl hr hsupp h0
  have hKs : ∀ x, x ∉ e.source → x ∉ e.symm '' C := by
    rintro _ hx ⟨z, hz, rfl⟩
    exact hx (e.map_target (hCt hz))
  refine ⟨h, hcont, hrefl, fun t x hx => hoff t x ?_, Set.Subset.antisymm ?_ ?_⟩
  · rintro ⟨z, hz, rfl⟩
    have hs : e.symm z ∈ e.source := e.map_target (hCt hz)
    refine hM _ ⟨hs, hx⟩ ?_
    rw [e.right_inv (hCt hz)]
    exact hz
  · rintro _ ⟨x, hxA, rfl⟩
    by_cases hx : x ∈ e.source
    · have h1 : G 1 (e x) ∈ e '' (A' ∩ e.source) := by
        rw [himg]
        exact ⟨e x, ⟨x, ⟨hxA, hx⟩, rfl⟩, rfl⟩
      obtain ⟨y, ⟨hyA, hys⟩, hy⟩ := h1
      rw [hon 1 x hx, ← hy, e.left_inv hys]
      exact hyA
    · rw [hoff 1 x (hKs x hx)]
      have h1 : x ∈ A' \ e.source := by
        rw [hout]
        exact ⟨hxA, hx⟩
      exact h1.1
  · intro y hyA
    by_cases hy : y ∈ e.source
    · have h1 : e y ∈ G 1 '' (e '' (A ∩ e.source)) := by
        rw [← himg]
        exact ⟨y, ⟨hyA, hy⟩, rfl⟩
      obtain ⟨_, ⟨x, ⟨hxA, hxs⟩, rfl⟩, hx⟩ := h1
      refine ⟨x, hxA, ?_⟩
      rw [hon 1 x hxs, hx, e.left_inv hy]
    · have h1 : y ∈ A \ e.source := by
        rw [← hout]
        exact ⟨hyA, hy⟩
      exact ⟨y, h1.1, hoff 1 y (hKs y hy)⟩

end MarkedSurface
