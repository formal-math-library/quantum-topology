import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Crossings.Side
import Canon.Other.Proofs.Lemmas.Topology.TwoSidedLift

/-!
# The two sides of an arc of the sheet on a disc

A part of a disc off the sheet that comes up to an arc of the sheet from one side is, along the
whole arc, all of that side. So the arc has two sides, each connected, told apart by a function on
the disc with the germ of `Im φ` along the arc.

## Main results

* `Canon.Sutured.Frame.IsTransversal.eventually_mem_side`
* `Canon.Sutured.Frame.IsTransversal.exists_sideFun`
-/

noncomputable section

open Set Filter Topology Function
open scoped Manifold ContDiff

namespace Canon.Sutured

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [T2Space N] [IsManifold (𝓡 3) ∞ N]
  {O : Set N} {P : Piece N} {F : Frame O P} {φ : N → ℂ} {D : Set N}

omit [T2Space N] in
/-- A component of a disc less some points of the sheet that has, on one side of the sheet, points
near one point of an arc has all points of that side near each point of the arc. -/
private theorem eventually_mem_component_side (hF : F.IsTransversal φ) (hφ : P.IsSheet φ)
    (hD : D ∈ F.discs) {T : Set N} (hT : T ⊆ φ ⁻¹' {1}) {y a : N} (ha : a ∈ D ∩ φ ⁻¹' {1}) {s : ℝ}
    (hs : s ≠ 0) (h : ∃ᶠ z in 𝓝 a, z ∈ connectedComponentIn (D \ T) y ∧ 0 < s * (φ z).im) {b : N}
    (hb : b ∈ connectedComponentIn (D ∩ φ ⁻¹' {1}) a) :
    (∀ᶠ z in 𝓝 b, z ∈ D → 0 < s * (φ z).im → z ∈ connectedComponentIn (D \ T) y) ∧
      ∃ᶠ z in 𝓝 b, z ∈ D ∧ 0 < s * (φ z).im := by
  have hDs := F.subset_discSet hD
  set Y := connectedComponentIn (D \ T) y
  set A := connectedComponentIn (D ∩ φ ⁻¹' {1}) a
  have hZ : ∀ p ∈ A, p ∈ D ∩ φ ⁻¹' {1} := fun p hp => connectedComponentIn_subset _ _ hp
  have hside := fun p (hp : p ∈ A) => F.exists_preconnected_side hφ hD hF.off_cores
    (fun x hx => hF.transverse x (hDs hx)) (fun x hx => hF.transverse_edge x (hDs hx))
    (hZ p hp).1 (hZ p hp).2 hs
  let Full : Set N := {p | ∀ᶠ z in 𝓝 p, z ∈ D → 0 < s * (φ z).im → z ∈ Y}
  let Free : Set N := {p | ∀ᶠ z in 𝓝 p, z ∈ D → 0 < s * (φ z).im → z ∉ Y}
  -- the side at a point is connected, so it is in the component or outside it
  have hor : ∀ p ∈ A, p ∈ Full ∪ Free := fun p hp => by
    obtain ⟨S, hS, hSsub, hSev, -⟩ := hside p hp
    by_cases hSY : (S ∩ Y).Nonempty
    · obtain ⟨w, hwS, hwY⟩ := hSY
      refine .inl (hSev.mono fun z hz hzD hzs => ?_)
      rw [show Y = connectedComponentIn (D \ T) w from connectedComponentIn_eq hwY]
      refine hS.subset_connectedComponentIn (F := D \ T) hwS
        (fun q hq => ⟨(hSsub hq).1, fun hqT => ?_⟩)
        (hz hzD hzs)
      have := (hSsub hq).2
      simp [show φ q = 1 from hT hqT] at this
    · exact .inr (hSev.mono fun z hz hzD hzs hzY => hSY ⟨z, hz hzD hzs, hzY⟩)
  have hnot : ∀ p ∈ A, p ∈ Full → p ∉ Free := fun p hp h₁ h₂ => by
    obtain ⟨-, -, -, -, hfr⟩ := hside p hp
    obtain ⟨z, hz, hy, hn⟩ := (hfr.and_eventually (h₁.and h₂)).exists
    exact hn hz.1 hz.2 (hy hz.1 hz.2)
  have haA : a ∈ A := mem_connectedComponentIn ha
  have haF : a ∈ Full := (hor a haA).resolve_right fun h' => by
    obtain ⟨z, ⟨hzY, hzs⟩, hn⟩ := (h.and_eventually h').exists
    exact hn (connectedComponentIn_subset _ _ hzY).1 hzs hzY
  refine ⟨?_, (hside b hb).choose_spec.2.2.2⟩
  by_contra hbF
  obtain ⟨p, hp, hp₁, hp₂⟩ := isPreconnected_connectedComponentIn Full Free
    (isOpen_setOfPred_eventually_nhds) (isOpen_setOfPred_eventually_nhds) hor ⟨a, haA, haF⟩
    ⟨b, hb, (hor b hb).resolve_left hbF⟩
  exact hnot p hp hp₁ hp₂

omit [T2Space N] in
/-- If the part of a component of the disc off the sheet on one side of the sheet comes up to a
point of an arc, it is all of that side along the arc. -/
theorem Frame.IsTransversal.eventually_mem_side (hF : F.IsTransversal φ) (hφ : P.IsSheet φ)
    (hD : D ∈ F.discs) {y a : N} (ha : a ∈ D ∩ φ ⁻¹' {1}) {s : ℝ} (hs : s ≠ 0)
    (h : ∃ᶠ z in 𝓝 a, z ∈ connectedComponentIn (D \ φ ⁻¹' {1}) y ∧ 0 < s * (φ z).im) {b : N}
    (hb : b ∈ connectedComponentIn (D ∩ φ ⁻¹' {1}) a) :
    (∀ᶠ z in 𝓝 b, z ∈ D → 0 < s * (φ z).im → z ∈ connectedComponentIn (D \ φ ⁻¹' {1}) y) ∧
      ∃ᶠ z in 𝓝 b, z ∈ D ∧ 0 < s * (φ z).im :=
  eventually_mem_component_side hF hφ hD subset_rfl ha hs h hb

/-- An arc has two connected sides, told apart by a function with the germ of `Im φ` along it. -/
theorem Frame.IsTransversal.exists_sideFun (hF : F.IsTransversal φ) (hφ : P.IsSheet φ)
    (hD : D ∈ F.discs) {a : N} (ha : a ∈ D ∩ φ ⁻¹' {1}) :
    ∃ H : N → ℝ, ContinuousOn H D ∧
      (∀ z ∈ D, H z = 0 ↔ z ∈ connectedComponentIn (D ∩ φ ⁻¹' {1}) a) ∧
      (∀ z ∈ connectedComponentIn (D ∩ φ ⁻¹' {1}) a, ∀ᶠ y in 𝓝[D] z, H y = (φ y).im) ∧
      ∀ s : ℝ, s ≠ 0 → IsPreconnected {z ∈ D | 0 < s * H z} := by
  have hDs := F.subset_discSet hD
  obtain ⟨H, hH, hzero, hgerm⟩ := F.exists_function_arc hφ hD hF.off_cores
    (fun x hx => hF.transverse x (hDs hx)) (fun x hx => hF.transverse_edge x (hDs hx)) ha
  refine ⟨H, hH, hzero, hgerm, fun s hs => ?_⟩
  set Z := D ∩ φ ⁻¹' {1}
  set A := connectedComponentIn Z a
  have hAZ : A ⊆ Z := connectedComponentIn_subset _ _
  have hAc : IsClosed A := TwoSidedLift.isClosed_connectedComponentIn_of_isClosed
    ((F.isCompact_of_mem_discs hD).isClosed.inter
      (isClosed_singleton.preimage hφ.contMDiff.continuous)) a
  have hsign : ∀ {S : Set N}, IsPreconnected S → S ⊆ D \ A → ∀ u ∈ S, ∀ w ∈ S,
      0 < s * H u → 0 < s * H w := fun {S} hS hSD u hu w hw hpos => by
    by_contra hle
    obtain ⟨q, hq, hq0⟩ := hS.intermediate_value hw hu
      ((continuousOn_const.mul hH).mono fun q hq => (hSD hq).1) ⟨not_lt.1 hle, hpos.le⟩
    exact (hSD hq).2 ((hzero q (hSD hq).1).1 ((mul_eq_zero.1 hq0).resolve_left hs))
  -- each part of this side has all points of it near the whole arc
  have hfull : ∀ z ∈ D, 0 < s * H z → ∀ b ∈ A,
      ∀ᶠ w in 𝓝 b, w ∈ D → 0 < s * (φ w).im → w ∈ connectedComponentIn (D \ A) z := by
    intro z hzD hzs
    have hzA : z ∈ D \ A := ⟨hzD, fun h => by
      rw [(hzero z hzD).2 h, mul_zero] at hzs
      exact lt_irrefl _ hzs⟩
    set C := connectedComponentIn (D \ A) z
    have hCD : C ⊆ D := (connectedComponentIn_subset _ _).trans sdiff_subset
    obtain ⟨p, hpA, hpC⟩ : ∃ p ∈ A, p ∈ closure C := by
      by_contra! hno
      have hopen : ∀ w ∈ D, w ∈ closure C → w ∈ interior {w | w ∈ D → w ∈ C} := fun w hw hwC => by
        have hwA : w ∈ D \ A := ⟨hw, fun h => hno w h hwC⟩
        obtain ⟨q, hq, hqC⟩ := ((mem_closure_iff_frequently.1 hwC).and_eventually
          (Frame.eventually_mem_component_iff hD hAc (y := z) hwA)).exists
        refine mem_interior_iff_mem_nhds.2 ?_
        filter_upwards [Frame.eventually_mem_component_iff hD hAc (y := z) hwA] with u hu huD
        exact (hu huD).2 ((hqC (hCD hq)).1 hq)
      obtain ⟨w, hwD, hwC, hw⟩ := F.isPreconnected_of_mem_discs hD
        (interior {w | w ∈ D → w ∈ C}) (closure C)ᶜ isOpen_interior isClosed_closure.isOpen_compl
        (fun w hw => (em (w ∈ closure C)).imp (hopen w hw) id)
        ⟨z, hzD, hopen z hzD (subset_closure (mem_connectedComponentIn hzA))⟩
        ⟨a, ha.1, fun h => hno a (mem_connectedComponentIn ha) h⟩
      exact hw (subset_closure (interior_subset (s := {w | w ∈ D → w ∈ C}) hwC hwD))
    have hcomp : connectedComponentIn Z p = A := (connectedComponentIn_eq hpA).symm
    intro b hb
    refine (eventually_mem_component_side hF hφ hD (fun q hq => (hAZ hq).2) (hAZ hpA) hs ?_
      (hcomp.ge hb)).1
    have hev := eventually_nhdsWithin_iff.1 (hgerm p hpA)
    refine ((mem_closure_iff_frequently.1 hpC).and_eventually hev).mono fun w hw => ⟨hw.1, ?_⟩
    rw [← hw.2 (hCD hw.1)]
    exact hsign isPreconnected_connectedComponentIn (connectedComponentIn_subset _ _) z
      (mem_connectedComponentIn hzA) w hw.1 hzs
  obtain ⟨S, -, -, -, hfr⟩ := F.exists_preconnected_side hφ hD hF.off_cores
    (fun x hx => hF.transverse x (hDs hx)) (fun x hx => hF.transverse_edge x (hDs hx))
    ha.1 ha.2 hs
  have haA : a ∈ A := mem_connectedComponentIn ha
  refine isPreconnected_of_forall_pair fun u hu w hw => ?_
  have hnot : ∀ {q}, q ∈ D → 0 < s * H q → q ∈ D \ A := fun {q} hq hpos =>
    ⟨hq, fun h => by simp [(hzero q hq).2 h] at hpos⟩
  refine ⟨connectedComponentIn (D \ A) u, fun q hq => ⟨(connectedComponentIn_subset _ _ hq).1,
    hsign isPreconnected_connectedComponentIn (connectedComponentIn_subset _ _) u
      (mem_connectedComponentIn (hnot hu.1 hu.2)) q hq hu.2⟩,
    mem_connectedComponentIn (hnot hu.1 hu.2), ?_, isPreconnected_connectedComponentIn⟩
  obtain ⟨q, hq, hqu, hqw⟩ := (hfr.and_eventually
    ((hfull u hu.1 hu.2 a haA).and (hfull w hw.1 hw.2 a haA))).exists
  rw [connectedComponentIn_eq (hqu hq.1 hq.2), ← connectedComponentIn_eq (hqw hq.1 hq.2)]
  exact mem_connectedComponentIn (hnot hw.1 hw.2)

end Canon.Sutured

end
