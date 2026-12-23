/-
The zeros of trajectories near a rigid current in the tube of a closed orbit.
-/
import Canon.Lemmas.EmbeddedContact.Flat.TamedFrame
import Canon.Lemmas.EmbeddedContact.Nearby.RigidWeight
import Canon.Lemmas.SeibergWitten.LargeField.TubeDiscs
import Canon.Lemmas.SeibergWitten.VortexPosition.CurrentZeros
import Canon.Lemmas.SeibergWitten.VortexSurface.ShortOrbits
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# The zeros near the sheets of rigid currents

A rigid current has stable sheets at orbits with several sheets. So the zeros of trajectories that
converge to the current are as near to these sheets as where the ends begin.

## Main results

* `SeibergWitten.VortexPosition.currentWeight_flatBox`: the multiplicities of a rigid current in the
  tube of an orbit.
* `SeibergWitten.VortexPosition.exists_tube_hasRootsNear`: the zeros of trajectories.
-/

open Complex EmbeddedContact EmbeddedContact.Flat FarFloer.Taubes Filter Set
open FurtherProofs.MonopoleKnot SeibergWitten.LargeField SeibergWitten.VortexLine
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.VortexPosition

open VortexSurface (IsFlatPath leftMul orbitSpinor)

open Classical in
/-- The numbers of sheets at a point, if there is also a core with a multiplicity. -/
theorem card_append_zero_eq {k q : ℕ} {f : Fin q → ℂ} (hf : Function.Injective f) (x : ℂ) :
    ({i | Fin.append (0 : Fin k → ℂ) f i = x} : Finset (Fin (k + q))).card =
      (if x ∈ range f then 1 else 0) + if x = 0 then k else 0 := by
  rw [Finset.card_filter, Fin.sum_univ_add, add_comm]
  congr 1
  · simp only [Fin.append_right]
    split_ifs with hx
    · obtain ⟨j, rfl⟩ := hx
      simp [hf.eq_iff]
    · exact Finset.sum_eq_zero fun j _ => if_neg fun h => hx ⟨j, h⟩
  · simp [eq_comm]

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y]
  {P : DataPath Y} {o : Manifold.Orientation (𝓡 3) Y}
  {α α' : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : Y) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x} {v : Y → Fin 3 → ℝ}
  {Γ : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of Y)} {L L₁ : ℝ} {ι : Type*}
  {T : ι → LinearTube (P.frame 0)} {d : OrientationData α J}
  (hα : Manifold3.IsContactForm o α) (hP : IsFlatPath P o α α' v L₁ T) (hL : L < L₁)

include hα hP hL

/-- The orbits of a generator meet the tube of an orbit only in this orbit. -/
theorem cylinderWeight_eq_zero (g : GeneratorBelow α Γ L) {q : Set Y →₀ ℕ} (hq : ∀ D, q D ≤ g.1.1 D)
    {i : ι} {x : ℝ × ℂ} (hx : ‖x.2‖ < (T i).radius) (h : x.2 = 0 → q (T i).orbit = 0) (s : ℝ) :
    cylinderWeight q (s, T i x) = 0 := by
  by_contra h'
  obtain ⟨D, hD, hxD⟩ := cylinderWeight_ne_zero_iff.1 h'
  obtain ⟨j, rfl⟩ := hP.exists_orbit_eq_of_mem hα g.1.2.1.1 (g.2.trans hL)
    (Finsupp.mem_support_iff.2 ((Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 hD)).trans_le
      (hq D)).ne')
  obtain ⟨rfl, hx0⟩ := LinearTube.eq_of_mem_orbit hP.isFlatBelow.disjoint hx hxD
  exact Finsupp.mem_support_iff.1 hD (h hx0)

variable (R : RigidCurrents d Γ L α' (leftMul (P.isLocalFrameOn 0) v) T) (k : Fin R.card)

open Classical in
/-- The multiplicities of a rigid current in the tube of an orbit. -/
theorem currentWeight_flatBox {i : ι} (ν : ℝ) (c : ℂ) {x : ℂ} (hx : ‖x‖ < (T i).radius) :
    currentWeight (R.current k).toCurrent ((T i).flatBox ν (c, x)) =
      (if (T i).flatBox ν (c, x) ∈ (R.current k).graphCurve.image then 1 else 0) +
        if x = 0 then (R.current k).rest (T i).orbit else 0 := by
  have hR := hP.isReebFrame
  have h1 : ‖exp (ν * c.im * I) * x‖ = ‖x‖ := LinearTube.norm_exp_mul_snd ν (c, x)
  rw [RigidCurrent.toCurrent, currentWeight_add, currentWeight_cylinderCurrent]
  congr 1
  · split_ifs with h2
    · exact currentWeight_single h2
    · by_contra h3
      obtain ⟨S, hS, hxS⟩ := currentWeight_ne_zero_iff.1 h3
      exact h2 (Finset.mem_singleton.1 (Finsupp.support_single_subset hS) ▸ hxS)
  · by_cases h2 : x = 0 ∧ (R.current k).rest (T i).orbit ≠ 0
    · rw [if_pos h2.1]
      refine cylinderWeight_eq hR.isContactForm ((R.current k).isOrbitSet_rest hR.isContactForm)
        ((R.current k).isOrbitSet_rest hR.isContactForm _ (Finsupp.mem_support_iff.2 h2.2)) ?_
      exact ⟨_, by simp [h2.1], rfl⟩
    · rw [LinearTube.flatBox, cylinderWeight_eq_zero hα hP hL (R.upper k) (fun D =>
        ((R.current k).rest_le hR.isContactForm (isTamedStructure_leftMul hR) D).1)
        (h1.trans_lt hx)]
      · split_ifs with h3
        · exact (not_not.1 fun h4 => h2 ⟨h3, h4⟩).symm
        · rfl
      · intro h3
        exact not_not.1 fun h4 => h2 ⟨by simpa using h3, h4⟩

omit hα hL in
/-- The curve of a rigid current stays away from its cylinders, at bounded times. -/
theorem exists_forall_flatBox_notMem {i : ι} (hk : (R.current k).rest (T i).orbit ≠ 0) (ν M : ℝ) :
    ∃ ρ, 0 < ρ ∧ ρ < (T i).radius ∧ ∀ c x : ℂ, |c.re| ≤ M → ‖x‖ ≤ ρ →
      (T i).flatBox ν (c, x) ∉ (R.current k).graphCurve.image := by
  have h1 : IsCompact (Prod.snd '' ((R.current k).graphCurve.image ∩ Icc (-M) M ×ˢ univ)) :=
    ((isCompact_Icc.prod isCompact_univ).inter_left ((R.current k).isTamedCurve.isClosed_image
      hP.isReebFrame.isContactForm)).image continuous_snd
  have h2 := (T i).eventually_forall_notMem_image h1 (by
    rintro _ ⟨x, ⟨hx, -⟩, rfl⟩ hxi
    exact disjoint_left.1 ((R.current k).disjoint _ (Finsupp.mem_support_iff.2 hk)) hx
      ⟨mem_univ _, hxi⟩)
  obtain ⟨δ, h3, hδ⟩ := (h2.and (Ioo_mem_nhdsGT (T i).radius_pos)).exists
  refine ⟨δ / 2, half_pos hδ.1, (half_le_self hδ.1.le).trans_lt hδ.2, fun c x hc hx h4 => h3 _
    ⟨_, ⟨h4, abs_le.1 hc, mem_univ _⟩, rfl⟩ ⟨(c.im, exp (ν * c.im * I) * x), ?_, rfl⟩⟩
  exact (LinearTube.norm_exp_mul_snd ν (c, x)).trans_lt (hx.trans_lt (half_lt_self hδ.1))

/-- **The zeros in tubes with many sheets** are near the sheets everywhere, if they are so where the
ends begin. -/
theorem exists_tube_hasRootsNear [ConnectedSpace Y] [MeasurableSpace Y] [BorelSpace Y] {E : ℝ}
    {r a : ℕ → ℝ} {z : ℕ → ℝ → MonopoleFloer.Field Y}
    (h : HasThickLimit (P.isLocalFrameOn 0) (P.datum 0).field v 0 α' E r a z (R.upper k).1.1
      (R.lower k).1.1 (R.current k).toCurrent) {i : ι} {ν S : ℝ} {q q' : ℕ} {as : Fin q → ℂ → ℂ}
    {as' : Fin q' → ℂ → ℂ} (hν : ∀ t, (T i).rotation t = ν ∧ (T i).shear t = 0)
    (hs : IsStableTube (T i).period (ν * (T i).period) S ((R.current k).rest (T i).orbit) as as')
    (hZ : ∀ b x : ℂ, S < b.re → ‖x‖ < (T i).radius / 2 →
      ((T i).flatBox ν (b, x) ∈ (R.current k).graphCurve.image ↔ ∃ j, x = as j b) ∧
      ((T i).flatBox ν (-b, x) ∈ (R.current k).graphCurve.image ↔ ∃ j, x = as' j b)) :
    ∃ S' d d₀ C : ℝ, S < S' ∧ 0 < d₀ ∧ d₀ < d ∧ d < (T i).radius / 2 ∧ ∀ᶠ n in atTop,
      let w (b x : ℂ) := lineCoordinate (P.isLocalFrameOn 0) (P.datum 0).field v (z n)
        ((T i).flatBox ν) (fun _ => orbitSpinor 1) (b + a n, x)
      ∀ δ ≥ 0, (∀ b x : ℂ, S' < b.re → b.re < S' + 3 → ‖x‖ < d →
          (w b x = 0 → ‖x‖ ≤ d₀ ∨ ∃ j, ‖x - as j b‖ ≤ δ) ∧
          (w (-b) x = 0 → ‖x‖ ≤ d₀ ∨ ∃ j, ‖x - as' j b‖ ≤ δ)) →
        (∀ b : ℂ, S' < b.re →
          HasRootsNear (w b) d (C * δ + 1 / r n)
            (Fin.append (0 : Fin ((R.current k).rest (T i).orbit) → ℂ) (as · b)) ∧
          HasRootsNear (w (-b)) d (C * δ + 1 / r n)
            (Fin.append (0 : Fin ((R.current k).rest (T i).orbit) → ℂ) (as' · b))) ∧
        ((R.current k).rest (T i).orbit ≠ 0 → ∀ b : ℂ, |b.re| < S' + 1 → HasRootsNear (w b) d₀
          (1 / r n) (0 : Fin ((R.current k).rest (T i).orbit) → ℂ)) := by
  have hinj {l : ℕ} {φ : ℝ} {f : Fin l → ℂ → ℂ} (hf : VortexEnd.IsSheets (T i).period φ S f) {c : ℂ}
      (hc : S < c.re) (h0 : ∀ j, f j c ≠ 0) : Function.Injective (f · c) := by
    obtain ⟨κ, hκ, h1⟩ := hf.exists_le
    intro j j' hj
    by_contra h2
    have h3 := h1 j j' h2 c hc
    rw [sub_eq_zero.2 hj, norm_zero] at h3
    exact h3.not_gt (mul_pos hκ (norm_pos_iff.2 (h0 j)))
  have hrad {x : ℂ} (hx : ‖x‖ < (T i).radius / 2) : ‖x‖ < (T i).radius :=
    hx.trans (half_lt_self (T i).radius_pos)
  refine h.exists_tube_hasRootsNear (contMDiff_direction _ _ (P.datum 0).contMDiff_field
    (P.datum 0).field_ne_zero) (fun y => dotProduct_direction_self _ _
      ((P.datum 0).field_ne_zero y)) hP.isReebFrame contMDiff_const (hP.isAdapted i) hν hs
    (fun c x hc hx => ?_) (fun c x hc hx => ?_) (fun hk M => ?_) fun x hx hx' => ?_
  · rw [currentWeight_flatBox hα hP hL R k ν c (hrad hx),
      card_append_zero_eq (hinj hs.isSheets hc (hs.ne_zero c hc).1)]
    simp [(hZ c x hc hx).1, eq_comm]
  · rw [currentWeight_flatBox hα hP hL R k ν _ (hrad hx),
      card_append_zero_eq (hinj hs.isSheets_neg hc (hs.ne_zero c hc).2)]
    simp [(hZ c x hc hx).2, eq_comm]
  · obtain ⟨ρ, hρ, hρT, h1⟩ := exists_forall_flatBox_notMem hP R k hk ν M
    refine ⟨ρ, hρ, fun c x hc hx => ?_⟩
    rw [currentWeight_flatBox hα hP hL R k ν c (hx.trans_lt hρT), if_neg (h1 c x hc hx),
      Finset.card_filter]
    simp [eq_comm]
  · have h1 (g : GeneratorBelow α Γ L) : cylinderWeight g.1.1 (0, T i x) = 0 :=
      cylinderWeight_eq_zero hα hP hL g (fun _ => le_rfl) hx' (fun h0 => absurd h0 hx) 0
    exact ⟨h1 _, h1 _⟩

end SeibergWitten.VortexPosition
