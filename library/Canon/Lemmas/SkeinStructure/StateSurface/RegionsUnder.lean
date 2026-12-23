/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Jordan.DisjointCurves
import Canon.Lemmas.SkeinStructure.StateSurface.LiftHomeo
import Canon.Lemmas.SkeinStructure.StateSurface.LowerRegions
import Canon.Lemmas.Topology.SuperlevelComponent

/-!
# The regions under the points of the plane

Under each point of the projection plane off the rims of the discs of a state surface lies one
region below the surface.  By the Jordan curve theorem and Janiszewski's theorem two points have
the same region exactly when they are joined in the plane off the rims.

## Main results

* `SkeinStructure.StateSurface.LowerSystem.dense_compl_surface`
* `SkeinStructure.StateSurface.LowerSystem.mem_connectedComponentIn_of_forall_eq`
* `SkeinStructure.StateSurface.LowerSystem.exists_regionsUnder`
-/

open Set Filter Topology Metric
open scoped Manifold

namespace SkeinStructure.StateSurface

open Diagram Diagram.PlaneDiagram

namespace LowerSystem

variable {ι : Type*} {m : ℕ} (S : LowerSystem ι m)

/-- The complement of the surface of a system is dense. -/
theorem dense_compl_surface [Finite ι] : Dense S.surfaceᶜ := by
  have hΔ : ∀ j, Dense (range (S.Δ j))ᶜ := fun j p => by
    obtain ⟨e, he, heΔ⟩ := S.flat j
    by_cases hp : p ∈ range (S.Δ j)
    · obtain ⟨z, rfl⟩ := hp
      rw [← heΔ z]
      refine mem_closure_of_tendsto (f := fun t : ℝ => e ((z : ℂ), t)) (b := 𝓝[≠] 0)
        ((he.continuous.comp (by fun_prop)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds) ?_
      filter_upwards [self_mem_nhdsWithin] with t ht ⟨w, hw⟩
      rw [← heΔ w] at hw
      exact ht (Prod.ext_iff.1 (he.injective hw)).2.symm
    · exact subset_closure hp
  have hband : ∀ x, Dense (band (S.φ x) (S.a x) (S.b x))ᶜ := fun x => by
    -- off its centre a band has one height
    have hone : ∀ q ≠ S.φ x (0, 0), ∀ t t', lift q t ∈ band (S.φ x) (S.a x) (S.b x) →
        lift q t' ∈ band (S.φ x) (S.a x) (S.b x) → t = t' := by
      rintro q hq t t' ⟨s, hs, u, hu, e⟩ ⟨s', hs', u', hu', e'⟩
      have hq₁ := congrArg vertProj e
      have hq₂ := congrArg vertProj e'
      rw [vertProj_lift, vertProj_lift] at hq₁ hq₂
      obtain ⟨h1, h2⟩ := Prod.mk.inj ((S.box x).injOn (model_mem_square hs hu)
        (model_mem_square hs' hu') (hq₁.symm.trans hq₂))
      obtain rfl : s = s' := by linarith
      have hs0 : s ≠ 0 := fun h => hq (by rw [hq₁, h]; simp)
      obtain rfl : u = u' := mul_right_cancel₀ hs0 (by linarith)
      simpa [lift] using (congrArg (fun p => p 2) e).trans (congrArg (fun p => p 2) e').symm
    have hoff : ∀ q ≠ S.φ x (0, 0), ∀ t,
        lift q t ∈ closure (band (S.φ x) (S.a x) (S.b x))ᶜ := fun q hq t => by
      by_cases hp : lift q t ∈ band (S.φ x) (S.a x) (S.b x)
      · refine mem_closure_of_tendsto (f := fun t' => lift q t') (b := 𝓝[≠] t)
          ((liftHomeo.continuous.comp (by fun_prop : Continuous fun t' : ℝ => (q, t'))).continuousAt
            |>.tendsto.mono_left nhdsWithin_le_nhds) ?_
        filter_upwards [self_mem_nhdsWithin] with t' ht' h
        exact ht' (hone q hq t' t h hp)
      · exact subset_closure hp
    intro p
    by_cases hp : vertProj p = S.φ x (0, 0)
    · rw [← liftHomeo.apply_symm_apply p]
      have : (𝓝[≠] vertProj p).NeBot := Module.punctured_nhds_neBot ℝ _ _
      refine isClosed_closure.mem_of_tendsto (f := fun q => lift q (p 2)) (b := 𝓝[≠] vertProj p)
        ((liftHomeo.continuous.comp
          (by fun_prop : Continuous fun q : EuclideanSpace ℝ (Fin 2) => (q, p 2))).continuousAt
            |>.tendsto.mono_left nhdsWithin_le_nhds) ?_
      filter_upwards [self_mem_nhdsWithin] with q hq
      exact hoff q (fun h => hq (h.trans hp.symm)) _
    · rw [← liftHomeo.apply_symm_apply p]
      exact hoff _ hp _
  have hΔo : ∀ j, IsOpen (range (S.Δ j))ᶜ := fun j =>
    (isCompact_range (S.isEmbedding j).continuous).isClosed.isOpen_compl
  have hbo : ∀ x, IsOpen (band (S.φ x) (S.a x) (S.b x))ᶜ := fun x =>
    (S.box x).isCompact_band.isClosed.isOpen_compl
  rw [surface, compl_union, compl_iUnion, compl_iUnion]
  exact (dense_iInter_of_isOpen hΔo hΔ).inter_of_isOpen_left (dense_iInter_of_isOpen hbo hband)
    (isOpen_iInter_of_finite hΔo)

/-- Two points of the plane off the rims, on the same sides of all the discs, are joined off the
rims. -/
theorem mem_connectedComponentIn_of_forall_eq {g : Fin m → EuclideanSpace ℝ (Fin 2) → ℤˣ}
    (hg : ∀ j q, lift q 0 ∉ range (S.Δ j) → ∀ᶠ q' in 𝓝 q, g j q' = g j q)
    (hne : ∀ j, ∃ q q', lift q 0 ∉ range (S.Δ j) ∧ lift q' 0 ∉ range (S.Δ j) ∧ g j q ≠ g j q')
    {q q' : EuclideanSpace ℝ (Fin 2)} (hq : ∀ j, lift q 0 ∉ range (S.Δ j))
    (hq' : ∀ j, lift q' 0 ∉ range (S.Δ j)) (h : ∀ j, g j q = g j q') :
    q' ∈ _root_.connectedComponentIn {r | ∀ j, lift r 0 ∉ range (S.Δ j)} q := by
  let π : ℂ ≃ₜ EuclideanSpace ℝ (Fin 2) := Complex.orthonormalBasisOneI.repr.toHomeomorph
  let K : Fin m → Set ℂ := fun j => {z | lift (π z) 0 ∈ range (S.Δ j)}
  have hcurve : ∀ j, ∃ γ : Circle → ℂ, Continuous γ ∧ Function.Injective γ ∧ range γ = K j := by
    intro j
    let w : Circle → closedBall (0 : ℂ) 1 := fun z =>
      ⟨z, mem_closedBall_zero_iff.2 (Circle.norm_coe z).le⟩
    have hpt : ∀ z, lift (vertProj (S.Δ j (w z))) 0 = S.Δ j (w z) := fun z => by
      have h : lift (vertProj (S.Δ j (w z))) (S.Δ j (w z) 2) = _ := liftHomeo.apply_symm_apply _
      rwa [(S.rim j (w z)).2.2 (Circle.norm_coe z)] at h
    refine ⟨fun z => π.symm (vertProj (S.Δ j (w z))), π.symm.continuous.comp
      (continuous_vertProj.comp ((S.isEmbedding j).continuous.comp (by fun_prop))),
      fun z z' e => ?_, ?_⟩
    · exact Subtype.ext (congrArg (fun t : closedBall (0 : ℂ) 1 => (t : ℂ))
        ((S.isEmbedding j).injective ((hpt z).symm.trans
          ((congrArg (fun q => lift q 0) (π.symm.injective e)).trans (hpt z')))))
    · ext z
      constructor
      · rintro ⟨z, rfl⟩
        show lift (π (π.symm _)) 0 ∈ range (S.Δ j)
        rw [π.apply_symm_apply, hpt]
        exact ⟨w z, rfl⟩
      · rintro ⟨t, ht⟩
        have h0 : S.Δ j t 2 = 0 := by rw [ht]; simp [lift]
        refine ⟨⟨t, mem_sphere_zero_iff_norm.2 ((S.rim j t).2.1 h0)⟩, ?_⟩
        show π.symm (vertProj (S.Δ j t)) = z
        rw [ht, vertProj_lift, π.symm_apply_apply]
  choose γ hγ hγi hγK using hcurve
  have hsep : ∀ j, π.symm q' ∈ _root_.connectedComponentIn (K j)ᶜ (π.symm q) := fun j => by
    rw [← hγK j]
    refine Jordan.mem_connectedComponentIn_of_sign_eq (hγ j) (hγi j) (g := fun z => g j (π z))
      (fun z hz => π.continuous.continuousAt.eventually (hg j _ fun h => hz ?_)) ?_ ?_ ?_ ?_
    · rw [hγK j]; exact h
    · obtain ⟨r, r', hr, hr', hn⟩ := hne j
      exact ⟨π.symm r, π.symm r', by rw [hγK j]; simpa [K] using hr,
        by rw [hγK j]; simpa [K] using hr', by simpa using hn⟩
    · rw [hγK j]; simpa [K] using hq j
    · rw [hγK j]; simpa [K] using hq' j
    · simpa using h j
  have hjoin := mem_image_of_mem π (Jordan.mem_connectedComponentIn_compl_iUnion (K := K)
    (fun j => hγK j ▸ isCompact_range (hγ j))
    (fun j k hjk => disjoint_left.2 fun z hz hz' =>
      disjoint_left.1 (S.disjoint_disc hjk) hz hz') hsep)
  rw [π.isEmbedding.image_connectedComponentIn_eq, π.apply_symm_apply, π.apply_symm_apply] at hjoin
  convert hjoin using 2
  ext r
  constructor
  · exact fun hr => ⟨π.symm r, by simpa [K] using hr, π.apply_symm_apply r⟩
  · rintro ⟨z, hz, rfl⟩
    simpa [K] using hz

/-- **The regions under the points of the plane.**  Under each point of the plane off the rims
lies one region below the surface.  Two points have the same region exactly when they are joined
off the rims, and an undercrossing arc is next to the region under the middle of its box alone. -/
theorem exists_regionsUnder [Finite ι] :
    ∃ N : EuclideanSpace ℝ (Fin 2) → Set (EuclideanSpace ℝ (Fin 3)),
      ∀ q ∈ {r | ∀ j, lift r 0 ∉ range (S.Δ j)},
        (∃ p ∈ {r | r 2 < 0} \ S.surface,
          N q = _root_.connectedComponentIn ({r | r 2 < 0} \ S.surface) p) ∧
        (∀ q' ∈ {r | ∀ j, lift r 0 ∉ range (S.Δ j)}, N q = N q' ↔
          q' ∈ _root_.connectedComponentIn {r | ∀ j, lift r 0 ∉ range (S.Δ j)} q) ∧
        ∀ p ∈ {r | r 2 < 0} \ S.surface,
          (lift q 0 ∈ closure (_root_.connectedComponentIn ({r | r 2 < 0} \ S.surface) p) ↔
            _root_.connectedComponentIn ({r | r 2 < 0} \ S.surface) p = N q) ∧
          ∀ x, S.φ x (0, 0) = q → ∀ t ∈ Ioo (-1 : ℝ) 1,
            (lift (S.φ x (0, t)) (S.b x t) ∈
                closure (_root_.connectedComponentIn ({r | r 2 < 0} \ S.surface) p) ↔
              _root_.connectedComponentIn ({r | r 2 < 0} \ S.surface) p = N q) := by
  set H : Set (EuclideanSpace ℝ (Fin 3)) := {q | q 2 < 0} with hH
  set U : Set (EuclideanSpace ℝ (Fin 2)) := {r | ∀ j, lift r 0 ∉ range (S.Δ j)} with hU
  have hHo : IsOpen H := isOpen_lt (by fun_prop) continuous_const
  have hlift2 : ∀ q t, lift q t 2 = t := fun q t => by simp [lift]
  obtain ⟨f, hf, hval, hsame⟩ := S.exists_sides
  choose g hgnear hgloc hgne using fun j => S.exists_planeSides j (hf j) (hval j)
  have hfc : ∀ j {T : Set (EuclideanSpace ℝ (Fin 3))}, IsPreconnected T →
      T ⊆ H \ range (S.Δ j) → ∀ p ∈ T, ∀ q ∈ T, f j p = f j q := fun j T hT hTs p hp q hq =>
    hT.constant (fun w hw => (continuousAt_const.congr (EventuallyEq.symm
      (hf j w (hTs hw)))).continuousWithinAt) hp hq
  let N : EuclideanSpace ℝ (Fin 2) → Set (EuclideanSpace ℝ (Fin 3)) := fun q =>
    {p | p ∈ H \ S.surface ∧ ∀ j, f j p = g j q}
  have hcomp : ∀ q, ∀ p ∈ N q, _root_.connectedComponentIn (H \ S.surface) p = N q := by
    intro q p hp
    ext r
    refine ⟨fun hr => ?_, fun hr => (hsame p hp.1 r hr.1).2 fun j => (hp.2 j).trans (hr.2 j).symm⟩
    have hrH := connectedComponentIn_subset _ _ hr
    exact ⟨hrH, fun j => ((hsame p hp.1 r hrH).1 hr j).symm.trans (hp.2 j)⟩
  have hlift0 : ∀ q, Tendsto (fun t => lift q t) (𝓝[<] 0) (𝓝[H] lift q 0) := fun q =>
    tendsto_nhdsWithin_iff.2 ⟨(liftHomeo.continuous.comp
      (by fun_prop : Continuous fun t : ℝ => (q, t))).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds, by
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact (hlift2 q t).trans_lt ht⟩
  have hnear : ∀ q ∈ U, ∀ᶠ r in 𝓝[H] lift q 0, ∀ j, f j r = g j q := fun q hq =>
    eventually_all.2 fun j => hgnear j q (hq j)
  -- a region is known from the points near it
  have hiff : ∀ r ∈ closure H, ∀ q, (∀ᶠ r' in 𝓝[H] r, ∀ j, f j r' = g j q) →
      r ∈ closure (N q) ∧ ∀ p ∈ H \ S.surface,
        (r ∈ closure (_root_.connectedComponentIn (H \ S.surface) p) ↔
          _root_.connectedComponentIn (H \ S.surface) p = N q) := by
    intro r hr q h
    have hrN : r ∈ closure (N q) := by
      have := mem_closure_iff_nhdsWithin_neBot.1 (closure_minimal
        (S.dense_compl_surface.open_subset_closure_inter hHo) isClosed_closure hr)
      refine mem_closure_of_tendsto (f := id) (b := 𝓝[H ∩ S.surfaceᶜ] r)
        (tendsto_id.mono_left nhdsWithin_le_nhds) ?_
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_mono _ inter_subset_left h] with r' hr' hj
      exact ⟨hr', hj⟩
    refine ⟨hrN, fun p hp => ⟨fun hrp => ?_, fun e => e ▸ hrN⟩⟩
    have := mem_closure_iff_nhdsWithin_neBot.1 hrp
    have hsub : _root_.connectedComponentIn (H \ S.surface) p ⊆ H :=
      (connectedComponentIn_subset _ _).trans sdiff_subset
    obtain ⟨r', hj, hr'⟩ :=
      ((h.filter_mono (nhdsWithin_mono r hsub)).and self_mem_nhdsWithin).exists
    rw [connectedComponentIn_eq hr', hcomp q r' ⟨connectedComponentIn_subset _ _ hr', hj⟩]
  have hunder : ∀ q ∈ U, lift q 0 ∈ closure H := fun q _ =>
    mem_closure_iff_nhdsWithin_neBot.2 (hlift0 q).neBot
  refine ⟨N, fun q hq => ?_⟩
  obtain ⟨hqN, hqp⟩ := hiff _ (hunder q hq) q (hnear q hq)
  obtain ⟨p₀, hp₀⟩ := closure_nonempty_iff.1 ⟨_, hqN⟩
  refine ⟨⟨p₀, hp₀.1, (hcomp q p₀ hp₀).symm⟩, fun q' hq' => ⟨fun h => ?_, fun h => ?_⟩,
    fun p hp => ⟨hqp p hp, ?_⟩⟩
  · exact S.mem_connectedComponentIn_of_forall_eq hgloc hgne hq hq' fun j =>
      (hp₀.2 j).symm.trans ((h.subset hp₀).2 j)
  · have : ∀ j, g j q' = g j q := fun j => isPreconnected_connectedComponentIn.constant
      (fun w hw => (continuousAt_const.congr (EventuallyEq.symm (hgloc j w
        ((connectedComponentIn_subset U _ hw : w ∈ U) j)))).continuousWithinAt)
      h (mem_connectedComponentIn hq)
    simp only [N, this]
  -- next to an undercrossing the sides are those under the middle of the box
  rintro x rfl t ht
  obtain ⟨-, -, -, -, hb, -, -, -, -, hab⟩ := S.box x
  refine (hiff _ (subset_closure ((hlift2 _ _).trans_lt (hab t ht).2)) _
    (Eventually.filter_mono nhdsWithin_le_nhds (eventually_all.2 fun j => ?_))).2 p hp
  have hoff : ∀ {p}, p ∈ band (S.φ x) (S.a x) (S.b x) → p ∈ H → p ∈ H \ range (S.Δ j) :=
    fun {p} hp hpH => ⟨hpH, fun hj => (S.meet j x ⟨hj, hp⟩).not_lt hpH⟩
  have harc : (fun t => lift (S.φ x (0, t)) (S.b x t)) '' Ioo (-1 : ℝ) 1 ⊆
      H \ range (S.Δ j) := by
    rintro _ ⟨t, ht, rfl⟩
    exact hoff ⟨-t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, 1, by norm_num, by simp⟩
      ((hlift2 _ _).trans_lt (hab t ht).2)
  obtain ⟨ha0, hb0⟩ := hab 0 (by norm_num)
  have hline : (fun z => lift (S.φ x (0, 0)) z) '' Ico (S.b x 0) 0 ⊆ H \ range (S.Δ j) := by
    rintro _ ⟨z, hz, rfl⟩
    refine hoff ⟨0, by norm_num, (S.a x 0 - z) / (S.a x 0 - S.b x 0), ⟨?_, ?_⟩, ?_⟩
      ((hlift2 _ _).trans_lt hz.2)
    · exact div_nonneg (by linarith [hz.2]) (by linarith)
    · exact (div_le_one (by linarith)).2 (by linarith [hz.1])
    · have : S.a x 0 - S.b x 0 ≠ 0 := by linarith
      simp only [mul_zero, neg_zero]
      congr 1
      field_simp
      ring
  obtain ⟨z, hzj, hz⟩ :=
    (((hlift0 _).eventually (hnear _ hq)).and (Ico_mem_nhdsLT hb0)).exists
  filter_upwards [hf j _ (harc ⟨t, ht, rfl⟩)] with r hr
  exact hr.trans ((hfc j (isPreconnected_Ioo.image _ (liftHomeo.continuous.comp
    (((S.box x).contDiff.continuous.comp (by fun_prop)).prodMk hb)).continuousOn) harc _
      ⟨t, ht, rfl⟩ _ ⟨0, by norm_num, rfl⟩).trans ((hfc j (isPreconnected_Ico.image _
    (liftHomeo.continuous.comp (by fun_prop :
      Continuous fun z : ℝ => (S.φ x (0, 0), z))).continuousOn) hline _
      ⟨S.b x 0, ⟨le_rfl, hb0⟩, rfl⟩ _ ⟨z, hz, rfl⟩).trans (hzj j)))

end LowerSystem

end SkeinStructure.StateSurface
