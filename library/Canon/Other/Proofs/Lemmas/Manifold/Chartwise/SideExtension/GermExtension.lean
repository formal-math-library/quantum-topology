import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.SideExtension.CylinderFilling
import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.SideExtension.HandleCut
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# A side germ extends over a meridian disc

A germ along the edges of two sides that matches the rims of meridian discs is changed, away from
the edge, into one defined near the disc as well.

## Main results

* `Canon.Chartwise.IsMeridianChart.exists_germ_through_disc`
* `Canon.Chartwise.IsMeridianChart.trans_germ`: the disc pushed across.
-/

noncomputable section

open Set Metric Filter Function Topology
open scoped Manifold ContDiff

namespace Canon.Chartwise

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {N' : Type*} [TopologicalSpace N'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N']
  {h : N → ℝ} {h' : N' → ℝ} {e : OpenPartialHomeomorph (ℂ × ℝ) N}

/-- A germ defined near the disc of a meridian chart carries it to a meridian chart. -/
theorem IsMeridianChart.trans_germ (he : IsMeridianChart h e) {φ : OpenPartialHomeomorph N N'}
    (hφ : IsSideGerm h h' φ) (hD : e '' (closedBall 0 1 ×ˢ {0}) ⊆ φ.source) :
    IsMeridianChart h' (e.trans φ) where
  contMDiffOn := hφ.contMDiffOn.comp (he.contMDiffOn.mono fun _ hp => hp.1) fun _ hp => hp.2
  contMDiffOn_symm :=
    he.contMDiffOn_symm.comp (hφ.contMDiffOn_symm.mono fun _ hy => hy.1) fun _ hy => hy.2
  disc_subset := fun _ hp => ⟨he.disc_subset hp, hD (mem_image_of_mem e hp)⟩
  pos_iff := fun p hp => (hφ.pos_iff _ hp.2).trans (he.pos_iff p hp.1)
  eq_zero_iff := fun p hp => (hφ.eq_zero_iff hp.2).trans (he.eq_zero_iff p hp.1)

variable [IsManifold (𝓡 3) ∞ N] [T2Space N] [IsManifold (𝓡 3) ∞ N'] [T2Space N']
  {e' : OpenPartialHomeomorph (ℂ × ℝ) N'}

/-- A side germ carrying the rim of one meridian chart onto the rim of another agrees near the
edge with a side germ defined near the first disc. -/
theorem IsMeridianChart.exists_germ_through_disc (he : IsMeridianChart h e)
    (he' : IsMeridianChart h' e') {φ : OpenPartialHomeomorph N N'} (hφ : IsSideGerm h h' φ)
    (hS : IsCompact {x | h x = 0})
    (hrim : (fun z => φ (e (z, 0))) '' sphere 0 1 = (fun z => e' (z, 0)) '' sphere 0 1) :
    ∃ Θ : OpenPartialHomeomorph N N', IsSideGerm h h' Θ ∧
      e '' (closedBall 0 1 ×ˢ {0}) ⊆ Θ.source ∧ ∀ᶠ x in 𝓝ˢ {x | h x = 0}, Θ x = φ x := by
  classical
  set D : Set (ℂ × ℝ) := closedBall 0 1 ×ˢ {0}
  set C : Set (ℂ × ℝ) := sphere 0 1 ×ˢ {0}
  have hDc : IsCompact D := (isCompact_closedBall _ _).prod isCompact_singleton
  have hCD : C ⊆ D := prod_mono sphere_subset_closedBall subset_rfl
  have hCS : ∀ p ∈ C, e p ∈ {x | h x = 0} := fun p hp =>
    (he.eq_zero_iff p (he.disc_subset (hCD hp))).2 (mem_sphere_zero_iff_norm.1 hp.1)
  have himg : ∀ p ∈ C, ∃ q ∈ C, φ (e p) = e' q := by
    rintro ⟨z, t⟩ ⟨hz, rfl : t = 0⟩
    obtain ⟨w, hw, hwz⟩ := hrim.subset (mem_image_of_mem _ hz)
    exact ⟨(w, 0), ⟨hw, rfl⟩, hwz.symm⟩
  set ψ := (e.trans φ).trans e'.symm
  have hψC : C ⊆ ψ.source := fun p hp => by
    obtain ⟨q, hq, hpq⟩ := himg p hp
    refine ⟨⟨he.disc_subset (hCD hp), hφ.subset_source (hCS p hp)⟩, ?_⟩
    change φ (e p) ∈ e'.target
    rw [hpq]
    exact e'.map_source (he'.disc_subset (hCD hq))
  have hψ : ContDiffOn ℝ ∞ ψ ψ.source := contMDiffOn_iff_contDiffOn.1
    (he'.contMDiffOn_symm.comp ((hφ.contMDiffOn.comp (he.contMDiffOn.mono fun p hp => hp.1.1)
      fun p hp => hp.1.2)) fun p hp => hp.2)
  have hψ' : ContDiffOn ℝ ∞ ψ.symm ψ.target := contMDiffOn_iff_contDiffOn.1
    (he.contMDiffOn_symm.comp ((hφ.contMDiffOn_symm.comp (he'.contMDiffOn.mono fun p hp => hp.1)
      fun p hp => hp.2.1)) fun p hp => hp.2.2)
  have hsides : ∀ p ∈ ψ.source,
      (‖(ψ p).1‖ < 1 ↔ ‖p.1‖ < 1) ∧ (‖(ψ p).1‖ = 1 ↔ ‖p.1‖ = 1) := fun p hp => by
    have h1 : ψ p ∈ e'.source := e'.symm.map_source hp.2
    have h2 : e' (ψ p) = φ (e p) := e'.right_inv hp.2
    have h3 : e p ∈ φ.source := hp.1.2
    rw [← he'.pos_iff _ h1, ← he'.eq_zero_iff _ h1, h2, hφ.pos_iff _ h3,
      hφ.eq_zero_iff h3, he.pos_iff _ hp.1.1, he.eq_zero_iff _ hp.1.1]
    exact ⟨Iff.rfl, Iff.rfl⟩
  obtain ⟨B, W, A, hW, hA, hDW, hCA, hBs, hBinj, hBd, hBW, hBA⟩ :=
    exists_cylinder_filling ψ.open_source hψC hψ
      (fun p hp => injective_fderiv_of_leftInverse (L := ψ.symm)
        ((hψ.contDiffAt (ψ.open_source.mem_nhds (hψC hp))).differentiableAt (by simp))
        ((hψ'.contDiffAt (ψ.open_target.mem_nhds (ψ.map_source (hψC hp)))).differentiableAt
          (by simp))
        (eventually_of_mem (ψ.open_source.mem_nhds (hψC hp)) fun y hy => ψ.left_inv hy))
      (ψ.injOn.mono hψC)
      (fun p hp => by
        obtain ⟨q, hq, hpq⟩ := himg p hp
        change (e'.symm (φ (e p))).2 = 0
        rw [hpq, e'.left_inv (he'.disc_subset (hCD hq))]
        exact hq.2)
      (fun p hp => (hsides p hp).1) (fun p hp => (hsides p hp).2) e'.open_source he'.disc_subset
  obtain ⟨s, hs, hsub⟩ := exists_slab_subset
    ((hW.inter e.open_source).inter (hA.union (isOpen_ne_fun (continuous_norm.comp continuous_fst)
      (continuous_const (y := (1 : ℝ))))))
    fun p hp => ⟨⟨hDW hp, he.disc_subset hp⟩, (em (‖p.1‖ = 1)).imp
      (fun h1 => hCA ⟨mem_sphere_zero_iff_norm.2 h1, hp.2⟩) id⟩
  specialize hsub s le_rfl
  set V : Set (ℂ × ℝ) := ball 0 (1 + s) ×ˢ Ioo (-s) s
  have hV : IsOpen V := isOpen_ball.prod isOpen_Ioo
  have hVs : V ⊆ slab s := prod_mono ball_subset_closedBall Ioo_subset_Icc_self
  have hDV : D ⊆ V := fun p hp => ⟨closedBall_subset_ball (by linarith) hp.1,
    by rw [show p.2 = 0 from hp.2]; exact ⟨by linarith, hs⟩⟩
  have hVsrc : V ⊆ e.source := fun p hp => (hsub (hVs hp)).1.2
  have heV : IsOpen (e '' V) := e.isOpen_image_of_subset_source hV hVsrc
  -- the part of the source of the germ away from the changes
  set O₁ : Set N := φ.source \ e '' (slab s \ A)
  have hO₁ : IsOpen O₁ := φ.open_source.sdiff (((isCompact_slab s).diff hA).image_of_continuousOn
    (e.continuousOn.mono fun p hp => (hsub hp.1).1.2)).isClosed
  have hSO₁ : {x | h x = 0} ⊆ O₁ := fun x hx => ⟨hφ.subset_source hx, by
    rintro ⟨p, ⟨hp, hpA⟩, rfl⟩
    exact hpA ((hsub hp).2.resolve_right fun hne => hne ((he.eq_zero_iff p (hsub hp).1.2).1 hx))⟩
  let f : N → N' := fun x => if x ∈ e '' V then e' (B (e.symm x)) else φ x
  have hfV : ∀ p ∈ V, f (e p) = e' (B p) := fun p hp => by
    simp only [f, if_pos (mem_image_of_mem e hp), e.left_inv (hVsrc hp)]
  have hfO : ∀ x ∈ O₁, f x = φ x := fun x hx => by
    by_cases h1 : x ∈ e '' V
    · obtain ⟨p, hp, rfl⟩ := h1
      have hpA : p ∈ A := by_contra fun h2 => hx.2 ⟨p, ⟨hVs hp, h2⟩, rfl⟩
      obtain ⟨hp0, hBp⟩ := hBA p ⟨hpA, (hsub (hVs hp)).1.1⟩
      rw [hfV p hp, hBp]
      exact e'.right_inv hp0.2
    · exact if_neg h1
  have hfeV : ∀ x ∈ e '' V, f x = e' (B (e.symm x)) := fun x hx => if_pos hx
  have hfs : ContMDiffOn (𝓡 3) (𝓡 3) ∞ f (O₁ ∪ e '' V) := by
    rintro x (hx | ⟨p, hp, rfl⟩)
    · exact ((hφ.contMDiffOn.contMDiffAt (φ.open_source.mem_nhds hx.1)).congr_of_eventuallyEq
        (eventually_of_mem (hO₁.mem_nhds hx) hfO)).contMDiffWithinAt
    · have hpW : p ∈ W := (hsub (hVs hp)).1.1
      have h1 : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ × ℝ) ∞ (fun y => B (e.symm y)) (e p) :=
        ContMDiffAt.comp (g := B) _
          (by rw [e.left_inv (hVsrc hp)]
              exact (hBs.contDiffAt (hW.mem_nhds hpW)).contMDiffAt)
          (he.contMDiffOn_symm.contMDiffAt (e.open_target.mem_nhds (e.map_source (hVsrc hp))))
      have h2 : ContMDiffAt (𝓡 3) (𝓡 3) ∞ (fun y => e' (B (e.symm y))) (e p) :=
        ContMDiffAt.comp (g := e') _ (he'.contMDiffOn.contMDiffAt (e'.open_source.mem_nhds
          (by rw [e.left_inv (hVsrc hp)]; exact (hBW p hpW).1))) h1
      exact (h2.congr_of_eventuallyEq (eventually_of_mem
        (heV.mem_nhds (mem_image_of_mem e hp)) hfeV)).contMDiffWithinAt
  have hsign : ∀ x ∈ O₁ ∪ e '' V, 0 < h' (f x) ↔ 0 < h x := by
    rintro x (hx | ⟨p, hp, rfl⟩)
    · rw [hfO x hx]
      exact hφ.pos_iff x hx.1
    · obtain ⟨h1, h2, -⟩ := hBW p (hsub (hVs hp)).1.1
      rw [hfV p hp, he'.pos_iff _ h1, h2, he.pos_iff p (hVsrc hp)]
  set K : Set N := {x | h x = 0} ∪ e '' D
  have hK : IsCompact K := hS.union (hDc.image_of_continuousOn (e.continuousOn.mono he.disc_subset))
  have hKU : K ⊆ O₁ ∪ e '' V := union_subset_union hSO₁ (image_mono hDV)
  -- a point of the set is on the edge or in the open disc
  have hcases : ∀ x ∈ K, (h x = 0 ∧ f x = φ x ∧ h' (f x) = 0) ∨
      ∃ p ∈ D, e p = x ∧ f x = e' (B p) ∧ B p ∈ e'.source ∧ 0 < h' (f x) := fun x hx => by
    rcases hx with hx | ⟨p, hp, rfl⟩
    · exact Or.inl ⟨hx, hfO x (hSO₁ hx), by
        rw [hfO x (hSO₁ hx)]; exact (hφ.eq_zero_iff (hφ.subset_source hx)).2 hx⟩
    · rcases (mem_closedBall_zero_iff.1 hp.1).lt_or_eq with hlt | heq
      · exact Or.inr ⟨p, hp, rfl, hfV p (hDV hp), (hBW p (hDW hp)).1,
          (hsign _ (hKU (Or.inr ⟨p, hp, rfl⟩))).2 ((he.pos_iff p (he.disc_subset hp)).2 hlt)⟩
      · have h0 : h (e p) = 0 := (he.eq_zero_iff p (he.disc_subset hp)).2 heq
        exact Or.inl ⟨h0, hfO _ (hSO₁ h0), by
          rw [hfO _ (hSO₁ h0)]; exact (hφ.eq_zero_iff (hφ.subset_source h0)).2 h0⟩
  have hinj : InjOn f K := fun x hx y hy hxy => by
    rcases hcases x hx with ⟨hx0, hfx, hx'⟩ | ⟨p, hp, rfl, hfx, hpB, hx'⟩ <;>
      rcases hcases y hy with ⟨hy0, hfy, hy'⟩ | ⟨q, hq, rfl, hfy, hqB, hy'⟩
    · exact φ.injOn (hφ.subset_source hx0) (hφ.subset_source hy0) (by rw [← hfx, ← hfy, hxy])
    · rw [hxy] at hx'
      exact absurd hx' hy'.ne'
    · rw [hxy] at hx'
      exact absurd hy' hx'.ne'
    · rw [hBinj hp hq (e'.injOn hpB hqB (by rw [← hfx, ← hfy, hxy]))]
  rcases isEmpty_or_nonempty N with hN | hN
  · exact ⟨φ, hφ, fun x => (hN.false x).elim, Filter.Eventually.of_forall fun x => rfl⟩
  obtain ⟨Θ, hKΘ, hΘU, hΘf, hΘs, hΘs'⟩ := exists_openPartialHomeomorph_of_leftInverse
    (I := 𝓡 3) (J := 𝓡 3) rfl hK (hO₁.union heV) hKU hfs hinj fun x hx => by
    rcases hx with hx | ⟨p, hp, rfl⟩
    · refine ⟨φ.symm, ?_, ?_⟩
      · rw [hfO x (hSO₁ hx)]
        exact hφ.contMDiffOn_symm.contMDiffAt
          (φ.open_target.mem_nhds (φ.map_source (hφ.subset_source hx)))
      · exact eventually_of_mem (hO₁.mem_nhds (hSO₁ hx)) fun y hy => by
          rw [hfO y hy, φ.left_inv hy.1]
    · have hpV : p ∈ V := hDV hp
      have hpB := (hBW p (hDW hp)).1
      obtain ⟨L, hL, hLB⟩ :=
        exists_contDiffAt_leftInverse (hBs.contDiffAt (hW.mem_nhds (hDW hp))) (hBd p hp)
      refine ⟨fun y => e (L (e'.symm y)), ?_, ?_⟩
      · rw [hfV p hpV]
        have h1 : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ × ℝ) ∞ (fun y => L (e'.symm y)) (e' (B p)) :=
          ContMDiffAt.comp (g := L) _ (by rw [e'.left_inv hpB]; exact hL.contMDiffAt)
            (he'.contMDiffOn_symm.contMDiffAt (e'.open_target.mem_nhds (e'.map_source hpB)))
        refine ContMDiffAt.comp (g := e) _ (he.contMDiffOn.contMDiffAt ?_) h1
        refine e.open_source.mem_nhds ?_
        rw [e'.left_inv hpB, hLB.self_of_nhds]
        exact hVsrc hpV
      · have h1 : Tendsto e.symm (𝓝 (e p)) (𝓝 p) := by
          have := (e.symm.continuousAt (e.map_source (hVsrc hpV))).tendsto
          rwa [e.left_inv (hVsrc hpV)] at this
        filter_upwards [heV.mem_nhds (mem_image_of_mem e hpV), h1.eventually hLB,
          h1.eventually_mem (hW.mem_nhds (hDW hp))] with y hy hy1 hy2
        rw [hfeV y hy, e'.left_inv (hBW _ hy2).1, hy1]
        obtain ⟨q, hq, rfl⟩ := hy
        rw [e.left_inv (hVsrc hq)]
  refine ⟨Θ, ⟨hΘs, hΘs', subset_union_left.trans hKΘ, ?_, fun x hx => ?_⟩,
    subset_union_right.trans hKΘ, eventually_nhdsSet_iff_forall.2 fun x hx => ?_⟩
  · rw [← hφ.image_eq, hΘf]
    exact image_congr fun x hx => hfO x (hSO₁ hx)
  · rw [hΘf]
    exact hsign x (hΘU hx)
  · rw [hΘf]
    exact eventually_of_mem (hO₁.mem_nhds (hSO₁ hx)) hfO

end Canon.Chartwise
