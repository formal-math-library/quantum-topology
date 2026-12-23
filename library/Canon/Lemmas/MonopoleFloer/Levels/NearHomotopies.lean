/-
Homotopies of continuation maps on moving cylinders.
-/
import Canon.Lemmas.MonopoleFloer.Levels.Control
import Canon.Lemmas.MonopoleFloer.Levels.NearTerms
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Continuation.Homotopies

/-!
# Homotopies on moving cylinders

Two regular equations on one moving cylinder are joined by a path of equations whose perturbations
are near the one-forms of the path of data.  So the continuation maps are homotopic, and any control
of solutions holds for the entries of the homotopy.

## Main results

* `FurtherProofs.MonopoleKnot.DataPath.exists_map_sub_eq_of_hasNecks`: the homotopy of any path.
* `FurtherProofs.MonopoleKnot.DataPath.exists_map_sub_eq`: the homotopy of near equations.
-/

open MonopoleFloer Set Manifold Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherProofs.MonopoleKnot.DataPath

open InstantonKnot SpincBundle.Continuation

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] {V : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V] (P : DataPath Y V)

/-- **Paths of equations** on one moving cylinder give homotopies, whose entries come from monopoles
of dimension minus one for equations on the path with a small further form in a free slab. -/
theorem exists_map_sub_eq_of_hasNecks {s s' : V} {L : TimeLine s s'}
    {q q' : MonopoleFloer.Field Y → MonopoleFloer.Field Y}
    {hq : IsTame (P.datum s).isLocalFrameOn (P.datum s).field q}
    {hq' : IsTame (P.datum s').isLocalFrameOn (P.datum s').field q'} {hr d hr' d'}
    {F : (P.line L).Family ℝ} (hF : F.HasNecks (P.ends (hq := hq) (hq' := hq') L hr d hr' d'))
    {a b : ℝ} (hab : a < b) (hs : ∀ i, Disjoint (Icc a b ×ˢ univ) (F.neckTerm i).support)
    {Q Q' : (P.line L).Family Unit} (hQ : Q.IsCylindrical (P.ends L hr d hr' d'))
    (hQ' : Q'.IsCylindrical (P.ends L hr d hr' d')) (h0 : F.AgreesAt 0 Q ())
    (h1 : F.AgreesAt 1 Q' ())
    (h2 : ∀ x, (Q.problem fun _ _ => ()).IsRegularTo
      {z | z.2 ∈ withLimits (SpincBundle.Ends.toEnd (P.ends L hr d hr' d')) x} 0)
    (h3 : ∀ x, (Q'.problem fun _ _ => ()).IsRegularTo
      {z | z.2 ∈ withLimits (SpincBundle.Ends.toEnd (P.ends L hr d hr' d')) x} 0)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ H : ((P.counted hr d).CriticalClass →₀ ℤ) →ₗ[ℤ] ((P.counted hr' d').CriticalClass →₀ ℤ),
      map _ hQ' - map _ hQ =
          H ∘ₗ (P.counted hr d).differential + (P.counted hr' d').differential ∘ₗ H ∧
        ∀ x y, H (.single x 1) y ≠ 0 → ∃ z ∈ Icc (0 : ℝ) 1, ∃ η, ∃ hη : (P.line L).IsForm η,
          tsupport η ⊆ Icc a b ×ˢ univ ∧ (∀ p, ‖η p‖ ≤ δ) ∧
            ∃ v ∈ withLimits (SpincBundle.Ends.toEnd (P.ends L hr d hr' d')) (limits x y),
              let F' := ((F.comp (f := fun _ : Unit => z) contDiff_const).addForm (b := fun _ => 1)
                contDiff_const hη).problem fun _ _ => ()
              F'.IsSolution ((), v) ∧ F'.HasDimension ((), v) (-1) := by
  let W := P.ends (hq := hq) (hq' := hq') L hr d hr' d'
  obtain ⟨p⟩ : Nonempty Y := inferInstance
  have h4 (U : Set (ℝ × Y)) (hU : IsClopen U) (hU' : U.Nonempty) : ∃ x ∈ U, 0 < W.time x := by
    refine ⟨W.toEnds.map (.inr ()) (1, p), hU.eq_univ hU' ▸ mem_univ _, ?_⟩
    rw [W.isEndSystem.apply_map (.inr ()) (1, p) ((W.mem_source_map (.inr ()) (1, p)).2 (by simp))]
    simp
  have h5 (U : Set (ℝ × Y)) (hU : IsClopen U) (hU' : U.Nonempty) :
      (U ∩ interior (Icc a b ×ˢ univ)).Nonempty := by
    refine ⟨((a + b) / 2, p), hU.eq_univ hU' ▸ mem_univ _, ?_⟩
    rw [interior_prod_eq, interior_Icc, interior_univ]
    exact ⟨⟨by linarith, by linarith⟩, mem_univ _⟩
  have h6 (η) (hη : (P.line L).IsForm η) (_ : tsupport η ⊆ Icc a b ×ˢ univ) :
      ∀ᶠ c in 𝓝 (0 : ℝ), c • η ∈ {η | ∀ x, ‖η x‖ ≤ δ} := by
    obtain ⟨C, hC⟩ := hη.hasCompactSupport.norm.exists_bound_of_continuous
      hη.isSmooth.continuous_norm
    have h5 : Tendsto (fun c : ℝ => ‖c‖ * C) (𝓝 0) (𝓝 0) := by
      have h7 := (show Continuous fun c : ℝ => ‖c‖ * C by fun_prop).tendsto 0
      rwa [norm_zero, zero_mul] at h7
    filter_upwards [h5.eventually_le_const hδ] with c hc x
    exact (norm_smul c (η x)).trans_le ((mul_le_mul_of_nonneg_left
      ((norm_norm _).symm.trans_le (hC x)) (norm_nonneg c)).trans hc)
  obtain ⟨H, hH, h7⟩ := SpincBundle.Continuation.exists_map_sub_eq (W := W) (by simp) h4 hF
    (isCompact_Icc.prod isCompact_univ) hs h5 hQ hQ' h0 h1 h2 h3 h6 fun _ _ _ _ _ _ =>
      SpincBundle.Family.keepsAllowed_of_eq_univ (Sum.rec (fun _ => rfl) fun _ => rfl)
  refine ⟨H, hH, fun x y hxy => ?_⟩
  obtain ⟨z, hz, η, hηδ, hη, hηK, h8⟩ := h7 x y hxy
  exact ⟨z, segment_eq_Icc (zero_le_one' ℝ) ▸ hz, η, hη, hηK, hηδ, h8⟩

/-- **Paths of near equations** on one moving cylinder. -/
theorem exists_map_sub_eq {P : DataPath Y V} {t : V}
    {R : ∀ D D' : SliceDatum, ℤ → ℝ → D.CriticalClass → D'.CriticalClass → Prop}
    (hR : P.IsControl t R) (n : ℕ) {η : ℝ} (hη : 0 < η) : ∃ ρ > 0, ∀ {s s'}
    (L : TimeLine s s'), (∀ τ, ‖L.toFun τ - t‖ ≤ ρ ∧ ‖deriv L.toFun τ‖ ≤ ρ) →
      ∀ {q q'} {hq : IsTame (P.datum s).isLocalFrameOn (P.datum s).field q}
        {hq' : IsTame (P.datum s').isLocalFrameOn (P.datum s').field q'} hr d hr' d',
        let W := P.ends (hq := hq) (hq' := hq') L hr d hr' d'
        ∀ {F : (P.line L).Family ℝ}, F.HasNecks W → (∀ l ∈ Icc (0 : ℝ) 1, F.metric l = 1 ∧
          P.IsNearTerm L q q' ρ n (F.term l)) → ∀ {a b : ℝ}, a < b → b ≤ a + 1 →
          (∀ i, Disjoint (Icc a b ×ˢ univ) (F.neckTerm i).support) →
          ∀ {Q Q' : (P.line L).Family Unit} (hQ : Q.IsCylindrical W) (hQ' : Q'.IsCylindrical W),
            F.AgreesAt 0 Q () → F.AgreesAt 1 Q' () →
            (∀ x, (Q.problem fun _ _ => ()).IsRegularTo {z | z.2 ∈ withLimits W.toEnd x} 0) →
            (∀ x, (Q'.problem fun _ _ => ()).IsRegularTo {z | z.2 ∈ withLimits W.toEnd x} 0) →
            ∃ H : ((P.counted hr d).CriticalClass →₀ ℤ) →ₗ[ℤ]
                ((P.counted hr' d').CriticalClass →₀ ℤ),
              map W hQ' - map W hQ =
                H ∘ₗ (P.counted hr d).differential + (P.counted hr' d').differential ∘ₗ H ∧
              ∀ a b, H (.single a 1) b ≠ 0 →
                R (P.counted hr d).toSliceDatum (P.counted hr' d').toSliceDatum 1 η a b := by
  obtain ⟨ρ, hρ, h1⟩ := hR.of_solution (n + 1) hη
  obtain ⟨δ, hδ, h2⟩ := P.exists_isNearTerm_add (Λ := ℝ) t (half_pos hρ)
  refine ⟨min (ρ / 2) δ, lt_min (half_pos hρ) hδ, ?_⟩
  intro s s' L hL q q' hq hq' hr d hr' d' W F hF hFL a b hab hba hd Q Q' hQ hQ' h0 h0' hr0 hr0'
  have h3 : min (ρ / 2) δ ≤ ρ := (min_le_left _ _).trans (half_le_self hρ.le)
  obtain ⟨H, hH, h4⟩ := P.exists_map_sub_eq_of_hasNecks hF hab hd hQ hQ' h0 h0' hr0 hr0' hδ
  refine ⟨H, hH, fun x y hxy => ?_⟩
  obtain ⟨z, hz, φ, hφ, hφK, hφδ, v, hv, hv', hv''⟩ := h4 x y hxy
  have h5 := h2 (fun τ => (hL τ).1.trans (min_le_right _ _)) (hFL z hz).2 hφ
    (hφK.trans (prod_mono_left (Icc_subset_Icc_right hba))) hφδ
  have h6 : ((F.comp (f := fun _ : Unit => z) contDiff_const).addForm (b := fun _ => 1)
      contDiff_const hφ).term () = fun v x => F.term z v x + φ x := by
    funext v x
    rw [SpincBundle.Family.addForm_term, one_smul]
    rfl
  exact h1 L (fun τ => ⟨(hL τ).1.trans h3, (hL τ).2.trans h3⟩) hr d hr' d' (hFL z hz).1
    ((hF.comp contDiff_const).addForm contDiff_const hφ).toIsCylindrical
    (h6 ▸ h5.mono (by linarith [min_le_left (ρ / 2) δ]) le_rfl) (by norm_num) hv hv' hv''

end FurtherProofs.MonopoleKnot.DataPath
