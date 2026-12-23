/-
Composites of continuation maps along moving cylinders.
-/
import Canon.Lemmas.MonopoleFloer.Levels.JoinedEquations
import Canon.Lemmas.MonopoleFloer.Levels.NearHomotopies
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Continuation.Segment

/-!
# Composites along moving cylinders

The composition of the continuation maps of two functions of the time is chain homotopic, up to a
sign, to the continuation map of the joined function.  Any control of solutions holds for the
homotopy.

## Main result

* `FurtherProofs.MonopoleKnot.DataPath.exists_sub_comp_eq`
-/

open MonopoleFloer
open scoped ContDiff Manifold

noncomputable section

namespace FurtherProofs.MonopoleKnot.DataPath

open SpincBundle.Continuation

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] {P : DataPath Y} {t : ℝ}
  {R : ∀ D D' : SliceDatum, ℤ → ℝ → D.CriticalClass → D'.CriticalClass → Prop}
  (hR : P.IsControl t R)

include hR

/-- **Composites** of continuation maps near the time `t`, for any control `R` of solutions. -/
theorem exists_sub_comp_eq (m : ℕ) {η : ℝ} (hη : 0 < η) : ∃ ρ > 0, ∀ {s s' s''}
    (L' : TimeLine s s') (L'' : TimeLine s' s''), L'.IsSlow t ρ m → L''.IsSlow t ρ m →
      ∀ {q q' q''} {hq : IsTame (P.datum s).isLocalFrameOn (P.datum s).field q}
        {hq' : IsTame (P.datum s').isLocalFrameOn (P.datum s').field q'}
        {hq'' : IsTame (P.datum s'').isLocalFrameOn (P.datum s'').field q''} hr d hr' d' hr'' d''
        {Q' Q''} (h' : P.IsStandard (hq := hq) (hq' := hq') L' hr d hr' d' ρ (m + 3) Q')
        (h'' : P.IsStandard (hq := hq') (hq' := hq'') L'' hr' d' hr'' d'' ρ (m + 3) Q''),
        ∃ L : TimeLine s s'', (∀ ρ', L'.IsSlow t ρ' m → L''.IsSlow t ρ' m →
            L.IsSlow t ρ' (m + m)) ∧
          ∀ {Q} (h : P.IsStandard L hr d hr'' d'' ρ (m + m + 3) Q), ∃ (χ : ℤˣ)
            (H : ((P.counted hr d).CriticalClass →₀ ℤ) →ₗ[ℤ]
              ((P.counted hr'' d'').CriticalClass →₀ ℤ)),
            map _ h.isOver.isCylindrical -
                χ • map _ h''.isOver.isCylindrical ∘ₗ map _ h'.isOver.isCylindrical =
              H ∘ₗ (P.counted hr d).differential + (P.counted hr'' d'').differential ∘ₗ H ∧
            ∀ a b, H (.single a 1) b ≠ 0 →
              R (P.counted hr d).toSliceDatum (P.counted hr'' d'').toSliceDatum 1 η a b := by
  obtain ⟨ρ, hρ, H⟩ := exists_map_sub_eq hR (m + 3 + (m + 3) + 1 + (m + m + 3)) hη
  obtain ⟨δ, hδ, Hδ⟩ := P.exists_map_eq_comp t (half_pos hρ)
  refine ⟨min δ (ρ / 2), by positivity, ?_⟩
  intro s s' s'' L' L'' hL' hL'' q q' q'' hq hq' hq'' hr d hr' d' hr'' d'' Q' Q'' h' h''
  have h1 := min_le_left δ (ρ / 2)
  have h2 : min δ (ρ / 2) ≤ ρ := (min_le_right _ _).trans (half_le_self hρ.le)
  have h3 {s s'} {L : TimeLine s s'} (h : L.IsSlow t (min δ (ρ / 2)) m) : L.IsSlow t δ m :=
    ⟨fun τ => (h.1 τ).trans h1, fun τ => (h.2 τ).trans h1, h.3⟩
  obtain ⟨r, h0, G, hG, a, χ, hGm, hGn, hGa, hGr, hχ⟩ := Hδ (h3 hL') (h3 hL'') h' h''
  refine ⟨L'.join L'' h0, fun ρ' h h' => h.join h0 h', fun {Q} h => ?_⟩
  obtain ⟨S, hS, hSG, hSm, hSt⟩ := hG.exists_segment h.isOver h.exists_eq_endTerm () ()
  have hL := hL'.join h0 hL''
  obtain ⟨F, hF, hF'⟩ := H (L'.join L'' h0) (fun τ => ⟨(hL.norm_sub_le τ).trans h2,
    (hL.norm_deriv_le τ).trans h2⟩) hr d hr'' d'' hS.hasNecks (fun l hl => ⟨hSm l,
      (congrArg (P.IsNearTerm _ _ _ _ _) (funext₂ (hSt l))).mpr ((hGn.mono
        (by linarith [min_le_right δ (ρ / 2)]) le_rfl).combine (h.isNearTerm.mono h2 le_rfl) hl)⟩)
    (lt_add_one a) le_rfl (fun i => by
      obtain ⟨j, hj⟩ := hSG i
      exact hj ▸ hGa j) hG.isCylindrical h.isOver.isCylindrical
    ⟨(hSm 0).trans hGm.symm, funext₂ fun v x => by simp [hSt]⟩
    ⟨(hSm 1).trans h.metric_eq_one.symm, funext₂ fun v x => by simp [hSt]⟩ hGr
    fun x z hz K hK hF hi => h.isRegularOver.isRegularTo x z
      ⟨hz.1, hz.2, subset_closure trivial⟩ K hK hF (hi.trans zero_le_two)
  exact ⟨χ, F, hχ ▸ hF, hF'⟩

end FurtherProofs.MonopoleKnot.DataPath
