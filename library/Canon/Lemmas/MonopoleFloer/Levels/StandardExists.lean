/-
Standard monopole equations on moving cylinders exist.
-/
import Canon.Lemmas.MonopoleFloer.Levels.PathEquations
import Canon.Lemmas.MonopoleFloer.Levels.StandardLines
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Generic.ExistsRegular

/-!
# Standard equations exist

Between small perturbations of the ends of a slow moving cylinder stand the one-forms of the path of
data.  With one more small self-dual form the equations are regular.

## Main result

* `FurtherProofs.MonopoleKnot.DataPath.exists_isStandard`
-/

open MonopoleFloer Set Manifold Filter
open scoped ContDiff Topology

noncomputable section

namespace FurtherProofs.MonopoleKnot.DataPath

open InstantonKnot

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] (P : DataPath Y)

/-- **Standard equations exist** between small perturbations of the data near one time. -/
theorem exists_isStandard (t : ℝ) (m : ℕ) {ρ : ℝ} (hρ : 0 < ρ) : ∃ δ > 0, ∀ {s s'}
    (L : TimeLine s s'), L.IsSlow t δ m →
      ∀ {q q'} {hq : IsTame (P.datum s).isLocalFrameOn (P.datum s).field q}
        {hq' : IsTame (P.datum s').isLocalFrameOn (P.datum s').field q'},
        (P.datum s).IsSmallChange δ q → (P.datum s').IsSmallChange δ q' → ∀ hr d hr' d',
          ∃ Q, P.IsStandard (hq := hq) (hq' := hq') L hr d hr' d' ρ (m + 3) Q := by
  obtain ⟨δ, hδ, h1⟩ := P.exists_isNearTerm_add (Λ := Unit) t (half_pos hρ)
  refine ⟨min (ρ / 2) δ, lt_min (half_pos hρ) hδ, ?_⟩
  intro s s' L hL q q' hq hq' hs hs' hr d hr' d'
  have h2 {s q} (hs : (P.datum s).IsSmallChange (min (ρ / 2) δ) q) (x : MonopoleFloer.Field Y)
      (hx : IsSmoothField x) : P.IsNearForm s (ρ / 2) x (q x) := by
    obtain ⟨c, hc, h3⟩ := hs.exists_fieldNorm_sub_le
    exact (h3 x hx).trans
      (mul_le_mul_of_nonneg_right (hc.le.trans (min_le_left _ _)) (by positivity))
  obtain ⟨c, hc⟩ := hL.exists_eq
  obtain ⟨C, hC1, hC, hCn, -, hCt, hCc⟩ :=
    P.exists_isOver_form (hq := hq) (hq' := hq') L hr d hr' d' (h2 hs) (h2 hs') hc
  set W := P.ends (hq := hq) (hq' := hq') L hr d hr' d'
  obtain ⟨p⟩ : Nonempty Y := inferInstance
  have h3 {x : ℝ × Y} (hx : x ∈ Icc (0 : ℝ) 1 ×ˢ univ) : W.time x ≤ 0 := by
    by_contra! h
    obtain ⟨k | k, p, hp, rfl⟩ := W.isEndSystem.exists_map_eq h
    · have h4 : 0 ≤ p.1 + -1 * L.bound := hx.1.1
      have h5 : 0 < -1 * p.1 := (W.mem_source_map (.inl k) p).1 hp
      linarith [L.one_le_bound]
    · have h4 : p.1 + 1 * L.bound ≤ 1 := hx.1.2
      have h5 : 0 < 1 * p.1 := (W.mem_source_map (.inr k) p).1 hp
      linarith [L.one_le_bound]
  have h4 (U : Set (ℝ × Y)) (hU : IsClopen U) (hU' : U.Nonempty) : ∃ x ∈ U, 0 < W.time x := by
    refine ⟨W.toEnds.map (.inr ()) (1, p), hU.eq_univ hU' ▸ mem_univ _, ?_⟩
    rw [W.isEndSystem.apply_map (.inr ()) (1, p) ((W.mem_source_map (.inr ()) (1, p)).2 (by simp))]
    simp
  have h5 (U : Set (ℝ × Y)) (hU : IsClopen U) (hU' : U.Nonempty) :
      (U ∩ interior (Icc (0 : ℝ) 1 ×ˢ univ)).Nonempty := by
    refine ⟨(1 / 2, p), hU.eq_univ hU' ▸ mem_univ _, ?_⟩
    rw [interior_prod_eq, interior_Icc, interior_univ]
    exact ⟨by norm_num, mem_univ _⟩
  have hN := Sum.rec (motive := fun k => (Sum.elim (fun _ : Unit => (P.datum s).perturb hq)
    (fun _ : Unit => (P.datum s').perturb hq') k).IsRegular) (fun _ => hr) fun _ => hr'
  obtain ⟨η, hη, hηK, h6⟩ := SpincBundle.Family.HasNecks.exists_isForm (W := W) hN h4
    (f := fun _ : Unit => ()) contDiff_const (fun _ _ _ => ⟨0, rfl⟩) (k := 2) hC.hasNecks
      (K := Icc (0 : ℝ) 1 ×ˢ univ) (isCompact_Icc.prod isCompact_univ) (fun m => by
        obtain ⟨k, hk⟩ := hCn m
        exact hk ▸ disjoint_left.2 fun x hx hx' => absurd (h3 hx)
          (one_pos.trans_le (SpincBundle.Ends.mem_of_mem_support_endTerm hx').2).not_ge) h5
  obtain ⟨B, hB⟩ := hη.hasCompactSupport.norm.exists_bound_of_continuous
    hη.isSmooth.continuous_norm
  obtain ⟨n, hn⟩ := exists_nat_ge (B / δ)
  have h7 : (n + 1 : ℝ)⁻¹ * B ≤ δ := by
    rw [inv_mul_le_iff₀ n.cast_add_one_pos]
    exact ((div_le_iff₀ hδ).1 hn).trans (by linarith)
  have h8 : (P.line L).IsForm ((n + 1 : ℝ)⁻¹ • η) :=
    ⟨hη.isSmooth.const_smul _, hη.hasCompactSupport.smul_left, fun x =>
      ⟨(congrArg (_ * ·) (hη.eq_zero x).1).trans (mul_zero _),
        (congrArg (_ • ·) (hη.eq_zero x).2).trans (smul_zero _)⟩⟩
  let R := C.addForm (b := fun _ => (n + 1 : ℝ)⁻¹) contDiff_const hη
  have hR : R.IsOver W := ⟨hC.posDef, hC.exists_endTerm, hC.isInner, hC.disjoint⟩
  refine ⟨R, hC1, hR, hCn, fun {x} hx => ?_,
    ⟨hR.hasRegularEnds hN (SpincBundle.Family.keepsAllowed_of_eq_univ (Sum.rec (fun _ => rfl)
      fun _ => rfl)) (fun t U hU hU' => W.isEndSystem.exists_lt_of_exists hU (h4 U hU hU') t)
        ((P.line L).theory.isCondition_of_contDiff contDiff_const), isOpen_univ,
          (toFinite _).isCompact, fun x => (h6 n x).mono fun _ => And.left, by simp⟩, ?_⟩
  · exact hx.elim (fun hx => (hCc x hx).trans_lt (by norm_num))
      fun hx => (h3 (hηK hx)).trans_lt three_pos
  · have h9 := h1 (fun τ => (hL.norm_sub_le τ).trans (min_le_right _ _)) hCt h8 (a := 0)
      ((closure_mono (Function.support_const_smul_subset _ _)).trans (by rwa [zero_add]))
      fun x => (norm_smul (n + 1 : ℝ)⁻¹ (η x)).trans_le ((mul_le_mul_of_nonneg_left
        ((norm_norm _).symm.trans_le (hB x)) (norm_nonneg _)).trans ?_)
    · have h10 : R.term () = fun v x => C.term () v x + ((n + 1 : ℝ)⁻¹ • η) x :=
        funext₂ fun v x => C.addForm_term _ hη () v x
      rw [add_halves] at h9
      exact h10 ▸ h9
    · rwa [Real.norm_of_nonneg (by positivity)]

end FurtherProofs.MonopoleKnot.DataPath
