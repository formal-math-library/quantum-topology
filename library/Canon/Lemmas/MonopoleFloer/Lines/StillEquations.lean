/-
Regular equations on the cylinder over one datum, near the equations for a path of perturbations.
-/
import Canon.Lemmas.MonopoleFloer.Lines.ShortStepMaps
import Canon.Lemmas.MonopoleFloer.Lines.StillTrajectories
import Canon.Lemmas.MonopoleFloer.Lines.WeightedPaths
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Region.RegularEquations

/-!
# Regular equations on still cylinders

A path of perturbations of a slice leads from the perturbation of one labelled datum to that of
another one. Its equations on the cylinder over the slice become regular if a small one-form is
added, which acts for a unit of time.

## Main result

* `FurtherProofs.MonopoleKnot.DataPath.IsWeightedPath.exists_isRegularOver`
-/

open Manifold MonopoleFloer Set
open scoped ContDiff

noncomputable section

namespace FurtherProofs.MonopoleKnot.DataPath

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] {P : DataPath Y} {s : ℝ}
  {Λ : Type*} {A : Λ → ℝ} {lab : GradedLabel A → Set (MonopoleFloer.Field Y)} {a : ℝ}
  {X X' : (P.datum s).LabelledDatum lab a}

/-- The still cylinder is connected, and it runs into the ends. -/
private theorem exists_lt_time (W : (P.still s).Continuation X.counted X'.counted) (t : ℝ)
    {U : Set (ℝ × Y)} (hU : IsClopen U) (hne : U.Nonempty) : ∃ x ∈ U, t < W.toEnds.time x := by
  obtain ⟨⟨_, y⟩, -⟩ := hne.to_subtype
  have h0 : 0 < max t 0 + 1 := add_pos_of_nonneg_of_pos (le_max_right t 0) one_pos
  have h1 := W.toEnds.isEndSystem.apply_map (.inr ()) (max t 0 + 1, y)
    ((W.toEnds.mem_source_map (.inr ()) _).2 ((one_mul (max t 0 + 1)).symm ▸ h0))
  refine ⟨_, hU.eq_univ hne ▸ mem_univ _, lt_of_lt_of_eq ?_ h1.symm⟩
  exact ((le_max_left t 0).trans_lt (lt_add_one _)).trans_eq (one_mul (max t 0 + 1)).symm

/-- **Regular equations near a weighted path**: a small one-form, which acts from the time `0` to
the time `1`, makes the equations regular. -/
theorem IsWeightedPath.exists_isRegularOver [MeasurableSpace Y] [BorelSpace Y] {R : ℝ}
    {p : ℝ → MonopoleFloer.Field Y → MonopoleFloer.Field Y} (h : IsWeightedPath X X' R p)
    {W : (P.still s).Continuation X.counted X'.counted} {r r' : ℝ} (hW : HasTimes W r r') {ρ : ℝ}
    (hρ : 0 < ρ) (hA : ∀ {ζ : ℝ → Y → Fin 3 → ℝ}, IsSmallForm (P.frame s) ρ (fun _ : Fin 1 => 0) ζ →
      ∀ {F : (P.still s).Family Unit}, IsEquationOf F () (fun t x => p t x + (ζ t, 0)) →
        F.KeepsAllowed W) :
    ∃ ζ : ℝ → Y → Fin 3 → ℝ, IsSmallForm (P.frame s) ρ (fun _ : Fin 1 => 0) ζ ∧
      ∃ F : (P.still s).Family Unit, IsEquationOf F () (fun t x => p t x + (ζ t, 0)) ∧
        F.IsRegularOver W (fun _ _ => ()) univ 1 := by
  obtain ⟨F, hF, hFp, hFs⟩ := hW.exists_isEquationOf_lineMap (L := Unit) h h (φ := fun _ => 0)
    contDiff_const (w := fun _ _ => 0) contMDiff_const (C := 0) fun _ _ _ => rfl
  replace hFp : IsEquationOf F () p := by
    refine (congrArg (IsEquationOf F ()) (funext₂ fun t x => ?_)).mp (hFp ())
    rw [sub_zero, one_smul, zero_smul, add_zero]
    exact add_zero _
  have hN : ∀ k, (Sum.elim (fun _ : Unit => X.counted.toSliceDatum)
      (fun _ : Unit => X'.counted.toSliceDatum) k).IsRegular := by
    rintro (k | k)
    exacts [X.isRegular, X'.isRegular]
  let K : Set ℝ := Icc (1 / 4) (3 / 4)
  have hK : K ⊆ Ioo 0 1 := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hKU (U : Set (ℝ × Y)) (hU : IsClopen U) (hne : U.Nonempty) :
      (U ∩ interior (K ×ˢ univ)).Nonempty := by
    obtain rfl := hU.eq_univ hne
    rw [univ_inter, interior_prod_eq, interior_univ, interior_Icc]
    exact (nonempty_Ioo.2 (by norm_num)).prod univ_nonempty
  have hM (t : ℝ) (U : Set (ℝ × Y)) (hU : IsClopen U) (hne : U.Nonempty) :
      ∃ x ∈ U, t < W.toEnds.time x := exists_lt_time W t hU hne
  have hB := isFormRange_inter_image (P := P.restPath s) (L := .rest le_rfl) (P.isLocalFrameOn s)
    (c := fun _ : Fin 1 => 0) (K := K ×ˢ univ) (prod_mono_left fun t ht =>
      mem_iUnion.2 ⟨0, (hK ht).1.le, (hK ht).2.le.trans_eq (zero_add 1).symm⟩)
    ((P.still s).isFormRange_norm_le (K ×ˢ univ) one_pos) hρ
  have hζ {η : ℝ × Y → PairSpace} (hη : η ∈ {η | (P.still s).IsForm η ∧ tsupport η ⊆ K ×ˢ univ ∧
      ∀ x, ‖η x‖ ≤ 1} ∩ formPath (P.restPath s) (.rest le_rfl) ''
        {b | IsSmallForm (P.frame s) ρ (fun _ : Fin 1 => 0) b}) :
      ∃ ζ, IsSmallForm (P.frame s) ρ (fun _ : Fin 1 => 0) ζ ∧
        (P.datum s).pathEquiv (0, fun t => (ζ t, 0)) = η := by
    obtain ⟨-, ζ, h1, h2⟩ := hη
    exact ⟨ζ, h1, (DFunLike.congr_fun ((P.restPath s).comp _ |>.pathEquiv_datum (Q := P) rfl s 0)
      _).trans h2⟩
  have hFζ {ζ : ℝ → Y → Fin 3 → ℝ}
      (h : (P.still s).IsForm ((P.datum s).pathEquiv (0, fun t => (ζ t, 0)))) :
      IsEquationOf (F.addForm (b := fun _ => 1) contDiff_const h) ()
        fun t x => p t x + (ζ t, 0) := by
    simpa only [one_smul] using hFp.addForm (c := fun _ => 1) contDiff_const h
  obtain ⟨η, h1, h2, h3⟩ := hF.exists_isRegularOver hN hM (isCompact_Icc.prod isCompact_univ)
    (fun m => (hFs m).mono_left (prod_mono_left hK)) hKU hB fun {η} h2 h1 => by
      obtain ⟨ζ, h3, rfl⟩ := hζ h1
      exact hA h3 (hFζ h2)
  obtain ⟨ζ, h4, rfl⟩ := hζ h1
  exact ⟨ζ, h4, _, hFζ h2, h3⟩

end FurtherProofs.MonopoleKnot.DataPath
