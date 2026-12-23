/-
Inverses of the maps of moving cylinders that do not move.
-/
import Canon.Lemmas.MonopoleFloer.Levels.ConstantMaps
import Canon.Lemmas.MonopoleFloer.Lines.ControlledLimits
import Canon.Lemmas.MonopoleFloer.Lines.SameEnds
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Continuation.OtherTimes
import Canon.Lemmas.FurtherProofs.MonopoleKnot.LongNeck.ShiftedEnds

/-!
# Inverses of the maps of resting lines

If all pairs are allowed, then the continuation map of a moving cylinder that does not move has an
inverse up to homotopy, for all classes of spin-c structures.

## Main results

* `FurtherProofs.MonopoleKnot.DataPath.IsWideControl.isControl`: relations which hold for all
  perturbations and allowed pairs.
* `FurtherProofs.MonopoleKnot.DataPath.IsWideControl.exists_inverse`: the inverse.
-/

open scoped Manifold ContDiff
open Set Manifold MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot
open SpincBundle.Continuation (IsMapOf)

/-- A constant function is slow. -/
theorem TimeLine.isSlow_of_eq {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T] {s t : T} {ρ : ℝ}
    {L : TimeLine s s} (hL : ∀ τ, L.toFun τ = s) (hs : ‖s - t‖ ≤ ρ) : L.IsSlow t ρ 0 :=
  ⟨fun τ => (hL τ).symm ▸ hs, fun τ => by
    rw [funext hL, deriv_const, norm_zero]
    exact (norm_nonneg _).trans hs, fun i => i.elim0, fun a _ _ τ _ => (hL τ).trans (hL a).symm⟩

namespace DataPath

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] {T : Type}
  [NormedAddCommGroup T] [NormedSpace ℝ T] {P : DataPath Y T} {t : T} {η : ℝ}
  {R : ∀ D D' : SliceDatum, ℤ → ℝ → D.CriticalClass → D'.CriticalClass → Prop}

/-- **Wide control** holds if all pairs are allowed, too. -/
theorem IsWideControl.isControl (hR : P.IsWideControl t R) : P.IsControl t R where
  refl {s q} hq {η} hη a := by
    obtain ⟨x, hx⟩ := a.exists_isRepresentedBy
    obtain ⟨k, hk⟩ := SliceDatum.exists_hasFlow
      (SliceDatum.zeroPart_mem_symmOps hx.isMonopole.smooth)
    exact hR.of_isRepresentedBy (c := ⟨q, hq, univ, (P.datum s).gaugeField_mem⟩)
      (c' := ⟨q, hq, univ, (P.datum s).gaugeField_mem⟩) hx hx hk hk (by simpa using hη)
  mono := hR.mono
  trans {s s' s'' q q' q'' hq hq' hq'' _ _ _ _ _ _ _} h h' := hR.trans
    (c := ⟨q, hq, univ, (P.datum s).gaugeField_mem⟩)
    (c' := ⟨q', hq', univ, (P.datum s').gaugeField_mem⟩)
    (c'' := ⟨q'', hq'', univ, (P.datum s'').gaugeField_mem⟩) h h'
  of_isNext {s q hq _ _ _} := hR.of_isNext (c := ⟨q, hq, univ, (P.datum s).gaugeField_mem⟩)
    (c' := ⟨q, hq, univ, (P.datum s).gaugeField_mem⟩)
  of_solution n _ hη := by
    obtain ⟨ρ, hρ, h⟩ := hR.of_solution n hη
    refine ⟨ρ, hρ, fun {s s'} L hL {q q' hq hq'} hr d hr' d' {Q} hQ1 hQ hT {a b v j} hj hv hz hd =>
      ?_⟩
    let c : (P.datum s).Change := ⟨q, hq, univ, (P.datum s).gaugeField_mem⟩
    let c' : (P.datum s').Change := ⟨q', hq', univ, (P.datum s').gaugeField_mem⟩
    let W : (P.line L).Continuation (P.counted hr d) (P.counted hr' d') :=
      (P.toLine L).cylinders.change c c'
    have h1 : W = P.ends (hq := hq) (hq' := hq') L hr d hr' d' :=
      SpincBundle.Ends.eq_of_map_eq (by rintro (k | k) <;> rfl) rfl
    rw [← h1] at hQ hv
    have h2 : SpincBundle.Ends.IsShift W (SpincBundle.Ends.late W (by norm_num : (0 : ℝ) ≤ 20)) :=
      SpincBundle.Ends.isShift_late _ _
    exact h L hL (c := c) (c' := c') hr d hr' d' hQ1 (h2.isCylindrical hQ) hT hj
      ((h2.withLimits_eq _).superset hv) hz hd

variable [MeasurableSpace Y] [BorelSpace Y]

/-- **The map of a resting line** has an inverse up to homotopy if all pairs are allowed. -/
theorem IsWideControl.exists_inverse (hR : P.IsWideControl t R) (hη : 0 < η) (m : ℕ) : ∃ ρ > 0,
    ∀ {s} {L : TimeLine s s} (_ : ∀ τ, L.toFun τ = s), ‖s - t‖ ≤ ρ → 2 * L.bound ≤ m →
      ∀ {c : (P.datum s).Change}, P.IsNearChange ρ c → c.allowed = univ →
        ∀ {hr : c.datum.IsRegular} {d} {B},
          let N := hr.counted d
          let V := (P.toLine L).change c c
          V.bundle.IsFormRange V.core B → (∀ ζ ∈ B, ∀ x, ‖ζ x‖ ≤ ρ) →
            ∀ {F}, IsMapOf (N := N) (N' := N) V.ends (V.equation 1) B F →
              ∃ J : Module.End ℤ (N.CriticalClass →₀ ℤ),
                J ∘ₗ N.differential = N.differential ∘ₗ J ∧
                (∀ a b, J (.single a 1) b ≠ 0 → R N.toSliceDatum N.toSliceDatum 0 η a b) ∧
                CountedDatum.AreHomotopic {p | R N.toSliceDatum N.toSliceDatum 1 η p.1 p.2}
                  (J ∘ₗ F) .id := by
  obtain rfl := BorelSpace.measurable_eq (α := Y)
  let : MeasurableSpace Y := borel Y
  have : BorelSpace Y := ⟨rfl⟩
  obtain ⟨ρ₁, hρ₁, h₁⟩ := DataPath.exists_inverse hR.isControl (0 + 2 + m) hη
  obtain ⟨ρ₂, hρ₂, h₂⟩ := P.exists_isNearTerm_add_of_subset (Λ := Unit) t m (half_pos hρ₁)
  refine ⟨min (ρ₁ / 2) ρ₂, by positivity, ?_⟩
  intro s L hL hs hm c hc hA hr d B N V hB hBρ F hF
  obtain ⟨q, hq, A, hg⟩ := c
  obtain rfl : A = univ := hA
  -- the same ends, with a later time
  let W : V.bundle.Continuation N N := P.ends (hq := hq) (hq' := hq) L.late hr d hr d
  let V₀ : V.bundle.Continuation N N := V.ends
  have hVW (k p) : V₀.toEnds.map k p = W.toEnds.map k p := by
    rcases k with k | k
    · exact Prod.ext (show p.1 + -1 * 20 + -1 * L.bound = p.1 + -1 * (L.bound + 20) by ring) rfl
    · exact Prod.ext (show p.1 + 1 * 20 + 1 * L.bound = p.1 + 1 * (L.bound + 20) by ring) rfl
  obtain ⟨χ, hχ⟩ := SpincBundle.Continuation.exists_isMapOf_of_map_eq hVW
  obtain ⟨Q, ζ, hζ, hQ, hQe, hQc, hQt, hQr, hQF⟩ :=
    (hχ V.isForm_base (fun _ => hB.isForm) hF).exists_family V.isForm_base fun _ => hB.isForm
  have h3 : P.IsStandard (hq := hq) (hq' := hq) L.late hr d hr d ρ₁ (0 + 2 + m) Q := by
    refine ⟨congrArg Equation.metric hQt, hQ, hQe, fun {x} hx => lt_of_not_ge fun h3 => ?_, hQr, ?_⟩
    · obtain ⟨k, p, hp, rfl⟩ := W.isEndSystem.exists_map_eq (three_pos.trans_le h3)
      have h4 := h3.trans_eq (W.isEndSystem.apply_map k p hp)
      have h5 : (W.toEnds.map k p).1 ∈ Icc (-(L.bound + 22)) (L.bound + 22) := by
        rcases tsupport_add _ _ (hQc.subset hx) with hx | hx
        · have h6 := (V.tsupport_base_subset hx).1
          exact ⟨by linarith [show -L.bound - 22 ≤ _ from h6.1], h6.2⟩
        · have h6 : _ ∈ Icc (-L.bound) L.bound := (hB.tsupport_subset hζ hx).1
          exact ⟨by linarith [h6.1], by linarith [h6.2]⟩
      rcases k with k | k
      · have h6 : -(L.bound + 22) ≤ p.1 + -1 * (L.bound + 20) := h5.1
        linarith [show 3 ≤ -1 * p.1 from h4]
      · have h6 : p.1 + 1 * (L.bound + 20) ≤ L.bound + 22 := h5.2
        linarith [show 3 ≤ 1 * p.1 from h4]
    · obtain ⟨Z, -, -, -, hZ⟩ := SpincBundle.Ends.exists_equation_eq V.ends V.isForm_base
      have h3 : P.IsNearTerm L q q (min (ρ₁ / 2) ρ₂) (0 + 2) (Z.equation ()).term := by
        rw [hZ]
        exact isNearTerm_equation (L.isSlow_of_eq hL hs) hc hc
      have h4 := h₂ (L := L) (fun τ => (hL τ).symm ▸ hs.trans (min_le_right _ _)) h3
        (hB.isForm hζ) ((hB.tsupport_subset hζ).trans (prod_mono_left (Icc_subset_iUnion (m := m)
          (show L.bound - -L.bound ≤ m by linarith) (Nat.cast_pos.1
            (lt_of_lt_of_le (by linarith [L.one_le_bound]) hm)))))
        fun x => (hBρ ζ hζ x).trans (min_le_right _ _)
      have h5 : Q.equation () = (Z.equation ()).add fun _ => ζ :=
        hQt.trans (congrArg (Equation.add · fun _ => ζ) (hZ.trans (congrArg (Equation.add · _)
          (SpincBundle.Ends.equation_eq_of_map_eq hVW 1))).symm)
      exact congrArg (P.IsNearTerm L.late q q ρ₁ (0 + 2 + m)) (congrArg Equation.term h5) ▸
        h4.mono (by linarith [min_le_left (ρ₁ / 2) ρ₂]) le_rfl
  obtain ⟨J, H, -, hJ, hJF, -, hJr, hHr, -⟩ :=
    h₁ (hs.trans ((min_le_left _ _).trans (half_le_self hρ₁.le))) L.late hL hr d h3
  have h4 : CountedDatum.AreHomotopic {p | R N.toSliceDatum N.toSliceDatum 1 η p.1 p.2} .id
      (J ∘ₗ (χ • F)) := ⟨H, hQF ▸ hJF, hHr⟩
  have h5 (f g : Module.End ℤ (N.CriticalClass →₀ ℤ)) :
      (χ • f) ∘ₗ g = χ • f ∘ₗ g ∧ f ∘ₗ (χ • g) = χ • f ∘ₗ g := by
    rcases Int.units_eq_one_or χ with rfl | rfl <;> simp
  refine ⟨χ • J, (h5 _ _).1.trans ((congrArg (χ • ·) hJ).trans (h5 _ _).2.symm),
    fun a b hab => hJr a b fun h6 => hab ?_, ((h5 _ _).1.trans (h5 _ _).2.symm) ▸ h4.symm⟩
  exact (congrArg (χ • ·) h6).trans (smul_zero _)

end DataPath

end FurtherProofs.MonopoleKnot
