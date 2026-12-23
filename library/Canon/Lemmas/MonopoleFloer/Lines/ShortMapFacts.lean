/-
Short maps: existence and entries.
-/
import Canon.Lemmas.MonopoleFloer.Lines.NearForms
import Canon.Lemmas.MonopoleFloer.Lines.ShortMaps

/-!
# Short maps

Continuation maps of short steps exist if near equations keep the allowed pairs.  They are chain
maps, and they hardly raise the values of the generators.

## Main results

* `FurtherProofs.MonopoleKnot.DataPath.IsShortMap.of_add_le`: short maps near another point.
* `FurtherProofs.MonopoleKnot.DataPath.IsShortMap.map_differential`
* `FurtherProofs.MonopoleKnot.DataPath.exists_isNext_of_isShortMap`: the entries of short maps.
* `FurtherProofs.MonopoleKnot.DataPath.exists_isShortMap`: existence.
-/

open Finsupp Manifold MonopoleFloer Set
open scoped ContDiff Manifold

noncomputable section

namespace FurtherProofs.MonopoleKnot

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] {T : Type}
  [NormedAddCommGroup T] [NormedSpace ℝ T] {s s' t t' : T} {ρ ρ' : ℝ}

/-- Slow functions near another point. -/
theorem TimeLine.IsSlow.of_add_le {L : TimeLine s s'} {m : ℕ} (h : L.IsSlow t ρ m)
    (ht : ρ + ‖t - t'‖ ≤ ρ') : L.IsSlow t' ρ' m where
  norm_sub_le τ := (norm_sub_le_norm_sub_add_norm_sub _ t _).trans (by linarith [h.norm_sub_le τ])
  norm_deriv_le τ := (h.norm_deriv_le τ).trans (by linarith [norm_nonneg (t - t')])
  exists_eq := h.exists_eq

namespace DataPath

/-- Maps that commute with the differentials up to a sign. -/
private theorem apply_eq_of_smul {A B : Type*} [AddCommGroup A] [AddCommGroup B] {F : A →ₗ[ℤ] B}
    {D : A →ₗ[ℤ] A} {D' : B →ₗ[ℤ] B} {e : ℤˣ} (h : ∀ x, (e • F) (D x) = D' ((e • F) x)) (x : A) :
    F (D x) = D' (F x) := by
  obtain rfl | rfl := Int.units_eq_one_or e <;> simpa using h x

variable {P : DataPath Y T} {c : (P.datum s).Change} {c' : (P.datum s').Change}
  {hr : c.datum.IsRegular} {d : c.datum.OrientationData} {hr' : c'.datum.IsRegular}
  {d' : c'.datum.OrientationData}
  {F : (c.datum.CriticalClass →₀ ℤ) →ₗ[ℤ] (c'.datum.CriticalClass →₀ ℤ)}

/-- Short maps near another point. -/
theorem IsShortMap.of_add_le (h : P.IsShortMap t ρ hr d hr' d' F) (ht : ρ + ‖t - t'‖ ≤ ρ') :
    P.IsShortMap t' ρ' hr d hr' d' F := by
  let : MeasurableSpace Y := borel Y
  have : BorelSpace Y := ⟨rfl⟩
  obtain ⟨L, hL, h1, e, he, hF⟩ := h
  exact ⟨L, hL, h1.of_add_le ht, e, he, hF.mono fun ζ hζ =>
    ⟨hζ.1, hζ.2.1, fun x => (hζ.2.2 x).trans (by linarith [norm_nonneg (t - t')])⟩⟩

/-- Short maps are chain maps. -/
theorem IsShortMap.map_differential (h : P.IsShortMap t ρ hr d hr' d' F)
    (x : c.datum.CriticalClass →₀ ℤ) :
    F ((hr.counted d).differential x) = (hr'.counted d').differential (F x) := by
  let : MeasurableSpace Y := borel Y
  have : BorelSpace Y := ⟨rfl⟩
  obtain ⟨L, -, -, e, -, hF⟩ := h
  exact apply_eq_of_smul (hF.map_differential (by simp)) x

variable (P) (t)

/-- **The entries of short maps**: degrees and values hardly rise. -/
theorem exists_isNext_of_isShortMap {η : ℝ} (hη : 0 < η) : ∃ ρ > 0, ∀ {s s'}
    {c : (P.datum s).Change} {c' : (P.datum s').Change}, P.IsNearChange ρ c →
      P.IsNearChange ρ c' → ∀ {hr : c.datum.IsRegular} {d} {hr' : c'.datum.IsRegular} {d'} {F},
        P.IsShortMap t ρ hr d hr' d' F → ∀ {g g'}, F (single g 1) g' ≠ 0 →
          c.datum.IsNext c'.datum 0 η g g' := by
  let : MeasurableSpace Y := borel Y
  have : BorelSpace Y := ⟨rfl⟩
  obtain ⟨ρ, hρ, h⟩ := (P.isWideControl_isNext t).exists_relation_of_isMapOf hη 2
  have e1 : ρ / 2 ≤ ρ := half_le_self hρ.le
  refine ⟨ρ / 2, half_pos hρ, ?_⟩
  rintro s s' c c' hc hc' hr d hr' d' F ⟨L, hLb, hL, e, -, hF⟩ g g' hg
  let V := (P.toLine L).change c c'
  refine h (L := L) (by norm_num [hLb]) ((hL.mono e1).of_le one_le_two) (hc.mono e1) (hc'.mono e1)
    (V.bundle.isFormRange_norm_le V.core hρ) (fun ζ hζ => hζ.2.2) (hF.mono fun ζ hζ => ?_)
    (a := g) (b := g') ?_
  · refine ⟨hζ.1.const_smul 2, (closure_mono (Function.support_const_smul_subset 2 ζ)).trans hζ.2.1,
      fun x => ?_⟩
    rw [Pi.smul_apply, norm_smul, Real.norm_two]
    linarith [hζ.2.2 x]
  · change e • F (single g 1) g' ≠ 0
    rwa [ne_eq, smul_eq_zero_iff_eq]

/-- **Short maps exist** if near equations keep the allowed pairs. -/
theorem exists_isShortMap {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) : ∃ δ > 0, ∀ {ρ}, 0 < ρ → ρ ≤ δ →
    ∀ {s s'}, ‖s - t‖ ≤ δ → ‖s' - s‖ ≤ ρ / 4 → ∀ {c : (P.datum s).Change}
      {c' : (P.datum s').Change}, P.IsNearChange δ c → P.IsNearChange δ c' →
      P.KeepsNear t ρ₀ 5 c c' → ∀ (hr : c.datum.IsRegular) d (hr' : c'.datum.IsRegular) d',
        ∃ F, P.IsShortMap s ρ hr d hr' d' F := by
  let : MeasurableSpace Y := borel Y
  have : BorelSpace Y := ⟨rfl⟩
  obtain ⟨δ, hδ, -, h⟩ := exists_keeps_equation P t two_pos hρ₀
  refine ⟨δ / 2, half_pos hδ, ?_⟩
  intro ρ hρ hρδ s s' hs hs' c c' hc hc' hk hr d hr' d'
  have hL : (TimeLine.step s s').IsSlow s ρ 1 :=
    TimeLine.isSlow_step (by rw [sub_self, norm_zero]; positivity) hs'
  let V := (P.toLine (.step s s')).change c c'
  have hB := V.bundle.isFormRange_norm_le V.core hρ
  obtain ⟨F, hF⟩ := SliceDatum.Line.exists_isMapOf (N := hr.counted d) (N' := hr'.counted d')
    (C := univ) (V := V) hB fun ζ hζ => h (L := .step s s') (by norm_num [TimeLine.step])
      (hL.of_add_le (by linarith)) hk (hc.mono (by linarith)) (hc'.mono (by linarith)) hr d hr' d'
      (hζ.1.const_smul 2) ((closure_mono (Function.support_const_smul_subset 2 ζ)).trans hζ.2.1)
      fun x => by
        rw [Pi.smul_apply, norm_smul, Real.norm_two]
        linarith [hζ.2.2 x]
  obtain ⟨e, he⟩ := P.exists_isComplexSign (L := .step s s') (hr := hr) (d := d) (hr' := hr')
    (d' := d')
  refine ⟨e • F, .of_isMapOf rfl hL he (hF.mono fun ζ hζ => ?_)⟩
  refine ⟨hB.two_smul.isForm hζ, hB.two_smul.tsupport_subset hζ, fun x => ?_⟩
  have h1 := hζ.2.2 x
  rw [Pi.smul_apply, norm_smul, Real.norm_two] at h1
  linarith [norm_nonneg (ζ x)]

end DataPath

end FurtherProofs.MonopoleKnot
