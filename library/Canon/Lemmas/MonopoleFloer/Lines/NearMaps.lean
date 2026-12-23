/-
Maps of moving cylinders there and back between changed data.
-/
import Canon.Lemmas.MonopoleFloer.Lines.ControlledLimits
import Canon.Lemmas.MonopoleFloer.Lines.HillMaps
import Canon.Lemmas.MonopoleFloer.Lines.LineMaps
import Canon.Lemmas.MonopoleFloer.Lines.NearEquations
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Continuation.FormRanges
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Continuation.MapOfEquation

/-!
# Maps there and back at near times

The maps of moving cylinders between two near times of a path of data hardly raise the values.  If
they lead there and back to the inclusion of the chains, up to signs and homotopies, then the signs
can be absorbed in the later maps.

## Main results

* `FurtherProofs.MonopoleKnot.DataPath.IsWideControl.exists_relation_of_isMapOf`: the entries of
  the maps.
* `FurtherProofs.MonopoleKnot.DataPath.exists_isFactored`: there and back.
-/

open Manifold MonopoleFloer Set
open scoped ContDiff Manifold

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot
open SpincBundle.Continuation (IsMapOf)

/-- The maps of two lines, with signs. -/
private theorem CountedDatum.Enlargement.exists_isFactored {Y : Type} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y]
    [MeasurableSpace Y] [BorelSpace Y] {N N' : CountedDatum} {X : N.Enlargement}
    {f : N.Slice ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y} {f' : N'.Slice ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y} {V : N.Line N'.toSliceDatum f f'}
    {V' : N'.Line X.datum.toSliceDatum f' f} {Q B F Q' B' G} (hF : IsMapOf V.ends Q B F)
    (hG : IsMapOf V'.ends Q' B' G) (ε ε' : ℤˣ) {η : ℝ}
    (h : CountedDatum.AreHomotopic {p | N.IsNext X.datum.toSliceDatum 1 η p.1 p.2} X.map
      ((ε' • G) ∘ₗ (ε • F)))
    (h0 : ∀ {a b}, F (.single a 1) b ≠ 0 → N.IsNext N'.toSliceDatum 0 η a b)
    (h1 : ∀ {a b}, G (.single a 1) b ≠ 0 → N'.IsNext X.datum.toSliceDatum 0 η a b) :
    ∃ H, X.IsFactored N' η (ε • F) (ε' • G) H := by
  obtain ⟨H, h2, h3⟩ := h
  have := N.isRegular.finite_criticalClass
  have := N'.isRegular.finite_criticalClass
  refine ⟨H, fun x => ?_, fun x => ?_, fun x => ?_, fun {p p'} σ σ' {x} hx => ?_, fun {a b} hab =>
    h0 fun h4 => hab ?_, fun {a b} hab => h1 fun h4 => hab ?_, h3 _ _⟩
  · rw [LinearMap.smul_apply, hF.map_differential (by simp), LinearMap.smul_apply, Units.smul_def,
      Units.smul_def, map_smul]
  · rw [LinearMap.smul_apply, hG.map_differential (by simp), LinearMap.smul_apply, Units.smul_def,
      Units.smul_def, map_smul]
  · rw [add_comm]
    exact LinearMap.congr_fun h2 x
  · obtain ⟨L, hL⟩ := V.exists_action_sub_eq hF σ σ'
    have h4 := LinearMap.congr_fun hL x
    rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply, hx, map_zero,
      add_zero] at h4
    simp only [mapOfMatrix_eq_matrixEndomorphism, LinearMap.smul_apply, Units.smul_def, map_smul,
      ← smul_sub]
    exact Submodule.smul_mem _ _ ⟨L x, h4.symm⟩
  · rw [LinearMap.smul_apply, Units.smul_def, Finsupp.smul_apply, h4, smul_zero]
  · rw [LinearMap.smul_apply, Units.smul_def, Finsupp.smul_apply, h4, smul_zero]

/-- The maps of three lines. -/
private theorem CountedDatum.Enlargement.exists_isFactored_isFactored {Y : Type}
    [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    [CompactSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y] {N N' : CountedDatum}
    {X : N.Enlargement} {X' : N'.Enlargement} {f : N.Slice ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y}
    {f' : N'.Slice ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y} {V : N.Line N'.toSliceDatum f f'}
    {V' : N'.Line X.datum.toSliceDatum f' f} {V'' : X.datum.Line X'.datum.toSliceDatum f f'}
    {Q B F Q' B' G Q'' B'' F'} (hF : IsMapOf V.ends Q B F) (hG : IsMapOf V'.ends Q' B' G)
    (hF' : IsMapOf V''.ends Q'' B'' F') {χ χ' : ℤˣ} {η : ℝ}
    (h : CountedDatum.AreHomotopic {p | N.IsNext X.datum.toSliceDatum 1 η p.1 p.2} X.map
      (χ • G ∘ₗ F))
    (h' : CountedDatum.AreHomotopic {p | N'.IsNext X'.datum.toSliceDatum 1 η p.1 p.2} X'.map
      (χ' • F' ∘ₗ G))
    (h0 : ∀ {a b}, F (.single a 1) b ≠ 0 → N.IsNext N'.toSliceDatum 0 η a b)
    (h1 : ∀ {a b}, G (.single a 1) b ≠ 0 → N'.IsNext X.datum.toSliceDatum 0 η a b)
    (h2 : ∀ {a b}, F' (.single a 1) b ≠ 0 → X.datum.IsNext X'.datum.toSliceDatum 0 η a b) :
    ∃ G F' H H', X.IsFactored N' η F G H ∧ X'.IsFactored X.datum η G F' H' := by
  have e1 : (χ • G) ∘ₗ ((1 : ℤˣ) • F) = χ • G ∘ₗ F := by rw [one_smul]; rfl
  have e2 : ((χ * χ') • F') ∘ₗ (χ • G) = χ' • F' ∘ₗ G := by
    rcases Int.units_eq_one_or χ with rfl | rfl <;> ext <;> simp
  obtain ⟨H, h3⟩ := exists_isFactored hF hG 1 χ (e1 ▸ h) h0 h1
  obtain ⟨H', h4⟩ := exists_isFactored hG hF' χ (χ * χ') (e2 ▸ h') h1 h2
  exact ⟨_, _, H, H', one_smul ℤˣ F ▸ h3, h4⟩

namespace DataPath

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] [MeasurableSpace Y]
  [BorelSpace Y] {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T] {η : ℝ}

/-- **The entries of the maps** of moving cylinders are controlled. -/
theorem IsWideControl.exists_relation_of_isMapOf {P : DataPath Y T} {t : T}
    {R : ∀ D D' : SliceDatum, ℤ → ℝ → D.CriticalClass → D'.CriticalClass → Prop}
    (hR : P.IsWideControl t R) (hη : 0 < η) (m : ℕ) : ∃ ρ > 0, ∀ {s s'} {L : TimeLine s s'},
      2 * L.bound ≤ m → L.IsSlow t ρ m →
      ∀ {c : (P.datum s).Change} {c' : (P.datum s').Change}, P.IsNearChange ρ c →
        P.IsNearChange ρ c' → ∀ {hr : c.datum.IsRegular} {d} {hr' : c'.datum.IsRegular} {d'},
        let V := (P.toLine L).change c c'
        ∀ {B}, V.bundle.IsFormRange V.core B → (∀ ζ ∈ B, ∀ x, ‖ζ x‖ ≤ ρ) → ∀ {F},
          IsMapOf (N := hr.counted d) (N' := hr'.counted d') V.ends (V.equation 1)
            {ζ | (2 : ℝ) • ζ ∈ B} F → ∀ {a b}, F (.single a 1) b ≠ 0 →
              R c.datum c'.datum 0 η a b := by
  obtain ⟨ρ, hρ, h⟩ := hR.exists_relation hη m
  refine ⟨ρ, hρ, ?_⟩
  intro s s' L hLb hL c c' hn hn' hr d hr' d' V B hB hρB F hF a b hab
  obtain ⟨Q, hQ, hQo, ⟨ζ, hζ, h1⟩, rfl⟩ := hF
  have := (hr'.counted d').isRegular.finite_criticalClass
  obtain ⟨l, v, hv, hz, hd⟩ := SpincBundle.Continuation.exists_isSolution_of_entries_ne_zero
    (hP := hQ.hasRegularEnds.toIsCylindrical) (U := univ) (a := a) (b := b) fun h2 => hab
      ((AdmissibleFloer.mapOfMatrix_single_apply _ _ _ _).trans ((one_mul _).trans h2))
  have h2 : Q.problem (fun _ _ => ()) = V.bundle.problem ((V.equation 1).add fun _ => ζ) := h1 ▸ rfl
  rw [h2] at hz hd
  refine h hLb hL hn hn' hr d hr' d' (hB.two_smul.isForm hζ) (hB.two_smul.tsupport_subset hζ)
    (fun x => ?_) (by norm_num) hv hz (by rwa [neg_zero])
  have h3 := hρB _ hζ x
  rw [Pi.smul_apply, norm_smul, Real.norm_ofNat] at h3
  linarith [norm_nonneg (ζ x)]

/-- **There and back**: the maps of moving cylinders with signs. -/
theorem exists_isFactored (P : DataPath Y T) (t : T) (hη : 0 < η) : ∃ ρ > 0, ∀ {s s'}
    {L : TimeLine s s'} {L' : TimeLine s' s}, L.bound = 1 → L'.bound = 1 → L.IsSlow t ρ 1 →
      L'.IsSlow t ρ 1 → ∀ {c : (P.datum s).Change} {c' : (P.datum s').Change},
        P.IsNearChange ρ c → P.IsNearChange ρ c' → ∀ {hr : c.datum.IsRegular} {d}
          {hr' : c'.datum.IsRegular} {d'} {X : (hr.counted d).Enlargement}
          {X' : (hr'.counted d').Enlargement},
          let N := hr.counted d
          let N' := hr'.counted d'
          let V := (P.toLine L).change c c'
          let V' := (P.toLine L').change c' (c.enlarge X)
          let V'' := (P.toLine L).change (c.enlarge X) (c'.enlarge X')
          ∀ {B B' B''}, V.bundle.IsFormRange V.core B → V'.bundle.IsFormRange V'.core B' →
            V''.bundle.IsFormRange V''.core B'' → (∀ ζ ∈ B, ∀ x, ‖ζ x‖ ≤ ρ) →
            (∀ ζ ∈ B', ∀ x, ‖ζ x‖ ≤ ρ) → (∀ ζ ∈ B'', ∀ x, ‖ζ x‖ ≤ ρ) → ∀ {F G F'},
              IsMapOf (N := N) (N' := N') V.ends (V.equation 1) {ζ | (2 : ℝ) • ζ ∈ B} F →
              IsMapOf (N := N') (N' := X.datum) V'.ends (V'.equation 1) {ζ | (2 : ℝ) • ζ ∈ B'} G →
              IsMapOf (N := X.datum) (N' := X'.datum) V''.ends (V''.equation 1)
                {ζ | (2 : ℝ) • ζ ∈ B''} F' → ∀ {χ χ' : ℤˣ},
              CountedDatum.AreHomotopic {p | N.IsNext X.datum.toSliceDatum 1 η p.1 p.2} X.map
                (χ • G ∘ₗ F) →
              CountedDatum.AreHomotopic {p | N'.IsNext X'.datum.toSliceDatum 1 η p.1 p.2} X'.map
                (χ' • F' ∘ₗ G) → ∃ G F' H H', X.IsFactored N' η F G H ∧
                  X'.IsFactored X.datum η G F' H' := by
  obtain ⟨ρ, hρ, h⟩ := (P.isWideControl_isNext t).exists_relation_of_isMapOf hη 2
  refine ⟨ρ, hρ, ?_⟩
  intro s s' L L' hL1 hL1' hL hL' c c' hn hn' hr d hr' d' X X' N N' V V' V'' B B' B'' hB hB' hB''
    hρB hρB' hρB'' F G F' hF hG hF' χ χ' hχ hχ'
  have hL2 : 2 * L.bound ≤ (2 : ℕ) := by rw [hL1, mul_one, Nat.cast_ofNat]
  have hL2' : 2 * L'.bound ≤ (2 : ℕ) := by rw [hL1', mul_one, Nat.cast_ofNat]
  have hs := hL.of_le one_le_two
  have hn₁ : P.IsNearChange ρ (c.enlarge X) := hn
  have hn₁' : P.IsNearChange ρ (c'.enlarge X') := hn'
  have r0 {a : N.CriticalClass} {b : N'.CriticalClass} (hab : F (.single a 1) b ≠ 0) :
      N.IsNext N'.toSliceDatum 0 η a b := h hL2 hs hn hn' hB hρB hF hab
  have r1 {a : N'.CriticalClass} {b : X.datum.CriticalClass} (hab : G (.single a 1) b ≠ 0) :
      N'.IsNext X.datum.toSliceDatum 0 η a b :=
    h hL2' (hL'.of_le one_le_two) hn' hn₁ (hr := hr') (d := d') (hr' := X.isRegular) (d' := d) hB'
      hρB' hG hab
  have r2 {a : X.datum.CriticalClass} {b : X'.datum.CriticalClass} (hab : F' (.single a 1) b ≠ 0) :
      X.datum.IsNext X'.datum.toSliceDatum 0 η a b :=
    h hL2 hs hn₁ hn₁' (hr := X.isRegular) (d := d) (hr' := X'.isRegular) (d' := d') hB'' hρB'' hF'
      hab
  exact CountedDatum.Enlargement.exists_isFactored_isFactored (N := N) (N' := N') (X := X)
    (X' := X') (V := V) (V' := V') (V'' := V'') hF hG hF' hχ hχ' r0 r1 r2

end DataPath

end FurtherProofs.MonopoleKnot
