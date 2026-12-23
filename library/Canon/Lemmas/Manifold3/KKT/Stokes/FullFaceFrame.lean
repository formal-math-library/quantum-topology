/-
The flux on the block of all vertices, read on screens.
-/
import Canon.Lemmas.Manifold3.KKT.Anomaly.DiagonalRate
import Canon.Lemmas.Manifold3.KKT.Anomaly.WindowIntegrable
import Canon.Lemmas.Manifold3.KKT.Stokes.FaceForms

/-!
# The flux on the full face in framed screens

When all vertices form one finite block, a configuration of offsets is the place of the block
and, in the framing, a screen.  The forms on the face are then the boundary data on the screen,
up to a shear from the place to screens, which the value on screens does not see.  So the flux of
a differential is its value on the radial vector times the determinant of the framing on the
screens times the value on screens.

## Main definitions

* `Manifold3.KKT.placeFraming`: the coordinates about a place read in the framing.
* `Manifold3.KKT.framedScreen`: the screen of offsets in the framing.
* `Manifold3.KKT.screenDensity`: the value on the screen.

## Main results

* `Manifold3.KKT.screenDensity_smul`: the density is homogeneous.
* `Manifold3.KKT.screenValue_smul`: products of forms that follow dilations are homogeneous.
* `Manifold3.KKT.BlockMap.fluxDensity_eq_screenValue`: the flux of forms on framed screens.
* `Manifold3.KKT.BlockMap.fluxDensity_full`: the flux on the full face.

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Manifold Jacobi Jacobi.PointClusters Module
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold3.KKT

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {e : E3 → M} {x : M}
  {τ : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p}
  {B : (q : ℝ × (M × EuclideanSpace ℝ (Fin 3))) → TangentSpace familyModel q [⋀^Fin 2]→L[ℝ] ℝ}

/-- A velocity in the coordinates about `x`, read in the framing at the place of `c`. -/
def placeFraming (e : E3 → M) (τ : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p)
    (x : M) (c : E3) : E3 →ₗ[ℝ] E3 :=
  (τ (placeMap e x c)).symm.toLinearMap.comp
    (mfderiv 𝓘(ℝ, E3) (𝓡 3) (placeMap e x) c).toLinearMap

/-- The velocity in the coordinates about `x` as a vector. -/
def placeVelocity (e : E3 → M) (x : M) (c : E3) : E3 →L[ℝ] E3 :=
  mfderiv 𝓘(ℝ, E3) (𝓡 3) (placeMap e x) c

/-- The framed direction is smooth in the place and the velocity. -/
theorem differentiableAt_placeFraming [IsManifold (𝓡 3) ∞ M] [T1Space M]
    {o : Manifold.Orientation (𝓡 3) M} {r : ℝ} (hτ : IsStandardAtInfinity o e r τ) {c : E3}
    (hd : ∀ᶠ w in 𝓝 c, ContMDiffAt 𝓘(ℝ, E3) (𝓡 3) ∞ (placeMap e x) w)
    (hne : placeMap e x c ≠ e 0) (δ : E3) :
    DifferentiableAt ℝ (fun w : E3 × E3 => placeFraming e τ x w.1 w.2) (c, δ) := by
  set P := placeMap e x
  set x₀ := P c
  have hsrc : ∀ᶠ w in 𝓝 c, P w ∈ (extChartAt (𝓡 3) x₀).source :=
    hd.self_of_nhds.continuousAt.preimage_mem_nhds
      ((isOpen_extChartAt_source x₀).mem_nhds (mem_extChartAt_source x₀))
  set g : E3 → E3 := extChartAt (𝓡 3) x₀ ∘ P
  have hg : ContDiffAt ℝ ∞ g c := contMDiffAt_iff_contDiffAt.1
    ((contMDiffAt_extChartAt' (by simpa only [extChartAt_source] using hsrc.self_of_nhds)).comp c
      hd.self_of_nhds)
  have hfg : DifferentiableAt ℝ (fderiv ℝ g) c :=
    (hg.fderiv_right (m := 1) (WithTop.coe_le_coe.2 le_top)).differentiableAt one_ne_zero
  have hg1 : DifferentiableAt ℝ g c := hg.differentiableAt (by simp)
  have hfd : ContDiffAt ℝ ∞ (framedDirection x₀ τ) (g c, fderiv ℝ g c δ) :=
    contDiffAt_framedDirection isOpen_compl_singleton hτ.2.2.2.1 x₀
      ((extChartAt (𝓡 3) x₀).map_source hsrc.self_of_nhds)
      (by rw [show (g c, fderiv ℝ g c δ).1 = extChartAt (𝓡 3) x₀ (P c) from rfl,
            (extChartAt (𝓡 3) x₀).left_inv hsrc.self_of_nhds]; exact hne)
  have h1 : DifferentiableAt ℝ (fun w : E3 × E3 => (g w.1, fderiv ℝ g w.1 w.2)) (c, δ) :=
    (DifferentiableAt.comp (g := g) (c, δ) hg1 differentiableAt_fst).prodMk
      ((DifferentiableAt.comp (g := fderiv ℝ g) (c, δ) hfg differentiableAt_fst).clm_apply
        differentiableAt_snd)
  refine ((hfd.differentiableAt (by simp)).comp (c, δ) h1).congr_of_eventuallyEq ?_
  filter_upwards [(continuous_fst.tendsto (c, δ)).eventually (hd.and hsrc)] with w hw
  have hgd : HasFDerivAt g (placeDeriv e x x₀ w.1) w.1 :=
    Manifold.hasFDerivAt_extChartAt_comp (𝓡 3) (hw.1.mdifferentiableAt (by simp)) hw.2
  have hgw : fderiv ℝ g w.1 = placeDeriv e x x₀ w.1 := hgd.fderiv
  show placeFraming e τ x w.1 w.2 =
    framedDirection x₀ τ (extChartAt (𝓡 3) x₀ (P w.1), fderiv ℝ g w.1 w.2)
  rw [framedDirection_of_eq ((extChartAt (𝓡 3) x₀).left_inv hw.2), hgw]
  exact congrArg (τ (P w.1)).symm (tangentCoordChange_placeDeriv hw.2 w.2).symm

variable {k : ℕ} {p : Fin (k + 1) × Fin 3 → Fin (k + 1) × Fin 3}
  {T : Finset (Fin (k + 1) × Fin 3)}

/-- The screens of all vertices but the first. -/
abbrev Screens (k : ℕ) : Type := {v : Fin (k + 1) // v ≠ 0} → R3

/-- The framing on every vertex of a screen. -/
def screenFraming (L : R3 →ₗ[ℝ] R3) : Screens k →L[ℝ] Screens k :=
  ContinuousLinearMap.pi fun v => L.toContinuousLinearMap.comp (ContinuousLinearMap.proj v)

theorem screenFraming_apply (L : R3 →ₗ[ℝ] R3) (y : Screens k) (v : {v : Fin (k + 1) // v ≠ 0}) :
    screenFraming L y v = L (y v) := rfl

theorem det_screenFraming (L : R3 →ₗ[ℝ] R3) :
    (screenFraming (k := k) L).det = LinearMap.det L ^ k := by
  refine Eq.trans (LinearMap.det_pi fun _ : {v : Fin (k + 1) // v ≠ 0} => L) ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_subtype_compl, Fintype.card_fin,
    Fintype.card_subtype_eq, Nat.add_sub_cancel]

/-- The screen of offsets in the framing. -/
def framedScreen (L : R3 →ₗ[ℝ] R3) (y : Screens k) : Fin (k + 1) → R3 :=
  screenOf 0 (screenFraming L y)

theorem framedScreen_eq (L : R3 →ₗ[ℝ] R3) (y : Screens k) (v : Fin (k + 1)) :
    framedScreen L y v = L (screenOf 0 y v) := by
  by_cases h : v = 0 <;> simp [framedScreen, screenOf, screenFraming_apply, h]

/-- The value on a screen of the data at the place of `c`. -/
def screenDensity (hp : Function.Involutive p) (hT : ∀ h, h ∈ T ↔ p h ∉ T)
    (B : (q : ℝ × (M × EuclideanSpace ℝ (Fin 3))) → TangentSpace familyModel q [⋀^Fin 2]→L[ℝ] ℝ)
    (t : ℝ) (y₀ : M) (A : Fin 3 → R3) (u : Fin (k + 1) → R3) : ℝ :=
  screenValue 0 hp hT (dataEdgeForm B t y₀ p u) (gaugeSlope u) (rateDirections A)

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
/-- A product of forms that follow the dilations of the screen is homogeneous of top degree. -/
theorem screenValue_smul {P : Type*} [AddCommGroup P] [Module ℝ P] (hp : Function.Involutive p)
    (hT : ∀ h, h ∈ T ↔ p h ∉ T)
    {β β' : Fin (k + 1) × Fin 3 → P × (Fin (k + 1) → R3) →ₗ[ℝ] P × (Fin (k + 1) → R3) →ₗ[ℝ] ℝ}
    {c : ℝ} (hc : 0 < c)
    (hβ : ∀ h ∈ T, ∀ X Z, β' h (X.1, c • X.2) (Z.1, c • Z.2) = β h X Z) (u : Fin (k + 1) → R3)
    (Y : Fin 4 → P) :
    c ^ (3 * k) * screenValue 0 hp hT β' (gaugeSlope (c • u)) Y =
      screenValue 0 hp hT β (gaugeSlope u) Y := by
  have hdet : (c • ContinuousLinearMap.id ℝ (Screens k)).det = c ^ (3 * k) := by
    show LinearMap.det (c • (LinearMap.id : Screens k →ₗ[ℝ] Screens k)) = _
    rw [LinearMap.det_smul, LinearMap.det_id, mul_one, Module.finrank_pi_fintype]
    simp [Fintype.card_subtype_compl, mul_comm]
  rw [← hdet, ← edgeForm_movedFrame hp hT]
  refine edgeForm_congr hp hT fun h hh a b => ?_
  have key : ∀ d, movedFrame 0 (c • ContinuousLinearMap.id ℝ (Screens k)) (gaugeSlope (c • u)) Y d = ((frameVector 0 (gaugeSlope u) Y d).1,
        c • (frameVector 0 (gaugeSlope u) Y d).2) := fun d => by
    by_cases h0 : d.1 = 0
    · simp [movedFrame, frameVector, h0]
    · have hs : screenMap (0 : Fin (k + 1))
          ((c • ContinuousLinearMap.id ℝ (Screens k))
            (Pi.single ⟨d.1, h0⟩ (EuclideanSpace.single d.2 1))) = c • screenVector d := by
        rw [show (c • ContinuousLinearMap.id ℝ (Screens k))
            (Pi.single ⟨d.1, h0⟩ (EuclideanSpace.single d.2 1)) =
            c • (Pi.single ⟨d.1, h0⟩ (EuclideanSpace.single d.2 1) : Screens k) from rfl,
          map_smul, screenMap_single 0 h0]
        rfl
      have hg : gaugeSlope (c • u) (c • screenVector d) = gaugeSlope u (screenVector d) := by
        rw [gaugeSlope_apply, gaugeSlope_apply]
        have h2 : ∀ v, ‖c • u v‖ ^ 2 = c ^ 2 * ‖u v‖ ^ 2 := fun v => by
          simp [norm_smul, abs_of_pos hc, mul_pow]
        simp only [Pi.smul_apply, h2, real_inner_smul_left, real_inner_smul_right, ← Finset.mul_sum]
        field_simp
      rw [movedFrame, dif_neg h0, hs, hg, frameVector, if_neg h0]
  rw [key, key]
  exact hβ h hh _ _

variable [IsManifold (𝓡 3) ∞ M] (hB : IsBoundaryData e B) {t : ℝ} {y₀ : M} (hy : y₀ ≠ e 0)
include hB hy

/-- The data on a screen with distinct points kill its radial vector. -/
theorem killsRadial_dataEdgeForm {V : Type*} {p : V × Fin 3 → V × Fin 3}
    {T : Finset (V × Fin 3)} (hloop : ∀ h, (p h).1 ≠ h.1) {u : V → R3}
    (hu : Function.Injective u) : KillsRadial T (dataEdgeForm B t y₀ p u) u := by
  intro h _ X
  have hd : edgeDifference p h u ≠ 0 := by
    simpa [edgeDifference, sub_eq_zero] using fun e' => hloop h (hu e')
  have h1 : dataEdgeForm B t y₀ p u h (0, u) X = 0 := by
    rw [dataEdgeForm_apply]
    exact hB.radial t y₀ _ hy hd _ _ _
  refine ⟨h1, ?_⟩
  rw [dataEdgeForm_apply] at h1 ⊢
  set β : (ℝ × (R3 × R3)) [⋀^Fin 2]→L[ℝ] ℝ := B (t, y₀, edgeDifference p h u)
  have hs := β.toAlternatingMap.map_swap
    ![((((0 : (ℝ × R3) × (V → R3))).1).1, ((0 : (ℝ × R3) × (V → R3))).1.2, edgeDifference p h u),
      (X.1.1, X.1.2, edgeDifference p h X.2)] (i := 0) (j := 1) (by simp)
  refine Eq.trans ?_ (hs.trans (neg_eq_zero.2 h1))
  exact congrArg β (funext fun i => by fin_cases i <;> rfl)

variable (hp : Function.Involutive p) (hT : ∀ h, h ∈ T ↔ p h ∉ T)
include hp hT

/-- **The value follows the dilations of the screen like a form of top degree.** -/
theorem screenDensity_smul (hloop : ∀ h, (p h).1 ≠ h.1) {u : Fin (k + 1) → R3}
    (hu : Function.Injective u) {c : ℝ} (hc : 0 < c) (A : Fin 3 → R3) :
    c ^ (3 * k) * screenDensity hp hT B t y₀ A (c • u) = screenDensity hp hT B t y₀ A u := by
  refine screenValue_smul hp hT hc (fun h _ X Z => ?_) u _
  have hd : edgeDifference p h u ≠ 0 := by
    simpa [edgeDifference, sub_eq_zero] using fun e' => hloop h (hu e')
  rw [dataEdgeForm_apply, dataEdgeForm_apply]
  rw [show edgeDifference p h (c • u) = c • edgeDifference p h u from map_smul _ c u]
  simp only [map_smul]
  exact hB.scale t y₀ _ c hy hd hc _ _ _ _ _ _

omit hB hy hp hT

namespace BlockMap

variable {ι : Type*} {cl : Option (Fin (k + 1)) → ι} (f : BlockMap cl)
  (hfull : ∀ u, f.first (some u) = some 0)
include hfull

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] in
theorem offset_full (q : Fin (k + 1) → R3) (v : Fin (k + 1)) :
    f.offset (some v) q = screenOf 0 (fun u => q u.1) v := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp [offset, hfull]
  · have : f.first (some v) ≠ some v := by simp [hfull v, Ne.symm hv]
    simp [offset, this, position_apply, screenOf, hv]

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] in
theorem movedPart_full (q : Fin (k + 1) → R3) :
    f.movedPart q = screenOf 0 fun u => q u.1 := by
  funext v
  rcases eq_or_ne v 0 with rfl | hv
  · simp [movedPart, dilation, hfull]
  · simp [movedPart, dilation, hfull, Ne.symm hv, screenOf, hv]

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] in
theorem injective_screen_of_mem [DecidableEq ι] {U : Set (Fin (k + 1) → R3)}
    {q : Fin (k + 1) → R3} (hq : q ∈ f.genericSet U) :
    Function.Injective (screenOf (0 : Fin (k + 1)) fun u => q u.1) := by
  intro v w e'
  by_contra hne
  refine f.offsetVector_ne_zero hq (a := some v) (b := some w) (by simpa using hne)
    ((hfull v).trans (hfull w).symm) ?_
  simp [offsetVector, f.offset_full hfull, e']

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] in
/-- **The flux of forms on framed screens.**  Where the forms of a full face are forms on the
screen in the framing `L`, after the map `A` of the places and a shear `S` from the parameter and
the place to screens, the flux is its radial part times the value on the screen. -/
theorem fluxDensity_eq_screenValue [DecidableEq ι] {U : Set (Fin (k + 1) → R3)}
    {p : Fin (k + 1) × Fin 3 → Fin (k + 1) × Fin 3}
    {T : Finset (Fin (k + 1) × Fin 3)} (hp : Function.Involutive p) (hT : ∀ h, h ∈ T ↔ p h ∉ T)
    (hloop : ∀ h, (p h).1 ≠ h.1) (t : ℝ) {q : Fin (k + 1) → R3} (hq : q ∈ f.genericSet U)
    {L : R3 →ₗ[ℝ] R3} (hLinj : Function.Injective L) (A : R3 →ₗ[ℝ] R3)
    (S : ℝ × R3 →ₗ[ℝ] Fin (k + 1) → R3) (hS : ∀ X, S X 0 = 0)
    {γ : Fin (k + 1) × Fin 3 → ℝ × (Fin (k + 1) → R3) →
      (ℝ × (Fin (k + 1) → R3)) →L[ℝ] (ℝ × (Fin (k + 1) → R3)) →L[ℝ] ℝ}
    {β : Fin (k + 1) × Fin 3 → (ℝ × R3) × (Fin (k + 1) → R3) →ₗ[ℝ]
      (ℝ × R3) × (Fin (k + 1) → R3) →ₗ[ℝ] ℝ}
    (hrad : KillsRadial T β (framedScreen L fun u => q u.1))
    (hform : ∀ h ∈ T, ∀ X Z, formsAt γ (t, q) h X Z = β h
      ((X.1, A (X.2 0)), fun v => L (screenOf 0 (fun w => X.2 w.1) v) + S (X.1, A (X.2 0)) v)
      ((Z.1, A (Z.2 0)), fun v => L (screenOf 0 (fun w => Z.2 w.1) v) + S (Z.1, A (Z.2 0)) v))
    (ℓ : (Fin (k + 1) → R3) →L[ℝ] ℝ) :
    fluxDensity hp hT γ (t, q) ℓ =
      ℓ (f.movedPart q) * (LinearMap.det L ^ k * screenValue 0 hp hT β
        (gaugeSlope (framedScreen L fun u => q u.1))
        (rateDirections fun i => A (EuclideanSpace.single i 1))) := by
  classical
  set y : Screens k := fun u => q u.1
  set u := framedScreen L y with hu
  let Φ : (Fin (k + 1) → R3) →ₗ[ℝ] Fin (k + 1) → R3 :=
    LinearMap.pi fun v => L.comp (f.offset (some v)).toLinearMap
  have hΦ : ∀ x v, Φ x v = L (screenOf 0 (fun w => x w.1) v) := fun x v => by
    simp [Φ, f.offset_full hfull]
  let G : ℝ × (Fin (k + 1) → R3) →ₗ[ℝ] (ℝ × R3) × (Fin (k + 1) → R3) :=
    let π : ℝ × (Fin (k + 1) → R3) →ₗ[ℝ] ℝ × R3 :=
      (LinearMap.fst ℝ ℝ (Fin (k + 1) → R3)).prod
        ((A.comp (LinearMap.proj 0)).comp (LinearMap.snd ℝ ℝ (Fin (k + 1) → R3)))
    π.prod (Φ.comp (LinearMap.snd ℝ ℝ (Fin (k + 1) → R3)) + S.comp π)
  have hG : ∀ X, G X = ((X.1, A (X.2 0)), Φ X.2 + S (X.1, A (X.2 0))) := fun X => rfl
  have hform' : ∀ h ∈ T, ∀ X Z, formsAt γ (t, q) h X Z = β h (G X) (G Z) := fun h hh X Z => by
    have e : ∀ X : ℝ × (Fin (k + 1) → R3), G X = ((X.1, A (X.2 0)),
        fun v => L (screenOf 0 (fun w => X.2 w.1) v) + S (X.1, A (X.2 0)) v) := fun X => by
      rw [hG]
      exact Prod.ext rfl (funext fun v => by simp [hΦ])
    rw [hform h hh, e, e]
  have hinj : Function.Injective u := fun v w e' =>
    f.injective_screen_of_mem hfull hq (hLinj (by rwa [hu, framedScreen_eq, framedScreen_eq] at e'))
  have hk0 : k ≠ 0 := by
    rintro rfl
    exact hloop (0, 0) (Fin.ext (by omega))
  have hu0 : u ≠ 0 := fun h => by
    have : _root_.Nontrivial (Fin (k + 1)) := Fin.nontrivial_iff_two_le.2 (by omega)
    obtain ⟨v, w, hvw⟩ := exists_pair_ne (Fin (k + 1))
    exact hvw (hinj (by simp [h]))
  have hua : u 0 = 0 := by simp [hu, framedScreen]
  have hmove0 : Φ (f.movedPart q) = u := funext fun v => by
    rw [hΦ, f.movedPart_full hfull, hu, framedScreen_eq]
    congr 1
    by_cases hv : v = 0 <;> simp [screenOf, hv, y]
  have hGm : G ((0 : ℝ), f.movedPart q) = (0, u) := by
    have h0 : f.movedPart q 0 = 0 := by simp [f.movedPart_full hfull]
    rw [hG]
    dsimp only
    rw [hmove0, h0, map_zero, show ((0 : ℝ), (0 : R3)) = 0 from rfl, map_zero, add_zero]
  have hkill : ∀ h ∈ T, ∀ X, formsAt γ (t, q) h ((0 : ℝ), f.movedPart q) X = 0 ∧
      formsAt γ (t, q) h X ((0 : ℝ), f.movedPart q) = 0 := by
    intro h hh X
    rw [hform' h hh, hform' h hh, hGm]
    exact hrad h hh (G X)
  let φ : (Fin (k + 1) → R3) →ₗ[ℝ] ℝ := (gaugeSlope u).comp Φ
  have hφ : φ (f.movedPart q) = 1 := by
    show gaugeSlope u (Φ (f.movedPart q)) = 1
    rw [hmove0, gaugeSlope_apply]
    simp only [real_inner_self_eq_norm_sq]
    refine inv_mul_cancel₀ (ne_of_gt ?_)
    obtain ⟨v, hv⟩ := Function.ne_iff.1 hu0
    exact Finset.sum_pos' (fun w _ => sq_nonneg _)
      ⟨v, Finset.mem_univ v, by have : u v ≠ 0 := hv; positivity⟩
  rw [fluxDensity, fluxForm_eq_smul_of_killed hp hT _ (slotBasis (k + 1))
    (ℓ : (Fin (k + 1) → R3) →ₗ[ℝ] ℝ) φ hφ (fun h hh X => (hkill h hh X).1)
    (fun h hh X => (hkill h hh X).2), AlternatingMap.smul_apply, smul_eq_mul]
  refine congrArg (_ * ·) ?_
  -- the vectors without a component along the parameter give zero
  have hzero : edgeForm hp hT (formsAt γ (t, q))
      (fun c => ((0 : ℝ), screenVector c)) = 0 := by
    obtain ⟨d₀, hd₀⟩ : ∃ d, (slotBasis (k + 1)).repr (f.movedPart q) d ≠ 0 := by
      by_contra! hz'
      have : f.movedPart q = 0 := (slotBasis (k + 1)).repr.injective
        (Finsupp.ext fun d => by simp [hz' d])
      rw [this, map_zero] at hφ
      exact zero_ne_one hφ
    have hsum : ∑ d, (slotBasis (k + 1)).repr (f.movedPart q) d • ((0 : ℝ), screenVector d) =
        ((0 : ℝ), f.movedPart q) := by
      refine Prod.ext (by simp [Prod.fst_sum]) ?_
      simp only [Prod.snd_sum, Prod.smul_snd]
      rw [← coe_slotBasis]
      exact (slotBasis (k + 1)).sum_repr _
    refine edgeForm_eq_zero_of_comb hp hT _ _ _ hd₀ ?_ ?_ <;> intro h hh X <;> rw [hsum]
    exacts [(hkill h hh X).1, (hkill h hh X).2]
  show edgeForm hp hT _ (fun c => (φ (screenVector c), screenVector c)) -
    edgeForm hp hT _ (fun c => ((0 : ℝ), screenVector c)) = _
  rw [hzero, sub_zero]
  -- the shear to screens
  let g : (ℝ × R3) × (Fin (k + 1) → R3) →ₗ[ℝ] (ℝ × R3) × (Fin (k + 1) → R3) :=
    LinearMap.prod (LinearMap.fst ℝ (ℝ × R3) (Fin (k + 1) → R3))
      (LinearMap.snd ℝ (ℝ × R3) (Fin (k + 1) → R3) +
        S.comp (LinearMap.fst ℝ (ℝ × R3) (Fin (k + 1) → R3)))
  set Y := rateDirections fun i => A (EuclideanSpace.single i 1)
  have hmove : ∀ d, G (φ (screenVector d), screenVector d) =
      g (movedFrame 0 (screenFraming L) (gaugeSlope u) Y d) := by
    rintro ⟨v, i⟩
    have hΦd : ∀ w, Φ (screenVector (v, i)) w =
        if v = 0 then 0 else if w = v then L (EuclideanSpace.single i 1) else 0 := fun w => by
      rw [hΦ]
      rcases eq_or_ne w 0 with rfl | hw
      · by_cases hv : v = 0
        · simp [screenOf, hv]
        · simp [screenOf, hv, Ne.symm hv]
      · by_cases hwv : w = v
        · subst hwv
          simp [screenOf, screenVector, hw]
        · by_cases hv : v = 0 <;> simp [screenOf, screenVector, hw, hwv, hv]
    by_cases hv : v = 0
    · subst hv
      have hz1 : Φ (screenVector ((0 : Fin (k + 1)), i)) = 0 := funext fun w => by simp [hΦd]
      have hφ0 : φ (screenVector ((0 : Fin (k + 1)), i)) = 0 :=
        (congrArg (gaugeSlope u) hz1).trans (map_zero _)
      have hs0 : screenVector ((0 : Fin (k + 1)), i) 0 = EuclideanSpace.single i (1 : ℝ) := by
        simp [screenVector]
      rw [hG, hφ0]
      dsimp only
      rw [hz1, hs0]
      simp [movedFrame, g, Y, rateDirections]
    · have hscr : screenMap (0 : Fin (k + 1)) (screenFraming L
          (Pi.single ⟨v, hv⟩ (EuclideanSpace.single i 1))) = Φ (screenVector (v, i)) := by
        funext w
        rw [screenMap_apply, hΦd, if_neg hv]
        rcases eq_or_ne w 0 with rfl | hw
        · simp [screenOf, Ne.symm hv]
        · by_cases hwv : w = v
          · subst hwv
            simp [screenOf, hw, screenFraming_apply]
          · simp [screenOf, hw, screenFraming_apply, hwv, Subtype.ext_iff]
      simp [hG, φ, movedFrame, hv, g, Y, rateDirections, hscr, screenVector, Ne.symm hv,
        -screenMap_apply]
  calc edgeForm hp hT (formsAt γ (t, q))
        (fun d => (φ (screenVector d), screenVector d))
      = edgeForm hp hT (fun h => (β h).compl₁₂ g g)
          (movedFrame 0 (screenFraming L) (gaugeSlope u) Y) :=
        edgeForm_congr hp hT fun h hh a b => by
          rw [hform' h hh, hmove, hmove]
          rfl
    _ = _ := by
        rw [edgeForm_movedFrame, det_screenFraming,
          screenValue_shift hp hT hrad hua hu0 S hS]

variable [DecidableEq ι] [T2Space M] {o : Manifold.Orientation (𝓡 3) M} {r ε : ℝ}
  {z : Fin (k + 1) → M} {U : Set (Fin (k + 1) → E3)}
  {Ω : (q : ℝ × (M × M)) → TangentSpace familyModel q [⋀^Fin 2]→L[ℝ] ℝ}
  (hΩ : IsFamily o e r τ B Ω) (hε : IsRadius e r z ε)
  (hcl : ∀ a b, cl a = cl b ↔ place e z a = place e z b)
  (hU : ∀ x ∈ U, ∀ v, x v ∈ Metric.closedBall (placeCentre e (z v)) ε)
include hΩ hε hcl hU

omit [T2Space M] in
/-- At generic offsets of the full face the place is smooth, not at infinity and framed. -/
theorem place_full {q : Fin (k + 1) → R3} (hq : q ∈ f.genericSet U) :
    (∀ v, z v = z 0) ∧ placeMap e (z 0) (q 0) ≠ e 0 ∧
      (∀ᶠ w in 𝓝 (q 0), ContMDiffAt 𝓘(ℝ, E3) (𝓡 3) ∞ (placeMap e (z 0)) w) ∧
      Function.Injective (placeFraming e τ (z 0) (q 0)) ∧
      Function.Injective (placeVelocity e (z 0) (q 0)) := by
  obtain ⟨he, -, hr, -⟩ := hΩ.frame
  have hc : position (f.first (some (0 : Fin (k + 1)))) q = q 0 := by simp [hfull, position_apply]
  have hmem := f.position_first_mem_ball hε hU hq (some 0)
  rw [hc] at hmem
  have hinj : Function.Injective (placeVelocity e (z 0) (q 0)) :=
    (injective_iff_map_eq_zero _).2 fun w hw => by_contra fun hne =>
      mfderiv_placeMap_ne_zero he hr hε 0 hmem hne hw
  refine ⟨fun v => f.place_eq_of_first_eq hcl ((hfull v).trans (hfull 0).symm), ?_,
    eventually_contMDiffAt_placeMap he hr hε (a := some 0) hmem,
    fun v w h => hinj ((τ _).symm.injective h), hinj⟩
  have h := f.scaledPoint_zero_ne_infinity hε hU hq he hr hcl (v := 0) (by simp [hfull])
  rwa [f.scaledPoint_zero, hc] at h

/-- **The flux on the full face.** -/
theorem fluxDensity_full {p : Fin (k + 1) × Fin 3 → Fin (k + 1) × Fin 3}
    {T : Finset (Fin (k + 1) × Fin 3)} (hp : Function.Involutive p) (hT : ∀ h, h ∈ T ↔ p h ∉ T)
    (hloop : ∀ h, (p h).1 ≠ h.1) (t : ℝ) {q : Fin (k + 1) → R3} (hq : q ∈ f.genericSet U)
    (ℓ : (Fin (k + 1) → R3) →L[ℝ] ℝ) :
    fluxDensity hp hT (pairForms p (f.faceForms e z τ B Ω)) (t, q) ℓ =
      ℓ (f.movedPart q) * (LinearMap.det (placeFraming e τ (z 0) (q 0)) ^ k *
        screenDensity hp hT B t (placeMap e (z 0) (q 0))
          (fun i => placeVelocity e (z 0) (q 0) (EuclideanSpace.single i 1))
          (framedScreen (placeFraming e τ (z 0) (q 0)) fun u => q u.1)) := by
  classical
  obtain ⟨hz, hyne, hsm, hLinj, hAinj⟩ := f.place_full hfull hΩ hε hcl hU hq
  set P := placeMap e (z 0) with hP
  set c := q 0
  set L := placeFraming e τ (z 0) c with hL
  set A := placeVelocity e (z 0) c with hA
  set y : Screens k := fun u => q u.1
  set u := framedScreen L y with hu
  set off : Fin (k + 1) → R3 := screenOf 0 y with hoff
  let Φ : (Fin (k + 1) → R3) →ₗ[ℝ] Fin (k + 1) → R3 :=
    LinearMap.pi fun v => L.comp (f.offset (some v)).toLinearMap
  have hΦ : ∀ x v, Φ x v = L (screenOf 0 (fun w => x w.1) v) := fun x v => by
    simp [Φ, f.offset_full hfull]
  have hΦq : Φ q = u := funext fun v => by rw [hΦ, hu, framedScreen_eq]
  have hN := fun δ => differentiableAt_placeFraming hΩ.frame hsm hyne (δ := δ)
  -- the variation of the framed offsets with the place
  let D : E3 → E3 →L[ℝ] E3 := fun δ => fderiv ℝ (fun w => placeFraming e τ (z 0) w δ) c
  have hNd : ∀ δ, DifferentiableAt ℝ (fun w => placeFraming e τ (z 0) w δ) c := fun δ =>
    ((hN δ).comp (f := fun w : E3 => (w, δ)) c
      (differentiableAt_id.prodMk (differentiableAt_const δ)) :)
  have hDsub : ∀ δ δ', D (δ - δ') = D δ - D δ' := fun δ δ' => by
    simp only [D, map_sub]
    exact fderiv_fun_sub (hNd δ) (hNd δ')
  have hD0 : D 0 = 0 := by simpa using hDsub 0 0
  have hder : ∀ δ a d, fderiv ℝ (fun w : E3 × E3 => placeFraming e τ (z 0) w.1 w.2) (c, δ) (a, d) =
      D δ a + L d := by
    intro δ a d
    have h1 := ((hN δ).hasFDerivAt.comp (f := fun w : E3 => (w, δ)) c
      ((hasFDerivAt_id c).prodMk (hasFDerivAt_const δ c))).fderiv
    have h2 : _ = L.toContinuousLinearMap := ((hN δ).hasFDerivAt.comp (f := fun w : E3 => (c, w)) δ
      ((hasFDerivAt_const c δ).prodMk (hasFDerivAt_id δ))).unique
        L.toContinuousLinearMap.hasFDerivAt
    rw [show ((a, d) : E3 × E3) = (a, 0) + (0, d) by simp, map_add]
    refine congrArg₂ (· + ·) ?_ ?_
    · simpa [D, Function.comp_def] using (DFunLike.congr_fun h1 a).symm
    · simpa using DFunLike.congr_fun h2 d
  -- the forms are the data pulled back
  let Ainv : E3 ≃ₗ[ℝ] E3 := LinearEquiv.ofInjectiveEndo A.toLinearMap hAinj
  let S : ℝ × R3 →ₗ[ℝ] Fin (k + 1) → R3 :=
    (LinearMap.pi fun v => (D (off v)).toLinearMap.comp Ainv.symm.toLinearMap).comp
      (LinearMap.snd ℝ ℝ R3)
  have hS : ∀ X, S X 0 = 0 := fun X => by simp [S, hoff, hD0]
  let G : ℝ × (Fin (k + 1) → R3) → (ℝ × R3) × (Fin (k + 1) → R3) := fun X =>
    ((X.1, A (X.2 0)), fun v => Φ X.2 v + D (off v) (X.2 0))
  have hG : ∀ X, G X = ((X.1, A (X.2 0)), fun v => Φ X.2 v + D (off v) (X.2 0)) := fun X => rfl
  let Dh := dataEdgeForm B t (P c) p u
  have hform : ∀ h ∈ T, ∀ X Z, formsAt (pairForms p (f.faceForms e z τ B Ω)) (t, q) h X Z =
      Dh h (G X) (G Z) := by
    intro h _ X Z
    obtain ⟨a, ha⟩ : ∃ a, h.1 = a := ⟨_, rfl⟩
    obtain ⟨b, hb⟩ : ∃ b, (p h).1 = b := ⟨_, rfl⟩
    have hne : ¬(f.first (some a) = none ∨ f.first (some b) = none) := by simp [hfull]
    have hblock : f.faceTwoForm e z τ B Ω a b (t, q) = f.blockTwoForm e z τ B a b (t, q) := by
      rw [faceTwoForm, if_neg hne, if_pos ((hfull a).trans (hfull b).symm)]
    simp only [formsAt_apply, pairForms, faceForms, ha, hb]
    rw [twoFormBilin_apply, hblock]
    simp only [blockTwoForm, Dh, dataEdgeForm_apply]
    set δ := f.offsetVector (some b, some a) with hδ
    have hδe : ∀ x, L (δ x) = edgeDifference p h (Φ x) := fun x => by
      simp [δ, offsetVector, edgeDifference, Φ, ha, hb]
    have hbp : f.blockPoint e z τ a b = fun w : ℝ × (Fin (k + 1) → E3) =>
        (w.1, P (w.2 0), placeFraming e τ (z 0) (w.2 0) (δ w.2)) := by
      funext w
      rw [blockPoint, hfull a, hz a]
      rfl
    have h0 : HasMFDerivAt 𝓘(ℝ, ℝ × (Fin (k + 1) → E3)) 𝓘(ℝ, E3)
        (fun w : ℝ × (Fin (k + 1) → E3) => w.2 0) (t, q)
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => E3) (0 : Fin (k + 1))).comp
          (ContinuousLinearMap.snd ℝ ℝ (Fin (k + 1) → E3))) :=
      (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => E3) (0 : Fin (k + 1))).comp
        (ContinuousLinearMap.snd ℝ ℝ (Fin (k + 1) → E3))).hasFDerivAt).hasMFDerivAt
    have h2 := (hsm.self_of_nhds.mdifferentiableAt (by simp)).hasMFDerivAt.comp (t, q) h0
    have h3 := (((hN (δ q)).hasFDerivAt.comp (f := fun w : ℝ × (Fin (k + 1) → E3) =>
        (w.2 0, δ w.2)) (t, q)
      (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => E3) (0 : Fin (k + 1))).comp
          (ContinuousLinearMap.snd ℝ ℝ (Fin (k + 1) → E3))).prod
        (δ.comp (ContinuousLinearMap.snd ℝ ℝ (Fin (k + 1) → E3)))).hasFDerivAt)).hasMFDerivAt
    have h1 : HasMFDerivAt 𝓘(ℝ, ℝ × (Fin (k + 1) → E3)) 𝓘(ℝ, ℝ)
        (fun w : ℝ × (Fin (k + 1) → E3) => w.1) (t, q)
        (ContinuousLinearMap.fst ℝ ℝ (Fin (k + 1) → E3)) :=
      (hasFDerivAt_fst (𝕜 := ℝ) (p := (t, q))).hasMFDerivAt
    have hall := (h1.prodMk (h2.prodMk h3)).mfderiv
    have hdir : placeFraming e τ (z 0) c (δ q) = edgeDifference p h u := by
      rw [← hΦq]; exact hδe q
    have hvec : ∀ W : ℝ × (Fin (k + 1) → E3),
        fderiv ℝ (fun w : E3 × E3 => placeFraming e τ (z 0) w.1 w.2) (c, δ q) (W.2 0, δ W.2) =
          edgeDifference p h (G W).2 := fun W => by
      have hq' : δ q = off b - off a := by simp [δ, offsetVector, f.offset_full hfull, off, y]
      rw [hder, hδe, hq', hDsub, hG]
      simp [edgeDifference, ha, hb]
      abel
    unfold Manifold.pullback
    rw [hbp]
    show (B (t, P c, placeFraming e τ (z 0) c (δ q))).compContinuousLinearMap
      (mfderiv 𝓘(ℝ, ℝ × (Fin (k + 1) → E3)) familyModel _ (t, q)) ![X, Z] = _
    erw [hall, hdir]
    refine congrArg (B (t, P c, edgeDifference p h u)) (funext fun i => ?_)
    fin_cases i
    · exact Prod.ext rfl (Prod.ext rfl (hvec X))
    · exact Prod.ext rfl (Prod.ext rfl (hvec Z))
  have hinj : Function.Injective u := fun v w e' =>
    f.injective_screen_of_mem hfull hq (hLinj (by rwa [hu, framedScreen_eq, framedScreen_eq] at e'))
  have hrad := killsRadial_dataEdgeForm (T := T) hΩ.data (t := t) hyne hloop hinj
  refine f.fluxDensity_eq_screenValue hfull hp hT hloop t hq hLinj A.toLinearMap S hS hrad
    (fun h hh X Z => (hform h hh X Z).trans ?_) ℓ
  have e : ∀ X : ℝ × (Fin (k + 1) → R3), G X = ((X.1, A (X.2 0)),
      fun v => L (screenOf 0 (fun w => X.2 w.1) v) + S (X.1, A (X.2 0)) v) := fun X => by
    refine Prod.ext rfl (funext fun v => ?_)
    show Φ X.2 v + D (off v) (X.2 0) = _
    rw [hΦ]
    exact congrArg (_ + ·) (congrArg (D (off v)) (Ainv.symm_apply_apply (X.2 0)).symm)
  rw [e, e]
  rfl

end BlockMap

end Manifold3.KKT

end
