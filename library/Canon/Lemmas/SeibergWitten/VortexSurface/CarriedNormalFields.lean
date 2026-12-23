/-
Normal fields of functions on a strip, in the frames to which an isometry carries them.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.CarriedRetractions
import Canon.Lemmas.SeibergWitten.VortexSurface.Conormal
import Canon.Lemmas.SeibergWitten.VortexSurface.DiscLipschitz
import Canon.Lemmas.SeibergWitten.VortexSurface.FieldError
import Canon.Lemmas.SeibergWitten.VortexSurface.NormalField
import Canon.Lemmas.SeibergWitten.VortexSurface.SecondOrder

/-!
# Carried normal fields

An isometry carries a holomorphic curve from one frame of a three-manifold to another one. It turns
the spinors, and normal fields that are constant on normal discs are not constant after the turn. If
the turn is parallel along normal vectors, this does not change the first derivatives on the curve.
So the linearised equation of the curve is carried, too, and functions on a strip that give normal
fields in one frame do so in the other frame.

## Main results

* `SeibergWitten.VortexSurface.FrameTurn.Carries.curveOperator_normalField`: the linearised equation
  on carried normal fields.
* `SeibergWitten.VortexSurface.FrameTurn.Carries.exists_field`: normal fields of functions.
* `SeibergWitten.VortexSurface.FrameTurn.Carries.exists_conormal`: conormal fields of functions.
-/

open Manifold MonopoleFloer FurtherProofs.MonopoleKnot Set SeibergWitten.DiscSurface
open SeibergWitten.LargeField Topology
open scoped ContDiff Matrix Quaternion RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.VortexSurface.FrameTurn

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e e' : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} {g : ℕ}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y}
  {he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e' univ}
  {u' : (y : Y) → TangentSpace (𝓡 3) y} {σ P B η : ℝ → Y → ℍ[ℝ]} {T : FrameTurn Y} {t : ℝ} {y : Y}

omit [IsManifold (𝓡 3) ∞ Y] in
/-- Functions that vanish where a function with compact support in the other frame does. -/
theorem isTestField_of_eq_zero (T : FrameTurn Y) {Ω : Set (ℝ × Y)} {f f' : ℝ → Y → ℍ[ℝ]}
    (hf : IsTestField {p | (p.1, T.map.symm p.2) ∈ Ω} f)
    (hf' : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => f' p.1 p.2)
    (h : ∀ t y, f t (T.map y) = 0 → f' t y = 0) : IsTestField Ω f' := by
  let Φ : ℝ × Y ≃ₜ ℝ × Y := (Homeomorph.refl ℝ).prodCongr T.map.toHomeomorph
  have h1 : tsupport (fun p : ℝ × Y => f' p.1 p.2) ⊆ Φ ⁻¹' tsupport fun p : ℝ × Y => f p.1 p.2 :=
    closure_minimal (fun p hp => subset_tsupport _ fun h0 => hp (h p.1 p.2 h0))
      ((isClosed_tsupport _).preimage Φ.continuous)
  refine ⟨hf', ((Φ.isCompact_preimage).2 hf.2.1).of_isClosed_subset (isClosed_tsupport _) h1,
    fun p hp => ?_⟩
  have h2 := hf.2.2 (h1 hp)
  change (p.1, T.map.symm (T.map p.2)) ∈ Ω at h2
  rwa [T.map.symm_apply_apply] at h2

namespace Carries

variable (hT : T.Carries he u he' u')

include hT

/-- The zeros of a spinor in both frames. -/
theorem spinor_eq_zero_iff : T.spinor σ t y = 0 ↔ σ t (T.map y) = 0 := by
  rw [← norm_eq_zero, spinor, hT.norm_turn, norm_eq_zero]

/-- Turned spinors are in the line bundle. -/
theorem imQ_mul_turn {a : Fin 3 → ℝ} {w : ℍ[ℝ]}
    (h : imQ a * w = w * imQ (direction he u (T.map y))) :
    imQ (T.matrix y *ᵥ a) * T.turn y w = T.turn y w * imQ (direction he' u' y) := by
  rw [← rotQ_imQ, ← hT.turn_mul, h, hT.turn_mul_direction]

variable {X : WideCurve Y g}

/-- Functions on normal discs in both frames. -/
theorem spread_spinor (η : ℝ → Y → ℍ[ℝ]) (t : ℝ) (y : Y) :
    spread (T.curve X).σ (T.curve X).d (T.curve X).foot (T.spinor η) t y =
      T.turn ((T.curve X).foot (t, y)).2 (spread X.σ X.d X.foot η t (T.map y)) := by
  have h1 : tubeCutoff (T.spinor X.σ) X.d t y = tubeCutoff X.σ X.d t (T.map y) := by
    rw [tubeCutoff, tubeCutoff, spinor, hT.norm_turn]
  change tubeCutoff (T.spinor X.σ) X.d t y • T.turn (T.map.symm (X.foot (t, T.map y)).2)
    (η (X.foot (t, T.map y)).1 (T.map (T.map.symm (X.foot (t, T.map y)).2))) = _
  rw [h1, ← map_smul, T.map.apply_symm_apply]
  rfl

/-- Smooth spinors are smooth in both frames. -/
theorem contMDiff_spinor
    (hη : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => η p.1 p.2) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => T.spinor η p.1 p.2 :=
  (hT.contMDiff_turn.comp contMDiff_snd).clm_apply
    (hη.comp (contMDiff_fst.prodMk (T.map.contMDiff.comp contMDiff_snd)))

/-- Spinors with compact support in both frames. -/
theorem isTestField_spinor (hη : IsTestField univ η) : IsTestField univ (T.spinor η) :=
  T.isTestField_of_eq_zero hη (hT.contMDiff_spinor hη.1) fun t y h0 => by rw [spinor, h0, map_zero]

variable [CompactSpace Y]

/-- The normal vectors of a curve in both frames. -/
theorem normalVector_spinor
    (hσ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => σ p.1 p.2)
    (h0 : σ t (T.map y) = 0) (w : ℍ[ℝ]) : normalVector e' (T.spinor σ) t y (T.turn y w) =
      rotQ (T.matrix y) (normalVector e σ t (T.map y) w) := by
  obtain ⟨D, -, hD⟩ := hT.exists_norm_normalVector_sub_le
  simpa [h0, sub_eq_zero] using hD hσ t y w

/-- The linearised equation on a carried section. -/
theorem curveOperator_spinor
    (hσ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => σ p.1 p.2)
    (h0 : σ t (T.map y) = 0)
    (hη : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => η p.1 p.2) :
    curveOperator he' u' (T.form P) (T.spinor B) (T.spinor σ) (T.spinor η) t y =
      T.turn y (curveOperator he u P B σ η t (T.map y)) := by
  have h1 : star (normalVector e' (T.spinor σ) t y (T.spinor η t y)) * T.spinor B t y =
      T.turn y (star (normalVector e σ t (T.map y) (η t (T.map y))) * B t (T.map y)) := by
    rw [hT.turn_mul, rotQ_star]
    exact congrArg (fun x => star x * T.spinor B t y) (hT.normalVector_spinor hσ h0 _)
  rw [curveOperator, hT.pathDirac_eq hη, h1, curveOperator, map_sub]

variable {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}
  (hX : IsCurveSetting he u X.v X.Ω X.σ X.P X.B X.d X.foot R)
  (ht : IsTransverseSection he' u' (T.curve X).v (T.curve X).σ)
  (hp : T.IsParallel he u e' X.v X.Ω X.σ)
  (hS : IsCurveSetting he' u' (T.curve X).v (T.curve X).Ω (T.curve X).σ (T.curve X).P (T.curve X).B
    (T.curve X).d (T.curve X).foot (T.curve X).R)

include hX ht hp hS

/-- **The normal fields** have the same first derivatives on the curve. -/
theorem pathDeriv_normalField_sub_eq_zero
    (hη : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞
      fun p : ℝ × Y => spread X.σ X.d X.foot η p.1 p.2)
    (hηv : ∀ t y, imQ (X.v t y) * η t y = η t y * imQ (direction he u y))
    (h0 : X.σ t (T.map y) = 0) (hy : (t, T.map y) ∈ X.Ω) (h : ℍ[ℝ]) :
    pathDeriv e' (fun s z => normalField he' u' (T.curve X).v (T.curve X).σ (T.curve X).d
      (T.curve X).foot (T.spinor η) s z - T.spinor (normalField he u X.v X.σ X.d X.foot η) s z)
        t y h = 0 := by
  have hn' : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he' u') :=
    contMDiff_direction he' u' hS.contMDiff_field hS.field_ne_zero
  have hσ' : Continuous fun p : ℝ × Y => (T.curve X).σ p.1 p.2 :=
    hS.isNormalSection.contMDiff.continuous
  have h0' : (T.curve X).σ t y = 0 := hT.spinor_eq_zero_iff.2 h0
  have hd : ‖(T.curve X).σ t y‖ < (T.curve X).d := by
    rw [h0', norm_zero]
    exact hS.isRetraction.pos
  -- the difference as a product
  set A : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ] := fun s z => alphaMap ((T.curve X).v s z) (direction he' u' z)
  set G : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ] := fun s z => T.turn ((T.curve X).foot (s, z)).2 - T.turn z
  set S : ℝ → Y → ℍ[ℝ] := fun s z => spread X.σ X.d X.foot η s (T.map z)
  have h1 (s : ℝ) (z : Y) : normalField he' u' (T.curve X).v (T.curve X).σ (T.curve X).d
      (T.curve X).foot (T.spinor η) s z - T.spinor (normalField he u X.v X.σ X.d X.foot η) s z =
        A s z (G s z (S s z)) := by
    rw [normalField, hT.spread_spinor, spinor, normalField, ← hT.alphaPart_turn]
    change alphaMap _ _ _ - alphaMap _ _ _ = _
    exact (map_sub (alphaMap _ _) _ _).symm
  simp only [h1]
  have hA : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ] →L[ℝ] ℍ[ℝ]) ∞ fun p : ℝ × Y => A p.1 p.2 :=
    contMDiff_alphaMap hn' hS.contMDiff
  have hM : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ] →L[ℝ] ℍ[ℝ]) ∞ fun p : ℝ × Y => T.turn p.2 :=
    hT.contMDiff_turn.comp contMDiff_snd
  have hU : IsOpen {p : ℝ × Y | ‖(T.curve X).σ p.1 p.2‖ < (T.curve X).d} :=
    isOpen_lt hσ'.norm continuous_const
  have hfoot := hS.isRetraction.contMDiffOn.contMDiffAt (x := (t, y)) (hU.mem_nhds hd)
  have hM' : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ] →L[ℝ] ℍ[ℝ])
      (fun p : ℝ × Y => T.turn ((T.curve X).foot p).2) (t, y) :=
    ((hM _).comp (t, y) hfoot).mdifferentiableAt (by simp)
  have hG : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ] →L[ℝ] ℍ[ℝ])
      (fun p : ℝ × Y => G p.1 p.2) (t, y) := hM'.sub (hM.mdifferentiableAt (by simp))
  have hS' : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) (fun p : ℝ × Y => S p.1 p.2)
      (t, y) := (hη.comp (contMDiff_fst.prodMk
        (T.map.contMDiff.comp contMDiff_snd))).mdifferentiableAt (by simp)
  have hG0 (s : ℝ) (z : Y) (h : (T.curve X).σ s z = 0) : G s z = 0 := by
    simp only [G, hS.isRetraction.eq_self (s, z) h, sub_self]
  refine ht.pathDeriv_eq_zero hn' ⟨hS.contMDiff, hS.exists_norm_pathDerivs_le⟩ hS.isRetraction
    ((hA.mdifferentiableAt (by simp)).clm_apply (hG.clm_apply hS')) h0'
    (.of_forall fun q hq => by rw [hG0 _ _ hq, zero_apply, map_zero]) (fun w' hw' => ?_) h
  obtain ⟨w, rfl, hw⟩ := hT.exists_turn_eq hw'
  obtain ⟨ξ, hξ⟩ : ∃ ξ, ξ = normalVector e' (T.curve X).σ t y (T.turn y w) := ⟨_, rfl⟩
  have h2 : pathDeriv e' G t y ξ = -pathDeriv e' (fun _ => T.turn) t y ξ := by
    refine (pathDeriv_sub (f := fun s z => T.turn ((T.curve X).foot (s, z)).2)
      (h := fun _ => T.turn) hM' (hM.mdifferentiableAt (by simp)) ξ).trans ?_
    have h3 := hS.isRetraction.pathDeriv_comp hσ' (p := (t, y)) hd (f := fun _ => T.turn)
      (hM.mdifferentiableAt (by simp)) ξ
    have h4 : (T.curve X).R t y ξ = 0 := hξ ▸ hS.isRetraction.apply_normalVector t y _ h0'
    refine (congrArg (· - _) (h3.trans ?_)).trans (zero_sub _)
    simp [h4, pathDeriv]
  rw [← hξ]
  refine (pathDeriv_clm_apply (p := (t, y)) (f := fun s z => G s z (S s z))
    (hA.mdifferentiableAt (by simp)) (hG.clm_apply hS') ξ).trans ?_
  have h3 := pathDeriv_clm_apply (e := e') (p := (t, y)) hG hS' ξ
  simp only [hG0 t y h0', zero_apply, add_zero, map_zero, zero_add, h2] at h3 ⊢
  rw [h3]
  subst hξ
  -- the turn is parallel along the normal vector
  obtain ⟨C, hC⟩ := hp
  have hv1' := hS.dotProduct_self t y
  have hn1' := dotProduct_direction_self he' u' (hS.field_ne_zero y)
  set x := pathDeriv e' (fun _ => T.turn) t y
    (normalVector e' (T.curve X).σ t y (T.turn y w)) (S t y)
  have h5 : imQ ((T.curve X).v t y) * A t y x = A t y x * imQ (direction he' u' y) :=
    imQ_mul_alphaPart hv1' hn1'
  obtain ⟨b, hb, hb'⟩ := hT.exists_turn_eq h5
  have h6 : ⟪x, A t y x⟫ = 0 := by
    have h7 := hC t y hy (S t y) b w (by
      rintro a (rfl | rfl | rfl)
      · change imQ _ * spread _ _ _ _ _ _ = spread _ _ _ _ _ _ * _
        rw [spread_of_eq_zero hX.isRetraction h0]
        exact hηv t _
      · exact hb'
      · exact hw)
    rw [h0, norm_zero, mul_zero, zero_mul, abs_nonpos_iff, ← hT.normalVector_spinor
      hX.isNormalSection.contMDiff h0, hb] at h7
    exact h7
  rw [neg_apply, map_neg, neg_eq_zero, ← inner_self_eq_zero (𝕜 := ℝ)]
  exact (inner_alphaMap _ _ _ _).trans
    ((congrArg (fun q => ⟪x, q⟫) ((isProj_alphaMap hv1' hn1').map_id _ h5)).trans h6)

/-- **The linearised equation** on the normal fields. -/
theorem curveOperator_normalField
    (hη : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => η p.1 p.2)
    (hηv : ∀ t y, imQ (X.v t y) * η t y = η t y * imQ (direction he u y))
    (h0 : X.σ t (T.map y) = 0) (hy : (t, T.map y) ∈ X.Ω) :
    curveOperator he' u' (T.curve X).P (T.curve X).B (T.curve X).σ (normalField he' u' (T.curve X).v
      (T.curve X).σ (T.curve X).d (T.curve X).foot (T.spinor η)) t y =
      T.turn y (curveOperator he u X.P X.B X.σ (normalField he u X.v X.σ X.d X.foot η) t
        (T.map y)) := by
  have hn := contMDiff_direction he u hX.contMDiff_field hX.field_ne_zero
  have hn' := contMDiff_direction he' u' hS.contMDiff_field hS.field_ne_zero
  have hs := contMDiff_spread hX.isNormalSection.contMDiff hX.isRetraction hη
  have hN : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞
      fun p : ℝ × Y => normalField he u X.v X.σ X.d X.foot η p.1 p.2 :=
    (contMDiff_alphaMap (he := he) hn hX.contMDiff).clm_apply hs
  have hN' : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y =>
      normalField he' u' (T.curve X).v (T.curve X).σ (T.curve X).d (T.curve X).foot (T.spinor η)
        p.1 p.2 := (contMDiff_alphaMap (he := he') hn' hS.contMDiff).clm_apply
    (contMDiff_spread hS.isNormalSection.contMDiff hS.isRetraction (hT.contMDiff_spinor hη))
  rw [← hT.curveOperator_spinor hX.isNormalSection.contMDiff h0 hN]
  have h1 := hT.pathDeriv_normalField_sub_eq_zero hX ht hp hS hs hηv h0 hy
  set N := normalField he u X.v X.σ X.d X.foot η
  set N' := normalField he' u' (T.curve X).v (T.curve X).σ (T.curve X).d (T.curve X).foot
    (T.spinor η)
  have h2 : N' t y = T.spinor N t y := by
    simp only [N, N', spinor, normalField, ← hT.alphaPart_turn,
      spread_of_eq_zero hX.isRetraction h0,
      spread_of_eq_zero hS.isRetraction (hT.spinor_eq_zero_iff.2 h0)]
    rfl
  have h3 := pathDirac_add (he := he') (u := u') (P := (T.curve X).P) (φ := T.spinor N)
    (χ := fun s z => N' s z - T.spinor N s z) (t := t) (y := y)
    ((hT.contMDiff_spinor hN).mdifferentiableAt (by simp))
    ((hN'.sub (hT.contMDiff_spinor hN)).mdifferentiableAt (by simp))
  have h4 := pathDirac_eq_add (he := he') (u := u') (T.curve X).P
    (fun s z => N' s z - T.spinor N s z) (t, y)
  simp only [derivMap_apply, h1, mul_zero, Finset.sum_const_zero, zero_add, h2, sub_self,
    pathDirac_zero] at h4
  simp only [add_sub_cancel, h4, add_zero] at h3
  rw [curveOperator, curveOperator, h2, h3]
  rfl

omit [CompactSpace Y] hX ht hp in
/-- Functions on normal discs have compact support in both frames. -/
theorem isTestField_spread_spinor
    (hη : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => η p.1 p.2) {Z : Set ℂ}
    (h : ∀ Ω' : Set (ℝ × Y), (∀ p : ℝ × Y, ‖X.σ p.1 p.2‖ < X.d → X.π (X.foot p) ∈ Z → p ∈ Ω') →
      IsTestField Ω' (spread X.σ X.d X.foot η)) {Ω' : Set (ℝ × Y)}
    (hΩ' : ∀ p : ℝ × Y, ‖(T.curve X).σ p.1 p.2‖ < (T.curve X).d →
      (T.curve X).π ((T.curve X).foot p) ∈ Z → p ∈ Ω') :
    IsTestField Ω' (spread (T.curve X).σ (T.curve X).d (T.curve X).foot (T.spinor η)) := by
  refine T.isTestField_of_eq_zero (h _ fun p hp hpZ => hΩ' _ ?_ ?_)
    (contMDiff_spread hS.isNormalSection.contMDiff hS.isRetraction (hT.contMDiff_spinor hη))
    fun t y h0 => by rw [hT.spread_spinor, h0, map_zero]
  · change ‖T.turn _ (X.σ p.1 (T.map (T.map.symm p.2)))‖ < X.d
    rwa [hT.norm_turn, T.map.apply_symm_apply]
  · change X.π ((X.foot (p.1, T.map (T.map.symm p.2))).1,
      T.map (T.map.symm (X.foot (p.1, T.map (T.map.symm p.2))).2)) ∈ Z
    rwa [T.map.apply_symm_apply, T.map.apply_symm_apply]

variable [MeasurableSpace Y] [BorelSpace Y] {K : ℝ} {W : Fin g → Set ℂ}
  {A A' C : ℂ → EuclideanSpace ℂ (Fin g) →L[ℝ] EuclideanSpace ℂ (Fin g)}
  (h : IsStripLift he u X.v X.Ω X.σ X.P X.B X.d X.foot K W X.π X.L X.L' A A' C)
  (a : ℂ → EuclideanSpace ℂ (Fin g)) (ha : ∀ i, IsPlaneTest (W i) fun z => a z i)

include h ha

/-- **Normal fields of functions on the strip** in the first frame. -/
theorem exists_field : ∃ η w : ℝ → Y → ℍ[ℝ], IsTestField univ η ∧ IsTestField univ w ∧
    (∀ t y, imQ ((T.curve X).v t y) * η t y = η t y * imQ (direction he' u' y)) ∧
    (∀ t y, (T.curve X).σ t y = 0 → η t y = (T.curve X).L (t, y) (a ((T.curve X).π (t, y))) ∧
      w t y = (T.curve X).L' (t, y) (planeOperator A A' C a ((T.curve X).π (t, y))) ∧
      w t y = curveOperator he' u' (T.curve X).P (T.curve X).B (T.curve X).σ (normalField he' u'
        (T.curve X).v (T.curve X).σ (T.curve X).d (T.curve X).foot η) t y) ∧
    ∀ Ω' : Set (ℝ × Y), (∀ p : ℝ × Y, ‖(T.curve X).σ p.1 p.2‖ < (T.curve X).d →
      (T.curve X).π ((T.curve X).foot p) ∈ tsupport a → p ∈ Ω') →
        IsTestField Ω' (spread (T.curve X).σ (T.curve X).d (T.curve X).foot η) := by
  obtain ⟨η, w, hη, hw, hηv, h1, h2⟩ := h.exists_field a ha
  refine ⟨T.spinor η, T.spinor w, hT.isTestField_spinor hη, hT.isTestField_spinor hw,
    fun t y => hT.imQ_mul_turn (hηv t _), fun t y h0 => ?_,
    fun Ω' => hT.isTestField_spread_spinor hS hη.1 h2⟩
  have h0' := hT.spinor_eq_zero_iff.1 h0
  obtain ⟨h3, h4, h5⟩ := h1 t (T.map y) h0'
  refine ⟨congrArg (T.turn y) h3, congrArg (T.turn y) h4, ?_⟩
  by_cases hπ : X.π (t, T.map y) ∈ tsupport a
  · -- the operator is carried over `Ω`
    have h6 : tsupport a ⊆ ⋃ i, tsupport fun z => a z i := by
      refine closure_minimal (fun z hz => ?_)
        (isClosed_iUnion_of_finite fun i => isClosed_tsupport _)
      by_contra h7
      refine hz (PiLp.ext fun i => ?_)
      by_contra h8
      exact h7 (mem_iUnion.2 ⟨i, subset_tsupport _ h8⟩)
    obtain ⟨i, hi⟩ := mem_iUnion.1 (h6 hπ)
    have h7 := h.mem_interior i t (T.map y) h0' ((ha i).tsupport_subset hi)
    exact (congrArg (T.turn y) h5).trans (hT.curveOperator_normalField hX ht hp hS hη.1 hηv h0'
      (interior_subset h7)).symm
  · -- the normal fields vanish near the point
    have h6 := h2 {(t, T.map y)}ᶜ fun p _ hpa => by
      rintro rfl
      rw [hX.isRetraction.eq_self _ h0'] at hpa
      exact hπ hpa
    have h7 := notMem_tsupport_iff_eventuallyEq.1 fun h8 => h6.2.2 h8 rfl
    have h8 : T.spinor w t y = 0 := by
      rw [spinor, h5, curveOperator_congr (η' := fun _ _ => 0), curveOperator_zero, map_zero]
      filter_upwards [h7] with p hp
      rw [normalField, hp]
      simp [alphaPart]
    rw [h8, curveOperator_congr (η' := fun _ _ => 0), curveOperator_zero]
    have h9 : Continuous fun p : ℝ × Y => (p.1, T.map p.2) :=
      continuous_fst.prodMk (T.map.contMDiff.continuous.comp continuous_snd)
    filter_upwards [(h9.tendsto (t, y)).eventually h7] with p hp
    rw [normalField, hT.spread_spinor, hp]
    simp [alphaPart]

omit ht hp in
/-- **Conormal fields of functions on the strip** in the first frame. -/
theorem exists_conormal : ∃ w : ℝ → Y → ℍ[ℝ], IsTestField univ w ∧
    IsConormal he' u' (T.curve X).v (T.curve X).σ w ∧
    (∀ t y, (T.curve X).σ t y = 0 → w t y = (T.curve X).L' (t, y) (a ((T.curve X).π (t, y)))) ∧
    ∀ Ω' : Set (ℝ × Y), (∀ p : ℝ × Y, ‖(T.curve X).σ p.1 p.2‖ < (T.curve X).d →
      (T.curve X).π ((T.curve X).foot p) ∈ tsupport a → p ∈ Ω') →
        IsTestField Ω' (spread (T.curve X).σ (T.curve X).d (T.curve X).foot w) := by
  obtain ⟨w, hw, hwc, h1, h2⟩ := h.exists_conormal a ha
  refine ⟨T.spinor w, hT.isTestField_spinor hw, fun t y h0 a' b' ha' hb' => ?_,
    fun t y h0 => congrArg (T.turn y) (h1 t _ (hT.spinor_eq_zero_iff.1 h0)),
    fun Ω' => hT.isTestField_spread_spinor hS hw.1 h2⟩
  obtain ⟨b, rfl, hb⟩ := hT.exists_turn_eq hb'
  obtain ⟨c, rfl, hc⟩ := hT.exists_turn_eq ha'
  have h0' := hT.spinor_eq_zero_iff.1 h0
  refine Eq.trans ?_ ((hT.inner_turn y _ _).trans (hwc t _ h0' c b hc hb))
  rw [hT.turn_mul, rotQ_star]
  exact congrArg (fun x => ⟪T.spinor w t y, star x * T.turn y b⟫)
    (hT.normalVector_spinor hX.isNormalSection.contMDiff h0' c)

end Carries

end SeibergWitten.VortexSurface.FrameTurn
