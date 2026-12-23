/-
The signed count of one trajectory up to gauge.
-/
import Canon.Lemmas.Supplements.Monopole.OrientedTrajectories
import Canon.Lemmas.MonopoleFloer.GaugeSigns
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Decay.NearGauge

/-!
# The signed count of one trajectory

Orientations are given at one point of each critical class.  A trajectory between two classes has
one gauge transform that starts at the given point, and the orientation of its end is carried along
by one gauge transformation.  So if the borders of a path have one sign, then its class counts with
this sign.

## Main results

* `MonopoleFloer.gauge_injective`: no two gauge transformations move a point to the same one.
* `MonopoleFloer.isUnit_signedCount_gaugeOrbit`: **the count of one trajectory**.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold Filter FurtherProofs.MonopoleKnot
open Supplements (IsGluingSign isSignOf_iff)
open SeibergWitten (direction direction_sq_add_sq_add_sq spinorSMul spinorSMul_spinorSMul
  contMDiff_direction)
open SingularInstanton (Border)

noncomputable section

namespace MonopoleFloer

/-- The count of one element with one sign. -/
private theorem signedCount_singleton {α : Type*} {P : α} {R : α → ℤ → Prop} {ε : ℤ}
    (h : ∀ σ, R P σ ↔ σ = ε) : signedCount {P} R = ε := by
  have h1 : ∃! σ, R P σ := ⟨ε, (h ε).2 rfl, fun σ => (h σ).1⟩
  rw [signedCount, if_pos (finite_singleton P), finsum_mem_singleton, dif_pos h1]
  exact (h _).1 h1.choose_spec.1

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y}
  (hu0 : ∀ y, u y ≠ 0) {g h : Y → ℂ} (hg : g ∈ gaugeGroup Y) (hh : h ∈ gaugeGroup Y)
include hu0

/-- A gauge transformation and its inverse cancel on the points of the blow-up. -/
theorem gauge_gauge_inv {g : Y → ℂ} (hg : g ∈ gaugeGroup Y) (c : BlownUp Y) :
    (c.gauge (e := e) he u g).gauge (e := e) he u (fun y => (g y)⁻¹) = c := by
  have h1 : (fun y => g y * (g y)⁻¹) = fun _ => 1 := funext fun y =>
    mul_inv_cancel₀ (norm_ne_zero_iff.1 (by simp [hg.2 y]))
  have h2 := gaugeField_one (he := he) (u := u) (c.form, c.spinor)
  rw [gauge_gauge_point hu0 (inv_mem_gaugeGroup hg) hg, h1]
  exact BlownUp.ext (congrArg Prod.fst h2) rfl (congrArg Prod.snd h2)

include hg hh

/-- **No two gauge transformations move a point of the blow-up to the same one.** -/
theorem gauge_injective [PreconnectedSpace Y] {c : BlownUp Y} (hc : c.spinor ≠ 0)
    (hgh : c.gauge (e := e) he u g = c.gauge (e := e) he u h) : g = h := by
  have h1 := congrArg (fun c => BlownUp.gauge (e := e) he u (fun y => (h y)⁻¹) c) hgh
  simp only [gauge_gauge_inv hu0 hh, gauge_gauge_point hu0 (inv_mem_gaugeGroup hh) hg] at h1
  have h2 := eq_one_of_gaugeField_eq (he := he) (u := u) (x := (c.form, c.spinor))
    (mul_mem_gaugeGroup hg (inv_mem_gaugeGroup hh)) hc
    (Prod.ext (congrArg BlownUp.form h1) (congrArg BlownUp.spinor h1))
  exact funext fun y => by
    simpa using eq_of_mul_inv_eq_one (congrFun h2 y)

omit hg hh in
/-- Borders carried along by two gauge transformations are carried along by their product. -/
theorem gaugeBorder_gaugeBorder (b : Border (ExtendedPath Y) (ExtendedPath Y)) :
    gaugeBorder he u g (gaugeBorder he u h b) = gaugeBorder he u (fun y => h y * g y) b := by
  have h1 (g h : Y → ℂ) (v : ExtendedPath Y) :
      gaugePath (e := e) he u g (gaugePath (e := e) he u h v) =
        gaugePath (e := e) he u (fun y => h y * g y) v :=
    funext fun t => Prod.ext rfl (Prod.ext rfl (funext fun y =>
      spinorSMul_spinorSMul (direction_sq_add_sq_add_sq _ _ (hu0 y)) _ _ _))
  obtain ⟨m, n, ψ, Q, M⟩ := b
  simp only [gaugeBorder, Border.transport, h1, mul_inv, mul_comm]
  rfl

omit hh in
/-- A gauge transformation and its inverse cancel on borders. -/
theorem gaugeBorder_inv (b : Border (ExtendedPath Y) (ExtendedPath Y)) :
    gaugeBorder he u g (gaugeBorder he u (fun y => (g y)⁻¹) b) = b := by
  have h1 (v : ExtendedPath Y) : gaugePath (e := e) he u (fun _ => 1) v = v :=
    funext fun t => Prod.ext rfl (Prod.ext rfl (funext fun y => by simp [gaugePath, spinorSMul]))
  have h2 : (fun y => (g y)⁻¹ * g y) = fun _ => 1 := funext fun y =>
    inv_mul_cancel₀ (norm_ne_zero_iff.1 (by simp [hg.2 y]))
  rw [gaugeBorder_gaugeBorder hu0, h2]
  obtain ⟨m, n, ψ, Q, M⟩ := b
  simp only [gaugeBorder, Border.transport, inv_one, h1]
  rfl

omit hu0 hg hh

variable [T2Space Y] [CompactSpace Y] [PreconnectedSpace Y] [MeasurableSpace Y] [BorelSpace Y]

/-- **The count of one trajectory is its sign.** -/
theorem isUnit_signedCount_gaugeOrbit (hq : IsTame he u q) (d : OrientationData he u q)
    {A B : CriticalClass he u q} {γ : ℝ → BlownUp Y} (hγ : IsTrajectory he u q A B γ)
    {a b : BlownUp Y}
    (ha : A.IsRepresentedBy he u q a) (hb : B.IsRepresentedBy he u q b)
    (h0 : TendsToPoint e atBot γ a) (h1 : TendsToPoint e atTop γ b)
    {R : (ℝ → BlownUp Y) → Border (ExtendedPath Y) (ExtendedPath Y) → Prop}
    (hR : ∀ {γ β g}, (∀ t, IsSmoothField ((γ t).form, (γ t).spinor)) → g ∈ gaugeGroup Y → R γ β →
      R (fun t => (γ t).gauge (e := e) he u g) (gaugeBorder he u g β))
    (hf : ∀ γ β, R γ β → AdditionalLemmas.IsLeastBorder he u q γ β) (hβ : ∃ β, R γ β)
    (hs : ∀ {f g : Border (ExtendedPath Y) (ExtendedPath Y)},
      f.IsFraming (endOperator he u q a) (weightedPaths Y) (weightedPaths Y) (evalForms Y) →
      g.IsFraming (endOperator he u q b) (weightedPaths Y) (weightedPaths Y) (evalForms Y) →
      ∃ ε : ℤ, ∀ β, R γ β → ∀ σ, IsGluingSign he u q γ β f g σ ↔ σ = ε) :
    IsUnit (signedCount {gaugeOrbit (e := e) he u γ} (d.IsSignOf R A B)) := by
  have hu0 := d.field_ne_zero
  have hu := d.contMDiff_field
  have hn := contMDiff_direction he u hu hu0
  have hsign {σ : ℤ} := isSignOf_iff hq d (a := A) (b := B) (B := R) (σ := σ)
    (P := gaugeOrbit (e := e) he u γ) fun _ ⟨g, hg, h⟩ => ⟨⟨A, B, h ▸ hγ.gauge hu hu0 hq hg⟩, hf _⟩
  replace hγ := fun t => (hγ.2.1 t).1
  obtain ⟨ra, fa⟩ := d.isOrientation A
  obtain ⟨rb, fb⟩ := d.isOrientation B
  obtain ⟨k, hk, rfl⟩ := A.areGaugeEquivalent hu0 ra ha
  obtain ⟨l, hl, rfl⟩ := B.areGaugeEquivalent hu0 rb hb
  have hk' := inv_mem_gaugeGroup hk
  have hlk := mul_mem_gaugeGroup hl hk'
  obtain ⟨ε, hε⟩ := hs
    (isFraming_gauge hu hu0 hq hk (γ := fun _ => d.representative A) (fun _ => ra.choose.1.1) fa)
    (isFraming_gauge hu hu0 hq hl (γ := fun _ => d.representative B) (fun _ => rb.choose.1.1) fb)
  have e1 (c : BlownUp Y) := gauge_gauge_inv (he := he) hu0 hk c
  have e2 (c : BlownUp Y) := gauge_gauge_point (he := he) hu0 hk' hl c
  have e3 (b : Border (ExtendedPath Y) (ExtendedPath Y)) : gaugeBorder he u (fun y => (k y)⁻¹)
      (gaugeBorder he u k b) = b := by
    simpa using gaugeBorder_inv (he := he) hu0 hk' b
  have e4 := gaugeBorder_gaugeBorder (he := he) (g := fun y => (k y)⁻¹) (h := l) hu0 (d.framing B)
  have t0 := h0.gauge hn hk' hγ ha.choose.1.1
  have t1 := h1.gauge hn hk' hγ hb.choose.1.1
  rw [e1] at t0
  rw [e2] at t1
  have key (β : Border (ExtendedPath Y) (ExtendedPath Y)) (σ : ℤ) :=
    isGluingSign_gauge_iff hu hu0 hq hk' hγ (b := β) (f := gaugeBorder he u k (d.framing A))
      (g' := gaugeBorder he u l (d.framing B)) (σ := σ)
  simp only [e3, e4] at key
  obtain ⟨β, hβ⟩ := hβ
  rw [signedCount_singleton (ε := ε) fun σ => hsign.trans ⟨?_, ?_⟩]
  · exact ((hε β hβ ε).2 rfl).1
  · rintro ⟨_, ⟨m, hm, rfl⟩, g, hg, l0, l1, β', hβ', hσ⟩
    obtain rfl : m = fun y => (k y)⁻¹ := gauge_injective (he := he) hu0 hm hk'
      (spinor_ne_zero ha.choose.1) (((h0.gauge hn hm hγ ha.choose.1.1).unique l0).trans (e1 _).symm)
    obtain rfl := gauge_injective (he := he) hu0 hlk hg (spinor_ne_zero rb.choose.1)
      (t1.unique l1)
    have h5 := hR (fun t => isSmoothField_gaugeField hn hk' (hγ t)) hk hβ'
    have h6 (c : BlownUp Y) := gauge_gauge_inv (he := he) hu0 hk' c
    simp only [inv_inv] at h6
    simp only [h6] at h5
    exact (hε _ h5 σ).1 ((key _ σ).1 (by rwa [e3]))
  · rintro rfl
    exact ⟨_, ⟨_, hk', rfl⟩, _, hlk, t0, t1, _, hR hγ hk' hβ, (key β σ).2 ((hε β hβ σ).2 rfl)⟩

end MonopoleFloer
