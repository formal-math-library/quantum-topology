/-
The bound on the invariants of a unitary TQFT by the Heegaard genus: proofs.
-/
import Canon.Bridge.Proofs.Heegaard.SmoothExistence
import Canon.Bridge.Proofs.Heegaard.Tunnel.TunnelExists
import Canon.Lemmas.Bordism.UnitaryTQFT3.CylinderNorm
import Canon.Lemmas.Manifold3.GenusBound.Bound
import Canon.Lemmas.Manifold3.TunnelFilling.Splitting
import Canon.Lemmas.Manifold3.TunnelFilling.SystemMove
import Canon.Manifold3.HeegaardGenusBound.Statements
import Canon.Manifold3.HeegaardGenusBound.Proofs.GenusBound

/-!
# Unitary TQFT invariants and the Heegaard genus: proofs

* `BordismB.UnitaryTQFT3.exists_norm_closedValue_le_proved`: `|Z(M)| ≤ s ^ (1 - g)`.
* `BordismB.UnitaryTQFT3.exists_one_sub_log_div_log_le_proved`: the bound on the genus.
* `BordismB.UnitaryTQFT3.exists_norm_closedValue_dehnSurgery_le_proved`: fillings of a knot.
-/

open scoped Manifold ContDiff
open BordismB

noncomputable section

namespace BordismB

/-- In a unitary theory with `Z(S² × S¹) = 1` the invariant of every Dehn filling of a knot with
tunnel number `t`, a natural number, is at most `s ^ (-t)` in absolute value, and the filling has
genus at most `t + 1`.

Route: a tunnel system with `t` arcs gives a splitting of genus `t + 1` of every filling
(`Manifold3.exists_isSmoothHeegaardSplitting_of_isOrientedDehnSurgery`, after moving the tunnels
to the tube of the surgery by
`Manifold3.TunnelFilling.exists_tunnelCharts_of_isTunnelNeighbourhood`), the space of `S²` is
one-dimensional (`BordismB.UnitaryTQFT3.finrank_sphere_eq_one`), and the bound by the genus is
`Manifold3.GenusBound.norm_closedValue_le_of_splitting`; the logarithmic forms follow.  That
the tunnel number is finite is `Bridge.exists_tunnelNumber_eq`. -/
theorem UnitaryTQFT3.exists_norm_closedValue_dehnSurgery_le_proved (Z : UnitaryTQFT3)
    (hS2S1 : ∃ P : ClosedOrientedManifold 3, P.IsSphereTimesCircle ∧ Z.closedValue P = 1)
    (s : ℝ) (hS3 : Z.closedValue
      { carrier := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
        orientation := Manifold.sphereOrientation 3 } = (s : ℂ)) (hs₀ : 0 < s)
    (hs₁ : s < 1) (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (T : Knot.Tube K) (_hT : T.IsZeroFramed) (p q : ℤ) (_hpq : IsCoprime p q)
    (M : ClosedOrientedManifold 3)
    (hM : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ => p) (fun _ => q)
      M.orientation) :
    ∃ t : ℕ, K.tunnelNumber = t ∧
      Manifold3.smoothHeegaardGenus M.carrier ≤ (t + 1 : ℕ∞) ∧
      ‖Z.closedValue M‖ ≤ s ^ (-(t : ℤ)) ∧
      (Z.closedValue M ≠ 0 → Real.log ‖Z.closedValue M‖ / -Real.log s ≤ t) ∧
      ∀ n : ℕ, s ^ (-(n : ℤ)) < ‖Z.closedValue M‖ → n + 1 ≤ t := by
  have hn : ‖Z.closedValue
      { carrier := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
        orientation := Manifold.sphereOrientation 3 }‖ = s := by
    rw [hS3, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs₀]
  have hS2 := Z.finrank_sphere_eq_one
    (let ⟨P, ⟨ψ, hψ⟩, hP⟩ := hS2S1; ⟨P, ψ, hψ, hP⟩)
  -- a least tunnel system gives a splitting, which bounds the genus and the invariant
  obtain ⟨t, heq⟩ := Bridge.exists_tunnelNumber_eq K
  have htop : K.tunnelNumber ≠ ⊤ := heq ▸ ENat.natCast_ne_top t
  obtain ⟨t', h⟩ := iInf_lt_iff.1
    (ENat.lt_add_one_iff' htop |>.2 le_rfl : K.tunnelNumber < K.tunnelNumber + 1)
  obtain ⟨h₁, ht⟩ := iInf_lt_iff.1 h
  have heq' : K.tunnelNumber = t' :=
    le_antisymm (iInf₂_le t' h₁) ((ENat.lt_add_one_iff htop).1 ht)
  obtain rfl : t' = t := by exact_mod_cast heq'.symm.trans heq
  obtain ⟨τ, N, hN, hH⟩ := h₁
  obtain ⟨φ, hφ, hφH⟩ :=
    Manifold3.TunnelFilling.exists_tunnelCharts_of_isTunnelNeighbourhood T hN hH
  obtain ⟨H₁, H₂, h⟩ :=
    Manifold3.exists_isSmoothHeegaardSplitting_of_isOrientedDehnSurgery hM hφ hφH
  have hb : ‖Z.closedValue M‖ ≤ s ^ (-(t' : ℤ)) := by
    simpa [sub_eq_add_neg, neg_add_rev] using
      Manifold3.GenusBound.norm_closedValue_le_of_splitting Z.closedGluing hS2 hs₀ hn h
  refine ⟨t', heq, (iInf₂_le (t' + 1) ⟨H₁, H₂, h⟩).trans (by push_cast; exact le_rfl), hb,
    fun h0 => ?_, fun n hn' => ?_⟩
  · have hle := Real.log_le_log (norm_pos_iff.2 h0) hb
    rw [Real.log_zpow] at hle
    rw [div_le_iff₀ (neg_pos.2 (Real.log_neg hs₀ hs₁))]
    push_cast at hle
    linarith
  · by_contra hcon
    exact not_le.2 hn'
      (hb.trans ((zpow_le_zpow_iff_right_of_lt_one₀ hs₀ hs₁).2 (by omega)))

end BordismB
