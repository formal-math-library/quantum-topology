/-
The automorphisms of a destabilised point of the open locus whose orbit is closed.
-/
import Canon.Lemmas.ChainFactorization.Quiver.LocusPoints
import Canon.Lemmas.ShortProofs.QuiverStability.LocusSemiInvariant
import Canon.Lemmas.ShortProofs.QuiverStability.OneParameter

/-!
# Limits of destabilised points of `M_fr(Q, d)°`

The one-parameter subgroup that destabilises a point of `M_fr(Q, d)°` moves it along a curve in
`M_fr(Q, d)°` with a limit that it fixes.  If some semi-invariant does not vanish at the point and
the orbit is closed where it does not vanish, then the limit lies in the orbit, so that the point
has a one-parameter subgroup of automorphisms.

## Main results

* `ShortProofs.QuiverStability.exists_locusCurve`: the curve.
* `ShortProofs.QuiverStability.exists_stabiliser_of_isDestabilised`: the automorphisms.
-/

noncomputable section

universe u v

namespace ShortProofs.QuiverStability

open QuantumGroup QuantumGroup.QuiverFrobenius SourceTargetQuiver Matrix Polynomial

variable {Q : SourceTargetQuiver.{u, v}} {d : Q.I₀ → ℕ}

/-- A change of basis keeps the determinants of `1 + X_e D_e`. -/
theorem startDeterminant_changeBasis {R : Type*} [CommRing R]
    (g : ∀ v, (Matrix (Fin (d v)) (Fin (d v)) R)ˣ) (y : Q.Entry d → R) (e : Q.I₁) :
    startDeterminant (arrowMatrix (changeBasis g y)) e = startDeterminant (arrowMatrix y) e := by
  let A : Matrix (Fin (d (Q.s e))) (Fin (d (Q.t e))) R := arrowMatrix y (.inl e)
  let D : Matrix (Fin (d (Q.t e))) (Fin (d (Q.s e))) R := arrowMatrix y (.inr e)
  have h : 1 + (g (Q.s e)).val * A * (g (Q.t e))⁻¹.val * ((g (Q.t e)).val * D * (g (Q.s e))⁻¹.val) =
      (g (Q.s e)).val * (1 + A * D) * (g (Q.s e))⁻¹.val := by
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Units.mul_inv, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (g (Q.t e))⁻¹.val, Units.inv_mul, Matrix.one_mul]
  exact (congrArg Matrix.det h).trans (det_units_conj _ _)

theorem map_startDeterminant {R R' : Type*} [CommRing R] [CommRing R'] (φ : R →+* R')
    (y : Q.Entry d → R) (e : Q.I₁) :
    φ (startDeterminant (arrowMatrix y) e) = startDeterminant (arrowMatrix (φ ∘ y)) e := by
  let A : Matrix (Fin (d (Q.s e))) (Fin (d (Q.t e))) R := arrowMatrix y (.inl e)
  let D : Matrix (Fin (d (Q.t e))) (Fin (d (Q.s e))) R := arrowMatrix y (.inr e)
  have h : (1 + A * D).map φ = 1 + A.map φ * D.map φ := by
    rw [Matrix.map_add _ (map_add φ), Matrix.map_mul, Matrix.map_one _ (map_zero φ) (map_one φ)]
  exact (RingHom.map_det φ (1 + A * D)).trans (congrArg Matrix.det h)

/-- Polynomials that agree at all units are equal. -/
theorem eq_of_forall_units {p q : ℂ[X]} (h : ∀ t : ℂˣ, p.eval (t : ℂ) = q.eval (t : ℂ)) : p = q :=
  Polynomial.eq_of_infinite_eval_eq p q (Set.infinite_of_injective_forall_mem
    (f := fun n : ℕ => ((n : ℂ) + 1)) (fun a b hab => by simpa using hab) fun n =>
      h (Units.mk0 _ (Nat.cast_add_one_ne_zero n)))

variable [Fintype Q.I₁]

/-- A family of matrices with polynomial entries whose value at each `t ≠ 0` is a point of
`M_fr(Q, d)°` isomorphic to `x` is a curve in `M_fr(Q, d)°`, its value at zero included. -/
theorem exists_locusCurve {x : FramedLocusRing ℂ Q d →ₐ[ℂ] ℂ}
    {l : ℂˣ → ∀ v, (Matrix (Fin (d v)) (Fin (d v)) ℂ)ˣ} {c : Q.Entry d → ℂ[X]}
    (hc : ∀ t : ℂˣ, (fun e => (c e).eval (t : ℂ)) = changeBasis (l t) (locusCoordinates x)) :
    ∃ Γ : FramedLocusRing ℂ Q d →ₐ[ℂ] ℂ[X], ∀ e : Q.Entry d,
      Γ (FramedLocusRing.gen ℂ Q d e.1 e.2.1 e.2.2) = c e := by
  obtain ⟨Γ, hΓ⟩ := exists_locusPoint (k := ℂ) (arrowMatrix c) fun e => by
    have h1 : startDeterminant (arrowMatrix c) e =
        C (startDeterminant (arrowMatrix (locusCoordinates x)) e) := eq_of_forall_units fun t => by
      rw [eval_C, ← startDeterminant_changeBasis (l t), ← hc]
      exact map_startDeterminant (evalRingHom (t : ℂ)) c e
    rw [h1]
    refine IsUnit.map C ?_
    have h2 := (isUnit_det_locus ℂ d e).map (x : FramedLocusRing ℂ Q d →+* ℂ)
    exact (map_startDeterminant (x : FramedLocusRing ℂ Q d →+* ℂ)
      (fun e => FramedLocusRing.gen ℂ Q d e.1 e.2.1 e.2.2) e) ▸ h2
  exact ⟨Γ, fun e => hΓ _ _ _⟩

/-- **A destabilised point whose orbit is closed has many automorphisms.**  Let `f` be a function
with `f (g x) = (∏ det g_v ^ θ_v) ^ m f (x) ≠ 0` for all `g` in `GL_d`, where `m > 0`.  If `x` is
destabilised for `θ` and its orbit is closed where `f` does not vanish, then a one-parameter
subgroup, no two elements of which differ by a scalar, fixes `x`. -/
theorem exists_stabiliser_of_isDestabilised [Fintype Q.I₀] {θ : Q.I₀ → ℤ} {m : ℕ} (hm : 0 < m)
    {f : FramedLocusRing ℂ Q d} {x : FramedLocusRing ℂ Q d →ₐ[ℂ] ℂ}
    (hx : IsDestabilised θ (locusCoordinates x)) (hf : x f ≠ 0)
    (hg : ∀ g z, locusCoordinates z = changeBasis g (locusCoordinates x) →
      z f = (∏ v, (g v).val.det ^ θ v) ^ m * x f)
    (hV : ∀ z, (∀ p, (∀ g y, locusCoordinates y = changeBasis g (locusCoordinates x) → y p = 0) →
      z p = 0) → z f ≠ 0 → ∃ g, locusCoordinates z = changeBasis g (locusCoordinates x)) :
    ∃ l : ℂˣ → ∀ v, (Matrix (Fin (d v)) (Fin (d v)) ℂ)ˣ,
      (∀ t, changeBasis (l t) (locusCoordinates x) = locusCoordinates x) ∧
        ∀ s t (a : ℂ), (∀ v, (l t v).val = a • (l s v).val) → s = t := by
  obtain ⟨l, n, c, hn, hdet, hc, hfix, hinj⟩ := hx.exists_limit
  obtain ⟨Γ, hΓ⟩ := exists_locusCurve hc
  let z (t : ℂ) : FramedLocusRing ℂ Q d →ₐ[ℂ] ℂ := (aeval t).comp Γ
  have hz (t : ℂ) : locusCoordinates (z t) = fun e => (c e).eval t := funext fun e => by
    change aeval t (Γ (FramedLocusRing.gen ℂ Q d e.1 e.2.1 e.2.2)) = _
    rw [hΓ, coe_aeval_eq_eval]
  have hzp (t : ℂ) (p : FramedLocusRing ℂ Q d) : z t p = (Γ p).eval t := by
    change aeval t (Γ p) = _
    rw [coe_aeval_eq_eval]
  obtain ⟨N, hN⟩ := Int.eq_ofNat_of_zero_le hn
  have h1 : X ^ (m * N) * Γ f = C (x f) := eq_of_forall_units fun t => by
    have e1 : ∏ v, (l t v).val.det ^ θ v = ((t : ℂ) ^ N)⁻¹ := by
      have e2 (s : Finset Q.I₀) : ∏ v ∈ s, (l t v).val.det ^ θ v =
          (t : ℂ) ^ (-∑ v ∈ s, θ v * (n v : ℤ)) := by
        classical
        induction s using Finset.induction_on with
        | empty => simp
        | insert v s hv ih =>
          rw [Finset.prod_insert hv, Finset.sum_insert hv, ih, hdet, neg_add,
            zpow_add₀ t.ne_zero, ← zpow_natCast, _root_.inv_zpow', ← _root_.zpow_mul,
            mul_comm (θ v), neg_mul]
      rw [e2, hN, _root_.zpow_neg]
      rfl
    rw [eval_mul, eval_pow, eval_X, eval_C, ← hzp, hg (l t) _ ((hz t).trans (hc t)), e1, inv_pow,
      ← pow_mul, mul_comm m, mul_inv_cancel_left₀ (pow_ne_zero _ t.ne_zero)]
  have h2 : N = 0 := by
    by_contra hN0
    have := congrArg (eval 0) h1
    rw [eval_mul, eval_pow, eval_X, eval_C, zero_pow (by positivity), zero_mul] at this
    exact hf this.symm
  have h3 : z 0 f ≠ 0 := by
    rw [h2, mul_zero, pow_zero, one_mul] at h1
    rwa [hzp, h1, eval_C]
  obtain ⟨g, hg0⟩ := hV (z 0) (fun p hp => by
    have : Γ p = 0 := eq_of_forall_units fun t => by
      rw [← hzp, eval_zero]
      exact hp (l t) _ ((hz t).trans (hc t))
    rw [hzp, this, eval_zero]) h3
  refine ⟨fun t v => (g v)⁻¹ * l t v * g v, fun t => ?_, fun s t a h => hinj s t a fun v => ?_⟩
  · rw [changeBasis_mul, changeBasis_mul, ← hg0, hz, hfix, ← hz, hg0, changeBasis_inv_changeBasis]
  · have := congrArg (fun M => (g v).val * M * ((g v)⁻¹).val) (h v)
    simpa [Units.val_mul, mul_assoc] using this

end ShortProofs.QuiverStability

end
