/-
The slam dunk for links of space.
-/
import Canon.Kirby.Surgery
import Canon.Lemmas.Kirby.TubeTrace
import Canon.Lemmas.Knot.Sphere
import Canon.Lemmas.Knot.TubeFraming
import Canon.Lemmas.Manifold3.SlamDunk.Basic
import Canon.Lemmas.Manifold3.SlamDunk.Exchange
import Canon.Lemmas.Manifold3.SlamDunk.HasMeridian
import Canon.Lemmas.Manifold3.TorusKnotSurgery.ZeroFramedSphere

/-!
# Meridians and rational coefficients

For links of space, seen in the 3-sphere, with zero-framed tubes: the coefficient `(a c - d) / c`
on a component may be traded for `a / 1` on it and `c / d` on a meridian, also after an isotopy,
and integral coefficients give the surgery on the framed link.

## Main results

* `Manifold3.IsOrientedDehnSurgery.exists_of_hasMeridian`: one step of a continued fraction.
* `Manifold3.IsOrientedDehnSurgery.isSurgery_toSphere`: integral coefficients.
-/

open scoped Manifold ContDiff
open Metric

noncomputable section

namespace Manifold3

variable {n : ℕ} {p q : Fin n → ℤ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {oM : Manifold.Orientation (𝓡 3) M}

/-- In the sphere, a zero-framed surgery with coefficient `(a c - d) / c` at `j` is one on the
link with a meridian of `j` added, `a / 1` at `j` and `c / d` at the meridian. -/
theorem IsOrientedDehnSurgery.exists_of_isZeroFramed_slamDunk
    {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {T : Knot.Tube L}
    (h : IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T p q oM) (hT : T.IsZeroFramed)
    (j : Fin n) {a c d : ℤ} (hp : p j = a * c - d) (hq : q j = c)
    {L' : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (n + 1)}
    (hL : ∀ i t, L' (Fin.castSucc i) t = L i t)
    (hm : ∀ t : ℝ, L' (Fin.last n) t = T j (0, Complex.exp (t * Complex.I) / 2)) :
    ∃ T' : Knot.Tube L', T'.IsZeroFramed ∧
      IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T'
        (Fin.snoc (Function.update p j a) c) (Fin.snoc (Function.update q j 1) d) oM := by
  obtain ⟨T', hT', ⟨θ₀, z₀, -, hpar⟩, hs⟩ := h.exists_slamDunk j hp hq hL hm
  refine ⟨T', ?_, hs⟩
  rw [Knot.Tube.isZeroFramed_iff_sphereLinkingNumber_corePair] at hT ⊢
  refine Fin.lastCases ?_ (fun i => ?_)
  · set P := T'.corePair (Fin.last n)
    have hcore : ∀ t : ℝ, P 0 t = T j (0, Complex.exp (t * Complex.I) / 2) := fun t =>
      (T'.corePair_zero _ t).trans (hm t)
    have hpar' : ∀ t : ℝ, P 1 t = T j (θ₀, z₀ * Complex.exp (t * Complex.I)) := fun t =>
      (T'.corePair_one _ t).trans (hpar t)
    have hcd : ∀ (θ : ℝ) (z : ℂ),
        ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ fun w : ℂ => T j (θ, z * w) := fun θ z =>
      (T.contMDiff_self j).comp
        (show ContDiff ℝ ∞ fun w : ℂ => (θ, z * w) from
          contDiff_const.prodMk (contDiff_const.mul contDiff_id)).contMDiff
    rcases lt_or_ge ‖z₀‖ (1 / 2) with hz | hz
    · refine Knot.Link.sphereLinkingNumber_eq_zero_of_disc P 0 1 (hcd θ₀ z₀)
        (fun t => (hpar' t).symm) fun w hw => ?_
      rintro ⟨t, ht⟩
      rw [hcore] at ht
      have h1 := congrArg (fun v : ℂ => ‖v‖) (T.injective ht).2.1
      simp only [norm_div, Complex.norm_exp_ofReal_mul_I, norm_mul, RCLike.norm_ofNat] at h1
      have h2 : ‖w‖ ≤ 1 := by simpa using hw
      nlinarith [norm_nonneg z₀, norm_nonneg w]
    · rw [Knot.Link.sphereLinkingNumber_symm]
      refine Knot.Link.sphereLinkingNumber_eq_zero_of_disc P 1 0 (hcd 0 (1 / 2))
        (fun t => by rw [hcore]; congr 2; ring) fun w hw => ?_
      rintro ⟨t, ht⟩
      rw [hpar'] at ht
      have h1 := congrArg (fun v : ℂ => ‖v‖) (T.injective ht).2.1
      simp only [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, one_div, norm_inv,
        RCLike.norm_ofNat] at h1
      have h2 : ‖w‖ ≤ 1 := by simpa using hw
      have hw1 : ‖w‖ = 1 := by linarith
      have h4 : P 1 t = P 0 (Complex.arg w) := by
        rw [hpar', ht, hcore]
        congr 2
        conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I w, hw1]
        simp only [Complex.ofReal_one, one_mul]
        ring
      exact absurd (P.injective h4).1 (by decide)
  · have hS : ∀ i, 0 ≤ Pi.single (M := fun _ => ℝ) j 16 i := fun i => by
      rcases eq_or_ne i j with rfl | hij <;> simp [*]
    rw [show T'.corePair (Fin.castSucc i) = (T.squash _ hS).corePair i from
      Knot.Link.ext fun k t => hT' i t _]
    rw [Knot.Tube.sphereLinkingNumber_corePair_squash]
    exact hT i

/-- **One step of a continued fraction.**  A surgery on a link of space along zero-framed tubes,
with coefficient `(a c - d) / c` at `j`, is, for every isotopic copy with a meridian of `j`
added, a surgery on the longer link with `a / 1` at `j` and `c / d` at the meridian. -/
theorem IsOrientedDehnSurgery.exists_of_hasMeridian
    {L L₁ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    {L₂ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (n + 1)} {T : Knot.Tube L.toSphere}
    (h : IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T p q oM) (hT : T.IsZeroFramed)
    {j : Fin n} {a c d : ℤ} (hp : p j = a * c - d) (hq : q j = c) (hL : L.IsotopicB L₁)
    (hL₂ : L₁.HasMeridian j L₂) :
    ∃ T₂ : Knot.Tube L₂.toSphere, T₂.IsZeroFramed ∧
      IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T₂
        (Fin.snoc (Function.update p j a) c) (Fin.snoc (Function.update q j 1) d) oM := by
  obtain ⟨T₁, hT₁, h₁⟩ := h.exists_of_isotopicB hT hL.toSphere
  obtain ⟨hc, U, hU, hm⟩ := hL₂
  set k : Fin n → ℤ := fun i => -(U.corePair i).sphereLinkingNumber 0 1
  have hk : (U.twist k).IsZeroFramed := by
    rw [Knot.Tube.isZeroFramed_iff_sphereLinkingNumber_corePair]
    intro i
    rw [Knot.Tube.sphereLinkingNumber_corePair_twist_of_preservesOrientation hU k i]
    simp [k]
  have hko : (U.twist k).PreservesOrientation (Manifold.sphereOrientation 3) := fun i =>
    Knot.Tube.twist_preserves k (hU i)
  refine (h₁.of_isZeroFramed_sphere hT₁ hk hko).exists_of_isZeroFramed_slamDunk hk j hp hq
    (fun i t => congrArg Knot.stereoInv (hc i t)) fun t => ?_
  rw [U.twist_apply_zero k j]
  exact hm t

/-- **Integral coefficients.**  A surgery on a link of space along zero-framed tubes with integral
coefficients is the surgery on the link with these framings. -/
theorem IsOrientedDehnSurgery.isSurgery_toSphere
    {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {T : Knot.Tube L.toSphere}
    (h : IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T p q oM) (hT : T.IsZeroFramed)
    (hq : ∀ i, q i = 1) :
    Kirby.IsSurgery (Knot.IntFramedLink.toSphere ⟨L, p⟩) M oM := by
  obtain rfl : q = fun _ => 1 := funext hq
  obtain ⟨e, g, h1, h2, h3⟩ :=
    Kirby.Trace.exists_homeomorph_boundary_twist_of_isOrientedDehnSurgery h
  refine ⟨inferInstance, T.twist p, fun i => ?_, e, g, h1, h2, h3⟩
  refine (Knot.Tube.sphereLinkingNumber_corePair_twist_of_preservesOrientation h.2.1 p i).trans ?_
  rw [(Knot.Tube.isZeroFramed_iff_sphereLinkingNumber_corePair T).1 hT i]
  exact zero_add _

end Manifold3

end
