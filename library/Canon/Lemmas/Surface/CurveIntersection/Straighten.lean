/-
Maps of a surface to the circle on a band.
-/
import Canon.Lemmas.FloerAnalysis.ISO.BandCoordinates
import Canon.Lemmas.Topology.CircleDegree
import Mathlib.Topology.TietzeExtension

/-!
# Straightening maps to the circle on a band

A map of a surface to the circle is, up to a real function on the surface, a multiple of the angle
on the middle part of a band: the multiple is its degree along the core.

## Main results

* `Surface.CurveIntersection.exists_eq_exp_of_isBand`.
-/

open Set Function FloerAnalysis Topology
open FloerAnalysis.Isotopy (IsBand)
open scoped Real

namespace Surface.CurveIntersection

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [T2Space S] [CompactSpace S]
  {G : ℝ × ℝ → S}

/-- **Straightening on a band.**  Up to a real function on the surface, a map to the circle is on
the middle part of a band the multiple of the angle by its degree along the core. -/
theorem exists_eq_exp_of_isBand (hG : IsBand G) {γ : C(Circle, S)}
    (h0 : ∀ θ, G (θ, 0) = γ (Circle.exp θ)) (a : C(S, Circle)) :
    ∃ ℓ : C(S, ℝ), ∀ p : ℝ × ℝ, |p.2| ≤ 1 / 2 →
      a (G p) = Circle.exp (Circle.degree (a.comp γ) * p.1 + ℓ (G p)) := by
  have hGc : Continuous G := hG.contMDiff.continuous
  obtain ⟨e₀, he₀⟩ := Circle.exp_surjective (a (G (0, 0)))
  obtain ⟨F, ⟨-, hF⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
    (a.comp ⟨G, hGc⟩) ((0, 0) : ℝ × ℝ) e₀ he₀
  replace hF : ∀ p, Circle.exp (F p) = a (G p) := congrFun hF
  -- the lift grows by the degree over a period
  obtain ⟨n, hn⟩ := Circle.exists_int_of_exp_eq (F := fun p : ℝ × ℝ => F (p.1 + 2 * π, p.2))
    (G := F) (by fun_prop) F.continuous fun p => by rw [hF, hF, hG.periodic]
  rw [Circle.degree_eq_of_lift (f := a.comp γ) (F := fun t => F (t, 0)) (by fun_prop)
    (fun t => by rw [hF, h0]; rfl) (t := 0) (hn (0, 0))]
  have hper : ∀ (k : ℤ) (s t : ℝ), F (s + k * (2 * π), t) - n * (s + k * (2 * π)) =
      F (s, t) - n * s := fun k s t =>
    (show Periodic (fun s => F (s, t) - n * s) (2 * π) from fun s => by
      have := hn (s, t)
      simp only at this ⊢
      rw [this]
      ring).int_mul k s
  -- the function descends to the middle part of the band
  set D : Set (ℝ × ℝ) := Icc 0 (2 * π) ×ˢ Icc (-(1 / 2)) (1 / 2) with hD
  have hDc : IsCompact D := isCompact_Icc.prod isCompact_Icc
  have : CompactSpace D := isCompact_iff_compactSpace.1 hDc
  have hwell : ∀ p q : ℝ × ℝ, |p.2| ≤ 1 / 2 → |q.2| ≤ 1 / 2 → G p = G q →
      F p - n * p.1 = F q - n * q.1 := fun p q hp hq h => by
    obtain ⟨h2, k, hk⟩ := hG.injective p q (hp.trans_lt (by norm_num)) (hq.trans_lt (by norm_num)) h
    rw [← hper k q.1 q.2, ← h2, show q.1 + k * (2 * π) = p.1 by linarith]
  let r : C(D, G '' D) := ⟨fun p => ⟨G p, mem_image_of_mem _ p.2⟩,
    (hGc.comp continuous_subtype_val).subtype_mk _⟩
  have hr : IsQuotientMap r := r.continuous.isClosedMap.isQuotientMap r.continuous
    fun ⟨_, p, hp, h⟩ => ⟨⟨p, hp⟩, Subtype.ext h⟩
  let f : C(D, ℝ) := ⟨fun p => F p - n * p.1.1, by fun_prop⟩
  have hf : ∀ p q, r p = r q → f p = f q := fun p q h =>
    hwell p q (abs_le.2 p.2.2) (abs_le.2 q.2.2) (congrArg Subtype.val h)
  obtain ⟨ℓ, hℓ⟩ := (hr.lift f hf).exists_restrict_eq (hDc.image hGc).isClosed
  refine ⟨ℓ, fun p hp => ?_⟩
  obtain ⟨s, hs, hse⟩ := (show Periodic (fun s => G (s, p.2)) (2 * π) from
    fun s => hG.periodic s p.2).exists_mem_Ico₀ Real.two_pi_pos p.1
  let d : D := ⟨(s, p.2), Ico_subset_Icc_self hs, abs_le.1 hp⟩
  have h1 : ℓ (G p) = F (s, p.2) - n * s := by
    rw [show G p = (r d : S) from hse,
      show ℓ (r d : S) = ℓ.restrict (G '' D) (r d) from rfl, hℓ]
    exact DFunLike.congr_fun (hr.lift_comp f hf) d
  rw [h1, ← hwell p (s, p.2) hp hp hse, ← hF]
  congr 1
  ring

end Surface.CurveIntersection
