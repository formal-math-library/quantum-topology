/-
Smoothly embedded closed curves of a surface that cross in pairs, and their transport.
-/
import Mathlib.Geometry.Manifold.MFDeriv.Basic
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Geometry.Manifold.ContMDiff.Basic
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.Topology.ContinuousMap.Basic

/-!
# Closed curves crossing in pairs

A family of `2 g` closed curves `c (inl k)`, `c (inr k)` of a manifold consists of paired curves
when every curve is smoothly embedded, the two curves of a pair meet in one point, where they
cross transversally, and curves of different pairs are disjoint.

## Main definitions

* `Surface.circleVelocity`: the velocity of a closed curve at an angle.
* `Surface.IsPairedCurves`: the predicate.

## Main results

* `Surface.IsPairedCurves.map`, `Surface.IsPairedCurves.mapOn`: an injective immersion carries
  paired curves to paired curves.
* `Surface.IsPairedCurves.of_comp`: smooth curves whose images under an injective smooth map are
  paired curves are paired curves.
* `Surface.IsPairedCurves.of_inv`: reversing some of the curves keeps them paired curves.
-/

open Function Set
open scoped Manifold ContDiff

noncomputable section

namespace Surface

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace H' Y]

variable (I) in
/-- The velocity of a closed curve at the angle `t`. -/
def circleVelocity (c : C(Circle, X)) (t : ℝ) : E :=
  (show ℝ →L[ℝ] E from mfderiv 𝓘(ℝ, ℝ) I (fun u : ℝ => c (Circle.exp u)) t) 1

variable (I) in
/-- The closed curves `c x` are smoothly embedded, `c (inl k)` and `c (inr k)` meet in one point,
transversally, and curves of different pairs are disjoint. -/
structure IsPairedCurves {g : ℕ} (c : Fin g ⊕ Fin g → C(Circle, X)) : Prop where
  /-- The curves are smooth. -/
  contMDiff : ∀ x, ContMDiff 𝓘(ℝ, ℝ) I ∞ fun u : ℝ => c x (Circle.exp u)
  /-- The curves are immersed. -/
  velocity_ne_zero : ∀ x t, circleVelocity I (c x) t ≠ 0
  /-- The curves are simple. -/
  injective : ∀ x, Injective (c x)
  /-- The two curves of a pair cross once. -/
  cross : ∀ k, ∃ s t : ℝ, c (.inl k) (Circle.exp s) = c (.inr k) (Circle.exp t) ∧
    (∀ z w, c (.inl k) z = c (.inr k) w → z = Circle.exp s ∧ w = Circle.exp t) ∧
    LinearIndependent ℝ ![circleVelocity I (c (.inl k)) s, circleVelocity I (c (.inr k)) t]
  /-- Curves of different pairs are disjoint. -/
  disjoint : ∀ x y, Sum.elim id id x ≠ Sum.elim id id y → ∀ z w, c x z ≠ c y w

/-- The velocity of a closed curve of a normed space is its derivative. -/
theorem circleVelocity_normedSpace {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : C(Circle, E)) (t : ℝ) :
    circleVelocity 𝓘(ℝ, E) c t = deriv (fun u : ℝ => c (Circle.exp u)) t := by
  rw [circleVelocity, mfderiv_eq_fderiv]
  exact fderiv_apply_one_eq_deriv

/-- The velocity of the image of a closed curve under a map that is differentiable at the point
is the image of the velocity. -/
theorem circleVelocity_congr_comp {Φ : X → Y} {c : C(Circle, X)} {c' : C(Circle, Y)}
    (hc : ContMDiff 𝓘(ℝ, ℝ) I ∞ fun u : ℝ => c (Circle.exp u)) (h : ∀ z, c' z = Φ (c z)) {t : ℝ}
    (hΦ : MDifferentiableAt I J Φ (c (Circle.exp t))) :
    circleVelocity J c' t =
      (show E →L[ℝ] E' from mfderiv I J Φ (c (Circle.exp t))) (circleVelocity I c t) := by
  have e : (fun u : ℝ => c' (Circle.exp u)) = Φ ∘ fun u : ℝ => c (Circle.exp u) :=
    funext fun u => h _
  unfold circleVelocity
  rw [e]
  exact DFunLike.congr_fun (mfderiv_comp t hΦ ((hc t).mdifferentiableAt (by simp))) (1 : ℝ)

/-- The velocity of the image of a closed curve is the image of the velocity. -/
theorem circleVelocity_comp {Φ : C(X, Y)} (hΦ : ContMDiff I J ∞ Φ) {c : C(Circle, X)}
    (hc : ContMDiff 𝓘(ℝ, ℝ) I ∞ fun u : ℝ => c (Circle.exp u)) (t : ℝ) :
    circleVelocity J (Φ.comp c) t =
      (show E →L[ℝ] E' from mfderiv I J Φ (c (Circle.exp t))) (circleVelocity I c t) :=
  circleVelocity_congr_comp hc (fun _ => rfl) ((hΦ _).mdifferentiableAt (by simp))

/-- A map that is an injective immersion on a set carries paired curves there to paired
curves. -/
theorem IsPairedCurves.mapOn {g : ℕ} {c : Fin g ⊕ Fin g → C(Circle, X)}
    (hc : IsPairedCurves I c) {Φ : X → Y} {U : Set X} (hU : ∀ x z, c x z ∈ U)
    (hΦ : ∀ x ∈ U, ContMDiffAt I J ∞ Φ x) (hinj : InjOn Φ U)
    (hd : ∀ x ∈ U, Injective (mfderiv I J Φ x)) {c' : Fin g ⊕ Fin g → C(Circle, Y)}
    (h : ∀ x z, c' x z = Φ (c x z)) : IsPairedCurves J c' where
  contMDiff x := fun u => ((hΦ _ (hU x _)).comp u (hc.contMDiff x u)).congr_of_eventuallyEq
    (.of_forall fun u => h x _)
  velocity_ne_zero x t h0 := by
    rw [circleVelocity_congr_comp (hc.contMDiff x) (h x)
      ((hΦ _ (hU x _)).mdifferentiableAt (by simp))] at h0
    exact hc.velocity_ne_zero x t (hd _ (hU x _) (h0.trans (map_zero _).symm))
  injective x z w hzw := hc.injective x (hinj (hU x z) (hU x w) (by rw [← h, ← h, hzw]))
  cross k := by
    obtain ⟨s, t, hst, honly, hli⟩ := hc.cross k
    refine ⟨s, t, by rw [h, h, hst],
      fun z w hzw => honly z w (hinj (hU _ z) (hU _ w) (by rw [← h, ← h, hzw])), ?_⟩
    rw [circleVelocity_congr_comp (hc.contMDiff _) (h _)
        ((hΦ _ (hU _ _)).mdifferentiableAt (by simp)),
      circleVelocity_congr_comp (hc.contMDiff _) (h _)
        ((hΦ _ (hU _ _)).mdifferentiableAt (by simp))]
    set L : E →L[ℝ] E' := mfderiv I J Φ (c (.inl k) (Circle.exp s)) with hL
    have h2 : (show E →L[ℝ] E' from mfderiv I J Φ (c (.inr k) (Circle.exp t))) = L := by
      rw [hL, hst]
    rw [h2]
    have := hli.map' L.toLinearMap (LinearMap.ker_eq_bot.2 (hd _ (hU _ _)))
    rwa [show (L.toLinearMap ∘ ![circleVelocity I (c (.inl k)) s, circleVelocity I (c (.inr k)) t])
        = ![L (circleVelocity I (c (.inl k)) s), L (circleVelocity I (c (.inr k)) t)] from by
      funext i; fin_cases i <;> rfl] at this
  disjoint x y hxy z w hzw :=
    hc.disjoint x y hxy z w (hinj (hU x z) (hU y w) (by rw [← h, ← h, hzw]))

/-- An injective immersion carries paired curves to paired curves. -/
theorem IsPairedCurves.map {g : ℕ} {c : Fin g ⊕ Fin g → C(Circle, X)}
    (hc : IsPairedCurves I c) (Φ : C(X, Y)) (hΦ : ContMDiff I J ∞ Φ) (hinj : Injective Φ)
    (hd : ∀ x, Injective (mfderiv I J Φ x)) : IsPairedCurves J fun x => Φ.comp (c x) :=
  hc.mapOn (Φ := Φ) (U := univ) (fun _ _ => mem_univ _) (fun x _ => hΦ x) hinj.injOn
    (fun x _ => hd x) fun _ _ => rfl

/-- Smooth curves whose images under an injective smooth map are paired curves are paired curves. -/
theorem IsPairedCurves.of_comp {g : ℕ} {c : Fin g ⊕ Fin g → C(Circle, X)}
    (Φ : C(X, Y)) (hΦ : ContMDiff I J ∞ Φ) (hinj : Injective Φ)
    (hsm : ∀ x, ContMDiff 𝓘(ℝ, ℝ) I ∞ fun u : ℝ => c x (Circle.exp u))
    (hc : IsPairedCurves J fun x => Φ.comp (c x)) : IsPairedCurves I c where
  contMDiff := hsm
  velocity_ne_zero x t h := hc.velocity_ne_zero x t (by
    rw [circleVelocity_comp hΦ (hsm x), h, map_zero])
  injective x z w h := hc.injective x (congrArg Φ h)
  cross k := by
    obtain ⟨s, t, h, honly, hli⟩ := hc.cross k
    refine ⟨s, t, hinj h, fun z w hzw => honly z w (congrArg Φ hzw), ?_⟩
    rw [circleVelocity_comp hΦ (hsm _), circleVelocity_comp hΦ (hsm _)] at hli
    set L : E →L[ℝ] E' := mfderiv I J Φ (c (.inl k) (Circle.exp s)) with hL
    have h2 : (show E →L[ℝ] E' from mfderiv I J Φ (c (.inr k) (Circle.exp t))) = L := by
      rw [hL, hinj h]
    rw [h2] at hli
    refine LinearIndependent.of_comp L.toLinearMap ?_
    rwa [show (L.toLinearMap ∘ ![circleVelocity I (c (.inl k)) s, circleVelocity I (c (.inr k)) t])
        = ![L (circleVelocity I (c (.inl k)) s), L (circleVelocity I (c (.inr k)) t)] from by
      funext i; fin_cases i <;> rfl]
  disjoint x y hxy z w h := hc.disjoint x y hxy z w (congrArg Φ h)

/-- The velocity of a reversed closed curve. -/
theorem circleVelocity_inv {c c' : C(Circle, X)}
    (hc : ContMDiff 𝓘(ℝ, ℝ) I ∞ fun u : ℝ => c (Circle.exp u))
    (h : ∀ z, c' z = c z⁻¹) (t : ℝ) :
    circleVelocity I c' t = -circleVelocity I c (-t) := by
  have e : (fun u : ℝ => c' (Circle.exp u)) = (fun u : ℝ => c (Circle.exp u)) ∘ Neg.neg := by
    funext u
    rw [h, comp_apply, Circle.exp_neg]
  have hn : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (Neg.neg : ℝ → ℝ) t :=
    differentiableAt_id.neg.mdifferentiableAt
  unfold circleVelocity
  rw [e, mfderiv_comp t ((hc (-t)).mdifferentiableAt (by simp)) hn, mfderiv_eq_fderiv]
  show (show ℝ →L[ℝ] E from mfderiv 𝓘(ℝ, ℝ) I (fun u : ℝ => c (Circle.exp u)) (-t))
    (fderiv ℝ (fun u : ℝ => -u) t 1) = _
  rw [fderiv_fun_neg, fderiv_fun_id, neg_apply, ContinuousLinearMap.id_apply, map_neg]

/-- Reversing some of the curves keeps paired curves paired. -/
theorem IsPairedCurves.of_inv {g : ℕ} {c c' : Fin g ⊕ Fin g → C(Circle, X)}
    (hc : IsPairedCurves I c) (h : ∀ x, c' x = c x ∨ ∀ z, c' x z = c x z⁻¹) :
    IsPairedCurves I c' := by
  have key : ∀ x, ∀ t : ℝ, ∃ e : ℝ,
      c x (Circle.exp t) = c' x (Circle.exp e) ∧
      (∀ z, c' x z = c x (Circle.exp t) → z = Circle.exp e) ∧
      (circleVelocity I (c' x) e = circleVelocity I (c x) t ∨
        circleVelocity I (c' x) e = -circleVelocity I (c x) t) := by
    intro x t
    rcases h x with hx | hx
    · exact ⟨t, by rw [hx], fun z hz => hc.injective x (by rwa [hx] at hz),
        Or.inl (by rw [hx])⟩
    · refine ⟨-t, ?_, fun z hz => ?_, Or.inr ?_⟩
      · rw [hx, Circle.exp_neg, inv_inv]
      · rw [hx] at hz
        rw [Circle.exp_neg, ← hc.injective x hz, inv_inv]
      · rw [circleVelocity_inv (hc.contMDiff x) hx, neg_neg]
  have hval : ∀ x z, ∃ w, c' x z = c x w := fun x z => (h x).elim
    (fun hx => ⟨z, by rw [hx]⟩) fun hx => ⟨z⁻¹, hx z⟩
  refine ⟨fun x => ?_, fun x t => ?_, fun x => ?_, fun k => ?_, fun x y hxy z w hzw => ?_⟩
  · rcases h x with hx | hx
    · rw [hx]
      exact hc.contMDiff x
    · refine ((hc.contMDiff x).comp (contMDiff_iff_contDiff.2 contDiff_id.neg)).congr fun u => ?_
      rw [hx]
      simp [Circle.exp_neg]
  · rcases h x with hx | hx
    · rw [hx]
      exact hc.velocity_ne_zero x t
    · rw [circleVelocity_inv (hc.contMDiff x) hx, neg_ne_zero]
      exact hc.velocity_ne_zero x _
  · rcases h x with hx | hx
    · rw [hx]
      exact hc.injective x
    · intro z w hzw
      rw [hx, hx] at hzw
      exact inv_injective (hc.injective x hzw)
  · obtain ⟨s, t, hst, honly, hli⟩ := hc.cross k
    obtain ⟨s', hs, hs', hvs⟩ := key (.inl k) s
    obtain ⟨t', ht, ht', hvt⟩ := key (.inr k) t
    refine ⟨s', t', by rw [← hs, ← ht, hst], fun z w hzw => ?_, ?_⟩
    · obtain ⟨z', hz⟩ := hval (.inl k) z
      obtain ⟨w', hw⟩ := hval (.inr k) w
      obtain ⟨rfl, rfl⟩ := honly z' w' (by rw [← hz, hzw, hw])
      exact ⟨hs' z hz, ht' w hw⟩
    · rw [LinearIndependent.pair_iff] at hli ⊢
      intro a b hab
      rcases hvs with hvs | hvs <;> rcases hvt with hvt | hvt <;> rw [hvs, hvt] at hab
      · exact hli a b hab
      · simpa using hli a (-b) (by simpa using hab)
      · simpa using hli (-a) b (by simpa using hab)
      · simpa using hli (-a) (-b) (by simpa using hab)
  · obtain ⟨z', hz⟩ := hval x z
    obtain ⟨w', hw⟩ := hval y w
    exact hc.disjoint x y hxy z' w' (by rw [← hz, hzw, hw])

end Surface
