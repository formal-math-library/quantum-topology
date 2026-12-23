import Canon.Other.Proofs.Lemmas.Manifold.InverseFunction
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.IntegralCurve.Basic
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.RingTheory.Finiteness.Prod

/-!
# Nudging a manifold along a flow

Moving each point along the orbits of a flow for a time given by a bounded function is a
diffeomorphism as soon as the function grows along the orbits by less than one per unit of time.
So a small function is added to a height by moving points up and down.

## Main results

* `Canon.exists_diffeomorph_nudge`
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {v : (x : M) → TangentSpace I x} {Φ : ℝ → M → M}

/-- The derivative of a function along a field of tangent vectors. -/
def fieldDeriv (δ : M → ℝ) (v : (x : M) → TangentSpace I x) (x : M) : ℝ :=
  mfderiv I 𝓘(ℝ, ℝ) δ x (v x)

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] in
/-- A function along an orbit run backwards. -/
theorem hasDerivAt_comp_flow_neg (hint : ∀ x, IsMIntegralCurve (fun t => Φ t x) v) {δ : M → ℝ}
    (hδ : ContMDiff I 𝓘(ℝ, ℝ) ∞ δ) (x : M) (t : ℝ) :
    HasDerivAt (fun s => δ (Φ (-s) x)) (-fieldDeriv δ v (Φ (-t) x)) t := by
  have h1 := ((hδ.mdifferentiableAt (x := Φ (-t) x) (by simp)).hasMFDerivAt.comp (-t)
    (hint x (-t)))
  have h2 : HasFDerivAt (δ ∘ fun s => Φ s x)
      ((fieldDeriv δ v (Φ (-t) x)) • (1 : ℝ →L[ℝ] ℝ)) (-t) := by
    refine hasMFDerivAt_iff_hasFDerivAt.1 (h1.congr_mfderiv ?_)
    refine ContinuousLinearMap.ext_ring ?_
    show mfderiv I 𝓘(ℝ, ℝ) δ (Φ (-t) x) ((1 : ℝ) • v (Φ (-t) x)) = _ * (1 : ℝ)
    exact (congrArg _ (one_smul ℝ _)).trans (mul_one (fieldDeriv δ v (Φ (-t) x))).symm
  have h3 := h2.comp_hasDerivAt t (hasDerivAt_neg t)
  simpa [Function.comp_def] using h3

/-- Moving points along a flow for a time given by a bounded function that grows along the orbits
at a rate below one is a diffeomorphism. -/
theorem exists_diffeomorph_nudge (hΦ : ContMDiff (𝓘(ℝ).prod I) I ∞ fun p : ℝ × M => Φ p.1 p.2)
    (h0 : ∀ x, Φ 0 x = x) (hadd : ∀ s t x, Φ (s + t) x = Φ s (Φ t x))
    (hint : ∀ x, IsMIntegralCurve (fun t => Φ t x) v) {δ : M → ℝ}
    (hδ : ContMDiff I 𝓘(ℝ, ℝ) ∞ δ) {B : ℝ} (hB : ∀ x, |δ x| ≤ B)
    (hv : ∀ x, |fieldDeriv δ v x| < 1) :
    ∃ Θ : M ≃ₘ⟮I, I⟯ M, ∀ x, Θ x = Φ (δ x) x := by
  have hback : ∀ t x, Φ (-t) (Φ t x) = x := fun t x => by rw [← hadd, neg_add_cancel, h0]
  have hforw : ∀ t x, Φ t (Φ (-t) x) = x := fun t x => by rw [← hadd, add_neg_cancel, h0]
  rcases isEmpty_or_nonempty M with _ | _
  · exact ⟨Diffeomorph.refl I M ∞, fun x => isEmptyElim x⟩
  -- the time of arrival
  let P : ℝ × M → ℝ × M := fun p => (p.1 - δ (Φ (-p.1) p.2), p.2)
  have hP : ContMDiff (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) ∞ P :=
    ((contMDiff_fst (I := 𝓘(ℝ)) (J := I)).sub
      (hδ.comp (hΦ.comp (contMDiff_fst.neg.prodMk contMDiff_snd)))).prodMk
      contMDiff_snd
  have hfib : ∀ x t, ∃ r : ℝ, 0 < r ∧ HasDerivAt (fun s => (P (s, x)).1) r t := fun x t => by
    refine ⟨_, ?_, (hasDerivAt_id t).sub (hasDerivAt_comp_flow_neg hint hδ x t)⟩
    have := abs_lt.1 (hv (Φ (-t) x))
    show (0 : ℝ) < 1 - -_
    linarith [this.1]
  have hmono : ∀ x, StrictMono fun s => (P (s, x)).1 := fun x =>
    strictMono_of_deriv_pos fun t => by
      obtain ⟨r, hr, hd⟩ := hfib x t
      rwa [hd.deriv]
  have hinj : Injective P := fun ⟨s, x⟩ ⟨t, y⟩ h => by
    obtain rfl : x = y := congrArg Prod.snd h
    exact Prod.ext ((hmono x).injective (congrArg Prod.fst h)) rfl
  have hsurj : Surjective P := fun ⟨c, y⟩ => by
    obtain ⟨t, ht⟩ :=
      intermediate_value_univ (c - B - 1) (c + B + 1)
        ((hP.continuous.comp (continuous_id.prodMk continuous_const)).fst)
        (show c ∈ Icc _ _ from ⟨by
          have := abs_le.1 (hB (Φ (-(c - B - 1)) y))
          simp only [P, comp_apply, id]
          linarith [this.1], by
          have := abs_le.1 (hB (Φ (-(c + B + 1)) y))
          simp only [P, comp_apply, id]
          linarith [this.2]⟩)
    exact ⟨(t, y), Prod.ext ht rfl⟩
  have hbij : ∀ p, Bijective (mfderiv (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) P p) := fun ⟨t, x⟩ => by
    have hd := hP.mdifferentiableAt (x := (t, x)) (by simp)
    set D := mfderiv (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) P (t, x)
    have hsnd : ∀ w : ℝ × E, (D w : ℝ × E).2 = w.2 := fun w => by
      have h1 := (hasMFDerivAt_snd (I := 𝓘(ℝ)) (I' := I) (P (t, x))).comp (t, x) hd.hasMFDerivAt
      exact DFunLike.congr_fun (hasMFDerivAt_unique h1
        (hasMFDerivAt_snd (I := 𝓘(ℝ)) (I' := I) (t, x))) w
    have hfst : ∃ r : ℝ, 0 < r ∧ ∀ a : ℝ, (D (a, (0 : E)) : ℝ × E).1 = a * r := by
      obtain ⟨r, hr, hr'⟩ := hfib x t
      refine ⟨r, hr, fun a => ?_⟩
      have h1 := ((hasMFDerivAt_fst (I := 𝓘(ℝ)) (I' := I) (P (t, x))).comp (t, x)
        hd.hasMFDerivAt).comp t ((hasMFDerivAt_id (I := 𝓘(ℝ)) t).prodMk
          (hasMFDerivAt_const (I := 𝓘(ℝ)) (I' := I) x t))
      exact (DFunLike.congr_fun (hasMFDerivAt_unique h1 hr'.hasFDerivAt.hasMFDerivAt) a).trans rfl
    have hker : ∀ w : ℝ × E, D w = 0 → w = 0 := fun ⟨a, b⟩ hw => by
      obtain ⟨r, hr, hr'⟩ := hfst
      obtain rfl : b = 0 := (hsnd (a, b)).symm.trans (congrArg (fun z : ℝ × E => z.2) hw)
      have := (hr' a).symm.trans (congrArg (fun z : ℝ × E => z.1) hw)
      exact Prod.ext ((mul_eq_zero.1 this).resolve_right hr.ne') rfl
    have hD : Injective D := (injective_iff_map_eq_zero _).2 hker
    let D' : ℝ × E →L[ℝ] ℝ × E := D
    have h2 : Surjective D'.toLinearMap := LinearMap.surjective_of_injective hD
    exact ⟨hD, h2⟩
  have hPinv : ContMDiff (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) ∞ (invFunOn P univ) := fun q => by
    obtain ⟨p, rfl⟩ := hsurj q
    exact (map_nhds_and_contMDiffAt_invFunOn isOpen_univ hP.contMDiffOn hinj.injOn (mem_univ p)
      (hbij p)).2
  let τ : M → ℝ := fun y => (invFunOn P univ (0, y)).1
  have hτ : ∀ y, δ (Φ (-τ y) y) = τ y := fun y => by
    have h1 := invFunOn_eq (s := univ) (f := P) (b := ((0 : ℝ), y))
      ⟨(hsurj (0, y)).choose, mem_univ _, (hsurj (0, y)).choose_spec⟩
    have h2 : (invFunOn P univ (0, y)).2 = y := congrArg Prod.snd h1
    have h3 := congrArg Prod.fst h1
    simp only [P, h2] at h3
    exact (sub_eq_zero.1 h3).symm
  refine ⟨⟨⟨fun x => Φ (δ x) x, fun y => Φ (-τ y) y, fun x => ?_, fun y => ?_⟩,
    hΦ.comp (hδ.prodMk contMDiff_id), hΦ.comp ((ContMDiff.neg ?_).prodMk contMDiff_id)⟩,
    fun x => rfl⟩
  · have h1 : τ (Φ (δ x) x) = δ x := (hmono (Φ (δ x) x)).injective <| by
      simp only [P, hτ, hback, sub_self]
    simp only [h1, hback]
  · simp only [hτ, hforw]
  · exact contMDiff_fst.comp (hPinv.comp (contMDiff_const.prodMk contMDiff_id))

end Canon
