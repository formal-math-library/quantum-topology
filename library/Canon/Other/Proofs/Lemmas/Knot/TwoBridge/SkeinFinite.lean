import Canon.Other.Proofs.Lemmas.Knot.TwoBridge.PlatMeridian
import Canon.Other.Proofs.Lemmas.Skein.FourPuncturedSphere.Reduction
import Mathlib.Algebra.Polynomial.Module.AEval
import Mathlib.RingTheory.Finiteness.Basic

/-!
# The skein module of a plat over the polynomials in a meridian

The two puncture loops of the right side act on the complement of a plat as the meridian, so
skeins that span the upper handlebody over these loops, modulo skeins that die in the complement
of the plat, give skeins that span the complement over the polynomials in the meridian.

## Main results

* `Canon.PlatModel.span_image_eq_top_of_intertwines`
* `Canon.PlatModel.finite_aeval_meridian`
-/

noncomputable section

open Set Function MulOpposite
open scoped Manifold ContDiff
open Canon.Skein.FourPuncturedSphere (holeLoop)

namespace Canon.PlatModel

/-- If a surjection turns each of some operators into one operator `X`, elements that span over
the algebra of the former, up to the kernel, give elements that span over the polynomials in
`X`. -/
lemma span_image_eq_top_of_intertwines {R S M : Type*} [CommRing R] [AddCommGroup S] [Module R S]
    [AddCommGroup M] [Module R M] {π : S →ₗ[R] M} (hπ : Surjective π) (X : M →ₗ[R] M)
    {G : Set (Module.End R S)} (hG : ∀ g ∈ G, ∀ s, π (g s) = X (π s))
    {Λ : Subalgebra R (Module.End R S)} (hΛ : Λ ≤ Algebra.adjoin R G) (S₀ : Set S)
    (N : Submodule Λ S) (hN : ∀ s ∈ N, π s = 0) (hspan : Submodule.span Λ S₀ ⊔ N = ⊤) :
    Submodule.span (Polynomial R) (Module.AEval'.of X '' (π '' S₀)) = ⊤ := by
  have hpoly : ∀ k ∈ Algebra.adjoin R G,
      ∃ p : Polynomial R, ∀ s, π (k s) = Polynomial.aeval X p (π s) := by
    intro k hk
    induction hk using Algebra.adjoin_induction with
    | mem x hx => exact ⟨Polynomial.X, fun s => by rw [Polynomial.aeval_X]; exact hG x hx s⟩
    | algebraMap r => exact ⟨Polynomial.C r, fun s => by simp⟩
    | add a b _ _ ha hb =>
      obtain ⟨p, hp⟩ := ha
      obtain ⟨q, hq⟩ := hb
      exact ⟨p + q, fun s => by simp [hp, hq]⟩
    | mul a b _ _ ha hb =>
      obtain ⟨p, hp⟩ := ha
      obtain ⟨q, hq⟩ := hb
      exact ⟨p * q, fun s => by simp [hp, hq]⟩
  set T := Submodule.span (Polynomial R) (Module.AEval'.of X '' (π '' S₀))
  refine eq_top_iff.2 fun y _ => ?_
  obtain ⟨s, hs⟩ := hπ ((Module.AEval'.of X).symm y)
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 (hspan.ge (Submodule.mem_top (x := s)))
  rw [map_add, hN b hb, add_zero, LinearEquiv.eq_symm_apply] at hs
  rw [← hs]
  clear hs
  induction ha using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span (mem_image_of_mem _ (mem_image_of_mem _ hx))
  | zero => rw [map_zero, map_zero]; exact zero_mem _
  | add x z _ _ hx hz => rw [map_add, map_add]; exact add_mem hx hz
  | smul k x _ hx =>
    obtain ⟨p, hp⟩ := hpoly k (hΛ k.2)
    rw [show π (k • x) = π ((k : Module.End R _) x) from rfl, hp]
    exact (Module.AEval.of_aeval_smul (a := X) p (π x)).symm ▸ T.smul_mem p hx

variable {f : (ℝ × ℝ) ≃ₘ[ℝ] (ℝ × ℝ)} {K : Knot} (hf : f '' endPoints = endPoints)
  (hK : K.1.image = platSet f)
variable {R : Type*} [CommRing R] {A : Rˣ}
  (X : SkeinModule K.complementOrientation R A →ₗ[R] SkeinModule K.complementOrientation R A)
  (hX : ∀ L U, K.IsMeridianExtension L U →
    X (SkeinModule.mk _ R A L) = SkeinModule.mk _ R A U)

open Canon.Skein (SlopeTriangle Reaches)
open Canon.Skein.SlopeTriangle (IsTriangle)
open Canon.Skein.Closure (sn cn)
open Canon.Skein.FourPuncturedSphere (pairLoop outerLoop)

include hf hK hX in
/-- If a curve of height `b` reached from the base triangle lies over the image under the plat
diffeomorphism of the circle of radius `8 / 5` about `(0, -1)`, the skein module of the complement
of the plat is finitely generated over the polynomials in the meridian, by `b` skeins. -/
theorem finite_aeval_meridian (hdet : ∀ p, 0 < LinearMap.det (fderiv ℝ f p).toLinearMap)
    {T₀ T : SlopeTriangle (SkeinAlgebra Skein.FourPuncturedSphere.orientation R A)}
    (hT₀ : IsTriangle (A ^ 2) T₀) (hG : T₀.1.elem = (pairLoop 0).skein _ R A)
    (hY : T₀.2.1.elem = (pairLoop 1).skein _ R A)
    {g : SimpleClosedCurve 𝓘(ℝ, ℝ × ℝ) fourPuncturedPlane}
    (hg : ∀ t, (g t : ℝ × ℝ) = (5 / 4 * cn t, 5 / 4 * cn t + 1 / 2 * sn t))
    (hZ : inclusionHom R A T₀.2.2.elem = g.skein planarOrientation R A)
    (hc₀ : T₀.1.const = outerLoop.skein _ R A * (holeLoop 2).skein _ R A +
      (holeLoop 0).skein _ R A * (holeLoop 1).skein _ R A)
    (hc₁ : T₀.2.1.const = outerLoop.skein _ R A * (holeLoop 0).skein _ R A +
      (holeLoop 1).skein _ R A * (holeLoop 2).skein _ R A)
    (hc₂ : T₀.2.2.const = outerLoop.skein _ R A * (holeLoop 1).skein _ R A +
      (holeLoop 0).skein _ R A * (holeLoop 2).skein _ R A)
    (hform₀ : T₀.1.form = (1, 0, 0)) (hform₁ : T₀.2.1.form = (0, 0, 1))
    (hform₂ : T₀.2.2.form = (1, 1, 1))
    (hT : Reaches (A ^ 2) T₀ T) {b : ℕ} (hb : 0 < b) (hform : T.1.form.2.2 = (b : ℤ) ^ 2)
    (δ : SimpleClosedCurve 𝓘(ℝ, ℝ × ℝ) fourPuncturedPlane)
    (hδ : (range fun t => (δ t : ℝ × ℝ)) = range fun t =>
      f (8 / 5 * Real.cos (2 * Real.pi * t), -1 + 8 / 5 * Real.sin (2 * Real.pi * t)))
    (hδT : inclusionHom R A T.1.elem = δ.skein planarOrientation R A) :
    Module.Finite (Polynomial R) (Module.AEval' X) := by
  set π := platProjection hf hK R A
  let c : R := -((A : R) ^ 2 + (↑A⁻¹ : R) ^ 2)
  let D := meridianAction R A (op T.1.elem) - algebraMap R _ c
  have hact : ∀ v, π (markedAction R A (op T.1.elem) v) = c • π v := fun v => by
    rw [markedAction_apply, hδT]
    exact platProjection_collarAction_skein hf hK R A hdet δ hδ v
  have hD : ∀ v, D v = markedAction R A (op T.1.elem) v -
      algebraMap R (meridianAlgebra R A) c • v := fun v => rfl
  have hker : ∀ s ∈ LinearMap.range D, π s = 0 := by
    rintro _ ⟨v, rfl⟩
    rw [hD, algebraMap_smul, π.map_sub, hact, π.map_smul, sub_self]
  have hspan := span_image_eq_top_of_intertwines (surjective_platProjection hf hK R A) X
    (fun k hk s => ?_) (Λ := meridianAlgebra R A) le_rfl _ _ hker
    (span_pow_sup_eq_top hT₀ hG hY hg hZ hc₀ hc₁ hc₂ hform₀ hform₁ hform₂ hT hb hform
      (algebraMap R _ c) (LinearMap.range D) fun v => ⟨v, hD v⟩)
  · exact ⟨Submodule.fg_def.2 ⟨_, (((finite_Iio b).image _).image _).image _, hspan⟩⟩
  · rcases hk with hk | hk <;> rw [hk]
    exacts [platProjection_markedAction_holeLoop hf hK X hX 1 s,
      platProjection_markedAction_holeLoop hf hK X hX 2 s]

end Canon.PlatModel

end
