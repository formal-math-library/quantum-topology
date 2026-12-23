import Canon.Lemmas.LanglandsStatement.Satake.LoopPointCharts
import Canon.Lemmas.RingTheory.Graded.EpimorphismGenerators
import Canon.Lemmas.RingTheory.MvPolynomial.WeightedScaling
import Mathlib.AlgebraicGeometry.Morphisms.Immersion

/-!
# Contracted affine spaces are immersed

Let a map from an affine space to a scheme multiply the coordinates of some chart by powers when the
variables are multiplied by powers.  If maps to the affine space are determined by their
compositions with the map, then it is an immersion.

## Main results

* `AlgebraicGeometry.isImmersion_of_scaling`
-/

universe u

open CategoryTheory MvPolynomial

namespace AlgebraicGeometry

variable {k : Type u} [Field k] {n : ℕ} {τ : Type u} {Y : Scheme.{u}}

/-- A map of affine spaces in coordinates. -/
theorem map_pointToPoint (θ : MvPolynomial τ k →ₐ[k] MvPolynomial (Fin n) k) (a : Fin n → k) :
    Spec.map (CommRingCat.ofHom θ.toRingHom) (pointToPoint a) =
      pointToPoint fun i => eval a (θ (X i)) := by
  refine PrimeSpectrum.ext (Ideal.ext fun f => ?_)
  change θ f ∈ vanishingIdeal k {a} ↔ f ∈ vanishingIdeal k {_}
  have h : (aeval a).comp θ = aeval fun i => eval a (θ (X i)) := algHom_ext fun i => by
    simp [aeval_eq_eval]
  rw [mem_vanishingIdeal_singleton_iff, mem_vanishingIdeal_singleton_iff, ← h, AlgHom.comp_apply]

/-- **Contracted affine spaces are immersed.** -/
theorem isImmersion_of_scaling [IsAlgClosed k] {p : Y ⟶ Spec (.of k)}
    {c : Spec (.of (MvPolynomial τ k)) ⟶ Y} [IsOpenImmersion c]
    (hc : c ≫ p = Spec.map (CommRingCat.ofHom (algebraMap k (MvPolynomial τ k))))
    {f : Spec (.of (MvPolynomial (Fin n) k)) ⟶ Y}
    (hf : f ≫ p = Spec.map (CommRingCat.ofHom (algebraMap k (MvPolynomial (Fin n) k))))
    {w : Fin n → ℕ} (hw : ∀ v, w v ≠ 0) {m : τ → ℕ}
    (h : ∀ a : Fin n → k, ∃ y : τ → k, ∀ r : k, r ≠ 0 →
      f (pointToPoint fun v => r ^ w v * a v) = c (pointToPoint fun i => r ^ m i * y i))
    (hm : ∀ (R : Type u) [CommRing R] [Algebra k R] (φ ψ : MvPolynomial (Fin n) k →ₐ[k] R),
      Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ f =
        Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ f → φ = ψ) : IsImmersion f := by
  choose y hy using h
  have hy₁ (a : Fin n → k) : f (pointToPoint a) = c (pointToPoint (y a)) := by
    simpa using hy a 1 one_ne_zero
  -- the affine space lies in the chart
  have hr : Set.range f ⊆ Set.range c := by
    have : IsJacobsonRing (MvPolynomial (Fin n) k) := isJacobsonRing_of_finiteType (A := k)
    have : JacobsonSpace (Spec (.of (MvPolynomial (Fin n) k))) :=
      inferInstanceAs (JacobsonSpace (PrimeSpectrum (MvPolynomial (Fin n) k)))
    have hZ : IsClosed (f ⁻¹' (Set.range c)ᶜ) :=
      (c.opensRange.isOpen.preimage f.continuous).isClosed_compl
    rintro _ ⟨x, rfl⟩
    by_contra hx
    obtain ⟨z, hz, hz'⟩ := nonempty_inter_closedPoints ⟨x, hx⟩ hZ.isLocallyClosed
    obtain ⟨a, ha⟩ := isMaximal_iff_eq_vanishingIdeal_singleton.1
      ((PrimeSpectrum.isClosed_singleton_iff_isMaximal z).1 hz')
    have hza : z = pointToPoint a := PrimeSpectrum.ext ha
    exact hz (hza ▸ hy₁ a ▸ ⟨_, rfl⟩)
  let g := IsOpenImmersion.lift c f hr
  have hg : g ≫ c = f := IsOpenImmersion.lift_fac c f hr
  let θ : MvPolynomial τ k →ₐ[k] MvPolynomial (Fin n) k :=
    { (Spec.preimage g).hom with
      commutes' := fun r => by
        have e : CommRingCat.ofHom (algebraMap k (MvPolynomial τ k)) ≫ Spec.preimage g =
            CommRingCat.ofHom (algebraMap k (MvPolynomial (Fin n) k)) := Spec.map_injective (by
          rw [Spec.map_comp, Spec.map_preimage, ← hc, ← Category.assoc, hg, hf])
        exact congrArg (fun q => q.hom r) e }
  have hθ : Spec.map (CommRingCat.ofHom θ.toRingHom) = g := Spec.map_preimage g
  -- the coordinates
  have hci : Function.Injective fun a : τ → k => c (pointToPoint a) :=
    c.isOpenEmbedding.injective.comp pointToPoint_injective
  have hθy (a : Fin n → k) : (fun i => eval a (θ (X i))) = y a := hci (by
    dsimp only
    rw [← hy₁, ← map_pointToPoint, hθ, ← hg]
    rfl)
  have hθm (i : τ) : IsWeightedHomogeneous w (θ (X i)) (m i) :=
    isWeightedHomogeneous_of_eval fun r hr a => (congrFun (hθy _) i).trans <|
      (congrFun (hci ((hy₁ _).symm.trans (hy a r hr))) i).trans
        (congrArg (r ^ m i * ·) (congrFun (hθy a) i).symm)
  have hs : Function.Surjective θ := by
    let _ := weightedGradedAlgebra k w
    have key : Algebra.adjoin k (Set.range fun i => θ (X i)) = ⊤ := by
      refine GradedAlgebra.adjoin_eq_top_of_forall_algHom_eq (weightedHomogeneousSubmodule k w)
        (fun q hq => Submodule.mem_one.2 ⟨coeff 0 q, ?_⟩) ?_ fun R _ _ φ ψ h => hm R φ ψ ?_
      · exact (weightedHomogeneousComponent_zero q hw).symm.trans
          (IsWeightedHomogeneous.weightedHomogeneousComponent_same hq)
      · rintro _ ⟨i, rfl⟩
        exact ⟨m i, hθm i⟩
      · have e : φ.comp θ = ψ.comp θ := algHom_ext fun i => h ⟨i, rfl⟩
        have e' (φ : MvPolynomial (Fin n) k →ₐ[k] R) :
            Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ f =
              Spec.map (CommRingCat.ofHom (φ.comp θ).toRingHom) ≫ c := by
          rw [← hg, ← hθ, ← Category.assoc, ← Spec.map_comp]
          rfl
        rw [e', e', e]
    intro q
    have hq : q ∈ Algebra.adjoin k (Set.range fun i => θ (X i)) := key ▸ Algebra.mem_top
    rw [Algebra.adjoin_range_eq_range_aeval] at hq
    obtain ⟨r, hr⟩ := hq
    exact ⟨r, (DFunLike.congr_fun (aeval_unique θ) r).trans hr⟩
  have : IsClosedImmersion g := hθ ▸ IsClosedImmersion.spec_of_surjective _ hs
  rw [← hg]
  infer_instance

end AlgebraicGeometry
