/-
Degrees of fillings under isotopy, change of the tube, and the reversed mirror image.
-/
import Canon.Lemmas.TopologicalTheories.Rank.Combination.SphereDegree
import Canon.Lemmas.Knot.ClaspCurve
import Canon.Lemmas.Knot.SmoothIsotopyExtension
import Canon.Lemmas.Knot.Solvable.ZeroSurgeryUnique
import Canon.Lemmas.Knot.SphereReflection
import Canon.Lemmas.Knot.TubeCone
import Canon.Lemmas.Manifold.Orientation.DiffeomorphFamily
import Mathlib.Analysis.Complex.Isometry

/-!
# Moving fillings between tubes

A filling of the zero surgery of one tube is one for a second tube as soon as the surgeries
correspond.  Zero-framed tubes of isotopic knots correspond with the same degree, and a tube of
the reversed mirror image corresponds with the opposite degree.

## Main results

* `FarTopology.Rank.moves_of_isotopic`, `FarTopology.Rank.moves_mirrorReverse`.
-/

open CategoryTheory AlgebraicTopology Set Knot
open Knot.CappedTube (Sphere₃)
open scoped Manifold ComplexConjugate

noncomputable section

namespace FarTopology.Rank

variable {K K' K'' : Link (𝓡 3) Sphere₃ 1} {T : Tube K} {T' : Tube K'} {T'' : Tube K''}
  {zS : singularChain Sphere₃ 3} {c c' : ℤ}

/-- The surgery of `T'` is that of `T`, so that the degrees of fillings get multiplied by `c`. -/
def Moves (zS : singularChain Sphere₃ 3) (c : ℤ) (T : Tube K) (T' : Tube K') : Prop :=
  ∃ H : T'.ZeroSurgerySpace ≃ₜ T.ZeroSurgerySpace, ∀ (W : Type) [TopologicalSpace W]
    (i : C(T.ZeroSurgerySpace, W)) (z : singularChain W 4) (d : ℤ),
    HasSphereDegree T zS i z d →
      HasSphereDegree T' zS (i.comp (H : C(T'.ZeroSurgerySpace, T.ZeroSurgerySpace))) z (d * c)

/-- Moves compose. -/
theorem Moves.trans (h : Moves zS c T T') (h' : Moves zS c' T' T'') :
    Moves zS (c * c') T T'' := by
  obtain ⟨H, hH⟩ := h
  obtain ⟨H', hH'⟩ := h'
  refine ⟨H'.trans H, fun W _ i z d hd => ?_⟩
  have e : i.comp ((H'.trans H : T''.ZeroSurgerySpace ≃ₜ T.ZeroSurgerySpace) :
      C(T''.ZeroSurgerySpace, T.ZeroSurgerySpace)) =
      (i.comp (H : C(T'.ZeroSurgerySpace, T.ZeroSurgerySpace))).comp
        (H' : C(T''.ZeroSurgerySpace, T'.ZeroSurgerySpace)) := ContinuousMap.ext fun _ => rfl
  rw [← mul_assoc, e]
  exact hH' W (i.comp (H : C(T'.ZeroSurgerySpace, T.ZeroSurgerySpace))) z (d * c) (hH W i z d hd)

/-- A diffeomorphism of the sphere that carries a tube to another, reparametrised by isometries,
moves the fillings. -/
theorem moves_of_diffeomorph
    (hS : Manifold.IsFundamentalCycle (Manifold.sphereOrientation 3) zS)
    (F : Sphere₃ ≃ₘ^(⊤ : ℕ∞)⟮𝓡 3, 𝓡 3⟯ Sphere₃)
    (hF : c = 1 ∧ (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) F ∨
      c = -1 ∧ (Manifold.sphereOrientation 3).Preserves (-Manifold.sphereOrientation 3) F)
    (σ : ℝ → ℝ) (hσ : Function.Surjective σ) (L₁ L₂ : ℂ ≃ₗᵢ[ℝ] ℂ)
    (hL₁ : ∀ t : ℝ, L₁ (Complex.exp (t * Complex.I)) = Complex.exp (σ t * Complex.I))
    (happ : ∀ (t : ℝ) (w : ℂ), ‖w‖ ≤ 1 → F (T 0 (t, w)) = T' 0 (σ t, L₂ w)) :
    Moves zS c T T' := by
  obtain ⟨H, hh, hH⟩ := exists_surgery_homeomorph T T' F.toHomeomorph σ hσ L₁ L₂ hL₁ happ
  exact ⟨H.symm, fun W _ i z d hd => hd.of_surgery_map hS ⟨F, F.continuous⟩ F.injective hh H hH
    (homologousRel_push_sphereCycle hS F hF)⟩

/-- The conjugate tube has the same fillings. -/
theorem moves_conj (hS : Manifold.IsFundamentalCycle (Manifold.sphereOrientation 3) zS)
    (T : Tube K) : Moves zS 1 T T.conj ∧ Moves zS 1 T.conj T := by
  constructor <;>
    refine moves_of_diffeomorph hS (Diffeomorph.refl (𝓡 3) Sphere₃ (⊤ : ℕ∞))
      (Or.inl ⟨rfl, Manifold.Orientation.preserves_diffeomorph_refl _⟩) id Function.surjective_id
      (LinearIsometryEquiv.refl ℝ ℂ)
      Complex.conjLIE (fun _ => rfl) fun t w _ => ?_
  · simp
  · simp

/-- A tube of the same zero surgeries that keeps the orientation and is unlinked. -/
theorem exists_moves_preservesOrientation
    (hS : Manifold.IsFundamentalCycle (Manifold.sphereOrientation 3) zS) (hT : T.IsZeroFramed) :
    ∃ A : Tube K, A.PreservesOrientation (Manifold.sphereOrientation 3) ∧
      (∀ i, (A.corePair i).sphereLinkingNumber 0 1 = 0) ∧ Moves zS 1 T A ∧ Moves zS 1 A T := by
  have hlink : ∀ {A : Tube K}, A.IsZeroFramed →
      ∀ i, (A.corePair i).sphereLinkingNumber 0 1 = 0 := fun {A} hA i =>
    (A.abelianization_parallel_eq_one_iff i (A.parallelLoop i) fun _ => rfl).1 (hA i)
  obtain ⟨ε, hε, -, hm, -⟩ := T.exists_sign_frameDet_sphereLinkingNumber 0
  rcases hε with rfl | rfl
  · refine ⟨T, ?_, hlink hT, ?_, ?_⟩
    · rw [Tube.preservesOrientation_sphere_iff_sphereLinkingNumber_meridianPair]
      intro i
      rw [Subsingleton.elim i 0, hm]
    all_goals exact one_mul (1 : ℤ) ▸ (moves_conj hS T).1.trans (moves_conj hS T).2
  · refine ⟨T.conj, ?_, hlink ((Tube.isZeroFramed_conj_iff T).2 hT), moves_conj hS T⟩
    rw [Tube.preservesOrientation_sphere_iff_sphereLinkingNumber_meridianPair]
    intro i
    rw [Subsingleton.elim i 0, Tube.meridianPair_conj, Link.sphereLinkingNumber_reorient, hm]
    simp

/-- Two zero-framed tubes of one knot have the same fillings. -/
theorem moves_of_isZeroFramed
    (hS : Manifold.IsFundamentalCycle (Manifold.sphereOrientation 3) zS) {T T' : Tube K}
    (hT : T.IsZeroFramed) (hT' : T'.IsZeroFramed) : Moves zS 1 T T' := by
  obtain ⟨A, hA, hA0, hTA, -⟩ := exists_moves_preservesOrientation hS hT
  obtain ⟨B, hB, hB0, -, hBT⟩ := exists_moves_preservesOrientation hS hT'
  obtain ⟨Ξ, hΞo, hΞ⟩ :=
    A.exists_diffeomorph_of_sphereLinkingNumber_eq B hA hB fun i => by rw [hA0, hB0]
  have h := moves_of_diffeomorph hS Ξ (Or.inl ⟨rfl, hΞo⟩) id Function.surjective_id
    (LinearIsometryEquiv.refl ℝ ℂ) (LinearIsometryEquiv.refl ℝ ℂ) (fun _ => rfl) (hΞ 0)
  simpa using (hTA.trans h).trans hBT

/-- **Isotopic knots have the same fillings.** -/
theorem moves_of_isotopic (hS : Manifold.IsFundamentalCycle (Manifold.sphereOrientation 3) zS)
    (h : K.IsotopicB K') (hT : T.IsZeroFramed) (hT' : T'.IsZeroFramed) : Moves zS 1 T T' := by
  obtain ⟨ψ, hψ, hψ0, hψ1⟩ := h.exists_diffeomorph_family_sphere
  obtain rfl : K.mapDiffeo (ψ 1) = K' := Link.ext hψ1
  have h1 : Moves zS 1 T (T.mapDiffeo (ψ 1)) := moves_of_diffeomorph hS (ψ 1)
    (Or.inl ⟨rfl, Manifold.Orientation.preserves_of_diffeomorph_family _ ψ hψ hψ0 1⟩) id
    Function.surjective_id (LinearIsometryEquiv.refl ℝ ℂ) (LinearIsometryEquiv.refl ℝ ℂ)
    (fun _ => rfl) fun t w _ => rfl
  simpa using h1.trans (moves_of_isZeroFramed hS ((T.isZeroFramed_mapDiffeo_iff _).2 hT) hT')

/-- **The reversed mirror image has the opposite degree.** -/
theorem moves_mirrorReverse (hS : Manifold.IsFundamentalCycle (Manifold.sphereOrientation 3) zS)
    (T : Tube K) : Moves zS (-1) T (T.mapDiffeo Braid.reflectDiffeomorph).rev :=
  moves_of_diffeomorph hS Braid.reflectDiffeomorph
    (Or.inr ⟨rfl, Braid.reflectDiffeomorph_reverses⟩) Neg.neg neg_surjective Complex.conjLIE
    Complex.conjLIE
    (fun t => by simp [← Complex.exp_conj, Complex.conj_ofReal, Complex.conj_I])
    fun t w _ => by simp

end FarTopology.Rank
