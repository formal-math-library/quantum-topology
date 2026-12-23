/-
Lemmas only: systems of orientations of triangles with a chosen even first corner.
-/
import Canon.Lemmas.FloerApplications.Signs.RatioSign
import Canon.Lemmas.FloerTheory.InfinityPrime.Proofs.QuadrupleSystems
import Canon.Lemmas.FloerAnalysis.Orientation.Twist

/-!
# Even first corners

The signs of the discs and triangles of a framed triple obey a Leibniz rule in which a disc at the
second corner passes the first one with the parity of its angles.  To read this off the laws of
coherent systems, the discs of the second pair are given other signs, for which a chosen first
corner is even.

## Main results

* `RefinedNotions.SignedNaturality.exists_triangleOrientation_even`: the systems.
-/

open Set Function HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis FloerTheory.InfinityPrime
open FloerAnalysis.Orientation
open FarFloer.ContactIndependence FarFloer.ContactIndependence.TriangleOrientation
open FarFloer.Signs
open scoped Manifold ContDiff

noncomputable section

namespace RefinedNotions.SignedNaturality

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] [T2Space X] {Tα Tβ Tγ : Set X}
  {s : (Fin d → ℝ) → (Fin d → ℝ) → SignFunction d}
  {sgn : (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ) → SignFunction d}
  {F : FramedTriple (d := d) Tα Tβ Tγ}
  {P₁ P₂ P₃ : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)}

/-- **A system with an even first corner.**  The transported signs of triangles are a coherent
system for which the first corner `x₀` is even, when the parity of `x₀` changes the signs of the
discs of the second pair of odd index. -/
theorem exists_triangleOrientation_even (hF : F.ExtendsLocally) (hs : IsSignSystem s)
    (hins : IsNormalised s) (hsgn : IsTriangleSignSystem s sgn)
    (h₁ : ∀ J ∈ P₁, IsTamedPath Tα Tβ J) (h₂ : ∀ J ∈ P₂, IsTamedPath Tβ Tγ J)
    (h₃ : ∀ J ∈ P₃, IsTamedPath Tα Tγ J) {Jab : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
    (hJab : IsTamedPath Tα Tβ Jab) (Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)
    (x₀ : ↥(Tα ∩ Tβ)) :
    ∃ (obc : CoherentOrientation P₂ Tβ Tγ)
      (O : TriangleOrientation (orientationOfSigns (P := P₁) hs hins hF.1 h₁) obc
        (orientationOfSigns (P := P₃) hs hins hF.2.2 h₃) Jab Jbc Jac
        {K | IsTamedTriangleFamily Tα Tβ Tγ K} {x₀}),
      (∀ ⦃x : ↥(Tα ∩ Tβ)⦄ ⦃y : ↥(Tβ ∩ Tγ)⦄ ⦃v : ↥(Tα ∩ Tγ)⦄
        (ψ : TriangleClass Tα Tβ Tγ (x : X) y v) K r b,
        O.sign ψ K r b = triangleOrientationSign sgn F (x : X) y v K r b) ∧
      ∀ ⦃y y' : ↥(Tβ ∩ Tγ)⦄ (φ : WhitneyClass Tβ Tγ (y : X) y') J C,
        obc.diskSign J φ C = (-1) ^ (endParity (F.ab.angle x₀) *
            (endParity (F.bc.angle y) + endParity (F.bc.angle y'))).val *
          (orientationOfSigns (P := P₂) hs hins hF.2.1 h₂).diskSign J φ C := by
  obtain ⟨o, ho⟩ := exists_triangleDeterminantOrientation hF hsgn.isModelSign
  have h := isTriangleDegree_endParity hF hs hins ho (hasTriangleGlueLaws hF hs hsgn) h₁ h₂ h₃ hJab
    Jbc Jac
  let p : ZMod 2 := endParity (F.ab.angle x₀)
  let u (y : ↥(Tβ ∩ Tγ)) : ℤˣ := (-1) ^ (p * endParity (F.bc.angle y)).val
  have hu (y y' : ↥(Tβ ∩ Tγ)) : ((u y * u y' : ℤˣ) : ℤ) =
      (-1) ^ (p * (endParity (F.bc.angle y) + endParity (F.bc.angle y'))).val := by
    simp only [u]
    generalize endParity (F.bc.angle y) = q
    generalize endParity (F.bc.angle y') = q'
    generalize p = p
    revert p q q'
    decide
  let obc := twist (orientationOfSigns (P := P₂) hs hins hF.2.1 h₂) (fun y y' _ => u y * u y')
    (fun y y' z _ _ _ _ _ _ _ _ _ _ _ _ _ _ => by
      rw [mul_assoc, ← mul_assoc (u y') (u y'), Int.units_mul_self, one_mul])
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl
  have hratio (y y' : ↥(Tβ ∩ Tγ)) (φ : WhitneyClass Tβ Tγ (y : X) y') :
      HasSignRatio (orientationOfSigns (P := P₂) hs hins hF.2.1 h₂) obc φ (u y * u y') :=
    fun _ _ _ _ _ _ => rfl
  have h' : IsTriangleDegree o (orientationOfSigns (P := P₁) hs hins hF.1 h₁) obc
      (orientationOfSigns (P := P₃) hs hins hF.2.2 h₃) Jab Jbc Jac
      fun x => endParity (F.ab.angle x) + p := by
    refine ⟨fun x' x φ r b hr hb => ?_, h.incoming, h.outgoing, fun x => ?_⟩
    · rw [h.of_framing φ r b hr hb]
      ring
    · intro y' y v ψ φ K r r' b b' R hJ hK hr hr' hst hst' hfr hb hb'
      obtain ⟨T₀, hT₀⟩ := h.corner x ψ φ K r r' b b' R hJ hK hr hr' hst hst' hfr hb hb'
      refine ⟨T₀, fun T hT χ hχ => (hT₀ T hT χ hχ).trans (congrArg _ ?_)⟩
      have hq : endParity (F.bc.angle y') + endParity (F.bc.angle y) = (b'.m + b'.n : ℕ) := by
        rw [endParity_eq_add (h₂ _ hJ) hF.2.1 hr' hb', add_right_comm, CharTwo.add_self_eq_zero,
          zero_add]
      have e : (-1 : ℤ) ^ ((endParity (F.ab.angle x) + p).val * (b'.m + b'.n)) *
          (u y' * u y : ℤˣ) = (-1) ^ ((endParity (F.ab.angle x)).val * (b'.m + b'.n)) := by
        rw [hu, hq]
        generalize endParity (F.ab.angle x) = g
        generalize p = p
        rcases Nat.even_or_odd (b'.m + b'.n) with hN | hN
        · rw [(ZMod.natCast_eq_zero_iff_even).2 hN, pow_mul', pow_mul', hN.neg_one_pow]
          simp
        · rw [(ZMod.natCast_eq_one_iff_odd).2 hN, pow_mul', pow_mul', hN.neg_one_pow]
          revert g p
          decide
      rw [← e]
      exact (mul_assoc _ _ _).trans (congrArg _ (mul_assoc _ _ _).symm)
  refine ⟨obc, .ofDegree o h' ?_, ho, fun y y' φ J C => ?_⟩
  · rintro x rfl
    have := h'.corner x
    rwa [CharTwo.add_self_eq_zero] at this
  · rw [diskSign_eq_mul_of_hasSignRatio (hratio y y' φ), hu]

end RefinedNotions.SignedNaturality
