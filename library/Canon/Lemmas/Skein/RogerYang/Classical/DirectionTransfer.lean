/-
Directions in the hyperbolic plane of the tangent vectors of a smooth surface.
-/
import Canon.Lemmas.Teichmuller.SecantLift
import Canon.Manifold.PuncturedTangentBundle
import Canon.Teichmuller.Uniformization
import Mathlib.Geometry.Manifold.MFDeriv.Basic
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Direction transfers

A uniformisation `p : ℍ → S` of a surface inside the smooth surface `Sbar` is only a local
homeomorphism, so it carries no tangent vectors.  A direction transfer gives a nonzero direction
at `z` to every nonzero tangent vector at `p z`, continuously and equivariantly; near the start of
a differentiable curve it is homotopic to the direction of the lifted chord.  So frames of smooth
bands can be followed in the hyperbolic plane.

## Main definitions

* `Skein.RogerYang.Classical.tangentPoints ι p`: the lifts of nonzero tangent vectors.
* `Skein.RogerYang.Classical.IsChordField ι p D Φ`: the fields of short chords.
* `Skein.RogerYang.Classical.IsDirectionTransfer ι p D`: the direction transfers.
-/

open scoped Manifold ContDiff MatrixGroups
open UpperHalfPlane Set Teichmuller
open Manifold Manifold.PuncturedTangentBundle

noncomputable section

namespace Skein.RogerYang.Classical

variable {Sbar : Type*} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  [IsManifold (𝓡 2) ∞ Sbar]
  {S : Type*}

/-- The pairs of a point of `ℍ` and a nonzero tangent vector at its image in the surface. -/
def tangentPoints (ι : S → Sbar) (p : ℍ → S) :
    Set (ℍ × PuncturedTangentBundle (𝓡 2) Sbar) :=
  {q | ι (p q.1) = q.2.1.1}

/-- The field `Φ` joins the directions `D` to the directions of short chords: for every compact
family of differentiable curves with continuous velocities and every short time `ε` it is a
homotopy without zero from the direction of the velocity to the direction of the lifted chord,
continuous in the family and `ε` and equivariant under the matrices that keep `p`. -/
def IsChordField (ι : S → Sbar) (p : ℍ → S) (D : ℍ × PuncturedTangentBundle (𝓡 2) Sbar → ℂ)
    (Φ : ℍ → PuncturedTangentBundle (𝓡 2) Sbar → (ℝ → Sbar) → ℝ → ℝ → ℂ) : Prop :=
  ∀ (K : Set (ℝ × ℝ)), IsCompact K →
  ∀ (z : ℝ × ℝ → ℍ) (v : ℝ × ℝ → PuncturedTangentBundle (𝓡 2) Sbar)
    (y : ℝ × ℝ → ℝ → Sbar) (η : ℝ), 0 < η → ContinuousOn z K → ContinuousOn v K →
  (∀ x ∈ K, (z x, v x) ∈ tangentPoints ι p) →
  (∀ x ∈ K, ∀ ε ∈ Icc 0 η, MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 2) (y x) ε) →
  ContinuousOn (fun q : (ℝ × ℝ) × ℝ =>
    (⟨y q.1 q.2, mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (y q.1) q.2 (1 : ℝ)⟩ : TangentBundle (𝓡 2) Sbar))
    (K ×ˢ Icc 0 η) →
  (∀ x ∈ K, (⟨y x 0, mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (y x) 0 (1 : ℝ)⟩ : TangentBundle (𝓡 2) Sbar) =
    (v x).1) →
  ∃ ε₀ ∈ Ioc 0 η,
    ContinuousOn (fun q : ((ℝ × ℝ) × ℝ) × ℝ => Φ (z q.1.1) (v q.1.1) (y q.1.1) q.1.2 q.2)
      ((K ×ˢ Ioc 0 ε₀) ×ˢ Icc 0 1) ∧
    ∀ ε ∈ Ioc 0 ε₀,
      (∀ x ∈ K, ∀ s ∈ Icc (0 : ℝ) 1, Φ (z x) (v x) (y x) ε s ≠ 0) ∧
      (∀ x ∈ K, Φ (z x) (v x) (y x) ε 0 = D (z x, v x)) ∧
      (∀ x ∈ K, ∀ x' ∈ K, ∀ T : SL(2, ℝ), (∀ w, p (T • w) = p w) → T • z x = z x' →
        v x' = v x → (∀ δ ∈ Icc 0 ε, y x' δ = y x δ) → ∀ s ∈ Icc (0 : ℝ) 1,
          CarriesFrame T (z x) (Φ (z x) (v x) (y x) ε s) (z x')
            (Φ (z x') (v x') (y x') ε s)) ∧
      ∀ c : ℝ × ℝ → ℝ → ℍ, ContinuousOn (fun q : (ℝ × ℝ) × ℝ => c q.1 q.2) (K ×ˢ Icc 0 ε) →
        (∀ x ∈ K, c x 0 = z x) → (∀ x ∈ K, ∀ δ ∈ Icc 0 ε, ι (p (c x δ)) = y x δ) →
        ∀ x ∈ K, c x ε ≠ z x ∧ Φ (z x) (v x) (y x) ε 1 = secantDir (z x) (c x ε)

/-- The map `D` gives directions of the hyperbolic plane to the nonzero tangent vectors of the
surface: continuously, without zero, equivariantly under the matrices that keep `p`, and near the
start of every curve of a compact family, differentiable with continuous velocity, homotopic to
the direction of the lifted chord by one field of homotopies, which is equivariant too. -/
structure IsDirectionTransfer (ι : S → Sbar) (p : ℍ → S)
    (D : ℍ × PuncturedTangentBundle (𝓡 2) Sbar → ℂ) : Prop where
  /-- The directions depend continuously on the vector. -/
  continuousOn : ContinuousOn D (tangentPoints ι p)
  /-- The directions are not zero. -/
  ne_zero : ∀ q ∈ tangentPoints ι p, D q ≠ 0
  /-- The matrices that keep `p` carry directions to directions. -/
  carries : ∀ T : SL(2, ℝ), (∀ w, p (T • w) = p w) → ∀ q ∈ tangentPoints ι p,
    CarriesFrame T q.1 (D q) (T • q.1) (D (T • q.1, q.2))
  /-- Directions are homotopic to the directions of short chords, by one field of homotopies for
  all curves, continuous in families. -/
  exists_chordField : ∃ Φ, IsChordField ι p D Φ

variable {ι : S → Sbar} {p : ℍ → S} {D : ℍ × PuncturedTangentBundle (𝓡 2) Sbar → ℂ}

/-- Directions are homotopic to the directions of short chords. -/
theorem IsDirectionTransfer.exists_chord (hD : IsDirectionTransfer ι p D) (K : Set (ℝ × ℝ))
    (hK : IsCompact K) (z : ℝ × ℝ → ℍ) (v : ℝ × ℝ → PuncturedTangentBundle (𝓡 2) Sbar)
    (y : ℝ × ℝ → ℝ → Sbar) (η : ℝ) (hη : 0 < η) (hz : ContinuousOn z K) (hv : ContinuousOn v K)
    (hzv : ∀ x ∈ K, (z x, v x) ∈ tangentPoints ι p)
    (hyd : ∀ x ∈ K, ∀ ε ∈ Icc 0 η, MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 2) (y x) ε)
    (hyc : ContinuousOn (fun q : (ℝ × ℝ) × ℝ =>
      (⟨y q.1 q.2, mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (y q.1) q.2 (1 : ℝ)⟩ : TangentBundle (𝓡 2) Sbar))
      (K ×ˢ Icc 0 η))
    (hy0 : ∀ x ∈ K, (⟨y x 0, mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (y x) 0 (1 : ℝ)⟩ :
      TangentBundle (𝓡 2) Sbar) = (v x).1) :
    ∃ ε₀ ∈ Ioc 0 η, ∀ ε ∈ Ioc 0 ε₀, ∀ c : ℝ × ℝ → ℝ → ℍ,
      ContinuousOn (fun q : (ℝ × ℝ) × ℝ => c q.1 q.2) (K ×ˢ Icc 0 ε) →
      (∀ x ∈ K, c x 0 = z x) → (∀ x ∈ K, ∀ δ ∈ Icc 0 ε, ι (p (c x δ)) = y x δ) →
      (∀ x ∈ K, c x ε ≠ z x) ∧
      ∃ H : (ℝ × ℝ) × ℝ → ℂ, ContinuousOn H (K ×ˢ Icc 0 1) ∧
        (∀ q ∈ K ×ˢ Icc (0 : ℝ) 1, H q ≠ 0) ∧ (∀ x ∈ K, H (x, 0) = D (z x, v x)) ∧
        (∀ x ∈ K, H (x, 1) = secantDir (z x) (c x ε)) ∧
        ∀ x ∈ K, ∀ x' ∈ K, ∀ T : SL(2, ℝ), (∀ w, p (T • w) = p w) → T • z x = z x' →
          v x' = v x → (∀ δ ∈ Icc 0 ε, y x' δ = y x δ) → ∀ s ∈ Icc (0 : ℝ) 1,
            CarriesFrame T (z x) (H (x, s)) (z x') (H (x', s)) := by
  obtain ⟨Φ, hΦ⟩ := hD.exists_chordField
  obtain ⟨ε₀, hε₀, hc₀, h⟩ := hΦ K hK z v y η hη hz hv hzv hyd hyc hy0
  refine ⟨ε₀, hε₀, fun ε hε c hc hc0 hcy => ?_⟩
  obtain ⟨hne, h0, hT, hend⟩ := h ε hε
  exact ⟨fun x hx => (hend c hc hc0 hcy x hx).1, fun q => Φ (z q.1) (v q.1) (y q.1) ε q.2,
    hc₀.comp (f := fun q : (ℝ × ℝ) × ℝ => ((q.1, ε), q.2)) (by fun_prop)
      fun q hq => ⟨⟨hq.1, hε⟩, hq.2⟩,
    fun q hq => hne q.1 hq.1 q.2 hq.2, h0, fun x hx => (hend c hc hc0 hcy x hx).2, hT⟩

end Skein.RogerYang.Classical
