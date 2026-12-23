import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.FigureEight.KnotComplement
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.FigureEight.Surgery.CoreFilling
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.FigureEight.Surgery.CuspSide
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.FigureEight.Surgery.Existence
import Canon.Other.Proofs.Lemmas.Manifold.Smoothing.Straightening
import Canon.Other.Proofs.Lemmas.Manifold.SolidTorusRecognition
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.CoefficientSlope
import Canon.Other.Proofs.Lemmas.Manifold.Tube.Complement
import Canon.Other.Proofs.Knot.SurgeryCoefficient

/-!
# Surgeries on the figure-eight knot as fillings of the truncated core

Every surgery on a figure-eight knot is a filling of the truncated core of the figure-eight orbit
space along the slope of its coefficient or of the mirror coefficient.

## Main results

* `Canon.UpperHalfSpace3.FigureEight.Surgery.exists_isDehnFilling_truncatedCore`
-/

noncomputable section

open Set Topology
open scoped unitInterval

namespace Canon.UpperHalfSpace3.FigureEight.Surgery

open Smoothing

/-- A surgery on a figure-eight knot with coefficient `p / q` is a filling of the truncated core
along a slope `p' / q'` with `|p'| = |p|` and `|q'| = |q|`. -/
theorem exists_isDehnFilling_truncatedCore {N : Type} [TopologicalSpace N]
    {L : Link} (hL : L.IsFigureEight) {p q : ℤ} (hpq : IsCoprime p q)
    (hN : IsRationalSurgery L.sphereImage
      (if q = 0 then OnePoint.infty else (((p : ℚ) / q : ℚ) : OnePoint ℚ)) N) :
    T2Space N ∧ ∃ (p' q' : ℤ) (h : IsCoprime p' q'), |p'| = |p| ∧ |q'| = |q| ∧
      IsDehnFilling (fun _ : Unit => cuspTorus) (fun _ => Slope.ofCoprime p' q' h) N := by
  obtain ⟨τ, -, hS, hcore, hsurg⟩ := hN
  rw [Slope.ofRat_ite_eq_ofCoprime hpq] at hsurg
  have hτ : IsTube τ := hS.elim fun h _ => h
  obtain ⟨hfam, hfill⟩ := hsurg
  obtain ⟨e₁⟩ := hτ.nonempty_homeomorph_manifoldInterior manifoldInterior_sphereThree
  obtain ⟨e₂⟩ := nonempty_isFigureEight_compl_homeomorph (K := ⟨L, hL.isKnot⟩) hL
  let φ : manifoldInterior 3 ↥(knotExterior τ) ≃ₜ OrbitSpace :=
    e₁.symm.trans ((Homeomorph.setCongr (congrArg compl hcore)).trans e₂)
  obtain ⟨hT2, -, p', q', h, hp, hq, k, ρ, θ, V, hk, hρ, hθ, hV, hVc, hVρ, hside, hfr, hunion,
    hinter, htorus, G, hG0, hGV, y, hG1⟩ := exists_cuspSide hτ hS φ hpq (N := N) hfill
  let γ : C(Circle, V) := ⟨fun z => ⟨G (0, z), hGV _⟩,
    (G.continuous.comp (by fun_prop)).subtype_mk _⟩
  have hnull : γ.Nullhomotopic := ⟨⟨y, hG1 1 ▸ hGV (1, 1)⟩, ⟨{
    toFun := fun x => ⟨G x, hGV x⟩
    continuous_toFun := G.continuous.subtype_mk _
    map_zero_left := fun z => rfl
    map_one_left := fun z => Subtype.ext (hG1 z) }⟩⟩
  obtain ⟨f, hf, hfV, φ', hfφ, hs⟩ :=
    exists_solidTorus_of_null_slope handleStraightens hρ hθ hV hVc.isPreconnected hVρ hside hfr h γ hG0 hnull
  exact ⟨hT2, p', q', h, by rcases hp with rfl | rfl <;> simp,
    by rcases hq with rfl | rfl <;> simp,
    isDehnFilling_of_solidTorus hk hunion hinter htorus hf.isEmbedding hfV hfφ hs⟩

end Canon.UpperHalfSpace3.FigureEight.Surgery

end
