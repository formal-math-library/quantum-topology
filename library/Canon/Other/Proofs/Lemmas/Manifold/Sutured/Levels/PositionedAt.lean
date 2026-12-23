import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Levels.EdgeTurn
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Levels.SheetPath
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Levels.Window
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Step.Differentials

/-!
# A level in position for a rim

The levels of a chain are made transversal to the rim of a sheet, off its points on the sutures
and free of bigons with the sutures and rim circles away from the filled ones.

## Main definitions

* `Canon.Sutured.IsPositionedAt`: the rim of a sheet is in position at a level.

## Main results

* `Canon.Sutured.IsPositionedAt.congr`: position is a matter of the sheet on the edge.
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Canon.Sutured

open ThinPosition

variable {P : Piece SphereThree} {φ ψ : SphereThree → ℂ} {c : ℝ}

/-- The rim is in position at the level `c`: transversal, off the sutures there, and no bigon
with it of the sutures that are not filled, nor of the rim circles not parallel to filled ones. -/
structure IsPositionedAt (P : Piece SphereThree) (φ : SphereThree → ℂ) (c : ℝ) : Prop where
  rim : ∀ x, P.height x = 0 → φ x = 1 → levelHeight x = c →
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ)
      (fun y => (P.height y, (φ y).im, levelHeight y)) x)
  off_triple : ∀ x, P.height x = 0 → P.sign x = 0 → φ x = 1 → levelHeight x ≠ c
  sutures : ¬ HasBigon (P.edge \ P.filled) (P.sutures \ P.filled) (P.edge ∩ levelHeight ⁻¹' {c})
  no_bigon : ¬ HasBigon (P.edge \ P.filled) (P.rim φ \ {x | P.IsParallelToFilled φ x})
    (P.edge ∩ levelHeight ⁻¹' {c})

/-- Sheets that agree on the edge are in position at the same levels. -/
theorem IsPositionedAt.congr (hφ : P.IsSheet φ) (hψ : P.IsSheet ψ) (he : EqOn ψ φ P.edge)
    (hpos : IsPositionedAt P φ c) : IsPositionedAt P ψ c := by
  have hrim : P.rim ψ = P.rim φ := Set.ext fun x =>
    ⟨fun h => ⟨h.1, (he h.1).symm.trans h.2⟩, fun h => ⟨h.1, (he h.1).trans h.2⟩⟩
  refine ⟨fun x h0 h1 hz => ?_, fun x h0 hs h1 => hpos.off_triple x h0 hs ((he h0).symm.trans h1),
    hpos.sutures, ?_⟩
  · have hh := P.isCompactSide.contMDiff
    have hI : ∀ {χ : SphereThree → ℂ}, P.IsSheet χ →
        ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => (χ y).im :=
      fun hχ => Complex.imCLM.contDiff.contMDiff.comp hχ.contMDiff
    have hL : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ levelHeight :=
      PropertyR.SurgerySphere.contMDiff_sphereHeight
    have hd : ∀ {f : SphereThree → ℝ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f →
        MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) f x := fun hf => (hf x).mdifferentiableAt (by simp)
    -- the two imaginary parts differ by a multiple of the height at the edge
    have hker : ∀ v : TangentSpace (𝓡 3) x, mvfderiv (𝓡 3) P.height x v = 0 →
        mvfderiv (𝓡 3) (fun y => (ψ y).im) x v = mvfderiv (𝓡 3) (fun y => (φ y).im) x v := by
      intro v hv
      have h := mfderiv_eq_zero_of_zeros hh ((hI hψ).sub (hI hφ))
        (Eventually.of_forall fun y hy => by simp [he hy]) h0 (P.isCompactSide.regular x h0) hv
      have hs : HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (ψ y).im - (φ y).im) x _ :=
        (hd (hI hψ)).hasMFDerivAt.sub (hd (hI hφ)).hasMFDerivAt
      simp only [mvfderiv, hs.mfderiv] at h
      exact sub_eq_zero.1 h
    obtain ⟨u, hu₁, -, hu₃⟩ := exists_mfderiv_triple (hd hh) (hd (hI hφ)) (hd hL)
      (hpos.rim x h0 ((he h0).symm.trans h1) hz) 1 0 0
    rintro ⟨a, b, e⟩
    obtain ⟨w, hw₁, hw₂, hw₃⟩ := exists_mfderiv_triple (hd hh) (hd (hI hφ)) (hd hL)
      (hpos.rim x h0 ((he h0).symm.trans h1) hz) 0
      (b - a * mvfderiv (𝓡 3) (fun y => (ψ y).im) x u) e
    refine ⟨a • u + w, ?_⟩
    have hval := mfderiv_pair_apply (hd hh) ((hd (hI hψ)).prodMk_space (hd hL)) (a • u + w)
    refine hval.trans (Prod.ext ?_ ((mfderiv_pair_apply (hd (hI hψ)) (hd hL) _).trans
      (Prod.ext ?_ ?_)))
    · show mvfderiv (𝓡 3) P.height x (a • u + w) = a
      rw [map_add, map_smul, show mvfderiv (𝓡 3) P.height x u = 1 from hu₁,
        show mvfderiv (𝓡 3) P.height x w = 0 from hw₁, smul_eq_mul, mul_one, add_zero]
    · show mvfderiv (𝓡 3) (fun y => (ψ y).im) x (a • u + w) = b
      rw [map_add, map_smul, hker w hw₁, show mvfderiv (𝓡 3) (fun y => (φ y).im) x w = _ from hw₂,
        smul_eq_mul]
      ring
    · show mvfderiv (𝓡 3) levelHeight x (a • u + w) = e
      rw [map_add, map_smul, show mvfderiv (𝓡 3) levelHeight x u = 0 from hu₃,
        show mvfderiv (𝓡 3) levelHeight x w = e from hw₃, smul_zero, zero_add]
  · have : {x | P.IsParallelToFilled ψ x} = {x | P.IsParallelToFilled φ x} :=
      Set.ext fun x => Piece.isParallelToFilled_congr hrim
    rw [hrim, this]
    exact hpos.no_bigon

end Canon.Sutured

end
