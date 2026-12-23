import Canon.Other.Proofs.Knot.BoundarySlope
import Canon.Other.Proofs.Lemmas.Knot.ConnectedSumSurface.Assembly
import Canon.Other.Proofs.Lemmas.Knot.ConnectedSumSurface.Copies
import Canon.Other.Proofs.Lemmas.Knot.ConnectedSumSurface.Model
import Canon.Other.Proofs.Lemmas.Knot.ConnectedSumSurface.StraightPiece
import Canon.Other.Proofs.Lemmas.Knot.Exterior.CircleMap

/-!
# Boundary slopes add under connected sum

The slopes of connected two-sided essential surfaces in the exteriors of two knots add to such a
slope for their connected sum: parallel copies of the two surfaces, straightened on the boundary
tori to families of equally many parallel lines, are glued along the annulus that splits the
exterior of the sum. This is the lemma of Motegi and Takata used for the slope conjecture.

## Main results

* `Canon.Knot.IsConnectedSum.add_mem_orientableBoundarySlopes`
-/

noncomputable section

open Set Filter Topology
open scoped Real

namespace Canon

open ConnectedSumSurface TorusExamples

namespace ConnectedSumSurface

/-- A member of the slope set gives, in the exterior of any tube of its kind about the same knot, a
family of parallel lines bounding copies with alternating normals. -/
theorem exists_lineFamily {K : Set SphereThree} {τ : SolidTorus → SphereThree} (hτ : IsTube τ)
    (ho : IsOrientationPreservingTube τ) (hf : IsSeifertFramed τ)
    (hK : tubeCore τ = K) {r : ℚ} (hr : (r : OnePoint ℚ) ∈ orientableBoundarySlopes K)
    (b : Bool) :
    ∃ n : ℕ, 0 < n ∧ r.den ∣ n ∧ ∀ L : ℕ, 0 < L → Even L → ∃ κ₀ > 0, ∀ κ ∈ Ioc 0 κ₀,
      ∃ P : LineSurface (knotExterior τ),
        (∀ z, P.torus z = hτ.isTubeFamily.boundaryTorus () z) ∧
          (∀ u, P.shape u = seamShape b r (π / (n * L : ℕ)) u) ∧ P.num = n * L ∧ 1 ≤ P.reach ∧
          (∀ (k : ℤ) u, P.speed (expPair (P.linePoint k u)) = (-1) ^ k * κ) ∧
          IsTopologicalManifoldWithBoundary 2 P.carrier ∧
          (∀ a ∈ P.carrier, ∃ z, P.torus z ∈ connectedComponentIn P.carrier a) ∧
          IsPi1Injective P.carrier ∧ P.IsBoundaryInjective := by
  obtain ⟨τ₀, h₀, ho₀, hf₀, hK₀, S, ⟨hconn, h2, hb⟩, h⟩ := hr
  obtain ⟨n, hn, hrn, hP⟩ := exists_straightPiece h₀ hτ ho₀ ho hf₀ hf (hK.trans hK₀.symm)
    hconn h2 hb h (seamShape b r 0) fun u => seamShape_add b r 0 u
  refine ⟨n, hn, hrn, fun L hL hLe => ?_⟩
  have hL8 : 1 / (8 * (L : ℝ)) ≤ 1 / 8 :=
    one_div_le_one_div_of_le (by norm_num) (by nlinarith [(Nat.one_le_cast (α := ℝ)).2 hL])
  have hL8' : 0 < 1 / (8 * (L : ℝ)) := by positivity
  obtain ⟨P₀, ht, hs₀', hsl, hn₀, hreach, hspeed, hc, hS, h1, hb₀⟩ :=
    hP (1 / 2 - 1 / (8 * (L : ℝ))) (by linarith) (by linarith)
  have hbd : manifoldBoundary 3 (knotExterior τ) = range P₀.torus :=
    (hτ.manifoldBoundary_knotExterior manifoldInterior_eq_univ_of_chartedSpace).trans
      (congrArg range (funext ht).symm)
  obtain ⟨κ₀, hκ₀, hcopy⟩ :=
    P₀.exists_copies hS hc.isPreconnected hbd (hn₀ ▸ hspeed) h1 hb₀ hLe hL hreach
  refine ⟨κ₀, hκ₀, fun κ hκ => ?_⟩
  obtain ⟨P, hT, -, hshape, hnum, hw, hv, hPS, hm, hi, hbi⟩ := hcopy κ hκ
  subst hn₀
  refine ⟨P, fun z => by rw [hT]; exact ht z, fun u => ?_, hnum, hw, hv, hPS, hm, hi, hbi⟩
  rw [hshape, hs₀']
  simp [seamShape, add_comm]

end ConnectedSumSurface

namespace Knot

/-- **Boundary slopes add under connected sum**. -/
theorem IsConnectedSum.add_mem_orientableBoundarySlopes {K₁ K₂ K : Knot}
    (h : IsConnectedSum K₁ K₂ K) {r₁ r₂ : ℚ}
    (h₁ : (r₁ : OnePoint ℚ) ∈ orientableBoundarySlopes K₁.1.sphereImage)
    (h₂ : (r₂ : OnePoint ℚ) ∈ orientableBoundarySlopes K₂.1.sphereImage) :
    ((r₁ + r₂ : ℚ) : OnePoint ℚ) ∈ orientableBoundarySlopes K.1.sphereImage := by
  obtain ⟨τ₁, τ₂, τ, hτ₁, hτ₂, hτ, ⟨ho₁, hf₁, -, hc₁⟩, ⟨ho₂, hf₂, -, hc₂⟩,
    ⟨ho, hf, -, hc⟩, i₁, i₂, s⟩ := h.exists_exteriorSplitting
  obtain ⟨n₁, hn₁, hd₁, hP₁⟩ := exists_lineFamily hτ₁ ho₁ hf₁ hc₁ h₁ true
  obtain ⟨n₂, hn₂, hd₂, hP₂⟩ := exists_lineFamily hτ₂ ho₂ hf₂ hc₂ h₂ false
  obtain ⟨κ₁, hκ₁, hP₁⟩ := hP₁ (2 * n₂) (by omega) (even_two_mul _)
  obtain ⟨κ₂, hκ₂, hP₂⟩ := hP₂ (2 * n₁) (by omega) (even_two_mul _)
  have hκ : 0 < min κ₁ κ₂ := lt_min hκ₁ hκ₂
  obtain ⟨P₁, ht₁, hsh₁, hnum₁, hw₁, hv₁, hS₁, hm₁, hi₁, hb₁⟩ :=
    hP₁ _ ⟨hκ, min_le_left _ _⟩
  obtain ⟨P₂, ht₂, hsh₂, hnum₂, hw₂, hv₂, hS₂, hm₂, hi₂, hb₂⟩ :=
    hP₂ _ ⟨hκ, min_le_right _ _⟩
  have e₁ : n₁ * (2 * n₂) = 2 * (n₁ * n₂) := by ring
  have e₂ : n₂ * (2 * n₁) = 2 * (n₁ * n₂) := by ring
  simp only [e₁] at hsh₁ hnum₁
  simp only [e₂] at hsh₂ hnum₂
  obtain ⟨ψ₁, hψ₁⟩ := ho₁.exists_meridianAngle K₁ hf₁ hc₁
  obtain ⟨ψ₂, hψ₂⟩ := ho₂.exists_meridianAngle K₂ hf₂ hc₂
  rw [← hc]
  exact s.add_mem_orientableBoundarySlopes ho hf ψ₁ hψ₁ ψ₂ hψ₂ P₁ P₂ ht₁ ht₂
    (Nat.mul_pos hn₁ hn₂)
    (hd₁.mul_right _) (hd₂.mul_left _) hnum₁ hnum₂ hsh₁ hsh₂ hv₁ hv₂ hw₁ hw₂ hS₁ hS₂ hm₁ hm₂
    hi₁ hi₂ hb₁ hb₂

end Knot

end Canon

end
