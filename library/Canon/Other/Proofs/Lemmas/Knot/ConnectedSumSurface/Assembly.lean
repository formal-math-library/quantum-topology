import Canon.Other.Proofs.Lemmas.Knot.ConnectedSumSurface.GluedEssential
import Canon.Other.Proofs.Lemmas.Knot.ConnectedSumSurface.LineTrace
import Canon.Other.Proofs.Lemmas.Knot.ConnectedSumSurface.SplitLines

/-!
# The glued surface of a connected sum has the sum of the two slopes

Two straightened families of injective surfaces in the parts of a split exterior glue to a surface
in the whole. A component of it is two-sided, π₁- and boundary π₁-injective, and meets the
boundary torus in curves whose slope is the sum of the two slopes.

## Main results

* `Canon.IsExteriorSplitting.add_mem_orientableBoundarySlopes`

## See more

* K. Motegi, T. Takata, *The slope conjecture for graph knots*, Lemma 2.2.
-/

noncomputable section

open Set Topology Real
open Canon.TorusExamples (expPair)

namespace Canon

open ConnectedSumSurface

namespace IsExteriorSplitting

variable {τ₁ τ₂ τ : SolidTorus → SphereThree} {h₁ : IsTube τ₁} {h₂ : IsTube τ₂} {h : IsTube τ}
  {i₁ : knotExterior τ₁ → knotExterior τ} {i₂ : knotExterior τ₂ → knotExterior τ}

/-- Straightened injective surfaces in the two parts of a split exterior, with slopes `r₁` and
`r₂`, give the slope `r₁ + r₂` on the boundary torus of the whole. -/
theorem add_mem_orientableBoundarySlopes (s : IsExteriorSplitting h₁ h₂ h i₁ i₂)
    (ho : IsOrientationPreservingTube τ) (hS : IsSeifertFramed τ)
    (ψ₁ : C(knotExterior τ₁, Circle))
    (hψ₁ : ∀ t, ψ₁ (h₁.isTubeFamily.boundaryTorus () t) = t.2)
    (ψ₂ : C(knotExterior τ₂, Circle))
    (hψ₂ : ∀ t, ψ₂ (h₂.isTubeFamily.boundaryTorus () t) = t.2)
    (P₁ : LineSurface (knotExterior τ₁)) (P₂ : LineSurface (knotExterior τ₂))
    (ht₁ : ∀ z, P₁.torus z = h₁.isTubeFamily.boundaryTorus () z)
    (ht₂ : ∀ z, P₂.torus z = h₂.isTubeFamily.boundaryTorus () z)
    {r₁ r₂ : ℚ} {C κ : ℝ} {M : ℕ} (hM : 0 < M) (hr₁ : r₁.den ∣ M) (hr₂ : r₂.den ∣ M)
    (hn₁ : P₁.num = 2 * M) (hn₂ : P₂.num = 2 * M)
    (hs₁ : ∀ u, P₁.shape u = seamShape true r₁ C u)
    (hs₂ : ∀ u, P₂.shape u = seamShape false r₂ C u)
    (hv₁ : ∀ (k : ℤ) u, P₁.speed (expPair (P₁.linePoint k u)) = (-1) ^ k * κ)
    (hv₂ : ∀ (k : ℤ) u, P₂.speed (expPair (P₂.linePoint k u)) = (-1) ^ k * κ)
    (hreach₁ : 1 ≤ P₁.reach) (hreach₂ : 1 ≤ P₂.reach)
    (hsurf₁ : IsTopologicalManifoldWithBoundary 2 P₁.carrier)
    (hsurf₂ : IsTopologicalManifoldWithBoundary 2 P₂.carrier)
    (hmeet₁ : ∀ a ∈ P₁.carrier, ∃ z, P₁.torus z ∈ connectedComponentIn P₁.carrier a)
    (hmeet₂ : ∀ a ∈ P₂.carrier, ∃ z, P₂.torus z ∈ connectedComponentIn P₂.carrier a)
    (hinj₁ : IsPi1Injective P₁.carrier) (hinj₂ : IsPi1Injective P₂.carrier)
    (hb₁ : P₁.IsBoundaryInjective) (hb₂ : P₂.IsBoundaryInjective) :
    ((r₁ + r₂ : ℚ) : OnePoint ℚ) ∈ orientableBoundarySlopes (tubeCore τ) := by
  have hN : 0 < 2 * M := by omega
  have hd₁ : r₁.den ∣ 2 * M := hr₁.mul_left 2
  have hd₂ : r₂.den ∣ 2 * M := hr₂.mul_left 2
  have hmem := mem_iff_of_seamShape P₁ P₂ hN hd₁ hd₂ hn₁ hn₂ hs₁ hs₂
  set S := s.seamedLines P₁ P₂ ht₁ ht₂ hmem
  have hX : manifoldInterior 3 SphereThree = univ := manifoldInterior_eq_univ_of_chartedSpace
  have hsurf : ∀ b, IsTopologicalManifoldWithBoundary 2 (S.surface b).carrier := fun b => by
    cases b
    exacts [hsurf₂, hsurf₁]
  have hbd : ∀ b, manifoldBoundary 3 (SplitSide τ₁ τ₂ b) = range (S.surface b).torus := fun b => by
    cases b
    · exact (h₂.manifoldBoundary_knotExterior hX).trans
        (congrArg range (funext fun z => (ht₂ z).symm))
    · exact (h₁.manifoldBoundary_knotExterior hX).trans
        (congrArg range (funext fun z => (ht₁ z).symm))
  have hreach : ∀ b, 1 ≤ (S.surface b).reach := fun b => by
    cases b
    exacts [hreach₂, hreach₁]
  have hspeed : ∀ z, 0 ≤ seamSign true z →
      (S.surface true).torus z ∈ (S.surface true).carrier →
      (S.surface true).speed z = (S.surface false).speed (seamFlip z) :=
    speed_eq_of_seamShape P₁ P₂ hM hr₁ hr₂ hn₁ hn₂ hs₁ hs₂ hv₁ hv₂
  have hline : ∀ b, (S.surface b).IsLineInjective := fun b => by
    cases b
    · exact P₂.isLineInjective_of_isTube h₂ hsurf₂ hinj₂ hb₂
    · exact P₁.isLineInjective_of_isTube h₁ hsurf₁ hinj₁ hb₁
  have hincl := s.homotopic_seamedLines_incl P₁ P₂ ht₁ ht₂ hmem ψ₁ hψ₁ ψ₂ hψ₂
  have hmer := s.snd_eq_seamedLines P₁ P₂ ht₁ ht₂ hmem ψ₁ hψ₁ ψ₂ hψ₂
  obtain ⟨c, hc, hc0, hside⟩ := s.exists_seamedLines_collar P₁ P₂ ht₁ ht₂ hmem
  -- the trace on the outer torus
  set β := fun u => seamShape true r₁ C u + (seamShape false r₂ C u - C)
  have hβ : Continuous β := by fun_prop
  have hβp : ∀ u, β (u + 2 * π) = β u + 2 * π * ((r₁ + r₂ : ℚ) : ℝ) := fun u => by
    simp only [β, seamShape_add]
    push_cast
    ring
  have hd : (r₁ + r₂).den ∣ 2 * M := (Rat.add_den_dvd_lcm r₁ r₂).trans (Nat.lcm_dvd hd₁ hd₂)
  have htrace : S.outer ⁻¹' S.glued =
      {z | ∃ w : ℝ × ℝ, expPair w = z ∧ ∃ k : ℤ, w.2 = β w.1 + k * (2 * π / (2 * M : ℕ))} :=
    Set.ext fun z => s.outer_mem_glued_iff P₁ P₂ ht₁ ht₂ hmem hN hd₁ hd₂ hn₁ hn₂ hs₁ hs₂ z
  obtain ⟨z₀, hz₀⟩ : (S.outer ⁻¹' S.glued).Nonempty :=
    ⟨expPair (0, β 0), by rw [htrace]; exact ⟨_, rfl, 0, by simp⟩⟩
  obtain ⟨K, hKc, hK2, hKb, hK⟩ := S.exists_hasBoundarySlope h (fun _ => rfl) hincl hline hmer
    (fun b => by cases b; exacts [hinj₂, hinj₁]) hsurf hbd hreach hspeed
    (fun b => by cases b; exacts [hmeet₂, hmeet₁]) hc hc0 hside (r := ((r₁ + r₂ : ℚ) : OnePoint ℚ))
    ⟨_, hz₀⟩ fun z hz => by
      rw [htrace] at hz ⊢
      exact isRepresentedBy_lineTrace hβ hβp hN hd hz
  exact ⟨τ, h, ho, hS, rfl, K, ⟨hKc, hK2, hKb⟩, hK⟩

end IsExteriorSplitting

end Canon

end
