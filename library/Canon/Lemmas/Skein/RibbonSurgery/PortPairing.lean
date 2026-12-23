/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.MarkedEnds
import Canon.Lemmas.Skein.RibbonSurgery.TurnRibbon

/-!
# Charts of crossings, and ribbons joining the ports of a crossing in pairs

The surgery of the bands of a tangle at a crossing uses of the chart of the crossing that it is an
immersion, injective on the standard ball, into the interior
(`Skein.RibbonSurgery.IsImmersedBall`); its sense of orientation plays no role.  The four ports
are joined in pairs inside the ball by two ribbons (`Skein.RibbonSurgery.PortPairing`): the
crossing itself joins opposite ports, a smoothing joins neighbours.

## Main definitions

* `Skein.RibbonSurgery.IsImmersedBall`: immersed charts of crossings.
* `Skein.RibbonSurgery.PortPairing`, `PortPairing.turn`, `PortPairing.straight`: the ribbons
  of the two smoothings and of the crossing.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Skein

namespace RibbonSurgery

/-- The map `φ` is a smooth immersion of `ℝ³` into the interior of `M`, injective on the standard
ball. -/
structure IsImmersedBall {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] (J : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] (φ : EuclideanSpace ℝ (Fin 3) → M) : Prop where
  /-- The chart is smooth. -/
  contMDiff : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) J ∞ φ
  /-- The chart is immersed. -/
  injective_mfderiv : ∀ q, Injective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) J φ q)
  /-- The chart is injective on the standard ball. -/
  injOn : InjOn φ standardBall
  /-- The chart has no boundary point. -/
  disjoint_boundary : Disjoint (range φ) (J.boundary M)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S] {o : Manifold.Orientation (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}
  {φ : EuclideanSpace ℝ (Fin 3) → S × ℝ}

/-- An oriented ball of a thickened surface is an immersed ball. -/
theorem IsImmersedBall.of_isOrientedBall (h : IsOrientedBall o φ) :
    IsImmersedBall (I.prod 𝓘(ℝ, ℝ)) φ :=
  ⟨h.1, fun q => injective_mfderiv_of_preserves h.2.1 q, h.2.2, h.disjoint_boundary⟩

/-- An immersed ball misses the boundary. -/
theorem IsImmersedBall.notMem_boundary {J : ModelWithCorners ℝ E H} {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] {ψ : EuclideanSpace ℝ (Fin 3) → M}
    (h : IsImmersedBall J ψ) (q : EuclideanSpace ℝ (Fin 3)) : ψ q ∉ J.boundary M :=
  Set.disjoint_left.1 h.disjoint_boundary (mem_range_self q)

/-! ### The ports of the turning ribbons -/

namespace SmoothingPieces

/-- The port at an end of a turning ribbon of the smoothing `d₀`: the ribbon `0` turns from the
port `d₀` to the port `d₀ + 3`, the ribbon `1` from the port `d₀ + 1` to the port `d₀ + 2`. -/
def turnPort (d₀ : Fin 4) (r : Fin 2) (β : Bool) : Fin 4 :=
  if r = 0 then (if β then d₀ + 3 else d₀) else if β then d₀ + 2 else d₀ + 1

/-- The turning ribbon of the smoothing `d₀` which ends at the port `q`, and which of its two
ends lies there. -/
def portTurn (d₀ q : Fin 4) : Fin 2 × Bool :=
  if q = d₀ then (0, false) else if q = d₀ + 3 then (0, true)
  else if q = d₀ + 1 then (1, false) else (1, true)

/-- Every port is the port of the end of a turning ribbon assigned to it. -/
theorem turnPort_portTurn (d₀ q : Fin 4) :
    turnPort d₀ (portTurn d₀ q).1 (portTurn d₀ q).2 = q := by
  revert d₀ q
  decide

/-- The end of a turning ribbon is the end assigned to its port. -/
theorem portTurn_turnPort (d₀ : Fin 4) (r : Fin 2) (β : Bool) :
    portTurn d₀ (turnPort d₀ r β) = (r, β) := by
  revert d₀ r β
  decide

/-- The two ports of a turning ribbon are neighbours. -/
theorem turnPort_neighbour (d₀ : Fin 4) (r : Fin 2) :
    turnPort d₀ r true = turnPort d₀ r false + 1 ∨
      turnPort d₀ r true = turnPort d₀ r false + 3 := by
  revert d₀ r
  decide

end SmoothingPieces

open SmoothingPieces

/-! ### Pairings of the ports -/

/-- Two immersed ribbons in `ℝ³` which join the four ports in pairs: each is a port ribbon for
`θ ≤ -3/2` and for `3/2 ≤ θ`, it lies in the standard ball for `|θ| ≤ 3` only, it meets no port
ribbon elsewhere, and the two are disjoint. -/
structure PortPairing where
  /-- The ports at the ends of the ribbons. -/
  port : Fin 2 → Bool → Fin 4
  /-- The end at a port. -/
  side : Fin 4 → Fin 2 × Bool
  /-- The two ribbons. -/
  ribbon : Fin 2 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)
  /-- Every port is the port of its end. -/
  port_side : ∀ q, port (side q).1 (side q).2 = q
  /-- Every end is the end at its port. -/
  side_port : ∀ r β, side (port r β) = (r, β)
  /-- The ribbons are smooth. -/
  contDiff : ∀ r, ContDiff ℝ ∞ (ribbon r)
  /-- The beginning of a ribbon. -/
  of_le : ∀ r θ σ, θ ≤ -(3 / 2) → ribbon r (θ, σ) = portRibbon (port r false) (-θ, σ)
  /-- The end of a ribbon. -/
  of_ge : ∀ r θ σ, 3 / 2 ≤ θ → ribbon r (θ, σ) = portRibbon (port r true) (θ, σ)
  /-- The part of a ribbon in the ball. -/
  mem_standardBall_iff : ∀ r θ σ, σ ∈ Icc (-1 : ℝ) 1 → (ribbon r (θ, σ) ∈ standardBall ↔ |θ| ≤ 3)
  /-- A ribbon is injective. -/
  injective : ∀ r, Injective (ribbon r)
  /-- A ribbon is immersed. -/
  injective_fderiv : ∀ r z, Injective (fderiv ℝ (ribbon r) z)
  /-- The two ribbons are disjoint. -/
  ne : ∀ θ σ θ' σ', σ ∈ Icc (-1 : ℝ) 1 → σ' ∈ Icc (-1 : ℝ) 1 →
    ribbon 0 (θ, σ) ≠ ribbon 1 (θ', σ')
  /-- A ribbon meets the port ribbons in its two ends only. -/
  eq_portRibbon : ∀ r d θ σ ρ σ', 3 / 2 ≤ ρ → ribbon r (θ, σ) = portRibbon d (ρ, σ') →
    σ = σ' ∧ ((d = port r false ∧ θ = -ρ) ∨ (d = port r true ∧ θ = ρ))

namespace PortPairing

/-- The two turning ribbons of the smoothing `d₀`. -/
@[simps port side ribbon]
def turn (d₀ : Fin 4) : PortPairing where
  port := turnPort d₀
  side := portTurn d₀
  ribbon r := turnRibbon (turnPort d₀ r false) (turnPort d₀ r true)
  port_side := turnPort_portTurn d₀
  side_port := portTurn_turnPort d₀
  contDiff _ := contDiff_turnRibbon _ _
  of_le _ _ σ h := turnRibbon_of_le _ _ h σ
  of_ge _ _ σ h := turnRibbon_of_ge _ _ h σ
  mem_standardBall_iff r _ _ h := turnRibbon_mem_standardBall_iff (turnPort_neighbour d₀ r) h
  injective r := turnRibbon_injective (turnPort_neighbour d₀ r)
  injective_fderiv r := injective_fderiv_turnRibbon (turnPort_neighbour d₀ r)
  ne _ _ _ _ _ _ := turnRibbon_ne d₀ _ _
  eq_portRibbon r _ _ _ _ _ h e := turnRibbon_eq_portRibbon (turnPort_neighbour d₀ r) h e

/-- A map of the plane into space with a differentiable left inverse is immersed. -/
private theorem injective_fderiv_of_leftInverse {f : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    {g : EuclideanSpace ℝ (Fin 3) → ℝ × ℝ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (h : LeftInverse g f) (z : ℝ × ℝ) : Injective (fderiv ℝ f z) := by
  have h1 : (fderiv ℝ g (f z)).comp (fderiv ℝ f z) = ContinuousLinearMap.id ℝ (ℝ × ℝ) := by
    rw [← fderiv_comp z (hg _) (hf z), show g ∘ f = id from funext h, fderiv_id]
  exact LeftInverse.injective (g := fderiv ℝ g (f z)) fun v =>
    congrFun (congrArg DFunLike.coe h1) v

/-- A left inverse of the ribbons of the crossing. -/
private def straightInv (r : Fin 2) (q : EuclideanSpace ℝ (Fin 3)) : ℝ × ℝ :=
  ![(-q 0, 4 * (q 2 - hill (q 0))), (-q 1, 4 * (q 2 + hill (q 1)))] r

/-- The ribbons of the crossing, run through from the ports `0` and `1`. -/
private def straightRibbon (r : Fin 2) (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  ![overRibbon (-p.1, p.2), underRibbon (-p.1, p.2)] r

/-- The left inverse undoes the ribbons of the crossing. -/
private theorem straightInv_straightRibbon (r : Fin 2) :
    LeftInverse (straightInv r) (straightRibbon r) := by
  intro p
  fin_cases r
  · refine Prod.ext ?_ ?_ <;> simp [straightInv, straightRibbon, overRibbon_apply_zero,
      overRibbon_apply_two]
    ring
  · refine Prod.ext ?_ ?_ <;> simp [straightInv, straightRibbon, underRibbon_apply_one,
      underRibbon_apply_two]
    ring

/-- The ribbons of the crossing are smooth. -/
private theorem contDiff_straightRibbon (r : Fin 2) : ContDiff ℝ ∞ (straightRibbon r) := by
  have hh : ContDiff ℝ ∞ fun p : ℝ × ℝ => hill (-p.1) := contDiff_hill.comp contDiff_fst.neg
  rw [contDiff_euclidean]
  intro k
  fin_cases r
  · change ContDiff ℝ ∞ fun p : ℝ × ℝ => overRibbon (-p.1, p.2) k
    fin_cases k <;> simp [overRibbon_apply_zero, overRibbon_apply_one, overRibbon_apply_two] <;>
      fun_prop
  · change ContDiff ℝ ∞ fun p : ℝ × ℝ => underRibbon (-p.1, p.2) k
    fin_cases k <;> simp [underRibbon_apply_zero, underRibbon_apply_one, underRibbon_apply_two] <;>
      fun_prop

/-- The left inverses are differentiable. -/
private theorem differentiable_straightInv (r : Fin 2) : Differentiable ℝ (straightInv r) := by
  have hh : Differentiable ℝ hill := contDiff_hill.differentiable (by simp)
  fin_cases r
  · change Differentiable ℝ fun q : EuclideanSpace ℝ (Fin 3) =>
      (-q 0, 4 * (q 2 - hill (q 0)))
    fun_prop
  · change Differentiable ℝ fun q : EuclideanSpace ℝ (Fin 3) =>
      (-q 1, 4 * (q 2 + hill (q 1)))
    fun_prop

/-- The two ribbons of the crossing. -/
def straight : PortPairing where
  port r β := ![if β then 2 else 0, if β then 3 else 1] r
  side q := ![(0, false), (1, false), (0, true), (1, true)] q
  ribbon := straightRibbon
  port_side q := by fin_cases q <;> rfl
  side_port r β := by fin_cases r <;> cases β <;> rfl
  contDiff := contDiff_straightRibbon
  of_le r θ σ h := by
    fin_cases r
    · simpa [straightRibbon] using overRibbon_of_one_le (x := -θ) (by linarith) σ
    · simpa [straightRibbon] using underRibbon_of_one_le (y := -θ) (by linarith) σ
  of_ge r θ σ h := by
    fin_cases r
    · simpa [straightRibbon] using overRibbon_of_le_neg_one (x := -θ) (by linarith) σ
    · simpa [straightRibbon] using underRibbon_of_le_neg_one (y := -θ) (by linarith) σ
  mem_standardBall_iff r θ σ hσ := by
    have hI : |θ| ≤ 3 → -θ ∈ Icc (-3 : ℝ) 3 := fun h =>
      ⟨by linarith [(abs_le.1 h).2], by linarith [(abs_le.1 h).1]⟩
    fin_cases r
    · refine ⟨fun h => ?_, fun h => overRibbon_mem_standardBall ⟨hI h, hσ⟩⟩
      simpa [straightRibbon, overRibbon_apply_zero] using h 0
    · refine ⟨fun h => ?_, fun h => underRibbon_mem_standardBall ⟨hI h, hσ⟩⟩
      simpa [straightRibbon, underRibbon_apply_one] using h 1
  injective r := (straightInv_straightRibbon r).injective
  injective_fderiv r := injective_fderiv_of_leftInverse
    ((contDiff_straightRibbon r).differentiable (by simp)) (differentiable_straightInv r)
    (straightInv_straightRibbon r)
  ne θ σ θ' σ' hσ hσ' h := by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h
    have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h
    simp [straightRibbon, overRibbon_apply_zero, overRibbon_apply_one, overRibbon_apply_two,
      underRibbon_apply_zero, underRibbon_apply_one, underRibbon_apply_two] at h0 h1 h2
    subst h0
    rw [show θ' = 0 by linarith, neg_zero, hill_zero] at h2
    linarith [hσ.1, hσ'.2]
  eq_portRibbon r d θ σ ρ σ' hρ h := by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h
    have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h
    have hh : θ = ρ ∨ θ = -ρ → hill (-θ) = 0 := fun hθ =>
      hill_of_one_le (by rcases hθ with rfl | rfl <;> simp <;>
        rw [abs_of_nonneg (by linarith)] <;> linarith)
    fin_cases r <;> fin_cases d <;>
      simp [straightRibbon, portRibbon, KauffmanSphere.axis, overRibbon_apply_zero,
        overRibbon_apply_one, overRibbon_apply_two, underRibbon_apply_zero, underRibbon_apply_one,
        underRibbon_apply_two] at h0 h1 h2 ⊢ <;>
      first
        | linarith
        | (rw [hh (by first | exact Or.inl (by linarith) | exact Or.inr (by linarith))] at h2
           constructor <;> linarith)

end PortPairing

end RibbonSurgery

end Skein

end
