/-
Engulfing a compact set of a surface with ends into a compact piece.
-/
import Canon.Lemmas.Bordism.GenusAnnulus
import Canon.Lemmas.Skein.FiniteGeneration.EndBordism
import Canon.Lemmas.Skein.FiniteGeneration.EndPush
import Canon.Lemmas.Skein.FiniteGeneration.FamilyComp

/-!
# Engulfing through the annuli of the ends

Let `F` be an oriented surface with end charts `e j`, let `f` be a continuous function on `F`
with compact sublevel sets, and let `c₁ < c₀ < c₂` be three bicollared levels in the ends.  A
compact set `K` in the interior of the piece cut off at the level `c₂` is moved into the interior
of the piece cut off at the level `c₀` as soon as, for each end, a family of maps supported in
the annulus of the end between the levels `c₁` and `c₂` moves the part of `K` in that annulus
there (`Surface.IsEndLevel.exists_family_of_forall`): the annuli are pairwise disjoint, so the
families can be composed, and the rest of `K` already lies in the piece cut off at the level
`c₁`.

The families for the ends exist: the annulus of an end between two bicollared levels is a bordism
from the circle to the circle (`Surface.IsEndLevel.exists_bordism_endAnnulus`) which is
homeomorphic to `Circle × [0, 1]`, so it is connected of genus zero, and a compact set that misses
its outer circle can be pushed across it into any neighbourhood of its inner circle
(`BordismB.exists_push_of_annulus`).  This gives the engulfing statement
`Surface.IsEndLevel.exists_family`.

## Main results

* `Surface.IsEndLevel.exists_family_of_forall`: engulfing from pushes in the annuli of the ends.
* `Surface.IsEndLevel.exists_family`: every compact set in the interior of the piece cut off at
  the level `c₂` is moved into the interior of the piece cut off at the level `c₀` by a smooth
  family of injective orientation-preserving maps starting at the identity.
-/

open scoped Manifold ContDiff Topology
open Set Metric Jordan

noncomputable section

namespace Surface

namespace IsEndLevel

variable {F : Type*} [TopologicalSpace F] [T2Space F] [LocallyCompactSpace F]
  [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F]
  {o : Manifold.Orientation (𝓡∂ 2) F} {f : F → ℝ} {c₁ c₀ c₂ : ℝ} {ι : Type*} [Finite ι]
  {e : ι → OpenPartialHomeomorph ℂ F}

/-- **Engulfing from pushes in the annuli of the ends.**  Let `c₁ < c₀ < c₂` be bicollared
levels in the ends of `F` and `K` a subset of the interior of the piece cut off at the level
`c₂`.  Suppose that for each end `j` there is a smooth family `Φ j u` of maps of `F`, starting at
the identity, injective and orientation-preserving for `0 ≤ u ≤ 1` and the identity off the
annulus of the end between the levels `c₁` and `c₂`, such that `Φ j 1` carries the part of `K`
in that annulus into the interior of the piece cut off at the level `c₀`.  Then there is one such
family which carries all of `K` into the interior of the piece cut off at the level `c₀`. -/
theorem exists_family_of_forall (h₁ : IsEndLevel e f c₁) (h₀ : IsEndLevel e f c₀)
    (h₂ : IsEndLevel e f c₂) (D₁ : LevelCollar o f c₁) (D₀ : LevelCollar o f c₀)
    (D₂ : LevelCollar o f c₂) (h10 : c₁ < c₀) {K : Set F}
    (hK : K ⊆ interior (endPiece e f c₂)) (Φ : ι → ℝ → F → F)
    (hΦ : ∀ j, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) (𝓡∂ 2) ∞ fun p : ℝ × F => Φ j p.1 p.2)
    (h0 : ∀ j x, Φ j 0 x = x) (hinj : ∀ j, ∀ u ∈ Icc (0 : ℝ) 1, Function.Injective (Φ j u))
    (ho : ∀ j, ∀ u ∈ Icc (0 : ℝ) 1, o.Preserves o (Φ j u))
    (hsupp : ∀ j u x, x ∉ endAnnulus (e j) f c₁ c₂ → Φ j u x = x)
    (hpush : ∀ j, ∀ x ∈ K ∩ endAnnulus (e j) f c₁ c₂, Φ j 1 x ∈ interior (endPiece e f c₀)) :
    ∃ Ψ : ℝ → F → F, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) (𝓡∂ 2) ∞ (fun p : ℝ × F => Ψ p.1 p.2) ∧
      (∀ x, Ψ 0 x = x) ∧ (∀ u ∈ Icc (0 : ℝ) 1, Function.Injective (Ψ u)) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, o.Preserves o (Ψ u)) ∧
      ∀ x ∈ K, Ψ 1 x ∈ interior (endPiece e f c₀) := by
  obtain ⟨Ψ, hΨ, hΨ0, hΨinj, hΨo, hΨA, hΨoff⟩ :=
    Skein.exists_family_of_pairwise_disjoint (o := o) (fun j => endAnnulus (e j) f c₁ c₂)
      (fun i j hij => h₂.disjoint_endAnnulus D₂ hij) Φ hΦ h0 hinj ho hsupp
  refine ⟨Ψ, hΨ, hΨ0, hΨinj, hΨo, fun x hx => ?_⟩
  by_cases hxA : x ∈ ⋃ j, endAnnulus (e j) f c₁ c₂
  · obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hxA
    rw [hΨA j 1 (right_mem_Icc.2 zero_le_one) x hj]
    exact hpush j x ⟨hx, hj⟩
  · rw [hΨoff 1 x hxA]
    rcases h₁.endPiece_subset_union c₂ (interior_subset (hK hx)) with h | h
    · exact h₁.endPiece_subset_interior h₀ D₁ D₀ h10 (interior_subset h)
    · exact absurd h hxA

end IsEndLevel

namespace IsEndLevel

variable {F : Type} [TopologicalSpace F] [T2Space F] [LocallyCompactSpace F]
  [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F]
  [BoundarylessManifold (𝓡∂ 2) F] {o : Manifold.Orientation (𝓡∂ 2) F} {f : F → ℝ}
  {c₁ c₀ c₂ : ℝ} {ι : Type*} [Finite ι] {e : ι → OpenPartialHomeomorph ℂ F}

/-- **Engulfing into a compact piece.**  Let `c₁ < c₀ < c₂` be bicollared levels in the ends of
the oriented surface `F`.  Every compact set `K` in the interior of the piece cut off at the
level `c₂` is moved into the interior of the piece cut off at the level `c₀` along the surface:
there is a smooth family `Φ u` of maps of `F`, starting at the identity, injective and
orientation-preserving for `0 ≤ u ≤ 1`, such that `Φ 1` carries `K` into that interior.  The
family pushes the part of `K` in the annulus of each end between the levels `c₁` and `c₂` across
the annulus, towards its circle at the level `c₁`. -/
theorem exists_family (h₁ : IsEndLevel e f c₁) (h₀ : IsEndLevel e f c₀)
    (h₂ : IsEndLevel e f c₂) (D₁ : LevelCollar o f c₁) (D₀ : LevelCollar o f c₀)
    (D₂ : LevelCollar o f c₂) (h10 : c₁ < c₀) (h02 : c₀ < c₂) {K : Set F} (hK : IsCompact K)
    (hKc : K ⊆ interior (endPiece e f c₂)) :
    ∃ Φ : ℝ → F → F, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) (𝓡∂ 2) ∞ (fun q : ℝ × F => Φ q.1 q.2) ∧
      (∀ x, Φ 0 x = x) ∧ (∀ u ∈ Icc (0 : ℝ) 1, Function.Injective (Φ u)) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, o.Preserves o (Φ u)) ∧
      ∀ x ∈ K, Φ 1 x ∈ interior (endPiece e f c₀) := by
  have hzero : (Manifold.halfLineMk 0).1 0 = (0 : ℝ) :=
    Manifold.halfLineCoord_mk_of_nonneg le_rfl
  -- the push in each end
  have hpush : ∀ j : ι, ∃ Φ : ℝ → F → F,
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) (𝓡∂ 2) ∞ (fun q : ℝ × F => Φ q.1 q.2) ∧
      (∀ x, Φ 0 x = x) ∧ (∀ u ∈ Icc (0 : ℝ) 1, Function.Injective (Φ u)) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, o.Preserves o (Φ u)) ∧
      (∀ u x, x ∉ endAnnulus (e j) f c₁ c₂ → Φ u x = x) ∧
      ∀ x ∈ K ∩ endAnnulus (e j) f c₁ c₂, Φ 1 x ∈ interior (endPiece e f c₀) := by
    intro j
    obtain ⟨X, i, hi, hinj, hr, hloc, ⟨φ⟩, ε, hε, hin, hout⟩ :=
      h₁.exists_bordism_endAnnulus h₂ D₁ D₂ (h10.trans h02) j
    have hconn : ConnectedSpace X.carrier := BordismB.connectedSpace_of_homeomorph_annulus X φ
    have hKd : ∀ w : Circle, i (X.outCollar (Manifold.halfLineMk 0, w)) ∉ K := by
      intro w hw
      obtain ⟨y, hy, hyw⟩ := hout (Manifold.halfLineMk 0, w) (by rw [hzero]; exact hε)
      rw [hzero, neg_zero] at hyw
      have hfr : i (X.outCollar (Manifold.halfLineMk 0, w)) ∈ frontier (endPiece e f c₂) := by
        rw [h₂.frontier_endPiece D₂, hyw]
        exact Set.mem_iUnion.2 ⟨j, hy ▸ D₂.mem_circle_mk y⟩
      rw [h₂.isClosed_endPiece.frontier_eq] at hfr
      exact hfr.2 (hKc hw)
    have hVin : ∀ w : Circle, i (X.inCollar (Manifold.halfLineMk 0, w)) ∈
        interior (endPiece e f c₀) := by
      intro w
      obtain ⟨y, hy, hyw⟩ := hin (Manifold.halfLineMk 0, w) (by rw [hzero]; exact hε)
      rw [hzero] at hyw
      rw [hyw]
      exact h₁.β_mem_interior_endPiece h₀ D₁ D₀ h10 hy le_rfl D₁.δ_pos (sub_pos.2 h10)
    obtain ⟨Φ, hΦ, hΦ0, hΦinj, hΦo, hΦoff, -, hΦK⟩ :=
      BordismB.exists_push_of_annulus o X (BordismB.genus_eq_zero_of_homeomorph_annulus X φ)
        hi.continuous hinj (fun x hx => (hloc x hx).1) hK hKd isOpen_interior hVin
    refine ⟨Φ, hΦ, hΦ0, fun u _ => hΦinj u, fun u _ => hΦo u, fun u x hx => ?_, fun x hx => ?_⟩
    · exact hΦoff u x (hr ▸ hx)
    · exact hΦK x ⟨hx.1, hr ▸ hx.2⟩
  choose Φ hΦ hΦ0 hΦinj hΦo hΦsupp hΦK using hpush
  exact h₁.exists_family_of_forall h₀ h₂ D₁ D₀ D₂ h10 hKc Φ hΦ hΦ0 hΦinj hΦo hΦsupp hΦK

end IsEndLevel

end Surface
