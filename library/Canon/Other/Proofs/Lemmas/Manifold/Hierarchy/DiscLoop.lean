import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.DiscStep
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.EssentialDisc
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.NearbyLevel

/-!
# Disc cuts until the edge is injective

While some loop of the edge of a compact side is essential there and bounds a singular disc in the
side, the side moved to a small height can be cut along a meridian disc with smaller edge weight.
So what holds for sides without such loops, and passes back along these cuts, holds for all
compact sides in which spheres bound balls.

## Main definitions

* `Canon.Chartwise.HasInjectiveEdge`

## Main results

* `Canon.Chartwise.SpheresBoundBalls.of_segments`
* `Canon.Chartwise.IsCompactSide.induction_disc`
-/

noncomputable section

open Set Metric Function Topology
open scoped Manifold ContDiff

namespace Canon.Chartwise

variable {N : Type*} [TopologicalSpace N] [T2Space N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]

/-- Every loop of the edge that bounds a singular disc in the side is null in the edge. -/
def HasInjectiveEdge (h : N → ℝ) : Prop :=
  ∀ (F : EuclideanSpace ℝ (Fin 2) → N)
    (γ : C(sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, {x // h x = 0})),
    ContinuousOn F (closedBall 0 1) → (∀ p ∈ closedBall 0 1, 0 ≤ h (F p)) →
      (∀ p, (γ p : N) = F p) → γ.Nullhomotopic

/-- Spheres bound balls in a part of a set when they do in the set and each point outside the part
lies in a preconnected set outside it which is in no open ball of the set. -/
theorem SpheresBoundBalls.of_not_subset_ball {P O : Set N} (hb : SpheresBoundBalls P) (hO : O ⊆ P)
    (hesc : ∀ y ∈ P, y ∉ O → ∃ C : Set N, IsPreconnected C ∧ y ∈ C ∧ Disjoint C O ∧
      ∀ Φ : OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin 3)), Φ.target = univ →
        Φ.symm '' closedBall 0 1 ⊆ P → ¬ C ⊆ Φ.symm '' ball 0 1) :
    SpheresBoundBalls O := by
  intro U f hU hf hreg hsub hsph
  obtain ⟨Φ, h1, h2, h3, h4, h5⟩ := hb U f hU hf hreg (hsub.trans hO) hsph
  refine ⟨Φ, h1, h2, h3, h4, ?_⟩
  rintro _ ⟨q, hq, rfl⟩
  by_contra hle
  obtain ⟨C, hC, hxC, hC₁, hout⟩ := hesc _ (h5 (mem_image_of_mem _ hq)) hle
  have hrim : ∀ w ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, Φ.symm w ∈ O := fun w hw =>
    hsub (h4.superset (mem_image_of_mem _ hw))
  have hq1 : q ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) 1 := mem_ball_zero_iff.2
    ((mem_closedBall_zero_iff.1 hq).lt_of_ne fun heq =>
      hle (hrim q (mem_sphere_zero_iff_norm.2 heq)))
  have hsrc : ∀ s : Set (EuclideanSpace ℝ (Fin 3)), s ⊆ Φ.target := fun s => h3 ▸ subset_univ s
  have hball : IsOpen (Φ.symm '' ball 0 1) :=
    Φ.symm.isOpen_image_of_subset_source isOpen_ball (hsrc _)
  have hclosed : IsClosed (Φ.symm '' closedBall 0 1) :=
    ((isCompact_closedBall _ _).image_of_continuousOn (Φ.continuousOn_symm.mono (hsrc _))).isClosed
  have hcover : C ⊆ Φ.symm '' ball 0 1 ∪ (Φ.symm '' closedBall 0 1)ᶜ := fun z hz =>
    or_iff_not_imp_right.2 fun hzc => by
      obtain ⟨w, hw, rfl⟩ := not_not.1 hzc
      exact ⟨w, mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hw).lt_of_ne fun heq =>
        disjoint_left.1 hC₁ hz (hrim w (mem_sphere_zero_iff_norm.2 heq))), rfl⟩
  exact hout Φ h3 h5 (hC.subset_left_of_subset_union hball hclosed.isOpen_compl
    (disjoint_compl_right.mono_left (image_mono ball_subset_closedBall)) hcover
    ⟨_, hxC, mem_image_of_mem _ hq1⟩)

/-- Spheres bound balls in a part of the open side when they do in the open side and from each
point outside the part a preconnected set outside it leads to the edge. -/
theorem SpheresBoundBalls.of_escape {h : N → ℝ} {O : Set N}
    (hb : SpheresBoundBalls {x | 0 < h x}) (hO : O ⊆ {x | 0 < h x})
    (hesc : ∀ y, 0 < h y → y ∉ O →
      ∃ C : Set N, IsPreconnected C ∧ y ∈ C ∧ Disjoint C O ∧ ∃ z ∈ C, h z = 0) :
    SpheresBoundBalls O :=
  hb.of_not_subset_ball hO fun y hy hyO =>
    let ⟨C, hC, hyC, hCO, z, hz, hz0⟩ := hesc y hy hyO
    ⟨C, hC, hyC, hCO, fun _ _ hsub hin =>
      (hsub (image_mono ball_subset_closedBall (hin hz)) : 0 < h z).ne' hz0⟩

/-- Spheres bound balls above a height when they do in the side and the points below the height
are joined to the edge below it. -/
theorem SpheresBoundBalls.of_segments {h : N → ℝ} {ε : ℝ} (hb : SpheresBoundBalls {x | 0 < h x})
    (hε : 0 ≤ ε) (hseg : ∀ y, 0 ≤ h y → h y ≤ ε →
      ∃ C : Set N, IsPreconnected C ∧ y ∈ C ∧ (∀ z ∈ C, h z ≤ ε) ∧ ∃ z ∈ C, h z = 0) :
    SpheresBoundBalls {x | 0 < h x - ε} := by
  refine hb.of_escape (fun x hx => hε.trans_lt (sub_pos.1 hx)) fun y hy hle => ?_
  obtain ⟨C, hC, hyC, hCε, hz⟩ := hseg y hy.le (not_lt.1 fun hlt => hle (sub_pos.2 hlt))
  exact ⟨C, hC, hyC, disjoint_left.2 fun z hz hzO => (hCε z hz).not_gt (sub_pos.1 hzO), hz⟩

/-- What holds for sides with injective edge and passes back along disc cuts of a side moved to a
small height holds for every compact side in which spheres bound balls. The height may be as small
as a given property `R` of small heights requires, and the rim of each cut bounds no disc in the
edge. -/
theorem IsCompactSide.induction_disc [SigmaCompactSpace N] [IsManifold (𝓡 3) ∞ N]
    {Q : (N → ℝ) → Prop} {R : (N → ℝ) → ℝ → Prop}
    (small : ∀ h, IsCompactSide h → ∃ δ > (0 : ℝ), ∀ ε, 0 ≤ ε → ε ≤ δ → R h ε)
    (base : ∀ h, IsCompactSide h → SpheresBoundBalls {x | 0 < h x} → HasInjectiveEdge h → Q h)
    (cut : ∀ (h : N → ℝ) (ε : ℝ) (e : OpenPartialHomeomorph (ℂ × ℝ) N) (τ : ℝ) (h₁ : N → ℝ),
      IsCompactSide h → SpheresBoundBalls {x | 0 < h x} → 0 < ε → R h ε →
        IsCompactSide (fun x => h x - ε) → SpheresBoundBalls {x | 0 < h x - ε} →
        IsMeridianChart (fun x => h x - ε) e →
        ¬ BoundsDiscIn {x | h x - ε = 0} ((fun z : ℂ => e (z, (0 : ℝ))) '' sphere 0 1) →
        IsHandleCut (fun x => h x - ε) e τ h₁ → SpheresBoundBalls {x | 0 < h₁ x} → Q h₁ → Q h)
    {h : N → ℝ} (hh : IsCompactSide h) (hb : SpheresBoundBalls {x | 0 < h x}) : Q h := by
  induction hn : surfaceWeight {x // h x = 0} using Nat.strong_induction_on generalizing h with
  | _ n ih =>
  by_cases hinj : HasInjectiveEdge h
  · exact base h hh hb hinj
  obtain ⟨F, γ, hF, hF0, hγ, hnull⟩ : ∃ (F : EuclideanSpace ℝ (Fin 2) → N)
      (γ : C(sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, {x // h x = 0})),
      ContinuousOn F (closedBall 0 1) ∧ (∀ p ∈ closedBall 0 1, 0 ≤ h (F p)) ∧
        (∀ p, (γ p : N) = F p) ∧ ¬ γ.Nullhomotopic := by
    simpa [HasInjectiveEdge] using hinj
  obtain ⟨δ₁, hδ₁, hdisc⟩ := hh.exists_essential_meridianChart hF hF0 γ hγ hnull
  obtain ⟨δ₂, hδ₂, hlev⟩ := hh.exists_nearby_levels
  obtain ⟨δ₃, hδ₃, hR⟩ := small h hh
  set ε := min (min δ₁ δ₂) δ₃
  have hε : 0 < ε := lt_min (lt_min hδ₁ hδ₂) hδ₃
  obtain ⟨hhε, e, he, hno⟩ := hdisc ε hε ((min_le_left _ _).trans (min_le_left _ _))
  obtain ⟨-, ⟨θ⟩, hseg⟩ := hlev ε hε.le ((min_le_left _ _).trans (min_le_right _ _))
  obtain ⟨τ, hτ, hslab⟩ := exists_slab_subset e.open_source he.disc_subset
  obtain ⟨h₁, hc⟩ := he.exists_isHandleCut hhε.contMDiff hhε.regular hτ (hslab τ le_rfl)
  have hbε := hb.of_segments hε.le hseg
  have hb₁ := hc.spheresBoundBalls he hbε
  have hlt := hc.surfaceWeight_zeros_lt he hhε hno
  rw [← surfaceWeight_congr θ, hn] at hlt
  exact cut h ε e τ h₁ hh hb hε (hR ε hε.le (min_le_right _ _)) hhε hbε he hno hc hb₁
    (ih _ hlt (hc.isCompactSide he hhε) hb₁ rfl)

end Canon.Chartwise
