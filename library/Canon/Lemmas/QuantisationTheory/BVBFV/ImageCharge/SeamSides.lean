/-
The two sides of a seam in the frame of an immersion.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.ImageCharge.SeamImmersion

/-!
# The two sides of a seam

Near the seam the images of the two pieces are the two signs of the height of a seam frame: the
height has inward derivative of opposite signs on the two copies, the folding map is closed and
the points of height zero are on the seam.

## Main results

* `QuantisationTheory.BVBFV.eventually_mem_range_fold`: the two signs.
-/

open Set Filter Function
open scoped Manifold ContDiff Topology
open Manifold BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n N : ℕ} {P₁ P₂ P : PolarisedManifold n} {A : AngularForm.Data (𝓡∂ (n + 1)) P.M N}
  {es : P.M → EuclideanSpace ℝ (Fin N)} {t : P.M → ℝ} {ν : EuclideanSpace ℝ (Fin N)}
  {r : P.M → P.M} {W : Set P.M} (G : BoundaryGluing P₁ P₂ P)
  (hW : SeamRegularisation.IsSeamFrame A es t ν W)
  (hsW : range G.seam ⊆ W) (ht0 : ∀ x ∈ W, (t x = 0 ↔ x ∈ range G.seam) ∧ (t x = 0 → r x = x))
  (hpos : ∀ s, 0 < mvfderiv (𝓡∂ (n + 1)) (t ∘ (G.fold ∘ Sum.inl)) (P₁.incl (G.seam₁ s))
    (EuclideanSpace.single 0 1))
  (hneg : ∀ s, mvfderiv (𝓡∂ (n + 1)) (t ∘ (G.fold ∘ Sum.inr)) (P₂.incl (G.seam₂ s))
    (EuclideanSpace.single 0 1) < 0)

include hW hsW ht0 hpos hneg in
/-- **The two sides of the seam.**  Near the seam the image of the first piece is where the height
is not negative, that of the second where it is not positive. -/
theorem eventually_mem_range_fold (s : G.S) :
    ∀ᶠ x in 𝓝 (G.seam s), (x ∈ range (G.fold ∘ Sum.inl) ↔ 0 ≤ t x) ∧
      (x ∈ range (G.fold ∘ Sum.inr) ↔ t x ≤ 0) := by
  obtain ⟨-, ⟨-, hemb, -, -⟩, -, -, -, ⟨hπ, hπp, hπs, -⟩, ⟨hjp, hjm, hpre, -⟩, -⟩ :=
    G.isCutAlong
  have hfib : ∀ z ∈ G.fold ⁻¹' {G.seam s}, ∀ᶠ y in 𝓝 z,
      Sum.elim (fun _ => 0 ≤ t (G.fold y)) (fun _ => t (G.fold y) ≤ 0) y := by
    intro z hz
    obtain ⟨hzb, hzn⟩ := eventually_mem_range_of_copy G.isCutAlong
      ((Set.ext_iff.1 hpre z).1 ⟨s, hz.symm⟩)
    have hz0 : ∀ᶠ y in 𝓝 z, (𝓡∂ (n + 1)).IsBoundaryPoint y → t (G.fold y) = 0 :=
      hzn.mono fun y hy hyb => (ht0 _ (hsW (hy hyb))).1.2 (hy hyb)
    rcases (Set.ext_iff.1 hpre z).1 ⟨s, hz.symm⟩ with ⟨u, rfl⟩ | ⟨u, rfl⟩
    · have h1 := eventually_nonneg_of_mfderiv_pos (hW.contMDiff_height.comp hπ) hzb hz0
        (lt_of_lt_of_eq (hpos u)
          (DFunLike.congr_fun (Manifold.mfderiv_comp_inl (t ∘ G.fold) _) _))
      filter_upwards [h1, isOpen_range_inl.mem_nhds (mem_range_self _)] with y hy hy'
      obtain ⟨x, rfl⟩ := hy'
      exact hy.1
    · have h1 := eventually_nonneg_of_mfderiv_pos ((hW.contMDiff_height.comp hπ).neg) hzb
        (hz0.mono fun y hy hyb => neg_eq_zero.2 (hy hyb))
        (lt_of_lt_of_eq (neg_pos.2 (lt_of_eq_of_lt
          (DFunLike.congr_fun (Manifold.mfderiv_comp_inr (t ∘ G.fold) _) _).symm (hneg u)))
          (DFunLike.congr_fun mvfderiv_neg _).symm)
      filter_upwards [h1, isOpen_range_inr.mem_nhds (mem_range_self _)] with y hy hy'
      obtain ⟨x, rfl⟩ := hy'
      exact neg_nonneg.1 hy.1
  filter_upwards [hπp.isClosedMap.eventually_nhds_fiber _ hfib,
    hW.isOpen.mem_nhds (hsW ⟨s, rfl⟩)] with x hx hxW
  obtain ⟨y, rfl⟩ := hπs x
  have hboth : t (G.fold y) = 0 → G.fold y ∈ range (G.fold ∘ Sum.inl) ∧
      G.fold y ∈ range (G.fold ∘ Sum.inr) := fun h => by
    obtain ⟨u, hu⟩ := (ht0 _ hxW).1.1 h
    exact ⟨⟨_, (congrFun hjp u).trans hu⟩, ⟨_, (congrFun hjm u).trans hu⟩⟩
  refine ⟨⟨?_, fun h => ?_⟩, ⟨?_, fun h => ?_⟩⟩
  · rintro ⟨z, hz⟩
    exact hz ▸ hx (Sum.inl z) hz
  · rcases y with z | z
    · exact ⟨z, rfl⟩
    · exact (hboth (le_antisymm (hx (Sum.inr z) rfl) h)).1
  · rintro ⟨z, hz⟩
    exact hz ▸ hx (Sum.inr z) hz
  · rcases y with z | z
    · exact (hboth (le_antisymm h (hx (Sum.inl z) rfl))).2
    · exact ⟨z, rfl⟩

end QuantisationTheory.BVBFV

end
