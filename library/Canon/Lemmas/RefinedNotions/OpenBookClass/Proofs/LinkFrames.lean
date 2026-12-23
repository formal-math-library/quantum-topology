/-
Tunnels of a link off a meridian and a parallel of every boundary torus.
-/
import Canon.Bridge.Proofs.Heegaard.SmoothSides
import Canon.Lemmas.FloerAnalysis.LINK.Proofs.SurfacePieces
import Canon.Lemmas.Knot.LinkFilling.Basic
import Canon.Lemmas.Manifold.DiffeomorphComp
import Canon.Lemmas.Manifold.MovePoints
import Canon.Lemmas.Manifold3.StabilisationImage

/-!
# Tunnels of a link off a meridian and a parallel of every torus

Every tube of a link has tunnels whose complement is a handlebody, off one meridian and one parallel
of each boundary torus. A diffeomorphism of the manifold that fixes the tube moves the side of a
tunnel through a given point.

## Main results

* `RefinedNotions.exists_isLinkFrame`: the tunnels.
* `RefinedNotions.exists_isLinkFrame_apply_eq`: the side of a tunnel passes through a given point.
-/

noncomputable section

open Set Filter Function Metric
open scoped Manifold ContDiff Topology Real

namespace RefinedNotions

open FloerAnalysis.Link Manifold3 Manifold3.TunnelFilling
open FloerAnalysis.Surgery (endHeight exists_endHeight_eq sidePoint sidePoint_two)

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {M : Canon.ClosedOrientedManifold 3} {n t : ℕ} {L : Knot.Link (𝓡 3) M.carrier n}
  {T : Knot.Tube L} {φ : Fin t → E3 → M.carrier} {a θ : Fin n → ℝ}

/-- The exterior of the tube with its tunnels is a handlebody, and the tunnels miss one meridian and
one parallel of every torus. -/
structure IsLinkFrame (T : Knot.Tube L) (φ : Fin t → E3 → M.carrier) (a θ : Fin n → ℝ) : Prop where
  isTunnelCharts : IsTunnelCharts T.closedTube φ
  meridian (i : Fin n) (j : Fin t) :
    Disjoint (range fun u : Circle => T i (a i, (u : ℂ))) (range (φ j))
  parallel (i : Fin n) (j : Fin t) :
    Disjoint (range fun s : ℝ => T i (s, (Circle.exp (θ i) : ℂ))) (range (φ j))
  isSplitting : IsSmoothHeegaardSplitting (t + 1) (linkBody T φ) (closure (linkBody T φ)ᶜ)

/-- **Tunnels exist.** -/
theorem exists_isLinkFrame [ConnectedSpace M.carrier] (T : Knot.Tube L) (hn : 0 < n) :
    ∃ (t : ℕ) (φ : Fin t → E3 → M.carrier) (a θ : Fin n → ℝ), IsLinkFrame T φ a θ := by
  obtain ⟨t, φ, a, θ, δ, P, H, m, Φ, hφ, hδ, -, -, -, -, hZφ, hcard, hlow, hhigh⟩ :=
    exists_linkTunnels T hn
  refine ⟨t, φ, a, θ, hφ, fun i j => (hZφ j).mono_left ?_, fun i j => (hZφ j).mono_left ?_, ?_⟩
  · exact range_subset_iff.2 fun u => mem_iUnion.2 ⟨i, _, Or.inl ⟨⟨by linarith, by linarith⟩,
      mem_sphere_zero_iff_norm.2 u.norm_coe⟩, rfl⟩
  · refine range_subset_iff.2 fun s => mem_iUnion.2 ⟨i, (s + (-⌊s / (2 * π)⌋ : ℤ) * (2 * π), _),
      Or.inr ⟨?_, mem_singleton _⟩, T.apply_add_int_mul i s _ _⟩
    have h1 := Int.floor_le (s / (2 * π))
    have h2 := Int.lt_floor_add_one (s / (2 * π))
    have e : s / (2 * π) * (2 * π) = s := div_mul_cancel₀ _ Real.two_pi_pos.ne'
    constructor <;> push_cast <;> nlinarith [Real.two_pi_pos]
  · have h := (Bridge.isSmoothHeegaardSplitting_node ⟨H, m⟩).image Φ
    have h0 := Bridge.reverse_sideBelow_zero m
    rw [neg_zero] at h0
    rw [← Bridge.sideBelow_zero m, ← h0] at h
    rw [hlow, hhigh] at h
    exact hcard ▸ h

namespace IsLinkFrame

variable (h : IsLinkFrame T φ a θ)
include h

/-- **Tunnels moved** by a diffeomorphism that is the identity on the tube. -/
theorem image (ψ : M.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ M.carrier) (hψ : ∀ x ∈ T.closedTube, ψ x = x) :
    IsLinkFrame T (fun j => ψ ∘ φ j) a θ := by
  have hpre : ψ ⁻¹' T.closedTube = T.closedTube := by
    ext x
    refine ⟨fun hx => ?_, fun hx => ?_⟩
    · have h1 := ψ.injective (hψ _ hx)
      exact h1 ▸ hx
    · rwa [mem_preimage, hψ x hx]
  have himg : ψ '' T.closedTube = T.closedTube := (image_congr hψ).trans (image_id _)
  have hbody : linkBody T (fun j => ψ ∘ φ j) = ψ '' linkBody T φ := by
    rw [linkBody, linkBody, image_union, image_iUnion, himg]
    simp only [image_comp]
  have hoff : ∀ {A : Set M.carrier} (j : Fin t), A ⊆ T.closedTube → Disjoint A (range (φ j)) →
      Disjoint A (range (ψ ∘ φ j)) := fun {A} j hA hd => by
    rw [range_comp, ← (image_congr fun x hx => hψ x (hA hx)).trans (image_id A)]
    exact disjoint_image_of_injective ψ.injective hd
  have hT : ∀ (i : Fin n) (s : ℝ) (u : Circle), T i (s, (u : ℂ)) ∈ T.closedTube := fun i s u =>
    T.apply_mem_closedTube_iff.2 u.norm_coe.le
  refine ⟨⟨fun j => ⟨ψ.isLocalDiffeomorph_diffeomorph_comp_iff.2 (h.isTunnelCharts.1 j).1,
    ψ.injective.comp (h.isTunnelCharts.1 j).2⟩, fun i j hij => ?_, fun j => ?_⟩,
    fun i j => hoff j (range_subset_iff.2 fun u => hT i _ u) (h.meridian i j),
    fun i j => hoff j (range_subset_iff.2 fun s => hT i s _) (h.parallel i j), ?_⟩
  · show Disjoint (range (ψ ∘ φ i)) (range (ψ ∘ φ j))
    rw [range_comp, range_comp]
    exact disjoint_image_of_injective ψ.injective (h.isTunnelCharts.2.1 hij)
  · rw [preimage_comp, hpre, h.isTunnelCharts.2.2 j]
  · have h1 := h.isSplitting.image ψ
    have h2 : ψ '' closure (linkBody T φ)ᶜ = closure (ψ '' linkBody T φ)ᶜ := by
      rw [← image_compl_eq (f := ψ) ψ.bijective]
      exact ψ.toHomeomorph.image_closure _
    rwa [h2, ← hbody] at h1

/-- **Some tunnel joins two tori**, if there are two. -/
theorem exists_ne {c : Fin t × Bool → Fin n}
    (hc : ∀ x (q : E3), q 2 = endHeight x.2 → φ x.1 q ∈ T.boundaryTorus (c x)) {i k : Fin n}
    (hik : i ≠ k) : ∃ j, c (j, false) ≠ c (j, true) := by
  by_contra! hcc
  let P : Fin n → Set M.carrier := fun i => T i '' (univ ×ˢ closedBall 0 1)
  let Q : Fin t → Set M.carrier := fun j =>
    φ j '' (tunnelModel ∩ {q | q 0 ^ 2 + q 1 ^ 2 ≤ 1 ∧ |q 2| ≤ 1})
  have hP : ∀ i, IsClosed (P i) := fun i => (T.isCompact_image_closedBall i 1).isClosed
  have hQ : ∀ j, IsClosed (Q j) := fun j =>
    (isCompact_tunnelPart.image (isOpenEmbedding_tunnel h.isTunnelCharts j).continuous).isClosed
  have hPP : ∀ {i k x}, x ∈ P i → x ∈ P k → i = k := by
    rintro i k _ ⟨p, -, rfl⟩ ⟨q, -, hq⟩
    exact (T.injective (s := p.1) (t := q.1) hq.symm).1
  have hPQ : ∀ {i j x}, x ∈ P i → x ∈ Q j → c (j, false) = i := by
    rintro i j _ hx ⟨q, ⟨-, -, hq⟩, rfl⟩
    have h1 : φ j q ∈ T.closedTube := mem_iUnion.2 ⟨i, hx⟩
    obtain ⟨b, hb⟩ := exists_endHeight_eq (hq.antisymm ((h.isTunnelCharts.2.2 j).subset h1))
    obtain ⟨p, ⟨-, hp⟩, hpq⟩ := hc (j, b) q hb
    have h2 := hPP ⟨p, ⟨mem_univ _, sphere_subset_closedBall hp⟩, hpq⟩ hx
    cases b
    · exact h2
    · exact (hcc j).trans h2
  have hQQ : ∀ {j l x}, x ∈ Q j → x ∈ Q l → j = l := by
    rintro j l _ ⟨q, -, rfl⟩ ⟨q', -, hq'⟩
    by_contra hjl
    exact disjoint_left.1 (h.isTunnelCharts.2.1 hjl) (mem_range_self q) ⟨q', hq'⟩
  have hcon := h.isSplitting.isSmoothHandlebody_fst.isPathConnected.isConnected.isPreconnected
  have hPL : ∀ i, (P i).Nonempty ∧ P i ⊆ linkBody T φ := fun i =>
    ⟨⟨T i (0, 0), _, ⟨mem_univ _, by simp⟩, rfl⟩, fun x hx => Or.inl (mem_iUnion.2 ⟨i, hx⟩)⟩
  obtain ⟨x, -, hx, hx'⟩ := isPreconnected_closed_iff.1 hcon
    (P i ∪ ⋃ j : {j // c (j, false) = i}, Q j) ((⋃ l : {l // l ≠ i}, P l) ∪
      ⋃ j : {j // c (j, false) ≠ i}, Q j)
    ((hP i).union (isClosed_iUnion_of_finite fun j => hQ j.1))
    ((isClosed_iUnion_of_finite fun l : {l // l ≠ i} => hP l).union
      (isClosed_iUnion_of_finite fun j : {j // c (j, false) ≠ i} => hQ j))
    (by
      rw [linkBody_eq h.isTunnelCharts]
      rintro x (hx | hx)
      · obtain ⟨l, hl⟩ := mem_iUnion.1 hx
        rcases eq_or_ne l i with rfl | hli
        · exact Or.inl (Or.inl hl)
        · exact Or.inr (Or.inl (mem_iUnion.2 ⟨⟨l, hli⟩, hl⟩))
      · obtain ⟨j, hj⟩ := mem_iUnion.1 hx
        rcases eq_or_ne (c (j, false)) i with hji | hji
        · exact Or.inl (Or.inr (mem_iUnion.2 ⟨⟨j, hji⟩, hj⟩))
        · exact Or.inr (Or.inr (mem_iUnion.2 ⟨⟨j, hji⟩, hj⟩)))
    ((hPL i).1.mono fun x hx => ⟨(hPL i).2 hx, Or.inl hx⟩)
    ((hPL k).1.mono fun x hx => ⟨(hPL k).2 hx, Or.inl (mem_iUnion.2 ⟨⟨k, hik.symm⟩, hx⟩)⟩)
  rcases hx with hx | hx <;> rcases hx' with hx' | hx'
  · obtain ⟨l, hl⟩ := mem_iUnion.1 hx'
    exact l.2 (hPP hl hx)
  · obtain ⟨l, hl⟩ := mem_iUnion.1 hx'
    exact l.2 (hPQ hx hl)
  · obtain ⟨j, hj⟩ := mem_iUnion.1 hx
    obtain ⟨l, hl⟩ := mem_iUnion.1 hx'
    exact l.2 ((hPQ hl hj).symm.trans j.2)
  · obtain ⟨j, hj⟩ := mem_iUnion.1 hx
    obtain ⟨l, hl⟩ := mem_iUnion.1 hx'
    exact l.2 (hQQ hj hl ▸ j.2)

end IsLinkFrame

/-- The complement of the closed tube of a link does not fall apart. -/
theorem isPathConnected_compl_closedTube [ConnectedSpace M.carrier] (T : Knot.Tube L) :
    IsPathConnected T.closedTubeᶜ := by
  have : LocallyPathConnectedSpace M.carrier := ChartedSpace.locallyPathConnectedSpace E3 _
  have : PathConnectedSpace M.carrier := .of_locallyPathConnectedSpace
  obtain ⟨e⟩ := T.nonempty_complement_homeomorph_interior_exterior
  have h := T.isPathConnected_complementOf Finset.univ
  rw [L.complementOf_univ] at h
  have : PathConnectedSpace L.complement := isPathConnected_iff_pathConnectedSpace.1 h
  rw [← T.interior_exterior, isPathConnected_iff_pathConnectedSpace]
  exact e.surjective.pathConnectedSpace e.continuous

/-- **Tunnels through a point.** A link with two components has tunnels one of which has the given
point on its side. -/
theorem exists_isLinkFrame_apply_eq [ConnectedSpace M.carrier] (T : Knot.Tube L) (hn : 1 < n)
    {x : M.carrier} (hx : x ∉ T.closedTube) :
    ∃ (t : ℕ) (φ : Fin t → E3 → M.carrier) (a θ : Fin n → ℝ) (j : Fin t),
      IsLinkFrame T φ a θ ∧ φ j (sidePoint (1 / 2) 1) = x := by
  obtain ⟨t, φ, a, θ, h⟩ := exists_isLinkFrame T (zero_lt_one.trans hn)
  obtain ⟨c, hc⟩ := exists_endTorus h.isTunnelCharts
  obtain ⟨j, -⟩ := h.exists_ne hc (i := ⟨0, by omega⟩) (k := ⟨1, hn⟩) (by simp)
  have hj : φ j (sidePoint (1 / 2) 1) ∉ T.closedTube := fun hT => by
    have h1 : (1 : ℝ) ≤ |sidePoint (1 / 2) 1 2| := (h.isTunnelCharts.2.2 j).subset hT
    rw [sidePoint_two] at h1
    norm_num [abs_of_pos] at h1
  have hT := (isPathConnected_compl_closedTube T).isConnected.isPreconnected
  obtain ⟨ψ, hψ, hψT, -⟩ := Manifold.exists_diffeomorph_apply_eq_of_isPreconnected (I := 𝓡 3)
    T.isClosed_closedTube.isOpen_compl hT (fun _ _ => BoundarylessManifold.isInteriorPoint) hj hx
  exact ⟨t, _, a, θ, j, h.image ψ fun y hy => hψT y (not_not.2 hy), hψ⟩

end RefinedNotions

end
