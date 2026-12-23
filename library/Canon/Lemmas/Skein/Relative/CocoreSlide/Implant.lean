/-
Isotopies of space implanted in a chart move relative framed links by isotopies of bands.
-/
import Canon.Lemmas.Skein.Relative.Push
import Canon.Lemmas.Skein.Fibred.Implant

/-!
# Moving a relative framed link inside a chart

Let `χ` be an injective local diffeomorphism of `ℝ³` into a manifold `W` and `D` a compactly
supported isotopy of `ℝ³` whose support lies in the cube of half-width `5 / 2`, inside the
standard ball.  Implanted through `χ`, the isotopy moves every relative framed link `K` of a
region `N` whose part in the image of the standard ball stays in the interior of `N` during the
motion: the moved link is joined to `K` by an isotopy of bands of `N`, it agrees with `K` outside
the image of the standard ball, and inside it is the image of the moved picture.

## Main results

* `Skein.IsRelLinkParam.exists_relBandIsotopic_implant`: the statement above.
-/

open scoped Manifold ContDiff

open Set

namespace Skein

open BallStandard

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [T2Space W] [IsManifold I ∞ W] {N : Set W} {k : ℕ} {ξ : Fin k → ℝ → W}

/-- **Moving a relative framed link inside a chart.**  Let `χ` be an injective local
diffeomorphism of `ℝ³` into `W`, and `D` a compactly supported isotopy of `ℝ³` supported in the
cube of half-width `5 / 2`.  Let `(b, a)` parametrise a relative framed link of the region `N`
which meets the image of the standard ball in the image of a set `P`, its centre lines in the
image of a set `Q`, and suppose that the points of `P` in the standard ball stay in the interior
of `N`, seen through `χ`, during the isotopy.  Then the link is joined by an isotopy of bands of
`N` to a parametrised link which meets the image of the standard ball in the image of `D 1 '' P`,
with its centre lines in that of `D 1 '' Q`, and agrees with it outside. -/
theorem IsRelLinkParam.exists_relBandIsotopic_implant {χ : E3 → W} (hχ : Function.Injective χ)
    (hloc : IsLocalDiffeomorph 𝓘(ℝ, E3) I ∞ χ) {D : ℝ → E3 → E3}
    (hD : Fibred.IsCompactIsotopy D (centredCube (5 / 2))) {n m : ℕ} {b : Fin n → ℝ × ℝ → W}
    {a : Fin m → ℝ × ℝ → W} (hp : IsRelLinkParam I N ξ b a) {P Q : Set E3}
    (hKP : (bandSet b ∪ arcSet a) ∩ χ '' standardBall = χ '' (P ∩ standardBall))
    (hQ : relCoreSet b a ∩ χ '' standardBall = χ '' (Q ∩ standardBall))
    (hmove : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p ∈ P ∩ standardBall, χ (D s p) ∈ interior N) :
    ∃ (b' : Fin n → ℝ × ℝ → W) (a' : Fin m → ℝ × ℝ → W),
      IsRelLinkParam I N ξ b' a' ∧
      Directed.RelBandIsotopic I N ξ (bandSet b ∪ arcSet a) (bandSet b' ∪ arcSet a') ∧
      (bandSet b' ∪ arcSet a') ∩ χ '' standardBall = χ '' (D 1 '' (P ∩ standardBall)) ∧
      (bandSet b' ∪ arcSet a') \ χ '' standardBall =
        (bandSet b ∪ arcSet a) \ χ '' standardBall ∧
      relCoreSet b' a' ∩ χ '' standardBall = χ '' (D 1 '' (Q ∩ standardBall)) := by
  set K : Set W := bandSet b ∪ arcSet a with hKdef
  have hK : Directed.IsRelLink I N ξ K := ⟨n, m, b, a, hp, rfl⟩
  obtain ⟨Ξ, hΞ, hΞ0, hΞχ, hΞid⟩ := Fibred.exists_diffeomorph_family_of_isCompactIsotopy hχ hloc hD
  have hcube : centredCube (5 / 2) ⊆ standardBall := fun p hp i => (hp i).trans (by norm_num)
  -- the isotopy of `ℝ³` preserves its support and the standard ball
  have hDcube : ∀ s, ∀ p ∈ centredCube (5 / 2), D s p ∈ centredCube (5 / 2) := by
    intro s p hp
    by_contra hq
    have he : D s p = p := (hD.2.2.1 s).1 (hD.2.2.2.2.2 s _ hq)
    exact hq (he.symm ▸ hp)
  have hDball : ∀ s, ∀ p ∈ standardBall, D s p ∈ standardBall := by
    intro s p hp
    by_cases hpc : p ∈ centredCube (5 / 2)
    · exact hcube (hDcube s p hpc)
    · rwa [hD.2.2.2.2.2 s p hpc]
  -- the points of the image of the ball are interior points of `W`
  have hintW : ∀ p, I.IsInteriorPoint (χ p) := fun p =>
    ((hloc p).isInteriorPoint_iff (by simp)).1 BoundarylessManifold.isInteriorPoint
  -- the points of the link in the image of the support
  have hmem : ∀ p ∈ centredCube (5 / 2), χ p ∈ K → p ∈ P ∩ standardBall := by
    intro p hp hpK
    have h1 : χ p ∈ χ '' (P ∩ standardBall) :=
      hKP ▸ ⟨hpK, mem_image_of_mem χ (hcube hp)⟩
    obtain ⟨q, hq, hqp⟩ := h1
    rwa [← hχ hqp]
  -- a point of the link off the boundary of the region stays off it, one on it is not moved
  have hint : ∀ u ∈ Icc (0 : ℝ) 1, ∀ x ∈ K, x ∉ regionBoundary I N →
      Ξ u x ∈ N \ regionBoundary I N := by
    intro u hu x hx hx'
    by_cases hxs : x ∈ χ '' centredCube (5 / 2)
    · obtain ⟨p, hp', rfl⟩ := hxs
      rw [hΞχ]
      exact mem_diff_regionBoundary_iff.2 ⟨hmove u hu p (hmem p hp' hx), hintW _⟩
    · rw [hΞid u x hxs]
      exact ⟨hK.link_subset hx, hx'⟩
  have hfix : ∀ u ∈ Icc (0 : ℝ) 1, ∀ x ∈ K, x ∈ regionBoundary I N → Ξ u x = x := by
    intro u hu x hx hx'
    refine hΞid u x fun hxs => ?_
    obtain ⟨p, hp', rfl⟩ := hxs
    have h1 := hmove 0 (left_mem_Icc.2 zero_le_one) p (hmem p hp' hx)
    rw [hD.2.1 p] at h1
    exact (mem_diff_regionBoundary_iff.2 ⟨h1, hintW p⟩).2 hx'
  have hder : ∀ u, ∀ x ∈ K, Function.Injective (mfderiv I I (Ξ u) x) := fun u x _ =>
    injective_mfderiv_of_leftInverse ((Ξ u).contMDiff.mdifferentiableAt (by simp))
      ((Ξ u).symm.contMDiff.mdifferentiableAt (by simp)) (Ξ u).symm_apply_apply
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hiso := hK.relBandIsotopic_image_of_fixed (fun u => Ξ u) hΞ
    (fun u _ => (Ξ u).injective.injOn) (fun u _ => hder u) hint hfix
  have h0 : Ξ 0 '' K = K := (image_congr fun x _ => hΞ0 x).trans (image_id' K)
  rw [h0] at hiso
  have himg : bandSet (fun i q => Ξ 1 (b i q)) ∪ arcSet (fun j q => Ξ 1 (a j q)) = Ξ 1 '' K := by
    rw [hKdef, image_union, bandSet_comp, arcSet_map]
  refine ⟨fun i q => Ξ 1 (b i q), fun j q => Ξ 1 (a j q),
    hp.comp_left (Ξ 1).contMDiff (Ξ 1).injective.injOn (hder 1) (hint 1 h1)
      (fun x hx hx' => by rw [hfix 1 h1 x hx hx']; exact ⟨hK.link_subset hx, hx'⟩)
      fun i t _ hx hx' => hfix 1 h1 _ hx hx', ?_⟩
  have hin : Ξ 1 '' (K ∩ χ '' standardBall) = χ '' (D 1 '' (P ∩ standardBall)) := by
    rw [hKP, image_image, image_image]
    exact image_congr fun p _ => hΞχ 1 p
  have hout : Ξ 1 '' (K \ χ '' standardBall) = K \ χ '' standardBall :=
    (image_congr fun x hx => hΞid 1 x fun hxs => hx.2 (image_mono hcube hxs)).trans
      (image_id' _)
  have hsplit : Ξ 1 '' K = χ '' (D 1 '' (P ∩ standardBall)) ∪ K \ χ '' standardBall := by
    rw [← inter_union_sdiff K (χ '' standardBall), image_union, hin, hout, inter_union_sdiff]
  have hsub : χ '' (D 1 '' (P ∩ standardBall)) ⊆ χ '' standardBall :=
    image_mono (image_subset_iff.2 fun p hp' => hDball 1 p hp'.2)
  rw [himg]
  refine ⟨hiso, ?_, ?_, ?_⟩
  · rw [hsplit, union_inter_distrib_right, inter_eq_left.2 hsub, sdiff_inter_self, union_empty]
  · rw [hsplit, union_sdiff_distrib, sdiff_eq_empty.2 hsub, empty_union, sdiff_sdiff, union_self]
  · rw [relCoreSet_comp, image_image χ (D 1)]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨⟨x, hx, rfl⟩, hxB⟩
      have hxball : x ∈ χ '' standardBall := by
        by_contra hne
        rw [hΞid 1 x fun h => hne (image_mono hcube h)] at hxB
        exact hne hxB
      have h2 : x ∈ χ '' (Q ∩ standardBall) := hQ ▸ ⟨hx, hxball⟩
      obtain ⟨p, hp', rfl⟩ := h2
      exact ⟨p, hp', (hΞχ 1 p).symm⟩
    · rintro _ ⟨p, hp', rfl⟩
      have h2 : χ p ∈ relCoreSet b a ∩ χ '' standardBall := hQ ▸ mem_image_of_mem χ hp'
      exact ⟨⟨χ p, h2.1, hΞχ 1 p⟩, mem_image_of_mem χ (hDball 1 p hp'.2)⟩

end Skein
