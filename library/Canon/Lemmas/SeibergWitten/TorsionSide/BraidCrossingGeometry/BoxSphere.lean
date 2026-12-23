/-
Boxes of a crossing in space, read in the 3-sphere.
-/
import Canon.Lemmas.Kirby.CrossingCircle.Linking
import Canon.Lemmas.Knot.LinkingNumber

/-!
# A box in space, read in the 3-sphere

An injective immersion between three-manifolds carries a box of a link to a box of the image
link, and commutes with their twists.  So the inverse stereographic projection carries a box of a
link in space to one in the 3-sphere with the twisted link of the image, and the linking numbers
of the crossing circle are those in space.

## Main results

* `Kirby.CrossingCircle.IsBox.map`, `Kirby.CrossingCircle.IsBox.twistMap_map`
* `Kirby.CrossingCircle.IsBox.toSphere`, `Kirby.CrossingCircle.IsBox.twistMap_toSphere`
* `Kirby.CrossingCircle.IsBox.sum_sphereLinkingNumber_circle`
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Kirby.CrossingCircle.IsBox

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {M' : Type*} [TopologicalSpace M']
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M'] [IsManifold (𝓡 3) ∞ M'] [T2Space M']
  {n : ℕ} {L : Knot.Link (𝓡 3) M n} {a b : Fin n} {Φ : ℝ × ℂ → M} {f : M → M'}

/-- An injective immersion carries a box to a box of the image link. -/
theorem map (h : IsBox L a b Φ) (hf : ContMDiff (𝓡 3) (𝓡 3) ∞ f) (hinj : Injective f)
    (hd : ∀ x, Injective (mfderiv (𝓡 3) (𝓡 3) f x)) :
    IsBox (L.map f hf hinj hd) a b (f ∘ Φ) where
  contMDiffOn := hf.comp_contMDiffOn h.contMDiffOn
  injOn := hinj.comp_injOn h.injOn
  bijective p hp := by
    have hΦ := (h.contMDiffOn.contMDiffAt (isOpen_window.mem_nhds hp)).mdifferentiableAt
      (by simp : (∞ : WithTop ℕ∞) ≠ 0)
    have hfp : Bijective (mfderiv (𝓡 3) (𝓡 3) f (Φ p)) := ⟨hd _, LinearMap.surjective_of_injective
      (f := (show EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) from
        (mfderiv (𝓡 3) (𝓡 3) f (Φ p)).toLinearMap)) (hd _)⟩
    rw [mfderiv_comp p ((hf _).mdifferentiableAt (by simp)) hΦ]
    exact hfp.comp (h.bijective p hp)
  inter k t p hp e := h.inter k t p hp (hinj e)
  segment_one :=
    let ⟨s, r, hr, e⟩ := h.segment_one
    ⟨s, r, hr, fun u hu => congrArg f (e u hu)⟩
  segment_neg_one :=
    let ⟨s, r, hr, e⟩ := h.segment_neg_one
    ⟨s, r, hr, fun u hu => congrArg f (e u hu)⟩

/-- An injective immersion commutes with the twists. -/
theorem twistMap_map (h : IsBox L a b Φ) (hf : ContMDiff (𝓡 3) (𝓡 3) ∞ f) (hinj : Injective f)
    (hd : ∀ x, Injective (mfderiv (𝓡 3) (𝓡 3) f x)) (x : M) :
    twistMap (f ∘ Φ) (f x) = f (twistMap Φ x) := by
  by_cases hx : x ∈ Φ '' window
  · obtain ⟨p, hp, rfl⟩ := hx
    rw [h.twistMap_apply hp]
    exact (h.map hf hinj hd).twistMap_apply hp
  · have hx' : f x ∉ (f ∘ Φ) '' window := fun ⟨p, hp, e⟩ => hx ⟨p, hp, hinj e⟩
    rw [twistMap, if_neg hx', twistMap, if_neg hx]

variable {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
  {Φ : ℝ × ℂ → EuclideanSpace ℝ (Fin 3)}

/-- A box of a link in space is one of its image in the 3-sphere. -/
theorem toSphere (h : IsBox L a b Φ) : IsBox L.toSphere a b (Knot.stereoInv ∘ Φ) :=
  h.map Knot.contMDiff_stereoInv Knot.stereoInv_injective Knot.mfderiv_stereoInv_injective

/-- The twist in the 3-sphere is that in space. -/
theorem twistMap_toSphere (h : IsBox L a b Φ) (x : EuclideanSpace ℝ (Fin 3)) :
    twistMap (Knot.stereoInv ∘ Φ) (Knot.stereoInv x) = Knot.stereoInv (twistMap Φ x) :=
  h.twistMap_map Knot.contMDiff_stereoInv Knot.stereoInv_injective
    Knot.mfderiv_stereoInv_injective x

/-- The image of the twisted link is the twisted link of the image. -/
theorem toSphere_twistedLink (h : IsBox L a b Φ)
    {L' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    (hL' : ∀ k t, L' k t = twistMap Φ (L k t)) (k : Fin n) (t : ℝ) :
    L'.toSphere k t = twistMap (Knot.stereoInv ∘ Φ) (L.toSphere k t) := by
  rw [Knot.Link.toSphere_apply, Knot.Link.toSphere_apply, h.twistMap_toSphere, hL']

/-- **In the 3-sphere the crossing circle links the link zero times in all**, whatever component
is put between the link and the circle. -/
theorem sum_sphereLinkingNumber_circle (h : IsBox L a b Φ)
    {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (n + 2)}
    (hK : ∀ k t, K k.castSucc.castSucc t = L k t)
    (hc : ∀ t : ℝ, K (Fin.last (n + 1)) t = Φ (0, 3 * Complex.exp (t * Complex.I))) :
    ∑ i : Fin n, K.toSphere.sphereLinkingNumber (Fin.last (n + 1)) i.castSucc.castSucc = 0 := by
  let e : Fin (n + 1) ↪ Fin (n + 2) :=
    ⟨(Fin.last n).castSucc.succAbove, Fin.succAbove_right_injective⟩
  have he : ∀ i : Fin n, e i.castSucc = i.castSucc.castSucc := fun i =>
    Fin.succAbove_castSucc_of_lt _ _ (Fin.castSucc_lt_last i)
  have hel : e (Fin.last n) = Fin.last (n + 1) :=
    (Fin.succAbove_castSucc_self (Fin.last n)).trans (Fin.succ_last n)
  have hsum := h.sum_linkingNumber_circle (K := K.sublink e)
    (fun k t => by rw [Knot.Link.sublink_apply, he, hK])
    (fun t => by rw [Knot.Link.sublink_apply, hel, hc])
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) hsum
  rw [Knot.Link.sphereLinkingNumber_toSphere, Knot.Link.linkingNumber_sublink, he, hel,
    Knot.Link.linkingNumber_symm]

end Kirby.CrossingCircle.IsBox

end
