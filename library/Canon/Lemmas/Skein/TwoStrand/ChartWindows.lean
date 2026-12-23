/-
Replacing the windows of a family of bands in a coordinate ball of Euclidean three-space.
-/
import Canon.Lemmas.Skein.WindowReplacement
import Canon.Skein.Module

/-!
# Windows of a family of bands in a coordinate ball

Let a family of bands of `ℝ³` meet the image of the standard ball under a chart `φ` in finitely
many rectangles `φ ∘ F j (0, ·)`, `F j (0, ·) : [-3, 3] × [-1, 1] → ℝ³`, which are lengthwise
windows of its bands, and let the rectangles `F j (τ, ·)` depend smoothly on a parameter `τ`
without moving near their two ends.  At every parameter at which the rectangles are embedded,
immersed and pairwise disjoint in the standard ball, replacing the windows by the new rectangles
gives a family of bands.  This is `Skein.WindowReplacement.exists_bands_of_windows` read in the
chart; the set of good parameters is arbitrary, so that the statement serves both for moving the
rectangles by an isotopy and for replacing them by unrelated ones.

## Main results

* `Skein.exists_bands_of_chart_windows`: the new families of bands, the sets they sweep out, and
  the new rectangles as windows of the new bands.
-/

open Set Function

open scoped Manifold ContDiff

noncomputable section

namespace Skein

/-- **Replacing windows in a coordinate ball.**  Let `φ` be a smooth map of `ℝ³` which is
injective, with injective derivative, on the standard ball, and let the family of bands `B` meet
the image of the standard ball in the images of the rectangles `F j (0, ·)` on
`[-3, 3] × [-1, 1]`, which are lengthwise windows of bands of `B`.  Let the rectangles
`F j (τ, ·)` depend smoothly on `τ` and not at all near their ends `u = ±3`, and let `S` be a set
of parameters, containing `0`, at which they lie in the standard ball, are immersed and embedded
and are pairwise disjoint.  Then there is a smooth family `G` which is a family of bands at every
parameter of `S`, sweeping out the set of `B` outside the image of the standard ball and the
images of the rectangles inside; at every parameter the rectangles are windows of `G τ`, with
the parameters of the old windows, and off the windows `G τ` is `B`. -/
theorem exists_bands_of_chart_windows
    {φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hφ : ContDiff ℝ ∞ φ)
    (hφi : InjOn φ standardBall) (hφd : ∀ p ∈ standardBall, Injective (fderiv ℝ φ p))
    {N m : ℕ} {B : Fin N → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hB : IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) B)
    (F : Fin m → ℝ × ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) (hF : ∀ j, ContDiff ℝ ∞ (F j))
    (ι : Fin m → Fin N) (t₀ c e : Fin m → ℝ) (hc : ∀ j, c j ≠ 0) (he : ∀ j, |e j| = 1)
    (hwin : ∀ j, ∀ u ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      B (ι j) (t₀ j + c j * u, e j * s) = φ (F j (0, u, s)))
    (hin : bandSet B ∩ φ '' standardBall =
      φ '' ⋃ j, (fun q : ℝ × ℝ => F j (0, q)) '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1))
    {δ : ℝ} (hδ : 0 < δ)
    (hend : ∀ j τ u s, u ∈ Icc (-3 : ℝ) 3 → u ≤ -3 + δ ∨ 3 - δ ≤ u → |s| ≤ 1 →
      F j (τ, u, s) = F j (0, u, s))
    {S : Set ℝ} (h0 : (0 : ℝ) ∈ S)
    (hmem : ∀ τ ∈ S, ∀ j, ∀ q ∈ Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1, F j (τ, q) ∈ standardBall)
    (himm : ∀ τ ∈ S, ∀ j, ∀ q ∈ Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1,
      Injective (fderiv ℝ (fun q : ℝ × ℝ => F j (τ, q)) q))
    (hinj : ∀ τ ∈ S, ∀ j j', ∀ q ∈ Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1,
      ∀ q' ∈ Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1, F j (τ, q) = F j' (τ, q') → j = j' ∧ q = q') :
    ∃ G : ℝ → Fin N → ℝ × ℝ → EuclideanSpace ℝ (Fin 3),
      (∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => G p.1 i p.2) ∧
      (∀ τ ∈ S, IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (G τ)) ∧
      (∀ τ ∈ S, bandSet (G τ) = (bandSet B \ φ '' standardBall) ∪
        φ '' ⋃ j, (fun q : ℝ × ℝ => F j (τ, q)) '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1)) ∧
      (∀ τ j, ∀ u ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
        G τ (ι j) (t₀ j + c j * u, e j * s) = φ (F j (τ, u, s))) ∧
      ∀ τ i s t, (∀ j (k : ℤ) u, ι j = i → u ∈ Icc (-3 : ℝ) 3 → s ≠ t₀ j + c j * u + k) →
        G τ i (s, t) = B i (s, t) := by
  -- the rectangles over `[0, 1] × [-1, 1]`
  have hmap : ∀ p : ℝ × ℝ, p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 →
      ((-3 + 6 * p.1, p.2) : ℝ × ℝ) ∈ Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1 := by
    rintro ⟨x, t⟩ ⟨⟨hx0, hx1⟩, ht⟩
    exact ⟨⟨by simp only; linarith, by simp only; linarith⟩, ht⟩
  have hback : ∀ q : ℝ × ℝ, q ∈ Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1 →
      (((q.1 + 3) / 6, q.2) : ℝ × ℝ) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 ∧
        -3 + 6 * ((q.1 + 3) / 6) = q.1 := by
    rintro ⟨u, s⟩ ⟨⟨hu0, hu1⟩, hs⟩
    exact ⟨⟨⟨by simp only; linarith, by simp only; linarith⟩, hs⟩, by ring⟩
  have himg : ∀ τ, (⋃ j, (fun q : ℝ × ℝ => φ (F j (τ, -3 + 6 * q.1, q.2))) ''
      (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)) =
      φ '' ⋃ j, (fun q : ℝ × ℝ => F j (τ, q)) '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1) := by
    intro τ
    ext y
    simp only [mem_iUnion, mem_image]
    constructor
    · rintro ⟨j, p, hp, rfl⟩
      exact ⟨_, ⟨j, _, hmap p hp, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨j, q, hq, rfl⟩, rfl⟩
      obtain ⟨h1, h2⟩ := hback q hq
      exact ⟨j, _, h1, by simp only [h2]⟩
  have hdiff : ∀ j τ (q : ℝ × ℝ), DifferentiableAt ℝ (fun q : ℝ × ℝ => F j (τ, q)) q :=
    fun j τ q => (((hF j).comp (contDiff_const.prodMk contDiff_id)).differentiable
      (by simp)).differentiableAt
  obtain ⟨G, hG, hband, hset, hwinG, hoff⟩ := WindowReplacement.exists_bands_of_windows hB
    (fun j (q : ℝ × ℝ × ℝ) => φ (F j (q.1, -3 + 6 * q.2.1, q.2.2)))
    (fun j => hφ.comp ((hF j).comp (by fun_prop))) (ε := δ / 6) (by positivity) ι
    (fun j => t₀ j + c j * (-3)) (fun j => 6 * c j) e
    (fun j => mul_ne_zero (by norm_num) (hc j)) he
    (fun j x t hx0 hx1 ht => by
      have h := hwin j (-3 + 6 * x) ⟨by linarith, by linarith⟩ t (abs_le.1 ht)
      rw [← h]
      congr 2
      ring)
    (fun j τ x t hx0 hx1 hx ht => by
      show φ (F j (τ, -3 + 6 * x, t)) = φ (F j (0, -3 + 6 * x, t))
      rw [hend j τ (-3 + 6 * x) t ⟨by linarith, by linarith⟩ ?_ ht]
      rcases hx with h | h
      · left; linarith
      · right; linarith)
    (S := S) h0
    (fun τ hτ j p hp => by
      have hq := hmap p hp
      have hFd := hdiff j τ (-3 + 6 * p.1, p.2)
      have hφdiff : DifferentiableAt ℝ φ (F j (τ, -3 + 6 * p.1, p.2)) :=
        (hφ.differentiable (by simp)).differentiableAt
      have hcomp : Injective (fderiv ℝ (fun q : ℝ × ℝ => φ (F j (τ, q))) (-3 + 6 * p.1, p.2)) := by
        have e1 : (fun q : ℝ × ℝ => φ (F j (τ, q))) = φ ∘ fun q : ℝ × ℝ => F j (τ, q) := rfl
        rw [e1, fderiv_comp (g := φ) (f := fun q : ℝ × ℝ => F j (τ, q)) _ hφdiff hFd]
        exact (hφd _ (hmem τ hτ j _ hq)).comp (himm τ hτ j _ hq)
      have h := WindowReplacement.injective_fderiv_comp_affine
        (S := fun q : ℝ × ℝ => φ (F j (τ, q))) (a := -3) (c := 6) (e := 1) (q := p)
        (by norm_num) one_ne_zero (by
          rw [one_mul]
          exact DifferentiableAt.comp (g := φ) (f := fun q : ℝ × ℝ => F j (τ, q)) _ hφdiff hFd) (by
          rw [one_mul]
          exact hcomp)
      simpa only [one_mul] using h)
    (fun τ hτ j j' p hp p' hp' h => by
      have h1 := hφi (hmem τ hτ j _ (hmap p hp)) (hmem τ hτ j' _ (hmap p' hp')) h
      obtain ⟨hj, hq⟩ := hinj τ hτ j j' _ (hmap p hp) _ (hmap p' hp') h1
      refine ⟨hj, Prod.ext ?_ (Prod.mk.inj hq).2⟩
      have h2 : -3 + 6 * p.1 = -3 + 6 * p'.1 := (Prod.mk.inj hq).1
      linarith)
    (fun τ hτ j p hp i s t ht h => by
      have hmemB : B i (s, t) ∈ bandSet B ∩ φ '' standardBall :=
        ⟨⟨i, s, t, ht, rfl⟩, by
          rw [h]
          exact mem_image_of_mem _ (hmem τ hτ j _ (hmap p hp))⟩
      rw [hin] at hmemB
      obtain ⟨_, hx, hxe⟩ := hmemB
      obtain ⟨j', q, hq, rfl⟩ := mem_iUnion.1 hx
      obtain ⟨h1, h2⟩ := hback q hq
      refine ⟨j', _, h1, ?_⟩
      rw [← hxe]
      simp only [h2])
  refine ⟨G, hG, hband, fun τ hτ => ?_, fun τ j u hu s hs => ?_, fun τ i s t h => ?_⟩
  · rw [hset τ hτ, himg τ, himg 0, ← hin]
    congr 1
    ext y
    simp only [mem_sdiff, mem_inter_iff]
    tauto
  · obtain ⟨h1, h2⟩ := hback (u, s) ⟨hu, hs⟩
    have h := hwinG τ j ((u + 3) / 6) s h1.1.1 h1.1.2 (abs_le.2 hs)
    simp only at h2
    rw [h2] at h
    rw [← h]
    congr 2
    ring
  · refine hoff τ i s t fun j k x hji hx hs => ?_
    refine h j k (-3 + 6 * x) hji ⟨by linarith [hx.1], by linarith [hx.2]⟩ ?_
    rw [hs]
    ring

end Skein
