/-
The junction of two parametrisations at an end, as a family of relative framed links.
-/
import Canon.Lemmas.Skein.Relative.EndNormal.Junction
import Canon.Lemmas.Skein.Relative.EndNormal.Family
import Canon.Lemmas.Skein.Relative.Reedge
import Canon.Lemmas.Skein.Relative.Reparam
import Canon.Lemmas.Skein.SqrtSign

/-!
# The junction as a family, and rectangles changed off a ball

* `Skein.IsRelLinkParam.exists_junction_family`: the junction of two parametrisations at an end
  (`Skein.exists_reparam_family_end`) as a family of relative framed links with one set.
* `Skein.IsArcCrossStrip.update`: a strip of a standard picture which is cut across a
  rectangle is cut across the rectangles obtained by changing one of them off the picture.
* `Skein.IsOrientedBall.isOpen_compl_image`, `Skein.IsFramedPoints.notMem_image_standardBall`:
  the complement of an oriented coordinate ball is an open set which contains the framed points.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]

omit [TopologicalSpace W] [ChartedSpace H W] in
/-- A strip of a standard picture in the ball `φ` which is cut across one of the rectangles `a`
is cut across the rectangles with `a j` replaced by a rectangle which agrees with it at the
points of the ball. -/
theorem IsArcCrossStrip.update {m : ℕ} {a : Fin m → ℝ × ℝ → W}
    {φ : EuclideanSpace ℝ (Fin 3) → W} {σ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (h : IsArcCrossStrip a φ σ) {j : Fin m} {R : ℝ × ℝ → W}
    (hR : ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, a j q ∈ φ '' standardBall → R q = a j q)
    (hσ : ∀ p ∈ Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1, σ p ∈ standardBall) :
    IsArcCrossStrip (Function.update a j R) φ σ := by
  obtain ⟨j₀, t₀, c, e, hc, he, hst⟩ := h
  refine ⟨j₀, t₀, c, e, hc, he, fun t ht s hs => ⟨(hst t ht s hs).1, (hst t ht s hs).2.1, ?_⟩⟩
  by_cases hj : j₀ = j
  · subst hj
    rw [Function.update_self]
    have hes : e * s ∈ Icc (-1 : ℝ) 1 :=
      abs_le.1 (by rw [abs_mul, he, one_mul]; exact abs_le.2 hs)
    have hmem : a j₀ (t₀ + c * t, e * s) ∈ φ '' standardBall :=
      ⟨σ (t, s), hσ (t, s) ⟨ht, hs⟩, ((hst t ht s hs).2.2).symm⟩
    rw [hR _ ⟨⟨(hst t ht s hs).1, (hst t ht s hs).2.1⟩, hes⟩ hmem]
    exact (hst t ht s hs).2.2
  · rw [Function.update_of_ne hj]
    exact (hst t ht s hs).2.2

variable [T2Space W] [IsManifold I ∞ W] {N : Set W} {k n m : ℕ} {ξ : Fin k → ℝ → W}
  {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W}

/-- The complement of the image of the standard ball under an oriented coordinate ball is
open. -/
theorem IsOrientedBall.isOpen_compl_image {o : Manifold.Orientation I W}
    {φ : EuclideanSpace ℝ (Fin 3) → W} (hφ : IsOrientedBall o φ) :
    IsOpen (φ '' standardBall)ᶜ :=
  (isCompact_standardBall.image hφ.1.continuous).isClosed.isOpen_compl

/-- The framed points on the boundary of a region miss every oriented coordinate ball in the
interior of the region. -/
theorem IsFramedPoints.notMem_image_standardBall (hξ : IsFramedPoints I N ξ)
    {o : Manifold.Orientation I W} {φ : EuclideanSpace ℝ (Fin 3) → W} (hφ : IsOrientedBall o φ)
    (hφN : φ '' standardBall ⊆ interior N) (i : Fin k) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    ξ i t ∈ (φ '' standardBall)ᶜ := by
  rintro ⟨p, hp, hpe⟩
  exact hφ.notMem_regionBoundary hφN hp (hpe ▸ hξ.2.2.2 i t ht)

/-- **The junction as a family.**  Let `(b, a)` and `(b', a')` parametrise two relative framed
links which agree in an open set `U` containing the framed point `ξ i`, the end `e` of the
rectangle `a j` and the end `e'` of the rectangle `a' j'` being this framed point.  Then
`(b, a)` is joined, by a family of parametrisations of the same link which changes only the
rectangle `j` and only at the depths less than `η₀` from the end `e`, to a parametrisation whose
rectangle `j`, read from the end `e`, is the rectangle `a' j'` read from the end `e'`, to some
depth `η`. -/
theorem IsRelLinkParam.exists_junction_family {n' m' : ℕ} {b' : Fin n' → ℝ × ℝ → W}
    {a' : Fin m' → ℝ × ℝ → W} (h : IsRelLinkParam I N ξ b a)
    (h' : IsRelLinkParam I N ξ b' a') {i : Fin k} {U : Set W} (hU : IsOpen U)
    (hUξ : ∀ t ∈ Icc (-1 : ℝ) 1, ξ i t ∈ U)
    (hL : (bandSet b ∪ arcSet a) ∩ U = (bandSet b' ∪ arcSet a') ∩ U)
    {j : Fin m} {e : Bool} (hje : ∀ t ∈ Icc (-1 : ℝ) 1, endGerm (a j) e (0, t) = ξ i t)
    {j' : Fin m'} {e' : Bool} (hje' : ∀ t ∈ Icc (-1 : ℝ) 1, endGerm (a' j') e' (0, t) = ξ i t)
    {η₀ : ℝ} (hη₀ : 0 < η₀) :
    ∃ η : ℝ, 0 < η ∧ η ≤ η₀ ∧ ∃ A : ℝ → ℝ × ℝ → W,
      IsRelFamily I N ξ (fun _ => b) (fun v => Function.update a j (A v)) ∧
      (∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, A 0 q = a j q) ∧
      (∀ v, ∀ s ∈ Icc η₀ 1, ∀ t ∈ Icc (-1 : ℝ) 1,
        endGerm (A v) e (s, t) = endGerm (a j) e (s, t)) ∧
      bandSet b ∪ arcSet (Function.update a j (A 1)) = bandSet b ∪ arcSet a ∧
      ∀ q ∈ Icc (0 : ℝ) η ×ˢ Icc (-1 : ℝ) 1, endGerm (A 1) e q = endGerm (a' j') e' q := by
  obtain ⟨η, hη, hηη₀, A, hA, hlink, himg, hA0, hdepth, hgerm⟩ :=
    exists_reparam_family_end h h' hU hUξ hL hje hje' hη₀
  refine ⟨η, hη, hηη₀, A, ⟨fun i' => (h.1.1 i').comp contDiff_snd.contMDiff, fun j₁ => ?_,
    hlink⟩, hA0, hdepth, ?_, fun q hq => hgerm q.1 hq.1 q.2 hq.2⟩
  · by_cases hj : j₁ = j
    · subst hj
      simp only [Function.update_self]
      exact hA
    · simp only [Function.update_of_ne hj]
      exact (h.2.2.1 j₁).comp contDiff_snd.contMDiff.contMDiffOn fun _ hq => hq.2
  · have h1 := himg 1 ⟨zero_le_one, le_rfl⟩
    congr 1
    ext x
    constructor
    · intro hx
      obtain ⟨j₁, p, hp, rfl⟩ := exists_of_mem_arcSet hx
      by_cases hj : j₁ = j
      · subst hj
        rw [Function.update_self]
        obtain ⟨p', hp', hpe⟩ := h1 ▸ mem_image_of_mem (A 1) hp
        rw [← hpe]
        exact mem_arcSet_of_mem_rect a j₁ hp'
      · rw [Function.update_of_ne hj]
        exact mem_arcSet_of_mem_rect a j₁ hp
    · intro hx
      obtain ⟨j₁, p, hp, rfl⟩ := exists_of_mem_arcSet hx
      by_cases hj : j₁ = j
      · subst hj
        obtain ⟨p', hp', hpe⟩ := h1.symm ▸ mem_image_of_mem (a j₁) hp
        have h2 := mem_arcSet_of_mem_rect (Function.update a j₁ (A 1)) j₁ hp'
        rwa [Function.update_self, hpe] at h2
      · have h2 := mem_arcSet_of_mem_rect (Function.update a j (A 1)) j₁ hp
        rwa [Function.update_of_ne hj] at h2

end Skein
