/-
The total self-linking of a framed link of Euclidean 3-space placed far above another.
-/
import Canon.Lemmas.Skein.CableFraming

/-!
# Self-linking of framed links stacked in `ℝ³`

Let `b₁` and `b₂` be two families of bands of Euclidean 3-space and let `h` be a height greater
than every difference of heights between a point of `b₁` and a point of `b₂`, so that the
translate of `b₂` by `h` lies entirely above `b₁`.  The two families are then not linked with one
another: the total linking integral of `b₁` together with the translate of `b₂` is the sum of
the two total linking integrals.  Hence the total self-linking number modulo `4` of the union of
a framed link and of a framed link lifted above it is the sum of the two total self-linking
numbers.

* `Skein.IsBandFamily.gaussLinking_edgeCurve_add_vertical_of_le`: a curve of a band of `b₁` and a
  lifted curve of a band of `b₂` have Gauss linking integral `0`, in either order.
* `Skein.IsBandFamily.append_add_vertical_of_le`: the two families together are a family of bands.
* `Skein.IsBandFamily.totalLinkingIntegral_append_add_vertical_of_le`: the total linking integral
  is additive.
* `Skein.FramedLink.selfLinking_union_add_vertical_of_le`: the total self-linking number of the
  union.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Skein

open GaussLinking

variable {n₁ n₂ : ℕ} {b₁ : Fin n₁ → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
  {b₂ : Fin n₂ → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}

/-- **Bands far above other bands are not linked with them.**  Let `b₁`, `b₂` be families of
bands in Euclidean 3-space such that no point of `b₁` is more than `M` higher than a point of
`b₂`, and let `h > M`.  The Gauss linking integral of a curve of a band of `b₁` and a curve of a
band of `b₂` lifted by `h` vanishes, in either order. -/
theorem IsBandFamily.gaussLinking_edgeCurve_add_vertical_of_le
    (hb₁ : IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) b₁)
    (hb₂ : IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) b₂) {M h : ℝ}
    (hM : ∀ x ∈ bandSet b₁, ∀ y ∈ bandSet b₂, x 2 - y 2 ≤ M) (hMh : M < h) (i : Fin n₁)
    (j : Fin n₂) {t t' : ℝ} (ht : |t| ≤ 1) (ht' : |t'| ≤ 1) :
    gaussLinking 1 (edgeCurve b₁ i t) (fun s => edgeCurve b₂ j t' s + (0, 0, h)) = 0 ∧
      gaussLinking 1 (fun s => edgeCurve b₂ j t' s + (0, 0, h)) (edgeCurve b₁ i t) = 0 := by
  have hsm₁ : ContDiff ℝ 2 (edgeCurve b₁ i t) := hb₁.contDiff_edgeCurve_apply i t ENat.LEInfty.out
  have hsm₂ : ContDiff ℝ 2 (edgeCurve b₂ j t') :=
    hb₂.contDiff_edgeCurve_apply j t' ENat.LEInfty.out
  have hdiff : ∀ s s', (edgeCurve b₁ i t s).2.2 - (edgeCurve b₂ j t' s').2.2 ≤ M := fun s s' => by
    rw [edgeCurve_snd_snd, edgeCurve_snd_snd]
    exact hM _ ⟨i, s, t, ht, rfl⟩ _ ⟨j, s', t', ht', rfl⟩
  have h0 := gaussLinking_add_vertical_eq_zero one_pos hsm₁ hsm₂
    (fun s => hb₁.edgeCurve_add_one i t s) (fun s => hb₂.edgeCurve_add_one j t' s) hdiff hMh
  refine ⟨h0, ?_⟩
  rw [gaussLinking_symm zero_le_one ((hsm₂.add contDiff_const).of_le (by norm_num))
    (hsm₁.of_le (by norm_num)) (fun s s' heq => ?_)]
  · exact h0
  · have h3 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) heq
    simp only [Prod.snd_add] at h3
    linarith [hdiff s' s]

/-- Two families of bands of Euclidean 3-space, the second translated by a height `h` greater
than every difference of heights between a point of the first and a point of the second, form
together a family of bands. -/
theorem IsBandFamily.append_add_vertical_of_le
    (hb₁ : IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) b₁)
    (hb₂ : IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) b₂) {M h : ℝ}
    (hM : ∀ x ∈ bandSet b₁, ∀ y ∈ bandSet b₂, x 2 - y 2 ≤ M) (hMh : M < h) :
    IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (Fin.append b₁ (fun i p => b₂ i p + EuclideanSpace.single 2 h)) := by
  refine hb₁.append (hb₂.add_const _) (Set.disjoint_left.2 fun x hx hx' => ?_)
  rw [bandSet_comp (fun x => x + EuclideanSpace.single 2 h) b₂] at hx'
  obtain ⟨y, hy, rfl⟩ := hx'
  have := hM _ hx _ hy
  simp at this
  linarith

/-- **A family of bands far above another is not linked with it.**  For two families of bands of
Euclidean 3-space, the second translated by a height `h` greater than every difference of
heights between a point of the first and a point of the second, the total linking integral of
the two families together is the sum of their total linking integrals. -/
theorem IsBandFamily.totalLinkingIntegral_append_add_vertical_of_le
    (hb₁ : IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) b₁)
    (hb₂ : IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) b₂) {M h : ℝ}
    (hM : ∀ x ∈ bandSet b₁, ∀ y ∈ bandSet b₂, x 2 - y 2 ≤ M) (hMh : M < h) :
    totalLinkingIntegral (Fin.append b₁ (fun i p => b₂ i p + EuclideanSpace.single 2 h)) =
      totalLinkingIntegral b₁ + totalLinkingIntegral b₂ := by
  have hl : ∀ (i : Fin n₁) (t : ℝ), edgeCurve
      (Fin.append b₁ (fun i p => b₂ i p + EuclideanSpace.single 2 h)) (Fin.castAdd n₂ i) t =
      edgeCurve b₁ i t := fun i t => by
    funext s
    simp only [edgeCurve, Fin.append_left]
  have hr : ∀ (i : Fin n₂) (t : ℝ), edgeCurve
      (Fin.append b₁ (fun i p => b₂ i p + EuclideanSpace.single 2 h)) (Fin.natAdd n₁ i) t =
      fun s => edgeCurve b₂ i t s + (0, 0, h) := fun i t => by
    funext s
    simp only [edgeCurve, Fin.append_right, map_add, coords3_single_two]
  have h1 : |(1 : ℝ)| ≤ 1 := by simp
  have h2 : |(-1 : ℝ)| ≤ 1 := by simp
  unfold totalLinkingIntegral
  simp only [Fin.sum_univ_add, hl, hr, gaussLinking_add_const,
    (hb₁.gaussLinking_edgeCurve_add_vertical_of_le hb₂ hM hMh _ _ h1 h2).1,
    (hb₁.gaussLinking_edgeCurve_add_vertical_of_le hb₂ hM hMh _ _ h2 h1).2, Finset.sum_const_zero,
    add_zero, zero_add]

namespace FramedLink

variable {L₁ L₂ L' : FramedLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))}

/-- **The total self-linking of a framed link placed far above another.**  Let the framed links
`L₁`, `L₂` of Euclidean 3-space be swept out by families of bands such that no point of `L₁` is
more than `M` higher than a point of `L₂`, and let `h > M`.  A framed link which is the union of
`L₁` and of the translate of `L₂` by the height `h` has the sum of the total self-linking numbers
of `L₁` and `L₂`, modulo `4`: the two links are not linked with one another. -/
theorem selfLinking_union_add_vertical_of_le
    (hb₁ : IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) b₁)
    (hL₁ : (L₁ : Set (EuclideanSpace ℝ (Fin 3))) = bandSet b₁)
    (hb₂ : IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) b₂)
    (hL₂ : (L₂ : Set (EuclideanSpace ℝ (Fin 3))) = bandSet b₂) {M h : ℝ}
    (hM : ∀ x ∈ bandSet b₁, ∀ y ∈ bandSet b₂, x 2 - y 2 ≤ M) (hMh : M < h)
    (hL' : (L' : Set (EuclideanSpace ℝ (Fin 3))) =
      bandSet b₁ ∪ (fun x => x + EuclideanSpace.single 2 h) '' bandSet b₂) :
    L'.selfLinking = L₁.selfLinking + L₂.selfLinking := by
  obtain ⟨z₁, hz₁⟩ := hb₁.exists_int_totalLinkingIntegral
  obtain ⟨z₂, hz₂⟩ := hb₂.exists_int_totalLinkingIntegral
  rw [L₁.selfLinking_eq hb₁ hL₁ hz₁, L₂.selfLinking_eq hb₂ hL₂ hz₂]
  have hset : (L' : Set (EuclideanSpace ℝ (Fin 3))) =
      bandSet (Fin.append b₁ (fun i p => b₂ i p + EuclideanSpace.single 2 h)) := by
    rw [hL', bandSet_append, bandSet_comp (fun x => x + EuclideanSpace.single 2 h) b₂]
  rw [L'.selfLinking_eq (hb₁.append_add_vertical_of_le hb₂ hM hMh) hset (z := z₁ + z₂)
    (by rw [hb₁.totalLinkingIntegral_append_add_vertical_of_le hb₂ hM hMh, hz₁, hz₂]
        push_cast; ring)]
  push_cast
  rfl

end FramedLink

end Skein
