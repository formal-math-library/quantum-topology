/-
The count of spanning arcs at a level of the height for the band of a core.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.CoreBand.Sides
import Canon.Lemmas.Manifold3.SeifertIsotopy.Height.Parts
import Canon.Lemmas.Manifold3.SeifertIsotopy.LevelFaces.SpanningPart

/-!
# Spanning arcs of the band of a core on a level of the height

For a diffeomorphism the image of the band of a core has the images of its two solid tori beside
it. So if all its arcs on a regular level span, the count of faces applies to the part of the level
that the image of the core meets: the level lies between the saddles and the multiplicity of the
core is `4` with another one `2`, or `3` with another one `2` or `3`.

## Main results

* `Manifold3.SeifertBlocks.exists_coreBand_sides_comp`: the sides of the image of the band.
* `Manifold3.SeifertBlocks.IsSweep.coreBand_count`
-/

open Set Function Filter Topology AlgebraicTopology
open scoped Manifold ContDiff Real

noncomputable section

namespace Manifold3

namespace SeifertIsotopy

open Port

/-- A homeomorphism carries a side of a band to a side of its image. -/
theorem IsStripSide.comp_homeomorph {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    {a : ℝ × ℝ → M} {U : Set M} {Φ : C(SolidTorus, M)} {ψ : C(ℝ × ℝ, Cover)} {δ : ℝ} {q t : ℤ}
    (h : IsStripSide a U Φ ψ δ q t) (e : M ≃ₜ N) :
    IsStripSide (e ∘ a) (e '' U) ((e : C(M, N)).comp Φ) ψ δ q t where
  isOpenEmbedding := e.isOpenEmbedding.comp h.isOpenEmbedding
  image_eq := by rw [← h.image_eq, image_image]; rfl
  boundary_notMem x hx hm := by
    obtain ⟨y, hy, he⟩ := hm
    exact h.boundary_notMem x hx (e.injective he ▸ hy)
  boundary := h.boundary
  lift z hz := congrArg e (h.lift z hz)
  surj := h.surj
  period := h.period
  seam := h.seam
  injective := h.injective

end SeifertIsotopy

namespace SeifertBlocks

open Port SeifertIsotopy SeifertIsotopy.Thin

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] {o : Manifold.Orientation (𝓡 3) M}
  {α β a b : Fin 3 → ℤ}

omit [CompactSpace M] in
/-- **The two sides of the image of the band of a core**, with the hypotheses that the count of
faces makes of them, when the Euler number of the blocks is not zero. -/
theorem exists_coreBand_sides_comp (B : SeifertBlocks o α β a b) (hβ2 : ∀ i, 2 ≤ β i)
    (hne : ∑ l, (α l : ℝ) / β l ≠ 0) (i : Fin 3) (Ψ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M) :
    ∃ (j k : Fin 3) (U U' : Set M) (Φ Φ' : C(SolidTorus, M)) (ψ ψ' : C(ℝ × ℝ, Cover))
      (δ δ' : ℝ) (q q' : ℕ) (t₀ t₀' e : ℤ),
      j ≠ i ∧ k ≠ i ∧ j ≠ k ∧ (q : ℤ) = β j ∧ (q' : ℤ) = β k ∧
      IsStripSide (Ψ ∘ B.coreBand i) U Φ ψ δ q t₀ ∧
      IsStripSide (Ψ ∘ B.coreBand i) U' Φ' ψ' δ' q' t₀' ∧
      Disjoint U U' ∧ U ∪ U' = ((Ψ ∘ B.coreBand i) '' strip)ᶜ ∧
      2 ≤ q ∧ 2 ≤ q' ∧ IsCoprime (q : ℤ) t₀ ∧ IsCoprime (q' : ℤ) t₀' ∧
      (δ - δ') * q * q' + ((t₀ : ℝ) * q' - t₀' * q) ≠ 0 ∧
      ((β i).natAbs : ℝ) * (δ - δ') = e ∧ IsCoprime e ((β i).natAbs : ℤ) := by
  have hβ : ∀ i, 0 < β i := fun i => lt_of_lt_of_le two_pos (hβ2 i)
  obtain ⟨j, k, U, U', Φ, Φ', ψ, ψ', hji, hki, hjk, hUU, hcompl, hS, hS'⟩ :=
    B.exists_coreBand_sides hβ i
  obtain ⟨q, hq⟩ : ∃ q : ℕ, (q : ℤ) = β j := ⟨_, Int.natAbs_of_nonneg (hβ j).le⟩
  obtain ⟨q', hq'⟩ : ∃ q : ℕ, (q : ℤ) = β k := ⟨_, Int.natAbs_of_nonneg (hβ k).le⟩
  have hn : ((β i).natAbs : ℤ) = β i := Int.natAbs_of_nonneg (hβ i).le
  have hnR : ((β i).natAbs : ℝ) = β i := by rw [Nat.cast_natAbs, abs_of_pos (hβ i)]
  have hqR : (q : ℝ) = β j := by exact_mod_cast hq
  have hqR' : (q' : ℝ) = β k := by exact_mod_cast hq'
  have hi0 : (β i : ℝ) ≠ 0 := by exact_mod_cast (hβ i).ne'
  have huniv : ∀ i j k : Fin 3, j ≠ i → k ≠ i → j ≠ k →
      ({i, j, k} : Finset (Fin 3)) = Finset.univ := by decide
  set e : M ≃ₜ M := Ψ.toHomeomorph
  refine ⟨j, k, e '' U, e '' U', _, _, ψ, ψ', _, _, q, q', _, _, -α i, hji, hki, hjk, hq, hq',
    hq ▸ hS.comp_homeomorph e, hq' ▸ hS'.comp_homeomorph e,
    disjoint_image_iff e.injective |>.2 hUU, ?_, by have := hβ2 j; omega,
    by have := hβ2 k; omega, hq ▸ (B.isCoprime j).symm.neg_right, hq' ▸ (B.isCoprime k).symm,
    fun h0 => ?_, ?_, by rw [hn]; exact (B.isCoprime i).neg_left⟩
  · rw [← image_union, hcompl, image_compl_eq e.bijective, ← image_comp]
    rfl
  · rw [← huniv i j k hji hki hjk, Finset.sum_insert (by simp [hji.symm, hki.symm]),
      Finset.sum_insert (by simp [hjk]), Finset.sum_singleton] at hne
    have : (β j : ℝ) ≠ 0 := by exact_mod_cast (hβ j).ne'
    have : (β k : ℝ) ≠ 0 := by exact_mod_cast (hβ k).ne'
    apply hne
    rw [hqR, hqR'] at h0
    push_cast at h0
    field_simp at h0 ⊢
    linear_combination (-1 / 2 : ℝ) * h0
  · rw [hnR]
    push_cast
    field_simp
    ring

/-- **All arcs of the band of a core span only in the exceptional configurations**, and then
between the saddles, when the Euler number of the blocks is not zero. -/
theorem IsSweep.coreBand_count {B : SeifertBlocks o α β a b} {ε t : ℝ} (hs : B.IsSweep ε)
    (h8 : ε ≤ 1 / 8) (hp : IsSaddleProfile (Sweep.profile ε)) (hβ2 : ∀ i, 2 ≤ β i)
    (hne : ∑ l, (α l : ℝ) / β l ≠ 0) {i : Fin 3} (hi : 3 ≤ β i) (Ψ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M)
    (ht : t ∈ Ioo (-6 : ℝ) 6) (hl : t ≠ Sweep.lowSaddle ε) (hh : t ≠ Sweep.highSaddle ε)
    (htr : t ∈ range (B.height ε ∘ Ψ ∘ B.coreCurve i))
    (hg : IsRegularLevel (B.height ε ∘ Ψ ∘ B.coreBand i) t)
    (hspan : ∀ w, IsBandArc (B.height ε ∘ Ψ ∘ B.coreBand i) t w → (w (-1)).1 ≠ (w 1).1) :
    t ∈ Ioo (Sweep.lowSaddle ε) (Sweep.highSaddle ε) ∧
      ∃ j, j ≠ i ∧ (β i = 4 ∧ β j = 2 ∨ β i = 3 ∧ (β j = 2 ∨ β j = 3)) := by
  have hβ : ∀ i, 0 < β i := fun i => lt_of_lt_of_le two_pos (hβ2 i)
  obtain ⟨j, k, U, U', Φ, Φ', ψ, ψ', δ, δ', q, q', t₀, t₀', -, hji, hki, -, hq, hq', hS, hS', hUU,
    hcompl, hq2, hq2', hqt, hqt', heuler, -, -⟩ := B.exists_coreBand_sides_comp hβ2 hne i Ψ
  have hband := (B.isBandMap_coreBand hβ (i := i) (by omega)).comp_diffeomorph Ψ
  obtain ⟨s, hst⟩ := htr
  set A : Set {y : M // B.height ε y = t} := {y | (y : M) ∈ range (Ψ ∘ B.coreCurve i)}
  obtain ⟨K, hK, hAK, hmeet, N, hN, hχ, hmid⟩ :=
    hs.exists_level_part h8 hp ht hl hh (A := A) ⟨⟨_, hst⟩, s, rfl⟩
  obtain ⟨h2, hconf⟩ := exists_spanning_configuration hband
    (by omega) (B.contMDiff_height ε)
    (fun y hy => hs.mfderiv_ne_zero (hy.symm ▸ ht) (hy.symm ▸ hl) (hy.symm ▸ hh))
    hg hspan ⟨s, hst⟩ hS hS' hUU hcompl hq2 hq2' hqt hqt'
    heuler hK (fun y hy => hAK hy) hmeet hN hχ
  refine ⟨hmid (by omega), ?_⟩
  rcases hconf with ⟨h4, hc⟩ | ⟨h3, hc⟩ | ⟨h4, hc⟩ | ⟨h3, hc⟩
  · exact ⟨j, hji, Or.inl ⟨by omega, by omega⟩⟩
  · exact ⟨j, hji, Or.inr ⟨by omega, by omega⟩⟩
  · exact ⟨k, hki, Or.inl ⟨by omega, by omega⟩⟩
  · exact ⟨k, hki, Or.inr ⟨by omega, by omega⟩⟩

end SeifertBlocks

end Manifold3

end
