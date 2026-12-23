/-
Products of a torus with the interval: reversal, images, and products laid end to end.
-/
import Canon.Manifold3.TorusDecomposition.Proofs.ProductSide
import Canon.Manifold3.TorusDecomposition.Proofs.Setup

/-!
# Products between tori

An embedded product of the torus with the interval may be turned over or carried by an embedding,
and two of them that meet in a common end make one.  The lines of a product neighbourhood of a
torus between two heights make one as well.

## Main results

* `NormalSurfaces.TorusUniqueness.IsParallelBy.symm`, `IsParallelBy.image`.
* `NormalSurfaces.TorusUniqueness.IsParallelBy.trans`: products end to end.
* `NormalSurfaces.TorusUniqueness.isParallelBy_band`: the product between two heights.
* `NormalSurfaces.TorusUniqueness.IsParallelBy.subset_manifoldInterior`.
-/

noncomputable section

open Set Function Topology
open scoped unitInterval

namespace NormalSurfaces.TorusUniqueness

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {F G H W W' : Set X}

/-- A product turned over. -/
theorem IsParallelBy.symm (h : IsParallelBy F G W) : IsParallelBy G F W := by
  obtain ⟨Φ, hΦ, hW, hF, hG⟩ := h
  let e : (Circle × Circle) × I ≃ₜ (Circle × Circle) × I :=
    (Homeomorph.refl _).prodCongr unitInterval.symmHomeomorph
  refine ⟨Φ ∘ e, hΦ.comp e.isEmbedding, (e.surjective.range_comp Φ).trans hW, ?_, ?_⟩
  · rw [← hG]
    simp [e]
  · rw [← hF]
    simp [e]

/-- An embedding carries a product to a product. -/
theorem IsParallelBy.image (h : IsParallelBy F G W) {f : X → Y} (hf : IsEmbedding f) :
    IsParallelBy (f '' F) (f '' G) (f '' W) := by
  obtain ⟨Φ, hΦ, rfl, rfl, rfl⟩ := h
  refine ⟨f ∘ Φ, hf.comp hΦ, range_comp f Φ, ?_, ?_⟩ <;> exact range_comp f _

/-- **Products end to end**: two products that meet in a common end only make one product. -/
theorem IsParallelBy.trans [T2Space X] (h : IsParallelBy F G W) (h' : IsParallelBy G H W')
    (hWW : W ∩ W' ⊆ G) : IsParallelBy F H (W ∪ W') := by
  obtain ⟨Φ, hΦ, rfl, rfl, hG⟩ := h
  obtain ⟨Φ', hΦ', rfl, hG', rfl⟩ := h'
  let e₁ := (hΦ.comp (isEmbedding_prodMkLeft (1 : I))).toHomeomorph.trans (Homeomorph.setCongr hG)
  let e₀ := (hΦ'.comp (isEmbedding_prodMkLeft (0 : I))).toHomeomorph.trans
    (Homeomorph.setCongr hG')
  let g : Circle × Circle ≃ₜ Circle × Circle := e₁.trans e₀.symm
  have hg : ∀ k, Φ' (g k, 0) = Φ (k, 1) := fun k =>
    congrArg Subtype.val (e₀.apply_symm_apply (e₁ k))
  let Ψ : (Circle × Circle) × I → X := fun z =>
    if (z.2 : ℝ) ≤ 1 / 2 then Φ (z.1, projIcc 0 1 zero_le_one (2 * (z.2 : ℝ)))
    else Φ' (g z.1, projIcc 0 1 zero_le_one (2 * (z.2 : ℝ) - 1))
  have hΨc : Continuous Ψ := by
    refine Continuous.if_le (hΦ.continuous.comp (by fun_prop)) (hΦ'.continuous.comp
      ((g.continuous.comp continuous_fst).prodMk (continuous_projIcc.comp (by fun_prop))))
      (by fun_prop) (by fun_prop) fun z hz => ?_
    show Φ (z.1, _) = Φ' (g z.1, _)
    rw [hz]
    norm_num [hg]
  have hlow : ∀ (z : (Circle × Circle) × I) (hz : (z.2 : ℝ) ≤ 1 / 2),
      (projIcc 0 1 zero_le_one (2 * (z.2 : ℝ)) : I) = ⟨2 * z.2, by linarith [z.2.2.1], by
        linarith⟩ := fun z hz => projIcc_of_mem _ ⟨by linarith [z.2.2.1], by linarith⟩
  have hhigh : ∀ (z : (Circle × Circle) × I) (hz : 1 / 2 ≤ (z.2 : ℝ)),
      (projIcc 0 1 zero_le_one (2 * (z.2 : ℝ) - 1) : I) = ⟨2 * z.2 - 1, by linarith, by
        linarith [z.2.2.2]⟩ := fun z hz => projIcc_of_mem _ ⟨by linarith, by linarith [z.2.2.2]⟩
  have hmix : ∀ z z' : (Circle × Circle) × I, (z.2 : ℝ) ≤ 1 / 2 → ¬ (z'.2 : ℝ) ≤ 1 / 2 →
      Ψ z ≠ Ψ z' := fun z z' hz hz' he => by
    simp only [Ψ, if_pos hz, if_neg hz'] at he
    obtain ⟨k, hk⟩ := hG'.ge (hWW ⟨⟨_, he⟩, mem_range_self _⟩)
    have h2 := congrArg (fun p : (Circle × Circle) × I => (p.2 : ℝ)) (hΦ'.injective hk)
    simp only [hhigh z' (not_le.1 hz').le, Icc.coe_zero] at h2
    linarith [not_le.1 hz']
  have hΨi : Injective Ψ := fun z z' he => by
    by_cases hz : (z.2 : ℝ) ≤ 1 / 2 <;> by_cases hz' : (z'.2 : ℝ) ≤ 1 / 2
    · simp only [Ψ, if_pos hz, if_pos hz', hlow z hz, hlow z' hz'] at he
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (hΦ.injective he)
      exact Prod.ext h1 (Subtype.ext (by linarith [congrArg Subtype.val h2]))
    · exact absurd he (hmix z z' hz hz')
    · exact absurd he.symm (hmix z' z hz' hz)
    · simp only [Ψ, if_neg hz, if_neg hz', hhigh z (not_le.1 hz).le,
        hhigh z' (not_le.1 hz').le] at he
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (hΦ'.injective he)
      exact Prod.ext (g.injective h1) (Subtype.ext (by linarith [congrArg Subtype.val h2]))
  refine ⟨Ψ, (hΨc.isClosedEmbedding hΨi).isEmbedding, ?_, ?_, ?_⟩
  · refine Subset.antisymm (range_subset_iff.2 fun z => ?_)
      (union_subset (range_subset_iff.2 fun z => ?_) (range_subset_iff.2 fun z => ?_))
    · by_cases hz : (z.2 : ℝ) ≤ 1 / 2
      · simp only [Ψ, if_pos hz]
        exact .inl (mem_range_self _)
      · simp only [Ψ, if_neg hz]
        exact .inr (mem_range_self _)
    · refine ⟨(z.1, ⟨z.2 / 2, by linarith [z.2.2.1], by linarith [z.2.2.2]⟩), ?_⟩
      have hz : (z.2 : ℝ) / 2 ≤ 1 / 2 := by linarith [z.2.2.2]
      simp only [Ψ, if_pos hz, mul_div_cancel₀ _ (two_ne_zero (α := ℝ)), projIcc_val]
    · obtain ⟨k, t⟩ := z
      rcases t.2.1.eq_or_lt with ht | ht
      · refine ⟨(g.symm k, ⟨1 / 2, by norm_num, by norm_num⟩), ?_⟩
        obtain rfl : t = 0 := Subtype.ext ht.symm
        have := hg (g.symm k)
        simp only [g.apply_symm_apply] at this
        simp [Ψ, this]
      · refine ⟨(g.symm k, ⟨((t : ℝ) + 1) / 2, by linarith, by linarith [t.2.2]⟩), ?_⟩
        have hz : ¬ ((t : ℝ) + 1) / 2 ≤ 1 / 2 := by linarith
        simp only [Ψ, if_neg hz, mul_div_cancel₀ _ (two_ne_zero (α := ℝ)), add_sub_cancel_right,
          projIcc_val, g.apply_symm_apply]
  · refine congrArg range (funext fun k => ?_)
    simp [Ψ]
  · rw [show (fun k => Ψ (k, 1)) = (fun k => Φ' (k, 1)) ∘ g from funext fun k => by
      norm_num [Ψ]]
    exact g.surjective.range_comp _

/-- **The product between two heights** of a product neighbourhood of a torus. -/
theorem isParallelBy_band {d : (Circle × Circle) × ℝ → X} (hd : IsEmbedding d) {a b : ℝ}
    (hab : a ≠ b) :
    IsParallelBy (d '' {p | p.2 = a}) (d '' {p | p.2 = b}) (d '' {p | p.2 ∈ uIcc a b}) := by
  let u : (Circle × Circle) × I → (Circle × Circle) × ℝ :=
    fun z => (z.1, AffineMap.lineMap a b (z.2 : ℝ))
  have huc : Continuous u := continuous_fst.prodMk
    (AffineMap.lineMap_continuous.comp (continuous_subtype_val.comp continuous_snd))
  have hui : Injective u := fun z z' he => by
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 he
    exact Prod.ext h1 (Subtype.ext (AffineMap.lineMap_injective ℝ hab h2))
  refine ⟨d ∘ u, hd.comp (huc.isClosedEmbedding hui).isEmbedding, ?_, ?_, ?_⟩
  · rw [range_comp]
    congr 1
    ext ⟨k, t⟩
    rw [mem_ofPred_eq, ← segment_eq_uIcc, segment_eq_image_lineMap]
    exact ⟨fun ⟨z, hz⟩ => ⟨z.2, z.2.2, (Prod.ext_iff.1 hz).2⟩,
      fun ⟨s, hs, he⟩ => ⟨(k, ⟨s, hs⟩), Prod.ext rfl he⟩⟩
  · rw [show (fun k => (d ∘ u) (k, 0)) = d ∘ fun k => (k, a) from funext fun k => by simp [u],
      range_comp]
    congr 1
    ext ⟨k, t⟩
    simp [eq_comm]
  · rw [show (fun k => (d ∘ u) (k, 1)) = d ∘ fun k => (k, b) from funext fun k => by simp [u],
      range_comp]
    congr 1
    ext ⟨k, t⟩
    simp [eq_comm]

/-- A product between tori of the interior lies in the interior. -/
theorem IsParallelBy.subset_manifoldInterior
    (hX : Canon.IsTopologicalManifoldWithBoundary 3 X) (h : IsParallelBy F G W)
    (hF : F ⊆ Canon.manifoldInterior 3 X) (hG : G ⊆ Canon.manifoldInterior 3 X) :
    W ⊆ Canon.manifoldInterior 3 X := by
  obtain ⟨Φ, hΦ, rfl, rfl, rfl⟩ := h
  rintro _ ⟨⟨k, t⟩, rfl⟩
  by_cases h0 : t = 0
  · exact hF ⟨k, by rw [h0]⟩
  by_cases h1 : t = 1
  · exact hG ⟨k, by rw [h1]⟩
  exact (TorusFamily.isOpen_product_off_ends hΦ hX).2 ⟨(k, t), ⟨h0, h1⟩, rfl⟩

end NormalSurfaces.TorusUniqueness

end
