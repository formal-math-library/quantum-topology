/-
The two halves of the bigon cut it into two copies of itself.
-/
import Canon.Skein.Bigon
import Canon.Lemmas.Skein.BigonBasis
import Canon.Lemmas.Skein.StripGluing
import Canon.Lemmas.Manifold.Orientation.ProdMap
import Canon.Lemmas.Manifold.SmoothDomain
import Canon.Lemmas.Surface.IntervalCircle

/-!
# The two halves of the bigon

The bigon is the strip `[0, 1] × ℝ`.  The maps `Skein.Bigon.IsCoproduct.half i`,
`(x, y) ↦ ((x + i) / 2, y)` for `i = 0, 1`, send it onto its left half and onto its right half.
They are the maps `Skein.stripLeft` and `Skein.stripRight`.  Each of them is a smooth closed
embedding that preserves the orientation of the bigon, and together they cut the bigon into two
copies of itself: they form a quotient map from two copies of the strip onto the strip, and two
different points have the same image only if both lie on the boundary, one on the line `x = 1` of
the left copy and one on the line `x = 0` of the right copy.  These are the hypotheses on the
pieces of a cut under which the state sum over the cut is defined.

## Main statements

* `Skein.Bigon.half_zero_eq_stripLeft`, `Skein.Bigon.half_one_eq_stripRight`: the two halves.
* `Skein.Bigon.contMDiff_half`, `Skein.Bigon.preserves_half`,
  `Skein.Bigon.isClosedEmbedding_half`: each half is a smooth, orientation-preserving closed
  embedding.
* `Skein.Bigon.isCutFamily_half`: the two halves cut the bigon, with the three properties above.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Skein

namespace Bigon

/-- The left half of the bigon is the map of the strip onto its left half. -/
theorem half_zero_eq_stripLeft : IsCoproduct.half 0 = stripLeft :=
  eq_stripLeft fun z => ⟨half_zero_fst z, rfl⟩

/-- The right half of the bigon is the map of the strip onto its right half. -/
theorem half_one_eq_stripRight : IsCoproduct.half 1 = stripRight :=
  eq_stripRight fun z => ⟨half_one_fst z, rfl⟩

/-- The affine map `x ↦ (x + i) / 2` of the segment `[0, 1]` onto its left half, for `i = 0`, and
onto its right half, for `i = 1`. -/
def halfSegment (i : Fin 2) (z : Icc (0 : ℝ) 1) : Icc (0 : ℝ) 1 :=
  ⟨((z : ℝ) + ((i : ℕ) : ℝ)) / 2, by
    have h0 : (0 : ℝ) ≤ ((i : ℕ) : ℝ) := Nat.cast_nonneg _
    have h1 : ((i : ℕ) : ℝ) ≤ 1 := by
      have h := (Nat.cast_le (α := ℝ)).2 (Nat.le_of_lt_succ i.2)
      rwa [Nat.cast_one] at h
    constructor <;> linarith [z.2.1, z.2.2]⟩

/-- A half of the bigon is the product of the map of the segment onto its half and of the
identity of the line. -/
theorem half_eq_prodMap (i : Fin 2) : IsCoproduct.half i = Prod.map (halfSegment i) id :=
  funext fun p => Prod.ext (Subtype.ext (half_fst_snd i p).1) rfl

/-- The map of the segment onto its `i`-th half is smooth. -/
theorem contMDiff_halfSegment (i : Fin 2) : ContMDiff (𝓡∂ 1) (𝓡∂ 1) ∞ (halfSegment i) := by
  rw [contMDiff_iff_comp_subtypeVal_Icc]
  refine ⟨?_, ?_⟩
  · exact Continuous.subtype_mk (by fun_prop) _
  · have h : ((fun z : Icc (0 : ℝ) 1 => (z : ℝ)) ∘ halfSegment i) =
        (fun t : ℝ => (t + ((i : ℕ) : ℝ)) / 2) ∘ fun z : Icc (0 : ℝ) 1 => (z : ℝ) := rfl
    rw [h]
    exact ((contDiff_id.add contDiff_const).div_const 2).contMDiff.comp contMDiff_subtypeVal_Icc

/-- The map of the segment onto its `i`-th half preserves the orientation of the segment. -/
theorem preservesAt_halfSegment (i : Fin 2) (z : Icc (0 : ℝ) 1) :
    (Manifold.Orientation.icc 0 1).PreservesAt (Manifold.Orientation.icc 0 1)
      (halfSegment i) z := by
  have hval : ∀ w : Icc (0 : ℝ) 1,
      MDifferentiableAt (𝓡∂ 1) 𝓘(ℝ, ℝ) (Subtype.val : Icc (0 : ℝ) 1 → ℝ) w := fun w =>
    (contMDiff_subtypeVal_Icc (n := 1) _).mdifferentiableAt one_ne_zero
  have hder : HasDerivAt (fun t : ℝ => (t + ((i : ℕ) : ℝ)) / 2) (1 / 2) (z : ℝ) :=
    ((hasDerivAt_id (z : ℝ)).add_const ((i : ℕ) : ℝ)).div_const 2
  have hb : Manifold.lineOrientation.PreservesAt Manifold.lineOrientation
      (fun t : ℝ => (t + ((i : ℕ) : ℝ)) / 2) (z : ℝ) :=
    Manifold.Orientation.preservesAt_ofModel_of_hasDerivAt_pos hder (by norm_num) _
  have hdb : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => (t + ((i : ℕ) : ℝ)) / 2)
      (z : ℝ) :=
    hder.differentiableAt.mdifferentiableAt
  have hcomp : (Subtype.val : Icc (0 : ℝ) 1 → ℝ) ∘ halfSegment i =
      (fun t : ℝ => (t + ((i : ℕ) : ℝ)) / 2) ∘ (Subtype.val : Icc (0 : ℝ) 1 → ℝ) := rfl
  refine Manifold.Orientation.PreservesAt.of_comp_left (g := Subtype.val)
    (Manifold.Orientation.preserves_subtypeVal_Icc (halfSegment i z)) ?_ (hval _)
    ((contMDiff_halfSegment i z).mdifferentiableAt (by simp))
  rw [hcomp]
  exact hb.comp (Manifold.Orientation.preserves_subtypeVal_Icc z) hdb (hval z)

/-- Each half of the bigon is smooth. -/
theorem contMDiff_half (i : Fin 2) :
    ContMDiff ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) ∞ (IsCoproduct.half i) := by
  rw [half_eq_prodMap]
  exact (contMDiff_halfSegment i).prodMap contMDiff_id

/-- Each half of the bigon preserves the orientation of the bigon. -/
theorem preserves_half (i : Fin 2) : orientation.Preserves orientation (IsCoproduct.half i) := by
  intro p
  rw [half_eq_prodMap]
  have hd1 : MDifferentiableAt (𝓡∂ 1) (𝓡∂ 1) (halfSegment i) p.1 :=
    (contMDiff_halfSegment i p.1).mdifferentiableAt (by simp)
  have hd2 : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (id : ℝ → ℝ) p.2 := mdifferentiableAt_id
  exact Manifold.Orientation.PreservesAt.prodMap (preservesAt_halfSegment i p.1)
    (Manifold.Orientation.preservesAt_id Manifold3.realLine p.2) hd1 hd2

/-- Each half of the bigon is a closed embedding. -/
theorem isClosedEmbedding_half (i : Fin 2) : Topology.IsClosedEmbedding (IsCoproduct.half i) := by
  revert i
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
  · rw [half_zero_eq_stripLeft]
    exact isClosedEmbedding_stripLeft
  · rw [half_one_eq_stripRight]
    exact isClosedEmbedding_stripRight

/-- Two points of the two copies of the strip with the same image in the strip are equal, or both
lie on the boundary. -/
theorem half_eq_half_imp (f g : Fin 2) (x y : Icc (0 : ℝ) 1 × ℝ)
    (h : IsCoproduct.half f x = IsCoproduct.half g y) :
    (f = g ∧ x = y) ∨ (x ∈ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ) ∧
      y ∈ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) := by
  revert f g
  refine Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨?_, ?_⟩, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩
  · intro h
    rw [half_zero_eq_stripLeft] at h
    exact Or.inl ⟨rfl, injective_stripLeft h⟩
  · intro h
    rw [half_zero_eq_stripLeft, half_one_eq_stripRight, stripLeft_eq_stripRight_iff] at h
    exact Or.inr ⟨(mem_boundary_strip_iff x).2 (Or.inr h.1),
      (mem_boundary_strip_iff y).2 (Or.inl h.2.1)⟩
  · intro h
    rw [half_zero_eq_stripLeft, half_one_eq_stripRight] at h
    have h' := (stripLeft_eq_stripRight_iff y x).1 h.symm
    exact Or.inr ⟨(mem_boundary_strip_iff x).2 (Or.inl h'.2.1),
      (mem_boundary_strip_iff y).2 (Or.inr h'.1)⟩
  · intro h
    rw [half_one_eq_stripRight] at h
    exact Or.inl ⟨rfl, injective_stripRight h⟩

/-- The two halves of the bigon cover it. -/
theorem exists_half_eq (z : Icc (0 : ℝ) 1 × ℝ) : ∃ i x, IsCoproduct.half i x = z := by
  have hz : z ∈ range stripLeft ∪ range stripRight := by
    rw [range_stripLeft_union_range_stripRight]
    exact mem_univ z
  rcases hz with ⟨x, hx⟩ | ⟨x, hx⟩
  · exact ⟨0, x, by rw [half_zero_eq_stripLeft, hx]⟩
  · exact ⟨1, x, by rw [half_one_eq_stripRight, hx]⟩

/-- **The two halves cut the bigon.**  The maps `(x, y) ↦ ((x + i) / 2, y)`, `i = 0, 1`, cut the
strip into two copies of itself, by smooth orientation-preserving closed embeddings. -/
theorem isCutFamily_half :
    IsCutFamily ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) IsCoproduct.half ∧
      (∀ i, ContMDiff ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) ∞ (IsCoproduct.half i)) ∧
      (∀ i, orientation.Preserves orientation (IsCoproduct.half i)) ∧
      ∀ i, Topology.IsClosedEmbedding (IsCoproduct.half i) := by
  refine ⟨⟨?_, half_eq_half_imp⟩, contMDiff_half, preserves_half, isClosedEmbedding_half⟩
  have hcont : Continuous (Sigma.uncurry IsCoproduct.half :
      (Σ _ : Fin 2, Icc (0 : ℝ) 1 × ℝ) → Icc (0 : ℝ) 1 × ℝ) :=
    continuous_sigma fun i => (isClosedEmbedding_half i).continuous
  have hclosed : IsClosedMap (Sigma.uncurry IsCoproduct.half :
      (Σ _ : Fin 2, Icc (0 : ℝ) 1 × ℝ) → Icc (0 : ℝ) 1 × ℝ) := by
    intro C hC
    have himg : (Sigma.uncurry IsCoproduct.half :
        (Σ _ : Fin 2, Icc (0 : ℝ) 1 × ℝ) → Icc (0 : ℝ) 1 × ℝ) '' C =
        ⋃ i : Fin 2, IsCoproduct.half i ''
          ((fun x : Icc (0 : ℝ) 1 × ℝ => (⟨i, x⟩ : Σ _ : Fin 2, Icc (0 : ℝ) 1 × ℝ)) ⁻¹' C) := by
      ext z
      simp only [mem_image, mem_iUnion, mem_preimage]
      constructor
      · rintro ⟨⟨i, x⟩, hx, rfl⟩
        exact ⟨i, x, hx, rfl⟩
      · rintro ⟨i, x, hx, rfl⟩
        exact ⟨⟨i, x⟩, hx, rfl⟩
    rw [himg]
    exact isClosed_iUnion_of_finite fun i =>
      (isClosedEmbedding_half i).isClosedMap _ (hC.preimage
        (continuous_sigmaMk (σ := fun _ : Fin 2 => Icc (0 : ℝ) 1 × ℝ) (i := i)))
  have hsurj : Function.Surjective (Sigma.uncurry IsCoproduct.half :
      (Σ _ : Fin 2, Icc (0 : ℝ) 1 × ℝ) → Icc (0 : ℝ) 1 × ℝ) := fun z => by
    obtain ⟨i, x, hx⟩ := exists_half_eq z
    exact ⟨⟨i, x⟩, hx⟩
  exact hclosed.isQuotientMap hcont hsurj

end Bigon

end Skein
