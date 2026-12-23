/-
Embeddings of half-open cylinders at their open end.
-/
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.UnitInterval

/-!
# Embeddings of half-open cylinders

The half-open cylinder `Y × (0, 1]` is embedded in `X × (0, 1]` away from the top and onto a
neighbourhood of the open end.  What is left of `X × (0, 1]` then joins the top with the image of
`Y × {1}`, and the question is whether it is a product of `X` with an interval.

## Main definitions

* `EndProduct.IsEndEmbedding j`: `j` is such an embedding.
* `EndProduct.IsProductAbove j A Φ`: over the set `A`, the map `Φ` is a product structure on what is
  left.

## Main results

* `EndProduct.IsProductAbove.exists_homeomorph`: a product structure gives a homeomorphism of `X`
  with `Y`.
-/

open Set Topology
open scoped unitInterval

namespace EndProduct

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The map `j` embeds the half-open cylinder on `Y` in the one on `X`, onto a closed neighbourhood
of the open end that does not meet the top and has the image of the top as its frontier. -/
structure IsEndEmbedding (j : Y × Ioc (0 : ℝ) 1 → X × Ioc (0 : ℝ) 1) : Prop where
  isClosedEmbedding : IsClosedEmbedding j
  isOpen_image : IsOpen (j '' {q | (q.2 : ℝ) < 1})
  lt_one : ∀ q, ((j q).2 : ℝ) < 1
  exists_mem_range : ∃ ε : ℝ, 0 < ε ∧ ∀ p : X × Ioc (0 : ℝ) 1, (p.2 : ℝ) < ε → p ∈ range j

/-- The half-open cylinder in the open cylinder of twice the length. A map of half-open cylinders
has a collar on both sides of the top when it extends over this inclusion to an open embedding. -/
def inclusion (q : Y × Ioc (0 : ℝ) 1) : Y × Ioo (0 : ℝ) 2 :=
  (q.1, ⟨q.2, q.2.2.1, q.2.2.2.trans_lt one_lt_two⟩)

theorem continuous_inclusion : Continuous (inclusion : Y × Ioc (0 : ℝ) 1 → Y × Ioo (0 : ℝ) 2) := by
  unfold inclusion
  fun_prop

omit [TopologicalSpace Y] in
theorem inclusion_injective :
    Function.Injective (inclusion : Y × Ioc (0 : ℝ) 1 → Y × Ioo (0 : ℝ) 2) := fun _ _ h =>
  Prod.ext (congrArg (fun q : Y × Ioo (0 : ℝ) 2 => q.1) h)
    (Subtype.ext (congrArg (fun q : Y × Ioo (0 : ℝ) 2 => (q.2 : ℝ)) h))

omit [TopologicalSpace Y] in
theorem inclusion_image {T : Set ℝ} (hT : T ⊆ Iic 1) :
    inclusion '' {q : Y × Ioc (0 : ℝ) 1 | (q.2 : ℝ) ∈ T} =
      {q : Y × Ioo (0 : ℝ) 2 | (q.2 : ℝ) ∈ T} := by
  refine subset_antisymm ?_ fun q hq => ⟨(q.1, ⟨q.2, q.2.2.1, hT hq⟩), hq, rfl⟩
  rintro _ ⟨q, hq, rfl⟩
  exact hq

/-- The heights above a positive one are compact. -/
theorem isCompact_setOf_le {c : ℝ} (hc : 0 < c) : IsCompact {t : Ioc (0 : ℝ) 1 | c ≤ t} := by
  rw [Subtype.isCompact_iff]
  convert isCompact_Icc (a := c) (b := 1) using 1
  ext t
  exact ⟨by rintro ⟨s, hs, rfl⟩; exact ⟨hs, s.2.2⟩,
    fun h => ⟨⟨t, hc.trans_le h.1, h.2⟩, h.1, rfl⟩⟩

/-- What an embedding of half-open cylinders leaves is compact. -/
theorem IsEndEmbedding.isCompact_compl [CompactSpace X] [CompactSpace Y]
    {j : Y × Ioc (0 : ℝ) 1 → X × Ioc (0 : ℝ) 1} (hj : IsEndEmbedding j) :
    IsCompact (j '' {q | (q.2 : ℝ) < 1})ᶜ := by
  obtain ⟨ε, hε, h⟩ := hj.exists_mem_range
  have hb : IsCompact (range fun y => j (y, ⟨1, one_pos, le_rfl⟩)) :=
    isCompact_range (hj.isClosedEmbedding.continuous.comp (by fun_prop))
  refine ((isCompact_univ.prod (isCompact_setOf_le hε)).union hb).of_isClosed_subset
    hj.isOpen_image.isClosed_compl fun p hp => or_iff_not_imp_left.2 fun h' => ?_
  obtain ⟨q, rfl⟩ := h p (not_le.1 fun h'' => h' ⟨trivial, h''⟩)
  refine ⟨q.1, congrArg j (Prod.ext rfl (Subtype.ext ?_))⟩
  exact (q.2.2.2.eq_of_not_lt fun h'' => hp ⟨q, h'', rfl⟩).symm

/-- Over the set `A` the map `Φ` is a homeomorphism of the product of `A` with the unit interval
onto what the map `j` leaves of the half-open cylinder; it is the identity on the top, and the
bottom goes to the image of the top under `j`. -/
structure IsProductAbove (j : Y × Ioc (0 : ℝ) 1 → X × Ioc (0 : ℝ) 1) (A : Set X)
    (Φ : X × I → X × Ioc (0 : ℝ) 1) : Prop where
  continuousOn : ContinuousOn Φ (A ×ˢ univ)
  injOn : InjOn Φ (A ×ˢ univ)
  image_eq : Φ '' (A ×ˢ univ) = A ×ˢ univ \ j '' {q | (q.2 : ℝ) < 1}
  apply_one : ∀ x ∈ A, Φ (x, 1) = (x, ⟨1, one_pos, le_rfl⟩)
  image_zero : Φ '' (A ×ˢ {0}) = A ×ˢ univ ∩ j '' {q | (q.2 : ℝ) = 1}

namespace IsProductAbove

variable {j : Y × Ioc (0 : ℝ) 1 → X × Ioc (0 : ℝ) 1} {A : Set X} {Φ : X × I → X × Ioc (0 : ℝ) 1}

/-- A product structure over the whole space gives a homeomorphism of the two spaces, along the
lines of the product. -/
theorem exists_homeomorph [CompactSpace X] [T2Space X] (hj : IsEndEmbedding j)
    (h : IsProductAbove j univ Φ) :
    ∃ θ : X ≃ₜ Y, ∀ x, Φ (x, 0) = j (θ x, ⟨1, one_pos, le_rfl⟩) := by
  have hΦ : Continuous Φ := by simpa using h.continuousOn
  have hinj : Function.Injective Φ := by simpa [injOn_univ] using h.injOn
  have h0 : ∀ x, ∃ y, j (y, ⟨1, one_pos, le_rfl⟩) = Φ (x, 0) := fun x => by
    obtain ⟨-, ⟨y, t⟩, ht, e⟩ := h.image_zero.le ⟨(x, 0), by simp, rfl⟩
    obtain rfl : t = ⟨1, one_pos, le_rfl⟩ := Subtype.ext ht
    exact ⟨y, e⟩
  choose θ hθ using h0
  have hc : Continuous θ := by
    have : Continuous fun x => (θ x, (⟨1, one_pos, le_rfl⟩ : Ioc (0 : ℝ) 1)) :=
      hj.isClosedEmbedding.isInducing.continuous_iff.2 (by
        simp only [Function.comp_def, hθ]
        fun_prop)
    exact continuous_fst.comp this
  have hb : Function.Bijective θ := by
    refine ⟨fun x x' e => ?_, fun y => ?_⟩
    · have h' : Φ (x, 0) = Φ (x', 0) := by rw [← hθ, ← hθ, e]
      exact congrArg Prod.fst (hinj h')
    · obtain ⟨⟨x, t⟩, hx, e⟩ := h.image_zero.ge
        ⟨by simp, (y, ⟨1, one_pos, le_rfl⟩), rfl, rfl⟩
      obtain rfl : t = 0 := by simpa using hx
      refine ⟨x, congrArg Prod.fst (hj.isClosedEmbedding.injective ((hθ x).trans e))⟩
  have : T2Space Y := by
    refine (hj.isClosedEmbedding.isEmbedding.comp
      (g := j) (f := fun y => (y, (⟨1, one_pos, le_rfl⟩ : Ioc (0 : ℝ) 1))) ?_).t2Space
    exact isEmbedding_prodMkLeft _
  exact ⟨hc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective θ hb), fun x => (hθ x).symm⟩

end IsProductAbove

/-- A homeomorphism of the product with what is left, the top going to the top and the bottom to the
image of the top, gives a product structure. -/
theorem IsEndEmbedding.exists_isProductAbove [CompactSpace X] [T2Space X]
    {j : Y × Ioc (0 : ℝ) 1 → X × Ioc (0 : ℝ) 1} (hj : IsEndEmbedding j)
    {G : X × I → X × Ioc (0 : ℝ) 1} (hG : Continuous G)
    (hi : Function.Injective G) (hr : range G = (j '' {q | (q.2 : ℝ) < 1})ᶜ)
    (h1 : ∀ p, ((G p).2 : ℝ) = 1 ↔ p.2 = 1) (h0 : ∀ p, G p ∈ j '' {q | (q.2 : ℝ) = 1} ↔ p.2 = 0) :
    ∃ Φ, IsProductAbove j univ Φ := by
  have ht : ∀ p : X × Ioc (0 : ℝ) 1, (p.2 : ℝ) = 1 → p ∈ range G := fun p hp => by
    rw [hr]
    rintro ⟨q, -, rfl⟩
    exact (hj.lt_one q).ne hp
  have hb : j '' {q | (q.2 : ℝ) = 1} ⊆ range G := by
    rw [hr]
    rintro _ ⟨q, hq, rfl⟩ ⟨q', hq', e⟩
    obtain rfl := hj.isClosedEmbedding.injective e
    exact (ne_of_lt hq') hq
  have hg : ∀ x, ∃ y, G (y, 1) = (x, ⟨1, one_pos, le_rfl⟩) := fun x => by
    obtain ⟨⟨y, t⟩, e⟩ := ht (x, ⟨1, one_pos, le_rfl⟩) rfl
    obtain rfl : t = 1 := (h1 (y, t)).1 (by rw [e])
    exact ⟨y, e⟩
  have hgb : Function.Bijective fun x => (G (x, 1)).1 := by
    refine ⟨fun x y e => ?_, fun x => ?_⟩
    · exact congrArg Prod.fst
        (hi (Prod.ext e (Subtype.ext (((h1 (x, 1)).2 rfl).trans ((h1 (y, 1)).2 rfl).symm))))
    · obtain ⟨y, hy⟩ := hg x
      exact ⟨y, congrArg Prod.fst hy⟩
  let θ : X ≃ₜ X := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ hgb)
    (show Continuous fun x => (G (x, 1)).1 by fun_prop)
  have hθ : ∀ x, G (θ.symm x, 1) = (x, ⟨1, one_pos, le_rfl⟩) := fun x =>
    Prod.ext (θ.apply_symm_apply x) (Subtype.ext ((h1 (θ.symm x, 1)).2 rfl))
  have hs : Function.Surjective fun p : X × I => (θ.symm p.1, p.2) := fun p =>
    ⟨(θ p.1, p.2), by simp⟩
  refine ⟨fun p => G (θ.symm p.1, p.2), by fun_prop, fun p _ q _ e => ?_, ?_, fun x _ => hθ x, ?_⟩
  · have h : (θ.symm p.1, p.2) = (θ.symm q.1, q.2) := hi e
    exact Prod.ext (θ.symm.injective (congrArg Prod.fst h)) (Prod.ext_iff.1 h).2
  · rw [univ_prod_univ, image_univ, univ_prod_univ, ← compl_eq_univ_sdiff, ← hr]
    exact hs.range_comp G
  · rw [univ_prod_univ, univ_inter]
    ext p
    constructor
    · rintro ⟨⟨x, t⟩, hx, rfl⟩
      exact (h0 _).2 (by simpa using hx)
    · intro hp
      obtain ⟨q, rfl⟩ := hb hp
      obtain ⟨q', rfl⟩ := hs q
      exact ⟨q', by simpa using (h0 _).1 hp, rfl⟩

end EndProduct
