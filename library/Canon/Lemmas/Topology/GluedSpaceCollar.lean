/-
The open thickenings of the pieces of a glued space by a collar of the seam.
-/
import Canon.Lemmas.Topology.GluedSpace
import Mathlib.Topology.UnitInterval

/-!
# Thickened pieces of a glued space

In a space `GluedSpace a b` with collars `c₁` and `c₂` of the seam in the two pieces, each piece
together with the two-sided collar is an open set which deforms onto the piece, keeping the piece
fixed; the two open sets cover the space and meet in the two-sided collar.

## Main results

* `exists_deformation_of_collar`: a closed set with an outer collar is a deformation retract.
* `GluedSpace.union_thickening_eq_univ`, `GluedSpace.inter_thickening`: the cover.
* `GluedSpace.exists_deformation_inl`, `GluedSpace.exists_deformation_inr`: the deformations.
-/

open Set Function Topology
open scoped unitInterval NNReal

/-- If the rest of the set `U` is a collar `d` whose bottom is its part in the closed set `S`,
then `U` deforms into `S`, keeping `S` fixed: slide down the collar. -/
theorem exists_deformation_of_collar {X N : Type*} [TopologicalSpace X] [TopologicalSpace N]
    {S T U : Set X} (hS : IsClosed S) (hT : IsClosed T) (hcov : U ⊆ S ∪ T) {d : ℝ≥0 × N → X}
    (hd : IsEmbedding d) (hrange : T ∩ U = range d) (hd0 : ∀ p, d p ∈ S ↔ p.1 = 0) :
    ∃ H : C(U × I, U), (∀ x, H (x, 0) = x) ∧ (∀ x, (H (x, 1)).1 ∈ S) ∧
      ∀ x t, x.1 ∈ S → H (x, t) = x := by
  classical
  have hdU : ∀ p, d p ∈ U := fun p => (hrange.symm.subset (mem_range_self p)).2
  let d' : ℝ≥0 × N → U := fun p => ⟨d p, hdU p⟩
  have hd' : IsEmbedding d' := hd.codRestrict U hdU
  let g : (ℝ≥0 × N) × I → U := fun q => d' (q.1.1 * unitInterval.toNNReal (σ q.2), q.1.2)
  let j : (ℝ≥0 × N) × I → U × I := Prod.map d' id
  have hj : IsInducing j := hd'.isInducing.prodMap IsInducing.id
  have hji : Injective j := hd'.injective.prodMap injective_id
  let F : U × I → U := extend j g Prod.fst
  have hFj : ∀ q, F (j q) = g q := fun q => hji.extend_apply _ _ q
  have hFout : ∀ x : U, x ∉ range d' → ∀ t, F (x, t) = x := fun x hx t =>
    extend_apply' _ _ _ fun ⟨q, hq⟩ => hx ⟨q.1, congrArg Prod.fst hq⟩
  have hFS : ∀ x : U, x.1 ∈ S → ∀ t, F (x, t) = x := by
    intro x hx t
    by_cases h : x ∈ range d'
    · obtain ⟨⟨r, y⟩, rfl⟩ := h
      obtain rfl : r = 0 := (hd0 _).1 hx
      refine (hFj ((0, y), t)).trans ?_
      simp [g]
    · exact hFout x h t
  have hrange' : range d' = Subtype.val ⁻¹' T := by
    ext x
    constructor
    · rintro ⟨p, rfl⟩
      exact (hrange.symm.subset (mem_range_self p)).1
    · intro hx
      obtain ⟨p, hp⟩ := hrange.subset ⟨hx, x.2⟩
      exact ⟨p, Subtype.ext hp⟩
  have h1 : ContinuousOn F ((Subtype.val ⁻¹' S) ×ˢ univ) :=
    continuous_fst.continuousOn.congr fun q hq => hFS q.1 hq.1 q.2
  have h2 : ContinuousOn F ((Subtype.val ⁻¹' T) ×ˢ univ) := by
    have e : (Subtype.val ⁻¹' T : Set U) ×ˢ (univ : Set I) = j '' univ := by
      rw [image_univ, range_prodMap, range_id, hrange']
    rw [e, hj.continuousOn_image_iff, continuousOn_univ]
    have : Continuous g := by
      refine hd'.continuous.comp (((continuous_fst.comp continuous_fst).mul ?_).prodMk
        (continuous_snd.comp continuous_fst))
      exact unitInterval.toNNReal_continuous.comp
        (unitInterval.continuous_symm.comp continuous_snd)
    exact this.congr fun q => (hFj q).symm
  have hF : Continuous F := continuousOn_univ.1 ((h1.union_of_isClosed h2
    ((hS.preimage continuous_subtype_val).prod isClosed_univ)
    ((hT.preimage continuous_subtype_val).prod isClosed_univ)).mono fun q _ =>
      (hcov q.1.2).imp (fun h => ⟨h, trivial⟩) fun h => ⟨h, trivial⟩)
  refine ⟨⟨F, hF⟩, fun x => ?_, fun x => ?_, fun x t hx => hFS x hx t⟩
  · by_cases h : x ∈ range d'
    · obtain ⟨p, rfl⟩ := h
      refine (hFj (p, 0)).trans ?_
      simp [g]
    · exact hFout x h 0
  · by_cases h : x ∈ range d'
    · obtain ⟨p, rfl⟩ := h
      show (F (j (p, 1))).1 ∈ S
      rw [hFj]
      exact (hd0 _).2 (by simp)
    · have hT' : x.1 ∉ T := fun hT' => h (hrange'.symm ▸ hT')
      show (F (x, 1)).1 ∈ S
      rw [hFout x h]
      exact (hcov x.2).resolve_right hT'

namespace GluedSpace

variable {A B N : Type*} {a : N → A} {b : N → B} {c₁ : ℝ≥0 × N → A} {c₂ : ℝ≥0 × N → B}

/-- The two thickened pieces cover the glued space. -/
theorem union_thickening_eq_univ :
    (range (inl a b) ∪ range (bicollar a b c₁ c₂)) ∪
      (range (inr a b) ∪ range (bicollar a b c₁ c₂)) = univ :=
  eq_univ_of_forall fun x => (exists_inl_or_inr x).imp
    (fun ⟨p, hp⟩ => Or.inl ⟨p, hp.symm⟩) fun ⟨q, hq⟩ => Or.inl ⟨q, hq.symm⟩

/-- The two thickened pieces meet in the two-sided collar. -/
theorem inter_thickening (ha : Injective a) (hb : Injective b) (h₁ : ∀ y, c₁ (0, y) = a y) :
    (range (inl a b) ∪ range (bicollar a b c₁ c₂)) ∩
      (range (inr a b) ∪ range (bicollar a b c₁ c₂)) = range (bicollar a b c₁ c₂) := by
  refine Subset.antisymm ?_ fun x hx => ⟨Or.inr hx, Or.inr hx⟩
  rintro x ⟨hx | hx, hx' | hx'⟩
  · obtain ⟨p, rfl⟩ := hx
    obtain ⟨q, hq⟩ := hx'
    obtain ⟨y, rfl, -⟩ := (inl_eq_inr_iff ha hb).1 hq.symm
    exact ⟨(0, y), bicollar_zero h₁ y⟩
  all_goals first | exact hx | exact hx'

/-- In the second piece the thickened first piece is the collar. -/
theorem preimage_inr_thickening (ha : Injective a) (hb : Injective b) (hc₁ : Injective c₁)
    (h₁ : ∀ y, c₁ (0, y) = a y) (h₂ : ∀ y, c₂ (0, y) = b y) :
    inr a b ⁻¹' (range (inl a b) ∪ range (bicollar a b c₁ c₂)) = range c₂ := by
  ext z
  constructor
  · rintro (⟨x, hx⟩ | ⟨⟨s, y⟩, hs⟩)
    · obtain ⟨y, -, rfl⟩ := (inl_eq_inr_iff ha hb).1 hx
      exact ⟨(0, y), h₂ y⟩
    · exact ⟨_, ((inr_eq_bicollar_iff ha hb hc₁ h₁ h₂).1 hs.symm).2.symm⟩
  · rintro ⟨⟨r, y⟩, rfl⟩
    refine Or.inr ⟨((r : ℝ), y), ?_⟩
    rw [bicollar_of_nonneg h₁ h₂ r.coe_nonneg]
    simp

/-- In the first piece the thickened second piece is the collar. -/
theorem preimage_inl_thickening (ha : Injective a) (hb : Injective b) (hc₂ : Injective c₂)
    (h₁ : ∀ y, c₁ (0, y) = a y) (h₂ : ∀ y, c₂ (0, y) = b y) :
    inl a b ⁻¹' (range (inr a b) ∪ range (bicollar a b c₁ c₂)) = range c₁ := by
  ext x
  constructor
  · rintro (⟨z, hz⟩ | ⟨⟨s, y⟩, hs⟩)
    · obtain ⟨y, rfl, -⟩ := (inl_eq_inr_iff ha hb).1 hz.symm
      exact ⟨(0, y), h₁ y⟩
    · exact ⟨_, ((inl_eq_bicollar_iff ha hb hc₂ h₂).1 hs.symm).2.symm⟩
  · rintro ⟨⟨r, y⟩, rfl⟩
    refine Or.inr ⟨(-(r : ℝ), y), ?_⟩
    rw [bicollar_of_nonpos (by simp)]
    simp

variable [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace N]

/-- The thickened first piece is open. -/
theorem isOpen_inl_thickening (ha : Injective a) (hb : Injective b) (hc₁ : Injective c₁)
    (hc₂ : IsOpenEmbedding c₂) (h₁ : ∀ y, c₁ (0, y) = a y) (h₂ : ∀ y, c₂ (0, y) = b y) :
    IsOpen (range (inl a b) ∪ range (bicollar a b c₁ c₂)) := by
  rw [isOpen_iff, preimage_inr_thickening ha hb hc₁ h₁ h₂, preimage_union, preimage_range,
    univ_union]
  exact ⟨isOpen_univ, hc₂.isOpen_range⟩

/-- The thickened second piece is open. -/
theorem isOpen_inr_thickening (ha : Injective a) (hb : Injective b) (hc₁ : IsOpenEmbedding c₁)
    (hc₂ : Injective c₂) (h₁ : ∀ y, c₁ (0, y) = a y) (h₂ : ∀ y, c₂ (0, y) = b y) :
    IsOpen (range (inr a b) ∪ range (bicollar a b c₁ c₂)) := by
  rw [isOpen_iff, preimage_inl_thickening ha hb hc₂ h₁ h₂, preimage_union, preimage_range,
    univ_union]
  exact ⟨hc₁.isOpen_range, isOpen_univ⟩

/-- The thickened first piece deforms onto the first piece, keeping it fixed. -/
theorem exists_deformation_inl (ha : IsClosedEmbedding a) (hb : IsClosedEmbedding b)
    (hc₁ : Injective c₁) (hc₂ : IsEmbedding c₂) (h₁ : ∀ y, c₁ (0, y) = a y)
    (h₂ : ∀ y, c₂ (0, y) = b y) :
    ∃ H : C(↥(range (inl a b) ∪ range (bicollar a b c₁ c₂)) × I,
        ↥(range (inl a b) ∪ range (bicollar a b c₁ c₂))),
      (∀ x, H (x, 0) = x) ∧ (∀ x, (H (x, 1)).1 ∈ range (inl a b)) ∧
        ∀ x t, x.1 ∈ range (inl a b) → H (x, t) = x := by
  refine exists_deformation_of_collar (isClosedEmbedding_inl ha hb).isClosed_range
    (isClosedEmbedding_inr ha hb).isClosed_range
    (fun x _ => (exists_inl_or_inr x).imp (fun ⟨p, hp⟩ => ⟨p, hp.symm⟩)
      fun ⟨q, hq⟩ => ⟨q, hq.symm⟩)
    (d := inr a b ∘ c₂) ((isClosedEmbedding_inr ha hb).isEmbedding.comp hc₂) ?_ fun p => ?_
  · rw [range_comp, ← preimage_inr_thickening ha.injective hb.injective hc₁ h₁ h₂,
      image_preimage_eq_range_inter]
  · constructor
    · rintro ⟨x, hx⟩
      obtain ⟨y, -, hy⟩ := (inl_eq_inr_iff ha.injective hb.injective).1 hx
      rw [← h₂] at hy
      exact congrArg Prod.fst (hc₂.injective hy)
    · rintro hp
      refine ⟨a p.2, ?_⟩
      rw [comp_apply, show p = (0, p.2) from Prod.ext hp rfl, h₂]
      exact inl_seam _

/-- The thickened second piece deforms onto the second piece, keeping it fixed. -/
theorem exists_deformation_inr (ha : IsClosedEmbedding a) (hb : IsClosedEmbedding b)
    (hc₁ : IsEmbedding c₁) (hc₂ : Injective c₂) (h₁ : ∀ y, c₁ (0, y) = a y)
    (h₂ : ∀ y, c₂ (0, y) = b y) :
    ∃ H : C(↥(range (inr a b) ∪ range (bicollar a b c₁ c₂)) × I,
        ↥(range (inr a b) ∪ range (bicollar a b c₁ c₂))),
      (∀ x, H (x, 0) = x) ∧ (∀ x, (H (x, 1)).1 ∈ range (inr a b)) ∧
        ∀ x t, x.1 ∈ range (inr a b) → H (x, t) = x := by
  refine exists_deformation_of_collar (isClosedEmbedding_inr ha hb).isClosed_range
    (isClosedEmbedding_inl ha hb).isClosed_range
    (fun x _ => (exists_inl_or_inr x).symm.imp (fun ⟨q, hq⟩ => ⟨q, hq.symm⟩)
      fun ⟨p, hp⟩ => ⟨p, hp.symm⟩)
    (d := inl a b ∘ c₁) ((isClosedEmbedding_inl ha hb).isEmbedding.comp hc₁) ?_ fun p => ?_
  · rw [range_comp, ← preimage_inl_thickening ha.injective hb.injective hc₂ h₁ h₂,
      image_preimage_eq_range_inter]
  · constructor
    · rintro ⟨z, hz⟩
      obtain ⟨y, hy, -⟩ := (inl_eq_inr_iff ha.injective hb.injective).1 hz.symm
      rw [← h₁] at hy
      exact congrArg Prod.fst (hc₁.injective hy)
    · rintro hp
      refine ⟨b p.2, ?_⟩
      rw [comp_apply, show p = (0, p.2) from Prod.ext hp rfl, h₁]
      exact (inl_seam _).symm

end GluedSpace
