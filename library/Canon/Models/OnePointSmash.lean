import Mathlib.Topology.Compactification.OnePoint.Basic

/-!
# Maps out of a product of two one-point compactifications

A continuous map `f : P × Q → R` for which every closed compact set pulls back into a box with
closed compact sides extends continuously to `OnePoint P × OnePoint Q`. The extension sends a pair
to infinity as soon as one of its entries is infinite.
-/

open Filter Topology Set OnePoint

namespace OnePointSmash

variable {P : Type*} {Q : Type*} {R : Type*}
variable [TopologicalSpace P]
  [TopologicalSpace Q]
  [TopologicalSpace R]

/-- The extension of `f` that agrees with `f` on pairs of finite points and is infinite
elsewhere. -/
def smashExt
    (f : P × Q → R) :
    OnePoint P × OnePoint Q → OnePoint R
  | (OnePoint.some p, OnePoint.some q) => (f (p, q) : OnePoint R)
  | _ => ∞

/-- The extension `smashExt f` is continuous when `f` is continuous and closed compact sets pull
back into closed compact boxes. -/
theorem continuous_smashExt
    {f : P × Q → R}
    (cont : Continuous f)
    (proper : ∀ L : Set R, IsClosed L → IsCompact L →
      ∃ S : Set P, ∃ T : Set Q, IsClosed S ∧ IsCompact S ∧ IsClosed T ∧ IsCompact T ∧
        f ⁻¹' L ⊆ S ×ˢ T) :
    Continuous (smashExt f) := by
  -- A pair is either finite, or it has an infinite entry and is sent to infinity.
  have dichotomy : ∀ z : OnePoint P × OnePoint Q,
      (∃ (p : P) (q : Q), z = ((p : OnePoint P), (q : OnePoint Q))) ∨
        (smashExt f z = ∞ ∧ (z.1 = ∞ ∨ z.2 = ∞)) := by
    rintro ⟨a, b⟩
    cases a using OnePoint.rec
    · cases b using OnePoint.rec <;> refine Or.inr ⟨?_, Or.inl rfl⟩ <;>
        first | rfl | simp [smashExt]
    · next p =>
      cases b using OnePoint.rec
      · refine Or.inr ⟨?_, Or.inr rfl⟩
        first | rfl | simp [smashExt]
      · next q => exact Or.inl ⟨p, q, rfl⟩
  refine continuous_def.mpr fun U hU => ?_
  -- The finite part of the preimage is open.
  obtain ⟨W, openW, memW, subW⟩ : ∃ W : Set (OnePoint P × OnePoint Q), IsOpen W ∧
      (∀ (p : P) (q : Q), (f (p, q) : OnePoint R) ∈ U →
        ((p : OnePoint P), (q : OnePoint Q)) ∈ W) ∧
      W ⊆ smashExt f ⁻¹' U := by
    refine ⟨Prod.map ((↑) : P → OnePoint P) ((↑) : Q → OnePoint Q) ''
        ((fun w : P × Q => (f w : OnePoint R)) ⁻¹' U),
      (isOpenEmbedding_coe.prodMap isOpenEmbedding_coe).isOpenMap _
        (hU.preimage (continuous_coe.comp cont)),
      fun p q h => ⟨(p, q), h, rfl⟩, ?_⟩
    rintro _ ⟨⟨p, q⟩, h, rfl⟩
    exact mem_preimage.mpr (show (f (p, q) : OnePoint R) ∈ U from h)
  by_cases top : (∞ : OnePoint R) ∈ U
  · -- Here the preimage is the finite part together with the complement of a compact box.
    obtain ⟨clK, cpK⟩ := (isOpen_iff_of_mem top).mp hU
    obtain ⟨S, T, clS, cpS, clT, cpT, sub⟩ := proper _ clK cpK
    have whole : smashExt f ⁻¹' U =
        ((((↑) : P → OnePoint P) '' S) ×ˢ (((↑) : Q → OnePoint Q) '' T))ᶜ ∪ W := by
      refine Set.Subset.antisymm (fun z hz => ?_) (union_subset (fun z hz => ?_) subW)
      · rcases dichotomy z with ⟨p, q, rfl⟩ | ⟨-, h | h⟩
        · exact Or.inr (memW p q hz)
        · refine Or.inl ?_
          rintro ⟨⟨p, -, hp⟩, -⟩
          exact OnePoint.coe_ne_infty p (hp.trans h)
        · refine Or.inl ?_
          rintro ⟨-, ⟨q, -, hq⟩⟩
          exact OnePoint.coe_ne_infty q (hq.trans h)
      · rcases dichotomy z with ⟨p, q, rfl⟩ | ⟨h, -⟩
        · by_contra out
          have away : (f (p, q) : OnePoint R) ∉ U := out
          have inside : (p, q) ∈ S ×ˢ T := sub away
          exact hz (mk_mem_prod ⟨p, inside.1, rfl⟩ ⟨q, inside.2, rfl⟩)
        · rw [mem_preimage, h]
          exact top
    rw [whole]
    exact ((isClosed_image_coe.mpr ⟨clS, cpS⟩).prod
      (isClosed_image_coe.mpr ⟨clT, cpT⟩)).isOpen_compl.union openW
  · -- Otherwise only finite pairs occur in the preimage.
    have whole : smashExt f ⁻¹' U = W := by
      refine Set.Subset.antisymm (fun z hz => ?_) subW
      rcases dichotomy z with ⟨p, q, rfl⟩ | ⟨h, -⟩
      · exact memW p q hz
      · rw [mem_preimage, h] at hz
        exact absurd hz top
    rw [whole]
    exact openW

/-- For a continuous map `h` out of a compact space, the product `id × h` induces a continuous map
of one-point compactifications. -/
theorem continuous_map_prodMap
    {C : Type*} {D : Type*}
    [TopologicalSpace C] [TopologicalSpace D] [CompactSpace C]
    {h : C → D}
    (cont : Continuous h) :
    Continuous
      (OnePoint.map (Prod.map (@id P) h)) := by
  have total : Continuous (Prod.map (@id P) h) := continuous_id.prodMap cont
  refine OnePoint.continuous_map total
    ((hasBasis_coclosedCompact.tendsto_iff hasBasis_coclosedCompact).mpr ?_)
  rintro L ⟨clL, cpL⟩
  -- The preimage of `L` lies over the compact projection of `L`, with compact fibre `C`.
  have box : IsCompact ((Prod.fst '' L) ×ˢ (univ : Set C)) :=
    (cpL.image continuous_fst).prod isCompact_univ
  have closedPre : IsClosed (Prod.map (@id P) h ⁻¹' L) := clL.preimage total
  refine ⟨Prod.map (@id P) h ⁻¹' L,
    ⟨closedPre, box.of_isClosed_subset closedPre ?_⟩, fun _ away => away⟩
  intro w hw
  exact ⟨⟨Prod.map (@id P) h w, hw, rfl⟩, mem_univ _⟩

end OnePointSmash
