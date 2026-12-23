/-
The join structure around a full subcomplex as a collar.
-/
import Canon.Lemmas.Supplements.RegularNeighbourhood.Collar
import Canon.Lemmas.Supplements.RegularNeighbourhood.Proofs.Join
import Mathlib.Analysis.SpecialFunctions.Sigmoid

/-!
# The join structure as a collar

In a space with barycentric weights the join lines around a finite full subcomplex form a collar
around it, over the points of height one half.

## Main result

* `Supplements.RegularNeighbourhood.exists_isCollarAround_height`
-/

open Manifold3 Set Topology

noncomputable section

namespace Supplements.RegularNeighbourhood

/-- The line, mapped onto the open unit interval with the order reversed. -/
theorem exists_antitone_homeomorph :
    ∃ σ : ℝ ≃ₜ Ioo (0 : ℝ) 1, StrictAnti σ ∧ (σ 0 : ℝ) = 1 / 2 := by
  have hmem : ∀ x : ℝ, x.sigmoid ∈ Ioo (0 : ℝ) 1 := fun x => ⟨x.sigmoid_pos, x.sigmoid_lt_one⟩
  let e : ℝ ≃o Ioo (0 : ℝ) 1 := StrictMono.orderIsoOfSurjective (codRestrict _ _ hmem)
    (Real.sigmoid_strictMono.codRestrict hmem) fun r =>
      (Real.range_sigmoid.ge r.2).imp fun _ => Subtype.ext
  exact ⟨(Homeomorph.neg ℝ).trans e.toHomeomorph, fun x y h => e.strictMono (neg_lt_neg h),
    show (-0 : ℝ).sigmoid = 1 / 2 by simp⟩

variable {M : Type*} [TopologicalSpace M] {V : Type*} (W : Weights M V) (A : Finset V)

/-- **The join structure is a collar.**  The join lines around the simplices spanned by finitely
many vertices form a collar, over the points of height one half, and the points of height at least
one half are those up to height zero in the collar. -/
theorem exists_isCollarAround_height : ∃ G : {p // height W A p = 1 / 2} × ℝ → M,
    IsCollarAround {p | height W A p = 1} G ∧
      {p | 1 / 2 ≤ height W A p} = {p | height W A p = 1} ∪ G '' {z | z.2 ≤ 0} := by
  obtain ⟨J, hJ, hJr, hJh, -⟩ := exists_join (W := W) (A := A)
  obtain ⟨σ, hσ, hσ0⟩ := exists_antitone_homeomorph
  set G : {p // height W A p = 1 / 2} × ℝ → M := fun z => J (z.1, σ z.2)
  have hGh : ∀ z, height W A (G z) = σ z.2 := fun z => hJh _
  -- the points of the collar at given places of the line
  have hG : ∀ (P : ℝ → Prop) (p : M), p ∈ G '' {z | P z.2} ↔ ∃ x, height W A p = σ x ∧ P x := by
    refine fun P p => ⟨?_, fun ⟨x, hx, hP⟩ => ?_⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z.2, hGh z, hz⟩
    · obtain ⟨⟨s, r⟩, rfl⟩ := hJr.ge (show height W A p ∈ Ioo (0 : ℝ) 1 from hx ▸ (σ x).2)
      have hr : r = σ x := Subtype.ext ((hJh _).symm.trans hx)
      exact ⟨(s, x), hP, by rw [hr]⟩
  have hle : ∀ b : ℝ, {p | height W A p = 1} ∪ G '' {z | z.2 ≤ b} =
      {p | (σ b : ℝ) ≤ height W A p} := fun b => by
    ext p
    rw [mem_union, hG (· ≤ b)]
    refine ⟨?_, fun hp => height_le_one.eq_or_lt.imp id fun h1 => ?_⟩
    · rintro (hp | ⟨x, hx, hxb⟩)
      · exact (σ b).2.2.le.trans_eq hp.symm
      · exact (Subtype.coe_le_coe.2 (hσ.antitone hxb)).trans_eq hx.symm
    · refine ⟨σ.symm ⟨_, (σ b).2.1.trans_le hp, h1⟩, by simp, hσ.le_iff_ge.1 ?_⟩
      rw [σ.apply_symm_apply]
      exact hp
  have hlt : ∀ b : ℝ, {p | height W A p = 1} ∪ G '' {z | z.2 < b} =
      {p | (σ b : ℝ) < height W A p} := fun b => by
    ext p
    rw [mem_union, hG (· < b)]
    refine ⟨?_, fun hp => height_le_one.eq_or_lt.imp id fun h1 => ?_⟩
    · rintro (hp | ⟨x, hx, hxb⟩)
      · exact (σ b).2.2.trans_eq hp.symm
      · exact (Subtype.coe_lt_coe.2 (hσ hxb)).trans_eq hx.symm
    · refine ⟨σ.symm ⟨_, (σ b).2.1.trans hp, h1⟩, by simp, hσ.lt_iff_gt.1 ?_⟩
      rw [σ.apply_symm_apply]
      exact hp
  refine ⟨G, ⟨hJ.comp ((Homeomorph.refl _).prodCongr σ).isOpenEmbedding, fun z hz => ?_,
    fun b => ?_, fun b => ?_⟩, by rw [hle, hσ0]⟩
  · exact (σ z.2).2.2.ne ((hGh z).symm.trans hz)
  · rw [hle]
    exact isCompact_le_height (σ b).2.1
  · rw [hlt]
    exact isOpen_lt continuous_const continuous_height

end Supplements.RegularNeighbourhood
