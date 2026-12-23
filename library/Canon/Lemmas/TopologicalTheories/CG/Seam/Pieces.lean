/-
The open pieces of a glued manifold.
-/
import Canon.Lemmas.TopologicalTheories.CG.Seam.Gluing

/-!
# The open pieces

The two open pieces of a glued manifold are the images of the complements of the boundaries, and
when the second piece consists of copies they are disjoint open copies, one for each index.

## Main results

* `FarTopology.CG.compl_seamB`, `FarTopology.CG.compl_seamA`.
* `FarTopology.CG.compl_seamA_copies`: the disjoint open copies.
-/

open Set Function Topology

noncomputable section

namespace FarTopology.CG

variable {M V W X : Type} [TopologicalSpace M] [TopologicalSpace V] [TopologicalSpace W]
  [TopologicalSpace X] {iV : C(M, V)} {iW : C(M, W)}

/-- Off the second piece is the first piece without its boundary. -/
theorem compl_seamB (S : Rho.Glued iV iW X) : S.seam.Bᶜ = S.eA '' (range iV)ᶜ := by
  rw [compl_eq_univ_sdiff (range iV), image_sdiff S.isEmbedding_eA.injective, image_univ,
    S.range_eA, ← range_comp, ← ContinuousMap.coe_comp, S.eA_comp, ← S.seam.inter_eq]
  ext x
  have hu := S.seam.union.symm.subset (mem_univ x)
  simp only [mem_union] at hu
  simp only [mem_sdiff, mem_inter_iff, mem_compl_iff]
  tauto

/-- Off the first piece is the second piece without its boundary. -/
theorem compl_seamA (S : Rho.Glued iV iW X) : S.seam.Aᶜ = S.eB '' (range iW)ᶜ := by
  rw [compl_eq_univ_sdiff (range iW), image_sdiff S.isEmbedding_eB.injective, image_univ,
    S.range_eB, ← range_comp, ← ContinuousMap.coe_comp, S.eB_comp, ← S.seam.inter_eq]
  ext x
  have hu := S.seam.union.symm.subset (mem_univ x)
  simp only [mem_union] at hu
  simp only [mem_sdiff, mem_inter_iff, mem_compl_iff]
  tauto

variable {r : ℕ} {N P : Type} [TopologicalSpace N] [TopologicalSpace P] {g : C(Fin r × N, V)}
  {i : C(N, P)}

/-- **Off the first piece are the disjoint open copies without their boundaries.** -/
theorem compl_seamA_copies (S : Rho.Glued g ((ContinuousMap.id (Fin r)).prodMap i) X) :
    S.seam.Aᶜ = ⋃ j, S.eB.comp (copyIncl r P j) '' (range i)ᶜ ∧
      (∀ j, IsOpen (S.eB.comp (copyIncl r P j) '' (range i)ᶜ)) ∧
      Pairwise (onFun Disjoint fun j => S.eB.comp (copyIncl r P j) '' (range i)ᶜ) := by
  have he : S.seam.Aᶜ = ⋃ j, S.eB.comp (copyIncl r P j) '' (range i)ᶜ := by
    rw [compl_seamA, show (range ((ContinuousMap.id (Fin r)).prodMap i))ᶜ =
      ⋃ j, copyIncl r P j '' (range i)ᶜ from ?_, image_iUnion]
    · simp only [← image_comp, ← ContinuousMap.coe_comp]
    · ext ⟨j, p⟩
      simp [copyIncl, Prod.map]
  have hd : Pairwise (onFun Disjoint fun j => S.eB.comp (copyIncl r P j) '' (range i)ᶜ) :=
    fun j k hjk => disjoint_left.2 <| by
      rintro _ ⟨p, -, rfl⟩ ⟨p', -, h⟩
      exact hjk (congrArg Prod.fst (S.isEmbedding_eB.injective h)).symm
  refine ⟨he, fun j => ?_, hd⟩
  have hr : S.eB.comp (copyIncl r P j) '' (range i)ᶜ =
      S.seam.Aᶜ ∩ S.eB.comp (copyIncl r P j) '' univ := by
    rw [compl_seamA, ContinuousMap.coe_comp, image_comp, image_comp,
      ← image_inter S.isEmbedding_eB.injective]
    refine congrArg (S.eB '' ·) (ext fun ⟨k, p⟩ => ?_)
    simp [copyIncl, Prod.map]
  obtain ⟨O, hO, hOe⟩ := S.isEmbedding_eB.isInducing.isOpen_iff.1
    ((isOpenEmbedding_copyIncl (r := r) (Z := P) j).isOpen_range)
  rw [hr, image_univ, ContinuousMap.coe_comp, range_comp, ← hOe, image_preimage_eq_inter_range,
    S.range_eB]
  rw [show S.seam.Aᶜ ∩ (O ∩ S.seam.B) = S.seam.Aᶜ ∩ O from ?_]
  · exact S.seam.isClosed_A.isOpen_compl.inter hO
  · ext x
    exact ⟨fun h => ⟨h.1, h.2.1⟩,
      fun h => ⟨h.1, h.2, (S.seam.union.symm.subset (mem_univ x)).resolve_left h.1⟩⟩

end FarTopology.CG
