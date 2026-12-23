/-
The part of a product in one piece of a list over a small model, carried by a linear map.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.Bundle.ComponentPart
import Canon.Lemmas.LowDimensionalTopology.Tower.Bundle.InversePieces
import Canon.Lemmas.LowDimensionalTopology.Tower.Bundle.ProductModel
import Canon.Lemmas.LowDimensionalTopology.Tower.ConeMap

/-!
# A piece of a list over a small model

The simplices over a saturated set of labels are replaced by those over a small model of the part
of the base over it.  Followed by a linear map that is injective on the piece, the map back has
boundedly many pieces and a piecewise affine inverse, and labels at the two ends span faces of
triangles.

## Main results

* `LowDimensionalTopology.Tower.Bundle.exists_partModel`.

This file contains auxiliary lemmas only.
-/

open Set Function Manifold3 AbstractSimplicialComplex
open NormalSurfaces.Haken (memberFace)

noncomputable section

namespace LowDimensionalTopology.Tower.Bundle

/-- A linear map injective on the space of a list has a piecewise affine inverse on it. -/
theorem exists_inverse_linear {d : ℕ × List (List ℕ)} {ι : Type*} [Fintype ι]
    {A : (Fin (d.1 + 1) → ℝ) →ₗ[ℝ] ι → ℝ} (hA : InjOn A (tetrahedraSpace d)) :
    ∃ (K : ℕ) (B : (ι → ℝ) → Fin (d.1 + 1) → ℝ), LeftInvOn B A (tetrahedraSpace d) ∧
      ContinuousOn B (A '' tetrahedraSpace d) ∧ HasPiecesOn K B (A '' tetrahedraSpace d) := by
  classical
  have hsp : trianglesSpace (↑(d.2.toFinset.image (memberFace d)) :
      Set (Finset (Fin (d.1 + 1)))) = tetrahedraSpace d := by
    ext x
    simp [trianglesSpace, mem_tetrahedraSpace_iff]
  obtain ⟨B, hB, -, hBc, -, hBK⟩ := exists_inverse_pieces
    (d.2.toFinset.image (memberFace d)) A (fun _ => A.toAffineMap)
    (fun _ _ _ _ => rfl) (hsp.symm ▸ hA)
  rw [hsp] at hB hBc hBK
  exact ⟨_, B, hB, hBc, hBK⟩

/-- **The piece over a small model.** -/
theorem exists_partModel {Φ : Type} {B : FlagSurface Φ} {d : ℕ × List (List ℕ)}
    (hd : IsTetrahedronList d) {L : ProductLabels B (d.1 + 1)} (hL : L.IsSeparatedPart d.2)
    {U : Set ℕ} (hU : IsSaturated d.2 U) [Fintype {φ // L.IsOver U φ}]
    [Fintype (hL.toIsPartOf.partSurface hU).CellPoint]
    [DecidableEq (hL.toIsPartOf.partSurface hU).CellPoint] {s K : ℕ}
    (M : BaseModel (hL.toIsPartOf.partLabels hU)
      ((hL.toIsPartOf.partLabels hU).IsSpecialCell (membersIn d.2 U)) s K)
    (hM : M.HasLoneVertices) {ι : Type*} [Fintype ι]
    {A : (Fin (d.1 + 1) → ℝ) →ₗ[ℝ] ι → ℝ}
    (hA : InjOn A (tetrahedraSpace (d.1, membersIn d.2 U))) :
    ∃ (d₂ : ℕ × List (List ℕ)) (g : (Fin (d₂.1 + 1) → ℝ) → ι → ℝ)
      (g' : (ι → ℝ) → Fin (d₂.1 + 1) → ℝ),
      IsTetrahedronList d₂ ∧
      d₂.2.length ≤ {m | m ∈ d.2 ∧ ∃ j ∈ m, ∀ i ∈ L.range, (i : ℕ) ≠ j}.ncard + 6 * s ∧
      d₂.1 ≤ 4 * d₂.2.length ∧
      ContinuousOn g (tetrahedraSpace d₂) ∧
      HasPiecesOn ((Fintype.card {φ // L.IsOver U φ} * s + 1) * (729 * K + 1)) g
        (tetrahedraSpace d₂) ∧
      Port.IsPiecewiseAffineOn g' (g '' tetrahedraSpace d₂) ∧
      LeftInvOn g' g (tetrahedraSpace d₂) ∧
      g '' tetrahedraSpace d₂ = A '' tetrahedraSpace (d.1, membersIn d.2 U) ∧
      ∀ P : Fin (d.1 + 1) → Prop, (∀ φ k l, L.IsOver U φ → (P (L.lab φ k l) ↔ l ≠ none)) →
        (∀ m ∈ membersIn d.2 U, ∃ i : Fin (d.1 + 1), (i : ℕ) ∈ m ∧ ¬ P i) →
        ∃ G : Finset (Finset (Fin (d₂.1 + 1))),
          (∀ f ∈ G, f.card ≤ 3 ∧ ∃ m ∈ d₂.2, ∀ v ∈ f, (v : ℕ) ∈ m) ∧
          g '' (⋃ f ∈ G, closedFace f) =
            A '' {x ∈ tetrahedraSpace (d.1, membersIn d.2 U) | ∀ i, x i ≠ 0 → P i} := by
  classical
  let dU : ℕ × List (List ℕ) := (d.1, membersIn d.2 U)
  have hdU : IsTetrahedronList dU := fun m hm => hd m (mem_membersIn.1 hm).1
  have hLU : (hL.toIsPartOf.partLabels hU).IsSeparatedPart dU.2 := hL.partLabels hU
  obtain ⟨d₂, h, g, -, hd₂, hlen, hlab, hbij, hinv, hhc, hgc, hhK, hgK, -, hmark⟩ :=
    exists_productModel hdU hLU M hM
  obtain ⟨KA, A', hA', hA'c, hA'K⟩ := exists_inverse_linear (d := dU) hA
  have hgmaps : MapsTo g (tetrahedraSpace d₂) (tetrahedraSpace dU) := fun u hu => by
    obtain ⟨x, hx, rfl⟩ := hbij.surjOn hu
    rwa [hinv.1 hx]
  have hgim : g '' tetrahedraSpace d₂ = tetrahedraSpace dU :=
    Subset.antisymm hgmaps.image_subset fun x hx => ⟨h x, hbij.mapsTo hx, hinv.1 hx⟩
  have himage : A ∘ g '' tetrahedraSpace d₂ = A '' tetrahedraSpace dU := by
    rw [image_comp, hgim]
  have hA'maps : MapsTo A' (A '' tetrahedraSpace dU) (tetrahedraSpace dU) := by
    rintro _ ⟨x, hx, rfl⟩
    rwa [hA' hx]
  refine ⟨d₂, A ∘ g, h ∘ A', hd₂, hlen.trans (Nat.add_le_add_right ?_ _), hlab,
    A.continuous_of_finiteDimensional.comp_continuousOn hgc,
    ((hasPiecesOn_affine A.toAffineMap univ).comp hgK (mapsTo_univ _ _)).mono (one_mul _).le,
    himage ▸ (hhK.comp hA'K hA'maps).isPiecewiseAffineOn (hhc.comp hA'c hA'maps),
    fun u hu => by rw [comp_apply, comp_apply, hA' (hgmaps hu), hinv.2 hu], himage,
    fun P hP hthree => ?_⟩
  · refine ncard_le_ncard (fun m hm => ⟨(mem_membersIn.1 hm.1).1,
      (hL.toIsPartOf.outside_part_iff hU hm.1).1 hm.2⟩) ?_
    exact d.2.finite_toSet.subset fun m hm => hm.1
  let B' := hL.toIsPartOf.partSurface hU
  obtain ⟨F, hF, himg⟩ := hmark P true univ
    (fun φ k l => (hP φ.1 k l φ.2).trans ⟨fun g => ⟨fun _ => g, mem_univ _⟩, fun g => g.1 rfl⟩)
    ⟨M.tri, by
      rw [show B'.markedPoints univ = trianglesSpace (range B'.flagCells) by
        simp [FlagSurface.markedPoints]]
      exact M.bijOn.image_eq⟩
  refine ⟨F, fun f hf => ⟨(hF f hf).2 rfl fun m hm => ?_, (hF f hf).1⟩, ?_⟩
  · obtain ⟨i, him, hiP⟩ := hthree m hm
    obtain ⟨hlen, hnd, -⟩ := hdU m hm
    have hlt : {j : Fin (d.1 + 1) | (j : ℕ) ∈ m ∧ P j}.ncard <
        {j : Fin (d.1 + 1) | (j : ℕ) ∈ m}.ncard :=
      ncard_lt_ncard ⟨fun j hj => hj.1, fun hsub => hiP (hsub him).2⟩ (Set.toFinite _)
    have hle : {j : Fin (d.1 + 1) | (j : ℕ) ∈ m}.ncard ≤ 4 := by
      rw [← hlen, ← List.toFinset_card_of_nodup hnd, ← ncard_coe_finset]
      exact ncard_le_ncard_of_injOn (↑·) (fun j hj => List.mem_toFinset.2 hj)
        Fin.val_injective.injOn
    exact Nat.le_of_lt_succ (hlt.trans_le hle)
  · rw [← himg, image_comp, ← image_comp g h]
    exact congrArg (A '' ·) ((EqOn.image_eq fun x hx => hinv.1 hx.1).trans (image_id _))

end LowDimensionalTopology.Tower.Bundle
