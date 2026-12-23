/-
One tube around all components of a family of Y-graphs.
-/
import Canon.Lemmas.Clasper.SurgeryTube
import Canon.Lemmas.Manifold3.KKT.Universality.Pieces.Bracket

/-!
# The tube of a family of members

The solid tori of all members of a family with disjoint neighbourhoods agree on the closed unit
discs with one tube of a link.  Each solid torus of this tube lies in the neighbourhood of its
member and preserves orientation.

## Main results

* `Manifold3.exists_memberTube`: the tube.
* `Knot.Tube.exists_single`: one solid torus of a tube, as a tube of a knot.

This file contains lemmas and auxiliary definitions only.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Knot.Tube

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {n : ℕ}
  {L : Knot.Link (𝓡 3) M n}

/-- One solid torus of a tube is a tube of the link of one component. -/
theorem exists_single (T : Tube L) (j : Fin n) :
    ∃ (L' : Knot.Link (𝓡 3) M 1) (T' : Tube L'), (∀ i, T' i = T j) ∧ ∀ i, (L' i : ℝ → M) = L j :=
  ⟨_, Manifold3.SurgeryData.coreTube (fun _ : Fin 1 => T j) (fun _ => T.contMDiff j)
    (fun _ t w => T.periodic j t w) (fun _ p => T.mfderiv_injective' j p)
    (fun i i' _ _ _ _ h => ⟨Subsingleton.elim i i', (T.injective h).2⟩),
    fun _ => rfl, fun _ => funext fun t => T.core j t⟩

end Knot.Tube

namespace Manifold3

open Clasper

variable {M : BordismB.ClosedOrientedManifold 3} {d : ℕ}
  {S : Fin d → Clasper.GraphClasper M.orientation (∅ : Set M.carrier)}
  {κ : ∀ i, Fin (S i).numEdges × Bool → ℝ × ℂ → M.carrier} {U : Fin d → Set M.carrier}

/-- **The tube of all members.** -/
theorem exists_memberTube (hS : ∀ i, (S i).IsSurgeryTube (U i) (κ i))
    (hU : Pairwise fun i j => Disjoint (U i) (U j)) :
    ∃ (n : ℕ) (e : Fin n ≃ memberCores S) (L : Knot.Link (𝓡 3) M.carrier n) (T : Knot.Tube L),
      (∀ j t w, ‖w‖ ≤ 1 → T j (t, w) = memberTubes κ (e j) (t, w)) ∧
      (∀ j p, T j p ∈ U (e j).1) ∧
      ∀ j, (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ)
        Manifold3.stdOrientationRealComplex).Preserves M.orientation (T j) := by
  classical
  choose ends twist χ hχ hN hκ using hS
  set ρ : ℂ → ℂ := discCompress
  have hρ : IsDiscCompression ρ := isDiscCompression_discCompress
  let e : Fin (Fintype.card (memberCores S)) ≃ memberCores S := (Fintype.equivFin _).symm
  let g : Fin (Fintype.card (memberCores S)) → ℝ × ℂ → M.carrier := fun j =>
    placeTube (χ (e j).1) ρ ((ends (e j).1).symm (e j).2)
  have hmem : ∀ j p, g j p ∈ U (e j).1 := fun j p => by
    rw [hN (e j).1]
    exact mem_iUnion.2 ⟨_, mem_image_of_mem _
      (slotRot_stdTube_mem_chartDomain_of_norm_le_two _ p.1 (hρ.2.2.1 p.2))⟩
  have hs : ∀ j, ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ (g j) := fun j => by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact (hχ (e j).1).contMDiff_placeTube hρ _
  have hper : ∀ j t w, g j (t + 2 * Real.pi, w) = g j (t, w) := fun j t w =>
    placeTube_add_two_pi _ ρ _ t w
  have hinj : ∀ j x, Function.Injective (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (g j) x) := by
    intro j x
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact (Manifold3.SurgeryData.bijective_mfderiv_of_preservesAt
      ((hχ (e j).1).preserves_placeTube hρ _ x)).1
  have hmember : ∀ (p q : memberCores S) (t t' : ℝ) (w w' : ℂ),
      placeTube (χ p.1) ρ ((ends p.1).symm p.2) (t, w) ∈ U p.1 → p.1 = q.1 →
      placeTube (χ p.1) ρ ((ends p.1).symm p.2) (t, w) =
        placeTube (χ q.1) ρ ((ends q.1).symm q.2) (t', w') →
      p = q ∧ w = w' ∧ ∃ k : ℤ, t - t' = k * (2 * Real.pi) := by
    rintro ⟨i, a⟩ ⟨i', b⟩ t t' w w' - h hij
    obtain rfl : i = i' := h
    obtain ⟨h1, h2, h3⟩ := (hχ i).eq_of_placeTube_eq hρ hij
    obtain rfl : a = b := (ends i).symm.injective h1
    exact ⟨rfl, h2, h3⟩
  have heq : ∀ i j t t' w w', g i (t, w) = g j (t', w') →
      i = j ∧ w = w' ∧ ∃ k : ℤ, t - t' = k * (2 * Real.pi) := by
    intro i j t t' w w' hij
    have hi : (e i).1 = (e j).1 := by
      by_contra hne
      exact Set.disjoint_left.1 (hU hne) (hmem i (t, w)) (hij ▸ hmem j (t', w'))
    obtain ⟨h1, h2, h3⟩ := hmember (e i) (e j) t t' w w' (hmem i (t, w)) hi hij
    exact ⟨e.injective h1, h2, h3⟩
  refine ⟨_, e, _, SurgeryData.coreTube g hs hper hinj heq, fun j t w hw => ?_, hmem,
    fun j => (hχ (e j).1).preserves_placeTube hρ _⟩
  show placeTube (χ (e j).1) ρ ((ends (e j).1).symm (e j).2) (t, w) = κ (e j).1 (e j).2 (t, w)
  rw [placeTube_of_norm_le_one _ hρ _ t hw, ← hκ (e j).1 _ t w hw, Equiv.apply_symm_apply]

end Manifold3

end
