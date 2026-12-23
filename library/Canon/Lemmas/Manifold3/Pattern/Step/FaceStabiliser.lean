/-
The stabilisers of new faces are finitely generated.
-/
import Canon.Lemmas.Hyperbolic.CommutativeDiscrete
import Canon.Lemmas.Manifold3.Pattern.RealisationGroup

/-!
# Stabilisers of new faces

The stabiliser of a new face is commutative and lies in the stabiliser of a vertex, so a
realisation of the child there shows it as a torsion-free commutative discrete group of
Möbius transformations.  Such a group is finitely generated.

## Main results

* `Manifold3.Pattern.TreeOfPieces.fg_stabilizer_newFace`: finite generation.
-/

open Hyperbolic Hyperbolic.Jorgensen MulAction
open scoped MatrixGroups

noncomputable section

namespace Manifold3.Pattern.TreeOfPieces

variable {G F V K N : Type} [Group G] [MulAction G F] {D : SimpleGraph F}
  {σ : F → F → F → SignType} [MulAction G V] [MulAction G K] [MulAction G N]

/-- **The stabiliser of a new face is finitely generated** once the children are realised. -/
theorem fg_stabilizer_newFace (𝒯 : TreeOfPieces G D σ V K N) (n : N)
    (R : Realisation (stabilizer G (𝒯.edge n).1) (𝒯.childGraph (𝒯.edge n).1)
      (𝒯.childSign (𝒯.edge n).1)) : (stabilizer G n).FG := by
  have hle : stabilizer G n ≤ stabilizer G (𝒯.edge n).1 := fun g hg => by
    have h := 𝒯.edge_smul g n
    rw [mem_stabilizer_iff.1 hg] at h
    exact mem_stabilizer_iff.2 (congrArg Prod.fst h).symm
  let S := (stabilizer G n).subgroupOf (stabilizer G (𝒯.edge n).1)
  let Γ := S.map R.φ
  have : DiscreteTopology (Γ.comap moebius) :=
    R.discreteTopology_comap (((Subgroup.map_le_range R.φ S)).trans le_sup_left)
  have hcomm : ∀ A ∈ Γ.comap moebius, ∀ B ∈ Γ.comap moebius, Commute A B := by
    intro A hA B hB
    obtain ⟨g, hg, hgA⟩ := hA
    obtain ⟨g', hg', hgB⟩ := hB
    have hAB : moebius (A * B) = moebius (B * A) := by
      rw [map_mul, map_mul, ← hgA, ← hgB, ← map_mul, ← map_mul]
      exact congrArg R.φ (Subtype.ext (𝒯.stabiliser_comm n g g' hg hg'))
    have h1 : moebius (A * B * (B * A)⁻¹) = 1 := by rw [map_mul, hAB, map_inv, mul_inv_cancel]
    rcases (moebius_eq_one_iff _).1 h1 with h | h
    · exact mul_inv_eq_one.1 h
    · have hanti : A * B = -(B * A) := by
        rw [mul_inv_eq_iff_eq_mul.1 h, neg_one_mul]
      have htr : A 0 0 + A 1 1 = 0 := by
        have e : (A * B * A⁻¹ * B⁻¹ : SL(2, ℂ)) = -1 := by rw [← h]; group
        have e' : B * A * B⁻¹ = -A := by
          rw [mul_inv_eq_iff_eq_mul, neg_mul, hanti, neg_neg]
        have h0 := trace_conj B A
        rw [e', Matrix.SpecialLinearGroup.coe_neg, Matrix.trace_neg, Matrix.trace_fin_two] at h0
        linear_combination (-1 / 2 : ℂ) * h0
      have hsq : A * A = -1 := by
        have hdet := det_eq A
        refine ext_two ?_ ?_ ?_ ?_ <;> simp only [mul_apply_two] <;>
          simp
        · linear_combination A 0 0 * htr - hdet
        · linear_combination A 0 1 * htr
        · linear_combination A 1 0 * htr
        · linear_combination A 1 1 * htr - hdet
      have hg2 : g ^ 2 = 1 := by
        refine R.injective ?_
        rw [map_pow, hgA, ← map_pow, sq, hsq, (moebius_eq_one_iff _).2 (Or.inr rfl), map_one]
      have hA1 : moebius A = 1 := by
        have : (g : G) = 1 := 𝒯.torsionFree g 2 two_ne_zero (by simpa using congrArg Subtype.val hg2)
        rw [← hgA, show g = 1 from Subtype.ext this, map_one]
      rcases (moebius_eq_one_iff A).1 hA1 with rfl | rfl
      · exact Commute.one_left B
      · exact (Commute.one_left B).neg_left
  have hΓ : Γ.FG := by
    have hfg := fg_of_commute hcomm
    have e : (Γ.comap moebius).map moebius = Γ :=
      Subgroup.map_comap_eq_self ((Subgroup.map_le_range R.φ S).trans R.orientation)
    have : Group.FG (Γ.comap moebius) := (Group.fg_iff_subgroup_fg _).2 hfg
    exact e ▸ (Group.fg_iff_subgroup_fg _).1
      (Group.fg_of_surjective (moebius.subgroupMap_surjective (Γ.comap moebius)))
  have : Group.FG Γ := (Group.fg_iff_subgroup_fg _).2 hΓ
  exact (Group.fg_iff_subgroup_fg _).1 (Group.fg_of_surjective
    (f := ((S.equivMapOfInjective R.φ R.injective).symm.trans
      (Subgroup.subgroupOfEquivOfLe hle)).toMonoidHom) (MulEquiv.surjective _))

end Manifold3.Pattern.TreeOfPieces

end
