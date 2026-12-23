import Canon.Other.Proofs.Lemmas.Algebra.EmbeddingDimension
import Canon.Other.Proofs.Lemmas.CharacterVariety.Tangent.PointDerivation

/-!
# Tangent vectors of the character variety

A tangent vector at a character `χ` is a function `d` on the group with `d 1 = 0` satisfying the
trace identity `χ(g) χ(h) = χ(gh) + χ(gh⁻¹)` differentiated at `χ`. When the character ring is
reduced each of them is a point derivation of the coordinate ring, so they form a space of
dimension at most the embedding dimension of the local ring at `χ`.

## Main results

* `tangentVectors`: the space of tangent vectors at a function on the group.
* `finrank_tangentVectors_le`: its dimension is at most the embedding dimension at the point.
-/

noncomputable section

open Matrix
open scoped MatrixGroups

namespace Canon.CharacterVariety.Tangent

universe u

variable {G : Type u} [Group G]

/-- The functions on the group that satisfy the trace identity differentiated at `t`. -/
def tangentVectors (t : G → ℂ) : Submodule ℂ (G → ℂ) where
  carrier := {d | d 1 = 0 ∧ ∀ g h, t g * d h + d g * t h = d (g * h) + d (g * h⁻¹)}
  zero_mem' := ⟨rfl, fun _ _ => by simp⟩
  add_mem' := fun {d e} hd he => ⟨by simp [hd.1, he.1], fun g h => by
    simp only [Pi.add_apply]; linear_combination hd.2 g h + he.2 g h⟩
  smul_mem' := fun c d hd => ⟨by simp [hd.1], fun g h => by
    simp only [Pi.smul_apply, smul_eq_mul]; linear_combination c * hd.2 g h⟩

/-- Tangent vectors are carried along a map of groups. -/
theorem comp_mem_tangentVectors {H : Type*} [Group H] (f : H →* G) {t d : G → ℂ}
    (hd : d ∈ tangentVectors t) : d ∘ f ∈ tangentVectors (t ∘ f) :=
  ⟨by simp [hd.1], fun g h => by simpa using hd.2 (f g) (f h)⟩

/-- A tangent vector at a character is a point derivation of the coordinate ring. -/
theorem exists_mem_pointDerivations_of_mem_tangentVectors [Group.FG G] [IsReduced (characterRing G)]
    (χ : characterVariety G) {d : G → ℂ} (hd : d ∈ tangentVectors χ.1) :
    ∃ D ∈ pointDerivations χ, ∀ g, D (regularTraceFunction G g) = d g := by
  obtain ⟨ρ, hρ⟩ := χ.2
  let v : G → DualNumber ℂ := fun g => TrivSqZeroExt.inl (χ.1 g) + TrivSqZeroExt.inr (d g)
  have h1 : χ.1 1 = 2 := by
    rw [← hρ, character, map_one, Matrix.SpecialLinearGroup.coe_one, Matrix.trace_one]
    simp
  have h2 : ∀ g h, χ.1 g * χ.1 h = χ.1 (g * h) + χ.1 (g * h⁻¹) := fun g h => by
    simp only [← hρ, character, map_mul, Matrix.SpecialLinearGroup.coe_mul,
      Matrix.SpecialLinearGroup.coe_inv, map_inv, Matrix.trace_fin_two, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.adjugate_fin_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    ring
  let ψ₀ : GroupSkeinAlgebra ℂ G →ₐ[ℂ] DualNumber ℂ :=
    Ideal.Quotient.liftₐ _ (MvPolynomial.aeval v) fun a ha => by
      refine (Ideal.span_le (I := RingHom.ker (MvPolynomial.aeval (R := ℂ) v))).2 ?_ ha
      rintro _ (rfl | ⟨⟨g, h⟩, rfl⟩)
      · rw [SetLike.mem_coe, RingHom.mem_ker, map_sub, MvPolynomial.aeval_X, map_ofNat, sub_eq_zero]
        refine (?_ : v 1 = TrivSqZeroExt.inl 2).trans (map_ofNat (TrivSqZeroExt.inlHom ℂ ℂ) 2)
        ext <;> simp [v, h1, hd.1]
      · have := hd.2 g h
        ext <;> simp [v, h2, MulOpposite.smul_eq_mul_unop]
        linear_combination this
  obtain ⟨e, he⟩ := exists_equiv_coordinateRing (G := G)
  let ψ := ψ₀.comp ((GroupSkein.equivCharacterRing G).trans e).symm.toAlgHom
  have hgen : ∀ g, ψ (regularTraceFunction G g) = v g := fun g => by
    have : ((GroupSkein.equivCharacterRing G).trans e).symm (regularTraceFunction G g) =
        GroupSkeinAlgebra.gen ℂ g := by
      rw [AlgEquiv.symm_apply_eq, AlgEquiv.trans_apply, GroupSkein.equivCharacterRing_gen]
      exact Subtype.ext (he g).symm
    show ψ₀ _ = _
    erw [this]
    exact MvPolynomial.aeval_X v g
  have hfst : ∀ f, (ψ f).fst = f.1 χ := by
    refine DFunLike.congr_fun (f := (TrivSqZeroExt.fstHom ℂ ℂ ℂ).comp ψ)
      (g := (Pi.evalAlgHom ℂ (fun _ => ℂ) χ).comp (coordinateRing G).val) ?_
    refine AlgHom.ext_of_adjoin_eq_top adjoin_regularTraceFunction ?_
    rintro _ ⟨g, rfl⟩
    show (ψ (regularTraceFunction G g)).fst = traceFunction G g χ
    simp [hgen, v, traceFunction]
  refine ⟨(TrivSqZeroExt.sndHom ℂ ℂ).comp ψ.toLinearMap, fun f h => ?_, fun g => ?_⟩
  · show (ψ (f * h)).snd = _
    rw [map_mul, DualNumber.snd_mul, hfst, hfst]
    show _ = f.1 χ * (ψ h).snd + h.1 χ * (ψ f).snd
    ring
  · show (ψ (regularTraceFunction G g)).snd = d g
    simp [hgen, v]

/-- The tangent vectors at a character span at most the embedding dimension of its local ring. -/
theorem finrank_tangentVectors_le [Group.FG G] [IsReduced (characterRing G)]
    [IsNoetherianRing (coordinateRing G)] (χ : characterVariety G)
    (m : Ideal (coordinateRing G)) [m.IsPrime] (hm : ∀ f, f ∈ m ↔ f.1 χ = 0) :
    Module.Finite ℂ (tangentVectors χ.1) ∧ Module.finrank ℂ (tangentVectors χ.1) ≤
      Submodule.spanFinrank (IsLocalRing.maximalIdeal (Localization.AtPrime m)) :=
  finrank_le_spanFinrank_maximalIdeal
    ((Pi.evalAlgHom ℂ (fun _ => ℂ) χ).comp (coordinateRing G).val) m
    (Ideal.ext fun f => hm f) (regularTraceFunction G) _
    fun _ hd => exists_mem_pointDerivations_of_mem_tangentVectors χ hd

end Canon.CharacterVariety.Tangent

end
