/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClassicalLanglands.DModule.SimpleSupportedCover
import Canon.Lemmas.ClassicalLanglands.SixOperations.KashiwaraHolonomic
import Canon.Lemmas.SatakeCategory.PushforwardFlag

/-!
# Generation along a flag of immersions

A D-module on `W` generated along `X` by a copy of a module which is generated along `Z` by a copy
of `L` is generated along `Z` by a copy of `L`, in coordinates adapted to the flag: the derivation
along a direction of `Z` is seen on each step as the derivation along that direction.

## Main results

* `ClassicalLanglands.IsGeneratedAlong.of_linearEquiv`
* `ClassicalLanglands.isGeneratedAlong_comp`
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory DerivedGeometry TopologicalSpace

namespace ClassicalLanglands

attribute [local instance] sectionsAlgebra operatorsRing

variable {k : Type u} [Field k] [CharZero k] {Z X W : Over (Spec (CommRingCat.of k))}

/-- Generation along a subscheme only depends on the sections over the chart. -/
theorem IsGeneratedAlong.of_linearEquiv {f : Z ⟶ X}
    {B B' : SheafOfModules.{u} (differentialOperatorSheaf X)}
    {L : SheafOfModules.{u} (differentialOperatorSheaf Z)} {U : X.left.Opens}
    {hU : IsAffineOpen U} {hV : IsAffineOpen (f.left ⁻¹ᵁ U)} {r d : ℕ}
    {c : CoordinateSystem k Γ(X.left, U) (Fin r ⊕ Fin d)}
    (h : IsGeneratedAlong f B L hU hV c)
    (e : sectionsModule X B U ≃ₗ[differentialOperatorsOn X U] sectionsModule X B' U) :
    IsGeneratedAlong f B' L hU hV c := by
  obtain ⟨j, hj, hcoeff, hop, hspan⟩ := h
  refine ⟨e.toAddMonoidHom.comp j, e.injective.comp hj,
    fun a l => ((e.map_smul _ _).symm.trans (congrArg e (hcoeff a l))),
    fun i Q hQ l => ((e.map_smul _ _).symm.trans (congrArg e (hop i Q hQ l))), ?_⟩
  have hr : Set.range (e.toAddMonoidHom.comp j) = e.toLinearMap '' Set.range j :=
    Set.range_comp e j
  rw [hr, ← Submodule.map_span, hspan, Submodule.map_top]
  exact LinearEquiv.range e

/-- An operator acting on functions as a coordinate derivation is that derivation of the frame. -/
theorem eq_op_of_evalOperators {U : X.left.Opens} (hU : IsAffineOpen U) {n : ℕ}
    (c : CoordinateSystem k Γ(X.left, U) (Fin n)) (i : Fin n) {Q : differentialOperatorsOn X U}
    (hQ : ∀ a, (evalOperators X hU.isCompact Q).1 a = c.deriv i a) :
    Q = (differentialFrameOn X hU c).op i :=
  evalOperators_injective X hU (Subtype.ext (LinearMap.ext fun a =>
    (hQ a).trans (differentialFrameOn_op_apply X hU c i a).symm))

variable (f : Z ⟶ X) (g : X ⟶ W) [IsClosedImmersion g.left] [IsImmersion (f ≫ g).left]
  {B : SheafOfModules.{u} (differentialOperatorSheaf W)}
  {M : SheafOfModules.{u} (differentialOperatorSheaf X)}
  {L : SheafOfModules.{u} (differentialOperatorSheaf Z)}

/-- **Generation along a flag composes.** -/
theorem isGeneratedAlong_comp {U : W.left.Opens} (hU : IsAffineOpen U)
    (hA : IsAffineOpen (g.left ⁻¹ᵁ U)) (hV : IsAffineOpen ((f ≫ g).left ⁻¹ᵁ U)) {r d : ℕ}
    (c : CoordinateSystem k Γ(W.left, U) (Fin r ⊕ Fin d)) (J : Set (Fin d))
    (hker : RingHom.ker (preimageSections (f ≫ g) U) = c.subspaceIdeal)
    (hJ : RingHom.ker (preimageSections g U) = Ideal.span ((fun j => c.coord (.inr j)) '' J))
    (hB : ∀ r' d' (c' : CoordinateSystem k Γ(W.left, U) (Fin r' ⊕ Fin d')),
      RingHom.ker (preimageSections g U) = c'.subspaceIdeal → IsGeneratedAlong g B M hU hA c')
    (hM : ∀ r' d' (c' : CoordinateSystem k Γ(X.left, g.left ⁻¹ᵁ U) (Fin r' ⊕ Fin d')),
      RingHom.ker (preimageSections f (g.left ⁻¹ᵁ U)) = c'.subspaceIdeal →
        IsGeneratedAlong f M L hA (U := g.left ⁻¹ᵁ U) hV c') :
    IsGeneratedAlong (f ≫ g) B L hU hV c := by
  classical
  have hπ := surjective_preimageSections g hU fun y _ =>
    (coborder_eq_univ_iff.2 g.left.isClosedEmbedding.isClosed_range).ge (Set.mem_univ y)
  obtain ⟨r₁, d₁, r₂, d₂, c₁, cX, c₂, hker₁, hdX, hker₂, hdir⟩ :=
    exists_coordinateSystem_flag f g hU c J hker hJ
  obtain ⟨jg, hjg, hcg, hog, hsg⟩ := hB r₁ d₁ c₁ hker₁
  obtain ⟨jf, hjf, hcf, hof, hsf⟩ := hM r₂ d₂ c₂ hker₂
  refine ⟨jg.comp jf, hjg.comp hjf, fun a l => ?_, fun i Q hQ l => ?_, ?_⟩
  · refine ((hcg a _).trans (congrArg jg (hcf _ l))).trans (congrArg jg (congrArg jf ?_))
    exact congrArg (fun b => mulOn Z ((f ≫ g).left ⁻¹ᵁ U) b • l)
      (preimageSections_comp f g U a).symm
  · obtain ⟨i₁, i₂, h₁, h₂⟩ := hdir i
    let Ψ := differentialFrameOn X hA (c₂.reindex finSumFinEquiv)
    have hopU : (differentialFrameOn W hU (c₁.reindex finSumFinEquiv)).op (Fin.castAdd d₁ i₁) =
        (differentialFrameOn W hU (c.reindex finSumFinEquiv)).op (Fin.castAdd d i) := by
      refine eq_op_of_evalOperators hU _ _ fun a => ?_
      refine (differentialFrameOn_op_apply W hU _ _ a).trans ?_
      simp [CoordinateSystem.deriv_reindex, h₁]
    rw [← hopU]
    refine (hog i₁ (Ψ.op (Fin.castAdd d₂ i₂)) (fun a => ?_) (jf l)).trans
      (congrArg jg (hof i₂ Q (fun b => ?_) l))
    · refine (differentialFrameOn_op_apply X hA _ _ _).trans ?_
      simp only [CoordinateSystem.deriv_reindex, finSumFinEquiv_symm_apply_castAdd]
      exact (h₂ _).trans (hdX i₁ a)
    · obtain ⟨a, rfl⟩ := hπ b
      rw [h₂, hdX, h₁, ← preimageSections_comp, ← preimageSections_comp]
      exact hQ a
  · let Φ := differentialFrameOn W hU (c₁.reindex finSumFinEquiv)
    let Ψ := differentialFrameOn X hA cX
    let S := Submodule.span (differentialOperatorsOn W U) (Set.range (jg.comp jf))
    let T : AddSubgroup (sectionsModule X M (g.left ⁻¹ᵁ U)) := S.toAddSubgroup.comap jg
    have hcT : ∀ b, ∀ m ∈ T, Ψ.coeff b • m ∈ T := fun b m hm => by
      obtain ⟨a, rfl⟩ := hπ b
      exact (congrArg (· ∈ S) (coeff_smul_apply_of_mulOn hU hA c₁ (preimageSections g U) jg hcg cX
        a m)).mp (S.smul_mem (Φ.coeff a) hm)
    have hoT : ∀ i, ∀ m ∈ T, Ψ.op i • m ∈ T := fun i m hm => by
      exact (congrArg (· ∈ S) (op_smul_apply_of_evalOperators hU hA c₁ (preimageSections g U) jg
        hog cX hdX i m)).mp (S.smul_mem (Φ.op (Fin.castAdd d₁ i)) hm)
    refine eq_top_iff.2 (hsg.ge.trans (Submodule.span_le.2 ?_))
    rintro _ ⟨m, rfl⟩
    have hm : m ∈ Submodule.span (differentialOperatorsOn X (g.left ⁻¹ᵁ U)) (Set.range jf) :=
      hsf.ge Submodule.mem_top
    change m ∈ T
    induction hm using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨l, rfl⟩ := hx
      exact Submodule.subset_span ⟨l, rfl⟩
    | zero => exact T.zero_mem
    | add p q _ _ hp hq => exact T.add_mem hp hq
    | smul P x _ hx => exact Ψ.smul_mem_of_forall hcT hoT P hx

end ClassicalLanglands

end
