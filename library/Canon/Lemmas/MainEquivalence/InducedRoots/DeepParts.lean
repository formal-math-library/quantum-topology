import Canon.Lemmas.MainEquivalence.InducedRoots.LieSplitting
import Canon.Lemmas.MainEquivalence.InducedRoots.DeepSections

/-!
# Multiples of the isotropic part of adjoint sections

## Main results

* `MainEquivalence.LieSplitting.exists_finset_mem_deepRange`: sections of the first isotropic part
  of an induced chain that are orthogonal to finitely many given ones are multiples by a power of
  the ideal of the points.
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsStatement
  LanglandsSpectral LanglandsTheory.LoopFamilies SatakeTheory QuadraticMap
open LanglandsStatement.PuncturedDiscData (functionsFunctor)
open LanglandsStatement.FactorisationOperation (colour Label)
open LanglandsTheory.Hecke (topNode le_topNode)
open SatakeTheory.OneLabel (wholeDisc)

namespace MainEquivalence.LieSplitting

variable {k H₁ H₂ : Type u} [Field k] [CommRing H₁] [HopfAlgebra k H₁] [CommRing H₂]
  [HopfAlgebra k H₂] [Algebra.FiniteType k H₁] [Algebra.FiniteType k H₂] {φ : H₂ →ₐc[k] H₁}
  {F₁ : AdjointForm k H₁} {F : AdjointForm k H₂} (S : LieSplitting φ F₁ F)
  {X : Over (Spec (CommRingCat.of k))}

/-- Linear maps respect multiples by an ideal. -/
theorem _root_.MainEquivalence.apply_mem_smul_top {R M M' : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] [AddCommGroup M'] [Module R M'] (f : M →ₗ[R] M') {I : Ideal R} {x : M}
    (hx : x ∈ (I • ⊤ : Submodule R M)) : f x ∈ (I • ⊤ : Submodule R M') := by
  have h := Submodule.mem_map_of_mem (f := f) hx
  rw [Submodule.map_smul''] at h
  exact Submodule.smul_mono le_rfl le_top h

variable [CharZero k] [IsAlgClosed k] [ConnectedSpace (PrimeSpectrum H₂)] (hH : IsReductive k H₂)
  [IsSmoothProjectiveCurve X.hom] {𝒜 : HalfFormAtlas X} {A : ChainPoint.{u, w} X (hopfGroup k H₁)}
  (T : InducedBundles φ A) {i : 𝒜.Chart}

include hH in
/-- Sections orthogonal to finitely many ones are multiples by a given power. -/
theorem exists_finset_mem_deepRange (hT : IsSpinorChart 𝒜 F T.chain i)
    (hone : (wholeDisc A).points.card = 1) (n m : ChainNode A.operation) (e : ℕ) :
    ∃ Y : Finset (OuterSections T.chain hT.isHecke), ∀ x ∈ S.posRange T hT.isHecke n,
      (∀ y ∈ Y, polar (inducedForm F 𝒜 T hT.isHecke i) x y = 0) →
        x ∈ (deepRange S.pos hT.isHecke m e).map (nodePart T (topNode hT.isHecke) S.inl) := by
  obtain ⟨Y, hY⟩ := hT.exists_finset_smul hH hone n m e
  refine ⟨Y, fun x hx hxY => ?_⟩
  obtain ⟨z, hz, rfl⟩ := hY x (S.posRange_le T _ n hx) hxY
  obtain ⟨y, -, hy⟩ := hx
  refine ⟨_, ⟨S.toPos T (m.around Set.univ) z, ?_, rfl⟩, ?_⟩
  · exact apply_mem_smul_top (S.toPos T (m.around Set.univ)) hz
  · rw [← S.toPos_nodeRestrict T (le_topNode hT.isHecke m ∅) z, ← hy, S.toPos_nodePart]

end MainEquivalence.LieSplitting
