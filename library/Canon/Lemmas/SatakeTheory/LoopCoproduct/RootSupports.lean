/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.SatakeTheory.LoopCoproduct.FamilyPartFibres
import Canon.Lemmas.SatakeTheory.LoopCoproduct.PairSupports
import Canon.Lemmas.SatakeTheory.PairData.ObjectFibres

/-!
# The supports of products where the roots are apart

Let `A` and `B` be objects of level `L` of the Satake category. Where the roots are apart, the fibre
of the family of `A` times the lift of `B` lives on the fibre of the closed subset of the family of
pairs.

## Main results

* `SatakeTheory.LoopCoproduct.holonomicOn_root`
-/

universe u

open CategoryTheory Limits AlgebraicGeometry DerivedGeometry ClassicalLanglands
  ClassicalLanglands.ProperComparison LanglandsStatement LanglandsSatake DerivedCategory
  TopologicalSpace
open scoped Polynomial
open AlgebraicGeometry (JetAlgebra)

noncomputable section

namespace SatakeTheory.LoopCoproduct

attribute [local instance] standardDModuleDerived MatrixRealisation.smooth_latticeAmbient
  smooth_graphAmbient LanglandsSatake.smooth_latticeAmbient_jets

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] (ρ : MatrixRealisation k H) {L N a : ℕ} {Λ : Type u} [AddCommGroup Λ]
  [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {P : HopfAlgebra.BorelTorus k H Λ}
  {A B : ρ.SatakeCategory P} (hA : HasSatakeLevel ρ P A L) (hB : HasSatakeLevel ρ P B L)
  [Algebra.Smooth k (JetAlgebra k H (2 * a))]
  [SmoothOfRelativeDimension (jetsDimension k H (2 * a)) (affineJetScheme k H (2 * a)).hom]
  {R : Type u} [CommRing R] [Algebra k R] {s : R}
  {r q : R[X]} (hs : IsUnit s) (hq : IsRootMultiplier N a s r q) (ψ : R →ₐ[k] k)

include hA hB in
/-- **Products where the roots are apart** live on the fibre of the closed subset. -/
theorem holonomicOn_root (hN : L ≤ N) (ha : L ≤ a)
    {Z : Closeds (graphAmbient ρ a (N + a) ⨯ graphAmbient ρ 0 a).left}
    (hZ : (prod.map (rootSlice ρ hs hq ψ) (𝟙 (graphAmbient ρ 0 a))).left '' splitPart ρ L N a = Z) :
    holonomicOn (graphAmbient ρ a (N + a) ⨯ graphAmbient ρ 0 a) Z ((singleFunctor _ 0).obj
      (((externalProduct _ _).obj ((pushforwardDModule (rootSlice ρ hs hq ψ)).obj
        ((modulePullback (jetFst ρ N a)).obj (StableSystem.obj A.obj N)))).obj
          (windowObj ρ P B 0 a))) := by
  have := smooth_graphAmbient_prod ρ a (N + a) 0 a
  have : Smooth (jetFst ρ N a).left :=
    (smooth_prod_fst_snd (ambientVariety ρ N).property.1 (jetVariety k H a).property.1).1
  have : IsClosedImmersion (rootSlice ρ hs hq ψ).left := isClosedImmersion_rootSlice ρ hs hq ψ
  have h := (hA.2 N hN).1.1
  refine holonomicOn_externalProduct (isHolonomicDModule_apart ρ hs hq ψ h)
    (isHolonomicDModule_graphLift ρ (hB.2 _ ha).1.1)
    (S := ⟨(rootSlice ρ hs hq ψ).left '' (levelLocus ρ L N).preimage (jetFst ρ N a).left.continuous,
      (rootSlice ρ hs hq ψ).left.isClosedEmbedding.isClosedMap _ (Closeds.isClosed _)⟩)
    (fun V hV => (isZeroOn_pushforwardDModule_iff (rootSlice ρ hs hq ψ) _).2 fun O hO => ?_)
    (isZeroOn_windowObj ρ hB ha) ?_
  · exact isZeroOn_transferPullback (jetFst ρ N a) h.1.1
      (isZeroOn_member ρ hA hN (levelLocus ρ L N).compl disjoint_compl_left) O
        fun x hx hx' => Set.disjoint_left.1 hV (hO hx) ⟨x, hx', rfl⟩
  · rintro x ⟨h₁, -, h₂⟩
    rw [← SetLike.mem_coe, ← hZ, image_splitPart]
    exact ⟨h₁, h₂⟩

end SatakeTheory.LoopCoproduct

end
