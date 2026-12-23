/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.SatakeTheory.PinningPart2.FibreInstance.Points
import Canon.Lemmas.SatakeTheory.PinningPart2.FibreInstance.TwistedProduct

/-!
# The twisted exterior product is locally an exterior product

Round the lattice of each loop `g` of level `N` there is an open `U` of the window over which the
pairs of lattices are the product of `U` and the window, in such a way that `(y Λ₀, h Λ₀)` stands
for the pair of `y Λ₀` and `y h Λ₀`. There the twisted exterior product of `A` and an invariant `B`
is the exterior product of `A` and `B`.

## Main results

* `SatakeTheory.exists_chart_twistedProduct_iso`
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry DerivedGeometry ClassicalLanglands LanglandsStatement
  LanglandsSatake
open AlgebraicGeometry (LoopGroup ArcGroup JetAlgebra)
open scoped TensorProduct

namespace SatakeTheory

attribute [local instance] MatrixRealisation.smooth_latticeAmbient

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X] [Module.Free ℤ X]
  [Module.Finite ℤ X] (hG : HopfAlgebra.IsReductive k H) (P : HopfAlgebra.BorelTorus k H X)
  (ρ : MatrixRealisation k H) (a : ℕ) {N : ℕ} {g : LoopGroup k H k} (hg : ρ.IsBounded N g)

include hG P hg in
/-- **The twisted exterior product is locally an exterior product**: round `g Λ₀` there are an open
`u : U → Amb (a + N)`, an embedding `e` of the smaller window, and an embedding `j` of the product
of `U` and the window onto the pairs with first lattice in `U`, which takes `e (h Λ₀)` over `y Λ₀`
to `(y Λ₀, y h Λ₀)`, such that `j^* (A ⊠~ B) = u^* A ⊠ e_* B` for all `A` and `B`. -/
theorem exists_chart_twistedProduct_iso :
    ∃ (U : Over (Spec (CommRingCat.of k))) (_ : Smooth U.hom)
      (u : U ⟶ ρ.latticeAmbient (a + N) k) (_ : IsOpenImmersion u.left)
      (e : ρ.latticeAmbient a k ⟶ ρ.latticeAmbient (a + N) k) (_ : IsClosedImmersion e.left)
      (j : U ⨯ ρ.latticeAmbient (a + N) k ⟶ ρ.latticeAmbient (a + N) k ⨯ ρ.latticeAmbient (a + N) k)
      (_ : IsOpenImmersion j.left),
      ρ.loopClosedPoint (a + N) g ∈ Set.range u.left ∧ j ≫ prod.fst = prod.fst ≫ u ∧
      Set.range j.left = (prod.fst : ρ.latticeAmbient (a + N) k ⨯ ρ.latticeAmbient (a + N) k ⟶
        _).left ⁻¹' Set.range u.left ∧
      (∀ p : baseOver k k ⟶ U, (p ≫ u).left (IsLocalRing.closedPoint k) ∈
          closure (ρ.loopClosedPoint (a + N) '' {g | ρ.IsBounded N g}) →
        ∃ y, ρ.IsBounded N y ∧ p ≫ u = ρ.loopPoint (a + N) y ∧ ∀ h, ρ.IsBounded a h →
          prod.lift p (ρ.loopPoint a h ≫ e) ≫ j =
            prod.lift (ρ.loopPoint (a + N) y) (ρ.loopPoint (a + N) (y * h))) ∧
      ∀ (A : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient (a + N) k)))
        (B : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient a k))),
        IsHolonomicDModule A →
        IsZeroOn A ⟨(closure (ρ.loopClosedPoint (a + N) '' {g | ρ.IsBounded N g}))ᶜ,
          isClosed_closure.isOpen_compl⟩ →
        IsHolonomicDModule B →
        IsInvariantAlong (ρ.ambientAction a) (ρ.ambientProjection a (JetAlgebra k H (2 * a))) B →
        Nonempty ((restrictDModules j).obj (((twistedProduct ρ a (a + N)).obj A).obj B) ≅
          ((externalProduct U (ρ.latticeAmbient (a + N) k)).obj ((restrictDModules u).obj A)).obj
            ((pushforwardDModule e).obj B)) := by
  have : Algebra.Smooth k H := hG.1
  obtain ⟨R, _, _, D, u₀, hu₀, hgu, huhom, ⟨hpq, hclosed⟩, hlocus⟩ :=
    exists_torsorChart_image ρ hG P (M := a) hg
  let u : parameterSpace (k := k) R ⟶ ρ.latticeAmbient (a + N) k := Over.homMk u₀ huhom
  have : IsOpenImmersion u.left := hu₀
  have hR : Smooth (parameterSpace (k := k) R).hom := by
    rw [← Over.w u]
    infer_instance
  have : Algebra.Smooth k R :=
    RingHom.smooth_algebraMap.1 ((HasRingHomProperty.Spec_iff (P := @Smooth.{u})).1 hR)
  have : Algebra.Smooth k (JetAlgebra k H (2 * a)) := JetAlgebra.smooth k H (2 * a)
  have : Algebra.Smooth k (R ⊗[k] JetAlgebra k H (2 * a)) :=
    Algebra.Smooth.comp k R (R ⊗[k] JetAlgebra k H (2 * a))
  have := isOpenImmersion_chartEmbedding D u
  exact ⟨parameterSpace R, hR, u, hu₀, constantGraft D, isClosedImmersion_constantGraft D,
    chartEmbedding D u, isOpenImmersion_chartEmbedding D u, hgu, chartEmbedding_fst D u,
    range_chartEmbedding D u, exists_loop_chartEmbedding ρ hG P D u hpq hlocus,
    fun A B hA hA₀ hB hinv => nonempty_restrict_twistedProduct_iso ρ D u hG hpq _ hclosed hlocus
      hA hA₀ hB hinv⟩

end SatakeTheory

end
