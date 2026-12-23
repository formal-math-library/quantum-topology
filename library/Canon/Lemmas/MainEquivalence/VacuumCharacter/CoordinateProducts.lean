import Canon.Lemmas.MainEquivalence.VacuumCharacter.CoordinatePoints
import Canon.Lemmas.MainEquivalence.VacuumCharacter.OrbitTransitions

/-!
# The coordinate of a simple root at products of maps to a Borel subgroup

The coordinate of a simple root on a Borel subgroup is additive up to the character of the root, and
the character factors through the torus. So at a loop times arcs the coordinate is that of the loop,
scaled by the character at the first arc, up to series without a pole.

## Main results

* `LanglandsStatement.IsSimpleRootCoordinate.exists_symm_mul_mul_apply`: a loop times arcs.
* `LanglandsStatement.IsSimpleRootCoordinate.symm_character_apply`: the character.
* `LanglandsStatement.IsSimpleRootCoordinate.pointHom_of_hasRootValue`: products of root elements.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory AlgebraicGeometry HopfAlgebra HopfAlgebra.BorelTorus PositiveGradedBialgebra
open Multiplicative (ofAdd)
open scoped MonObj TensorProduct

namespace LanglandsStatement.IsSimpleRootCoordinate

variable {k H Λ : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {P : Pinning k H Λ} {α : Λ}
  {ξ a : H ⧸ P.borel} (h : IsSimpleRootCoordinate P α ξ a)

section Products

variable {T : Type u} [CommRing T] [Algebra k T]
  (m m' : (Spec (.of T)).asOver (Spec (.of k)) ⟶ P.toBorelTorus.borelGroup)

include h

/-- **The coordinate at a loop times arcs**, up to series without a pole. -/
theorem exists_symm_mul_mul_apply {S : Type u} [CommRing S] [Algebra k S] (i : T →ₐ[k] S)
    {f : H ⧸ P.borel →ₐ[k] S} (hf : f ξ = 1) :
    ∃ r, algHomEquivSpec.symm ((algHomEquivSpec i ≫ m) * algHomEquivSpec f *
      (algHomEquivSpec i ≫ m')) a = i (algHomEquivSpec.symm m ξ) * f a + i r := by
  have hi (m : (Spec (.of T)).asOver (Spec (.of k)) ⟶ P.toBorelTorus.borelGroup) :
      algHomEquivSpec.symm (algHomEquivSpec i ≫ m) = i.comp (algHomEquivSpec.symm m) :=
    algHomEquivSpec.injective (by
      rw [algHomEquivSpec_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply])
  refine ⟨algHomEquivSpec.symm m ξ * algHomEquivSpec.symm m' a + algHomEquivSpec.symm m a, ?_⟩
  rw [h.symm_mul_coordinate, h.symm_mul_coordinate, h.symm_mul_character, hi, hi,
    Equiv.symm_apply_apply, hf, mul_one, map_add, map_mul]
  simp only [AlgHom.comp_apply]
  ring

end Products

variable [CharZero k] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  (hG : IsReductive k H)

include h hG

section Character

variable {r : AddMonoidAlgebra k Λ →ₐc[k] H ⧸ P.borel}
  (hinj : Function.Injective P.toBorelTorus.productHom)
  (hr : ∀ f, P.toBorelTorus.productHom (r f) = f ⊗ₜ[k] 1) {T : Type u} [CommRing T] [Algebra k T]
  {m : (Spec (.of T)).asOver (Spec (.of k)) ⟶ P.toBorelTorus.borelGroup}

include hinj hr

/-- **The character at a map** in terms of the map to the torus. -/
theorem symm_character_apply {θ : Multiplicative Λ →* T}
    (hm : m ≫ borelProjection r = algHomEquivSpec (AddMonoidAlgebra.lift k T Λ θ)) :
    algHomEquivSpec.symm m ξ = θ (ofAdd α) := by
  rw [h.character_eq hG hinj hr]
  have h₁ : (algHomEquivSpec.symm m).comp (r : AddMonoidAlgebra k Λ →ₐ[k] H ⧸ P.borel) =
      AddMonoidAlgebra.lift k T Λ θ := algHomEquivSpec.injective (by
    rw [algHomEquivSpec_comp, Equiv.apply_symm_apply]
    exact hm)
  exact (DFunLike.congr_fun h₁ (AddMonoidAlgebra.single α 1)).trans (by simp)

theorem symm_character_eq_one (hm : m ≫ borelProjection r = 1) :
    algHomEquivSpec.symm m ξ = 1 := by
  have h₁ : AddMonoidAlgebra.lift k T Λ 1 =
      (1 : WithConv (AddMonoidAlgebra k Λ →ₐ[k] T)).ofConv := algHom_ext_single fun x => by simp
  exact (h.symm_character_apply hG hinj hr (θ := 1) (hm.trans
    ((congrArg algHomEquivSpec h₁).trans algHomEquivSpec_one).symm)).trans (MonoidHom.one_apply _)

end Character

/-- **The coordinate at a product of root elements.** -/
theorem pointHom_of_hasRootValue {N Y : Type u} [AddCommGroup Y] {D : CellDatum k H N Λ Y}
    (hD : D.torus = P.torus) (hpos : ∀ i ∈ D.lpos, D.P.root i ∈ P.positiveRoots) {i : N} {κ : k}
    (hκ : D.HasRootValue P a i κ) {T : Type u} [CommRing T] [Algebra k T]
    {g : Points k (H ⧸ P.borel) T} {x : N → T}
    (hg : subgroupPoints P.borel g = (D.lpos.map fun i => D.x i (x i)).prod) :
    pointHom g ξ = 1 ∧ pointHom g a = κ • x i := by
  obtain ⟨n, hn⟩ := exists_subgroupPoints_map hG hD hpos x
  obtain rfl : g = Points.ofAlgHom k _ ((pointHom n).comp
      (P.radicalRestriction : H ⧸ P.borel →ₐ[k] _)) :=
    subgroupPoints_injective P.borel (hg.trans (hn.symm.trans (Units.ext rfl)))
  exact ⟨(congrArg (pointHom n) (h.radicalRestriction_eq_one hG)).trans (map_one _),
    hκ x n hn⟩

end LanglandsStatement.IsSimpleRootCoordinate

end
