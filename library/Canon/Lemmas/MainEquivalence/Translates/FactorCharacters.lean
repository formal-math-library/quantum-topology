import Canon.Lemmas.Comodule.ExternalTensor
import Canon.Lemmas.MainEquivalence.Translates.DiagonalisableTorsors
import Canon.MainEquivalence.IsogenyHom
import Canon.MainEquivalence.Product

/-!
# Characters of a torus factor on a central subgroup

Let `G × T` be the product of a group with a torus and `F` a central subgroup of finite order whose
characters all come from `T`.  Then a torsor of `F` on a complete variety without a section has a
line that is not trivial along a character of `T`.

## Main results

* `SatakeTheory.MainEquivalence.exists_lineClassAlong_ne_one`: the character.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry HopfAlgebra LanglandsStatement TensorProduct
open SatakeTheory.Tori (lineClassAlong)
open _root_.MainEquivalence (IsProduct characterMap exists_section_of_lineClassAlong_eq_one)

namespace SatakeTheory.MainEquivalence

attribute [local instance] BorelTorus.isMonHom_algHomEquivSpec

variable {k : Type u} [Field k] [IsAlgClosed k] {H Λ Λ' Z : Type u} [CommRing H]
  [HopfAlgebra k H] [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] [AddCommGroup Λ']
  [AddCommGroup Z] [Module.Free ℤ Z] [Module.Finite ℤ Z] {P : Pinning k H Λ}
  {T : Pinning k (AddMonoidAlgebra k Z) Z} {Q : Pinning k (H ⊗[k] AddMonoidAlgebra k Z) (Λ × Z)}

/-- **A character of the torus factor** along which the line of a torsor of the kernel is not
trivial. -/
theorem exists_lineClassAlong_ne_one (hT : Function.Injective T.torus)
    (hQ : IsProduct P T Q (AddMonoidHom.inl _ _) (AddMonoidHom.inr _ _)) {c : Λ' →+ Λ × Z}
    (hc : ∀ x, ∃ y, (x, y) ∈ c.range) {X : Over (Spec (CommRingCat.of k))}
    [UniversallyClosed X.hom] [LocallyOfFiniteType X.hom] [IsIntegral X.left]
    {ξ : SchemeTorsor (hopfGroup k (AddMonoidAlgebra k ((Λ × Z) ⧸ c.range))) X}
    (hξ : ∀ s : X ⟶ ξ.tot, s ≫ ξ.proj ≠ 𝟙 X) :
    ∃ ψ : AddMonoidAlgebra k ℤ →ₐc[k] AddMonoidAlgebra k Z, lineClassAlong (kernelInclusion Q c ≫
      isogenyHom (FDComod.includeRightBialgHom k H _) ≫ isogenyHom ψ) ξ ≠ 1 := by
  by_contra! h
  refine (exists_section_of_lineClassAlong_eq_one ξ fun a => ?_).elim hξ
  let e : AddMonoidAlgebra k Z ≃ₐc[k] AddMonoidAlgebra k Z :=
    .ofBijective T.torus ⟨hT, T.torus_surjective⟩
  obtain ⟨⟨x, z⟩, rfl⟩ := QuotientAddGroup.mk_surjective a
  obtain ⟨y, hy⟩ := hc x
  let ψ : AddMonoidAlgebra k ℤ →ₐc[k] AddMonoidAlgebra k Z :=
    (e.symm : AddMonoidAlgebra k Z →ₐc[k] AddMonoidAlgebra k Z).comp
      (AddMonoidAlgebra.mapDomainBialgHom k (zmultiplesHom Z (z - y)))
  have hψ : kernelInclusion Q c ≫ isogenyHom (FDComod.includeRightBialgHom k H _) ≫ isogenyHom ψ =
      characterMap k (QuotientAddGroup.mk (s := c.range) (x, z)) := by
    rw [← algHomEquivSpec_comp, ← algHomEquivSpec_comp]
    refine congrArg algHomEquivSpec (AddMonoidAlgebra.algHom_ext (fun n => ?_) (by ext))
    have h₁ : T.torus (ψ (AddMonoidAlgebra.single n 1)) = AddMonoidAlgebra.single (n • (z - y)) 1 :=
      (e.apply_symm_apply _).trans (AddMonoidAlgebra.mapDomain_single ..)
    change AddMonoidAlgebra.mapDomainBialgHom k (QuotientAddGroup.mk' c.range)
      (Q.torus (1 ⊗ₜ ψ (AddMonoidAlgebra.single n 1))) =
        AddMonoidAlgebra.mapDomain _ (AddMonoidAlgebra.single n 1)
    rw [hQ.torus_tmul, h₁, map_one, map_one, one_mul]
    change AddMonoidAlgebra.mapDomain _ (AddMonoidAlgebra.mapDomain _ _) = _
    rw [AddMonoidAlgebra.mapDomain_single, AddMonoidAlgebra.mapDomain_single,
      AddMonoidAlgebra.mapDomain_single]
    refine congrArg (fun a => AddMonoidAlgebra.single a 1) ?_
    have h₂ : QuotientAddGroup.mk (s := c.range) (0, z - y) = QuotientAddGroup.mk (x, z) :=
      QuotientAddGroup.eq.2 (by simpa using hy)
    exact (map_zsmul ((QuotientAddGroup.mk' c.range).comp (AddMonoidHom.inr Λ Z)) n (z - y)).trans
      (congrArg (n • ·) h₂)
  have h' := h ψ
  simp only [hψ] at h'
  exact h'

end SatakeTheory.MainEquivalence

end
