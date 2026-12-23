import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.FlagLocusProduct

/-!
# The opens off the flag closures in families of direct sums

A family of direct sums carries the product of the flag closures of `l` and `m` into the flag
closure of `l + m`: the open avoiding the latter pulls back into the union of the opens avoiding
the former, on which the products of classes of weights `l` and `m` vanish.

## Main results

* `LanglandsSatake.preimage_flagClosure_compl_le`
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry HopfAlgebra LanglandsStatement TopologicalSpace

namespace SatakePackage.LanglandsSatake

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] (hG : IsReductive k H) {ρ : MatrixRealisation k H}
  {P : BorelTorus k H X} (F : ∀ i, FDComod.WeightFrame P.torus (ρ.coeff i)) {a b c : ℕ}
  {R : Type u} [CommRing R] [Algebra k R] [Algebra.FiniteType k R]
  (C : ∀ j, Matrix (ρ.Slots j a ⊕ ρ.Slots j c) (ρ.Slots j b) R)
  (hC : ∀ j, ∃ D : Matrix (ρ.Slots j b) (ρ.Slots j a ⊕ ρ.Slots j c) R, C j * D = 1)
  (hab : a + c = b) (hrow : ∀ j, IsRowwise (C j))

/-- The open where the first coordinate avoids the flag closure. -/
def flagOpen (N : ℕ) (l : X →+ ℤ) : (ρ.latticeAmbient N k).left.Opens :=
  ⟨(flagClosure F N l)ᶜ, (isClosed_flagClosure F hG l).isOpen_compl⟩

include hab hrow in
/-- Off the preimages of the flag closures of `l` and `m` the sum avoids that of `l + m`. -/
theorem preimage_flagClosure_compl_le (l m : X →+ ℤ) :
    (familySumAmbient ρ C hC ≫ prod.fst).left ⁻¹ᵁ flagOpen hG F b (l + m) ≤
      (prod.fst : _ ⟶ ρ.latticeAmbient a k ⨯ ρ.latticeAmbient c k).left ⁻¹ᵁ
        ((prod.fst : ρ.latticeAmbient a k ⨯ ρ.latticeAmbient c k ⟶ _).left ⁻¹ᵁ flagOpen hG F a l ⊔
          (prod.snd : ρ.latticeAmbient a k ⨯ ρ.latticeAmbient c k ⟶ _).left ⁻¹ᵁ
            flagOpen hG F c m) := by
  intro z hz
  by_contra h
  refine hz (familySumAmbient_fst_mem_flagClosure F hG C hC hab hrow z ?_ ?_)
  · exact not_not.1 fun h' => h (Or.inl h')
  · exact not_not.1 fun h' => h (Or.inr h')

end SatakePackage.LanglandsSatake

end
