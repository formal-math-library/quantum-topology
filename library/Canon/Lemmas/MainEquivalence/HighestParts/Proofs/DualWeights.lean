import Canon.Lemmas.Comodule.Covectors
import Canon.Lemmas.MainEquivalence.Deformations.Proofs.SheafFunctor
import Canon.Lemmas.MainEquivalence.HighestParts.DegreeParts
import Canon.Lemmas.MainEquivalence.Reducible.DualMaps

/-!
# The dual sheaves of the highest parts of one degree

The dual sheaf of the highest part of a graded representation of degree `w` is the sheaf of a
representation of the weight `-w`.

## Main results

* `MainEquivalence.HasWeight.dual`: weights of duals.
* `MainEquivalence.exists_dualSheaf_of_degree`
-/

noncomputable section

universe u

open CategoryTheory Opposite DerivedGeometry FDComod LanglandsSpectral SatakeTheory.MainEquivalence

namespace MainEquivalence

variable {k A L : Type u} [Field k] [CommRing A] [HopfAlgebra k A] [CommRing L]
  [HopfAlgebra k L] {ψ : A →ₐc[k] AddMonoidAlgebra k ℤ} {j : A →ₐc[k] L}
  {ζ : L →ₐc[k] AddMonoidAlgebra k ℤ}

/-- **The dual** of a representation of the weight `w` has the weight `-w`. -/
theorem HasWeight.dual {V V' : FDComod.{u, u} k L} [ExactPairing V V'] {w : ℤ}
    (hV : HasWeight ζ w V) : HasWeight ζ (-w) V' := by
  have key {n : ℤ} {y : V'} (hy : y ∈ weightSpace ζ V' n) : y ∈ weightSpace ζ V' (-w) := by
    by_contra h
    have hn : n + w ≠ 0 := fun hn => h (eq_neg_of_add_eq_zero_left hn ▸ hy)
    have h₀ : y = 0 := (isPerfPair_evalForm V V').bijective_left.1 <|
      (LinearMap.ext fun v => Submodule.disjoint_def.1 ((iSupIndep_weightSpace ζ
        (unitObj k L)).pairwiseDisjoint hn) _ (map_mem_weightSpace ζ (ε_ V V')
          (tmul_mem_weightSpace_tensorObj ζ hy (hV v))) (mem_weightSpace_unitObj ζ _)).trans
            (map_zero _).symm
    exact h (h₀ ▸ zero_mem _)
  intro y
  have h : y ∈ ⨆ n, weightSpace ζ V' n := iSup_weightSpace ζ V' ▸ trivial
  exact (iSup_le fun n y hy => key hy : ⨆ n, weightSpace ζ V' n ≤ weightSpace ζ V' (-w)) h

variable [CharZero k] {BM : Prestack k} {η : classifyingPoints k L ⟶ BM.obj} {G : _}
  (hR : IsRealisation η G)

/-- **The dual sheaf of the highest part** of a representation of degree `w` is that of a
representation of the weight `-w`. -/
theorem exists_dualSheaf_of_degree (D : HighestPart ψ j) (hζ : ζ.comp j = ψ)
    {V : (levelRepresentations ψ).FullSubcategoryᵒᵖ ⥤ sheafColours BM}
    (hV : AreDual (D.functor ⋙ hR.sheaves) V) {w : ℤ} {p : (levelRepresentations ψ).FullSubcategory}
    (hp : HasWeight (degreeCocharacter k A) w p.obj) :
    ∃ U : FDComod.{u, u} k L, HasWeight ζ (-w) U ∧ Nonempty (V.obj (op p) ≅ hR.sheaves.obj U) := by
  obtain ⟨q, -⟩ := hV
  let _ : HasRightDual (D.functor.obj p) := (nonempty_hasRightDual _).some
  let U : FDComod.{u, u} k L := (D.functor.obj p)ᘁ
  let q' : ExactPairing U (D.functor.obj p) := BraidedCategory.exactPairing_swap (D.functor.obj p) U
  exact ⟨U, (D.hasWeight_functor hζ hp).dual, ⟨leftDualIso (q _)
    (@Functor.Monoidal.mapExactPairing _ _ _ _ _ _ hR.sheaves _ U _ q')⟩⟩

end MainEquivalence

end
