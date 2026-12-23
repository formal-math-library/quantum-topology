import Canon.Lemmas.MainEquivalence.AffineQuotient.Proofs.Existence
import Canon.Lemmas.MainEquivalence.AffineQuotient.Proofs.OrbitPoints
import Canon.Lemmas.MainEquivalence.AffineQuotient.Proofs.OrbitStack
import Canon.Lemmas.MainEquivalence.Reducible.RetractionOrbit

/-!
# The classifying stack of a subgroup with a retraction

Let `M` be a closed subgroup of an affine group `P` and `P → M` a homomorphism that is the identity
on `M`.  Then the classifying stack of `M` is the quotient of the affine scheme `P / M` by `P`.

## Main results

* `MainEquivalence.exists_isAffineQuotient_of_retraction`
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry HopfAlgebra LanglandsSpectral SatakeTheory.DerivedFoundations
  Opposite Simplicial SSet

namespace MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {H M : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [CommRing M] [HopfAlgebra k M] {BP BM : Prestack k}
  {ηP : classifyingPoints k H ⟶ BP.obj} {ηM : classifyingPoints k M ⟶ BM.obj} {ι : H →ₐc[k] M}
  {ρ : M →ₐc[k] H}

/-- **The classifying stack of a subgroup with a retraction** is an affine quotient. -/
theorem exists_isAffineQuotient_of_retraction (hP : IsClassifyingStack k H ηP)
    (hM : IsClassifyingStack k M ηM) (h : ι.comp ρ = BialgHom.id k M) {i : BM ⟶ BP}
    (hi : IsInducedClassifyingMap ι ηM ηP i) :
    ∃ (Z' : Prestack k) (ζ' : (ClassicalPrestack.quotient
      (affineAction (invariantCoaction ι))).animatedPoints ⟶ Z'.obj) (i' : Z' ⟶ BP) (e : BM ⟶ Z'),
        IsAffineQuotient ηP (invariantCoaction ι) ζ' i' ∧
          InfinityCat.IsEquivalence (Prestack.Hom.points e) ∧ e ≫ i' = i := by
  obtain ⟨Z, f, ζ, hζ⟩ := exists_isAffineQuotient hP (invariantCoaction ι)
  have hv := isOpenOrbit_of_retraction h
  obtain ⟨t, ht, htf⟩ := IsOpenOrbit.exists_isEquivalence hP hζ hv hM hi
  have hz := IsOpenOrbit.mem_coveredPoints_iff hζ hv (J := fun _ => ⊤)
    (fun _ _ _ => Ideal.map_top _) rfl fun _ _ _ => Ideal.map_top _
  let v := (Bialgebra.counitAlgHom k H).comp (rightInvariants ι).val
  have hι : coveredPartLift (𝟙 Z.obj) (fun z => (hz z).2 rfl) ≫ (orbitPartι ζ v).hom = 𝟙 _ :=
    coveredPartLift_ι _ _
  have : IsIso (orbitPartι ζ v).hom := ⟨_, (cancel_mono (coveredPartι (𝟙 Z.obj) _)).1
    ((Category.assoc _ _ _).trans ((congrArg ((orbitPartι ζ v).hom ≫ ·) hι).trans
      (Category.comp_id _))), hι⟩
  have := animatedAlgebras.quasicategory k
  have := quasicategory_of_leftFibrations (orbitPart ζ v).property
  have : IsIso (orbitPartι ζ v).hom.left := (Over.forget _).map_isIso (orbitPartι ζ v).hom
  exact ⟨Z, ζ, f, t ≫ orbitPartι ζ v, hζ, ht.comp (InfinityCat.isEquivalence_of_isIso
    (orbitPartι ζ v).hom.left), htf⟩

end MainEquivalence

end
