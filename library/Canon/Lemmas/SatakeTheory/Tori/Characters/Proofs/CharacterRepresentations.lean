import Canon.ClassicalLanglands.Representation.HighestWeight
import Canon.Lemmas.DerivedGeometry.Representation.CharacterLine
import Canon.Lemmas.SatakeTheory.Existence.Representations.DegreeZero
import Canon.Lemmas.SatakeTheory.Tori.Proofs.Coordinates
import Canon.Lemmas.SatakeTheory.Tori.Proofs.InducedClasses
import Canon.Lemmas.SatakeTheory.Unique.Proofs.WeightClasses

/-!
# The representations of the characters of a torus

A character of an affine group is a representation on a line.  On the classifying stack of a split
torus its sheaf is the product of powers of that of the standard character of the multiplicative
group, pulled back along the coordinates.

## Main definitions

* `SatakeTheory.characterComodule g`: the representation on a line through a character.

## Main results

* `SatakeTheory.isHighestWeight_characterComodule`: a character is its own highest weight.
* `SatakeTheory.Tori.isRepresentationClass_characterComodule`: the characters of a split torus.
-/

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.Prestack DerivedGeometry.ComoduleComplex
  LanglandsTheory
open scoped TensorProduct

noncomputable section

namespace SatakeTheory

section

variable {k : Type u} [Field k] {H H' : Type u} [CommRing H] [Bialgebra k H] [CommRing H']
  [Bialgebra k H']

/-- A homomorphism out of the integral vectors is determined by the coordinate vectors. -/
theorem map_ofAdd_eq_prod {G : Type*} [CommGroup G] {r : ℕ}
    (φ : Multiplicative (Fin r → ℤ) →* G) (l : Fin r → ℤ) :
    φ (.ofAdd l) = ∏ i, φ (.ofAdd (Pi.single i 1)) ^ l i := by
  have e : l = ∑ i, l i • (Pi.single i 1 : Fin r → ℤ) := by
    simpa only [smul_eq_mul, mul_one, ← Pi.single_smul] using (Finset.univ_sum_single l).symm
  refine (congrArg (fun l => φ (.ofAdd l)) e).trans ?_
  rw [ofAdd_sum, map_prod]
  exact Finset.prod_congr rfl fun i _ => (congrArg φ (ofAdd_zsmul _ _)).trans (map_zpow _ _ _)

/-- The representation on a line through a character, given by a group-like function. -/
abbrev characterComodule (g : H) (hg : IsGroupLikeElem k g) : FDComod.{u, u} k H where
  toComod := (characterLine g hg 0).toComod
  isFinite := inferInstanceAs (Module.Finite k k)

/-- The line of a character of a diagonalisable group. -/
theorem isWeightLine_characterComodule {X : Type} [AddCommGroup X] {χ : X}
    (h : IsGroupLikeElem k (AddMonoidAlgebra.single χ (1 : k))) :
    (degreeZero (characterComodule _ h)).IsWeightLine χ :=
  ⟨rfl, (1 : k), (if_pos rfl : zeroGrading k 0 = ⊤).symm.le Submodule.mem_top, one_ne_zero,
    Ideal.span_singleton_one, rfl⟩

/-- A character is an irreducible representation. -/
theorem simple_characterComodule {g : H} (hg : IsGroupLikeElem k g) :
    Simple (characterComodule g hg) :=
  FDComod.simple_of_finrank_eq_one _ (Module.finrank_self k)

end

/-- A character is its own highest weight. -/
theorem isHighestWeight_characterComodule {k : Type u} [Field k] [IsAlgClosed k] {H : Type u}
    [CommRing H] [HopfAlgebra k H] {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ]
    [Module.Finite ℤ Λ] {P : HopfAlgebra.BorelTorus k H Λ} {g : H} (hg : IsGroupLikeElem k g)
    {μ : Λ} (hμ : P.torus g = AddMonoidAlgebra.single μ 1) :
    P.IsHighestWeight (characterComodule g hg) μ := by
  exact ⟨⊤, ⟨(finrank_top k k).trans (Module.finrank_self k), fun v _ =>
    ⟨(⟨v, trivial⟩ : (⊤ : Submodule k k)) ⊗ₜ[k] Ideal.Quotient.mk P.borel g, rfl⟩⟩,
    fun (v : k) _ => congrArg (v ⊗ₜ[k] ·) hμ⟩

variable {k : Type u} [Field k] [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {BG Z : Prestack k} {η : classifyingPoints k H ⟶ BG.obj}
  {ζ : classifyingPoints k (AddMonoidAlgebra k ℤ) ⟶ Z.obj} {r : ℕ}

namespace Tori

/-- **The classes of the characters of a split torus** are the products of powers of that of the
standard character of the multiplicative group, pulled back along the coordinates. -/
theorem isRepresentationClass_characterComodule (hη : IsClassifyingStack k H η)
    (hζ : IsClassifyingStack k (AddMonoidAlgebra k ℤ) ζ)
    (e : H ≃ₐc[k] AddMonoidAlgebra k (Fin r → ℤ)) {f : Fin r → (BG ⟶ Z)}
    (hf : ∀ i, IsInducedClassifyingMap (coordinate e i) η ζ (f i)) {g : (SheafClasses Z)ˣ}
    (hg : ∀ M : ComoduleComplex k (AddMonoidAlgebra k ℤ), M.IsWeightLine 1 →
      IsRepresentationClass ζ M g) (l : Fin r → ℤ)
    (h : IsGroupLikeElem k (e.symm (AddMonoidAlgebra.single l (1 : k)))) :
    IsRepresentationClass η (degreeZero (characterComodule _ h))
      (∏ i, Units.map (pullbackClass (f i)) (g ^ l i) : (SheafClasses BG)ˣ) := by
  obtain ⟨Y, θ, -, hθ, -⟩ := exists_classifyingStack_point k (AddMonoidAlgebra k (Fin r → ℤ))
    (isEquivalence_toAnimated k)
  obtain ⟨F, hF⟩ := exists_inducedMap hη hθ (e.symm : AddMonoidAlgebra k (Fin r → ℤ) →ₐc[k] H)
  choose t ht using fun i => exists_inducedMap hθ hζ
    (AddMonoidAlgebra.mapDomainBialgHom k (AddMonoidHom.single (fun _ : Fin r => ℤ) i))
  obtain ⟨E, hE⟩ := exists_weightClass hθ
  have h₁ : ∀ i, Units.map (pullbackClass (f i)) g =
      Units.map (pullbackClass F) (E.toHomUnits (.ofAdd (Pi.single i 1))) := fun i => by
    refine Units.ext ?_
    refine (DFunLike.congr_fun (pullbackClass_eq_of_areNaturallyEquivalentOver
      (areNaturallyEquivalentOver_of_induced hη hζ (hf i) (isInducedClassifyingMap_comp hF (ht i))))
      _).trans ((pullbackClass_pullbackClass _ _ _).symm.trans (congrArg (pullbackClass F) ?_))
    exact pullbackClass_weightClass (AddMonoidHom.single (fun _ : Fin r => ℤ) i) hθ (ht i) hg (hE _)
  have h₂ : Units.map (pullbackClass F) (E.toHomUnits (.ofAdd l)) =
      ∏ i, Units.map (pullbackClass (f i)) (g ^ l i) := by
    refine (map_ofAdd_eq_prod ((Units.map (pullbackClass F)).comp E.toHomUnits) l).trans
      (Finset.prod_congr rfl fun i _ => ?_)
    exact (congrArg (· ^ l i) (h₁ i).symm).trans (map_zpow _ _ _).symm
  have hl := AddMonoidAlgebra.isGroupLikeElem_single_one (R := k) (A := k) l
  have hM : IsRepresentationClass θ (degreeZero (characterComodule _ hl)) (E (.ofAdd l)) :=
    hE l _ (isWeightLine_characterComodule hl)
  rw [← h₂]
  exact hM.pullbackClass hF

end Tori

end SatakeTheory
