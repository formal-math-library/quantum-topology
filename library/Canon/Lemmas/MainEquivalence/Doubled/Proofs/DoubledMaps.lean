import Canon.Lemmas.Comodule.ExternalTensor
import Canon.Lemmas.LanglandsTheory.Tori.Proofs.LocalSystemsProduct
import Canon.Lemmas.LanglandsStatement.LocalSystems.NilpTorusSupport
import Canon.Lemmas.SatakeTheory.Tori.Proofs.InducedClasses
import Canon.MainEquivalence.DoubledGroup

/-!
# Local systems of a doubled group

Let `M` be a doubled group of `G`.  The two maps from the dual group of `M` to that of `G` factor
through `Ĝ × Ĝ`, and the diagonal is a section of both.  So is it for the stacks of local systems.

## Main results

* `SatakeTheory.MainEquivalence.areNaturallyEquivalentOver_localSystemsMap_comp`: composites.
* `SatakeTheory.MainEquivalence.exists_doubledMaps`: the maps of the stacks of local systems.
* `SatakeTheory.MainEquivalence.areNaturallyEquivalentOver_diagonal`: the diagonal is trivial in the
  dual of the torus.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry SSet DerivedGeometry ClassicalLanglands LanglandsStatement
  LanglandsTheory DerivedGeometry.Prestack HopfAlgebra _root_.MainEquivalence TensorProduct
open InfinityCat (AreNaturallyEquivalentOver)
open InfinityCat.CatTransfer (areNaturallyEquivalentOver_symm)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}

section Composites

variable {H H₁ H₂ : Type u} [CommRing H] [HopfAlgebra k H] [CommRing H₁] [HopfAlgebra k H₁]
  [CommRing H₂] [HopfAlgebra k H₂] {B B₁ B₂ : Prestack k} {c : classifyingPoints k H ⟶ B.obj}
  {c₁ : classifyingPoints k H₁ ⟶ B₁.obj} {c₂ : classifyingPoints k H₂ ⟶ B₂.obj}

/-- Composites of homomorphisms induce composites of maps of local systems. -/
theorem areNaturallyEquivalentOver_localSystemsMap_comp (hc : IsClassifyingStack k H c)
    (hc₂ : IsClassifyingStack k H₂ c₂) {φ : H₁ →ₐc[k] H} {ψ : H₂ →ₐc[k] H₁} {χ : H₂ →ₐc[k] H}
    (h : ∀ a, φ (ψ a) = χ a) {f : B ⟶ B₁} {g : B₁ ⟶ B₂} {l : B ⟶ B₂}
    (hf : IsInducedClassifyingMap φ c c₁ f) (hg : IsInducedClassifyingMap ψ c₁ c₂ g)
    (hl : IsInducedClassifyingMap χ c c₂ l) :
    AreNaturallyEquivalentOver (localSystems X B₂).proj
      (Hom.points (localSystemsMap X f ≫ localSystemsMap X g))
      (Hom.points (localSystemsMap X l)) := by
  obtain rfl : φ.comp ψ = χ := BialgHom.ext h
  rw [← localSystemsMap_comp]
  exact areNaturallyEquivalentOver_localSystemsMap X (Tori.areNaturallyEquivalentOver_of_induced
    hc hc₂ (Tori.isInducedClassifyingMap_comp hf hg) hl)

end Composites

variable [IsAlgClosed k] {H Λ Hd H' Λ' Hd' Z : Type u} [CommRing H] [HopfAlgebra k H]
  [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] [CommRing Hd] [HopfAlgebra k Hd]
  [CommRing H'] [HopfAlgebra k H'] [AddCommGroup Λ'] [Module.Free ℤ Λ'] [Module.Finite ℤ Λ']
  [CommRing Hd'] [HopfAlgebra k Hd'] [AddCommGroup Z] [Module.Free ℤ Z] [Module.Finite ℤ Z]
  {P : Pinning k H Λ} {Pd : Pinning k Hd (Module.Dual ℤ Λ)} {P' : Pinning k H' Λ'}
  {Pd' : Pinning k Hd' (Module.Dual ℤ Λ')} (M : DoubledGroup Z P Pd P' Pd') {B B' B₂ : Prestack k}
  {c : classifyingPoints k Hd ⟶ B.obj} {c' : classifyingPoints k Hd' ⟶ B'.obj}
  {c₂ : classifyingPoints k (Hd ⊗[k] Hd) ⟶ B₂.obj} (hc : IsClassifyingStack k Hd c)

include hc

/-- **The maps between the stacks of local systems of a doubled group.** -/
theorem exists_doubledMaps (hc' : IsClassifyingStack k Hd' c')
    (hc₂ : IsClassifyingStack k (Hd ⊗[k] Hd) c₂) {q₁ q₂ : B' ⟶ B} {d : B ⟶ B'}
    (h₁ : IsInducedClassifyingMap M.fst c' c q₁) (h₂ : IsInducedClassifyingMap M.snd c' c q₂)
    (hd : IsInducedClassifyingMap M.diagonal c c' d) :
    ∃ (s : B' ⟶ B₂) (p₁ p₂ : B₂ ⟶ B),
      IsInducedClassifyingMap (M.dualHom.comp (FDComod.includeLeftBialgHom k (Hd ⊗[k] Hd) _))
        c' c₂ s ∧
      IsInducedClassifyingMap (FDComod.includeLeftBialgHom k Hd Hd) c₂ c p₁ ∧
      IsInducedClassifyingMap (FDComod.includeRightBialgHom k Hd Hd) c₂ c p₂ ∧
      AreNaturallyEquivalentOver (localSystems X B).proj
        (Hom.points (localSystemsMap X s ≫ localSystemsMap X p₁))
        (Hom.points (localSystemsMap X q₁)) ∧
      AreNaturallyEquivalentOver (localSystems X B).proj
        (Hom.points (localSystemsMap X s ≫ localSystemsMap X p₂))
        (Hom.points (localSystemsMap X q₂)) ∧
      AreNaturallyEquivalentOver (localSystems X B).proj (Hom.points (𝟙 _))
        (Hom.points ((localSystemsMap X d ≫ localSystemsMap X s) ≫ localSystemsMap X p₁)) ∧
      AreNaturallyEquivalentOver (localSystems X B).proj (Hom.points (𝟙 _))
        (Hom.points ((localSystemsMap X d ≫ localSystemsMap X s) ≫ localSystemsMap X p₂)) := by
  obtain ⟨p₁, hp₁⟩ := exists_inducedMap hc₂ hc (FDComod.includeLeftBialgHom k Hd Hd)
  obtain ⟨p₂, hp₂⟩ := exists_inducedMap hc₂ hc (FDComod.includeRightBialgHom k Hd Hd)
  obtain ⟨s, hs⟩ := exists_inducedMap hc' hc₂
    (M.dualHom.comp (FDComod.includeLeftBialgHom k (Hd ⊗[k] Hd) _))
  have hds := Tori.isInducedClassifyingMap_comp hd hs
  have hB := SSet.leftFibrations.isCoCartesianFibration (localSystems X B).property
  have hd₁ := areNaturallyEquivalentOver_localSystemsMap_comp (X := X) hc hc
    (fun a => (M.diagonal_apply a 1 1).trans (by simp)) hds hp₁ (isInducedClassifyingMap_id _)
  have hd₂ := areNaturallyEquivalentOver_localSystemsMap_comp (X := X) hc hc
    (fun a => (M.diagonal_apply 1 a 1).trans (by simp)) hds hp₂ (isInducedClassifyingMap_id _)
  rw [localSystemsMap_comp, localSystemsMap_id] at hd₁ hd₂
  exact ⟨s, p₁, p₂, hs, hp₁, hp₂,
    areNaturallyEquivalentOver_localSystemsMap_comp hc' hc (fun a => (M.fst_apply a).symm) hs hp₁
      h₁,
    areNaturallyEquivalentOver_localSystemsMap_comp hc' hc (fun a => (M.snd_apply a).symm) hs hp₂
      h₂,
    areNaturallyEquivalentOver_symm hB hd₁, areNaturallyEquivalentOver_symm hB hd₂⟩

/-- **The diagonal** of the dual group of a doubled group is trivial in the dual of the torus. -/
theorem areNaturallyEquivalentOver_diagonal {d : B ⟶ B'}
    (hd : IsInducedClassifyingMap M.diagonal c c' d) {BT : Prestack k}
    {cT : classifyingPoints k (AddMonoidAlgebra k (Module.Dual ℤ Z)) ⟶ BT.obj}
    (hT : IsClassifyingStack k _ cT) {κ κ₀ : B' ⟶ BT}
    (hκ : IsInducedClassifyingMap
      (M.dualHom.comp (FDComod.includeRightBialgHom k (Hd ⊗[k] Hd) _)) c' cT κ)
    (hκ₀ : IsInducedClassifyingMap
      ((Bialgebra.unitBialgHom k Hd').comp (Bialgebra.counitBialgHom k _)) c' cT κ₀) :
    AreNaturallyEquivalentOver (localSystems X BT).proj
      (Hom.points (localSystemsMap X d ≫ localSystemsMap X κ))
      (Hom.points (localSystemsMap X d ≫ localSystemsMap X κ₀)) := by
  rw [← localSystemsMap_comp X d κ₀]
  refine areNaturallyEquivalentOver_localSystemsMap_comp hc hT (fun a => ?_) hd hκ
    (Tori.isInducedClassifyingMap_comp hd hκ₀)
  refine (M.diagonal_apply 1 1 a).trans ?_
  rw [mul_one, ← Algebra.algebraMap_eq_smul_one]
  exact (AlgHomClass.commutes M.diagonal _).symm

end SatakeTheory.MainEquivalence

end
