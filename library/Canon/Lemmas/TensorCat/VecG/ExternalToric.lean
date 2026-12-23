/-
External products of pointed braided categories that are the toric code as monoidal categories.
-/
import Canon.Lemmas.DeligneProduct.ProductFunctor
import Canon.Lemmas.TensorCat.Equivalence.Tensor
import Canon.Lemmas.TensorCat.ProdBraided
import Canon.Lemmas.TensorCat.UnitHom
import Canon.Lemmas.TensorCat.VecG.External
import Canon.Lemmas.TensorCat.VecG.TwistedCenterEquivalence
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# The toric code with and without its braiding

Over the complex numbers, the vector spaces graded by `ℤ/2 × ℤ/2` carry the symmetric braiding
`1`, all of whose objects are transparent, and the braiding of the toric code, the Drinfeld
centre of the vector spaces graded by `ℤ/2`. As monoidal categories the two are the same, so the
external product of the symmetric one with the vector spaces is tensor equivalent to that centre
although its Müger centre is not trivial. So in the definition of Witt equivalence the braided
equivalence cannot be weakened to a tensor equivalence.

* `TensorCat.VecG.exists_external_of_isBraidedEquivalent`: braided equivalences of the factors
  with categories of graded vector spaces give a braided Deligne product functor.
* `TensorCat.VecG.isBraidedEquivalent_center_punit`, `TensorCat.VecG.isBraidedEquivalent_punit`:
  the graded vector spaces of the trivial group are their own centre and the vector spaces.
* `TensorCat.VecG.exists_toCocycle_eq_isBraidedEquivalent_external_toric`,
  `TensorCat.VecG.isTensorEquivalent_external_toric_left`,
  `TensorCat.VecG.isBraidedEquivalent_external_toric_right`: the two external products are the
  toric code.
* `TensorCat.VecG.not_hasTrivialMugerCenter_klein`: the symmetric factor has a non-trivial
  Müger centre.
-/

universe u v v₁ v₂ u₁ u₂

open CategoryTheory CategoryTheory.Limits MonoidalCategory groupCohomology

namespace TensorCat.VecG

section External

variable {k : Type u} [Field k] {G : Type v₁} [CommGroup G] {H : Type v₂} [CommGroup H]
  {C : Type u₁} [Category.{u} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [BraidedCategory C]
  {D : Type u₂} [Category.{u} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [BraidedCategory D]

/-- Braided equivalences of `C` and `D` with categories of graded vector spaces, followed by
the external product, exhibit the graded vector spaces of the product group as a braided
Deligne product of `C` and `D`. -/
theorem exists_external_of_isBraidedEquivalent (ζ : mulAbelianCocycles₃ G kˣ)
    (ζ' : mulAbelianCocycles₃ H kˣ)
    (hC : IsBraidedEquivalent k C (VecG k (mulAbelianCocycles₃.toCocycle ζ)))
    (hD : IsBraidedEquivalent k D (VecG k (mulAbelianCocycles₃.toCocycle ζ'))) :
    ∃ (T : C × D ⥤ VecG k (mulAbelianCocycles₃.toCocycle (mulAbelianCocycles₃.prod ζ ζ')))
      (_ : T.Monoidal), IsDeligneProduct k T ∧ IsProdBraided T := by
  obtain ⟨F, hFB, hF, hFE⟩ := hC
  obtain ⟨G, hGB, hG, hGE⟩ := hD
  have := hF.additive
  have := hF.linear
  have := hG.additive
  have := hG.linear
  exact ⟨F.prod G ⋙ external ζ ζ', inferInstance,
    (isDeligneProduct_external ζ ζ').prod_comp k F G,
    prod_braided_comp_braiding F G (external ζ ζ') (isProdBraided_external ζ ζ')⟩

end External

/-- The complex vector spaces graded by the trivial group are their own Drinfeld centre. -/
theorem isBraidedEquivalent_center_punit :
    IsBraidedEquivalent ℂ (DrinfeldCenter (VecG ℂ (1 : mulCocycles₃ PUnit.{1} ℂˣ)))
      (VecG ℂ (mulAbelianCocycles₃.toCocycle (1 : mulAbelianCocycles₃ PUnit.{1} ℂˣ))) := by
  have h := isBraidedEquivalent_drinfeldCenter_of_isTwistedPairing
    (k := ℂ) (σ := fun _ _ => 1)
    (CocycleHom.ofTrivial (ωH := (1 : mulCocycles₃ PUnit.{1} ℂˣ)) (MonoidHom.id PUnit.{1})
      fun _ _ _ => rfl)
    (isTwistedPairing_one (fun _ _ _ => (one_mul _).symm) fun _ _ _ => (one_mul _).symm)
    (by simp) (fun _ _ _ _ => rfl) (by simp)
  exact h.symm

/-- The vector spaces are the graded vector spaces of the trivial group, as braided
categories. -/
theorem isBraidedEquivalent_punit :
    IsBraidedEquivalent ℂ (FGModuleCat.{0} ℂ)
      (VecG ℂ (mulAbelianCocycles₃.toCocycle (1 : mulAbelianCocycles₃ PUnit.{1} ℂˣ))) := by
  refine (isBraidedEquivalent_fgModuleCat_of_unit (k := ℂ) ?_ fun X => ?_).symm
  · refine ⟨fun a b hab => ?_, fun f => ⟨mat f PUnit.unit PUnit.unit, ?_⟩⟩
    · have h := congrArg (fun t => mat t PUnit.unit PUnit.unit) hab
      simpa using h
    · apply hom_ext
      rintro ⟨⟩ ⟨⟩
      simp
  · let e := Fintype.equivFin X.ι
    refine ⟨Fintype.card X.ι, fun j => incl X (e.symm j), fun j => proj X (e.symm j), ?_⟩
    exact (e.symm.sum_comp fun i => proj X i ≫ incl X i).trans (proj_incl_total X)

/-- The abelian 3-cocycle of the toric code on `ℤ/2 × ℤ/2`. -/
noncomputable def centerToricCocycle : mulAbelianCocycles₃ (Multiplicative (ZMod 2 × ZMod 2)) ℂˣ :=
  IsTwistedPairing.abelianCocycle
    (φ := CocycleHom.ofTrivial (ωH := (1 : mulCocycles₃ _ ℂˣ)) toricProj fun _ _ _ => rfl)
    (σ := fun a u => toricPairing ℂ a u)
    (isTwistedPairing_one (fun a b u => by simp only [map_mul, MonoidHom.mul_apply])
      fun a u v => map_mul _ u v)

/-- The graded vector spaces of `ℤ/2 × ℤ/2` with the braiding of the toric code are the centre
of the vector spaces graded by `ℤ/2`. -/
theorem isBraidedEquivalent_centerToric :
    IsBraidedEquivalent ℂ (VecG ℂ (mulAbelianCocycles₃.toCocycle centerToricCocycle))
      (DrinfeldCenter (VecG ℂ (1 : mulCocycles₃ (Multiplicative (ZMod 2)) ℂˣ))) :=
  isBraidedEquivalent_drinfeldCenter_of_isTwistedPairing _ _ (by simp)
    (fun a b h₁ h₂ => toric_separated two_ne_zero a b h₁ h₂)
    (by simp)

/-- The external product of the symmetric vector spaces graded by `ℤ/2 × ℤ/2` with the vector
spaces has another braiding with which it is braided equivalent to the toric code. -/
theorem exists_toCocycle_eq_isBraidedEquivalent_external_toric :
    ∃ ζ : mulAbelianCocycles₃ (Multiplicative (ZMod 2 × ZMod 2) × PUnit.{1}) ℂˣ,
      mulAbelianCocycles₃.toCocycle ζ = mulAbelianCocycles₃.toCocycle (mulAbelianCocycles₃.prod
        (1 : mulAbelianCocycles₃ (Multiplicative (ZMod 2 × ZMod 2)) ℂˣ)
        (1 : mulAbelianCocycles₃ PUnit.{1} ℂˣ)) ∧
      IsBraidedEquivalent ℂ (VecG ℂ (mulAbelianCocycles₃.toCocycle ζ))
        (DrinfeldCenter (VecG ℂ (1 : mulCocycles₃ (Multiplicative (ZMod 2)) ℂˣ))) := by
  have hσ := isTwistedPairing_one (k := ℂ)
    (φ := CocycleHom.ofTrivial
      (ωH := mulAbelianCocycles₃.toCocycle (mulAbelianCocycles₃.prod
        (1 : mulAbelianCocycles₃ (Multiplicative (ZMod 2 × ZMod 2)) ℂˣ)
        (1 : mulAbelianCocycles₃ PUnit.{1} ℂˣ)))
      (toricProj.comp (MonoidHom.fst _ _)) fun _ _ _ => one_mul _)
    (σ := fun a u => toricPairing ℂ a.1 u)
    (fun a b u => by simp only [Prod.fst_mul, map_mul, MonoidHom.mul_apply])
    fun a u v => map_mul _ u v
  exact ⟨hσ.abelianCocycle, rfl,
    isBraidedEquivalent_drinfeldCenter_of_isTwistedPairing _ hσ (by simp)
      (fun a b h₁ h₂ => Prod.ext (toric_separated two_ne_zero a.1 b.1 h₁ h₂) rfl) (by simp)⟩

/-- The external product of the symmetric vector spaces graded by `ℤ/2 × ℤ/2` with the vector
spaces is tensor equivalent to the toric code. -/
theorem isTensorEquivalent_external_toric_left :
    IsTensorEquivalent ℂ
      (VecG ℂ (mulAbelianCocycles₃.toCocycle (mulAbelianCocycles₃.prod
        (1 : mulAbelianCocycles₃ (Multiplicative (ZMod 2 × ZMod 2)) ℂˣ)
        (1 : mulAbelianCocycles₃ PUnit.{1} ℂˣ))))
      (DrinfeldCenter (VecG ℂ (1 : mulCocycles₃ (Multiplicative (ZMod 2)) ℂˣ))) := by
  obtain ⟨ζ, hζ, h⟩ := exists_toCocycle_eq_isBraidedEquivalent_external_toric
  rw [← hζ]
  exact h.isTensorEquivalent

/-- The external product of the vector spaces with the braided vector spaces of the toric code
is braided equivalent to the toric code. -/
theorem isBraidedEquivalent_external_toric_right :
    IsBraidedEquivalent ℂ
      (VecG ℂ (mulAbelianCocycles₃.toCocycle (mulAbelianCocycles₃.prod
        (1 : mulAbelianCocycles₃ PUnit.{1} ℂˣ) centerToricCocycle)))
      (DrinfeldCenter (VecG ℂ (1 : mulCocycles₃ (Multiplicative (ZMod 2)) ℂˣ))) := by
  have hσ := isTwistedPairing_one (k := ℂ)
    (φ := CocycleHom.ofTrivial
      (ωH := mulAbelianCocycles₃.toCocycle (mulAbelianCocycles₃.prod
        (1 : mulAbelianCocycles₃ PUnit.{1} ℂˣ) centerToricCocycle))
      (toricProj.comp (MonoidHom.snd _ _)) fun _ _ _ => one_mul _)
    (σ := fun a u => toricPairing ℂ a.2 u)
    (fun a b u => by simp only [Prod.snd_mul, map_mul, MonoidHom.mul_apply])
    fun a u v => map_mul _ u v
  have h := isBraidedEquivalent_drinfeldCenter_of_isTwistedPairing _ hσ (by simp)
    (fun a b h₁ h₂ => Prod.ext rfl
      (toric_separated two_ne_zero a.2 b.2 h₁ h₂))
    (by simp)
  have he : hσ.abelianCocycle = mulAbelianCocycles₃.prod
      (1 : mulAbelianCocycles₃ PUnit.{1} ℂˣ) centerToricCocycle :=
    Subtype.ext (Prod.ext rfl (funext fun _ => funext fun _ => (one_mul _).symm))
  rw [he] at h
  exact h

/-- With the braiding `1`, the vector spaces graded by `ℤ/2 × ℤ/2` have a non-trivial Müger
centre. -/
theorem not_hasTrivialMugerCenter_klein :
    ¬ HasTrivialMugerCenter
      (VecG ℂ (mulAbelianCocycles₃.toCocycle
        (1 : mulAbelianCocycles₃ (Multiplicative (ZMod 2 × ZMod 2)) ℂˣ))) := by
  intro h
  let g : Multiplicative (ZMod 2 × ZMod 2) := Multiplicative.ofAdd (1, 0)
  let X : VecG ℂ (mulAbelianCocycles₃.toCocycle
      (1 : mulAbelianCocycles₃ (Multiplicative (ZMod 2 × ZMod 2)) ℂˣ)) := single ℂ _ g
  obtain ⟨n, b, ⟨hb⟩, ⟨e⟩⟩ := h X fun Y _ => by
    rw [Centralize, braiding_hom_eq, braiding_hom_eq, mono_comp_mono, id_eq_mono]
    exact mono_congr (fun _ => rfl) fun _ => one_mul _
  have hg : g ≠ 1 := by decide
  have hπ : ∀ j, e.hom ≫ b.π j = 0 := fun j => single_hom_eq_zero hg _
  have ht := IsBilimit.total hb
  have hid : 𝟙 X = 0 := by
    calc 𝟙 X = e.hom ≫ (∑ j, b.π j ≫ b.ι j) ≫ e.inv := by rw [ht]; simp
      _ = 0 := by simp [Preadditive.comp_sum, Preadditive.sum_comp, reassoc_of% hπ]
  exact id_single_ne_zero g hid

end TensorCat.VecG
