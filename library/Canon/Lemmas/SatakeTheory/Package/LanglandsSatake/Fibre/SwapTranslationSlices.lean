import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.LineParameter
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.SliceTranslation

/-!
# The translation exchanges the slices at opposite points

Over the line the translation by the coordinate, over the change of its sign, carries the slice at
`c` to the slice at `-c` through the translation by `c`.  So on holonomic modules it exchanges the
direct images from these slices, compatibly with classes; at the origin the translation is the
identity.

## Main results

* `LanglandsSatake.latticeTranslation_zero`: the translation by `0`.
* `LanglandsSatake.exists_translation_slice_exchange`: the exchange.
-/

noncomputable section

universe w u

open AlgebraicGeometry CategoryTheory Limits DerivedGeometry ClassicalLanglands
  ClassicalLanglands.ProperComparison SatakePackage.ClassicalLanglands.ProperComparison
  LanglandsStatement Abelian

open scoped Polynomial

open Polynomial (X C)

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

attribute [local instance] SheafOfModules.hasExt

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] (ρ : MatrixRealisation k H) (b : ℕ)

/-- The translation of the lattices by `c`. -/
abbrev latticeTranslation (c : k) : ρ.latticeAmbient b k ⟶ ρ.latticeAmbient b k :=
  ρ.linearTranslation b (fun j => slotTranslation ρ b c j) (slotTranslation_rightInverse ρ b c)

/-- The translation by the coordinate, over the change of its sign. -/
abbrev lineProductTranslation :
    ρ.latticeAmbient b k ⨯ baseOver k k[X] ⟶ ρ.latticeAmbient b k ⨯ baseOver k k[X] :=
  (productTranslation ρ b lineInvolution_comp_self lineInvolution_X).hom

/-- The direct image from the slice at `c`. -/
abbrev lineSliceImage [CharZero k] [Algebra.Smooth k k[X]] [Smooth (ρ.latticeAmbient b k).hom]
    [Smooth (ρ.latticeAmbient b k ⨯ baseOver k k[X]).hom] (c : k) :
    SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient b k)) ⥤
      SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient b k ⨯ baseOver k k[X])) :=
  sliceImage prod.fst (parameterFunction (ρ.latticeAmbient b k) (X - C c : k[X]))

/-- The translation by any scalar is an automorphism. -/
theorem isIso_latticeTranslation (c : k) : IsIso (latticeTranslation ρ b c).left := by
  obtain ⟨t, _, ht, -⟩ := exists_translation_shear ρ b lineInvolution_comp_self lineInvolution_X
    (Polynomial.aeval c)
  have h : t.hom = latticeTranslation ρ b c := by
    rw [ht]
    simp only [latticeTranslation, Polynomial.aeval_X]
  rw [← h]
  infer_instance

/-- **The translation by zero is the identity.** -/
theorem latticeTranslation_zero : latticeTranslation ρ b 0 = 𝟙 _ := by
  let ε : k[X] →ₐ[k] k := Polynomial.aeval (0 : k)
  have hε : ε.comp (lineInvolution k) = ε := Polynomial.algHom_ext (by simp [ε, lineInvolution])
  have h0 : ε X = 0 := Polynomial.aeval_X _
  have h :=
    (rationalSlice_productTranslation ρ b lineInvolution_comp_self lineInvolution_X ε).symm.trans
    (rationalSlice_productTranslation_eq_self ρ b lineInvolution_comp_self lineInvolution_X h0 hε)
  rw [hε] at h
  have h' := congrArg (fun f => f ≫ prod.fst) h
  simp only [rationalSlice, prod.comp_lift] at h'
  erw [prod.lift_fst, prod.lift_fst, Category.comp_id] at h'
  rw [← h']
  simp only [latticeTranslation, h0]

variable [IsAlgClosed k] [CharZero k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  {P : HolonomicPreservation.{w} k} (I : HolonomicInputs P) [Algebra.Smooth k k[X]]
  (c : k)
  [Smooth (ρ.latticeAmbient b k).hom] [Smooth (ρ.latticeAmbient b k ⨯ baseOver k k[X]).hom]

variable [(lineSliceImage ρ b c).Additive] [PreservesFiniteLimits (lineSliceImage ρ b c)]
  [PreservesFiniteColimits (lineSliceImage ρ b c)] [(lineSliceImage ρ b (-c)).Additive]
  [PreservesFiniteLimits (lineSliceImage ρ b (-c))]
  [PreservesFiniteColimits (lineSliceImage ρ b (-c))]
  [(modulePullback (lineProductTranslation ρ b)).Additive]
  [PreservesFiniteLimits (modulePullback (lineProductTranslation ρ b))]
  [PreservesFiniteColimits (modulePullback (lineProductTranslation ρ b))]
  [(modulePullback (latticeTranslation ρ b c)).Additive]
  [PreservesFiniteLimits (modulePullback (latticeTranslation ρ b c))]
  [PreservesFiniteColimits (modulePullback (latticeTranslation ρ b c))]

include I in
/-- **The translation exchanges the slices at `c` and `-c`** on holonomic modules, compatibly with
classes. -/
theorem exists_translation_slice_exchange :
    ∃ γ : ∀ M, IsHolonomicDModule M →
        ((modulePullback (lineProductTranslation ρ b)).obj ((lineSliceImage ρ b (-c)).obj M) ≅
        (lineSliceImage ρ b c).obj ((modulePullback (latticeTranslation ρ b c)).obj M)),
      ∀ {M N : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient b k))}
        (hM : IsHolonomicDModule M) (hN : IsHolonomicDModule N) (n : ℕ) (y : Ext M N n),
        ((y.mapExactFunctor (lineSliceImage ρ b (-c))).mapExactFunctor
            (modulePullback (lineProductTranslation ρ b))).comp
            (Ext.mk₀ (γ N hN).hom) (add_zero n) =
          (Ext.mk₀ (γ M hM).hom).comp ((y.mapExactFunctor
            (modulePullback (latticeTranslation ρ b c))).mapExactFunctor (lineSliceImage ρ b c))
            (zero_add n) := by
  let ε : @AlgHom k k[X] k CommRing.toCommSemiring _ _ _ _ := Polynomial.aeval c
  obtain ⟨t, h, ht, hτ, hh, hhs⟩ :=
    exists_translation_shear ρ b lineInvolution_comp_self lineInvolution_X ε
  have htc : t.hom = latticeTranslation ρ b c := by
    rw [ht]
    simp only [latticeTranslation, ε, Polynomial.aeval_X]
  rw [htc] at hτ
  have := isIso_latticeTranslation ρ b c
  have hr : (prod.map (latticeTranslation ρ b c) (baseMap k (lineInvolution k))).left.appTop
      (parameterFunction (ρ.latticeAmbient b k) (X - C (-c) : k[X])) =
        -parameterFunction (ρ.latticeAmbient b k) (X - C c : k[X]) := by
    rw [appTop_parameterFunction (lineInvolution k) _ (prod.map_snd _ _)]
    rw [show lineInvolution k (X - C (-c) : k[X]) = -(X - C c) by simp [lineInvolution]; ring]
    simp only [parameterFunction, map_neg]
  have : IsIso h.hom.left := inferInstance
  have : Smooth h.hom.left := inferInstance
  have := preservesFiniteLimits_transferPullback h.hom
  have := preservesFiniteColimits_transferPullback h.hom
  exact exists_sliceImage_exchange I ε (r := (X - C c : k[X])) (by simp [ε])
    (fun φ hφ => Polynomial.algHom_ext (by
      simpa [ε, sub_eq_zero, Polynomial.C_eq_algebraMap] using hφ))
    (smoothOfRelativeDimension_line k) (Y := ρ.latticeAmbient b k) (ambientVariety ρ b) rfl
    (lineProductTranslation ρ b) h.hom
    (prod.map (latticeTranslation ρ b c) (baseMap k (lineInvolution k))) hτ.symm hh hhs
    (latticeTranslation ρ b c) (prod.map_fst _ _) hr (F := lineSliceImage ρ b c)
    (F' := lineSliceImage ρ b (-c)) rfl rfl

end SatakePackage.LanglandsSatake

end
