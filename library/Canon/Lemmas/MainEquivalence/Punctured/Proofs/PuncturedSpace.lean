import Canon.Lemmas.MainEquivalence.Punctured.HomologyMaps
import Canon.Lemmas.MainEquivalence.Punctured.Proofs.CoverDevissage
import Canon.Lemmas.MainEquivalence.Reducible.Codimension

/-!
# Restriction of crystals to a punctured space

Let `f₁, …, fₙ` be functions on a smooth affine scheme that are a regular sequence, in all powers,
on the cohomology of a complex `M` of modules over the operators in degrees `≥ 0`. Maps to `M` from
a complex in degrees `≤ b` can be read where not all `fᵢ` vanish, in cohomological degrees less than
`n - 1 - b`. This open set is replaced by the affine scheme over it where the `fᵢ` have a
combination equal to one.

## Main results

* `SatakeTheory.MainEquivalence.bijective_map_unimodularCover`
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry Limits Pretriangulated Triangulated
open RingTheory.Sequence SatakeTheory.CoarseFunctor.Joint

namespace SatakeTheory.MainEquivalence

attribute [local instance] SmoothCrystals.functionsModule

variable {k A : Type u} [Field k] [CommRing A] [Algebra k A]

/-- Sequences that are regular in all powers on a module over the operators are so on isomorphic
modules. -/
theorem isPowerRegular_of_iso {N N' : ModuleCat.{u} (differentialOperators k A)} (e : N ≅ N')
    {fs : List A} (h : IsPowerRegular N fs) : IsPowerRegular N' fs := fun gs hgs =>
  (LinearEquiv.isWeaklyRegular_congr (LinearEquiv.ofBijective (SmoothCrystals.functionsMap e.hom)
    ((ConcreteCategory.isIso_iff_bijective e.hom).1 inferInstance)) gs).1 (h gs hgs)

variable [Algebra.Smooth k A]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {n : ℕ} {f : Fin n → A}

/-- **Complexes supported where all functions vanish**: they have no maps to a complex on which the
functions are regular, in low degrees. -/
theorem eq_zero_of_isZero_restrictAway
    {M K : DerivedCategory (ModuleCat.{u} (differentialOperators k A))} {a : ℤ} (hMa : M.IsGE a)
    (hM : ∀ i, IsPowerRegular ((DerivedCategory.homologyFunctor
      (ModuleCat.{u} (differentialOperators k A)) i).obj M) (List.ofFn f))
    (hK : K.IsLE (a + n - 1)) (hK₀ : ∀ i, IsZero ((restrictAway (f i)).obj K)) (φ : K ⟶ M) :
    φ = 0 := by
  refine DerivedCategory.eq_zero_of_homology hK hMa (fun i hi hi' ψ => ?_) φ
  let S := DerivedCategory.singleFunctors (ModuleCat.{u} (differentialOperators k A))
  let e := (S.shiftIso i 0 i (by lia)).app ((DerivedCategory.homologyFunctor _ i).obj M)
  have h : ψ⟦i⟧' ≫ e.hom = 0 := by
    refine eq_zero_of_isPowerRegular (hM i) (K := K⟦i⟧) ?_ (fun g hg m => ?_) _
    · rw [List.length_ofFn]
      have := DerivedCategory.TStructure.t.isLE_shift K (a + n - 1) i (a + n - 1 - i) (by lia)
      exact DerivedCategory.TStructure.t.isLE_of_le _ (a + n - 1 - i) _ (by lia)
    · obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hg
      exact (isZero_restrictAway_iff _ _).1 (((shiftFunctor _ i).map_isZero (hK₀ j)).of_iso
        (((restrictAway (f j)).commShiftIso i).app K)) m
  refine (shiftFunctor _ i).map_injective ((cancel_mono e.hom).1 (h.trans ?_))
  rw [Functor.map_zero, zero_comp]

variable [CharZero k]

/-- **The part with supports where all functions vanish** of a complex on which they are regular is
in high degrees. -/
theorem exists_localTriangle
    {M : DerivedCategory (ModuleCat.{u} (differentialOperators k A))} {a : ℤ} (hMa : M.IsGE a)
    (hM : ∀ i, IsPowerRegular ((DerivedCategory.homologyFunctor
      (ModuleCat.{u} (differentialOperators k A)) i).obj M) (List.ofFn f)) :
    ∃ (T L : DerivedCategory (ModuleCat.{u} (differentialOperators k A))) (φ : T ⟶ M) (g : M ⟶ L)
      (h : L ⟶ T⟦(1 : ℤ)⟧), Triangle.mk φ g h ∈ distTriang _ ∧ T.IsGE (a + n) ∧
        IsZero ((coverPullback f).obj T) ∧ IsIso ((directImageAdjunction
          (IsScalarTower.toAlgHom k A (UnimodularCover f))).unit.app L) := by
  obtain ⟨T, φ, ⟨L, g, h, hT, hL⟩, hT₀⟩ := exists_trW_cover f M
  have hL' : IsIso ((directImageAdjunction
    (IsScalarTower.toAlgHom k A (UnimodularCover f))).unit.app L) := hL
  refine ⟨T, L, φ, g, h, hT, ?_, isZero_coverPullback hT₀, hL⟩
  -- the part in low degrees
  obtain ⟨P, R, hP, hR, p, q, r, hPT⟩ :=
    DerivedCategory.TStructure.t.exists_triangle T (a + n - 1) (a + n) (by lia)
  have hP : P.IsLE (a + n - 1) := ⟨hP⟩
  have hR : R.IsGE (a + n) := ⟨hR⟩
  have iso (m : ℤ) (hm : m < a + n) : IsIso ((DerivedCategory.homologyFunctor _ m).map p) :=
    DerivedCategory.isIso_homologyMap_mor₁ hPT m
      (DerivedCategory.isZero_of_isGE R (a + n) (m - 1) (by lia))
      (DerivedCategory.isZero_of_isGE R (a + n) m (by lia))
  have hP₀ (i : Fin n) : IsZero ((restrictAway (f i)).obj P) := by
    refine (isZero_restrictAway_iff _ _).2 fun m => ?_
    by_cases hm : m < a + n
    · have := iso m hm
      exact ((isZero_restrictAway_iff _ _).1 (hT₀ i) m).of_iso
        (Functor.mapIso _ (asIso ((DerivedCategory.homologyFunctor _ m).map p)))
    · exact Functor.map_isZero _ (DerivedCategory.isZero_of_isLE P (a + n - 1) m (by lia))
  have hp : p = 0 := by
    refine eq_zero_of_distinguished hT
      (eq_zero_of_isZero_restrictAway hMa hM hP hP₀) (fun ψ => ?_) p
    refine ((directImageAdjunction (IsScalarTower.toAlgHom k A
      (UnimodularCover f))).bijective_map_of_isIso_unit_app _ L).1 (IsZero.eq_of_src ?_ _ _)
    exact ((shiftFunctor _ (1 : ℤ)).map_isZero (isZero_coverPullback hP₀)).of_iso
      (((coverPullback f).commShiftIso (1 : ℤ)).app _)
  refine (DerivedCategory.isGE_iff _ _).2 fun m hm => ?_
  have := iso m hm
  exact IsZero.of_epi_eq_zero ((DerivedCategory.homologyFunctor _ m).map p)
    (by rw [hp, Functor.map_zero])

/-- **Restriction to the punctured space**: maps to a complex in degrees `≥ 0`, on whose cohomology
the functions are regular in all powers, can be read on the cover in low degrees. -/
theorem bijective_map_unimodularCover (f : Fin n → A)
    {M K : DerivedCategory (ModuleCat.{u} (differentialOperators k A))} (hM₀ : M.IsGE 0)
    (hM : ∀ i, IsPowerRegular ((DerivedCategory.homologyFunctor
      (ModuleCat.{u} (differentialOperators k A)) i).obj M) (List.ofFn f)) {b j : ℤ}
    (hK : K.IsLE b) (hbj : b + j < n - 1) :
    Function.Bijective fun φ : K ⟶ M⟦j⟧ =>
      (derivedPullback (IsScalarTower.toAlgHom k A (UnimodularCover f))).map φ := by
  obtain ⟨T, L, φ, g, h, hT, hT', hT₀, hL⟩ := exists_localTriangle (f := f) (M := M⟦j⟧) (a := -j)
    (DerivedCategory.TStructure.t.isGE_shift M 0 j (-j) (by lia)) fun i =>
      isPowerRegular_of_iso (((DerivedCategory.homologyFunctor _ 0).shiftIso j i (j + i) rfl).app
        M).symm (hM (j + i))
  have h₁ : Function.Bijective fun ψ : K ⟶ M⟦j⟧ => ψ ≫ g := by
    refine ⟨fun ψ ψ' hψ => sub_eq_zero.1 ?_, fun ψ => ?_⟩
    · obtain ⟨θ, hθ⟩ := Triangle.coyoneda_exact₂ _ hT (ψ - ψ')
        ((Preadditive.sub_comp _ _ _).trans (sub_eq_zero.2 hψ))
      exact hθ.trans ((congrArg (· ≫ φ) (DerivedCategory.TStructure.t.zero (Y := T) θ b (-j + n)
        (by lia))).trans zero_comp)
    · have := DerivedCategory.TStructure.t.isGE_shift T (-j + n) 1 (-j + n - 1) (by lia)
      obtain ⟨θ, hθ⟩ := Triangle.coyoneda_exact₃ _ hT ψ
        (DerivedCategory.TStructure.t.zero (ψ ≫ h) b (-j + n - 1) (by lia))
      exact ⟨θ, hθ.symm⟩
  have h₂ := ((directImageAdjunction (IsScalarTower.toAlgHom k A
    (UnimodularCover f))).bijective_map_of_isIso_unit_app K L).comp h₁
  have : IsIso ((coverPullback f).map g) := (Triangle.isZero₁_iff_isIso₂ _
    ((coverPullback f).map_distinguished _ hT)).1 hT₀
  refine (Function.Bijective.of_comp_iff' ((isIso_iff_yoneda_map_bijective _).1 this _) _).1
    ((congrArg Function.Bijective (funext fun ψ => ?_)).mp h₂)
  exact (coverPullback f).map_comp ψ g

end SatakeTheory.MainEquivalence

end
