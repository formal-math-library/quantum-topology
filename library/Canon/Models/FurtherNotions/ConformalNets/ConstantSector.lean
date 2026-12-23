/-
Sectors between constant defects of trivial nets.
-/
import Canon.Models.ConformalNet.ConstantDefect

/-!
# Bimodules as sectors

A constant defect between trivial nets has the same algebra on every interval around the defect
point. The sectors between two of them are the bimodules over their algebras.

## Main results

* `FurtherNotions.ConstantSector.upper_eq_of_map_eq`: elements of the algebras of two intervals that
  agree in that of an interval around both act alike.
* `FurtherNotions.ConstantSector.exists_toBimodule_eq`: every bimodule is that of a sector.
* `FurtherNotions.ConstantSector.exists_hom_eq`: every map of bimodules is an intertwiner of sectors.
-/

open ConformalNet VonNeumannAlgebra ConformalNet.Constant

noncomputable section

namespace FurtherNotions.ConstantSector

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar

section Union

variable {A B : Net} {D E : BicolouredNet A B}

/-- Elements of the algebras of two intervals around the upper defect point that agree in that of
an interval around both act alike. -/
theorem upper_eq_of_map_eq (H : Sector D E) {I I' K : BiInterval} (hI : I.IsUpper)
    (hI' : I'.IsUpper) (hK : K.IsUpper) (h₁ : K.lo ≤ I.lo) (h₂ : I.hi ≤ K.hi)
    (h₁' : K.lo ≤ I'.lo) (h₂' : I'.hi ≤ K.hi) {x : (D.alg I).Elements} {x' : (D.alg I').Elements}
    (h : D.map (BiInterval.Emb.incl h₁ h₂) x = D.map (BiInterval.Emb.incl h₁' h₂') x') :
    H.upper I hI x = H.upper I' hI' x' :=
  (H.upper_incl hI hK h₁ h₂ x).symm.trans
    ((congrArg _ h).trans (H.upper_incl hI' hK h₁' h₂' x'))

end Union

variable {M N : VonNeumannAlgCat.{0}} {hM : IsCommutative M} {hN : IsCommutative N}

/-- The interval from the lesser left end to the greater right end. -/
def hull (I I' : BiInterval) : BiInterval :=
  ⟨⟨min I.lo I'.lo, max I.hi I'.hi, (min_lt_of_left_lt I.lo_neg).trans
    (lt_max_of_lt_left I.hi_pos)⟩, min_lt_of_left_lt I.lo_neg, lt_max_of_lt_left I.hi_pos,
    I.positive⟩

/-- All intervals around the upper defect point act alike. -/
theorem upper_eq_upper (H : Sector (defect M hM) (defect N hN)) {I I' : BiInterval}
    (hI : I.IsUpper) (hI' : I'.IsUpper) (x : M.Elements) : H.upper I hI x = H.upper I' hI' x :=
  upper_eq_of_map_eq H (K := hull I I') hI hI'
    ⟨hI.1, lt_min hI.2.1 hI'.2.1, max_lt hI.2.2 hI'.2.2⟩ (min_le_left _ _) (le_max_left _ _)
    (min_le_right _ _) (le_max_right _ _) rfl

/-- All intervals around the lower defect point act alike. -/
theorem lower_eq_lower (H : Sector (defect M hM) (defect N hN)) {I I' : BiInterval}
    (hI : I.IsLower) (hI' : I'.IsLower) (x : N.Elements) : H.lower I hI x = H.lower I' hI' x := by
  have hK : (hull I I').IsLower := ⟨hI.1, lt_min hI.2.1 hI'.2.1, max_lt hI.2.2 hI'.2.2⟩
  exact (H.lower_incl hI hK (min_le_left _ _) (le_max_left _ _) x).symm.trans
    (H.lower_incl hI' hK (min_le_right _ _) (le_max_right _ _) x)

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- The scalars act in one way. -/
theorem scalar_hom_ext (π : scalarAlgebra.Elements →⋆ₐ[ℂ] (K →L[ℂ] K)) :
    π = ScalarBimodule.act K :=
  StarAlgHom.ext fun x => by
    obtain ⟨c, rfl⟩ := ScalarBimodule.isScalar x
    exact (map_smul π c 1).trans ((congrArg (c • ·) ((map_one π).trans
      (map_one (ScalarBimodule.act K)).symm)).trans (map_smul (ScalarBimodule.act K) c 1).symm)

/-- A right action of a commutative algebra as a left action. -/
def unopHom (hM : IsCommutative M) (π : M.Elements →⋆ₐ[ℂ] (K →L[ℂ] K)ᵐᵒᵖ) :
    M.Elements →⋆ₐ[ℂ] (K →L[ℂ] K) where
  toFun x := (π x).unop
  map_one' := by rw [map_one, MulOpposite.unop_one]
  map_mul' x y := by rw [hM, map_mul, MulOpposite.unop_mul]
  map_zero' := by rw [map_zero, MulOpposite.unop_zero]
  map_add' x y := by rw [map_add, MulOpposite.unop_add]
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one, map_smul, map_one, Algebra.algebraMap_eq_smul_one]
    rfl
  map_star' x := by rw [map_star, MulOpposite.unop_star]

variable (hM hN) in
/-- Every bimodule over two commutative algebras is that of a sector between their constant
defects. -/
theorem exists_toBimodule_eq (X : Bimodule M.alg N.alg) :
    ∃ H : Sector (defect M hM) (defect N hN), H.toBimodule = X :=
  ⟨sector hM hN X.space X.left (unopHom hN X.right) X.left_normal X.right_normal
    X.left_right_comm, rfl⟩

/-- Every map of bimodules is an intertwiner of sectors. -/
theorem exists_hom_eq {H K : Sector (defect M hM) (defect N hN)} (T : H.space →L[ℂ] K.space)
    (hl : ∀ x, T ∘L H.toBimodule.left x = K.toBimodule.left x ∘L T)
    (hr : ∀ x, T ∘L (H.toBimodule.right x).unop = (K.toBimodule.right x).unop ∘L T) :
    ∃ f : Sector.Hom H K, f.toCLM = T := by
  have hs : ∀ (π : scalarAlgebra.Elements →⋆ₐ[ℂ] (H.space →L[ℂ] H.space))
      (ρ : scalarAlgebra.Elements →⋆ₐ[ℂ] (K.space →L[ℂ] K.space)) x, T ∘L π x = ρ x ∘L T :=
    fun π ρ x => by
      rw [scalar_hom_ext π, scalar_hom_ext ρ]
      exact ContinuousLinearMap.ext fun v => map_smul T _ v
  exact ⟨⟨T, fun _ _ => hs _ _, fun _ _ => hs _ _,
    fun _ hI x => (congrArg (T ∘L ·) (upper_eq_upper H hI BiInterval.isUpper_standard x)).trans
      ((hl x).trans (congrArg (· ∘L T) (upper_eq_upper K BiInterval.isUpper_standard hI x))),
    fun _ hI x => (congrArg (T ∘L ·)
      (lower_eq_lower H hI BiInterval.isLower_standard_reverse x)).trans
      ((hr x).trans (congrArg (· ∘L T)
        (lower_eq_lower K BiInterval.isLower_standard_reverse hI x)))⟩, rfl⟩

end FurtherNotions.ConstantSector
