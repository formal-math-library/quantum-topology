/-
Composites of changes of the lower and of the upper circles.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.CircleGroups.Proofs.RelatedProducts
import Canon.Lemmas.RefinedNotions.SignedNaturality.CircleGroups.Proofs.SideCorners
import Canon.Lemmas.RefinedNotions.SignedNaturality.CircleGroups.Proofs.SideUniqueness
import Canon.Lemmas.RefinedNotions.SignedNaturality.Tops.Proofs.SideTops

/-!
# Composites of changes of circles

The families of a multi-diagram are lower and upper circles, and the lower ones count for the
twisted signs, the upper ones not.  Then two changes of the upper circles one after the other are
one change, likewise for the lower circles, and changes of the lower circles commute with changes of
the upper ones.

## Main results

* `RefinedNotions.SignedNaturality.comp_upper_of_isSideSetting`: two changes of the upper circles.
* `RefinedNotions.SignedNaturality.comp_lower_of_isSideSetting`: two changes of the lower circles.
* `RefinedNotions.SignedNaturality.comm_of_isSideSetting`: a change of the lower and one of the upper
  circles.
-/

open CategoryTheory Set HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality
open FurtherProofs.FloerNaturality
open scoped ENNReal

noncomputable section

namespace RefinedNotions.SignedNaturality

variable [Fact (1 ≤ (3 : ℝ≥0∞))]
  {N : ℕ} {D : MultiDiagram N} {m : Fin D.k} {Δ : MultiAnalyticData D} {i j l o : Fin N}
  {W : C(D.Surface, Circle)} {A : Set (Fin D.d → Circle → D.Surface)} {T T' : Set (Fin N)}
  {S : ∀ a b : Fin N, Set (D.Generator a b)} (H : IsSideSetting D m .hat T T' S)
  {P Q R V : D.PathOn}
include H

/-- **Two changes of the upper circles** are one change. -/
theorem comp_upper_of_isSideSetting (hi : i ∈ T) (hj : j ∈ T') (hl : l ∈ T') (ho : o ∈ T')
    (hjA : D.curve j ∉ A) (hlA : D.curve l ∉ A) (hoA : D.curve o ∉ A) {hij : i ≠ j} {hil : i ≠ l}
    {hio : i ≠ o} {hjl : j ≠ l} {hlo : l ≠ o} {hjo : j ≠ o} (hP : Δ.IsRegularPath 3 i j hij P)
    (hQ : Δ.IsRegularPath 3 i l hil Q) (hR : Δ.IsRegularPath 3 i o hio R)
    {φ : (((absoluteRule _ _).twist (classTwist W A)).pathComplex m P (S i j)).group ⟶
      (((absoluteRule _ _).twist (classTwist W A)).pathComplex m Q (S i l)).group}
    {ψ : (((absoluteRule _ _).twist (classTwist W A)).pathComplex m Q (S i l)).group ⟶
      (((absoluteRule _ _).twist (classTwist W A)).pathComplex m R (S i o)).group}
    {χ : (((absoluteRule _ _).twist (classTwist W A)).pathComplex m P (S i j)).group ⟶
      (((absoluteRule _ _).twist (classTwist W A)).pathComplex m R (S i o)).group}
    (hφ : ((absoluteRule _ _).twist (classTwist W A)).IsUpperHom Δ m hjl P Q φ)
    (hψ : ((absoluteRule _ _).twist (classTwist W A)).IsUpperHom Δ m hlo Q R ψ)
    (hχ : ((absoluteRule _ _).twist (classTwist W A)).IsUpperHom Δ m hjo P R χ) : φ ≫ ψ = χ :=
  have HH := H.halfUpper hi
  hφ.comp_eq (isLawful_twist_absoluteRule _ m)
    (isRectangleSetting_upper HH hj hl ho hjl hlo hjo (.inl (H.matches_upper hi hj hl hjl)))
    (isUpperCorner HH Δ hj ho hjo) ((hasTopProducts_twist_iff (iff_of_false hjA hlA)
      (iff_of_false hjA hoA)).2 ((hasTops_of_isSide D Δ m T' H.one H.upper).hasTopProducts hj hl ho
      hjl hlo hjo))
    hP hQ hR hψ hχ

/-- **Two changes of the lower circles** are one change. -/
theorem comp_lower_of_isSideSetting (hi : i ∈ T) (hj : j ∈ T) (hl : l ∈ T) (ho : o ∈ T')
    (hiA : D.curve i ∈ A) (hjA : D.curve j ∈ A) (hlA : D.curve l ∈ A) {hij : i ≠ j} {hil : i ≠ l}
    {hio : i ≠ o} {hjl : j ≠ l} {hlo : l ≠ o} {hjo : j ≠ o} (hP : Δ.IsRegularPath 3 l o hlo P)
    (hQ : Δ.IsRegularPath 3 j o hjo Q) (hR : Δ.IsRegularPath 3 i o hio R)
    {φ : (((absoluteRule _ _).twist (classTwist W A)).pathComplex m P (S l o)).group ⟶
      (((absoluteRule _ _).twist (classTwist W A)).pathComplex m Q (S j o)).group}
    {ψ : (((absoluteRule _ _).twist (classTwist W A)).pathComplex m Q (S j o)).group ⟶
      (((absoluteRule _ _).twist (classTwist W A)).pathComplex m R (S i o)).group}
    {χ : (((absoluteRule _ _).twist (classTwist W A)).pathComplex m P (S l o)).group ⟶
      (((absoluteRule _ _).twist (classTwist W A)).pathComplex m R (S i o)).group}
    (hφ : ((absoluteRule _ _).twist (classTwist W A)).IsLowerHom Δ m hjl P Q φ)
    (hψ : ((absoluteRule _ _).twist (classTwist W A)).IsLowerHom Δ m hij Q R ψ)
    (hχ : ((absoluteRule _ _).twist (classTwist W A)).IsLowerHom Δ m hil P R χ) : φ ≫ ψ = χ :=
  have HH := H.halfLower ho
  hφ.comp_eq (isLawful_twist_absoluteRule _ m)
    (isRectangleSetting_lower HH hi hj hl hij hjl hil (.inl (H.matches_lower hi hj ho hij)))
    (isProductSetting_torsionGenerators H.one Δ H.lower hi hj hl hij hjl hil)
    (isLowerCorner HH Δ hi hl hil) ((hasTopProducts_twist_iff (iff_of_true hiA hjA)
      (iff_of_true hiA hlA)).2 ((hasTops_of_isSide D Δ m T H.one H.lower).hasTopProducts hi hj hl
      hij hjl hil))
    hP hQ hR hψ hχ

/-- **Changes of the lower circles commute with changes of the upper ones.** -/
theorem comm_of_isSideSetting (hi : i ∈ T) (hj : j ∈ T) (hl : l ∈ T') (ho : o ∈ T')
    (hiA : D.curve i ∈ A) (hjA : D.curve j ∈ A) (hlA : D.curve l ∉ A) (hoA : D.curve o ∉ A)
    {hij : i ≠ j} {hil : i ≠ l} {hio : i ≠ o} {hjl : j ≠ l} {hlo : l ≠ o} {hjo : j ≠ o}
    (hP : Δ.IsRegularPath 3 j l hjl P) (hQ : Δ.IsRegularPath 3 i l hil Q)
    (hR : Δ.IsRegularPath 3 j o hjo R) (hV : Δ.IsRegularPath 3 i o hio V)
    {φ : (((absoluteRule _ _).twist (classTwist W A)).pathComplex m P (S j l)).group ⟶
      (((absoluteRule _ _).twist (classTwist W A)).pathComplex m Q (S i l)).group}
    {φ' : (((absoluteRule _ _).twist (classTwist W A)).pathComplex m R (S j o)).group ⟶
      (((absoluteRule _ _).twist (classTwist W A)).pathComplex m V (S i o)).group}
    {ψ : (((absoluteRule _ _).twist (classTwist W A)).pathComplex m P (S j l)).group ⟶
      (((absoluteRule _ _).twist (classTwist W A)).pathComplex m R (S j o)).group}
    {ψ' : (((absoluteRule _ _).twist (classTwist W A)).pathComplex m Q (S i l)).group ⟶
      (((absoluteRule _ _).twist (classTwist W A)).pathComplex m V (S i o)).group}
    (hφ : ((absoluteRule _ _).twist (classTwist W A)).IsLowerHom Δ m hij P Q φ)
    (hφ' : ((absoluteRule _ _).twist (classTwist W A)).IsLowerHom Δ m hij R V φ')
    (hψ : ((absoluteRule _ _).twist (classTwist W A)).IsUpperHom Δ m hlo P R ψ)
    (hψ' : ((absoluteRule _ _).twist (classTwist W A)).IsUpperHom Δ m hlo Q V ψ') :
    φ ≫ ψ' = ψ ≫ φ' := by
  obtain ⟨χ, χ', hχ, hχ', e⟩ := SignRule.exists_comp_eq_comp (isLawful_twist_absoluteRule _ m)
    (isRectangleSetting_outer H hi hj hl ho hij hlo) (isUpperCorner (H.halfUpper hi) Δ hl ho hlo)
    (isLowerCorner (H.halfLower ho) Δ hi hj hij) hP hQ hR hV hφ hψ
  rw [eq_upper_of_isSideSetting H hi hl ho hiA hlA hoA hQ hV hψ' hχ,
    eq_lower_of_isSideSetting H hi hj ho hiA hjA hoA hR hV hφ' hχ', e]

end RefinedNotions.SignedNaturality
