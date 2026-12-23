import Canon.Lemmas.MainEquivalence.Punctured.Proofs.FiniteOrder
import Canon.Lemmas.MainEquivalence.Quotients.Proofs.FiniteOrder
import Canon.Lemmas.MainEquivalence.Zeros.Proofs.UniversalSectionZeros
import Canon.Lemmas.MainEquivalence.Zeros.Proofs.ZerosClasses

/-!
# Classes that are products over the zeros of the universal section

Let a line have a universal section, with at least two coordinates. Where the section is not zero, a
class of crystals that is a product over the ordered zeros of the section, up to finite order, comes
from the line. It is the value of a class of crystals on the stack of lines, up to finite order.

## Main results

* `MainEquivalence.SectionOfLine.HasZeros.pullbackClass_mul_pow_eq_one`: classes at the zeros.
* `MainEquivalence.IsSectionCoordinates.exists_inverseClass_eq`: the class comes from the line.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry Opposite ClassicalLanglands
open LanglandsTheory.BunPicard DerivedGeometry SatakeTheory.MainEquivalence
open SatakeTheory.Tori (entryPoint)
open DerivedGeometry.Prestack (schemeDeRham SheafClasses pullbackClass)

namespace MainEquivalence

/-- Units that agree on an image, up to a power. -/
theorem map_mul_pow_eq_one {R S T : Type*} [CommMonoid R] [CommMonoid S] [CommMonoid T] (a : S →* T)
    (b : R →* S) (c : R →* T) (u : Rˣ) {w : S} {r : ℕ} (h : a w ^ r = c u.val ^ r)
    (h' : a (b (u⁻¹).val) = c (u⁻¹).val) : a ((w * b (u⁻¹).val) ^ r) = 1 := by
  rw [map_pow, map_mul, mul_pow, h, h', ← mul_pow, ← map_mul, u.mul_inv, map_one, one_pow]

/-- Images of products with a unit. -/
theorem exists_units_eq_map {R S : Type*} [CommMonoid R] [Monoid S] (b : R →* S) (u : Rˣ) {w : S}
    {c : R} {m : ℕ} (hm : m ≠ 0) (hc : c ^ m = 1) (h : w * b (u⁻¹).val = b c) :
    ∃ v : Rˣ, (v.val * (u⁻¹).val) ^ m = 1 ∧ w = b v.val := by
  refine ⟨(IsUnit.of_pow_eq_one hc hm).unit * u, ?_, ?_⟩
  · rw [Units.val_mul, IsUnit.unit_spec, mul_assoc, u.mul_inv, mul_one, hc]
  · rw [Units.val_mul, IsUnit.unit_spec, map_mul, ← h, mul_assoc, ← map_mul, u.inv_mul, map_one,
      mul_one]

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X T : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {ℓ v : BunPoint X (lineUnits k)} (m : ℓ ⟶ v)
  {s : SectionOfLine v.torsor} {ι : Type u} [Fintype ι] {y : ι → (T ⟶ X)}
  {l₀ : SheafClasses ((schemeDeRham k).obj X)}
  {E : (SheafClasses (bunStack X (lineUnits k)).deRham)ˣ}
  (hE : pullbackClass (divisorOfTuple X ι) E.val = ∏ i, pullbackClass (entryPoint X i) l₀)

include hE

/-- **Classes that are products over the zeros** are trivial there after a twist by a class of
crystals on the stack of lines. -/
theorem SectionOfLine.HasZeros.pullbackClass_mul_pow_eq_one {S : Over (Spec (CommRingCat.of k))}
    {f : S ⟶ (algSpec (.of k)).obj (op v.algebra)} {p : T ⟶ S}
    (hy : ((s.pullback (X ◁ f)).pullback (X ◁ p)).HasZeros y)
    {w : SheafClasses ((schemeDeRham k).obj S)} {r : ℕ}
    (hw : pullbackClass ((schemeDeRham k).map p) w ^ r =
      (∏ i, pullbackClass ((schemeDeRham k).map (y i)) l₀) ^ r) :
    pullbackClass ((schemeDeRham k).map p) ((w * pullbackClass ((schemeDeRham k).map
      (f ≫ (algSpec (.of k)).map m.map.op)) (restrictClass ℓ (E⁻¹).val)) ^ r) = 1 := by
  let g := (algSpec (.of k)).map m.map.op
  let u := Units.map (restrictClass ℓ) E
  have h₀ := (SectionOfLine.hasZeros_pullback_comp.1 hy).pullbackClass_eq_prod m hE
  exact map_mul_pow_eq_one (inverseClass p) (inverseClass (f ≫ g)) (inverseClass ((p ≫ f) ≫ g)) u
    (hw.trans (congrArg (· ^ r) h₀.symm)) ((inverseClass_comp p (f ≫ g) _).symm.trans
      (congrArg (fun h => inverseClass h (u⁻¹).val) (Category.assoc p f g).symm))

/-- **A class that is a product over the ordered zeros of the universal section comes from the
line.** -/
theorem IsSectionCoordinates.exists_inverseClass_eq
    [∀ (R : Type u) [CommRing R] [Algebra k R],
      HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
    [IsDomain ℓ.algebra] [Algebra.Smooth k ℓ.algebra] {n : ℕ} {x : Fin n → v.algebra}
    (hx : IsSectionCoordinates m s x) (hn : 2 ≤ n)
    {p : T ⟶ (algSpec (.of k)).obj (op (.of k (UnimodularCover x)))}
    {a : Equiv.Perm ι → (T ⟶ T)} (o : (s.pullback (X ◁ unimodularMap x)).IsOrderedZeros p y a)
    {w : SheafClasses ((schemeDeRham k).obj
      ((algSpec (.of k)).obj (op (.of k (UnimodularCover x)))))}
    {r : ℕ} (hr : r ≠ 0) (hw : pullbackClass ((schemeDeRham k).map p) w ^ r =
      (∏ i, pullbackClass ((schemeDeRham k).map (y i)) l₀) ^ r) :
    ∃ w₀ : (SheafClasses (LanglandsStatement.schemeDeRham
        ((algSpec (.of k)).obj (op ℓ.algebra))))ˣ,
      (∃ m ≠ 0, (w₀.val * restrictClass ℓ (E⁻¹).val) ^ m = 1) ∧
      w = inverseClass (unimodularMap x ≫ (algSpec (.of k)).map m.map.op) w₀.val := by
  have : Algebra.Smooth k v.algebra := hx.isFreeExtension.smooth_of_smooth
  have : Algebra.Smooth k (UnimodularCover x) := Algebra.Smooth.comp k v.algebra (UnimodularCover x)
  have h₂ := SectionOfLine.IsOrderedZeros.exists_pow_eq_one (A := .of k (UnimodularCover x)) o
    (o.hasZeros.pullbackClass_mul_pow_eq_one m hE hw)
  obtain ⟨d, hd, h₂⟩ := h₂
  rw [← pow_mul] at h₂
  obtain ⟨c₀, hc₀, h₃⟩ :=
    MainEquivalence.exists_inverseClass_eq hx.isFreeExtension hn (mul_ne_zero hr hd) h₂
  let u := Units.map (restrictClass ℓ) E
  obtain ⟨v, hv, hv'⟩ := exists_units_eq_map (inverseClass _) u (mul_ne_zero hr hd) hc₀ h₃
  exact ⟨v, ⟨_, mul_ne_zero hr hd, hv⟩, hv'⟩

end MainEquivalence

end
