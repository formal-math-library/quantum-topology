import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.PinningPart2.CupTransfer.Correspond
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.PinningPart2.CupTransfer.CupValues
import Canon.Lemmas.SatakeTheory.PinningPart2.CupTransfer.GysinPart

/-!
# The Gysin map commutes with cup products of restricted classes

Let `g : X ⟶ Y` be a closed immersion of smooth proper varieties with fundamental class `γ` and let
the class `x` of `Z` be the restriction of the class `x'` of `Z'`. For a holonomic module living on
`Z`, the Gysin map carries a cup product with `x` to a cup product with `x'`.

## Main results

* `SatakeTheory.CupTransfer.isCupProduct_gysinMap`
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry DerivedGeometry
  ClassicalLanglands LanglandsStatement

namespace SatakePackage.SatakeTheory.CupTransfer

open _root_.SatakeTheory.CupTransfer

open SatakePackage

attribute [local instance] SheafOfModules.hasExt

variable {k : Type u} [Field k] [CharZero k] {X Y : Over (Spec (CommRingCat.of k))}
  [Smooth X.hom] [Smooth Y.hom]

/-- Cup products are cup products in each dimension. -/
theorem isCupProduct_iff [IsProper X.hom] {Z : Set X.left} {hZ : IsClosed Z} {a : ℕ}
    {x : Paired.closedCohomology X hZ a} {e : ℤ}
    {M : SheafOfModules.{u} (differentialOperatorSheaf X)} {h : (pointPushforward X e).obj M}
    {h' : (pointPushforward X (e + a)).obj M} :
    Paired.IsCupProduct x h h' ↔ ∀ n, IsCup (R := differentialOperatorSheaf X)
      (O := structureModuleOfDim X n) (M := M) (n := n) (a := a) hZ (x n) (e := e) (h n)
        (h' n) := by
  refine ⟨fun H n => ?_, fun H => funext fun n => (H n).eq⟩
  constructor
  exact congrFun H n

variable (g : X ⟶ Y) [PreservesFiniteLimits (pushforwardDModule g)]
  [PreservesFiniteColimits (pushforwardDModule g)] {d : ℕ}
  {γ : Ext (structureModule Y) ((pushforwardDModule g).obj (structureModule X)) d}

/-- The components of the Gysin map are pushed. -/
theorem isPushed_gysinMap {M : SheafOfModules.{u} (differentialOperatorSheaf X)} {e : ℤ} (n : ℕ)
    (z : (pointPushforward X e).obj M) :
    IsPushed (gysinClassPart γ (n + d) n) (show (d : ℤ) + (n + e) = ((n + d : ℕ) : ℤ) + e by
      push_cast; ring) (z n) (((gysinMap γ e).app M).hom z (n + d)) where
  zero := gysinMap_apply_eq_zero g z
  apply q hq := LanglandsSatake.gysinMap_apply_part g γ z n ⟨d + q, by omega⟩ ⟨q, hq⟩ rfl

variable [IsAlgClosed k] [IsProper X.hom] [IsProper Y.hom] [IsClosedImmersion g.left]
  {Z : Set X.left} {Z' : Set Y.left} (hZ : IsClosed Z) (hZ' : IsClosed Z')
  (hsub : ∀ x ∈ Z, g.left x ∈ Z')

include hsub in
/-- **The projection formula.** -/
theorem isCupProduct_gysinMap (hγ : IsFundamentalClass γ) {a : ℕ}
    {x : Paired.closedCohomology X hZ a}
    {x' : Paired.closedCohomology Y hZ' a} (hx : Restricts g hZ hZ' hsub γ x x')
    {M : SheafOfModules.{u} (differentialOperatorSheaf X)} (hM : IsHolonomicDModule M)
    (hMZ : ∀ z, z ∉ Z → IsZero ((SheafOfModules.stalkAb (differentialOperatorSheaf X) z).obj M))
    {e : ℤ} {h : (pointPushforward X e).obj M} {h' : (pointPushforward X (e + a)).obj M}
    (hh : Paired.IsCupProduct x h h') :
    Paired.IsCupProduct x' (((gysinMap γ e).app M).hom h)
        (((gysinMap γ (e + a)).app M).hom h') := by
  refine isCupProduct_iff.2 fun p => ?_
  by_cases hp : d ≤ p
  swap
  · exact isCup_of_eq_zero hZ' (gysinPart_apply_eq_zero (z := h) fun h => absurd h hp)
      (gysinPart_apply_eq_zero (z := h') fun h => absurd h hp)
  obtain ⟨n, rfl⟩ : ∃ n, p = n + d := ⟨p - d, by omega⟩
  have := isIso_restrictToClosed (M := M) hZ hMZ
  have := isIso_restrictToClosed (M := (pushforwardDModule g).obj M) hZ'
    fun _ hy => isZero_stalkAb_pushforward g hsub hMZ hZ' hy
  obtain ⟨_, _⟩ := exact_extendByZero Y hZ'
  exact (isCupProduct_iff.1 hh n).transfer hZ hZ' (isGysin_pushforward g hγ n)
    (fun i hi => hx.correspond n i hi) hM (isPushed_gysinMap g n h) (isPushed_gysinMap g n h')

end SatakePackage.SatakeTheory.CupTransfer

end
