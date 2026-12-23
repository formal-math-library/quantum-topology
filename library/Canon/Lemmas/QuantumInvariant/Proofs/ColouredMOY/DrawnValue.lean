/-
The quantum invariant of a drawn link with framing zero, from the value of a sweep.
-/
import Canon.Bridge.Proofs.QuantumInvariant.ColouredMOY.CrossingProduct
import Canon.Lemmas.Homfly.ColumnColoured.Framing
import Canon.Lemmas.LinkPoly.ChebyshevFraming
import Canon.Lemmas.QuantumInvariant.Proofs.DiagramValue
import Canon.QuantumGroup.GlCartan

/-!
# The invariant of a drawn link

The word of a sweep of a drawn diagram gives the quantum invariant of the link with the framing of
the plane.  The invariant for framing `0` differs from it by a power of the parameter in the framing
numbers.

## Main results

* `QuantumInvariant.IsKnotValue.scaledCasimir_glCartan`: the Casimir number of an exterior power.
* `GlFoam.DrawnSweep.isLinkValue_zero_iff`: the invariant for framing `0`.
* `GlFoam.DrawnSweep.isLinkValue_zero_iff_of_eq`: the same, for the value as a state sum.
-/

noncomputable section

open CategoryTheory MonoidalCategory TensorCat FoamCat QuantumGroup QuantumGroup.RestrictedUq
open Canon.SlicedTangle
open Published3.Links (CouponName slicedTangleEquiv)
open QuantumInvariant
open scoped Manifold

/-- **The Casimir number of an exterior power** of the vector representation of `gl_N`. -/
theorem QuantumInvariant.IsKnotValue.scaledCasimir_glCartan {N a : ℕ} (hN : 0 < N) (ha : a ≤ N) :
    IsKnotValue.scaledCasimir (glCartan N) (fun j => if (j : ℕ) + 1 = a then 1 else 0) =
      a * (N - a) * (N + 1) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  have h := Homfly.ColumnColoured.scaledCasimir_column (n := n) (r := a) ha
  simp only [Homfly.ColumnColoured.rowLen_column] at h
  have hw : (fun i : Fin n => (((if (i : ℕ) < a then 1 else 0 : ℕ) : ℤ) -
      ((if (i : ℕ) + 1 < a then 1 else 0 : ℕ) : ℤ))) =
      fun j : Fin n => if (j : ℕ) + 1 = a then 1 else 0 := by
    funext i
    split_ifs <;> omega
  rw [hw] at h
  refine (eq_sub_of_add_eq h).trans ?_
  push_cast
  ring

namespace GlFoam.DrawnSweep

variable {n : ℕ} {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
  {D : DrawnDiagram} {h : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)} {S : HalfTimes D L h} (X : DrawnSweep S)

universe v u

/-- A link diagram has no coupons. -/
local instance {κ : Type*} : IsEmpty (CouponName (NoCoupon κ)) := ⟨fun k => k.2.2.elim⟩

variable {I : Type v} [Fintype I] [DecidableEq I] {C : CartanDatum I} [Fact C.IsFiniteType]
  {k : Type u} [Field k] [Algebra ℚ k] {s : kˣ}
  [BraidedCategory (typeOne C (s ^ C.index)).FullSubcategory]
  {θ : 𝟭 (typeOne C (s ^ C.index)).FullSubcategory ≅ 𝟭 (typeOne C (s ^ C.index)).FullSubcategory}

/-- **The quantum invariant of a drawn link with framing `0`** is the value of the word of a sweep,
up to the power of the parameter for the framing of the plane. -/
theorem isLinkValue_zero_iff (hθ : IsRibbon θ) (hs : ¬ IsOfFinOrder s) {w₀ : List I}
    (hw₀ : C.IsLongestWord w₀)
    (hβ : ∀ X Y : (typeOne C (s ^ C.index)).FullSubcategory,
      (β_ X Y).hom.hom.1 = RestrictedUq.braiding C s X.obj.ρ Y.obj.ρ w₀)
    (hθ' : ∀ X : (typeOne C (s ^ C.index)).FullSubcategory,
      (θ.hom.app X).hom.1 = RestrictedUq.twist C s X.obj.ρ w₀)
    (hD : Draws D L h) (himm : ∀ i t, deriv (L.toPeriodOne.shadow i) t ≠ 0)
    {wt : Fin n → I → ℤ} (V : Fin n → (typeOne C (s ^ C.index)).FullSubcategory)
    (hV : ∀ i, (∃ v : (V i).obj.V, v ≠ 0 ∧ v ∈ weightSpace (V i).obj.ρ (wt i) ∧
      ∀ j, (V i).obj.ρ (E (RootDatum.rootLattice C) k (s ^ C.index) j 1) v = 0) ∧
        ∀ p : Submodule k (V i).obj.V, (∀ x, ∀ y ∈ p, (V i).obj.ρ x y ∈ p) → p = ⊥ ∨ p = ⊤)
    (x : k) :
    IsLinkValue C s ⟨L.toSphere, 0⟩ wt x ↔
      endScalar k ((slicedTangleEquiv ⟨X.word, X.steps.isPath⟩).linkValue θ V) =
        x * ((s ^ ∑ i : Fin n, (L.toPeriodOne.blackboard himm).framingNumber i *
          IsKnotValue.scaledCasimir C (wt i) : kˣ) : k) := by
  let G := L.toPeriodOne.blackboard himm
  have hG : HandleCalculus.SpatialModel ⟨L.toSphere, fun i => G.framingNumber i⟩ G
      (Equiv.refl (Fin n)) := by
    refine ⟨?_, fun _ => rfl⟩
    rw [show Knot.Link.ofPeriodOne G.toLink (Equiv.refl (Fin n)) = L from
      Knot.Link.ofPeriodOne_toPeriodOne L]
    exact Knot.Link.IsotopicB.refl _
  have key := fun y => isLinkValue_iff_eq_linkValue hθ hs hw₀ hβ hθ'
    (X.isNumberedDiagram hD himm) hG V hV y
  have h0 := ((key _).2 rfl).of_framing 0
  have hprod : (∏ c, (s ^ IsKnotValue.scaledCasimir C (wt c)) ^ ((0 : Fin n → ℤ) c -
      G.framingNumber c) : kˣ) = (s ^ ∑ i : Fin n, G.framingNumber i *
        IsKnotValue.scaledCasimir C (wt i))⁻¹ := by
    rw [← LinkPoly.prod_zpow_eq_zpow_sum, ← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun c _ => ?_
    rw [← zpow_mul, ← zpow_neg, Pi.zero_apply, zero_sub, mul_neg, mul_comm]
  rw [hprod] at h0
  refine (show _ ↔ x = _ from ⟨fun h => h.unique h0, fun h => h ▸ h0⟩).trans
    ((Units.eq_inv_mul_iff_mul_eq _).trans ?_)
  rw [mul_comm]
  exact eq_comm

/-- **The quantum invariant with framing `0` and a state sum.**  Let the value of the word of a
sweep be a number times a product over the crossings of powers of the parameter in the colours,
whose exponents are the Casimir numbers on the diagonal.  The quantum invariant for framing `0` is
this number, up to powers of the parameter in the linking numbers. -/
theorem isLinkValue_zero_iff_of_eq (hθ : IsRibbon θ) (hs : ¬ IsOfFinOrder s) {w₀ : List I}
    (hw₀ : C.IsLongestWord w₀)
    (hβ : ∀ X Y : (typeOne C (s ^ C.index)).FullSubcategory,
      (β_ X Y).hom.hom.1 = RestrictedUq.braiding C s X.obj.ρ Y.obj.ρ w₀)
    (hθ' : ∀ X : (typeOne C (s ^ C.index)).FullSubcategory,
      (θ.hom.app X).hom.1 = RestrictedUq.twist C s X.obj.ρ w₀)
    (hD : Draws D L h) (himm : ∀ i t, deriv (L.toPeriodOne.shadow i) t ≠ 0)
    {wt : Fin n → I → ℤ} (V : Fin n → (typeOne C (s ^ C.index)).FullSubcategory)
    (hV : ∀ i, (∃ v : (V i).obj.V, v ≠ 0 ∧ v ∈ weightSpace (V i).obj.ρ (wt i) ∧
      ∀ j, (V i).obj.ρ (E (RootDatum.rootLattice C) k (s ^ C.index) j 1) v = 0) ∧
        ∀ p : Submodule k (V i).obj.V, (∀ x, ∀ y ∈ p, (V i).obj.ρ x y ∈ p) → p = ⊥ ∨ p = ⊤)
    {g : Fin n → Fin n → ℤ} (hg : ∀ i j, g i j = g j i)
    (hgd : ∀ i, g i i = IsKnotValue.scaledCasimir C (wt i)) {m : k}
    (hm : endScalar k ((slicedTangleEquiv ⟨X.word, X.steps.isPath⟩).linkValue θ V) =
      ((∏ c, s ^ (D.crossingSign c * g (S.comp (D.overEdge c)) (S.comp (D.underEdge c))) : kˣ) :
        k) * m) (x : k) :
    IsLinkValue C s ⟨L.toSphere, 0⟩ wt x ↔
      m = x * ∏ i, ∏ j,
        if i < j then ((s ^ (2 * L.linkingNumber i j * -g i j) : kˣ) : k) else 1 := by
  have hprod : (∏ i, ∏ j, if i < j then ((s ^ (2 * L.linkingNumber i j * -g i j) : kˣ) : k)
      else 1) = ((s ^ (∑ i, ∑ j, if i < j then 2 * (L.linkingNumber i j * g i j) else 0))⁻¹ :
        kˣ) := by
    rw [← zpow_neg, ← Finset.sum_neg_distrib, ← LinkPoly.prod_zpow_eq_zpow_sum, Units.coe_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib, ← LinkPoly.prod_zpow_eq_zpow_sum, Units.coe_prod]
    refine Finset.prod_congr rfl fun j _ => ?_
    split_ifs
    · rw [mul_neg, mul_assoc]
    · rw [neg_zero, zpow_zero, Units.val_one]
  rw [X.isLinkValue_zero_iff hθ hs hw₀ hβ hθ' hD himm V hV, hm, LinkPoly.prod_zpow_eq_zpow_sum,
    X.sum_crossings hD himm hg, hprod, zpow_add]
  simp only [← hgd]
  set A := s ^ ∑ i : Fin n, (L.toPeriodOne.blackboard himm).framingNumber i * g i i
  set B := s ^ ∑ i, ∑ j, if i < j then 2 * (L.linkingNumber i j * g i j) else 0
  rw [Units.val_mul, mul_assoc, mul_comm x, mul_comm x, Units.eq_inv_mul_iff_mul_eq]
  exact A.isUnit.mul_right_inj

end GlFoam.DrawnSweep
