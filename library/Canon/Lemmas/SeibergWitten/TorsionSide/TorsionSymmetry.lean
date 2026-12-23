/-
The symmetry of the Alexander polynomial of a surgered manifold.
-/
import Canon.Alexander.NormalizedPolynomial
import Canon.Lemmas.Alexander.ConwayNormalized
import Canon.Lemmas.Alexander.FoxCrowell
import Canon.Lemmas.Alexander.ValueAtOne
import Canon.Lemmas.CWComplex.SemilocallySimplyConnected
import Canon.Lemmas.SeibergWitten.TorsionSide.TorsionMatch

/-!
# The symmetry of the Alexander polynomial of a surgered manifold

The Alexander polynomial of a braid is carried to itself by `t ↦ t⁻¹` up to a unit, and so are the
factors `t ^ a - 1` of the cores and of the cable of a surgery presentation.  So the numerator `Δ`
of the torsion `Δ / (t - 1)²` of the surgered manifold is symmetric up to a unit, and a symmetric
Alexander polynomial of a finite complex has a normalised multiple by a unit.

## Main results

* `Burau.associated_invert_of_torsion`: the symmetry.
* `Alexander.IsAlexanderPolynomial.exists_associated_isNormalizedAlexanderPolynomial`: the
  normalised polynomial.
-/

open GroupRing AddMonoidAlgebra
open scoped LaurentPolynomial
open LaurentPolynomial (T invert invert_T)

namespace Burau

/-- The Alexander polynomial of a braid is symmetric up to a unit. -/
theorem associated_invert_alexander {m : ℕ} (β : Braid.BraidGroup m) :
    Associated (invert (alexander β)) (alexander β) := by
  rcases Int.even_or_odd (((m - 1 : ℕ) : ℤ) -
    Multiplicative.toAdd (Braid.BraidGroup.exponentSum m β)) with h | h
  · rw [invert_alexander β h]
  · rw [invert_alexander_of_odd β h, ← neg_mul]
    exact associated_unit_mul_left _ _ (LaurentPolynomial.isUnit_T 1).neg

/-- The factor `t ^ a - 1` is symmetric up to a unit. -/
theorem associated_invert_T_sub_one (a : ℤ) :
    Associated (invert (T a - 1 : ℤ[T;T⁻¹])) (T a - 1) := by
  have h : invert (T a - 1 : ℤ[T;T⁻¹]) = -T (-a) * (T a - 1) := by
    rw [map_sub, map_one, invert_T, neg_mul, mul_sub, ← LaurentPolynomial.T_add, neg_add_cancel,
      LaurentPolynomial.T_zero, mul_one, neg_sub]
  rw [h]
  exact associated_unit_mul_left _ _ (LaurentPolynomial.isUnit_T _).neg

/-- **The symmetry of the numerator.**  Under the rules for the torsion of a surgery presentation
the polynomial `Δ` with `τM (t - 1)² = Δ` is symmetric up to a unit. -/
theorem associated_invert_of_torsion {K : Type*} [CommRing K]
    (θ : ℤ[T;T⁻¹] →+* K) (hθ : Function.Injective θ) {n : ℕ} [NeZero n] (β : Braid.BraidGroup n)
    {cores cable : List ℤ} (hl : ∀ a ∈ cores ++ cable, a ≠ 0) {Δ : ℤ[T;T⁻¹]} {τA τL τM : K}
    (hA : ∃ (ε : ℤˣ) (k : ℤ), τA * (θ (T 1) - 1) =
      ((ε : ℤ) : K) * θ (T k) * θ (alexander β))
    (hcable : ∃ (ε : ℤˣ) (k : ℤ),
      τA = ((ε : ℤ) : K) * θ (T k) * θ (listDenominator cable) * τL)
    (hsurg : ∃ (ε : ℤˣ) (k : ℤ),
      τM * θ (listDenominator cores) = ((ε : ℤ) : K) * θ (T k) * τL)
    (hM : ∃ (ε : ℤˣ) (k : ℤ), τM * (θ (T 1) - 1) ^ 2 = ((ε : ℤ) : K) * θ (T k) * θ Δ) :
    Associated (invert Δ) Δ := by
  have key := associated_mul_listDenominator_of_torsion θ hθ β hA hcable hsurg hM
  have hden : Associated (invert (listDenominator (cores ++ cable) : ℤ[T;T⁻¹]))
      (listDenominator (cores ++ cable)) := by
    rw [listDenominator, map_list_prod, List.map_map]
    induction cores ++ cable with
    | nil => exact Associated.refl _
    | cons a l ih =>
      rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons]
      exact (associated_invert_T_sub_one a).mul_mul ih
  have hinv := key.map (invert (R := ℤ))
  rw [map_mul, map_mul] at hinv
  refine Associated.of_mul_right (hinv.trans (((associated_invert_alexander β).mul_mul
    (associated_invert_T_sub_one 1)).trans key.symm)) hden ?_
  rw [Ne, map_eq_zero_iff _ (invert (R := ℤ)).injective, listDenominator, List.prod_eq_zero_iff,
    List.mem_map]
  rintro ⟨a, ha, h⟩
  exact hl a ha (single_left_injective one_ne_zero (sub_eq_zero.1 h))

end Burau

namespace Alexander

/-- A symmetric Alexander polynomial of a finite connected complex has a normalised multiple by a
unit. -/
theorem IsAlexanderPolynomial.exists_associated_isNormalizedAlexanderPolynomial {X : Type*}
    [TopologicalSpace X] [T2Space X] [ConnectedSpace X]
    [Topology.CWComplex (Set.univ : Set X)] [Topology.CWComplex.Finite (Set.univ : Set X)]
    {Δ : ℤ[T;T⁻¹]} (h : IsAlexanderPolynomial X Δ)
    (hs : Associated (LaurentPolynomial.invert Δ) Δ) :
    ∃ Δ', Associated Δ Δ' ∧ IsNormalizedAlexanderPolynomial X Δ' := by
  classical
  obtain ⟨-, x, χ, hχ, hker, hΔ⟩ := id h
  obtain ⟨α, _, π, hπ⟩ := Group.fg_iff_exists_freeGroup_hom_surjective_finite.1
    (Topology.CWComplex.fundamentalGroup_fg x)
  have := Fintype.ofFinite α
  have : IsNoetherianRing ℤ[T;T⁻¹] :=
    IsLocalization.isNoetherianRing (Submonoid.powers (Polynomial.X : Polynomial ℤ)) _ inferInstance
  have := Module.finite_of_surjective π χ hπ hχ
  obtain ⟨s, r, P, hP⟩ :=
    _root_.Module.exists_isPresentationMatrix_iff.2
      (_root_.Module.finitePresentation_of_finite ℤ[T;T⁻¹] (Alexander.Module χ hχ))
  obtain ⟨Δ', ⟨hass, hinv, h1⟩, -⟩ := existsUnique_isConwayNormalized_of_associated_invert
    (Int.isUnit_iff.2 (eval₂_one_of_isOrder_of_isPresentationMatrix
      (Module.surjective_T_smul_sub χ hχ hker) hΔ hP)) hs
  exact ⟨Δ', hass, h.of_associated hass, hinv, h1⟩

end Alexander
