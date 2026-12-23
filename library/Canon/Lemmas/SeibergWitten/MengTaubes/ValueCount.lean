/-
The counts in the positive chamber from the centred value of a closed piece.
-/
import Canon.Lemmas.Alexander.ClosedTorsion
import Canon.Lemmas.SeibergWitten.MengTaubes.GluedCount
import Canon.Lemmas.SeibergWitten.TorsionSide.MonopoleValuation

/-!
# The counts from the centred value of the monopole valuation

The coefficient at `n` of the centred value of the monopole valuation is the signed number of
monopoles of a datum whose doubled level, moved to the centre, is `n`.  So if, for first homology
infinite cyclic on `t`, this number at `2 j` is a count in the positive chamber of every structure
of class `j t`, and the value is read from the Alexander polynomial, the counts of the formula of
Meng and Taubes are those of one datum in each class.  The value only needs to be read from the
symmetric polynomials which give a Milnor torsion: the normalised Alexander polynomial is one.

## Main results

* `SeibergWitten.TorsionSide.MonopoleCounts.coeff_value_eq_finsum`: the coefficient of the value.
* `SeibergWitten.MengTaubes.stretchedCounts_of_value`: the counts from the value.
* `SeibergWitten.MengTaubes.stretchedCounts_of_torsion`: the same from a Milnor torsion.
-/

universe u

open scoped Manifold ContDiff LaurentPolynomial
open AlgebraicTopology CategoryTheory Set Module GroupRing

noncomputable section

namespace SeibergWitten

open TorsionSide

attribute [local instance] TorusSystem.addCommGroupH

variable {K : Comparison}

/-- **The coefficient of the centred value**: the signed number of monopoles of any datum of the
class whose doubled level, moved to the centre, is the exponent. -/
theorem TorsionSide.MonopoleCounts.coeff_value_eq_finsum (D : MonopoleCounts K)
    (Z : Centring (geometricSystem K)) {P : K.Piece} {c : P.manifold.H →+ ℤ}
    (hc : P.manifold.IsAdmissible c) {d : D.Datum P} (hd : D.cl d = intClass (D.basis P) c)
    (n : ℤ) :
    (Z.value D.valuation P c).coeff n =
      ∑ᶠ z : {z : D.Zero d // 2 * c (D.cls z) + Z.centre P c = n}, D.sgn z.1 := by
  have hval : D.valuation.valueAlong P c = mapSeries (fun z => c (D.cls (d := d) z)) D.sgn := by
    show mapSeries c (D.series P c) = _
    rw [D.series_eq_datumSeries hc hd, MonopoleCounts.datumSeries]
    exact mapSeries_comp fun k => (D.finite_cls_le hd k).subset fun z hz => le_of_eq hz.2
  have hf : IsFiniteBelow (AddMonoidHom.id ℤ) (D.valuation.valueAlong P c) :=
    D.valuation.isFiniteBelow_valueAlong hc
  show (HahnSeries.single (Z.centre P c) (1 : ℤ) *
    doubledSeries (D.valuation.valueAlong P c)).coeff n = _
  rw [HahnSeries.coeff_single_mul, one_mul, coeff_doubledSeries hf, hval,
    finsum_subtype_eq_finsum_cond (fun z => 2 * c (D.cls z) + Z.centre P c = n)]
  split_ifs with heven
  · obtain ⟨k, hk⟩ := heven
    rw [show (n - Z.centre P c) / 2 = k by omega]
    exact finsum_congr fun z => finsum_congr_Prop (propext ⟨fun h => by
      simp only [Set.mem_preimage, Set.mem_singleton_iff] at h
      omega, fun h => by
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      omega⟩) fun _ => rfl
  · refine (finsum_eq_zero_of_forall_eq_zero fun z => ?_).symm
    exact finsum_eq_if.trans (if_neg fun h => heven ⟨c (D.cls z), by omega⟩)

namespace MengTaubes

variable {M : Type u} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  [CompactSpace M] [BoundarylessManifold (𝓡∂ 3) M] [ConnectedSpace M]
  [MeasurableSpace M] [BorelSpace M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {t : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)}
  {D : MonopoleCounts K} {Z : Centring (geometricSystem K)} {P : K.Piece}
  {c : P.manifold.H →+ ℤ} {d : D.Datum P}

omit [SecondCountableTopology M] [ConnectedSpace M] in
/-- **The counts from the centred value**: if the monopoles of a datum of a piece have at level
`2 j`, up to one sign, the count in the positive chamber of each structure of class `j t`, and the
value of the piece has there the sum `± ∑ i a_{i-j}`, the structures have data with these
counts. -/
theorem stretchedCounts_of_value (hc : P.manifold.IsAdmissible c)
    (hd : D.cl d = intClass (D.basis P) c)
    (hcount : ∃ ν : ℤˣ, ∀ (j : ℤ) (S : SmoothEulerStructure (𝓡∂ 3) M),
      IsHalfChernClass o S (QuotientAddGroup.mk (j • t)) →
      HasStretchedCount o S t
        ((ν : ℤ) * ∑ᶠ z : {z : D.Zero d // 2 * c (D.cls z) + Z.centre P c = 2 * j}, D.sgn z.1))
    {Δ : ℤ[T;T⁻¹]}
    (hvalue : ∃ σ : ℤˣ, ∀ j : ℤ, (Z.value D.valuation P c).coeff (2 * j) =
      σ * ∑ᶠ i : ℕ, (i : ℤ) * Δ.coeff ((i : ℤ) - j)) :
    ∃ ε : ℤˣ, ∀ (j : ℤ) (S : SmoothEulerStructure (𝓡∂ 3) M),
      IsHalfChernClass o S (QuotientAddGroup.mk (j • t)) →
      HasStretchedCount o S t (ε * ∑ᶠ i : ℕ, (i : ℤ) * Δ.coeff ((i : ℤ) - j)) := by
  obtain ⟨σ, hσ⟩ := hvalue
  obtain ⟨ν, hν⟩ := hcount
  refine ⟨ν * σ, fun j S hS => ?_⟩
  rw [Units.val_mul, mul_assoc, ← hσ j, D.coeff_value_eq_finsum Z hc hd]
  exact hν j S hS

omit [SecondCountableTopology M] in
/-- **The counts from a Milnor torsion**: it is enough that the value is read from every non-zero
symmetric polynomial `Δ` with `τ (t - 1)² = ± t ^ k Δ` for one Milnor torsion `τ`, as a surgery
presentation does. -/
theorem stretchedCounts_of_torsion [Topology.CWComplex (Set.univ : Set M)]
    [Topology.CWComplex.Finite (Set.univ : Set M)] (hor : Manifold.IsOrientableB (𝓡∂ 3) M)
    (ht : ∀ h : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M), ∃ j : ℤ, h = j • t)
    (ht' : ∀ j : ℤ, j • t = 0 → j = 0)
    (θ : ℤ[T;T⁻¹] →+* FractionRing (MonoidAlgebra ℤ (Multiplicative
      ((((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)) ⧸
      AddCommGroup.torsion (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M))))))
    (hθ : ∀ n : ℤ, θ (LaurentPolynomial.T n) = algebraMap _ _
      (MonoidAlgebra.of ℤ _ (Multiplicative.ofAdd
        (QuotientAddGroup.mk (s := AddCommGroup.torsion _) (n • t)))))
    {τ} (hτ : Topology.CWComplex.IsMilnorTorsion (X := M) τ)
    (hc : P.manifold.IsAdmissible c) (hd : D.cl d = intClass (D.basis P) c)
    (hcount : ∃ ν : ℤˣ, ∀ (j : ℤ) (S : SmoothEulerStructure (𝓡∂ 3) M),
      IsHalfChernClass o S (QuotientAddGroup.mk (j • t)) →
      HasStretchedCount o S t
        ((ν : ℤ) * ∑ᶠ z : {z : D.Zero d // 2 * c (D.cls z) + Z.centre P c = 2 * j}, D.sgn z.1))
    (hvalue : ∀ Δ : ℤ[T;T⁻¹], LaurentPolynomial.invert Δ = Δ → Δ ≠ 0 →
      (∃ (ε : ℤˣ) (k : ℤ), τ * (θ (LaurentPolynomial.T 1) - 1) ^ 2 =
        ((ε : ℤ) : FractionRing _) * θ (LaurentPolynomial.T k) * θ Δ) →
      ∃ σ : ℤˣ, ∀ j : ℤ, (Z.value D.valuation P c).coeff (2 * j) =
        σ * ∑ᶠ i : ℕ, (i : ℤ) * Δ.coeff ((i : ℤ) - j))
    {Δ : ℤ[T;T⁻¹]} (hΔ : Alexander.IsNormalizedAlexanderPolynomial M Δ) :
    ∃ ε : ℤˣ, ∀ (j : ℤ) (S : SmoothEulerStructure (𝓡∂ 3) M),
      IsHalfChernClass o S (QuotientAddGroup.mk (j • t)) →
      HasStretchedCount o S t (ε * ∑ᶠ i : ℕ, (i : ℤ) * Δ.coeff ((i : ℤ) - j)) :=
  have : IsManifold (𝓡∂ 3) 1 M := IsManifold.of_le (n := ∞) (by simp)
  stretchedCounts_of_value hc hd hcount <| hvalue Δ hΔ.2.1
    (fun h => by simpa [h] using hΔ.2.2)
    (hτ.exists_eq_mul_normalizedAlexanderPolynomial hor t ht ht' θ hθ hΔ)

end MengTaubes

end SeibergWitten

end
