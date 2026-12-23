/-
The theorem of Birman and Lin, reduced to the existence of the HOMFLY and Kauffman polynomials.
-/
import Canon.Lemmas.Vassiliev.ResolutionDiagram
import Canon.Lemmas.Vassiliev.ResolutionSum
import Canon.Lemmas.Reidemeister.Assembly
import Canon.Lemmas.Diagram.ExistsCode
import Canon.Lemmas.Diagram.PresentsPlanar
import Canon.Lemmas.Diagram.PresentsComponents
import Canon.Lemmas.Diagram.CircleCard
import Canon.Lemmas.RingTheory.PowerSeries.ExpIdeal
import Canon.Lemmas.LinkPoly.CrossingChangeSum
import Canon.Lemmas.LinkPoly.KauffmanChain
import Canon.Lemmas.LinkPoly.KauffmanUnique
import Canon.Lemmas.LinkPoly.DubrovnikTwist
import Canon.Lemmas.LinkPoly.JonesSkein
import Canon.Lemmas.LinkPoly.JonesInvariance

/-!
# The coefficients of the Jones, HOMFLY and Kauffman polynomials are Vassiliev invariants

Let `Pf` be a function of oriented link diagrams with values in the rational power series in `h`
that is an invariant of knots and satisfies a skein relation whose coefficients are congruent to
those of the relation `P(L₊) - P(L₋) = 0` modulo `h`.  A singular knot with `k` double points has
a complete resolution whose `2 ^ k` knots are presented by one diagram with `k` crossings changed
(`Vassiliev.exists_isDiagramOf_resolution`), and the alternating sum of `Pf` over these diagrams
is divisible by `h ^ k` (`LinkPoly.HomflySkein.sum_crossingChanges_mem_pow`).  Hence the
coefficient of `h ^ n` of `Pf` is a Vassiliev invariant of order at most `n`.

## Main results

* `Vassiliev.isVassilievOfOrderLE_coeff_of_cube`: the general principle.
* `Vassiliev.exists_isVassilievOfOrderLE_coeff_jones`,
  `Vassiliev.exists_isVassilievOfOrderLE_coeff_of_isHomflyPT`,
  `Vassiliev.exists_isVassilievOfOrderLE_coeff_of_isDubrovnikF`: the three polynomials.
* `Vassiliev.eq_map_of_isKauffmanF_of_isDubrovnikF`: on knots, the Kauffman polynomial at
  `(i a, -i z)` is the Dubrovnik polynomial at `(a, z)`.
* `Vassiliev.exists_isVassilievOfOrderLE_coeff_of_exists`: the theorem of Birman and Lin, given
  that functions with the relations of the HOMFLY polynomial and of the Dubrovnik polynomial exist
  over the rational power series.
-/

open scoped Manifold ContDiff

namespace Vassiliev

open Knot Diagram

/-- A function of oriented codes that takes the same value on codes joined by a chain of moves
through planar codes defines a function of links in `ℝ³`. -/
theorem exists_eq_of_isDiagramOf {α : Type*} {n : ℕ} (Pf : (Σ D : PD, D.Orientation) → α)
    (hchain : ∀ X Y, PD.PlanarChain X Y → Pf X = Pf Y) :
    ∃ S : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n → α,
      ∀ (K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (D : PD) (o : D.Orientation),
        D.IsDiagramOf o K → Pf ⟨D, o⟩ = S K := by
  have hex := fun K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n => PD.exists_isDiagramOf_link K
  choose P o hP using hex
  exact ⟨fun K => Pf ⟨P K, o K⟩, fun K D o' h => hchain _ _ (h.planarChain (hP K))⟩

/-- **From the cube of crossing changes to Vassiliev invariants.** Let `Pf` be a function of
oriented codes with values in the rational power series which has the same value `S K` on all
the diagrams of a knot `K`, and suppose that the alternating sum of `Pf` over the codes obtained
from a planar code by changing the crossings of the subsets of a set of `k` crossings is divisible
by the `k`-th power of the variable.  Then the coefficient of degree `n` of `S` is a Vassiliev
invariant of order at most `n`. -/
theorem isVassilievOfOrderLE_coeff_of_cube {F : Type*} [Field F] [CharZero F]
    (Pf : (Σ D : PD, D.Orientation) → PowerSeries ℚ)
    (S : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1 → PowerSeries ℚ)
    (hS : ∀ (K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) (D : PD) (o : D.Orientation),
      D.IsDiagramOf o K → Pf ⟨D, o⟩ = S K)
    (hcube : ∀ (D : PD), D.IsPlanar → ∀ (o : D.Orientation) (U : Finset D.Crossing),
      ∑ T ∈ U.powerset, (-1 : PowerSeries ℚ) ^ T.card *
        Pf ⟨D.crossingChanges T, o.crossingChanges T⟩ ∈
        Ideal.span {(PowerSeries.X : PowerSeries ℚ)} ^ U.card)
    (n : ℕ) :
    Link.IsVassilievOfOrderLE n fun K => algebraMap ℚ F (PowerSeries.coeff n (S K)) := by
  have hinv : ∀ L L' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1, L.IsotopicB L' →
      algebraMap ℚ F (PowerSeries.coeff n (S L)) = algebraMap ℚ F (PowerSeries.coeff n (S L')) := by
    intro L L' hLL'
    obtain ⟨P, o, hP⟩ := PD.exists_isDiagramOf_link L
    rw [← hS L P o hP, ← hS L' P o (hP.of_isotopic hLL')]
  refine ⟨hinv, fun k K T hk hT => ?_⟩
  obtain ⟨T₀, P, o, c, hT₀, hc, hdiag⟩ := exists_isDiagramOf_resolution K
  refine sum_resolution_eq_zero_of_sum_resolution_eq_zero K hT₀ hT _ hinv ?_
  have hterm : ∀ ε : Fin k → Bool, algebraMap ℚ F (PowerSeries.coeff n (S (T₀ ε))) =
      (fun U : Finset P.Crossing => algebraMap ℚ F (PowerSeries.coeff n
        (Pf ⟨P.crossingChanges U, o.crossingChanges U⟩)))
        ((Finset.univ.filter fun j => ε j = true).image c) := fun ε => by
    rw [← hS _ _ _ (hdiag ε)]
  rw [Finset.sum_congr rfl fun ε _ => by rw [hterm ε],
    Finset.sum_cube_eq_sum_powerset_image c hc fun U : Finset P.Crossing =>
      algebraMap ℚ F (PowerSeries.coeff n (Pf ⟨P.crossingChanges U, o.crossingChanges U⟩))]
  have hP : P.IsPlanar := (P.crossingChanges_isPlanar_iff _).1 (hdiag fun _ => false).isPlanar
  have hmem := hcube P hP o (Finset.univ.image c)
  have hcard : (Finset.univ.image c).card = k := by
    rw [Finset.card_image_of_injective _ hc, Finset.card_univ, Fintype.card_fin]
  rw [hcard] at hmem
  have h0 := PowerSeries.coeff_eq_zero_of_mem_span_X_pow hmem hk
  have hsign : ∀ (m : ℕ) (f : PowerSeries ℚ),
      algebraMap ℚ F (PowerSeries.coeff n ((-1 : PowerSeries ℚ) ^ m * f)) =
        (-1 : ℤ) ^ m • algebraMap ℚ F (PowerSeries.coeff n f) := by
    intro m f
    rcases Nat.even_or_odd m with h | h
    · rw [h.neg_one_pow, h.neg_one_pow, one_mul, one_smul]
    · rw [h.neg_one_pow, h.neg_one_pow, neg_one_mul, map_neg, map_neg, neg_one_smul]
  have hsum : ∑ T ∈ (Finset.univ.image c).powerset, (-1 : ℤ) ^ T.card •
      algebraMap ℚ F (PowerSeries.coeff n (Pf ⟨P.crossingChanges T, o.crossingChanges T⟩)) =
      algebraMap ℚ F (PowerSeries.coeff n (∑ T ∈ (Finset.univ.image c).powerset,
        (-1 : PowerSeries ℚ) ^ T.card * Pf ⟨P.crossingChanges T, o.crossingChanges T⟩)) := by
    rw [map_sum, map_sum]
    exact Finset.sum_congr rfl fun T _ => (hsign _ _).symm
  rw [hsum, h0, map_zero, smul_zero]

/-! ### Units of power series from monomials -/

open LaurentPolynomial LinkPoly

/-- The value of the image of the unit `T ^ N` under a homomorphism. -/
theorem coe_unitsMap_unit_T {R : Type*} [Monoid R] (φ : ℤ[T;T⁻¹] →* R) (N : ℤ) :
    ((Units.map φ (isUnit_T N).unit : Rˣ) : R) = φ (T N) := by
  rw [Units.coe_map, IsUnit.unit_spec]

/-- The value of the inverse of the image of the unit `T ^ N` under a homomorphism. -/
theorem coe_inv_unitsMap_unit_T {R : Type*} [Monoid R] (φ : ℤ[T;T⁻¹] →* R) (N : ℤ) :
    (((Units.map φ (isUnit_T N).unit)⁻¹ : Rˣ) : R) = φ (T (-N)) := by
  rw [Units.inv_eq_of_mul_eq_one_right]
  rw [coe_unitsMap_unit_T, ← map_mul, ← T_add, add_neg_cancel, T_zero, map_one]

/-! ### The Jones polynomial -/

/-- The expansion of the Jones polynomial at `t = e ^ h` satisfies a skein relation of HOMFLY
type, with the parameters `e ^ (-h)` and `e ^ (h / 2) - e ^ (-h / 2)`. -/
theorem homflySkein_expExpansion_jones :
    HomflySkein (Units.map (expExpansion (1 / 2) : ℤ[T;T⁻¹] →* PowerSeries ℚ) (isUnit_T (-2)).unit)
      (expExpansion (1 / 2) (T 1 - T (-1))) fun X => expExpansion (1 / 2) (jones X.1 X.2) := by
  intro Dp Dm D0 _ h
  rw [coe_unitsMap_unit_T, coe_inv_unitsMap_unit_T, neg_neg]
  have h1 := congrArg (expExpansion (1 / 2)) (jones_skein h)
  rw [map_sub, map_mul, map_mul, map_mul] at h1
  exact h1

/-- **Birman–Lin for the Jones polynomial.** The expansion of the Jones polynomial at `t = e ^ h`
is a power series `S K` attached to the knot `K`, and its coefficient of degree `n` is a Vassiliev
invariant of order at most `n`. -/
theorem exists_isVassilievOfOrderLE_coeff_jones (F : Type*) [Field F] [CharZero F] :
    ∃ S : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1 → PowerSeries ℚ,
      (∀ (K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) (D : PD) (o : D.Orientation),
        D.IsDiagramOf o K → expExpansion (1 / 2) (jones D o) = S K) ∧
      ∀ n : ℕ, Link.IsVassilievOfOrderLE n
        fun K => algebraMap ℚ F (PowerSeries.coeff n (S K)) := by
  obtain ⟨S, hS⟩ := exists_eq_of_isDiagramOf (n := 1)
    (fun X => expExpansion (1 / 2) (jones X.1 X.2)) fun X Y h => by
      rw [jones_eq_of_orientedReidemeisterEquivalent h.orientedReidemeisterEquivalent]
  refine ⟨S, hS, fun n => isVassilievOfOrderLE_coeff_of_cube
    (fun X => expExpansion (1 / 2) (jones X.1 X.2)) S hS (fun D hD o U => ?_) n⟩
  exact homflySkein_expExpansion_jones.sum_crossingChanges_mem_pow _
    (by rw [coe_unitsMap_unit_T]; exact expExpansion_T_sub_one_mem _ _)
    (expExpansion_T_sub_T_mem _ _ _) D hD o U

/-! ### The HOMFLY polynomial -/

/-- **Birman–Lin for the HOMFLY polynomial.** A function on oriented diagrams that satisfies the
relations of the HOMFLY polynomial with the parameters `a = e ^ (N h)` and `z = e ^ h - e ^ (-h)`
in the rational power series defines a power series `S K` for every knot `K`, and the coefficient
of degree `n` of `S` is a Vassiliev invariant of order at most `n`. -/
theorem exists_isVassilievOfOrderLE_coeff_of_isHomflyPT (F : Type*) [Field F] [CharZero F]
    (N : ℤ) {P : (Σ D : PD, D.Orientation) → PowerSeries ℚ}
    (hP : IsHomflyPT (Units.map (expExpansion 1 : ℤ[T;T⁻¹] →* PowerSeries ℚ) (isUnit_T N).unit)
      (expExpansion 1 (T 1 - T (-1))) P) :
    ∃ S : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1 → PowerSeries ℚ,
      (∀ (K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) (D : PD) (o : D.Orientation),
        D.IsDiagramOf o K → P ⟨D, o⟩ = S K) ∧
      ∀ n : ℕ, Link.IsVassilievOfOrderLE n
        fun K => algebraMap ℚ F (PowerSeries.coeff n (S K)) := by
  obtain ⟨S, hS⟩ := exists_eq_of_isDiagramOf (n := 1) P fun X Y h => hP.eq_of_planarChain h
  refine ⟨S, hS, fun n => isVassilievOfOrderLE_coeff_of_cube _ S hS (fun D hD o U => ?_) n⟩
  exact hP.skein.sum_crossingChanges_mem_pow _
    (by rw [coe_unitsMap_unit_T]; exact expExpansion_T_sub_one_mem _ _)
    (expExpansion_T_sub_T_mem _ _ _) D hD o U

/-! ### The Kauffman polynomial -/

/-- **Birman–Lin for the Dubrovnik form of the Kauffman polynomial.** A function on oriented
diagrams that is a Dubrovnik polynomial with the parameters `a = e ^ (N h)` and
`z = e ^ h - e ^ (-h)` in the rational power series defines a power series `S K` for every knot
`K`, and the coefficient of degree `n` of `S` is a Vassiliev invariant of order at most `n`. -/
theorem exists_isVassilievOfOrderLE_coeff_of_isDubrovnikF (F : Type*) [Field F] [CharZero F]
    (N : ℤ) {Dk : (Σ D : PD, D.Orientation) → PowerSeries ℚ}
    (hD : IsDubrovnikF (Units.map (expExpansion 1 : ℤ[T;T⁻¹] →* PowerSeries ℚ) (isUnit_T N).unit)
      (expExpansion 1 (T 1 - T (-1))) Dk) :
    ∃ S : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1 → PowerSeries ℚ,
      (∀ (K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) (D : PD) (o : D.Orientation),
        D.IsDiagramOf o K → Dk ⟨D, o⟩ = S K) ∧
      ∀ n : ℕ, Link.IsVassilievOfOrderLE n
        fun K => algebraMap ℚ F (PowerSeries.coeff n (S K)) := by
  obtain ⟨S, hS⟩ := exists_eq_of_isDiagramOf (n := 1) Dk fun X Y h => hD.eq_of_planarChain h
  refine ⟨S, hS, fun n => isVassilievOfOrderLE_coeff_of_cube _ S hS (fun D hD' o U => ?_) n⟩
  exact hD.sum_crossingChanges_mem_pow _
    (by rw [coe_unitsMap_unit_T]; exact expExpansion_T_sub_one_mem _ _)
    (expExpansion_T_sub_T_mem _ _ _) D hD' o U

/-- The Dubrovnik rules are carried along ring homomorphisms. -/
theorem _root_.LinkPoly.IsDubrovnik.map {R S : Type*} [CommRing R] [CommRing S] {a : Rˣ} {z : R}
    (f : R →+* S) {Λ : PD → R} (h : IsDubrovnik a z Λ) :
    IsDubrovnik (Units.map (f : R →* S) a) (f z) fun D => f (Λ D) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨fun D D' hD hD' hm => congrArg f (h1 D D' hD hD' hm), fun D h0 hl => ?_,
    fun D hD hne => ?_, fun D D' hD hD' hm => ?_, fun D D' hD hD' hm => ?_,
    fun Dp Dm D0 Di hp hm h0 hi hq => ?_⟩
  · beta_reduce
    rw [h2 D h0 hl, map_one]
  · beta_reduce
    rw [← map_mul, h3 D hD hne, map_mul, map_add, map_sub, ← map_inv]
    rfl
  · beta_reduce
    rw [h4 D D' hD hD' hm, map_mul]
    rfl
  · beta_reduce
    rw [h5 D D' hD hD' hm, map_mul, ← map_inv]
    rfl
  · beta_reduce
    rw [← map_sub, h6 Dp Dm D0 Di hp hm h0 hi hq, map_mul, map_sub]

/-- The rules of the Dubrovnik polynomial of oriented diagrams are carried along ring
homomorphisms. -/
theorem _root_.LinkPoly.IsDubrovnikF.map {R S : Type*} [CommRing R] [CommRing S] {a : Rˣ}
    {z : R} (f : R →+* S) {F : (Σ D : PD, D.Orientation) → R} (h : IsDubrovnikF a z F) :
    IsDubrovnikF (Units.map (f : R →* S) a) (f z) fun X => f (F X) := by
  obtain ⟨Λ, hΛ, hF⟩ := h
  refine ⟨fun D => f (Λ D), hΛ.map f, fun D o hD => ?_⟩
  beta_reduce
  rw [hF D o hD, map_mul, ← map_zpow]
  rfl

/-- **From the Dubrovnik form to the Kauffman polynomial.** A Dubrovnik polynomial with the
parameters `e ^ (N h)` and `e ^ h - e ^ (-h)` in the rational power series gives a Kauffman
polynomial with the parameters `i e ^ (N h)` and `-i (e ^ h - e ^ (-h))` in the complex power
series, which takes the same values on the diagrams of knots. -/
theorem exists_isKauffmanF_of_isDubrovnikF (N : ℤ)
    {Dk : (Σ D : PD, D.Orientation) → PowerSeries ℚ}
    (hD : IsDubrovnikF
      (Units.map (expExpansion 1 : ℤ[T;T⁻¹] →* PowerSeries ℚ) (isUnit_T N).unit)
      (expExpansion 1 (T 1 - T (-1))) Dk) :
    ∃ G : (Σ D : PD, D.Orientation) → PowerSeries ℂ,
      IsKauffmanF
        (Units.map (PowerSeries.C (R := ℂ) : ℂ →* PowerSeries ℂ)
            (Units.mk0 Complex.I Complex.I_ne_zero) *
          Units.map ((PowerSeries.map (algebraMap ℚ ℂ)).comp (expExpansion 1) :
            ℤ[T;T⁻¹] →* PowerSeries ℂ) (isUnit_T N).unit)
        (-(PowerSeries.C Complex.I *
          PowerSeries.map (algebraMap ℚ ℂ) (expExpansion 1 (T 1 - T (-1))))) G ∧
      ∀ (D : PD) (o : D.Orientation), D.IsPlanar → D.numComponentsB = 1 →
        G ⟨D, o⟩ = PowerSeries.map (algebraMap ℚ ℂ) (Dk ⟨D, o⟩) := by
  have hi : ((Units.map (PowerSeries.C (R := ℂ) : ℂ →* PowerSeries ℂ)
      (Units.mk0 Complex.I Complex.I_ne_zero) : (PowerSeries ℂ)ˣ) : PowerSeries ℂ) *
      (Units.map (PowerSeries.C (R := ℂ) : ℂ →* PowerSeries ℂ)
        (Units.mk0 Complex.I Complex.I_ne_zero) : (PowerSeries ℂ)ˣ) = -1 := by
    show PowerSeries.C Complex.I * PowerSeries.C Complex.I = -1
    rw [← map_mul, Complex.I_mul_I, map_neg, map_one]
  obtain ⟨G, hG, hGeq⟩ := (hD.map (PowerSeries.map (algebraMap ℚ ℂ))).exists_isKauffmanF_twist _ hi
  exact ⟨G, hG, hGeq⟩

/-- **The Kauffman polynomial of a knot in terms of its Dubrovnik form.** On a diagram of a
knot, a Kauffman polynomial with the parameters `i e ^ (N h)` and `-i (e ^ h - e ^ (-h))` in the
complex power series takes the value of a Dubrovnik polynomial with the parameters `e ^ (N h)`
and `e ^ h - e ^ (-h)` in the rational power series. -/
theorem eq_map_of_isKauffmanF_of_isDubrovnikF (N : ℤ)
    {Fk : (Σ D : PD, D.Orientation) → PowerSeries ℂ}
    {Dk : (Σ D : PD, D.Orientation) → PowerSeries ℚ}
    (hF : IsKauffmanF
      (Units.map (PowerSeries.C (R := ℂ) : ℂ →* PowerSeries ℂ)
          (Units.mk0 Complex.I Complex.I_ne_zero) *
        Units.map ((PowerSeries.map (algebraMap ℚ ℂ)).comp (expExpansion 1) :
          ℤ[T;T⁻¹] →* PowerSeries ℂ) (isUnit_T N).unit)
      (-(PowerSeries.C Complex.I *
        PowerSeries.map (algebraMap ℚ ℂ) (expExpansion 1 (T 1 - T (-1))))) Fk)
    (hD : IsDubrovnikF
      (Units.map (expExpansion 1 : ℤ[T;T⁻¹] →* PowerSeries ℚ) (isUnit_T N).unit)
      (expExpansion 1 (T 1 - T (-1))) Dk)
    {D : PD} (o : D.Orientation) (hDp : D.IsPlanar) (h1 : D.numComponentsB = 1) :
    Fk ⟨D, o⟩ = PowerSeries.map (algebraMap ℚ ℂ) (Dk ⟨D, o⟩) := by
  obtain ⟨G, hG, hGeq⟩ := exists_isKauffmanF_of_isDubrovnikF N hD
  have hI : (PowerSeries.C Complex.I : PowerSeries ℂ) ≠ 0 := by
    intro h
    have h2 := congrArg (PowerSeries.constantCoeff (R := ℂ)) h
    rw [PowerSeries.constantCoeff_C, map_zero] at h2
    exact Complex.I_ne_zero h2
  have hz : IsLeftRegular (-(PowerSeries.C Complex.I *
      PowerSeries.map (algebraMap ℚ ℂ) (expExpansion 1 (T 1 - T (-1))))) :=
    (IsRegular.of_ne_zero (neg_ne_zero.2
      (mul_ne_zero hI map_expExpansion_T_sub_T_neg_ne_zero))).left
  have hne : 0 < D.numCrossings + D.loops := by
    by_contra h
    have h2 := D.numComponents_eq_zero_iff.2 ⟨by omega, by omega⟩
    omega
  rw [hF.eq_of_isPlanar hz hG D o hDp hne, hGeq D o hDp h1]

/-! ### The theorem of Birman and Lin -/

/-- **The Birman–Lin theorem, given the polynomials.** If functions with the relations of the
HOMFLY polynomial and of the Dubrovnik form of Kauffman's invariant of regular isotopy exist over
the rational power series, for all parameters `a`, `z` such that `a - a⁻¹` is a multiple of `z`,
then the coefficients of the expansions of the Jones, HOMFLY and Kauffman polynomials of knots are
Vassiliev invariants. -/
theorem exists_isVassilievOfOrderLE_coeff_of_exists (F : Type*) [Field F] [CharZero F]
    (hH : ∀ (a : (PowerSeries ℚ)ˣ) (z δ : PowerSeries ℚ),
      z * δ = (a : PowerSeries ℚ) - ((a⁻¹ : (PowerSeries ℚ)ˣ) : PowerSeries ℚ) →
      ∃ P : (Σ D : PD, D.Orientation) → PowerSeries ℚ, IsHomflyPT a z P)
    (hK : ∀ (a : (PowerSeries ℚ)ˣ) (z δ : PowerSeries ℚ),
      z * δ = (a : PowerSeries ℚ) - ((a⁻¹ : (PowerSeries ℚ)ˣ) : PowerSeries ℚ) →
      ∃ Λ : PD → PowerSeries ℚ, IsDubrovnik a z Λ) :
    (∃ S : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1 → PowerSeries ℚ,
      (∀ (K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) (D : PD) (o : D.Orientation),
        D.IsDiagramOf o K → expExpansion (1 / 2) (jones D o) = S K) ∧
      ∀ n : ℕ, ∃ m : ℕ, Link.IsVassilievOfOrderLE m
        fun K => algebraMap ℚ F (PowerSeries.coeff n (S K))) ∧
    (∀ N : ℤ, 1 ≤ N →
      (∃ P : (Σ D : PD, D.Orientation) → PowerSeries ℚ,
        IsHomflyPT (Units.map (expExpansion 1 : ℤ[T;T⁻¹] →* PowerSeries ℚ) (isUnit_T N).unit)
          (expExpansion 1 (T 1 - T (-1))) P) ∧
      ∀ P : (Σ D : PD, D.Orientation) → PowerSeries ℚ,
        IsHomflyPT (Units.map (expExpansion 1 : ℤ[T;T⁻¹] →* PowerSeries ℚ) (isUnit_T N).unit)
          (expExpansion 1 (T 1 - T (-1))) P →
        ∃ S : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1 → PowerSeries ℚ,
          (∀ (K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) (D : PD) (o : D.Orientation),
            D.IsDiagramOf o K → P ⟨D, o⟩ = S K) ∧
          ∀ n : ℕ, ∃ m : ℕ, Link.IsVassilievOfOrderLE m
            fun K => algebraMap ℚ F (PowerSeries.coeff n (S K))) ∧
    ∀ N : ℤ,
      (∃ Fk : (Σ D : PD, D.Orientation) → PowerSeries ℂ,
        IsKauffmanF
          (Units.map (PowerSeries.C (R := ℂ) : ℂ →* PowerSeries ℂ)
              (Units.mk0 Complex.I Complex.I_ne_zero) *
            Units.map ((PowerSeries.map (algebraMap ℚ ℂ)).comp (expExpansion 1) :
              ℤ[T;T⁻¹] →* PowerSeries ℂ) (isUnit_T (N - 1)).unit)
          (-(PowerSeries.C Complex.I *
            PowerSeries.map (algebraMap ℚ ℂ) (expExpansion 1 (T 1 - T (-1))))) Fk) ∧
      (∃ Dk : (Σ D : PD, D.Orientation) → PowerSeries ℚ,
        IsDubrovnikF
          (Units.map (expExpansion 1 : ℤ[T;T⁻¹] →* PowerSeries ℚ) (isUnit_T (N - 1)).unit)
          (expExpansion 1 (T 1 - T (-1))) Dk) ∧
      ∀ (Fk : (Σ D : PD, D.Orientation) → PowerSeries ℂ)
        (Dk : (Σ D : PD, D.Orientation) → PowerSeries ℚ),
        IsKauffmanF
          (Units.map (PowerSeries.C (R := ℂ) : ℂ →* PowerSeries ℂ)
              (Units.mk0 Complex.I Complex.I_ne_zero) *
            Units.map ((PowerSeries.map (algebraMap ℚ ℂ)).comp (expExpansion 1) :
              ℤ[T;T⁻¹] →* PowerSeries ℂ) (isUnit_T (N - 1)).unit)
          (-(PowerSeries.C Complex.I *
            PowerSeries.map (algebraMap ℚ ℂ) (expExpansion 1 (T 1 - T (-1))))) Fk →
        IsDubrovnikF
          (Units.map (expExpansion 1 : ℤ[T;T⁻¹] →* PowerSeries ℚ) (isUnit_T (N - 1)).unit)
          (expExpansion 1 (T 1 - T (-1))) Dk →
        ∃ S : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1 → PowerSeries ℚ,
          (∀ (K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) (D : PD) (o : D.Orientation),
            D.IsDiagramOf o K →
              Fk ⟨D, o⟩ = PowerSeries.map (algebraMap ℚ ℂ) (S K) ∧ Dk ⟨D, o⟩ = S K) ∧
          ∀ n : ℕ, ∃ m : ℕ, Link.IsVassilievOfOrderLE m
            fun K => algebraMap ℚ F (PowerSeries.coeff n (S K)) := by
  -- `e ^ (N h) - e ^ (-N h)` is a multiple of `e ^ h - e ^ (-h)`
  have hδ : ∀ N : ℤ, ∃ δ : PowerSeries ℚ, expExpansion 1 (T 1 - T (-1)) * δ =
      ((Units.map (expExpansion 1 : ℤ[T;T⁻¹] →* PowerSeries ℚ) (isUnit_T N).unit :
        (PowerSeries ℚ)ˣ) : PowerSeries ℚ) -
      (((Units.map (expExpansion 1 : ℤ[T;T⁻¹] →* PowerSeries ℚ) (isUnit_T N).unit)⁻¹ :
        (PowerSeries ℚ)ˣ) : PowerSeries ℚ) := by
    intro N
    obtain ⟨δ, hδ⟩ := exists_mul_eq_T_sub_T_neg N
    refine ⟨expExpansion 1 δ, ?_⟩
    rw [coe_unitsMap_unit_T, coe_inv_unitsMap_unit_T, ← map_mul, hδ, map_sub]
    rfl
  have hDub : ∀ N : ℤ, ∃ Dk : (Σ D : PD, D.Orientation) → PowerSeries ℚ,
      IsDubrovnikF (Units.map (expExpansion 1 : ℤ[T;T⁻¹] →* PowerSeries ℚ) (isUnit_T N).unit)
        (expExpansion 1 (T 1 - T (-1))) Dk := by
    intro N
    obtain ⟨δ, hδ'⟩ := hδ N
    obtain ⟨Λ, hΛ⟩ := hK _ _ δ hδ'
    exact ⟨fun X => (((Units.map (expExpansion 1 : ℤ[T;T⁻¹] →* PowerSeries ℚ)
      (isUnit_T N).unit) ^ (-X.1.writhe X.2) : (PowerSeries ℚ)ˣ) : PowerSeries ℚ) * Λ X.1,
      Λ, hΛ, fun D o _ => rfl⟩
  refine ⟨?_, fun N _ => ⟨?_, fun P hP => ?_⟩, fun N => ⟨?_, hDub (N - 1),
    fun Fk Dk hFk hDk => ?_⟩⟩
  · obtain ⟨S, hS, hV⟩ := exists_isVassilievOfOrderLE_coeff_jones F
    exact ⟨S, hS, fun n => ⟨n, hV n⟩⟩
  · obtain ⟨δ, hδ'⟩ := hδ N
    exact hH _ _ δ hδ'
  · obtain ⟨S, hS, hV⟩ := exists_isVassilievOfOrderLE_coeff_of_isHomflyPT F N hP
    exact ⟨S, hS, fun n => ⟨n, hV n⟩⟩
  · obtain ⟨Dk, hDk⟩ := hDub (N - 1)
    obtain ⟨G, hG, -⟩ := exists_isKauffmanF_of_isDubrovnikF (N - 1) hDk
    exact ⟨G, hG⟩
  · obtain ⟨S, hS, hV⟩ := exists_isVassilievOfOrderLE_coeff_of_isDubrovnikF F (N - 1) hDk
    refine ⟨S, fun K D o h => ⟨?_, hS K D o h⟩, fun n => ⟨n, hV n⟩⟩
    rw [eq_map_of_isKauffmanF_of_isDubrovnikF (N - 1) hFk hDk o h.isPlanar h.numComponents_eq,
      hS K D o h]

end Vassiliev
