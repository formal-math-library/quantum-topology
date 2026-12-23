import Canon.LinkPoly.JonesBranchedCover.Statements
import Canon.Lemmas.Alexander.ClosedBraid
import Canon.Lemmas.Alexander.DoubleCover
import Canon.Lemmas.Alexander.SquarePresentation
import Canon.Lemmas.BranchedCover.Existence
import Canon.Lemmas.Algebra.ZModHomCount
import Canon.Lemmas.Burau.ColouringGroupCard
import Canon.Lemmas.Burau.ColouringHom
import Canon.Lemmas.Diagram.PresentsComponents
import Canon.Lemmas.Knot.BranchedCoverGroup
import Canon.Lemmas.Khovanov.JonesStateSum
import Canon.Lemmas.Knot.BranchedCoverHomology
import Canon.Lemmas.LinkPoly.JonesEmptyLink
import Canon.Lemmas.LinkPoly.JonesLink
import Canon.Lemmas.LinkPoly.JonesNegOne
import Canon.Lemmas.LinkPoly.JonesSixthRootLink
import Canon.Lemmas.LinkPoly.JonesTwelfthRoot
import Canon.Lemmas.SingularHomology.HurewiczCovering

/-!
# The Jones polynomial and the double branched cover: proofs
-/

open scoped Manifold LaurentPolynomial

namespace LinkPoly

universe u

/-- The Jones polynomial of a knot takes at `t = -1` the value `Δ(-1)` of its Conway-normalised
Alexander polynomial, and this is up to sign the order of the torsion of the first homology
group of a double covering of the 3-sphere branched along the knot.

Route: Ohtsuki's list records the result as a remark of Dunfield, without proof.  A knot has
exactly one Conway-normalised Alexander polynomial
(`Alexander.existsUnique_isAlexanderPolynomial_and_isConwayNormalized`).  The first
claim is `LinkPoly.eval₂_jones_eq_eval₂_neg_one_of_knot`: at a square root `x` of `-1` the skein
relation of the Jones polynomial is Conway's relation with `z = -2 x`
(`LinkPoly.isHomflyPT_jonesAt_of_sq_eq_neg_one`), a function on diagrams with Conway's relations
is determined by them on the diagrams of a link (`Homfly.IsHomflyPolynomial.ext`), on a closed
braid it is the Conway polynomial of the Burau representation
(`LinkPoly.IsHomflyPT.apply_closureDiagram_eq_conwayPolynomial`), which is `Δ(T²)` in the variable
`z = T - T⁻¹` (`Burau.aeval_conwayPolynomial_of_even`,
`Alexander.IsConwayNormalized.eq_alexander_of_isClosure`), and `T = -x` gives `Δ(-1)`.
The sphere has a double covering branched along every link
(`Knot.Link.exists_isDoubleBranchedCover`): a homeomorphism of the sphere carries the link onto
a closed braid around a great circle (Alexander's theorem and the extension of isotopies), and
there the covering is the space of square roots of a continuous function that vanishes on the
strands of the braid, to the first order, and nowhere else
(`BranchedCover.isDoubleBranchedCover_sqrt`,
`BranchedCover.exists_isDoubleBranchedCover_strandSet`).
Departure: the homology of the covering space is not computed from a Seifert matrix, but from
the group of the knot.  Over the complement of the knot the covering is the connected covering
with two sheets; the preimage of a tube around the knot is a tube
(`BranchedCover.exists_tube_lift`) whose meridian covers the square of a meridian of the knot,
and filling it kills the normal closure of that meridian
(`FundamentalGroup.exists_monoidHom_comp_map_eq_of_tube`,
`Knot.Link.exists_ker_map_eq_normalClosure`).  With the Hurewicz isomorphism
(`Hurewicz.hurewiczAddEquiv`) the first homology group of the covering space is the abelianised
kernel of the knot group modulo `2`, modulo the class of the square of a meridian
(`Knot.Link.exists_addEquiv_homology_isDoubleBranchedCover`).  This group is the Alexander module
modulo `T² - 1` (`Alexander.Module.exists_addEquiv_quotient_comap_zpowers`), and for a square
presentation matrix `P` of the Alexander module of a knot
(`Alexander.Module.exists_square_presentation_of_knot`), whose determinant is the Alexander
polynomial up to a unit, it has `|det P(-1)|` elements
(`Alexander.Module.natCard_quotient_comap_zpowers_two`), a number that is odd
(`Alexander.IsAlexanderPolynomial.odd_eval₂_neg_one`) and hence not zero.  So the homology group
is finite, equal to its torsion subgroup, of order `|Δ(-1)|`. -/
theorem eval_jones_neg_one_of_knot_proved
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (P : Diagram.PD) (o : P.Orientation) (hP : P.IsDiagramOfSphere o K)
    (x : ℂˣ) (hx : (x : ℂ) ^ 2 = -1) :
    (∃! Δ : ℤ[T;T⁻¹], Alexander.IsNormalizedAlexanderPolynomial K.complement Δ) ∧
      (∀ Δ : ℤ[T;T⁻¹], Alexander.IsNormalizedAlexanderPolynomial K.complement Δ →
        LaurentPolynomial.eval₂ (Int.castRingHom ℂ) x (jones P o) =
          ((LaurentPolynomial.eval₂ (RingHom.id ℤ) (-1) Δ : ℤ) : ℂ)) ∧
      (∃ (M : Type u) (_ : TopologicalSpace M)
        (p : M → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
        Manifold3.IsDoubleBranchedCover p K.carrier) ∧
      ∀ (M : Type u) [TopologicalSpace M]
        (p : M → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
        Manifold3.IsDoubleBranchedCover p K.carrier →
        Finite (AddCommGroup.torsion (((AlgebraicTopology.singularHomologyFunctor
          (ModuleCat.{u} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M))) ∧
        (Nat.card (AddCommGroup.torsion (((AlgebraicTopology.singularHomologyFunctor
          (ModuleCat.{u} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M))) : ℝ) =
            ‖LaurentPolynomial.eval₂ (Int.castRingHom ℂ) x (jones P o)‖ := by
  have hex := Alexander.existsUnique_isAlexanderPolynomial_and_isConwayNormalized K
  have hval : ∀ Δ : ℤ[T;T⁻¹], Alexander.IsNormalizedAlexanderPolynomial K.complement Δ →
      LaurentPolynomial.eval₂ (Int.castRingHom ℂ) x (jones P o) =
        ((LaurentPolynomial.eval₂ (RingHom.id ℤ) (-1) Δ : ℤ) : ℂ) := by
    intro Δ hΔ
    obtain ⟨hΔ, hΔn⟩ :
      Alexander.IsAlexanderPolynomial K.complement Δ ∧ Alexander.IsConwayNormalized Δ := hΔ
    exact eval₂_jones_eq_eval₂_neg_one_of_knot K hP hΔ hΔn x hx
      (IsRegular.of_ne_zero (two_ne_zero : (2 : ℂ) ≠ 0)).left
  refine ⟨hex, hval, Knot.Link.exists_isDoubleBranchedCover K, fun M _ p hp => ?_⟩
  obtain ⟨Δ, hΔ'⟩ := hex.exists
  have h1 := hval Δ hΔ'
  obtain ⟨hΔ, hΔn⟩ :
    Alexander.IsAlexanderPolynomial K.complement Δ ∧ Alexander.IsConwayNormalized Δ := hΔ'
  -- the homology of the covering space from the group of the knot
  obtain ⟨x₀, hx₀⟩ := Knot.Link.exists_addEquiv_homology_isDoubleBranchedCover K hp
  obtain ⟨φ, hφ, hker, hord⟩ := hΔ.forall_basepoint x₀
  obtain ⟨t, ht, ⟨E⟩⟩ := hx₀ φ hφ
  obtain ⟨n, A, ⟨e⟩, hA⟩ := Alexander.Module.exists_square_presentation_of_knot K x₀
    (MulEquiv.refl _) φ hφ
  -- the determinant of the presentation matrix is the Alexander polynomial up to a unit
  have hassoc : Associated A.det Δ := hA.associated hord
  have hnat : (LaurentPolynomial.eval₂ (RingHom.id ℤ) (-1) A.det).natAbs =
      (LaurentPolynomial.eval₂ (RingHom.id ℤ) (-1) Δ).natAbs :=
    Int.natAbs_eq_iff_associated.2 (hassoc.map (LaurentPolynomial.eval₂ (RingHom.id ℤ) (-1)))
  have hodd := hΔ.odd_eval₂_neg_one hΔn.ne_zero
  have hne : LaurentPolynomial.eval₂ (RingHom.id ℤ) (-1) A.det ≠ 0 := by
    intro h0
    rw [h0, Int.natAbs_zero] at hnat
    have h2 : LaurentPolynomial.eval₂ (RingHom.id ℤ) (-1) Δ = 0 := Int.natAbs_eq_zero.1 hnat.symm
    rw [h2] at hodd
    exact (Int.not_odd_iff_even.2 ⟨0, rfl⟩) hodd
  obtain ⟨hfin, hcard⟩ := Alexander.Module.natCard_quotient_comap_zpowers_two φ hφ hker A e hne ht
  -- the homology group is finite, so it is its torsion subgroup
  have hHfin : Finite (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)) := Finite.of_equiv _ E.symm.toEquiv
  have hcardH : Nat.card (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)) =
      (LaurentPolynomial.eval₂ (RingHom.id ℤ) (-1) Δ).natAbs := by
    rw [Nat.card_congr E.toEquiv, hcard, hnat]
  have key : ∀ (H : Type u) [AddCommGroup H] [Finite H] (k : ℤ), Nat.card H = k.natAbs →
      Finite (AddCommGroup.torsion H) ∧ (Nat.card (AddCommGroup.torsion H) : ℝ) = ‖(k : ℂ)‖ := by
    intro H _ _ k hk
    have htop : AddCommGroup.torsion H = ⊤ :=
      eq_top_iff.2 fun g _ => isOfFinAddOrder_of_finite g
    refine ⟨inferInstance, ?_⟩
    rw [htop, Nat.card_congr AddSubgroup.topEquiv.toEquiv, hk, Complex.norm_intCast,
      Nat.cast_natAbs, Int.cast_abs]
  obtain ⟨k1, k2⟩ := key _ _ hcardH
  exact ⟨k1, by rw [k2, h1]⟩

/-- The absolute value of the Jones polynomial of a link at `t = -1` is the order of the first
homology group of a double covering of the 3-sphere branched along the link if this group is
finite, and the Jones polynomial vanishes at `t = -1` if the group is infinite.

Route: Ohtsuki's list records the result as a remark, without proof.  The sphere has a double
covering branched along every link (`Knot.Link.exists_isDoubleBranchedCover`).  For the link
without components see `LinkPoly.jones_eq_one_and_subsingleton_homology_of_empty`.  Otherwise
the link is the closed braid of a word `w` on `n + 1` strands (Alexander's theorem,
`Knot.Link.exists_isClosedBraid_isDiagramOf_closureDiagram`).  Departure: the homology of the
covering space is not computed from a Seifert matrix or the Goeritz form; both sides are read
off the Burau matrix `B` of the braid at `t = -1`.  The group of the complement of the closed
braid is presented by the Artin relators of `w`, the generators being meridians
(`Braid.IsClosedBraid.exists_mulEquiv_presentedGroup_flatChart_sphere`).  The group of the
covering space is the kernel of the homomorphism to the group with two elements that is not
trivial on the meridians, modulo the squares of the meridians
(`BranchedCover.exists_monoidHom_ker_of_flatChart`, by van Kampen's theorem along the preimage
of the link, `BranchedCover.FlatChart.surjective_map_and_ker_map`), and its abelianisation is
the colouring group `ℤ ^ (n + 1)` modulo the rows of `1 - B` and the first basis vector
(`Braid.nonempty_addEquiv_abelianization_of_isConj`,
`Knot.Link.exists_closureDiagram_addEquiv_abelianization`); by the Hurewicz isomorphism
(`Hurewicz.hurewiczAddEquiv`) this is the first homology group.  The colouring group has as many
elements as the absolute value of the minor of `1 - B` without the first row and column, and it
is infinite if this minor is zero (`Burau.natCard_quotient_colouringRelations`).  On the other
side the Jones polynomial at a square root of `-1` satisfies Conway's skein relation, so on the
closure diagram of the word it is the Conway polynomial of the Burau representation, whose
absolute value at `t = -1` is the same minor
(`LinkPoly.norm_jonesAt_closureDiagram_of_sq_eq_neg_one`), and it takes the same value on all
diagrams of one link (`LinkPoly.jonesAt_eq_of_isDiagramOf`). -/
theorem norm_eval_jones_neg_one_proved {n : ℕ}
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (P : Diagram.PD) (o : P.Orientation) (hP : P.IsDiagramOfSphere o K)
    (x : ℂˣ) (hx : (x : ℂ) ^ 2 = -1) :
    (∃ (M : Type u) (_ : TopologicalSpace M)
        (p : M → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
        Manifold3.IsDoubleBranchedCover p K.carrier) ∧
      ∀ (M : Type u) [TopologicalSpace M]
        (p : M → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
        Manifold3.IsDoubleBranchedCover p K.carrier →
        (Finite (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
            (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)) →
          ‖LaurentPolynomial.eval₂ (Int.castRingHom ℂ) x (jones P o)‖ =
            Nat.card (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
              (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M))) ∧
        (Infinite (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
            (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)) →
          LaurentPolynomial.eval₂ (Int.castRingHom ℂ) x (jones P o) = 0) := by
  refine ⟨Knot.Link.exists_isDoubleBranchedCover K, fun M _ p hp => ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · -- the link without components
    obtain ⟨h1, h2⟩ := jones_eq_one_and_subsingleton_homology_of_empty K P o hP M p hp
    refine ⟨fun _ => ?_, fun hinf => ?_⟩
    · rw [h1, map_one, norm_one, Nat.card_unique]
      norm_num
    · exact absurd hinf (not_infinite_iff_finite.2 inferInstance)
  · -- the homology group is the colouring group of a braid whose closure is the link
    obtain ⟨N, w, L, hPL, hQ, hpc, hiso⟩ :=
      Knot.Link.exists_closureDiagram_addEquiv_abelianization hn hP hp
    obtain ⟨m₀⟩ : Nonempty M := inferInstance
    obtain ⟨e⟩ := hiso m₀
    set β : Braid.BraidGroup (N + 1) := Braid.BraidGroup.mk (N + 1) (FreeGroup.mk w) with hβ
    have E := (Hurewicz.hurewiczAddEquiv (B₀ := ModuleCat.of ℤ (ULift.{u} ℤ))
      ULift.moduleEquiv m₀).symm.trans e
    have hV : ‖LaurentPolynomial.eval₂ (Int.castRingHom ℂ) x (jones P o)‖ =
        ((Burau.alex (-1 : ℤˣ) 1 β).natAbs : ℝ) := by
      rw [eval₂_jones, jonesAt_eq_of_isDiagramOf x hPL hQ,
        norm_jonesAt_closureDiagram_of_sq_eq_neg_one w x hx]
    obtain ⟨h1, h2⟩ := Burau.natCard_quotient_colouringRelations β
    refine ⟨fun hfin => ?_, fun hinf => ?_⟩
    · have hΛ : Finite ((Fin (N + 1) → ℤ) ⧸ Burau.colouringRelations β) :=
        Finite.of_equiv _ E.toEquiv
      by_cases h0 : Burau.alex (-1 : ℤˣ) 1 β = 0
      · exact absurd hΛ (not_finite_iff_infinite.2 (h2 h0))
      · rw [hV, Nat.card_congr E.toEquiv, (h1 h0).2]
    · by_cases h0 : Burau.alex (-1 : ℤˣ) 1 β = 0
      · rw [h0] at hV
        simpa using hV
      · have := (h1 h0).1
        exact absurd (Finite.of_equiv _ E.symm.toEquiv) (not_finite_iff_infinite.2 hinf)

/- Here `ZMod 3` is a field as well as a commutative ring, and instance search reaches its ring
structure through the field first.  The statement file knows the commutative ring alone.  The
three passages through the field are demoted for the next theorem, so that its coefficient ring
is found as in the statement and the two types agree term by term, not only up to unfolding. -/
attribute [local instance 50] DivisionRing.toRing DivisionSemiring.toSemiring
    Semifield.toCommSemiring in
/-- The Jones polynomial of a link with `n ≥ 1` components takes at `t = exp (π i / 3)` the
value `± i ^ (n - 1) * (i √3) ^ d`, where `d` is the dimension of the first homology group with
coefficients in `ℤ/3` of a double covering of the 3-sphere branched along the link.

Route: Ohtsuki's list quotes the result from Lickorish and Millett, who argue with skein relations.
Departure: colourings of a closed braid take their place.  The sphere has a double covering branched
along every link (`Knot.Link.exists_isDoubleBranchedCover`).  As for the value
at `t = -1`, the link is the closed braid of a word `w` on `N + 1` strands and the abelianised
fundamental group of the covering space is the colouring group `Λ` of the braid, `ℤ ^ (N + 1)`
modulo the rows of `1 - B` and the first basis vector, `B` being the Burau matrix at `t = -1`
(`Knot.Link.exists_closureDiagram_addEquiv_abelianization`); so the
first homology group with coefficients in `ℤ/3` is `ℤ/3 ⊗ Λ` (`Hurewicz.hurewiczLinearEquiv`),
and `Λ` has `3 ^ d` homomorphisms to `ℤ/3`
(`ZMod.natCard_addMonoidHom_eq_pow_finrank_tensorProduct`).  Three times this number is the
number of vectors over `ℤ/3` fixed by `B` (`Burau.card_addMonoidHom_colouringRelations`), which
is `3 |V|²` for the value `V` of the Jones polynomial at `t ^ (1 / 2) = exp (π i / 6)`
(`LinkPoly.three_mul_normSq_jonesAt_of_isDiagramOf`: the Kauffman bracket of a closure diagram
at a twelfth root of unity counts the Fox colourings modulo `3`).  Hence `|V|² = 3 ^ d`, and
the modulus determines the value up to sign (`LinkPoly.exists_eval₂_jones_exp_eq_of_normSq`):
`V` is `(-i) ^ (n - 1)` times an element `A + B ζ` of the lattice spanned by `1` and the cube
root of unity `ζ = exp (2 π i / 3)` that is congruent modulo `2` to the value `1` of the Jones
polynomial at `ζ`, and such an element of norm `3 ^ d` is `± (1 + 2 ζ) ^ d = ± (i √3) ^ d`. -/
theorem eval_jones_sixthRoot_proved {n : ℕ} (hn : 1 ≤ n)
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (P : Diagram.PD) (o : P.Orientation) (hP : P.IsDiagramOfSphere o K) :
    (∃ (M : Type u) (_ : TopologicalSpace M)
        (p : M → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
        Manifold3.IsDoubleBranchedCover p K.carrier) ∧
      ∀ (M : Type u) [TopologicalSpace M]
        (p : M → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
        Manifold3.IsDoubleBranchedCover p K.carrier →
        ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧
          LaurentPolynomial.eval₂ (Int.castRingHom ℂ)
            (Units.mk0 (Complex.exp (Real.pi * Complex.I / 6)) (Complex.exp_ne_zero _))
              (jones P o) =
            ε * Complex.I ^ (n - 1) * (Complex.I * (Real.sqrt 3 : ℂ)) ^
              Module.finrank (ZMod 3) (((AlgebraicTopology.singularHomologyFunctor
                (ModuleCat.{u} (ZMod 3)) 1).obj (ModuleCat.of (ZMod 3) (ULift.{u} (ZMod 3)))).obj
                  (TopCat.of M)) := by
  refine ⟨Knot.Link.exists_isDoubleBranchedCover K, fun M _ p hp => ?_⟩
  obtain ⟨N, w, L, hPL, hQ, hpc, hiso⟩ :=
    Knot.Link.exists_closureDiagram_addEquiv_abelianization (by omega) hP hp
  obtain ⟨m₀⟩ : Nonempty M := inferInstance
  obtain ⟨e⟩ := hiso m₀
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  set β : Braid.BraidGroup (N + 1) := Braid.BraidGroup.mk (N + 1) (FreeGroup.mk w) with hβ
  -- the first homology with coefficients in `ℤ/3` is the colouring group tensored with `ℤ/3`
  have E1 := Hurewicz.hurewiczLinearEquiv (R := ZMod 3)
    (A₀ := ModuleCat.of (ZMod 3) (ULift.{u} (ZMod 3))) ULift.moduleEquiv m₀
  have E2 : TensorProduct ℤ (ZMod 3) (Additive (Abelianization (FundamentalGroup M m₀)))
      ≃ₗ[ZMod 3]
      TensorProduct ℤ (ZMod 3) ((Fin (N + 1) → ℤ) ⧸ Burau.colouringRelations β) :=
    TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl (ZMod 3) (ZMod 3))
      e.toIntLinearEquiv
  have hfin := (E1.symm.trans E2).finrank_eq
  have hFG : AddGroup.FG ((Fin (N + 1) → ℤ) ⧸ Burau.colouringRelations β) := inferInstance
  have h4 := ZMod.natCard_addMonoidHom_eq_pow_finrank_tensorProduct 3
    ((Fin (N + 1) → ℤ) ⧸ Burau.colouringRelations β)
  have h2 := Burau.card_addMonoidHom_colouringRelations β 3
  -- the modulus of the value of the Jones polynomial
  set x : ℂˣ := Units.mk0 (Complex.exp (Real.pi * Complex.I / 6)) (Complex.exp_ne_zero _) with hx
  have hxv : (x : ℂ) = Complex.exp ((Real.pi / 6 : ℝ) * Complex.I) := by
    rw [hx, Units.val_mk0]
    congr 1
    push_cast
    ring
  have h3 := three_mul_normSq_jonesAt_of_isDiagramOf hPL hQ x hxv
  rw [← hβ, ← h2, h4, ← hfin] at h3
  have hnorm : Complex.normSq (LaurentPolynomial.eval₂ (Int.castRingHom ℂ) x (jones P o)) =
      3 ^ Module.finrank (ZMod 3) (((AlgebraicTopology.singularHomologyFunctor
        (ModuleCat.{u} (ZMod 3)) 1).obj (ModuleCat.of (ZMod 3) (ULift.{u} (ZMod 3)))).obj
          (TopCat.of M)) := by
    rw [eval₂_jones]
    push_cast at h3
    linarith
  -- the modulus determines the value up to sign
  have hk : P.numComponentsB = n := hP.numComponents_eq
  have key := exists_eval₂_jones_exp_eq_of_normSq hP.isPlanar (by omega) o _ hnorm
  rwa [hk] at key

end LinkPoly
