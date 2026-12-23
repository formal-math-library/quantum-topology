/-
Values, uniqueness, surjectivity and injectivity of the canonical map onto the graded pieces of
the Vassiliev filtration of knots.
-/
import Canon.Vassiliev.ChordResolutionMap

/-!
# The canonical map onto the graded pieces of the Vassiliev filtration

Facts on `Vassiliev.chordResolutionMap R d`, the map from the unframed chord diagrams of order
`d` to the quotient `F_d / F_{d+1}` of two terms of the Vassiliev filtration of knots in `ℝ³`.

* `Vassiliev.chordResolutionMap_apply`: the class of the chord diagram of every singular knot
  with `d` double points goes to the class of the singular knot, whatever positive resolution is
  used.
* `Vassiliev.eq_chordResolutionMap`: a linear map with these values is the canonical map.
* `Vassiliev.chordResolutionMap_surjective`, `Vassiliev.chordResolutionMap_injective`: the map
  is surjective, and injective over a field of characteristic zero.
* `Vassiliev.isSymbol_comp_chordResolutionMap`: followed by the map that a Vassiliev invariant
  of order at most `d` induces on `F_d / F_{d+1}`, it is the symbol of the invariant.
* `Vassiliev.chordResolutionMap_apply_empty`, `Vassiliev.chordResolutionMap_apply_cross`: the
  values at the diagram without chords and at the diagram of two crossing chords.
-/

open scoped Manifold

namespace Vassiliev

open Knot ChordDiagram

variable (R : Type*) [CommRing R] (d : ℕ)

/-- The canonical map sends the class of a chord diagram to the class of the singular knot that
was taken for it. -/
theorem chordResolutionMap_unframedClass (D : {D : OnCircles 1 // D.order = d}) :
    chordResolutionMap R d (unframedClass R d D) = resolutionClass R d D :=
  linearSymbol_unframedClass _ _ D

/-- The canonical map, followed by the inclusion of `F_d / F_{d+1}` into the quotient of the
free module by `F_{d+1}`, is the symbol in order `d` of the invariant that sends a knot to its
class modulo `F_{d+1}`. -/
theorem isSymbol_gradedIncl_chordResolutionMap :
    IsSymbol d (knotClass R d) fun D =>
      gradedIncl R d (chordResolutionMap R d (unframedClass R d D)) :=
  isSymbol_gradedIncl_linearSymbol R d (resolutionClass R d) fun D =>
    ⟨_, Classical.choose_spec (exists_isPositiveResolution_chordDiagram_eq D), _, rfl, rfl⟩

variable {R d}

/-- The canonical map sends the class of the chord diagram of a singular knot `K` with `d`
double points to the class of `K` modulo `F_{d+1}`: the class of the element `x` of `F_d` that
is the alternating sum over a positive complete resolution `T` of `K`.  So the class does not
depend on the singular knot and on the resolution that the definition takes. -/
theorem chordResolutionMap_apply
    (K : MarkedSingularLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 d)
    (T : (Fin d → Bool) → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    (hK : K.chordDiagram.order = d)
    (x : vassilievFiltration R 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 d)
    (hT : K.IsPositiveResolution T)
    (hx : (x : Quot (Link.IsotopicB (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
        (M := EuclideanSpace ℝ (Fin 3)) (n := 1)) →₀ R) =
      ∑ ε : Fin d → Bool, (-1 : ℤ) ^ (Finset.univ.filter fun j => ε j = false).card •
        Finsupp.single (Quot.mk _ (T ε)) (1 : R)) :
    chordResolutionMap R d (unframedClass R d ⟨K.chordDiagram, hK⟩) = GradedPiece.mk R d x :=
  (forall_apply_eq_mk_iff_isSymbol R d (chordResolutionMap R d)).2
    (isSymbol_gradedIncl_chordResolutionMap R d) K T hK x hT hx

/-- A linear map that sends the class of the chord diagram of every singular knot with `d`
double points to the class of the singular knot modulo `F_{d+1}` is the canonical map: the
classes of the chord diagrams span their space, and every chord diagram is the chord diagram of
a singular knot. -/
theorem eq_chordResolutionMap {φ : ReducedSpace.degree R 1 d →ₗ[R] GradedPiece R d}
    (h : ∀ (K : MarkedSingularLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 d)
      (T : (Fin d → Bool) → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
      (hK : K.chordDiagram.order = d)
      (x : vassilievFiltration R 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 d),
      K.IsPositiveResolution T →
      (x : Quot (Link.IsotopicB (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
          (M := EuclideanSpace ℝ (Fin 3)) (n := 1)) →₀ R) =
        ∑ ε : Fin d → Bool, (-1 : ℤ) ^ (Finset.univ.filter fun j => ε j = false).card •
          Finsupp.single (Quot.mk _ (T ε)) (1 : R) →
      φ (unframedClass R d ⟨K.chordDiagram, hK⟩) = GradedPiece.mk R d x) :
    φ = chordResolutionMap R d := by
  refine LinearMap.ext_on span_range_unframedClass ?_
  rintro _ ⟨D, rfl⟩
  obtain ⟨T, K, hK, hT⟩ := exists_isPositiveResolution_chordDiagram_eq D
  have hD : D = ⟨K.chordDiagram, hK ▸ D.2⟩ := Subtype.ext hK.symm
  rw [hD, h K T _ ⟨_, sum_single_mem_vassilievFiltration K hT.isUnsignedResolution⟩ hT rfl,
    chordResolutionMap_apply K T _
      ⟨_, sum_single_mem_vassilievFiltration K hT.isUnsignedResolution⟩ hT rfl]

variable (R d) in
/-- The canonical map is surjective: `F_d` is spanned by the singular knots with `d` double
points. -/
theorem chordResolutionMap_surjective : Function.Surjective (chordResolutionMap R d) :=
  surjective_of_isSymbol_knotClass R d (isSymbol_gradedIncl_chordResolutionMap R d)

/-- Over a field of characteristic zero the canonical map is injective: every unframed weight
system is the symbol of a Vassiliev invariant. -/
theorem chordResolutionMap_injective (k : Type*) [Field k] [Algebra ℚ k] (d : ℕ) :
    Function.Injective (chordResolutionMap k d) :=
  injective_of_isSymbol_knotClass (isSymbol_gradedIncl_chordResolutionMap k d)

/-- The canonical map computes symbols.  Let `ψ` be a linear map on the free module on the
isotopy classes of knots, the linear extension of an invariant `v` of knots, and let `ψ'` be a
linear map on `F_d / F_{d+1}` that takes at the class of an element of `F_d` the value of `ψ`,
as the map induced by `ψ` does when `ψ` vanishes on `F_{d+1}`, that is, when `v` is a Vassiliev
invariant of order at most `d`.  Then `ψ'` after the canonical map is the symbol of `v` in order
`d`. -/
theorem isSymbol_comp_chordResolutionMap {A : Type*} [AddCommGroup A] [Module R A]
    (ψ : (Quot (Link.IsotopicB (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
      (M := EuclideanSpace ℝ (Fin 3)) (n := 1)) →₀ R) →ₗ[R] A)
    (ψ' : GradedPiece R d →ₗ[R] A)
    (h : ∀ x : vassilievFiltration R 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (EuclideanSpace ℝ (Fin 3)) 1 d, ψ' (GradedPiece.mk R d x) = ψ x) :
    IsSymbol d (fun L => ψ (Finsupp.single (Quot.mk _ L) 1))
      fun D => ψ' (chordResolutionMap R d (unframedClass R d D)) := by
  intro D
  have hker : vassilievFiltration R 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1
      (d + 1) ≤ LinearMap.ker ψ := fun x hx => by
    have hxd := vassilievFiltration_antitone (R := R) (Nat.le_succ d) hx
    have h0 : GradedPiece.mk R d ⟨x, hxd⟩ = 0 := (Submodule.Quotient.mk_eq_zero _).2 hx
    rw [LinearMap.mem_ker, ← h ⟨x, hxd⟩, h0, map_zero]
  refine ⟨D.2.symm ▸ (vassilievFiltration_succ_le_ker_iff d ψ).1 hker, fun k K T hKD hT => ?_⟩
  obtain rfl : k = d := by rw [← MarkedSingularLink.order_chordDiagram K, hKD, D.2]
  have hD : D = ⟨K.chordDiagram, MarkedSingularLink.order_chordDiagram K⟩ := Subtype.ext hKD.symm
  show _ = ψ' (chordResolutionMap R k (unframedClass R k D))
  rw [hD, chordResolutionMap_apply K T _
    ⟨_, sum_single_mem_vassilievFiltration K hT.isUnsignedResolution⟩ hT rfl, h, map_sum]
  exact Finset.sum_congr rfl fun ε _ => (map_zsmul ψ _ _).symm

/-- In degree zero the canonical map sends the class of the chord diagram without chords to the
class of any knot modulo `F_1`. -/
theorem chordResolutionMap_apply_empty
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    (hx : Finsupp.single (Quot.mk _ L) (1 : R) ∈
      vassilievFiltration R 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 0) :
    chordResolutionMap R 0
        (unframedClass R 0 ⟨OnCircles.mk (fun _ : Fin 1 => []) (by decide), by decide⟩) =
      GradedPiece.mk R 0 ⟨_, hx⟩ := by
  apply gradedIncl_injective
  exact gradedIncl_apply_empty_of_isSymbol R (isSymbol_gradedIncl_chordResolutionMap R 0)
    (by decide) (by decide) L

variable (R) in
/-- In degree two the canonical map sends the class of the diagram of two crossing chords to the
class modulo `F_3` of the left-handed trefoil minus the trivial knot. -/
theorem chordResolutionMap_apply_cross :
    chordResolutionMap R 2
        (unframedClass R 2 ⟨OnCircles.mk ![[0, 1, 0, 1]] (by decide), by decide⟩) =
      GradedPiece.mk R 2
        ⟨_, single_leftTrefoil_sub_single_unknot_mem_vassilievFiltration_two R⟩ := by
  apply gradedIncl_injective
  exact gradedIncl_apply_cross_of_isSymbol R (isSymbol_gradedIncl_chordResolutionMap R 2)
    (by decide) (by decide)

variable (R) in
/-- Over a nonzero commutative ring that contains the rational numbers, the canonical map of
degree two is not zero at the diagram of two crossing chords. -/
theorem chordResolutionMap_apply_cross_ne_zero [Algebra ℚ R] [Nontrivial R] :
    chordResolutionMap R 2
        (unframedClass R 2 ⟨OnCircles.mk ![[0, 1, 0, 1]] (by decide), by decide⟩) ≠ 0 :=
  apply_cross_ne_zero_of_isSymbol R (isSymbol_gradedIncl_chordResolutionMap R 2) (by decide)
    (by decide)

end Vassiliev
