/-
The class of a knot modulo a term of the Vassiliev filtration, its symbol, and the graded pieces
of the filtration.
-/
import Canon.Lemmas.Vassiliev.LinearSymbol
import Canon.Lemmas.Vassiliev.SymbolUnique
import Canon.Lemmas.Vassiliev.SymbolConst
import Canon.Lemmas.Vassiliev.TrefoilUnfolding
import Canon.Lemmas.Vassiliev.KnotDegreeTwo
import Canon.Lemmas.Knot.VassilievFiltration
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# The symbol of the class of a knot modulo the Vassiliev filtration

Let `F_d` be the terms of the Vassiliev filtration of the free `R`-module on the isotopy classes
of knots in `ℝ³`.  The function that sends a knot to its class modulo `F_{d+1}` is a Vassiliev
invariant of order at most `d` with values in an `R`-module, so its symbol is linear on the
space of unframed chord diagrams of order `d`; the values of the symbol are the classes of the
singular knots with `d` double points, which lie in the image of `F_d`, the quotient
`F_d / F_{d+1}`.

* `Vassiliev.knotClass R d`: the class of a knot modulo `F_{d+1}`, an invariant of order at
  most `d`.
* `Vassiliev.gradedIncl R d`: the injective linear map of `F_d / F_{d+1}` into the quotient of
  the free module by `F_{d+1}`.
* `Vassiliev.fourTerm_sup_oneTerm_le_ker_of_forall_exists`: a function that sends every chord
  diagram with `d` chords to the class in `F_d / F_{d+1}` of a singular knot with that chord
  diagram satisfies the four-term and the one-term relations.
* `Vassiliev.forall_apply_eq_mk_iff_isSymbol`: a linear map from the unframed chord diagrams of
  order `d` to `F_d / F_{d+1}` sends the class of the chord diagram of every singular knot to
  the class of the singular knot exactly when, followed by `gradedIncl`, it is the symbol of
  `knotClass`.
* `Vassiliev.surjective_of_isSymbol_knotClass`, `Vassiliev.injective_of_isSymbol_knotClass`:
  such a map is surjective, and over a field of characteristic zero it is injective.
-/

open scoped Manifold

noncomputable section

namespace Vassiliev

open Knot ChordDiagram

variable (R : Type*) [CommRing R] (d : ℕ)

variable {R d} in
/-- The classes of the chord diagrams of order `d` span the space of unframed chord diagrams of
order `d`. -/
theorem span_range_unframedClass :
    Submodule.span R (Set.range (unframedClass R d)) = ⊤ := by
  refine Submodule.map_injective_of_injective (ReducedSpace.degree R 1 d).subtype_injective ?_
  rw [Submodule.map_span, Submodule.map_subtype_top]
  refine congrArg (Submodule.span R) (Set.ext fun x => ⟨?_, ?_⟩)
  · rintro ⟨_, ⟨D, rfl⟩, rfl⟩
    exact ⟨D.1, D.2, rfl⟩
  · rintro ⟨D, hD, rfl⟩
    exact ⟨_, ⟨⟨D, hD⟩, rfl⟩, rfl⟩

/-- The class of a knot of `ℝ³` modulo the term `F_{d+1}` of the Vassiliev filtration of the
free `R`-module on the isotopy classes of knots. -/
def knotClass (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) :
    (Quot (Link.IsotopicB (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
      (M := EuclideanSpace ℝ (Fin 3)) (n := 1)) →₀ R) ⧸
        vassilievFiltration R 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 (d + 1) :=
  Submodule.Quotient.mk (Finsupp.single (Quot.mk _ L) 1)

/-- The class of a knot modulo `F_{d+1}` is a Vassiliev invariant of order at most `d`. -/
theorem isVassilievOfOrderLE_knotClass : Link.IsVassilievOfOrderLE d (knotClass R d) :=
  (vassilievFiltration_succ_le_ker_iff d (Submodule.mkQ (vassilievFiltration R
    𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 (d + 1)))).1
      (Submodule.ker_mkQ _).ge

/-- The alternating sum of the classes of a family of knots is the class of the alternating sum
of their basis elements. -/
theorem sum_knotClass {k : ℕ}
    (T : (Fin k → Bool) → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) :
    ∑ ε : Fin k → Bool, (-1 : ℤ) ^ (Finset.univ.filter fun j => ε j = false).card •
        knotClass R d (T ε) =
      Submodule.Quotient.mk (∑ ε : Fin k → Bool,
        (-1 : ℤ) ^ (Finset.univ.filter fun j => ε j = false).card •
          Finsupp.single (Quot.mk _ (T ε)) (1 : R)) := by
  have h := map_sum (Submodule.mkQ (vassilievFiltration R 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
    (EuclideanSpace ℝ (Fin 3)) 1 (d + 1))) (fun ε : Fin k → Bool =>
      (-1 : ℤ) ^ (Finset.univ.filter fun j => ε j = false).card •
        Finsupp.single (Quot.mk (Link.IsotopicB (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
          (M := EuclideanSpace ℝ (Fin 3)) (n := 1)) (T ε)) (1 : R)) Finset.univ
  rw [Submodule.mkQ_apply] at h
  rw [h]
  exact Finset.sum_congr rfl fun ε _ => (map_zsmul (Submodule.mkQ _) _ _).symm

variable {R d} in
/-- A positive complete resolution is a complete resolution. -/
theorem _root_.Knot.MarkedSingularLink.IsPositiveResolution.isUnsignedResolution {n k : ℕ}
    {K : MarkedSingularLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n k}
    {T : (Fin k → Bool) → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (hT : K.IsPositiveResolution T) : K.IsUnsignedResolution T := by
  obtain ⟨F, hF, -, hc⟩ := hT
  exact ⟨F, hF, hc⟩

variable {R d} in
/-- The alternating sum over a complete resolution of a singular link of `ℝ³` is, up to sign,
the alternating sum over a positive complete resolution. -/
theorem _root_.Knot.MarkedSingularLink.IsUnsignedResolution.exists_isPositiveResolution_sum_eq
    {A : Type*} [AddCommGroup A] {n k : ℕ}
    {K : MarkedSingularLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n k}
    {T : (Fin k → Bool) → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (hT : K.IsUnsignedResolution T)
    (f : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n → A) :
    ∃ (T' : (Fin k → Bool) →
        Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) (m : ℕ),
      K.IsPositiveResolution T' ∧
        ∑ ε : Fin k → Bool, (-1 : ℤ) ^ (Finset.univ.filter fun j => ε j = false).card • f (T ε) =
          (-1 : ℤ) ^ m • ∑ ε : Fin k → Bool,
            (-1 : ℤ) ^ (Finset.univ.filter fun j => ε j = false).card • f (T' ε) := by
  obtain ⟨σ, F, hF, hpos, hc⟩ := hT.exists_xor_pos
  refine ⟨fun ε => T fun j => xor (σ j) (ε j), (Finset.univ.filter fun j => σ j = true).card,
    ⟨F, hF, hpos, hc⟩, ?_⟩
  rw [Cube.sum_xor (fun ε => f (T ε)) σ, smul_smul, ← pow_add, ← two_mul, pow_mul, neg_one_sq,
    one_pow, one_smul]

variable {d} in
/-- Every chord diagram of order `d` on the circle is the chord diagram of a singular knot of
`ℝ³` with `d` double points, which has a positive complete resolution. -/
theorem exists_isPositiveResolution_chordDiagram_eq (D : {D : OnCircles 1 // D.order = d}) :
    ∃ (T : (Fin d → Bool) → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
      (K : MarkedSingularLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 d),
      K.chordDiagram = D.1 ∧ K.IsPositiveResolution T := by
  obtain ⟨k, K, hK⟩ := exists_chordDiagram_eq D.1
  obtain rfl : k = d := by rw [← MarkedSingularLink.order_chordDiagram K, hK, D.2]
  obtain ⟨T, hT⟩ := exists_isPositiveResolution K
  exact ⟨T, K, hK, hT⟩

variable {d} in
/-- The alternating sum of the basis elements of the knots of a positive resolution of a
singular knot with `d` double points lies in the term `F_d` of the Vassiliev filtration. -/
theorem sum_single_mem_vassilievFiltration_of_exists {D : OnCircles 1}
    {T : (Fin d → Bool) → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : ∃ K : MarkedSingularLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 d,
      K.chordDiagram = D ∧ K.IsPositiveResolution T) :
    ∑ ε : Fin d → Bool, (-1 : ℤ) ^ (Finset.univ.filter fun j => ε j = false).card •
      Finsupp.single (Quot.mk (Link.IsotopicB (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
        (M := EuclideanSpace ℝ (Fin 3)) (n := 1)) (T ε)) (1 : R) ∈
      vassilievFiltration R 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 d := by
  obtain ⟨K, -, hT⟩ := h
  exact sum_single_mem_vassilievFiltration K hT.isUnsignedResolution

set_option maxSynthPendingDepth 2 in
/-- The linear map of the quotient `F_d / F_{d+1}` of two terms of the Vassiliev filtration of
knots in `ℝ³` into the quotient of the free module by `F_{d+1}`, induced by the inclusion of
`F_d`. -/
def gradedIncl :
    (↥(vassilievFiltration R 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 d) ⧸
      (vassilievFiltration R 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1
        (d + 1)).submoduleOf
        (vassilievFiltration R 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 d))
      →ₗ[R] (Quot (Link.IsotopicB (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
        (M := EuclideanSpace ℝ (Fin 3)) (n := 1)) →₀ R) ⧸
          vassilievFiltration R 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1
            (d + 1) :=
  Submodule.mapQ _ _ (Submodule.subtype _) le_rfl

set_option maxSynthPendingDepth 2 in
/-- The map `gradedIncl` sends the class of an element of `F_d` modulo `F_{d+1}` to its class
in the quotient of the free module. -/
theorem gradedIncl_mk
    (x : vassilievFiltration R 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 d) :
    gradedIncl R d (Submodule.Quotient.mk x) = Submodule.Quotient.mk x.1 :=
  rfl

set_option maxSynthPendingDepth 2 in
/-- The map `gradedIncl` is injective. -/
theorem gradedIncl_injective : Function.Injective (gradedIncl R d) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro y hy
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  rw [LinearMap.mem_ker, gradedIncl_mk, Submodule.Quotient.mk_eq_zero] at hy
  exact (Submodule.Quotient.mk_eq_zero _).2 hy

set_option maxSynthPendingDepth 2 in
/-- A linear map `φ` from the unframed chord diagrams of order `d` to `F_d / F_{d+1}` sends the
class of the chord diagram of every singular knot with `d` double points to the class of the
singular knot, the alternating sum over a positive complete resolution, exactly when `φ`
followed by the inclusion into the quotient of the free module by `F_{d+1}` is the symbol in
order `d` of the invariant that sends a knot to its class modulo `F_{d+1}`. -/
theorem forall_apply_eq_mk_iff_isSymbol
    (φ : ReducedSpace.degree R 1 d →ₗ[R]
      ↥(vassilievFiltration R 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 d) ⧸
        (vassilievFiltration R 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1
          (d + 1)).submoduleOf
          (vassilievFiltration R 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1
            d)) :
    (∀ (K : MarkedSingularLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 d)
      (T : (Fin d → Bool) → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
      (hK : K.chordDiagram.order = d)
      (x : vassilievFiltration R 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 d),
      K.IsPositiveResolution T →
      (x : Quot (Link.IsotopicB (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
          (M := EuclideanSpace ℝ (Fin 3)) (n := 1)) →₀ R) =
        ∑ ε : Fin d → Bool, (-1 : ℤ) ^ (Finset.univ.filter fun j => ε j = false).card •
          Finsupp.single (Quot.mk _ (T ε)) (1 : R) →
      φ (unframedClass R d ⟨K.chordDiagram, hK⟩) = Submodule.Quotient.mk x) ↔
      IsSymbol d (knotClass R d) fun D => gradedIncl R d (φ (unframedClass R d D)) := by
  constructor
  · intro h D
    refine ⟨D.2.symm ▸ isVassilievOfOrderLE_knotClass R d, fun k K T hKD hT => ?_⟩
    obtain rfl : k = d := by rw [← MarkedSingularLink.order_chordDiagram K, hKD, D.2]
    have hK : K.chordDiagram.order = k := MarkedSingularLink.order_chordDiagram K
    have hD : D = ⟨K.chordDiagram, hK⟩ := Subtype.ext hKD.symm
    show _ = gradedIncl R k (φ (unframedClass R k D))
    rw [sum_knotClass, hD,
      h K T hK ⟨_, sum_single_mem_vassilievFiltration K hT.isUnsignedResolution⟩ hT rfl,
      gradedIncl_mk]
  · intro h K T hK x hT hx
    apply gradedIncl_injective
    rw [gradedIncl_mk, hx, ← sum_knotClass]
    exact ((h ⟨K.chordDiagram, hK⟩).2 d K T rfl hT).symm

set_option maxSynthPendingDepth 2 in
/-- A function that sends every chord diagram with `d` chords to the class in `F_d / F_{d+1}`
of a singular knot with that chord diagram, the alternating sum over a positive complete
resolution, is, followed by the inclusion into the quotient of the free module by `F_{d+1}`,
the symbol in order `d` of the invariant that sends a knot to its class modulo `F_{d+1}`: the
class does not depend on the singular knot. -/
theorem isSymbol_gradedIncl_of_forall_exists
    (s : {D : OnCircles 1 // D.order = d} →
      ↥(vassilievFiltration R 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 d) ⧸
        (vassilievFiltration R 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1
          (d + 1)).submoduleOf
          (vassilievFiltration R 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1
            d))
    (hs : ∀ D : {D : OnCircles 1 // D.order = d},
      ∃ T : (Fin d → Bool) → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
        (∃ K : MarkedSingularLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 d,
          K.chordDiagram = D.1 ∧ K.IsPositiveResolution T) ∧
        ∃ x : vassilievFiltration R 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
            (EuclideanSpace ℝ (Fin 3)) 1 d,
          (x : Quot (Link.IsotopicB (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
              (M := EuclideanSpace ℝ (Fin 3)) (n := 1)) →₀ R) =
            ∑ ε : Fin d → Bool, (-1 : ℤ) ^ (Finset.univ.filter fun j => ε j = false).card •
              Finsupp.single (Quot.mk _ (T ε)) (1 : R) ∧
          s D = Submodule.Quotient.mk x) :
    IsSymbol d (knotClass R d) fun D => gradedIncl R d (s D) := by
  have h0 := isSymbol_braidSymbol (isVassilievOfOrderLE_knotClass R d)
  have e : (fun D => gradedIncl R d (s D)) = braidSymbol d (braidVal (knotClass R d)) := by
    funext D
    obtain ⟨T, ⟨K, hK, hT⟩, x, hx, hsD⟩ := hs D
    rw [hsD, gradedIncl_mk, hx, ← sum_knotClass]
    exact (h0 D).2 d K T hK hT
  rw [e]
  exact h0

set_option maxSynthPendingDepth 2 in
/-- A function that sends every chord diagram with `d` chords to the class in `F_d / F_{d+1}`
of a singular knot with that chord diagram satisfies the four-term and the one-term relations:
its linear extension to the free module on the chord diagrams vanishes on them. -/
theorem fourTerm_sup_oneTerm_le_ker_of_forall_exists
    (s : {D : OnCircles 1 // D.order = d} →
      ↥(vassilievFiltration R 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 d) ⧸
        (vassilievFiltration R 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1
          (d + 1)).submoduleOf
          (vassilievFiltration R 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1
            d))
    (hs : ∀ D : {D : OnCircles 1 // D.order = d},
      ∃ T : (Fin d → Bool) → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
        (∃ K : MarkedSingularLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 d,
          K.chordDiagram = D.1 ∧ K.IsPositiveResolution T) ∧
        ∃ x : vassilievFiltration R 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
            (EuclideanSpace ℝ (Fin 3)) 1 d,
          (x : Quot (Link.IsotopicB (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
              (M := EuclideanSpace ℝ (Fin 3)) (n := 1)) →₀ R) =
            ∑ ε : Fin d → Bool, (-1 : ℤ) ^ (Finset.univ.filter fun j => ε j = false).card •
              Finsupp.single (Quot.mk _ (T ε)) (1 : R) ∧
          s D = Submodule.Quotient.mk x) :
    fourTerm R 1 ⊔ oneTerm R 1 ≤ LinearMap.ker (Finsupp.linearCombination R (extendZero s)) := by
  have h := fourTerm_sup_oneTerm_le_ker_of_isSymbol (R := R) (isVassilievOfOrderLE_knotClass R d)
    (isSymbol_gradedIncl_of_forall_exists R d s hs)
  have e : Finsupp.linearCombination R (extendZero fun D => gradedIncl R d (s D)) =
      gradedIncl R d ∘ₗ Finsupp.linearCombination R (extendZero s) := by
    refine Finsupp.lhom_ext' fun D => LinearMap.ext_ring ?_
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, Finsupp.linearCombination_single,
      one_smul]
    exact (map_extendZero (gradedIncl R d) s D).symm
  intro y hy
  have h1 := h hy
  rw [LinearMap.mem_ker, e, LinearMap.comp_apply] at h1
  rw [LinearMap.mem_ker]
  exact gradedIncl_injective R d (h1.trans (map_zero _).symm)

set_option maxSynthPendingDepth 2 in
/-- The linear map on the unframed chord diagrams of order `d` induced by a function that sends
every chord diagram with `d` chords to the class in `F_d / F_{d+1}` of a singular knot with that
chord diagram is, followed by the inclusion into the quotient of the free module by `F_{d+1}`,
the symbol in order `d` of the invariant that sends a knot to its class modulo `F_{d+1}`. -/
theorem isSymbol_gradedIncl_linearSymbol
    (s : {D : OnCircles 1 // D.order = d} →
      ↥(vassilievFiltration R 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 d) ⧸
        (vassilievFiltration R 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1
          (d + 1)).submoduleOf
          (vassilievFiltration R 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1
            d))
    (hs : ∀ D : {D : OnCircles 1 // D.order = d},
      ∃ T : (Fin d → Bool) → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
        (∃ K : MarkedSingularLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 d,
          K.chordDiagram = D.1 ∧ K.IsPositiveResolution T) ∧
        ∃ x : vassilievFiltration R 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
            (EuclideanSpace ℝ (Fin 3)) 1 d,
          (x : Quot (Link.IsotopicB (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
              (M := EuclideanSpace ℝ (Fin 3)) (n := 1)) →₀ R) =
            ∑ ε : Fin d → Bool, (-1 : ℤ) ^ (Finset.univ.filter fun j => ε j = false).card •
              Finsupp.single (Quot.mk _ (T ε)) (1 : R) ∧
          s D = Submodule.Quotient.mk x) :
    IsSymbol d (knotClass R d) fun D => gradedIncl R d
      (linearSymbol s (fourTerm_sup_oneTerm_le_ker_of_forall_exists R d s hs)
        (unframedClass R d D)) := by
  intro D
  show IsSymbolAt (knotClass R d) D.1 (gradedIncl R d
    (linearSymbol s (fourTerm_sup_oneTerm_le_ker_of_forall_exists R d s hs)
      (unframedClass R d D)))
  rw [linearSymbol_unframedClass]
  exact isSymbol_gradedIncl_of_forall_exists R d s hs D

set_option maxSynthPendingDepth 2 in
/-- A linear map from the unframed chord diagrams of order `d` to `F_d / F_{d+1}` which,
followed by the inclusion into the quotient of the free module by `F_{d+1}`, is the symbol of
the class of a knot, is surjective: `F_d` is spanned by the alternating sums over complete
resolutions of the singular knots with `d` double points, and each of them is, up to sign, the
alternating sum over a positive complete resolution. -/
theorem surjective_of_isSymbol_knotClass
    {φ : ReducedSpace.degree R 1 d →ₗ[R]
      ↥(vassilievFiltration R 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 d) ⧸
        (vassilievFiltration R 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1
          (d + 1)).submoduleOf
          (vassilievFiltration R 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1
            d)}
    (h : IsSymbol d (knotClass R d) fun D => gradedIncl R d (φ (unframedClass R d D))) :
    Function.Surjective φ := by
  have key : ∀ (g : Quot (Link.IsotopicB (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
      (M := EuclideanSpace ℝ (Fin 3)) (n := 1)) →₀ R)
      (hg : g ∈ vassilievFiltration R 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        (EuclideanSpace ℝ (Fin 3)) 1 d),
      (Submodule.Quotient.mk ⟨g, hg⟩ :
        ↥(vassilievFiltration R 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 d) ⧸
          (vassilievFiltration R 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1
            (d + 1)).submoduleOf
            (vassilievFiltration R 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1
              d)) ∈ LinearMap.range φ := by
    intro g hg
    refine Submodule.span_induction (p := fun g hg => (Submodule.Quotient.mk ⟨g, hg⟩ :
        ↥(vassilievFiltration R 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 d) ⧸
          (vassilievFiltration R 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1
            (d + 1)).submoduleOf
            (vassilievFiltration R 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1
              d)) ∈ LinearMap.range φ) ?_ ?_ ?_ ?_ hg
    · rintro g ⟨K, T, hT, rfl⟩
      obtain ⟨T', m, hT', hsum⟩ := hT.exists_isPositiveResolution_sum_eq fun L =>
        Finsupp.single (Quot.mk (Link.IsotopicB (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
          (M := EuclideanSpace ℝ (Fin 3)) (n := 1)) L) (1 : R)
      have h1 := (forall_apply_eq_mk_iff_isSymbol R d φ).2 h K T'
        (MarkedSingularLink.order_chordDiagram K)
        ⟨_, sum_single_mem_vassilievFiltration K hT'.isUnsignedResolution⟩ hT' rfl
      have h2 : (⟨_, Submodule.subset_span ⟨K, T, hT, rfl⟩⟩ :
          ↥(vassilievFiltration R 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 d)) =
          (-1 : ℤ) ^ m •
            ⟨_, sum_single_mem_vassilievFiltration K hT'.isUnsignedResolution⟩ :=
        Subtype.ext hsum
      rw [h2, ← Submodule.mkQ_apply, map_zsmul, Submodule.mkQ_apply, ← h1]
      exact zsmul_mem (LinearMap.mem_range_self φ _) _
    · exact (LinearMap.range φ).zero_mem
    · intro a b ha hb iha ihb
      exact (LinearMap.range φ).add_mem iha ihb
    · intro c a ha iha
      exact (LinearMap.range φ).smul_mem c iha
  intro y
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  exact key x.1 x.2

set_option maxSynthPendingDepth 2 in
/-- Over a field of characteristic zero, a linear map from the unframed chord diagrams of order
`d` to `F_d / F_{d+1}` which, followed by the inclusion into the quotient of the free module by
`F_{d+1}`, is the symbol of the class of a knot, is injective: every linear functional on the
unframed chord diagrams of order `d` is an unframed weight system, hence the symbol of a
Vassiliev invariant of order at most `d`, and this invariant induces a functional on
`F_d / F_{d+1}` through which the given functional factors. -/
theorem injective_of_isSymbol_knotClass {k : Type*} [Field k] [Algebra ℚ k] {d : ℕ}
    {φ : ReducedSpace.degree k 1 d →ₗ[k]
      ↥(vassilievFiltration k 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 d) ⧸
        (vassilievFiltration k 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1
          (d + 1)).submoduleOf
          (vassilievFiltration k 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1
            d)}
    (h : IsSymbol d (knotClass k d) fun D => gradedIncl k d (φ (unframedClass k d D))) :
    Function.Injective φ := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro y hy
  rw [LinearMap.mem_ker] at hy
  refine (Module.forall_dual_apply_eq_zero_iff k y).1 fun f => ?_
  obtain ⟨v, hv⟩ := surjective_symbolMap (R := k) d ((weightFunctional k d).symm f)
  have hsymb : IsSymbol d v.1 ((weightFunctional k d).symm f).1 := hv ▸ isSymbol_symbolMap v
  obtain ⟨ψ, hψ, hker⟩ := v.2.exists_linearMap k
  have hcomp : IsSymbol d v.1 fun D =>
      Submodule.liftQ _ ψ hker (gradedIncl k d (φ (unframedClass k d D))) := by
    have h1 := isSymbol_map h (Submodule.liftQ _ ψ hker).toAddMonoidHom
    have h2 : (fun K => (Submodule.liftQ _ ψ hker).toAddMonoidHom (knotClass k d K)) = v.1 :=
      funext fun K => hψ K
    rw [h2] at h1
    exact h1
  have heq : f = (Submodule.liftQ _ ψ hker ∘ₗ gradedIncl k d) ∘ₗ φ := by
    refine LinearMap.ext_on span_range_unframedClass ?_
    rintro _ ⟨D, rfl⟩
    have h3 := weightFunctional_apply_unframedClass ((weightFunctional k d).symm f) D
    rw [LinearEquiv.apply_symm_apply] at h3
    rw [h3]
    exact isSymbolAt_unique (hsymb D) (hcomp D)
  rw [heq, LinearMap.comp_apply, hy, map_zero]

/-- The alternating sum of the basis elements of the four knots of the positive resolution
`trefoilUnfoldResolution` of the singular knot `trefoilUnfoldSingular`, whose chord diagram is
two crossing chords: the basis element of the left-handed trefoil, named `false` at both double
points, minus that of the trivial knot, since the other three knots are trivial. -/
theorem sum_single_trefoilUnfoldResolution :
    ∑ ε : Fin 2 → Bool, (-1 : ℤ) ^ (Finset.univ.filter fun j => ε j = false).card •
        Finsupp.single (Quot.mk (Link.IsotopicB (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
          (M := EuclideanSpace ℝ (Fin 3)) (n := 1)) (trefoilUnfoldResolution ε)) (1 : R) =
      Finsupp.single (Quot.mk _ leftTrefoil) (1 : R) - Finsupp.single (Quot.mk _ unknot) 1 := by
  have e := Cube.sum_fin_two fun ε => Finsupp.single (Quot.mk (Link.IsotopicB
    (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := EuclideanSpace ℝ (Fin 3)) (n := 1))
      (trefoilUnfoldResolution ε)) (1 : R)
  refine e.trans ?_
  rw [Quot.sound trefoilUnfoldResolution_true_true_isotopic,
    Quot.sound trefoilUnfoldResolution_true_false_isotopic,
    Quot.sound trefoilUnfoldResolution_false_true_isotopic,
    trefoilUnfoldResolution_false_false]
  abel

/-- For knots in `ℝ³` the basis element of the left-handed trefoil minus that of the trivial
knot lies in the term `F_2` of the Vassiliev filtration: it is the alternating sum over a
resolution of a singular knot with two double points. -/
theorem single_leftTrefoil_sub_single_unknot_mem_vassilievFiltration_two :
    Finsupp.single (Quot.mk _ leftTrefoil) (1 : R) - Finsupp.single (Quot.mk _ unknot) 1 ∈
      vassilievFiltration R 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 2 := by
  rw [← sum_single_trefoilUnfoldResolution]
  exact sum_single_mem_vassilievFiltration trefoilUnfoldSingular
    isPositiveResolution_trefoilUnfoldResolution.isUnsignedResolution

/-- Over a nonzero commutative ring that contains the rational numbers, the basis element of
the left-handed trefoil minus that of the trivial knot does not lie in the term `F_3` of the
Vassiliev filtration: a Vassiliev invariant of order at most two tells the two knots apart. -/
theorem single_leftTrefoil_sub_single_unknot_notMem_vassilievFiltration_three [Algebra ℚ R]
    [Nontrivial R] :
    Finsupp.single (Quot.mk _ leftTrefoil) (1 : R) - Finsupp.single (Quot.mk _ unknot) 1 ∉
      vassilievFiltration R 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 3 := by
  obtain ⟨v, hv, h1⟩ := exists_mem_invariantsOfOrderLE_two_sub_eq_one R
  obtain ⟨ψ, hψ, hker⟩ := Link.IsVassilievOfOrderLE.exists_linearMap R hv
  intro hmem
  have h2 := hker hmem
  rw [LinearMap.mem_ker, map_sub, hψ, hψ, h1] at h2
  exact one_ne_zero h2

set_option maxSynthPendingDepth 2 in
/-- The value at the chord diagram without chords: the class of every knot. -/
theorem gradedIncl_apply_empty_of_isSymbol
    {φ : ReducedSpace.degree R 1 0 →ₗ[R]
      ↥(vassilievFiltration R 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 0) ⧸
        (vassilievFiltration R 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1
          (0 + 1)).submoduleOf
          (vassilievFiltration R 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1
            0)}
    (h : IsSymbol 0 (knotClass R 0) fun D => gradedIncl R 0 (φ (unframedClass R 0 D)))
    (h0 : IsCode fun _ : Fin 1 => ([] : List ℕ))
    (hord : (OnCircles.mk (fun _ : Fin 1 => ([] : List ℕ)) h0).order = 0)
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) :
    gradedIncl R 0 (φ (unframedClass R 0 ⟨OnCircles.mk (fun _ => []) h0, hord⟩)) =
      knotClass R 0 L :=
  (IsSymbolAt.apply_eq_of_empty (h := h0) (h ⟨_, hord⟩) L).symm

set_option maxSynthPendingDepth 2 in
/-- The value at the chord diagram of two crossing chords: the class of the left-handed trefoil
minus the class of the trivial knot. -/
theorem gradedIncl_apply_cross_of_isSymbol
    {φ : ReducedSpace.degree R 1 2 →ₗ[R]
      ↥(vassilievFiltration R 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 2) ⧸
        (vassilievFiltration R 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1
          (2 + 1)).submoduleOf
          (vassilievFiltration R 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1
            2)}
    (h : IsSymbol 2 (knotClass R 2) fun D => gradedIncl R 2 (φ (unframedClass R 2 D)))
    (hc : IsCode (k := 1) ![[0, 1, 0, 1]])
    (hord : (OnCircles.mk (k := 1) ![[0, 1, 0, 1]] hc).order = 2) :
    gradedIncl R 2 (φ (unframedClass R 2 ⟨OnCircles.mk ![[0, 1, 0, 1]] hc, hord⟩)) =
      knotClass R 2 leftTrefoil - knotClass R 2 unknot :=
  (apply_leftTrefoil_sub_apply_unknot (knotClass R 2) (isVassilievOfOrderLE_knotClass R 2).1 hc
    (h ⟨_, hord⟩)).symm

set_option maxSynthPendingDepth 2 in
/-- Over a nonzero commutative ring that contains the rational numbers the value at the chord
diagram of two crossing chords is not zero. -/
theorem apply_cross_ne_zero_of_isSymbol [Algebra ℚ R] [Nontrivial R]
    {φ : ReducedSpace.degree R 1 2 →ₗ[R]
      ↥(vassilievFiltration R 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 2) ⧸
        (vassilievFiltration R 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1
          (2 + 1)).submoduleOf
          (vassilievFiltration R 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1
            2)}
    (h : IsSymbol 2 (knotClass R 2) fun D => gradedIncl R 2 (φ (unframedClass R 2 D)))
    (hc : IsCode (k := 1) ![[0, 1, 0, 1]])
    (hord : (OnCircles.mk (k := 1) ![[0, 1, 0, 1]] hc).order = 2) :
    φ (unframedClass R 2 ⟨OnCircles.mk ![[0, 1, 0, 1]] hc, hord⟩) ≠ 0 := by
  intro h0
  have h1 := gradedIncl_apply_cross_of_isSymbol R h hc hord
  rw [h0, map_zero] at h1
  refine single_leftTrefoil_sub_single_unknot_notMem_vassilievFiltration_three R ?_
  rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub]
  exact h1.symm

end Vassiliev

end
