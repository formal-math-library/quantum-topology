/-
The rational part of a combination of chord diagrams on strands, and the descent from an
associator to a rational associator.
-/
import Canon.StrandChord.Associator
import Canon.Lemmas.StrandChord.TwistInduction
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# The rational part of a combination of chord diagrams, and rational associators

Let `R` be a commutative `ℚ`-algebra and `ρ : R → ℚ` a `ℚ`-linear form.  Replacing every
coefficient `c` of a combination of chord diagrams by the rational number `ρ c` is an additive
map of the algebra of chord diagrams over `R`, the *rational part* with respect to `ρ`.  It
commutes with the cabling maps, preserves the degree, and is multiplicative as soon as one of
the two factors is itself a rational part.  When `ρ 1 = 1` it fixes the rational combinations of
diagrams.

Term by term, the rational part acts on the completed algebras.  There it is multiplicative one
degree beyond the degrees in which both factors are rational.  Hence the rational part of an
associator that is rational below degree `n + 1` satisfies the axioms of an associator below
degree `n + 2`, and an induction on the degree, in which an associator below a degree is
replaced by a twist of a given associator, produces a rational associator from any associator.

## Main definitions

* `StrandChord.ChordAlgebra.ratPart ρ`: the rational part in the algebra of chord diagrams.
* `StrandChord.CompletedChordAlgebra.ratPart ρ`: the rational part in the completed algebra.

## Main statements

* `StrandChord.ChordAlgebra.ratPart_smul_of`: the value on a multiple of a diagram.
* `StrandChord.ChordAlgebra.ratPart_pull`: compatibility with the cabling maps.
* `StrandChord.ChordAlgebra.ratPart_ratPart_mul`, `StrandChord.ChordAlgebra.ratPart_mul_ratPart`:
  multiplicativity when one factor is a rational part.
* `StrandChord.CompletedChordAlgebra.ratPart_mul_sub_mem_degreeGE`: multiplicativity of the
  rational part one degree beyond the degrees in which both factors are rational.
* `StrandChord.IsAssociator.isAssociatorBelow_ratPart`: the step of the descent.
* `StrandChord.exists_isRational_isAssociator`,
  `StrandChord.exists_rational_associator_of_isAssociator`: a rational associator exists as
  soon as an associator exists.
-/

namespace StrandChord

/-! ### The rational part in the algebra of chord diagrams -/

namespace ChordAlgebra

variable {R : Type*} [CommRing R] [Algebra ℚ R] {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]

/-- The additive map from combinations of diagrams to the algebra of chord diagrams that sends
a multiple `c D` of a diagram to the class of `D` times the rational number `ρ c`. -/
noncomputable def ratPartAux (ρ : R →ₗ[ℚ] ℚ) :
    MonoidAlgebra R (Diagram ι) →+ ChordAlgebra R ι :=
  (Finsupp.liftAddHom fun D : Diagram ι =>
    ((smulAddHom R (ChordAlgebra R ι)).flip (of R ι D)).comp
      ((algebraMap ℚ R).toAddMonoidHom.comp ρ.toAddMonoidHom)).comp
    MonoidAlgebra.coeffAddEquiv.toAddMonoidHom

/-- The value of `ratPartAux` on a multiple of a diagram. -/
theorem ratPartAux_single (ρ : R →ₗ[ℚ] ℚ) (D : Diagram ι) (c : R) :
    ratPartAux ρ (MonoidAlgebra.single D c) = algebraMap ℚ R (ρ c) • of R ι D := by
  simp [ratPartAux]

omit [Algebra ℚ R] in
/-- The class of a multiple of a diagram. -/
theorem mk_single (D : Diagram ι) (c : R) :
    mk R ι (MonoidAlgebra.single D c) = c • of R ι D := by
  have h : MonoidAlgebra.single D c = c • MonoidAlgebra.of R (Diagram ι) D := by
    rw [MonoidAlgebra.of_apply, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
  rw [h, map_smul]
  rfl

/-- The map `ratPartAux` is not changed when a four-term relation is multiplied on both
sides. -/
theorem ratPartAux_mul_mul (ρ : R →ₗ[ℚ] ℚ) (u v x y : MonoidAlgebra R (Diagram ι))
    (hxy : FourTermRel R ι x y) : ratPartAux ρ (u * x * v) = ratPartAux ρ (u * y * v) := by
  have hmk : mk R ι x = mk R ι y := RingQuot.mkAlgHom_rel R hxy
  induction u using MonoidAlgebra.induction_linear with
  | zero => simp
  | add u₁ u₂ h₁ h₂ => simp only [add_mul, map_add, h₁, h₂]
  | single E c =>
    induction v using MonoidAlgebra.induction_linear with
    | zero => simp
    | add v₁ v₂ h₁ h₂ => simp only [mul_add, map_add, h₁, h₂]
    | single E' c' =>
      obtain ⟨D, p, q, r, -, rfl, rfl⟩ := hxy
      have key : ∀ F F' : Diagram ι,
          ratPartAux ρ (MonoidAlgebra.single E c *
            (MonoidAlgebra.of R (Diagram ι) F + MonoidAlgebra.of R (Diagram ι) F') *
            MonoidAlgebra.single E' c') =
          algebraMap ℚ R (ρ (c * c')) • (of R ι E *
            mk R ι (MonoidAlgebra.of R (Diagram ι) F + MonoidAlgebra.of R (Diagram ι) F') *
            of R ι E') := by
        intro F F'
        simp only [MonoidAlgebra.of_apply, mul_add, add_mul, MonoidAlgebra.single_mul_single,
          mul_one, map_add, ratPartAux_single, mk_single, one_smul, smul_add, map_mul]
      rw [key, key, hmk]

/-- The rational part of a combination of diagrams with respect to a `ℚ`-linear form `ρ` on the
scalars: the additive map of the algebra of chord diagrams that replaces each coefficient `c`
of a diagram by the rational number `ρ c`. -/
noncomputable def ratPart (ρ : R →ₗ[ℚ] ℚ) : ChordAlgebra R ι →+ ChordAlgebra R ι :=
  RingQuot.addLift (FourTermRel R ι) (ratPartAux ρ) (ratPartAux_mul_mul ρ)

/-- The rational part of the class of a combination of diagrams. -/
theorem ratPart_mk (ρ : R →ₗ[ℚ] ℚ) (y : MonoidAlgebra R (Diagram ι)) :
    ratPart ρ (mk R ι y) = ratPartAux ρ y := by
  have h : mk R ι y = RingQuot.mkRingHom (FourTermRel R ι) y := by
    unfold mk
    rw [← RingQuot.mkAlgHom_coe R]
    rfl
  exact (congrArg (ratPart ρ) h).trans (RingQuot.addLift_mkRingHom _ _ _ y)

/-- The rational part of a multiple of a diagram. -/
theorem ratPart_smul_of (ρ : R →ₗ[ℚ] ℚ) (c : R) (D : Diagram ι) :
    ratPart ρ (c • of R ι D) = algebraMap ℚ R (ρ c) • of R ι D := by
  rw [← mk_single, ratPart_mk, ratPartAux_single]

omit [Algebra ℚ R] in
/-- A property of the elements of the algebra of chord diagrams that holds for `0`, for the
multiples of the classes of diagrams and for sums holds for every element. -/
theorem induction_smul_of {motive : ChordAlgebra R ι → Prop} (x : ChordAlgebra R ι)
    (zero : motive 0) (add : ∀ a b, motive a → motive b → motive (a + b))
    (smul_of : ∀ (c : R) (D : Diagram ι), motive (c • of R ι D)) : motive x := by
  have hx : x ∈ Submodule.span R (Set.range (of R ι)) := by
    rw [span_range_of]
    exact Submodule.mem_top
  induction hx using Submodule.closure_induction with
  | zero => exact zero
  | add a b _ _ ha hb => exact add a b ha hb
  | smul_mem c a ha =>
    obtain ⟨D, rfl⟩ := ha
    exact smul_of c D

/-- The rational part commutes with the cabling maps. -/
theorem ratPart_pull [Fintype κ] (ρ : R →ₗ[ℚ] ℚ) (f : κ → Option ι) (x : ChordAlgebra R ι) :
    ratPart ρ (pull R f x) = pull R f (ratPart ρ x) := by
  induction x using induction_smul_of with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | smul_of c D =>
    have h : ∀ a : R, pull R f (a • of R ι D) =
        ((D.lifts f).map fun E => a • of R κ E).sum := by
      intro a
      rw [map_smul, pull_of, Multiset.smul_sum, Multiset.map_map]
      rfl
    rw [ratPart_smul_of, h, h, map_multiset_sum, Multiset.map_map]
    congr 1
    exact Multiset.map_congr rfl fun E _ => ratPart_smul_of ρ c E

/-- The rational part of an element of degree `d` is a rational combination of diagrams with
`d` chords. -/
theorem exists_ratPart_eq_sum (ρ : R →ₗ[ℚ] ℚ) {d : ℕ} {x : ChordAlgebra R ι}
    (hx : x ∈ degreePart R ι d) :
    ∃ (s : Finset (Diagram ι)) (c : Diagram ι → ℚ), (∀ D ∈ s, D.degree = d) ∧
      ratPart ρ x = ∑ D ∈ s, algebraMap ℚ R (c D) • of R ι D := by
  unfold degreePart at hx
  obtain ⟨l, hl, rfl⟩ := (Finsupp.mem_span_image_iff_linearCombination R).1 hx
  refine ⟨l.support, fun D => ρ (l D), fun D hD => hl hD, ?_⟩
  rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
  exact Finset.sum_congr rfl fun D _ => ratPart_smul_of ρ (l D) D

/-- The rational part preserves the degree. -/
theorem ratPart_mem_degreePart (ρ : R →ₗ[ℚ] ℚ) {d : ℕ} {x : ChordAlgebra R ι}
    (hx : x ∈ degreePart R ι d) : ratPart ρ x ∈ degreePart R ι d := by
  obtain ⟨s, c, hs, h⟩ := exists_ratPart_eq_sum ρ hx
  rw [h]
  exact Submodule.sum_mem _ fun D hD =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨D, hs D hD, rfl⟩)

/-- When `ρ 1 = 1`, a rational combination of diagrams is its own rational part. -/
theorem ratPart_sum_smul_of (ρ : R →ₗ[ℚ] ℚ) (hρ : ρ 1 = 1) (s : Finset (Diagram ι))
    (c : Diagram ι → ℚ) :
    ratPart ρ (∑ D ∈ s, algebraMap ℚ R (c D) • of R ι D) =
      ∑ D ∈ s, algebraMap ℚ R (c D) • of R ι D := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun D _ => ?_
  have h : ρ (algebraMap ℚ R (c D)) = c D := by
    rw [Algebra.algebraMap_eq_smul_one, map_smul, hρ, smul_eq_mul, mul_one]
  rw [ratPart_smul_of, h]

/-- When `ρ 1 = 1`, the rational part of the unit is the unit. -/
theorem ratPart_one (ρ : R →ₗ[ℚ] ℚ) (hρ : ρ 1 = 1) : ratPart ρ (1 : ChordAlgebra R ι) = 1 := by
  have h : (1 : ChordAlgebra R ι) = (1 : R) • of R ι 1 := by rw [map_one, one_smul]
  rw [h, ratPart_smul_of, hρ, map_one]

/-- The rational part is multiplicative when the first factor is a rational part. -/
theorem ratPart_ratPart_mul (ρ : R →ₗ[ℚ] ℚ) (a x : ChordAlgebra R ι) :
    ratPart ρ (ratPart ρ a * x) = ratPart ρ a * ratPart ρ x := by
  induction a using induction_smul_of with
  | zero => simp
  | add a b ha hb => simp only [map_add, add_mul, ha, hb]
  | smul_of c D =>
    induction x using induction_smul_of with
    | zero => simp
    | add a b ha hb => simp only [map_add, mul_add, ha, hb]
    | smul_of c' D' =>
      have h : ρ (algebraMap ℚ R (ρ c) * c') = ρ c * ρ c' := by
        rw [← Algebra.smul_def, map_smul, smul_eq_mul]
      rw [ratPart_smul_of, ratPart_smul_of, smul_mul_smul_comm, smul_mul_smul_comm, ← map_mul,
        ratPart_smul_of, h, map_mul]

/-- The rational part is multiplicative when the second factor is a rational part. -/
theorem ratPart_mul_ratPart (ρ : R →ₗ[ℚ] ℚ) (x a : ChordAlgebra R ι) :
    ratPart ρ (x * ratPart ρ a) = ratPart ρ x * ratPart ρ a := by
  induction a using induction_smul_of with
  | zero => simp
  | add a b ha hb => simp only [map_add, mul_add, ha, hb]
  | smul_of c D =>
    induction x using induction_smul_of with
    | zero => simp
    | add a b ha hb => simp only [map_add, add_mul, ha, hb]
    | smul_of c' D' =>
      have h : ρ (c' * algebraMap ℚ R (ρ c)) = ρ c' * ρ c := by
        rw [mul_comm c', ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
      rw [ratPart_smul_of, ratPart_smul_of, smul_mul_smul_comm, smul_mul_smul_comm, ← map_mul,
        ratPart_smul_of, h, map_mul]

end ChordAlgebra

/-! ### The rational part in the completed algebra -/

namespace CompletedChordAlgebra

variable {R : Type*} [CommRing R] [Algebra ℚ R] {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]

/-- The element of the completed algebra whose terms are the rational parts of the terms of a
given element. -/
noncomputable def ratPartFun (ρ : R →ₗ[ℚ] ℚ) (x : CompletedChordAlgebra R ι) :
    CompletedChordAlgebra R ι :=
  GradedCompletion.mk (ChordAlgebra.degreePart R ι) fun d =>
    ⟨ChordAlgebra.ratPart ρ (GradedCompletion.component (ChordAlgebra.degreePart R ι) d x),
      ChordAlgebra.ratPart_mem_degreePart ρ (GradedCompletion.component_mem d x)⟩

/-- The terms of the element built from the rational parts of the terms. -/
theorem component_ratPartFun (ρ : R →ₗ[ℚ] ℚ) (d : ℕ) (x : CompletedChordAlgebra R ι) :
    GradedCompletion.component (ChordAlgebra.degreePart R ι) d (ratPartFun ρ x) =
      ChordAlgebra.ratPart ρ (GradedCompletion.component (ChordAlgebra.degreePart R ι) d x) :=
  GradedCompletion.component_mk _ d

/-- The rational part of an element of the completed algebra of chord diagrams, term by term. -/
noncomputable def ratPart (ρ : R →ₗ[ℚ] ℚ) :
    CompletedChordAlgebra R ι →+ CompletedChordAlgebra R ι where
  toFun := ratPartFun ρ
  map_zero' := by
    apply GradedCompletion.ext
    intro d
    rw [component_ratPartFun, map_zero, map_zero]
  map_add' x y := by
    apply GradedCompletion.ext
    intro d
    rw [component_ratPartFun, map_add, map_add, map_add, component_ratPartFun,
      component_ratPartFun]

/-- The terms of the rational part. -/
theorem component_ratPart (ρ : R →ₗ[ℚ] ℚ) (d : ℕ) (x : CompletedChordAlgebra R ι) :
    GradedCompletion.component (ChordAlgebra.degreePart R ι) d (ratPart ρ x) =
      ChordAlgebra.ratPart ρ (GradedCompletion.component (ChordAlgebra.degreePart R ι) d x) :=
  component_ratPartFun ρ d x

/-- The rational part commutes with the cabling maps of the completed algebras. -/
theorem ratPart_pull [Fintype κ] (ρ : R →ₗ[ℚ] ℚ) (f : κ → Option ι)
    (x : CompletedChordAlgebra R ι) : ratPart ρ (pull R f x) = pull R f (ratPart ρ x) := by
  apply GradedCompletion.ext
  intro d
  rw [component_ratPart, component_pull, component_pull, component_ratPart,
    ChordAlgebra.ratPart_pull]

/-- The rational part preserves the filtration by the degree. -/
theorem ratPart_mem_degreeGE (ρ : R →ₗ[ℚ] ℚ) {n : ℕ} {x : CompletedChordAlgebra R ι}
    (hx : x ∈ GradedCompletion.degreeGE (ChordAlgebra.degreePart R ι) n) :
    ratPart ρ x ∈ GradedCompletion.degreeGE (ChordAlgebra.degreePart R ι) n := by
  rw [GradedCompletion.mem_degreeGE] at hx ⊢
  intro d hd
  rw [component_ratPart, hx d hd, map_zero]

/-- A rational part is rational. -/
theorem isRational_ratPart (ρ : R →ₗ[ℚ] ℚ) (x : CompletedChordAlgebra R ι) :
    IsRational R (ratPart ρ x) := by
  intro d
  obtain ⟨s, c, hs, hc⟩ := ChordAlgebra.exists_ratPart_eq_sum ρ
    (GradedCompletion.component_mem (𝒜 := ChordAlgebra.degreePart R ι) d x)
  exact ⟨s, c, hs, by rw [component_ratPart, hc]⟩

/-- When `ρ 1 = 1`, a rational element is its own rational part. -/
theorem ratPart_eq_of_isRational (ρ : R →ₗ[ℚ] ℚ) (hρ : ρ 1 = 1)
    {x : CompletedChordAlgebra R ι} (hx : IsRational R x) : ratPart ρ x = x := by
  apply GradedCompletion.ext
  intro d
  obtain ⟨s, c, -, hc⟩ := hx d
  rw [component_ratPart, hc, ChordAlgebra.ratPart_sum_smul_of ρ hρ]

/-- When `ρ 1 = 1`, the rational part of the unit is the unit. -/
theorem ratPart_one (ρ : R →ₗ[ℚ] ℚ) (hρ : ρ 1 = 1) :
    ratPart ρ (1 : CompletedChordAlgebra R ι) = 1 := by
  apply GradedCompletion.ext
  intro d
  rw [component_ratPart, GradedCompletion.component_one]
  split_ifs
  · exact ChordAlgebra.ratPart_one ρ hρ
  · exact map_zero _

omit [Algebra ℚ R] in
/-- The class of a power of a diagram in the completed algebra. -/
theorem ofDiagram_pow (D : Diagram ι) (n : ℕ) :
    ofDiagram R (D ^ n) = ofDiagram R D ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, ofDiagram_one]
  | succ k ih => rw [pow_succ, pow_succ, ofDiagram_mul, ih]

/-- The number of chords of a power of the diagram with one chord. -/
theorem _root_.StrandChord.Diagram.degree_chord_pow (i j : ι) (n : ℕ) :
    (Diagram.chord i j ^ n).degree = n := by
  induction n with
  | zero => rw [pow_zero, Diagram.degree_one]
  | succ k ih => rw [pow_succ, Diagram.degree_mul, ih, Diagram.degree_chord]

/-- The element `R_ij = exp(u_ij / 2)` is rational. -/
theorem isRational_rMatrix (i j : ι) : IsRational R (rMatrix R i j).val := by
  intro d
  refine ⟨{Diagram.chord i j ^ d}, fun _ => (d.factorial : ℚ)⁻¹ * 2⁻¹ ^ d, ?_, ?_⟩
  · intro D hD
    rw [Finset.mem_singleton.mp hD, Diagram.degree_chord_pow]
  · rw [Finset.sum_singleton]
    have hpow : ∀ n : ℕ, halfChord R i j ^ n =
        algebraMap ℚ R (2⁻¹ ^ n) • ofDiagram R (Diagram.chord i j ^ n) := by
      intro n
      unfold halfChord
      rw [smul_pow, ofDiagram_pow, map_pow]
    show GradedCompletion.component _ d (GradedCompletion.exp (halfChord R i j)) = _
    rw [GradedCompletion.component_exp, Finset.sum_eq_single d]
    · rw [hpow, map_smul, component_ofDiagram, if_pos (Diagram.degree_chord_pow i j d).symm,
        smul_smul, ← map_mul]
    · intro n _ hn
      rw [hpow, map_smul, component_ofDiagram, if_neg, smul_zero, smul_zero]
      rw [Diagram.degree_chord_pow]
      exact fun h => hn h.symm
    · intro h
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self d)) h

/-- The rational part is multiplicative one degree beyond the degrees in which both factors are
rational: if `x` and `y` agree with their rational parts below degree `n + 1`, then the rational
part of `x * y` agrees with the product of the rational parts below degree `n + 2`. -/
theorem ratPart_mul_sub_mem_degreeGE (ρ : R →ₗ[ℚ] ℚ) {n : ℕ}
    {x y : CompletedChordAlgebra R ι}
    (hx : x - ratPart ρ x ∈ GradedCompletion.degreeGE (ChordAlgebra.degreePart R ι) (n + 1))
    (hy : y - ratPart ρ y ∈ GradedCompletion.degreeGE (ChordAlgebra.degreePart R ι) (n + 1)) :
    ratPart ρ (x * y) - ratPart ρ x * ratPart ρ y ∈
      GradedCompletion.degreeGE (ChordAlgebra.degreePart R ι) (n + 2) := by
  rw [GradedCompletion.mem_degreeGE] at hx hy ⊢
  intro d hd
  rw [map_sub, sub_eq_zero, component_ratPart, GradedCompletion.component_mul,
    GradedCompletion.component_mul, map_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [component_ratPart, component_ratPart]
  have hp' : p.1 + p.2 = d := Finset.mem_antidiagonal.mp hp
  by_cases h1 : p.1 < n + 1
  · have e := hx p.1 h1
    rw [map_sub, component_ratPart, sub_eq_zero] at e
    exact (congrArg (fun t => ChordAlgebra.ratPart ρ
      (t * GradedCompletion.component (ChordAlgebra.degreePart R ι) p.2 y)) e).trans
      (ChordAlgebra.ratPart_ratPart_mul ρ _ _)
  · have e := hy p.2 (by omega)
    rw [map_sub, component_ratPart, sub_eq_zero] at e
    exact (congrArg (fun t => ChordAlgebra.ratPart ρ
      (GradedCompletion.component (ChordAlgebra.degreePart R ι) p.1 x * t)) e).trans
      (ChordAlgebra.ratPart_mul_ratPart ρ _ _)

/-- A product of elements that agree with their rational parts below degree `n + 1` agrees with
its rational part below degree `n + 1`. -/
theorem mul_sub_ratPart_mul_mem_degreeGE (ρ : R →ₗ[ℚ] ℚ) {n : ℕ}
    {x y : CompletedChordAlgebra R ι}
    (hx : x - ratPart ρ x ∈ GradedCompletion.degreeGE (ChordAlgebra.degreePart R ι) (n + 1))
    (hy : y - ratPart ρ y ∈ GradedCompletion.degreeGE (ChordAlgebra.degreePart R ι) (n + 1)) :
    x * y - ratPart ρ (x * y) ∈
      GradedCompletion.degreeGE (ChordAlgebra.degreePart R ι) (n + 1) := by
  have e : x * y - ratPart ρ (x * y) = (x * y - ratPart ρ x * ratPart ρ y) -
      (ratPart ρ (x * y) - ratPart ρ x * ratPart ρ y) := by abel
  rw [e]
  exact Submodule.sub_mem _ (GradedCompletion.mul_sub_mul_mem_degreeGE_of_sub_mem hx hy)
    (GradedCompletion.degreeGE_antitone _ (Nat.le_succ _) (ratPart_mul_sub_mem_degreeGE ρ hx hy))

/-- The rational part of a product of three factors that agree with their rational parts below
degree `n + 1` agrees with the product of the rational parts below degree `n + 2`. -/
theorem ratPart_mul_mul_sub_mem_degreeGE (ρ : R →ₗ[ℚ] ℚ) {n : ℕ}
    {x y z : CompletedChordAlgebra R ι}
    (hx : x - ratPart ρ x ∈ GradedCompletion.degreeGE (ChordAlgebra.degreePart R ι) (n + 1))
    (hy : y - ratPart ρ y ∈ GradedCompletion.degreeGE (ChordAlgebra.degreePart R ι) (n + 1))
    (hz : z - ratPart ρ z ∈ GradedCompletion.degreeGE (ChordAlgebra.degreePart R ι) (n + 1)) :
    ratPart ρ (x * y * z) - ratPart ρ x * ratPart ρ y * ratPart ρ z ∈
      GradedCompletion.degreeGE (ChordAlgebra.degreePart R ι) (n + 2) := by
  have e : ratPart ρ (x * y * z) - ratPart ρ x * ratPart ρ y * ratPart ρ z =
      (ratPart ρ (x * y * z) - ratPart ρ (x * y) * ratPart ρ z) +
        (ratPart ρ (x * y) - ratPart ρ x * ratPart ρ y) * ratPart ρ z := by
    rw [sub_mul]
    abel
  rw [e]
  exact Submodule.add_mem _
    (ratPart_mul_sub_mem_degreeGE ρ (mul_sub_ratPart_mul_mem_degreeGE ρ hx hy) hz)
    (GradedCompletion.mul_mem_degreeGE_of_mem_left (ratPart_mul_sub_mem_degreeGE ρ hx hy) _)

end CompletedChordAlgebra

/-! ### DS: descent to a rational associator -/

open CompletedChordAlgebra

variable (R : Type*) [CommRing R] [Algebra ℚ R]

/-- The rational part of an associator that agrees with its rational part below degree `n + 1`
satisfies the axioms of an associator below degree `n + 2`. -/
theorem IsAssociator.isAssociatorBelow_ratPart (ρ : R →ₗ[ℚ] ℚ) (hρ : ρ 1 = 1)
    {Ψ : CompletedChordAlgebra R (Fin 3)} (hΨ : IsAssociator R Ψ) {n : ℕ}
    (h : Ψ - ratPart ρ Ψ ∈ GradedCompletion.degreeGE (ChordAlgebra.degreePart R (Fin 3)) (n + 1)) :
    IsAssociatorBelow R (n + 2) (ratPart ρ Ψ) := by
  have hP : ∀ {κ : Type} [Fintype κ] [DecidableEq κ] (g : κ → Option (Fin 3)),
      pull R g Ψ - ratPart ρ (pull R g Ψ) ∈
        GradedCompletion.degreeGE (ChordAlgebra.degreePart R κ) (n + 1) := by
    intro κ _ _ g
    rw [ratPart_pull, ← map_sub]
    exact pull_mem_degreeGE R g h
  have hrat : ∀ {κ : Type} [DecidableEq κ] {x : CompletedChordAlgebra R κ}, IsRational R x →
      x - ratPart ρ x ∈ GradedCompletion.degreeGE (ChordAlgebra.degreePart R κ) (n + 1) := by
    intro κ _ x hx
    rw [ratPart_eq_of_isRational ρ hρ hx, sub_self]
    exact Submodule.zero_mem _
  have hR : ∀ i j : Fin 3, ratPart ρ (rMatrix R i j).val = (rMatrix R i j).val :=
    fun i j => ratPart_eq_of_isRational ρ hρ (isRational_rMatrix i j)
  have hD : ratPart ρ (double R 1 (rMatrix R (0 : Fin 2) 1).val) =
      double R 1 (rMatrix R (0 : Fin 2) 1).val :=
    (ratPart_pull ρ _ _).trans
      (congrArg (double R 1) (ratPart_eq_of_isRational ρ hρ (isRational_rMatrix 0 1)))
  have e0 : delete R 0 (ratPart ρ Ψ) = ratPart ρ (delete R 0 Ψ) := (ratPart_pull ρ _ Ψ).symm
  have e1 : delete R 1 (ratPart ρ Ψ) = ratPart ρ (delete R 1 Ψ) := (ratPart_pull ρ _ Ψ).symm
  have e2 : delete R 2 (ratPart ρ Ψ) = ratPart ρ (delete R 2 Ψ) := (ratPart_pull ρ _ Ψ).symm
  have ep : ∀ σ : Equiv.Perm (Fin 3), permute R σ (ratPart ρ Ψ) = ratPart ρ (permute R σ Ψ) :=
    fun σ => (ratPart_pull ρ _ Ψ).symm
  have ea : ∀ i : Fin 4, addStrand R i (ratPart ρ Ψ) = ratPart ρ (addStrand R i Ψ) :=
    fun i => (ratPart_pull ρ _ Ψ).symm
  have ed : ∀ i : Fin 3, double R i (ratPart ρ Ψ) = ratPart ρ (double R i Ψ) :=
    fun i => (ratPart_pull ρ _ Ψ).symm
  have hp : ∀ σ : Equiv.Perm (Fin 3), permute R σ Ψ - ratPart ρ (permute R σ Ψ) ∈
      GradedCompletion.degreeGE (ChordAlgebra.degreePart R (Fin 3)) (n + 1) := fun σ => hP _
  have ha : ∀ i : Fin 4, addStrand R i Ψ - ratPart ρ (addStrand R i Ψ) ∈
      GradedCompletion.degreeGE (ChordAlgebra.degreePart R (Fin 4)) (n + 1) := fun i => hP _
  have hd : ∀ i : Fin 3, double R i Ψ - ratPart ρ (double R i Ψ) ∈
      GradedCompletion.degreeGE (ChordAlgebra.degreePart R (Fin 4)) (n + 1) := fun i => hP _
  have hDr : double R 1 (rMatrix R (0 : Fin 2) 1).val -
      ratPart ρ (double R 1 (rMatrix R (0 : Fin 2) 1).val) ∈
      GradedCompletion.degreeGE (ChordAlgebra.degreePart R (Fin 3)) (n + 1) := by
    rw [hD, sub_self]
    exact Submodule.zero_mem _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [e0, hΨ.delete_zero, ratPart_one ρ hρ, sub_self]
    exact Submodule.zero_mem _
  · rw [e1, hΨ.delete_one, ratPart_one ρ hρ, sub_self]
    exact Submodule.zero_mem _
  · rw [e2, hΨ.delete_two, ratPart_one ρ hρ, sub_self]
    exact Submodule.zero_mem _
  · have key := ratPart_mul_sub_mem_degreeGE ρ h (hp (Equiv.swap 0 2))
    rw [hΨ.mul_permute, ratPart_one ρ hρ] at key
    rw [ep, ← neg_sub]
    exact Submodule.neg_mem _ key
  · have key := ratPart_mul_sub_mem_degreeGE ρ (hp (Equiv.swap 0 2)) h
    rw [hΨ.permute_mul, ratPart_one ρ hρ] at key
    rw [ep, ← neg_sub]
    exact Submodule.neg_mem _ key
  · have k1 := ratPart_mul_mul_sub_mem_degreeGE ρ (ha 0) (hd 1) (ha 3)
    have k2 := ratPart_mul_sub_mem_degreeGE ρ (hd 2) (hd 0)
    rw [hΨ.pentagon] at k1
    rw [ea, ea, ed, ed, ed]
    have e : ratPart ρ (addStrand R 0 Ψ) * ratPart ρ (double R 1 Ψ) *
          ratPart ρ (addStrand R 3 Ψ) - ratPart ρ (double R 2 Ψ) * ratPart ρ (double R 0 Ψ) =
        (ratPart ρ (double R 2 Ψ * double R 0 Ψ) -
            ratPart ρ (double R 2 Ψ) * ratPart ρ (double R 0 Ψ)) -
          (ratPart ρ (double R 2 Ψ * double R 0 Ψ) - ratPart ρ (addStrand R 0 Ψ) *
            ratPart ρ (double R 1 Ψ) * ratPart ρ (addStrand R 3 Ψ)) := by abel
    rw [e]
    exact Submodule.sub_mem _ k2 k1
  · have k1 := ratPart_mul_mul_sub_mem_degreeGE ρ (hp (finRotate 3)) hDr h
    have k2 := ratPart_mul_mul_sub_mem_degreeGE ρ (hrat (isRational_rMatrix (0 : Fin 3) 2))
      (hp (Equiv.swap 0 1)) (hrat (isRational_rMatrix (0 : Fin 3) 1))
    rw [hΨ.hexagon, hD] at k1
    rw [hR, hR] at k2
    rw [ep, ep]
    have e : ratPart ρ (permute R (finRotate 3) Ψ) * double R 1 (rMatrix R (0 : Fin 2) 1).val *
          ratPart ρ Ψ - (rMatrix R (0 : Fin 3) 2).val * ratPart ρ (permute R (Equiv.swap 0 1) Ψ) *
            (rMatrix R (0 : Fin 3) 1).val =
        (ratPart ρ ((rMatrix R (0 : Fin 3) 2).val * permute R (Equiv.swap 0 1) Ψ *
            (rMatrix R (0 : Fin 3) 1).val) -
          (rMatrix R (0 : Fin 3) 2).val * ratPart ρ (permute R (Equiv.swap 0 1) Ψ) *
            (rMatrix R (0 : Fin 3) 1).val) -
        (ratPart ρ ((rMatrix R (0 : Fin 3) 2).val * permute R (Equiv.swap 0 1) Ψ *
            (rMatrix R (0 : Fin 3) 1).val) -
          ratPart ρ (permute R (finRotate 3) Ψ) * double R 1 (rMatrix R (0 : Fin 2) 1).val *
            ratPart ρ Ψ) := by abel
    rw [e]
    exact Submodule.sub_mem _ k2 k1

/-- Descent: if a commutative `ℚ`-algebra `R` has a `ℚ`-linear form `ρ` with `ρ 1 = 1` and an
associator exists over `R`, then there is a rational associator over `R`. -/
theorem exists_isRational_isAssociator (ρ : R →ₗ[ℚ] ℚ) (hρ : ρ 1 = 1)
    {Φ₀ : CompletedChordAlgebra R (Fin 3)} (h₀ : IsAssociator R Φ₀) :
    ∃ Φ : CompletedChordAlgebra R (Fin 3), IsRational R Φ ∧ IsAssociator R Φ := by
  have step : ∀ (n : ℕ) (Φ : CompletedChordAlgebra R (Fin 3)), IsRational R Φ →
      IsAssociatorBelow R (n + 1) Φ →
      ∃ Φ' : CompletedChordAlgebra R (Fin 3), IsRational R Φ' ∧
        IsAssociatorBelow R (n + 2) Φ' ∧
        Φ' - Φ ∈ GradedCompletion.degreeGE (ChordAlgebra.degreePart R (Fin 3)) (n + 1) := by
    intro n Φ hrat hΦ
    obtain ⟨F, hsym, hd0, hd1, hF⟩ := exists_symmetric_twist_below R h₀ (n + 1) hΦ
    have hΨ : IsAssociator R (twist R F Φ₀) :=
      isAssociator_twist R h₀ F hsym ⟨1, by rw [hd0, map_one]⟩ ⟨1, by rw [hd1, map_one]⟩
    have hP := ratPart_mem_degreeGE ρ hF
    rw [map_sub, ratPart_eq_of_isRational ρ hρ hrat] at hP
    have hrb : twist R F Φ₀ - ratPart ρ (twist R F Φ₀) ∈
        GradedCompletion.degreeGE (ChordAlgebra.degreePart R (Fin 3)) (n + 1) := by
      have e : twist R F Φ₀ - ratPart ρ (twist R F Φ₀) =
          (Φ - ratPart ρ (twist R F Φ₀)) - (Φ - twist R F Φ₀) := by abel
      rw [e]
      exact Submodule.sub_mem _ hP hF
    refine ⟨ratPart ρ (twist R F Φ₀), isRational_ratPart ρ _,
      hΨ.isAssociatorBelow_ratPart R ρ hρ hrb, ?_⟩
    have e : ratPart ρ (twist R F Φ₀) - Φ = -(Φ - ratPart ρ (twist R F Φ₀)) := by abel
    rw [e]
    exact Submodule.neg_mem _ hP
  have base : ∃ Φ : CompletedChordAlgebra R (Fin 3), IsRational R Φ ∧
      IsAssociatorBelow R 1 Φ := by
    have h1 : Φ₀ - ratPart ρ Φ₀ ∈
        GradedCompletion.degreeGE (ChordAlgebra.degreePart R (Fin 3)) (0 + 1) := by
      rw [GradedCompletion.mem_degreeGE]
      intro d hd
      have hd0 : d = 0 := by omega
      subst hd0
      rw [map_sub, component_ratPart, h₀.component_zero, ChordAlgebra.ratPart_one ρ hρ, sub_self]
    exact ⟨ratPart ρ Φ₀, isRational_ratPart ρ _,
      (h₀.isAssociatorBelow_ratPart R ρ hρ h1).mono R (by omega)⟩
  choose! next hnext using step
  obtain ⟨Φb, hbr, hba⟩ := base
  let seq : ℕ → CompletedChordAlgebra R (Fin 3) := fun n => Nat.rec Φb (fun k Φ => next k Φ) n
  have hseq : ∀ n, IsRational R (seq n) ∧ IsAssociatorBelow R (n + 1) (seq n) := by
    intro n
    induction n with
    | zero => exact ⟨hbr, hba⟩
    | succ k ih => exact ⟨(hnext k _ ih.1 ih.2).1, (hnext k _ ih.1 ih.2).2.1⟩
  have hdiff : ∀ n, seq (n + 1) - seq n ∈
      GradedCompletion.degreeGE (ChordAlgebra.degreePart R (Fin 3)) (n + 1) :=
    fun n => (hnext n _ (hseq n).1 (hseq n).2).2.2
  obtain ⟨Φ, hΦ⟩ := GradedCompletion.exists_forall_sub_mem_degreeGE seq hdiff
  refine ⟨Φ, fun d => ?_, isAssociator_of_forall_isAssociatorBelow R fun n => ?_⟩
  · obtain ⟨s, c, hs, hc⟩ := (hseq d).1 d
    exact ⟨s, c, hs, by
      rw [GradedCompletion.component_eq_of_sub_mem_degreeGE (hΦ d) (Nat.lt_succ_self d), hc]⟩
  · exact (((hseq n).2.congr R (hΦ n)).mono R (Nat.le_succ n))

/-- There is a `ℚ`-linear form on the complex numbers with the value `1` at `1`. -/
theorem exists_rat_linear_form_complex : ∃ ρ : ℂ →ₗ[ℚ] ℚ, ρ 1 = 1 := by
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap ℚ ℂ)
    (LinearMap.ker_eq_bot.mpr (algebraMap ℚ ℂ).injective)
  refine ⟨g, ?_⟩
  have := LinearMap.congr_fun hg 1
  simpa using this

/-- If there is an associator with complex coefficients, there is a rational one. -/
theorem exists_rational_associator_of_isAssociator {Φ₀ : CompletedChordAlgebra ℂ (Fin 3)}
    (h₀ : IsAssociator ℂ Φ₀) :
    ∃ Φ : CompletedChordAlgebra ℂ (Fin 3), IsRational ℂ Φ ∧ IsAssociator ℂ Φ := by
  obtain ⟨ρ, hρ⟩ := exists_rat_linear_form_complex
  exact exists_isRational_isAssociator ℂ ρ hρ h₀

end StrandChord
