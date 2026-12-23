import Canon.Lemmas.ClassicalLanglands.Coherent.GradedCech.ChartSystem
import Canon.Lemmas.OblomkovRozansky.TripleCohomologyFinite.Lattice
import Canon.MatrixFactorization.Equivariant.Group
import Canon.OblomkovRozansky.FreeHilbertLocal
import Mathlib.RingTheory.Adjoin.FG
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Valuation.LocalSubring

/-!
# The semi-invariant functions on the charts of the free flag Hilbert scheme

For a family of scalars `χ` on `B` the semi-invariant rational functions with poles on the chart
minors form a system of modules over the polynomials in the diagonal entries of `X`, indexed by
the sets of charts, with the ratios of the chart minors as chart ratios (`chartRatios`).  Over one
chart they lie in a cyclic module over the entries of the normalised triple, which are integral
over the ratios by the valuative criterion (`isIntegral_of_mem_normalisedEntries`), so they are
finitely generated (`exists_generators_chartSections`).  So the Čech cohomology of these
functions is finitely generated (`finite_homology_system`).
-/

noncomputable section

open CategoryTheory Matrix MatrixFactorization Polynomial

namespace OblomkovRozansky

open FreeTriple

variable {n : ℕ}

/-! ### The functions form a domain -/

/-- The point with parameter `t` of the line through two triples. -/
def lineThrough (p q : FreeTriple n) (t : ℂ) : FreeTriple n where
  X := p.X + t • (q.X - p.X)
  Y := p.Y + t • (q.Y - p.Y)
  v := p.v + t • (q.v - p.v)
  upper _ _ h := by simp [p.upper h, q.upper h]
  strictlyUpper _ _ h := by simp [p.strictlyUpper h, q.strictlyUpper h]

theorem lineThrough_zero (p q : FreeTriple n) : lineThrough p q 0 = p :=
  FreeTriple.ext (by simp [lineThrough]) (by simp [lineThrough]) (by simp [lineThrough])

theorem lineThrough_one (p q : FreeTriple n) : lineThrough p q 1 = q :=
  FreeTriple.ext (by simp [lineThrough]) (by simp [lineThrough]) (by simp [lineThrough])

/-- A regular function is polynomial on a line. -/
theorem exists_polynomial_lineThrough (f : functions n) (p q : FreeTriple n) :
    ∃ P : ℂ[X], ∀ t, evalAt (lineThrough p q t) f = P.eval t := by
  obtain ⟨f, hf⟩ := f
  induction hf using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ⟨⟨a, i, j⟩, rfl⟩ | ⟨i, rfl⟩
    · refine ⟨Polynomial.C (p.pair a i j) +
        Polynomial.X * Polynomial.C (q.pair a i j - p.pair a i j), fun t => ?_⟩
      simp only [eval_add, eval_mul, eval_C, eval_X]
      fin_cases a <;> rfl
    · refine ⟨Polynomial.C (p.v i) + Polynomial.X * Polynomial.C (q.v i - p.v i), fun t => ?_⟩
      simp only [eval_add, eval_mul, eval_C, eval_X]
      rfl
  | algebraMap c => exact ⟨Polynomial.C c, fun t => (eval_C (a := c)).symm⟩
  | add x y _ _ hx hy =>
    obtain ⟨P, hP⟩ := hx
    obtain ⟨Q, hQ⟩ := hy
    exact ⟨P + Q, fun t => by rw [eval_add, ← hP, ← hQ]; rfl⟩
  | mul x y _ _ hx hy =>
    obtain ⟨P, hP⟩ := hx
    obtain ⟨Q, hQ⟩ := hy
    exact ⟨P * Q, fun t => by rw [eval_mul, ← hP, ← hQ]; rfl⟩

/-- The functions on the triples form a domain. -/
instance : IsDomain (functions n) :=
  have : Nontrivial (functions n) := ⟨⟨0, 1, fun h => zero_ne_one
    (congrArg (evalAt (⟨0, 0, 0, blockTriangular_zero, fun _ _ _ => rfl⟩ : FreeTriple n)) h |>.trans
      (map_one _) |> fun h => (map_zero _).symm.trans h)⟩⟩
  have : NoZeroDivisors (functions n) := ⟨fun {f g} hfg => by
    by_contra h
    rw [not_or] at h
    obtain ⟨p, hp⟩ := Function.ne_iff.1 fun e => h.1 (Subtype.ext e)
    obtain ⟨q, hq⟩ := Function.ne_iff.1 fun e => h.2 (Subtype.ext e)
    obtain ⟨P, hP⟩ := exists_polynomial_lineThrough f p q
    obtain ⟨Q, hQ⟩ := exists_polynomial_lineThrough g p q
    have hPQ : P * Q = 0 := Polynomial.funext fun t => by
      rw [eval_mul, ← hP, ← hQ, ← map_mul, hfg, map_zero, eval_zero]
    rcases mul_eq_zero.1 hPQ with h0 | h0
    · exact hp (by simpa [h0, lineThrough_zero, evalAt] using hP 0)
    · exact hq (by simpa [h0, lineThrough_one, evalAt] using hQ 1)⟩
  NoZeroDivisors.to_isDomain _

/-! ### Semi-invariant functions -/

/-- An element of `B` as an element of the group. -/
def borelElement : borelSubgroup n →* EquivGroup Unit n 1 where
  toFun b := ((), fun _ => b, 1)
  map_one' := rfl
  map_mul' _ _ := Prod.ext rfl (Prod.ext rfl (one_mul _).symm)

theorem pair_borelElement_smul (b : borelSubgroup n) (p : FreeTriple n) :
    (borelElement b • p).pair = conj (b : GL (Fin n) ℂ) p.pair := by
  rw [pair_smul]
  funext a
  fin_cases a <;> simp [borelElement, pairFactor, matrixPart]

theorem v_borelElement_smul (b : borelSubgroup n) (p : FreeTriple n) :
    (borelElement b • p).v = (b : GL (Fin n) ℂ).val *ᵥ p.v := by
  rw [v_smul]
  simp [borelElement, matrixPart]

/-- The product of the characters of the chart minors on `B`. -/
def minorCharacter (b : borelSubgroup n) : ℂ :=
  ∏ i, ∏ r ∈ Finset.Ici i, (b : GL (Fin n) ℂ).val r r

theorem minorCharacter_ne_zero (b : borelSubgroup n) : minorCharacter b ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun _ _ => Finset.prod_ne_zero_iff.2 fun r _ =>
    left_ne_zero_of_mul_eq_one (borel_diag_mul_inv b r)

/-- The character of a chart minor on `B` does not depend on the words. -/
theorem chartWeight_borelElement (b : borelSubgroup n) (w : Fin n → List (Fin 2)) :
    chartWeight w (borelElement b) = minorCharacter b := by
  have h : ∀ l : List (Fin 2), (l.map (pairFactor (borelElement b))).prod = 1 := fun l =>
    List.prod_eq_one fun x hx => by
      obtain ⟨a, -, rfl⟩ := List.mem_map.1 hx
      fin_cases a <;> simp [borelElement, pairFactor]
  simp only [chartWeight, h, mul_one]
  simp [borelElement, minorCharacter, matrixPart]

variable (n) in
/-- The polynomials in the diagonal entries of `X`. -/
def diagonalEntries : Subalgebra ℂ (functions n) :=
  Algebra.adjoin ℂ (Set.range fun i : Fin n => entry 0 i i)

/-- A shortcut for the ring structure, which instance search does not find under the nesting. -/
instance : CommRing (diagonalEntries n) :=
  (diagonalEntries n).toCommRing

instance : IsNoetherianRing (diagonalEntries n) :=
  isNoetherianRing_of_fg (Subalgebra.fg_def.2 ⟨_, Set.finite_range _, rfl⟩)

/-- The diagonal entries of `X` are invariant under `B`. -/
theorem functionRep_borelElement_diagonal (b : borelSubgroup n) {f : functions n}
    (hf : f ∈ diagonalEntries n) : functionRep n (borelElement b) f = f := by
  induction hf using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    refine Subtype.ext (funext fun p => ?_)
    show ((borelElement b)⁻¹ • p).pair 0 i i = p.pair 0 i i
    rw [← map_inv, pair_borelElement_smul]
    exact conj_apply_self (b⁻¹).2 p.blockTriangular_pair 0 i
  | algebraMap c => rfl
  | add x y _ _ hx hy => rw [map_add, hx, hy]
  | mul x y _ _ hx hy => rw [functionRep_mul, hx, hy]

variable (χ : borelSubgroup n → ℂ)

/-- The functions that `B` multiplies by the weight of the `m`-th power of a chart minor over
`χ`. -/
def semiInvariants (m : ℕ) : Submodule (diagonalEntries n) (functions n) where
  carrier := {g | ∀ b, χ b • functionRep n (borelElement b) g = minorCharacter b⁻¹ ^ m • g}
  zero_mem' b := by simp
  add_mem' hg hg' b := by simp [hg b, hg' b]
  smul_mem' z g hg b := by
    rw [Subalgebra.smul_def, smul_eq_mul, functionRep_mul, functionRep_borelElement_diagonal b z.2,
      ← mul_smul_comm, hg b, mul_smul_comm]

variable {χ}

/-- Products with powers of the chart minors. -/
theorem mul_prod_mem_semiInvariants {m : ℕ} {g : functions n} (hg : g ∈ semiInvariants χ m)
    (J : Finset (ChartIndex n)) (r : ℕ) :
    g * coverFunction J ^ r ∈ semiInvariants χ (m + J.card * r) := by
  intro b
  have h : functionRep n (borelElement b) (coverFunction J ^ r) =
      minorCharacter b⁻¹ ^ (J.card * r) • coverFunction J ^ r := by
    rw [functionRep_coverFunction, ← map_inv, pow_mul]
    simp only [coverWeight, chartWeight_borelElement, Finset.prod_const]
  rw [functionRep_mul, h, ← smul_mul_assoc, hg b, smul_mul_smul_comm, pow_add]

/-! ### The system of semi-invariant rational functions -/

variable {K : Type} [Field K] [Algebra (functions n) K] [IsFractionRing (functions n) K]

omit [IsFractionRing (functions n) K] in
theorem algebraMap_diagonalEntries (z : diagonalEntries n) :
    algebraMap (diagonalEntries n) (K) z = (algebraMap (functions n) K) z :=
  rfl

theorem map_ne_zero_of_ne_zero {f : functions n} (hf : f ≠ 0) : (algebraMap (functions n) K) f ≠ 0
    :=
  fun h => hf (IsFractionRing.injective (functions n) K
    (h.trans (map_zero _).symm))

/-- Over a subset the function of an intersection of charts is nonzero if it is over the set. -/
theorem coverFunction_ne_zero_of_subset {I J : Finset (ChartIndex n)} (h : I ⊆ J)
    (hJ : coverFunction J ≠ 0) : coverFunction I ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun w hw => Finset.prod_ne_zero_iff.1 hJ w (h hw)

variable (χ K) in
/-- The semi-invariant rational functions with poles on the chart minors of a set: zero if one of
these vanishes. -/
def chartSections (J : Finset (ChartIndex n)) :
    Submodule (diagonalEntries n) (K) where
  carrier := {x | ∃ k, ∃ g ∈ semiInvariants χ (J.card * (k + 1)),
    x = (algebraMap (functions n) K) g / (algebraMap (functions n) K) (coverFunction J) ^ (k + 1)}
  zero_mem' := ⟨0, 0, zero_mem _, by simp⟩
  add_mem' := by
    rintro _ _ ⟨k, g, hg, rfl⟩ ⟨l, g', hg', rfl⟩
    refine ⟨k + l + 1, g * coverFunction J ^ (l + 1) + g' * coverFunction J ^ (k + 1),
      add_mem ?_ ?_, ?_⟩
    · convert mul_prod_mem_semiInvariants hg J (l + 1) using 2
      ring
    · convert mul_prod_mem_semiInvariants hg' J (k + 1) using 2
      ring
    · rcases eq_or_ne (coverFunction J) 0 with h | h
      · simp [h]
      · have hF : (algebraMap (functions n) K) (coverFunction J) ≠ 0 := map_ne_zero_of_ne_zero h
        rw [map_add, map_mul, map_mul, map_pow, map_pow,
          div_add_div _ _ (pow_ne_zero _ hF) (pow_ne_zero _ hF), ← pow_add,
          show k + 1 + (l + 1) = k + l + 1 + 1 by omega, mul_comm ((algebraMap (functions n) K) g')]
  smul_mem' := by
    rintro z _ ⟨k, g, hg, rfl⟩
    exact ⟨k, z • g, (semiInvariants χ _).smul_mem z hg, by
      rw [Algebra.smul_def, Subalgebra.smul_def, smul_eq_mul, map_mul, mul_div_assoc,
        algebraMap_diagonalEntries]⟩

variable (K) in
/-- The indicator of the intersection of a set of charts being nonempty. -/
def supportUnit (J : Finset (ChartIndex n)) : K :=
  (algebraMap (functions n) K) (coverFunction J) / (algebraMap (functions n) K) (coverFunction J)

theorem supportUnit_of_ne_zero {J : Finset (ChartIndex n)} (h : coverFunction J ≠ 0) :
    supportUnit K J = 1 :=
  div_self (map_ne_zero_of_ne_zero h)

omit [IsFractionRing (functions n) K] in
theorem supportUnit_of_eq_zero {J : Finset (ChartIndex n)} (h : coverFunction J = 0) :
    supportUnit K J = 0 := by
  simp [supportUnit, h]

/-- Over an intersection with a vanishing minor there are no sections. -/
theorem eq_zero_of_mem_chartSections {J : Finset (ChartIndex n)} (h : coverFunction J = 0)
    {x : K} (hx : x ∈ chartSections χ K J) : x = 0 := by
  obtain ⟨k, g, -, rfl⟩ := hx
  simp [h]

/-- The indicator fixes the sections. -/
theorem supportUnit_mul {J : Finset (ChartIndex n)} {x : K}
    (hx : x ∈ chartSections χ K J) : supportUnit K J * x = x := by
  rcases eq_or_ne (coverFunction J) 0 with h | h
  · rw [eq_zero_of_mem_chartSections h hx, mul_zero]
  · rw [supportUnit_of_ne_zero h, one_mul]

/-- The indicators of larger sets absorb those of smaller ones. -/
theorem supportUnit_mul_supportUnit {I J : Finset (ChartIndex n)} (h : I ⊆ J) :
    supportUnit K J * supportUnit K I = supportUnit K J := by
  rcases eq_or_ne (coverFunction J) 0 with hJ | hJ
  · rw [supportUnit_of_eq_zero hJ, zero_mul]
  · rw [supportUnit_of_ne_zero (coverFunction_ne_zero_of_subset h hJ), mul_one]

/-- Sections restrict to intersections of more charts. -/
theorem supportUnit_mul_mem {I J : Finset (ChartIndex n)} (h : I ⊆ J) {x : K}
    (hx : x ∈ chartSections χ K I) : supportUnit K J * x ∈ chartSections χ K J := by
  rcases eq_or_ne (coverFunction J) 0 with hJ | hJ
  · rw [supportUnit_of_eq_zero hJ, zero_mul]
    exact zero_mem _
  obtain ⟨k, g, hg, rfl⟩ := hx
  rw [supportUnit_of_ne_zero hJ, one_mul]
  refine ⟨k, g * coverFunction (J \ I) ^ (k + 1), ?_, ?_⟩
  · convert mul_prod_mem_semiInvariants hg (J \ I) (k + 1) using 2
    rw [← Nat.add_mul, add_comm I.card, Finset.card_sdiff_add_card_eq_card h]
  · have hI : (algebraMap (functions n) K) (coverFunction I) ≠ 0 :=
      map_ne_zero_of_ne_zero (coverFunction_ne_zero_of_subset h hJ)
    have hD : (algebraMap (functions n) K) (coverFunction (J \ I)) ≠ 0 := map_ne_zero_of_ne_zero
        (coverFunction_ne_zero_of_subset
      (Finset.sdiff_subset : J \ I ⊆ J) hJ)
    rw [show coverFunction J = coverFunction (J \ I) * coverFunction I from
      (Finset.prod_sdiff h).symm, map_mul, map_mul, map_pow, mul_pow,
      mul_comm ((algebraMap (functions n) K) g), mul_div_mul_left _ _ (pow_ne_zero _ hD)]

variable (χ K) in
/-- The system of the semi-invariant rational functions on the intersections of charts. -/
def system : Finset (ChartIndex n) ⥤ ModuleCat.{0} (diagonalEntries n) where
  obj J := ModuleCat.of _ (chartSections χ K J)
  map {I J} h := ModuleCat.ofHom ((LinearMap.mulLeft (diagonalEntries n) (supportUnit K J)).restrict
    fun _ hx => supportUnit_mul_mem (leOfHom h) hx)
  map_id _ := ModuleCat.hom_ext <| LinearMap.ext fun x => Subtype.ext (supportUnit_mul x.2)
  map_comp {_ J L} _ g := ModuleCat.hom_ext <| LinearMap.ext fun x => Subtype.ext <| by
    show supportUnit K L * x.1 = supportUnit K L * (supportUnit K J * x.1)
    rw [← mul_assoc, supportUnit_mul_supportUnit (leOfHom g)]

variable (χ K) in
/-- The rational functions that multiply the sections of a set into themselves. -/
def stabiliser (J : Finset (ChartIndex n)) :
    Subalgebra (diagonalEntries n) (K) where
  carrier := {a | ∀ x ∈ chartSections χ K J, a * x ∈ chartSections χ K J}
  mul_mem' ha hb x hx := by
    rw [mul_assoc]
    exact ha _ (hb x hx)
  add_mem' ha hb x hx := by
    rw [add_mul]
    exact add_mem (ha x hx) (hb x hx)
  algebraMap_mem' z x hx := by
    rw [← Algebra.smul_def]
    exact (chartSections χ K J).smul_mem z hx

instance stabiliserSMul (J : Finset (ChartIndex n)) :
    SMul (stabiliser χ K J) (chartSections χ K J) where
  smul a x := ⟨a.1 * x.1, a.2 x.1 x.2⟩

instance stabiliserModule (J : Finset (ChartIndex n)) :
    Module (stabiliser χ K J) (chartSections χ K J) where
  one_smul x := Subtype.ext (one_mul x.1)
  mul_smul a b x := Subtype.ext (mul_assoc a.1 b.1 x.1)
  smul_zero a := Subtype.ext (mul_zero a.1)
  smul_add a x y := Subtype.ext (mul_add a.1 x.1 y.1)
  add_smul a b x := Subtype.ext (add_mul a.1 b.1 x.1)
  zero_smul x := Subtype.ext (zero_mul x.1)

theorem coe_stabiliser_smul {J : Finset (ChartIndex n)} (a : stabiliser χ K J)
    (x : chartSections χ K J) : ((a • x : chartSections χ K J) : K) = a.1 * x.1 :=
  rfl

open scoped Classical in
variable (K) in
/-- The ratio of two chart minors, one if the intersection of the charts is empty. -/
def ratioValue (J : Finset (ChartIndex n)) (j k : ChartIndex n) : K :=
  if coverFunction J = 0 then 1 else (algebraMap (functions n) K) (chartFunction k) /
      (algebraMap (functions n) K) (chartFunction j)

theorem ratioValue_mem {J : Finset (ChartIndex n)} {j : ChartIndex n} (hj : j ∈ J)
    (k : ChartIndex n) : ratioValue K J j k ∈ stabiliser χ K J := by
  rw [ratioValue]
  split_ifs with hJ
  · exact one_mem _
  rintro _ ⟨r, g, hg, rfl⟩
  refine ⟨r + 1, g * coverFunction {k} ^ 1 * coverFunction (J.erase j) ^ 1, ?_, ?_⟩
  · convert mul_prod_mem_semiInvariants (mul_prod_mem_semiInvariants hg {k} 1) (J.erase j) 1
      using 2
    rw [Finset.card_singleton, mul_one, mul_one, ← Finset.card_erase_add_one hj]
    ring
  · have hfj : (algebraMap (functions n) K) (coverFunction {j}) ≠ 0 := map_ne_zero_of_ne_zero
        (coverFunction_ne_zero_of_subset
      (Finset.singleton_subset_iff.2 hj) hJ)
    have he : (algebraMap (functions n) K) (coverFunction (J.erase j)) ≠ 0 :=
        map_ne_zero_of_ne_zero (coverFunction_ne_zero_of_subset (Finset.erase_subset j J) hJ)
    rw [show coverFunction J = coverFunction {j} * coverFunction (J.erase j) by
        rw [coverFunction, coverFunction, coverFunction, Finset.prod_singleton,
          Finset.mul_prod_erase J (fun w => chartFunction w) hj],
      show chartFunction k = coverFunction {k} from (Finset.prod_singleton _ _).symm,
      show chartFunction j = coverFunction {j} from (Finset.prod_singleton _ _).symm]
    simp only [map_mul, map_pow, mul_pow]
    field_simp
    ring

variable (χ K) in
/-- The ratio of two chart minors as an element of the stabiliser. -/
def ratio (J : Finset (ChartIndex n)) (j k : ChartIndex n) :
    stabiliser χ K J :=
  if h : j ∈ J then ⟨ratioValue K J j k, ratioValue_mem h k⟩ else 1

theorem coe_ratio {J : Finset (ChartIndex n)} {j : ChartIndex n} (hj : j ∈ J) (k : ChartIndex n) :
    (ratio χ K J j k : K) = ratioValue K J j k := by
  rw [ratio, dif_pos hj]

omit [IsFractionRing (functions n) K] in
/-- The product of the ratios of a set to one chart. -/
theorem prod_ratioValue {S : Finset (ChartIndex n)} {j : ChartIndex n}
    (U : Finset (ChartIndex n)) (hS : coverFunction S ≠ 0) :
    ∏ l ∈ U, ratioValue K S j l = (algebraMap (functions n) K) (coverFunction U) /
        (algebraMap (functions n) K) (chartFunction j) ^ U.card := by
  simp only [ratioValue, if_neg hS, Finset.prod_div_distrib, Finset.prod_const, map_prod]

/-- The product of the ratios of a set, in the stabiliser. -/
theorem coe_prod_ratio {S : Finset (ChartIndex n)} {j : ChartIndex n} (hj : j ∈ S)
    (U : Finset (ChartIndex n)) (hS : coverFunction S ≠ 0) :
    ((∏ l ∈ U, ratio χ K S j l : stabiliser χ K S) : K) =
      (algebraMap (functions n) K) (coverFunction U) / (algebraMap (functions n) K)
          (chartFunction j) ^ U.card :=
  (map_prod (stabiliser χ K S).val _ U).trans
    ((Finset.prod_congr rfl fun l _ => coe_ratio hj l).trans (prod_ratioValue U hS))

/-! ### The normalised triple of a chart -/

section Normalised

variable {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) {ι : Type*}
  {Z : ι → Matrix (Fin n) (Fin n) R} {v : Fin n → R} {w : Fin n → List ι}

/-- The normalised matrices commute with ring maps. -/
theorem map_normalisedMatrix (h : IsUnit (cornerMinors (wordMatrix Z v w))) (a : ι) :
    (upperNormaliser (wordMatrix Z v w) * Z a * (upperNormaliser (wordMatrix Z v w))⁻¹).map f =
      upperNormaliser (wordMatrix (fun a => (Z a).map f) (f ∘ v) w) * (Z a).map f *
        (upperNormaliser (wordMatrix (fun a => (Z a).map f) (f ∘ v) w))⁻¹ := by
  have hdet := isUnit_det_upperNormaliser h
  rw [wordMatrix_map, upperNormaliser_map f h, Matrix.map_mul, Matrix.map_mul]
  congr 1
  refine (inv_eq_right_inv ?_).symm
  rw [← Matrix.map_mul, mul_nonsing_inv _ hdet, Matrix.map_one _ f.map_zero f.map_one]

/-- The normalised vector commutes with ring maps. -/
theorem map_normalisedVec (h : IsUnit (cornerMinors (wordMatrix Z v w))) :
    f ∘ (upperNormaliser (wordMatrix Z v w) *ᵥ v) =
      upperNormaliser (wordMatrix (fun a => (Z a).map f) (f ∘ v) w) *ᵥ (f ∘ v) := by
  rw [wordMatrix_map, upperNormaliser_map f h]
  funext r
  exact RingHom.map_mulVec f _ v r

end Normalised

variable (j : ChartIndex n)

/-- The chart of a minor: the triples where it does not vanish. -/
abbrev ChartPoint : Type := {p : FreeTriple n // evalAt p (chartFunction j) ≠ 0}

/-- The functions on a chart. -/
abbrev ChartRing : Type := Localization.Away (chartFunction j)

/-- The value at a point of a chart. -/
def chartEval (p : ChartPoint j) : ChartRing j →+* ℂ :=
  IsLocalization.Away.lift (chartFunction j) (g := (evalAt p.1 : functions n →+* ℂ))
    (isUnit_iff_ne_zero.2 p.2)

theorem chartEval_algebraMap (p : ChartPoint j) (g : functions n) :
    chartEval j p (algebraMap (functions n) (ChartRing j) g) = evalAt p.1 g :=
  IsLocalization.Away.lift_eq _ _ _

/-- The values at the points of a chart determine the function. -/
theorem chartEval_ext {a b : ChartRing j} (h : ∀ p, chartEval j p a = chartEval j p b) : a = b := by
  rw [← sub_eq_zero]
  obtain ⟨⟨g, s⟩, hg⟩ := IsLocalization.surj (Submonoid.powers (chartFunction j)) (a - b)
  have hgf : g * chartFunction j = 0 := Subtype.ext <| funext fun p => by
    show evalAt p g * evalAt p (chartFunction j) = 0
    by_cases hp : evalAt p (chartFunction j) = 0
    · rw [hp, mul_zero]
    · have := congrArg (chartEval j ⟨p, hp⟩) hg
      rw [map_mul, map_sub, h, sub_self, zero_mul, chartEval_algebraMap] at this
      rw [← this, zero_mul]
  have hu : IsUnit (algebraMap (functions n) (ChartRing j) (chartFunction j)) :=
    IsLocalization.map_units (ChartRing j)
      (⟨_, Submonoid.mem_powers _⟩ : Submonoid.powers (chartFunction j))
  refine ((IsLocalization.map_units (ChartRing j) s).mul hu).mul_left_eq_zero.1 ?_
  rw [← mul_assoc, hg, ← map_mul, hgf, map_zero]

/-- The word minors of a chart are invertible on it. -/
theorem isUnit_cornerMinors_chartRing_self :
    IsUnit (cornerMinors (wordMatrix
      (fun a => (genericPair n a).map (algebraMap (functions n) (ChartRing j)))
      (algebraMap (functions n) (ChartRing j) ∘ vecEntry) (ofLex j.1))) := by
  rw [cornerMinors_wordMatrix_map]
  exact IsLocalization.map_units (ChartRing j)
    (⟨_, Submonoid.mem_powers _⟩ : Submonoid.powers (chartFunction j))

/-- The word minors of a point of a chart are invertible. -/
theorem isUnit_cornerMinors_chartPoint (p : ChartPoint j) :
    IsUnit (cornerMinors (wordMatrix p.1.pair p.1.v (ofLex j.1))) :=
  isUnit_iff_ne_zero.2 (evalAt_chartMinor p.1 (ofLex j.1) ▸ p.2)

/-- The element of `B` normalising a point of a chart. -/
def chartBorel (p : ChartPoint j) : borelSubgroup n :=
  ⟨GeneralLinearGroup.mk'' _ (isUnit_det_upperNormaliser (isUnit_cornerMinors_chartPoint j p)),
    blockTriangular_upperNormaliser (wordMatrix p.1.pair p.1.v (ofLex j.1))⟩

/-- A normalised point has minor one. -/
theorem evalAt_chartBorel_smul (p : ChartPoint j) :
    evalAt (borelElement (chartBorel j p) • p.1) (chartFunction j) = 1 := by
  rw [evalAt_chartMinor, pair_borelElement_smul, v_borelElement_smul, wordMatrix_conj]
  exact Finset.prod_eq_one fun i _ =>
    (isLowerUnitriangular_upperNormaliser_mul (isUnit_cornerMinors_chartPoint j p)).cornerMinor i

/-- Every function of the triples is, at the normalised points, a polynomial in the entries of the
normalised triple. -/
theorem exists_normalised (g : functions n) :
    ∃ G ∈ Algebra.adjoin ℂ (normalisedEntries
        (fun a => (genericPair n a).map (algebraMap (functions n) (ChartRing j)))
        (algebraMap (functions n) (ChartRing j) ∘ vecEntry) (ofLex j.1)),
      ∀ p, chartEval j p G = evalAt (borelElement (chartBorel j p) • p.1) g := by
  set Z := fun a => (genericPair n a).map (algebraMap (functions n) (ChartRing j)) with hZdef
  set v := algebraMap (functions n) (ChartRing j) ∘ vecEntry with hvdef
  have hZ : ∀ p, (fun a => (Z a).map (chartEval j p)) = p.1.pair := fun p => by
    funext a
    ext r s
    exact chartEval_algebraMap j p (entry a r s)
  have hv : ∀ p, chartEval j p ∘ v = p.1.v := fun p =>
    funext fun r => chartEval_algebraMap j p (vecEntry r)
  obtain ⟨g, hg⟩ := g
  induction hg using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ⟨⟨a, r, s⟩, rfl⟩ | ⟨r, rfl⟩
    · refine ⟨_, Algebra.subset_adjoin (Or.inl ⟨(a, r, s), rfl⟩), fun p => ?_⟩
      refine (congrFun₂ (map_normalisedMatrix (chartEval j p)
        (isUnit_cornerMinors_chartRing_self j) a) r s).trans ?_
      rw [hv, congrFun (hZ p) a, hZ p]
      show _ = (borelElement (chartBorel j p) • p.1).pair a r s
      rw [pair_borelElement_smul, conj, Matrix.coe_units_inv]
      rfl
    · refine ⟨_, Algebra.subset_adjoin (Or.inr ⟨r, rfl⟩), fun p => ?_⟩
      refine (congrFun (map_normalisedVec (chartEval j p)
        (isUnit_cornerMinors_chartRing_self j)) r).trans ?_
      rw [hv, hZ p]
      show _ = (borelElement (chartBorel j p) • p.1).v r
      rw [v_borelElement_smul]
      rfl
  | algebraMap c =>
    refine ⟨_, Subalgebra.algebraMap_mem _ c, fun p => ?_⟩
    rw [IsScalarTower.algebraMap_apply ℂ (functions n) (ChartRing j), chartEval_algebraMap]
    exact (AlgHom.commutes _ _).trans (AlgHom.commutes (evalAt _) c).symm
  | add x y _ _ hx hy =>
    obtain ⟨G, hG, hGx⟩ := hx
    obtain ⟨H, hH, hHy⟩ := hy
    exact ⟨G + H, add_mem hG hH, fun p => by rw [map_add, hGx, hHy]; rfl⟩
  | mul x y _ _ hx hy =>
    obtain ⟨G, hG, hGx⟩ := hx
    obtain ⟨H, hH, hHy⟩ := hy
    exact ⟨G * H, mul_mem hG hH, fun p => by rw [map_mul, hGx, hHy]; rfl⟩

/-! ### Finite generation over one chart -/

variable (K) in
/-- The polynomials in the diagonal entries and the ratios of the minors to that of a chart. -/
def ratioAlgebra : Subalgebra (diagonalEntries n) K :=
  Algebra.adjoin (diagonalEntries n) (Set.range fun k => (algebraMap (functions n) K)
      (chartFunction k) / (algebraMap (functions n) K) (chartFunction j))

instance : IsNoetherianRing (ratioAlgebra K j) :=
  isNoetherianRing_of_fg (Subalgebra.fg_def.2 ⟨_, Set.finite_range _, rfl⟩)

variable {j}

/-- **Integrality.**  The entries of the normalised triple of a chart are integral over the
diagonal entries and the ratios of the minors. -/
theorem isIntegral_of_mem_normalisedEntries (hj : chartFunction j ≠ 0) {x : K}
    (hx : x ∈ normalisedEntries (fun a => (genericPair n a).map (algebraMap (functions n) K))
        ((algebraMap (functions n) K) ∘ vecEntry) (ofLex j.1)) :
    IsIntegral (ratioAlgebra K j) x := by
  have hmem : x ∈ (integralClosure (Subring.closure (ratioAlgebra K j : Set K)) K).toSubring := by
    rw [← iInf_valuationSubring_superset, Subring.mem_iInf]
    rintro ⟨V, hV⟩
    show x ∈ V
    have hw : cornerMinors (wordMatrix (fun a => (genericPair n a).map
        (algebraMap (functions n) K)) ((algebraMap (functions n) K) ∘ vecEntry)
        (ofLex j.1)) ≠ 0 := by
      rw [cornerMinors_wordMatrix_map]
      exact map_ne_zero_of_ne_zero hj
    refine normalised_mem V hw (fun l i => ?_) hx
    cases n with
    | zero => exact i.elim0
    | succ m =>
      have htri : ∀ a,
          ((genericPair (m + 1) a).map (algebraMap (functions (m + 1)) K)).BlockTriangular id :=
              fun a r s hrs => by
        have h : entry a r s = 0 := Subtype.ext <| funext fun p => p.blockTriangular_pair a hrs
        show algebraMap (functions (m + 1)) K (entry a r s) = 0
        exact (congrArg _ h).trans (map_zero _)
      have hdiag : ∀ a i,
          (genericPair (m + 1) a).map (algebraMap (functions (m + 1)) K) i i ∈ V := fun a i => by
        fin_cases a
        · exact hV ((ratioAlgebra K j).algebraMap_mem
            ⟨entry 0 i i, Algebra.subset_adjoin ⟨i, rfl⟩⟩)
        · have h : entry (1 : Fin 2) i i = 0 :=
            Subtype.ext <| funext fun p => p.strictlyUpper le_rfl
          show algebraMap (functions (m + 1)) K (entry 1 i i) ∈ V
          rw [h, map_zero]
          exact V.zero_mem
      obtain ⟨w₀, hw₀, hne, hint⟩ := exists_integral_chart V htri hdiag
        (isCyclic_of_isUnit_cornerMinors hw.isUnit)
      refine upperNormaliser_mulVec_mem_of_ratio V hw hne hint ?_ l i
      rw [cornerMinors_wordMatrix_map, cornerMinors_wordMatrix_map]
      exact hV (Algebra.subset_adjoin ⟨⟨toLex w₀, hw₀⟩, rfl⟩)
  refine IsIntegral.map_of_comp_eq (Subring.inclusion
    (Subring.closure_le.2 (subset_refl _) :
      Subring.closure (ratioAlgebra K j : Set K) ≤ (ratioAlgebra K j).toSubring))
    (RingHom.id K) (RingHom.ext fun _ => rfl) (hmem : IsIntegral _ x)

/-- **The semi-invariant rational functions of one chart are finitely generated** over the
diagonal entries and the ratios of the minors. -/
theorem exists_generators_chartSections (hχ : ∀ b, χ b ≠ 0) :
    ∃ (s : ℕ) (y : Fin s → chartSections χ K {j}),
      ∀ p : Submodule (diagonalEntries n) (chartSections χ K {j}), (∀ i, y i ∈ p) →
        (∀ k, ∀ z ∈ p, ratio χ K {j} j k • z ∈ p) → p = ⊤ := by
  have hF : coverFunction ({j} : Finset (ChartIndex n)) = chartFunction j := Finset.prod_singleton
      _ _
  by_cases hj : chartFunction j = 0
  · refine ⟨0, Fin.elim0, fun p _ _ => eq_top_iff.2 fun z _ => ?_⟩
    rw [show z = 0 from Subtype.ext (eq_zero_of_mem_chartSections (hF.trans hj) z.2)]
    exact p.zero_mem
  have hF0 : (algebraMap (functions n) K) (chartFunction j) ≠ 0 := map_ne_zero_of_ne_zero hj
  have hratio : ∀ k, ratioValue K {j} j k = (algebraMap (functions n) K) (chartFunction k) /
      (algebraMap (functions n) K) (chartFunction j) := fun k => by
    rw [ratioValue, if_neg (hF.trans_ne hj)]
  have hstab : ratioAlgebra K j ≤ stabiliser χ K {j} := Algebra.adjoin_le <| by
    rintro _ ⟨k, rfl⟩
    show (algebraMap (functions n) K) (chartFunction k) / (algebraMap (functions n) K)
        (chartFunction j) ∈ stabiliser χ K {j}
    rw [← hratio k]
    exact ratioValue_mem (Finset.mem_singleton_self j) k
  -- the sections as a module over the ratios
  let M : Submodule (ratioAlgebra K j) K :=
    { carrier := chartSections χ K {j}
      add_mem' := add_mem
      zero_mem' := zero_mem _
      smul_mem' := fun a x hx => hstab a.2 x hx }
  have hM : M.FG := by
    by_cases h0 : M = ⊥
    · rw [h0]
      exact Submodule.fg_bot
    obtain ⟨x₀, hx₀, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h0
    obtain ⟨k₀, g₀, hg₀, rfl⟩ := hx₀
    rw [Finset.card_singleton, one_mul] at hg₀
    rw [hF] at hne
    obtain ⟨G₀, hG₀, hG₀p⟩ := exists_normalised j g₀
    let toK : ChartRing j →+* K := IsLocalization.Away.lift (chartFunction j)
      (g := algebraMap (functions n) K) (isUnit_iff_ne_zero.2 hF0)
    have htoK : ∀ g, toK (algebraMap (functions n) (ChartRing j) g) = (algebraMap (functions n) K)
        g :=
      IsLocalization.Away.lift_eq _ _
    -- the identities of semi-invariant functions at the normalised points
    have hsemi : ∀ {m : ℕ} {g : functions n}, g ∈ semiInvariants χ m → ∀ p : ChartPoint j,
        χ (chartBorel j p)⁻¹ * evalAt (borelElement (chartBorel j p) • p.1) g =
          minorCharacter (chartBorel j p) ^ m * evalAt p.1 g := fun {m g} hg p => by
      have h := congrArg (evalAt p.1) (hg (chartBorel j p)⁻¹)
      rwa [map_smul, map_smul, evalAt_functionRep, ← map_inv, inv_inv, smul_eq_mul,
        smul_eq_mul] at h
    have hG₀0 : toK G₀ ≠ 0 := by
      intro h
      obtain ⟨⟨a, s⟩, ha⟩ := IsLocalization.surj (Submonoid.powers (chartFunction j)) G₀
      have ha' := congrArg toK ha
      rw [map_mul, h, zero_mul, htoK] at ha'
      have ha0 : a = 0 := IsFractionRing.injective (functions n) K
          (ha'.symm.trans (map_zero _).symm)
      have hG : G₀ = 0 := by
        rw [ha0, map_zero] at ha
        exact (IsLocalization.map_units (ChartRing j) s).mul_left_eq_zero.1 ha
      refine hne ?_
      have hg : g₀ * chartFunction j = 0 := Subtype.ext <| funext fun p => by
        show evalAt p g₀ * evalAt p (chartFunction j) = 0
        by_cases hp : evalAt p (chartFunction j) = 0
        · rw [hp, mul_zero]
        · have h' := hsemi hg₀ ⟨p, hp⟩
          rw [← hG₀p, hG, map_zero, mul_zero, zero_eq_mul,
            or_iff_right (pow_ne_zero _ (minorCharacter_ne_zero _))] at h'
          rw [h', zero_mul]
      rw [(mul_eq_zero.1 hg).resolve_right hj, map_zero, zero_div]
    let A := Algebra.adjoin (ratioAlgebra K j)
      (normalisedEntries (fun a => (genericPair n a).map (algebraMap (functions n) K))
          ((algebraMap (functions n) K) ∘ vecEntry) (ofLex j.1))
    have hA : (Subalgebra.toSubmodule A).FG := fg_adjoin_of_finite
      ((Set.finite_range _).union (Set.finite_range _))
      fun x hx => isIntegral_of_mem_normalisedEntries hj hx
    refine Submodule.FG.of_le (T := (Subalgebra.toSubmodule A).map
      (LinearMap.mulLeft (ratioAlgebra K j)
          ((algebraMap (functions n) K) g₀ / (algebraMap (functions n) K) (chartFunction j) ^
              (k₀ + 1) / toK G₀)))
      (hA.map _) ?_
    rintro _ ⟨k, g, hg, rfl⟩
    rw [Finset.card_singleton, one_mul] at hg
    obtain ⟨G, hG, hGp⟩ := exists_normalised j g
    refine ⟨toK G, ?_, ?_⟩
    · -- the image of a normalised polynomial
      show toK G ∈ A
      clear hGp
      induction hG using Algebra.adjoin_induction with
      | mem x hx =>
        refine Algebra.subset_adjoin ?_
        rcases hx with ⟨⟨a, r, s⟩, rfl⟩ | ⟨r, rfl⟩
        · refine Or.inl ⟨(a, r, s), (Eq.trans (congrFun₂ (map_normalisedMatrix toK
            (isUnit_cornerMinors_chartRing_self j) a) r s) ?_).symm⟩
          simp only [Matrix.map_map, Function.comp_def, htoK]
        · refine Or.inr ⟨r, (Eq.trans (congrFun (map_normalisedVec toK
            (isUnit_cornerMinors_chartRing_self j)) r) ?_).symm⟩
          simp only [Matrix.map_map, Function.comp_def, htoK]
      | algebraMap c =>
        rw [IsScalarTower.algebraMap_apply ℂ (functions n) (ChartRing j), htoK]
        exact A.algebraMap_mem ⟨_, (ratioAlgebra K j).algebraMap_mem
          ⟨algebraMap ℂ (functions n) c, Subalgebra.algebraMap_mem _ c⟩⟩
      | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
      | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy
    · have hL : algebraMap (functions n) (ChartRing j) (g * chartFunction j ^ (k₀ + 1)) * G₀ =
          algebraMap (functions n) (ChartRing j) (g₀ * chartFunction j ^ (k + 1)) * G :=
        chartEval_ext j fun p => by
          have h1 := hsemi hg p
          have h2 := hsemi hg₀ p
          rw [← hGp] at h1
          rw [← hG₀p] at h2
          have h3 : minorCharacter (chartBorel j p) * evalAt p.1 (chartFunction j) = 1 := by
            rw [← chartWeight_borelElement _ (ofLex j.1), ← evalAt_smul_chartMinor]
            exact evalAt_chartBorel_smul j p
          have ha := congrArg (· ^ (k₀ + 1)) h3
          have hb := congrArg (· ^ (k + 1)) h3
          simp only [mul_pow, one_pow] at ha hb
          refine mul_left_cancel₀ (hχ (chartBorel j p)⁻¹) ?_
          simp only [map_mul, map_pow, chartEval_algebraMap]
          linear_combination (evalAt p.1 g * evalAt p.1 (chartFunction j) ^ (k₀ + 1)) * h2 -
            (evalAt p.1 g₀ * evalAt p.1 (chartFunction j) ^ (k + 1)) * h1 +
            evalAt p.1 g * evalAt p.1 g₀ * (ha - hb)
      have hK := congrArg toK hL
      simp only [map_mul, map_pow, htoK] at hK
      rw [LinearMap.mulLeft_apply, hF]
      field_simp
      linear_combination -hK
  obtain ⟨s, y, hy⟩ := Submodule.fg_iff_exists_fin_generating_family.1 hM
  have hymem : ∀ i, y i ∈ M := fun i => hy ▸ Submodule.subset_span ⟨i, rfl⟩
  refine ⟨s, fun i => ⟨y i, hymem i⟩, fun p hp hpr => eq_top_iff.2 fun z _ => ?_⟩
  have hsmul : ∀ a, ∀ ha : a ∈ ratioAlgebra K j, ∀ z ∈ p,
      (⟨a * z.1, hstab ha z.1 z.2⟩ : chartSections χ K {j}) ∈ p := by
    intro a ha
    induction ha using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨k, rfl⟩ := hx
      intro z hz
      convert hpr k z hz using 1
      refine Subtype.ext ?_
      rw [coe_stabiliser_smul, coe_ratio (Finset.mem_singleton_self j), hratio]
    | algebraMap b =>
      intro z hz
      convert p.smul_mem b hz using 1
      exact Subtype.ext (Algebra.smul_def b z.1).symm
    | add a b ha hb iha ihb =>
      intro z hz
      convert p.add_mem (iha z hz) (ihb z hz) using 1
      exact Subtype.ext (add_mul a b z.1)
    | mul a b ha hb iha ihb =>
      intro z hz
      convert iha _ (ihb z hz) using 1
      exact Subtype.ext (mul_assoc a b z.1)
  have hz : z.1 ∈ Submodule.span (ratioAlgebra K j) (Set.range y) := hy.symm ▸ z.2
  obtain ⟨c, hc⟩ := Submodule.mem_span_range_iff_exists_fun _ |>.1 hz
  rw [show z = ∑ i, (⟨(c i).1 * y i, hstab (c i).2 _ (hymem i)⟩ : chartSections χ K {j}) from
    Subtype.ext (by rw [← hc, AddSubmonoidClass.coe_finsetSum]; rfl)]
  exact p.sum_mem fun i _ => hsmul _ (c i).2 ⟨y i, hymem i⟩ (hp i)

/-! ### Chart ratios and finiteness -/

variable (χ K) in
/-- **The ratios of the chart minors are chart ratios** of the system of the semi-invariant
rational functions. -/
def chartRatios (hχ : ∀ b, χ b ≠ 0) : GradedCech.ChartRatios (system χ K) where
  ring S := stabiliser χ K S
  module S := stabiliserModule S
  smulCommClass S :=
    @SMulCommClass.mk _ _ _ (_) (_) fun a b (x : chartSections χ K S) =>
      Subtype.ext (mul_smul_comm b (a : K) (x : K))
  ratio := ratio χ K
  ratio_self {S j} hj := Subtype.ext <| by
    rw [coe_ratio hj, ratioValue]
    split_ifs with h
    · rfl
    · exact div_self (map_ne_zero_of_ne_zero (Finset.prod_ne_zero_iff.1 h j hj))
  ratio_mul {S j l} k hj hl := Subtype.ext <| by
    rw [Subalgebra.coe_mul, coe_ratio hj, coe_ratio hl, coe_ratio hj, ratioValue, ratioValue,
      ratioValue]
    split_ifs with h
    · exact one_mul _
    · rw [mul_comm]
      exact div_mul_div_cancel₀
        (map_ne_zero_of_ne_zero (K := K) (Finset.prod_ne_zero_iff.1 h l hl))
  res_smul {S T} h {j} hj k x := Subtype.ext <| by
    show supportUnit K T * ((ratio χ K S j k : K) * x.1) =
      (ratio χ K T j k : K) * (supportUnit K T * x.1)
    rw [coe_ratio hj, coe_ratio (h hj)]
    rcases eq_or_ne (coverFunction T) 0 with hT | hT
    · rw [supportUnit_of_eq_zero hT]
      simp
    · rw [supportUnit_of_ne_zero hT, one_mul, one_mul, ratioValue, ratioValue, if_neg hT,
        if_neg (coverFunction_ne_zero_of_subset h hT)]
  exists_res_eq {S j} hj x := by
    rcases eq_or_ne (coverFunction S) 0 with hS | hS
    · refine ⟨0, 0, ?_⟩
      rw [map_zero, pow_zero]
      exact (one_smul (stabiliser χ K S) _).trans
        (Subtype.ext (eq_zero_of_mem_chartSections hS x.2)) |>.symm
    obtain ⟨k, g, hg, hx⟩ := x.2
    have hfj : (algebraMap (functions n) K) (chartFunction j) ≠ 0 :=
      map_ne_zero_of_ne_zero (Finset.prod_ne_zero_iff.1 hS j hj)
    have hFS : (algebraMap (functions n) K) (coverFunction S) ≠ 0 := map_ne_zero_of_ne_zero hS
    refine ⟨k + 1, ⟨(algebraMap (functions n) K) (g * coverFunction {j} ^ 1) /
      (algebraMap (functions n) K) (coverFunction ({j} : Finset (ChartIndex n))) ^
          (S.card * (k + 1) + 1),
      S.card * (k + 1), g * coverFunction {j} ^ 1, ?_, rfl⟩, Subtype.ext ?_⟩
    · convert mul_prod_mem_semiInvariants hg {j} 1 using 2
      rw [Finset.card_singleton, one_mul, mul_one]
    · show supportUnit K S * ((algebraMap (functions n) K) (g * coverFunction {j} ^ 1) /
          (algebraMap (functions n) K) (coverFunction ({j} : Finset (ChartIndex n))) ^
              (S.card * (k + 1) + 1)) =
        ((∏ l ∈ S, ratio χ K S j l) ^ (k + 1) : stabiliser χ K S).1 * x.1
      rw [supportUnit_of_ne_zero hS, one_mul, SubmonoidClass.coe_pow,
        coe_prod_ratio hj S hS]
      rw [hx, show coverFunction ({j} : Finset (ChartIndex n)) = chartFunction j from
        Finset.prod_singleton _ _, map_mul, pow_one, pow_succ _ (S.card * (k + 1)), div_pow,
        ← pow_mul]
      field_simp
  exists_smul_eq_zero {S j} hj y hy := by
    rcases eq_or_ne (coverFunction ({j} : Finset (ChartIndex n))) 0 with hj0 | hj0
    · exact ⟨0, by
        rw [pow_zero, one_smul]
        exact Subtype.ext (eq_zero_of_mem_chartSections hj0 y.2)⟩
    rcases eq_or_ne (coverFunction S) 0 with hS | hS
    · refine ⟨1, Subtype.ext ?_⟩
      show ((∏ l ∈ S, ratio χ K {j} j l) ^ 1 : stabiliser χ K {j}).1 * y.1 = 0
      rw [pow_one, coe_prod_ratio (Finset.mem_singleton_self j) S hj0, hS, map_zero, zero_div,
          zero_mul]
    · have h : supportUnit K S * y.1 = 0 := congrArg Subtype.val hy
      rw [supportUnit_of_ne_zero hS, one_mul] at h
      exact ⟨0, by rw [pow_zero, one_smul]; exact Subtype.ext h⟩
  exists_generators j := exists_generators_chartSections hχ

/-- **The Čech cohomology of the semi-invariant rational functions is finitely generated** over
the diagonal entries. -/
theorem finite_homology_system (hχ : ∀ b, χ b ≠ 0) (q : ℕ) :
    Module.Finite (diagonalEntries n) ((FinsetComplex.complex (system χ K)).homology q) :=
  (chartRatios χ K hχ).finite_homology q

end OblomkovRozansky
