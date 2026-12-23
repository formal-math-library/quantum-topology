/-
Rational elements of the completed algebras of chord diagrams on strands: closure properties.
-/
import Canon.Lemmas.StrandChord.BaseChange
import Canon.Lemmas.StrandChord.BraidRep

/-!
# Rational elements of the completed algebra of chord diagrams on strands

An element of the completed algebra of chord diagrams over a commutative `ℚ`-algebra `R` is
rational (`StrandChord.IsRational`) exactly when it is the change of coefficients of an element
over `ℚ` (`StrandChord.isRational_iff_exists_baseChange`).  Hence the rational elements are closed
under sums, products, the cabling maps (deletion, doubling, permutation and insertion of strands)
and the exponential; the inverse of a rational unit is rational
(`StrandChord.IsRational.inv`); and all the values of the braid group representation of a rational
associator are rational (`StrandChord.isRational_left_braidRep`).
-/

namespace StrandChord

open CompletedChordAlgebra

variable {R : Type*} [CommRing R] [Algebra ℚ R] {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]

/-- An element of the part of degree `d` of the algebra of chord diagrams is a combination of
finitely many diagrams with `d` chords. -/
theorem ChordAlgebra.exists_eq_sum_of_mem_degreePart {S : Type*} [CommRing S] {d : ℕ}
    {x : ChordAlgebra S ι} (hx : x ∈ ChordAlgebra.degreePart S ι d) :
    ∃ (s : Finset (Diagram ι)) (c : Diagram ι → S), (∀ D ∈ s, D.degree = d) ∧
      x = ∑ D ∈ s, c D • ChordAlgebra.of S ι D := by
  obtain ⟨l, hl, rfl⟩ := (Finsupp.mem_span_image_iff_linearCombination S).1 hx
  exact ⟨l.support, l, fun D hD => (Finsupp.mem_supported S l).1 hl hD,
    Finsupp.linearCombination_apply S l⟩

/-- The change of coefficients of an element over `ℚ` is rational. -/
theorem isRational_baseChange (y : CompletedChordAlgebra ℚ ι) :
    IsRational R (baseChange (algebraMap ℚ R) y) := by
  intro d
  obtain ⟨s, c, hs, hc⟩ := ChordAlgebra.exists_eq_sum_of_mem_degreePart
    (GradedCompletion.component_mem (𝒜 := ChordAlgebra.degreePart ℚ ι) d y)
  refine ⟨s, c, hs, ?_⟩
  rw [component_baseChange, hc, map_sum]
  exact Finset.sum_congr rfl fun D _ => ChordAlgebra.baseChange_smul_of _ _ D

/-- The rational elements of the completed algebra of chord diagrams over `R` are the changes of
coefficients of the elements over `ℚ`. -/
theorem isRational_iff_exists_baseChange {x : CompletedChordAlgebra R ι} :
    IsRational R x ↔ ∃ y : CompletedChordAlgebra ℚ ι, baseChange (algebraMap ℚ R) y = x :=
  ⟨exists_baseChange_eq_of_isRational, fun ⟨y, hy⟩ => hy ▸ isRational_baseChange y⟩

/-- Over the zero ring every element is rational. -/
theorem isRational_of_subsingleton [Subsingleton R] (x : CompletedChordAlgebra R ι) :
    IsRational R x := by
  have : Subsingleton (ChordAlgebra R ι) := Module.subsingleton R _
  exact fun d => ⟨∅, 0, by simp, Subsingleton.elim _ _⟩

/-- The zero element is rational. -/
theorem IsRational.zero : IsRational R (0 : CompletedChordAlgebra R ι) := by
  simpa using isRational_baseChange (R := R) (0 : CompletedChordAlgebra ℚ ι)

/-- The unit is rational. -/
theorem IsRational.one : IsRational R (1 : CompletedChordAlgebra R ι) := by
  simpa using isRational_baseChange (R := R) (1 : CompletedChordAlgebra ℚ ι)

namespace IsRational

variable {x y : CompletedChordAlgebra R ι}

/-- A sum of rational elements is rational. -/
theorem add (hx : IsRational R x) (hy : IsRational R y) : IsRational R (x + y) := by
  obtain ⟨a, rfl⟩ := exists_baseChange_eq_of_isRational hx
  obtain ⟨b, rfl⟩ := exists_baseChange_eq_of_isRational hy
  rw [← map_add]
  exact isRational_baseChange _

/-- The negative of a rational element is rational. -/
theorem neg (hx : IsRational R x) : IsRational R (-x) := by
  obtain ⟨a, rfl⟩ := exists_baseChange_eq_of_isRational hx
  rw [← map_neg]
  exact isRational_baseChange _

/-- A product of rational elements is rational. -/
theorem mul (hx : IsRational R x) (hy : IsRational R y) : IsRational R (x * y) := by
  obtain ⟨a, rfl⟩ := exists_baseChange_eq_of_isRational hx
  obtain ⟨b, rfl⟩ := exists_baseChange_eq_of_isRational hy
  rw [← map_mul]
  exact isRational_baseChange _

/-- A power of a rational element is rational. -/
theorem pow (hx : IsRational R x) (n : ℕ) : IsRational R (x ^ n) := by
  obtain ⟨a, rfl⟩ := exists_baseChange_eq_of_isRational hx
  rw [← map_pow]
  exact isRational_baseChange _

/-- A rational multiple of a rational element is rational. -/
theorem smul (q : ℚ) (hx : IsRational R x) : IsRational R (algebraMap ℚ R q • x) := by
  obtain ⟨a, rfl⟩ := exists_baseChange_eq_of_isRational hx
  rw [← baseChange_smul]
  exact isRational_baseChange _

/-- The cabling maps carry rational elements to rational elements. -/
theorem pull [Fintype κ] (f : κ → Option ι) (hx : IsRational R x) :
    IsRational R (pull R f x) := by
  obtain ⟨a, rfl⟩ := exists_baseChange_eq_of_isRational hx
  rw [← baseChange_pull]
  exact isRational_baseChange _

/-- A rational element with a strand deleted is rational. -/
theorem delete {n : ℕ} {x : CompletedChordAlgebra R (Fin (n + 1))} (i : Fin (n + 1))
    (hx : IsRational R x) : IsRational R (delete R i x) :=
  hx.pull _

/-- A rational element with a strand doubled is rational. -/
theorem double {n : ℕ} {x : CompletedChordAlgebra R (Fin n)} (i : Fin n)
    (hx : IsRational R x) : IsRational R (double R i x) :=
  hx.pull _

/-- A rational element with its strands permuted is rational. -/
theorem permute [Fintype ι] (σ : Equiv.Perm ι) (hx : IsRational R x) :
    IsRational R (permute R σ x) :=
  hx.pull _

/-- A rational element with a strand without end points inserted is rational. -/
theorem addStrand {n : ℕ} {x : CompletedChordAlgebra R (Fin n)} (i : Fin (n + 1))
    (hx : IsRational R x) : IsRational R (addStrand R i x) :=
  hx.pull _

/-- The exponential of a rational element is rational. -/
theorem exp (hx : IsRational R x) : IsRational R (GradedCompletion.exp x) := by
  obtain ⟨a, rfl⟩ := exists_baseChange_eq_of_isRational hx
  rw [← baseChange_exp]
  exact isRational_baseChange _

end IsRational

/-- The class of a diagram is rational. -/
theorem IsRational.ofDiagram (D : Diagram ι) :
    IsRational R (CompletedChordAlgebra.ofDiagram R D) := by
  simpa using isRational_baseChange (R := R) (CompletedChordAlgebra.ofDiagram ℚ D)

/-- The exponential of a rational multiple of a chord is rational. -/
theorem isRational_exp_chord (q : ℚ) (i j : ι) :
    IsRational R (GradedCompletion.exp (algebraMap ℚ R q • ofDiagram R (Diagram.chord i j))) :=
  ((IsRational.ofDiagram _).smul q).exp

/-- A nonzero commutative `ℚ`-algebra has a `ℚ`-linear form with the value `1` at `1`: the
rational numbers are a direct summand of it. -/
theorem exists_rat_linear_form (R : Type*) [CommRing R] [Algebra ℚ R] [Nontrivial R] :
    ∃ ρ : R →ₗ[ℚ] ℚ, ρ 1 = 1 := by
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap ℚ R)
    (LinearMap.ker_eq_bot.2 (algebraMap ℚ R).injective)
  exact ⟨g, by simpa using LinearMap.congr_fun hg 1⟩

/-- The rational part of a product whose first factor is rational is the first factor times the
rational part of the second. -/
theorem IsRational.ratPart_mul (ρ : R →ₗ[ℚ] ℚ) (hρ : ρ 1 = 1) {x : CompletedChordAlgebra R ι}
    (hx : IsRational R x) (y : CompletedChordAlgebra R ι) :
    ratPart ρ (x * y) = x * ratPart ρ y := by
  apply GradedCompletion.ext
  intro d
  rw [component_ratPart, GradedCompletion.component_mul, GradedCompletion.component_mul, map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  have h : GradedCompletion.component (ChordAlgebra.degreePart R ι) p.1 x =
      ChordAlgebra.ratPart ρ (GradedCompletion.component (ChordAlgebra.degreePart R ι) p.1 x) := by
    rw [← component_ratPart, ratPart_eq_of_isRational ρ hρ hx]
  rw [h, ChordAlgebra.ratPart_ratPart_mul, ← h, component_ratPart]

/-- The inverse of a rational unit of the completed algebra of chord diagrams is rational. -/
theorem IsRational.inv {u : (CompletedChordAlgebra R ι)ˣ} (hu : IsRational R u.val) :
    IsRational R u⁻¹.val := by
  rcases subsingleton_or_nontrivial R with h | h
  · exact isRational_of_subsingleton _
  obtain ⟨ρ, hρ⟩ := exists_rat_linear_form R
  have h1 : u.val * ratPart ρ u⁻¹.val = 1 := by
    rw [← hu.ratPart_mul ρ hρ, Units.mul_inv, ratPart_one ρ hρ]
  have h2 : u⁻¹.val = ratPart ρ u⁻¹.val :=
    calc u⁻¹.val = u⁻¹.val * (u.val * ratPart ρ u⁻¹.val) := by rw [h1, mul_one]
      _ = ratPart ρ u⁻¹.val := by rw [← mul_assoc, Units.inv_mul, one_mul]
  rw [h2]
  exact isRational_ratPart ρ _

/-! ### The braid group representation of a rational associator -/

section BraidRep

open SemidirectProduct Braid

variable (R ι) in
/-- The elements of the semidirect product of the units of the completed algebra of chord
diagrams with the permutations of the strands whose first component is rational: a subgroup. -/
def rationalSubgroup [Fintype ι] :
    Subgroup ((CompletedChordAlgebra R ι)ˣ ⋊[permAut R ι] Equiv.Perm ι) where
  carrier := {g | IsRational R g.left.val}
  mul_mem' {a b} ha hb := by
    show IsRational R (a * b).left.val
    rw [SemidirectProduct.mul_left, Units.val_mul, permAut_apply, val_pullU]
    exact ha.mul (hb.pull _)
  one_mem' := by
    show IsRational R (1 : (CompletedChordAlgebra R ι)ˣ ⋊[permAut R ι] Equiv.Perm ι).left.val
    rw [SemidirectProduct.one_left, Units.val_one]
    exact IsRational.one
  inv_mem' {a} ha := by
    show IsRational R a⁻¹.left.val
    rw [SemidirectProduct.inv_left, permAut_apply, val_pullU]
    exact (IsRational.inv ha).pull _

/-- An element of the semidirect product lies in the subgroup `rationalSubgroup` exactly when its
first component is rational. -/
theorem mem_rationalSubgroup [Fintype ι]
    {g : (CompletedChordAlgebra R ι)ˣ ⋊[permAut R ι] Equiv.Perm ι} :
    g ∈ rationalSubgroup R ι ↔ IsRational R g.left.val :=
  Iff.rfl

/-- A rational unit lies in the subgroup `rationalSubgroup`. -/
theorem inl_mem_rationalSubgroup [Fintype ι] {u : (CompletedChordAlgebra R ι)ˣ}
    (hu : IsRational R u.val) :
    (inl u : (CompletedChordAlgebra R ι)ˣ ⋊[permAut R ι] Equiv.Perm ι) ∈ rationalSubgroup R ι := by
  rw [mem_rationalSubgroup, SemidirectProduct.left_inl]
  exact hu

/-- Every permutation of the strands lies in the subgroup `rationalSubgroup`. -/
theorem inr_mem_rationalSubgroup [Fintype ι] (s : Equiv.Perm ι) :
    (inr s : (CompletedChordAlgebra R ι)ˣ ⋊[permAut R ι] Equiv.Perm ι) ∈ rationalSubgroup R ι := by
  rw [mem_rationalSubgroup, SemidirectProduct.left_inr, Units.val_one]
  exact IsRational.one

/-- The braid group representation of a braiding pair of rational elements has rational values:
the unit of the completed algebra of chord diagrams that it attaches to a braid is rational. -/
theorem isRational_left_braidRepOfPair {Φ : (CompletedChordAlgebra R (Fin 3))ˣ}
    {r : (CompletedChordAlgebra R (Fin 2))ˣ} (h : IsBraidingPair R Φ r)
    (hΦ : IsRational R Φ.val) (hr : IsRational R r.val) (n : ℕ) (β : BraidGroup n) :
    IsRational R (braidRepOfPair h n β).left.val := by
  have hgen : ∀ i, BraidRep.gen Φ r n i ∈ rationalSubgroup R (Fin n) := fun i =>
    Subgroup.mul_mem _ (Subgroup.mul_mem _
      (Subgroup.inv_mem _ (inl_mem_rationalSubgroup (hΦ.pull _)))
      (Subgroup.mul_mem _ (inl_mem_rationalSubgroup (hr.pull _)) (inr_mem_rationalSubgroup _)))
      (inl_mem_rationalSubgroup (hΦ.pull _))
  have hle : Subgroup.closure (Set.range (BraidGroup.σ : Fin (n - 1) → BraidGroup n)) ≤
      (rationalSubgroup R (Fin n)).comap (braidRepOfPair h n) := by
    rw [Subgroup.closure_le]
    rintro _ ⟨i, rfl⟩
    show braidRepOfPair h n (BraidGroup.σ i) ∈ rationalSubgroup R (Fin n)
    rw [braidRepOfPair_σ]
    exact hgen i
  rw [BraidGroup.closure_range_σ] at hle
  exact hle (Subgroup.mem_top β)

/-- The braid group representation of a rational associator has rational values: the unit of the
completed algebra of chord diagrams that it attaches to a braid is rational. -/
theorem isRational_left_braidRep {Φ : CompletedChordAlgebra R (Fin 3)} (hΦ : IsAssociator R Φ)
    (hQ : IsRational R Φ) (n : ℕ) (β : BraidGroup n) :
    IsRational R (braidRep hΦ n β).left.val :=
  isRational_left_braidRepOfPair hΦ.isBraidingPair hQ (isRational_rMatrix 0 1) n β

end BraidRep

end StrandChord
