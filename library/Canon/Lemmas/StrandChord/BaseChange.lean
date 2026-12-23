/-
Change of the ring of coefficients in the algebras of chord diagrams on strands, and associators
over every commutative ring that contains the rational numbers.
-/
import Canon.Lemmas.StrandChord.KZ
import Canon.Lemmas.StrandChord.RationalPart

/-!
# Change of coefficients for chord diagrams on strands

A ring homomorphism `f : R →+* S` induces a ring homomorphism from the algebra of chord diagrams
over `R` to the algebra of chord diagrams over `S`, which fixes the classes of the diagrams.  It
commutes with the cabling maps and keeps the degree, so that it acts term by term on the
completed algebras; there it commutes with the cabling maps and with the exponential, and it
carries associators to associators.

The rational numbers are a direct summand of every commutative `ℚ`-algebra `R` with a
`ℚ`-linear form `ρ` such that `ρ 1 = 1`; applying `ρ` to the coefficients is a left inverse of
the change of coefficients from `ℚ` to `R`.  Hence an element over `ℚ` whose image over `R` is
an associator is an associator, the rational associator with complex coefficients comes from an
associator over `ℚ`, and this one gives an associator over every commutative ring that contains
the rational numbers.

## Main definitions

* `StrandChord.ChordAlgebra.baseChange`, `StrandChord.CompletedChordAlgebra.baseChange`: the
  change of coefficients along a ring homomorphism.
* `StrandChord.ChordAlgebra.coeffRetract`: the additive map that applies a `ℚ`-linear form to
  the coefficients.

## Main statements

* `StrandChord.CompletedChordAlgebra.baseChange_pull`,
  `StrandChord.CompletedChordAlgebra.baseChange_exp`,
  `StrandChord.CompletedChordAlgebra.baseChange_rMatrix`: compatibility with the operations.
* `StrandChord.IsAssociator.baseChange`: the change of coefficients of an associator is an
  associator.
* `StrandChord.CompletedChordAlgebra.baseChange_algebraMap_injective`: the change of
  coefficients from `ℚ` is injective when the rational numbers are a direct summand.
* `StrandChord.exists_isAssociator_rat`, `StrandChord.exists_isAssociator`: there is an
  associator over `ℚ`, and hence over every commutative ring that contains the rational numbers.
-/

namespace StrandChord

/-! ### The algebra of chord diagrams -/

namespace ChordAlgebra

variable {R S : Type*} [CommRing R] [CommRing S] {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]

/-- The four-term relations over `R` go to four-term relations over `S` when the coefficients
are changed along a ring homomorphism. -/
theorem fourTermRel_mapRingHom (f : R →+* S) {x y : MonoidAlgebra R (Diagram ι)}
    (h : FourTermRel R ι x y) :
    FourTermRel S ι (MonoidAlgebra.mapRingHom (Diagram ι) f x)
      (MonoidAlgebra.mapRingHom (Diagram ι) f y) := by
  obtain ⟨D, p, q, r, hpq, rfl, rfl⟩ := h
  refine ⟨D, p, q, r, hpq, ?_, ?_⟩ <;>
    simp only [map_add, MonoidAlgebra.of_apply, MonoidAlgebra.mapRingHom_single, map_one]

/-- The change of coefficients of the algebra of chord diagrams along a ring homomorphism
`f : R →+* S`: the ring homomorphism that sends the class of a diagram to the class of the same
diagram and multiplies by `f r` where its argument is multiplied by `r`. -/
noncomputable def baseChange (f : R →+* S) : ChordAlgebra R ι →+* ChordAlgebra S ι :=
  RingQuot.lift ⟨((mk S ι : MonoidAlgebra S (Diagram ι) →ₐ[S] ChordAlgebra S ι) :
      MonoidAlgebra S (Diagram ι) →+* ChordAlgebra S ι).comp
        (MonoidAlgebra.mapRingHom (Diagram ι) f),
    fun _ _ h => RingQuot.mkAlgHom_rel S (fourTermRel_mapRingHom f h)⟩

/-- The change of coefficients of the class of a combination of diagrams. -/
theorem baseChange_mk (f : R →+* S) (y : MonoidAlgebra R (Diagram ι)) :
    baseChange f (mk R ι y) = mk S ι (MonoidAlgebra.mapRingHom (Diagram ι) f y) := by
  have h : mk R ι y = RingQuot.mkRingHom (FourTermRel R ι) y := by
    unfold mk
    rw [← RingQuot.mkAlgHom_coe R]
    rfl
  rw [h]
  exact RingQuot.lift_mkRingHom_apply _ _ _

/-- The change of coefficients fixes the classes of the diagrams. -/
@[simp]
theorem baseChange_of (f : R →+* S) (D : Diagram ι) :
    baseChange f (of R ι D) = of S ι D := by
  show baseChange f (mk R ι (MonoidAlgebra.of R (Diagram ι) D)) = _
  rw [baseChange_mk, MonoidAlgebra.of_apply, MonoidAlgebra.mapRingHom_single, map_one]
  rfl

/-- The change of coefficients of a multiple of a diagram. -/
theorem baseChange_smul_of (f : R →+* S) (c : R) (D : Diagram ι) :
    baseChange f (c • of R ι D) = f c • of S ι D := by
  rw [← mk_single, baseChange_mk, MonoidAlgebra.mapRingHom_single, mk_single]

/-- The change of coefficients along `f` is semilinear with respect to `f`. -/
theorem baseChange_smul (f : R →+* S) (c : R) (x : ChordAlgebra R ι) :
    baseChange f (c • x) = f c • baseChange f x := by
  induction x using induction_smul_of with
  | zero => simp
  | add a b ha hb => rw [smul_add, map_add, map_add, ha, hb, smul_add]
  | smul_of c' D => rw [smul_smul, baseChange_smul_of, baseChange_smul_of, map_mul, smul_smul]

/-- The change of coefficients commutes with the cabling maps. -/
theorem baseChange_pull [Fintype κ] (f : R →+* S) (g : κ → Option ι) (x : ChordAlgebra R ι) :
    baseChange f (pull R g x) = pull S g (baseChange f x) := by
  induction x using induction_smul_of with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | smul_of c D =>
    rw [map_smul, baseChange_smul, baseChange_smul_of, map_smul, pull_of, pull_of,
      map_multiset_sum, Multiset.map_map]
    congr 2
    exact Multiset.map_congr rfl fun E _ => baseChange_of f E

/-- The change of coefficients keeps the degree. -/
theorem baseChange_mem_degreePart (f : R →+* S) (d : ℕ) {a : ChordAlgebra R ι}
    (ha : a ∈ degreePart R ι d) : baseChange f a ∈ degreePart S ι d := by
  unfold degreePart at ha
  induction ha using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨D, hD, rfl⟩ := hx
    rw [baseChange_of]
    exact Submodule.subset_span ⟨D, hD, rfl⟩
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul r x _ hx => rw [baseChange_smul]; exact Submodule.smul_mem _ _ hx

/-! ### Applying a linear form to the coefficients -/

section Retract

variable [Algebra ℚ R]

/-- The additive map from combinations of diagrams over `R` to the algebra of chord diagrams
over `ℚ` that sends a multiple `c D` of a diagram to the class of `D` times the rational number
`ρ c`. -/
noncomputable def coeffRetractAux (ρ : R →ₗ[ℚ] ℚ) :
    MonoidAlgebra R (Diagram ι) →+ ChordAlgebra ℚ ι :=
  (Finsupp.liftAddHom fun D : Diagram ι =>
    ((smulAddHom ℚ (ChordAlgebra ℚ ι)).flip (of ℚ ι D)).comp ρ.toAddMonoidHom).comp
    MonoidAlgebra.coeffAddEquiv.toAddMonoidHom

/-- The value of `coeffRetractAux` on a multiple of a diagram. -/
theorem coeffRetractAux_single (ρ : R →ₗ[ℚ] ℚ) (D : Diagram ι) (c : R) :
    coeffRetractAux ρ (MonoidAlgebra.single D c) = ρ c • of ℚ ι D := by
  simp [coeffRetractAux]

/-- The map `coeffRetractAux` is not changed when a four-term relation is multiplied on both
sides. -/
theorem coeffRetractAux_mul_mul (ρ : R →ₗ[ℚ] ℚ) (u v x y : MonoidAlgebra R (Diagram ι))
    (hxy : FourTermRel R ι x y) :
    coeffRetractAux ρ (u * x * v) = coeffRetractAux ρ (u * y * v) := by
  induction u using MonoidAlgebra.induction_linear with
  | zero => simp
  | add u₁ u₂ h₁ h₂ => simp only [add_mul, map_add, h₁, h₂]
  | single E c =>
    induction v using MonoidAlgebra.induction_linear with
    | zero => simp
    | add v₁ v₂ h₁ h₂ => simp only [mul_add, map_add, h₁, h₂]
    | single E' c' =>
      obtain ⟨D, p, q, r, hpq, rfl, rfl⟩ := hxy
      have hmk : mk ℚ ι (MonoidAlgebra.of ℚ (Diagram ι) (D.fourTerm p q r 0) +
            MonoidAlgebra.of ℚ (Diagram ι) (D.fourTerm p q r 2)) =
          mk ℚ ι (MonoidAlgebra.of ℚ (Diagram ι) (D.fourTerm p q r 1) +
            MonoidAlgebra.of ℚ (Diagram ι) (D.fourTerm p q r 3)) :=
        RingQuot.mkAlgHom_rel ℚ ⟨D, p, q, r, hpq, rfl, rfl⟩
      have key : ∀ F F' : Diagram ι,
          coeffRetractAux ρ (MonoidAlgebra.single E c *
            (MonoidAlgebra.of R (Diagram ι) F + MonoidAlgebra.of R (Diagram ι) F') *
            MonoidAlgebra.single E' c') =
          ρ (c * c') • (of ℚ ι E *
            mk ℚ ι (MonoidAlgebra.of ℚ (Diagram ι) F + MonoidAlgebra.of ℚ (Diagram ι) F') *
            of ℚ ι E') := by
        intro F F'
        simp only [MonoidAlgebra.of_apply, mul_add, add_mul, MonoidAlgebra.single_mul_single,
          mul_one, map_add, coeffRetractAux_single, mk_single, one_smul, smul_add, map_mul]
      rw [key, key, hmk]

/-- The additive map from the algebra of chord diagrams over `R` to the algebra of chord
diagrams over `ℚ` that applies the `ℚ`-linear form `ρ` to each coefficient. -/
noncomputable def coeffRetract (ρ : R →ₗ[ℚ] ℚ) : ChordAlgebra R ι →+ ChordAlgebra ℚ ι :=
  RingQuot.addLift (FourTermRel R ι) (coeffRetractAux ρ) (coeffRetractAux_mul_mul ρ)

/-- The map `coeffRetract` on the class of a combination of diagrams. -/
theorem coeffRetract_mk (ρ : R →ₗ[ℚ] ℚ) (y : MonoidAlgebra R (Diagram ι)) :
    coeffRetract ρ (mk R ι y) = coeffRetractAux ρ y := by
  have h : mk R ι y = RingQuot.mkRingHom (FourTermRel R ι) y := by
    unfold mk
    rw [← RingQuot.mkAlgHom_coe R]
    rfl
  exact (congrArg (coeffRetract ρ) h).trans (RingQuot.addLift_mkRingHom _ _ _ y)

/-- The map `coeffRetract` on a multiple of a diagram. -/
theorem coeffRetract_smul_of (ρ : R →ₗ[ℚ] ℚ) (c : R) (D : Diagram ι) :
    coeffRetract ρ (c • of R ι D) = ρ c • of ℚ ι D := by
  rw [← mk_single, coeffRetract_mk, coeffRetractAux_single]

/-- When `ρ 1 = 1`, applying `ρ` to the coefficients is a left inverse of the change of
coefficients from `ℚ` to `R`. -/
theorem coeffRetract_baseChange (ρ : R →ₗ[ℚ] ℚ) (hρ : ρ 1 = 1) (x : ChordAlgebra ℚ ι) :
    coeffRetract ρ (baseChange (algebraMap ℚ R) x) = x := by
  induction x using induction_smul_of with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, ha, hb]
  | smul_of c D =>
    rw [baseChange_smul_of, coeffRetract_smul_of, Algebra.algebraMap_eq_smul_one, map_smul, hρ,
      smul_eq_mul, mul_one]

/-- The change of coefficients from `ℚ` to a commutative `ℚ`-algebra of which `ℚ` is a direct
summand is injective. -/
theorem baseChange_algebraMap_injective (ρ : R →ₗ[ℚ] ℚ) (hρ : ρ 1 = 1) :
    Function.Injective (baseChange (algebraMap ℚ R) : ChordAlgebra ℚ ι → ChordAlgebra R ι) :=
  Function.LeftInverse.injective (coeffRetract_baseChange ρ hρ)

end Retract

end ChordAlgebra

/-! ### The completed algebra -/

namespace CompletedChordAlgebra

variable {R S : Type*} [CommRing R] [CommRing S] {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]

/-- The change of coefficients of the completed algebra of chord diagrams along a ring
homomorphism: the change of coefficients of each term of a formal sum. -/
noncomputable def baseChange (f : R →+* S) :
    CompletedChordAlgebra R ι →+* CompletedChordAlgebra S ι where
  toFun x := ⟨PowerSeries.map (ChordAlgebra.baseChange f) (x : PowerSeries (ChordAlgebra R ι)),
    fun d => by
      rw [PowerSeries.coeff_map]
      exact ChordAlgebra.baseChange_mem_degreePart f d (x.2 d)⟩
  map_one' := Subtype.ext (by simp)
  map_mul' x y := Subtype.ext (by simp)
  map_zero' := Subtype.ext (by simp)
  map_add' x y := Subtype.ext (by simp)

/-- The terms of the change of coefficients of a formal sum. -/
theorem component_baseChange (f : R →+* S) (d : ℕ) (x : CompletedChordAlgebra R ι) :
    GradedCompletion.component (ChordAlgebra.degreePart S ι) d (baseChange f x) =
      ChordAlgebra.baseChange f
        (GradedCompletion.component (ChordAlgebra.degreePart R ι) d x) :=
  PowerSeries.coeff_map _ d _

/-- The change of coefficients along `f` is semilinear with respect to `f`. -/
theorem baseChange_smul (f : R →+* S) (c : R) (x : CompletedChordAlgebra R ι) :
    baseChange f (c • x) = f c • baseChange f x := by
  apply GradedCompletion.ext
  intro d
  rw [component_baseChange, LinearMap.map_smul, ChordAlgebra.baseChange_smul, LinearMap.map_smul,
    component_baseChange]

/-- The change of coefficients commutes with the cabling maps of the completed algebras. -/
theorem baseChange_pull [Fintype κ] (f : R →+* S) (g : κ → Option ι)
    (x : CompletedChordAlgebra R ι) :
    baseChange f (pull R g x) = pull S g (baseChange f x) := by
  apply GradedCompletion.ext
  intro d
  rw [component_baseChange, component_pull, component_pull, component_baseChange,
    ChordAlgebra.baseChange_pull]

/-- The change of coefficients commutes with the deletion of a strand. -/
theorem baseChange_delete (f : R →+* S) {n : ℕ} (i : Fin (n + 1))
    (x : CompletedChordAlgebra R (Fin (n + 1))) :
    baseChange f (delete R i x) = delete S i (baseChange f x) :=
  baseChange_pull f _ x

/-- The change of coefficients commutes with the doubling of a strand. -/
theorem baseChange_double (f : R →+* S) {n : ℕ} (i : Fin n)
    (x : CompletedChordAlgebra R (Fin n)) :
    baseChange f (double R i x) = double S i (baseChange f x) :=
  baseChange_pull f _ x

/-- The change of coefficients commutes with the permutations of the strands. -/
theorem baseChange_permute [Fintype ι] (f : R →+* S) (σ : Equiv.Perm ι)
    (x : CompletedChordAlgebra R ι) :
    baseChange f (permute R σ x) = permute S σ (baseChange f x) :=
  baseChange_pull f _ x

/-- The change of coefficients commutes with the insertion of a strand without end points. -/
theorem baseChange_addStrand (f : R →+* S) {n : ℕ} (i : Fin (n + 1))
    (x : CompletedChordAlgebra R (Fin n)) :
    baseChange f (addStrand R i x) = addStrand S i (baseChange f x) :=
  baseChange_pull f _ x

/-- The change of coefficients fixes the classes of the diagrams in the completed algebras. -/
@[simp]
theorem baseChange_ofDiagram (f : R →+* S) (D : Diagram ι) :
    baseChange f (ofDiagram R D) = ofDiagram S D := by
  apply GradedCompletion.ext
  intro d
  rw [component_baseChange, component_ofDiagram, component_ofDiagram]
  split_ifs
  · exact ChordAlgebra.baseChange_of f D
  · exact map_zero _

section Rat

variable [Algebra ℚ R] [Algebra ℚ S]

/-- The change of coefficients commutes with the exponential. -/
theorem baseChange_exp (f : R →+* S) (x : CompletedChordAlgebra R ι) :
    baseChange f (GradedCompletion.exp x) = GradedCompletion.exp (baseChange f x) := by
  apply GradedCompletion.ext
  intro d
  rw [component_baseChange, GradedCompletion.component_exp, GradedCompletion.component_exp,
    map_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [ChordAlgebra.baseChange_smul, ← component_baseChange, map_pow, RingHom.map_rat_algebraMap]

/-- The change of coefficients of half a chord. -/
theorem baseChange_halfChord (f : R →+* S) (i j : ι) :
    baseChange f (halfChord R i j) = halfChord S i j := by
  unfold halfChord
  rw [baseChange_smul, baseChange_ofDiagram, RingHom.map_rat_algebraMap]

/-- The change of coefficients of `R_ij = exp(u_ij / 2)`. -/
theorem baseChange_rMatrix (f : R →+* S) (i j : ι) :
    baseChange f (rMatrix R i j).val = (rMatrix S i j).val := by
  show baseChange f (GradedCompletion.exp (halfChord R i j)) = GradedCompletion.exp _
  rw [baseChange_exp, baseChange_halfChord]

/-- The change of coefficients from `ℚ` to a commutative `ℚ`-algebra of which `ℚ` is a direct
summand is injective on the completed algebras. -/
theorem baseChange_algebraMap_injective (ρ : R →ₗ[ℚ] ℚ) (hρ : ρ 1 = 1) :
    Function.Injective
      (baseChange (algebraMap ℚ R) : CompletedChordAlgebra ℚ ι → CompletedChordAlgebra R ι) := by
  intro x y h
  apply GradedCompletion.ext
  intro d
  apply ChordAlgebra.baseChange_algebraMap_injective ρ hρ
  rw [← component_baseChange, ← component_baseChange, h]

/-- A rational element of the completed algebra over `R` is the change of coefficients of an
element of the completed algebra over `ℚ`. -/
theorem exists_baseChange_eq_of_isRational {x : CompletedChordAlgebra R ι}
    (hx : IsRational R x) :
    ∃ y : CompletedChordAlgebra ℚ ι, baseChange (algebraMap ℚ R) y = x := by
  choose s c hs hc using hx
  refine ⟨GradedCompletion.mk (ChordAlgebra.degreePart ℚ ι) fun d =>
    ⟨∑ D ∈ s d, c d D • ChordAlgebra.of ℚ ι D, Submodule.sum_mem _ fun D hD =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨D, hs d D hD, rfl⟩)⟩, ?_⟩
  apply GradedCompletion.ext
  intro d
  rw [component_baseChange, GradedCompletion.component_mk, hc d, map_sum]
  exact Finset.sum_congr rfl fun D _ => ChordAlgebra.baseChange_smul_of _ _ D

end Rat

end CompletedChordAlgebra

/-! ### Associators -/

open CompletedChordAlgebra

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra ℚ R] [Algebra ℚ S]

/-- The change of coefficients of an associator is an associator. -/
theorem IsAssociator.baseChange (f : R →+* S) {Φ : CompletedChordAlgebra R (Fin 3)}
    (h : IsAssociator R Φ) : IsAssociator S (CompletedChordAlgebra.baseChange f Φ) where
  delete_zero := by rw [← baseChange_delete, h.delete_zero, map_one]
  delete_one := by rw [← baseChange_delete, h.delete_one, map_one]
  delete_two := by rw [← baseChange_delete, h.delete_two, map_one]
  mul_permute := by rw [← baseChange_permute, ← map_mul, h.mul_permute, map_one]
  permute_mul := by rw [← baseChange_permute, ← map_mul, h.permute_mul, map_one]
  pentagon := by
    simp only [← baseChange_addStrand, ← baseChange_double, ← map_mul]
    rw [h.pentagon]
  hexagon := by
    simp only [← baseChange_rMatrix f, ← baseChange_permute, ← baseChange_double, ← map_mul]
    rw [h.hexagon]

/-- An element over `ℚ` whose change of coefficients to a commutative `ℚ`-algebra `R`, of which
`ℚ` is a direct summand, is an associator is an associator. -/
theorem IsAssociator.of_baseChange (ρ : R →ₗ[ℚ] ℚ) (hρ : ρ 1 = 1)
    {Φ : CompletedChordAlgebra ℚ (Fin 3)}
    (h : IsAssociator R (CompletedChordAlgebra.baseChange (algebraMap ℚ R) Φ)) :
    IsAssociator ℚ Φ where
  delete_zero := baseChange_algebraMap_injective ρ hρ
    (by rw [baseChange_delete, h.delete_zero, map_one])
  delete_one := baseChange_algebraMap_injective ρ hρ
    (by rw [baseChange_delete, h.delete_one, map_one])
  delete_two := baseChange_algebraMap_injective ρ hρ
    (by rw [baseChange_delete, h.delete_two, map_one])
  mul_permute := baseChange_algebraMap_injective ρ hρ
    (by rw [map_mul, baseChange_permute, h.mul_permute, map_one])
  permute_mul := baseChange_algebraMap_injective ρ hρ
    (by rw [map_mul, baseChange_permute, h.permute_mul, map_one])
  pentagon := baseChange_algebraMap_injective ρ hρ (by
    simp only [map_mul, baseChange_addStrand, baseChange_double]
    exact h.pentagon)
  hexagon := baseChange_algebraMap_injective ρ hρ (by
    simp only [map_mul, baseChange_permute, baseChange_double, baseChange_rMatrix]
    exact h.hexagon)

/-- There is an associator with complex coefficients: the ratio of the normalised solutions of
the Knizhnik–Zamolodchikov equation at the chords divided by `2 π i`. -/
theorem exists_isAssociator_complex : ∃ Φ : CompletedChordAlgebra ℂ (Fin 3), IsAssociator ℂ Φ :=
  ⟨_, isAssociator_kzPhi_chordPart_of (c := (2 * (Real.pi : ℂ) * Complex.I)⁻¹) (by
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    field_simp [Complex.I_ne_zero])⟩

/-- There is an associator over the rational numbers. -/
theorem exists_isAssociator_rat : ∃ Φ : CompletedChordAlgebra ℚ (Fin 3), IsAssociator ℚ Φ := by
  obtain ⟨Φ₀, h₀⟩ := exists_isAssociator_complex
  obtain ⟨Φ₁, hrat, h₁⟩ := exists_rational_associator_of_isAssociator h₀
  obtain ⟨Φ, rfl⟩ := exists_baseChange_eq_of_isRational hrat
  obtain ⟨ρ, hρ⟩ := exists_rat_linear_form_complex
  exact ⟨Φ, IsAssociator.of_baseChange ρ hρ h₁⟩

/-- Over every commutative ring that contains the rational numbers there is an associator. -/
theorem exists_isAssociator (R : Type*) [CommRing R] [Algebra ℚ R] :
    ∃ Φ : CompletedChordAlgebra R (Fin 3), IsAssociator R Φ := by
  obtain ⟨Φ, hΦ⟩ := exists_isAssociator_rat
  exact ⟨_, hΦ.baseChange (algebraMap ℚ R)⟩

end StrandChord

