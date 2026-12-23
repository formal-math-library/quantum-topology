/-
The filtered complex of the diagram of the trefoil.
-/
import Canon.HeegaardFloer.Holomorphic.LinkComplex
import Canon.Models.FurtherTheory.TrefoilDiagram.Classes
import Canon.Models.FurtherTheory.TrefoilDiagram.Index
import Mathlib.LinearAlgebra.Finsupp.Supported
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# The complex of the two waves

With `a`, `b`, `c` the three crossings the gradings are `M = 0, -1, -2` and `A = 1, 0, -1`.  When
the free lens has an odd count the differential at `U = 0` sends `b` to `c` and kills `a` and `c`.

## Main results

* `FurtherTheory.TrefoilDiagram.constantCoeff_minus_apply`: the differential at `U = 0`.
* `FurtherTheory.TrefoilDiagram.isGrading`: the two gradings.
* `FurtherTheory.TrefoilDiagram.eq_alexander_of_isGrading`: the Alexander grading is forced.
-/

noncomputable section

namespace FurtherTheory.TrefoilDiagram

open Set HeegaardFloer FloerAnalysis
open scoped Manifold ContDiff

/-- The index of a generator. -/
def genIndex : Gen ≃ Fin 3 := (Equiv.ofBijective gen gen_bijective).symm

/-- The index of the generator at a crossing. -/
@[simp] theorem genIndex_gen (i : Fin 3) : genIndex (gen i) = i :=
  Equiv.ofBijective_symm_apply_apply gen gen_bijective i

/-- The generators are finitely many. -/
instance : Fintype Gen := Fintype.ofEquiv (Fin 3) genIndex.symm

/-- The Maslov gradings `0, -1, -2`. -/
def maslovGrading (x : Gen) : ℤ := -((genIndex x : ℕ) : ℤ)

/-- The Alexander gradings `1, 0, -1`. -/
def alexander (x : Gen) : Fin 1 → ℚ := fun _ => 1 - ((genIndex x : ℕ) : ℚ)

variable (J : ℝ → ∀ x : SymmetricProductSpace AngleTorus 1,
    TangentSpace 𝓘(ℝ, Fin 1 → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin 1 → ℂ) x)

/-- The free lens has an odd number of discs. -/
def IsOddPath : Prop :=
  Odd (unparametrizedModuli 𝓘(ℝ, Fin 1 → ℂ) J (torus (range ∘ lowerCurve))
    (torus (range ∘ upperCurve)) (gen 1).1 (gen 2).1
    (lensClass (s := -1) (by norm_num) lens_neg_one_I)).ncard

/-- The differential of the complex. -/
abbrev delta : (Gen →₀ MvPolynomial (Fin 1) (ZMod 2)) →ₗ[MvPolynomial (Fin 1) (ZMod 2)]
    (Gen →₀ MvPolynomial (Fin 1) (ZMod 2)) :=
  minusDifferential (range ∘ lowerCurve) (range ∘ upperCurve) (fun _ => wPoint) J

/-- A coefficient of the differential. -/
theorem delta_single_apply (i j : Fin 3) : delta J (Finsupp.single (gen i) 1) (gen j) =
    ∑ᶠ k : Fin 1 →₀ ℕ, MvPolynomial.monomial k
      (diskCount SymmetricProductSpace.mk (range ∘ lowerCurve) (range ∘ upperCurve) J
        (gen i).1 (gen j).1 fun φ =>
        (∀ μ, HasClassMaslovIndex SymmetricProductSpace.mk (range ∘ lowerCurve)
          (range ∘ upperCurve) φ μ → μ = 1) ∧
        ∀ (_ : Fin 1) n, HasClassMultiplicity SymmetricProductSpace.mk (range ∘ lowerCurve)
          (range ∘ upperCurve) wPoint φ n ↔ n = k 0) := by
  classical
  let : Fintype ↥(torus.model SymmetricProductSpace.mk (range ∘ lowerCurve) ∩
      torus.model SymmetricProductSpace.mk (range ∘ upperCurve)) := inferInstanceAs (Fintype Gen)
  refine (congrArg (fun c : Gen →₀ MvPolynomial (Fin 1) (ZMod 2) => c (gen j))
    ((Finsupp.linearCombination_single _ (1 : MvPolynomial (Fin 1) (ZMod 2)) (gen i)).trans
      ((one_smul _ _).trans (finsum_eq_sum_of_fintype _)))).trans ?_
  refine (Finsupp.finsetSum_apply _ _ _).trans ((Finset.sum_eq_single (gen j) ?_ ?_).trans ?_)
  rotate_left 2
  · refine Finsupp.single_eq_same.trans ?_
    refine finsum_congr fun k => ?_
    congr 2
    funext φ
    exact propext (and_congr_right fun _ => forall_congr' fun t => by
      rw [Subsingleton.elim t 0])
  · intro y _ hy
    exact Finsupp.single_eq_of_ne (Ne.symm hy)
  · exact fun h => absurd (Finset.mem_univ _) h

/-- A class with the wrong multiplicity does not count. -/
theorem diskCount_eq_zero {i j : Fin 3} {k : Fin 1 →₀ ℕ}
    (h : height i - height j ≠ 1 ∨
      (![1, 0, 0] : Fin 3 → ℤ) j - ![1, 0, 0] i ≠ k 0) :
    diskCount SymmetricProductSpace.mk (range ∘ lowerCurve) (range ∘ upperCurve) J
      (gen i).1 (gen j).1 (fun φ =>
        (∀ μ, HasClassMaslovIndex SymmetricProductSpace.mk (range ∘ lowerCurve)
          (range ∘ upperCurve) φ μ → μ = 1) ∧
        ∀ (_ : Fin 1) n, HasClassMultiplicity SymmetricProductSpace.mk (range ∘ lowerCurve)
          (range ∘ upperCurve) wPoint φ n ↔ n = k 0) = 0 := by
  refine finsum_eq_zero_of_forall_eq_zero fun φ => if_neg ?_
  rintro ⟨h1, -, h2⟩
  rcases h with h | h
  · exact h ((isMaslovIndex_iff φ 1).1 h1).symm
  · exact h ((multiplicity_wPoint_iff φ _).1 ((h2 0 _).2 rfl)).symm

/-- The differential at `U = 0` on the generators. -/
def hatCoeff (i j : Fin 3) : ZMod 2 := if i = 1 ∧ j = 2 then 1 else 0

/-- A coefficient of the differential at `U = 0`. -/
theorem constantCoeff_delta_single {J} (hJ : IsOddPath J) (i j : Fin 3) :
    MvPolynomial.constantCoeff (delta J (Finsupp.single (gen i) 1) (gen j)) = hatCoeff i j := by
  classical
  rw [delta_single_apply,
    finsum_eq_single _ (Finsupp.single (0 : Fin 1) ((![1, 0, 0] : Fin 3 → ℤ) j -
      ![1, 0, 0] i).toNat) fun k hk => ?_]
  swap
  · rw [diskCount_eq_zero J (Or.inr fun h => hk (Finsupp.ext fun t => ?_)), map_zero]
    rw [Subsingleton.elim t 0, Finsupp.single_eq_same, h, Int.toNat_natCast]
  by_cases h : i = 1 ∧ j = 2
  · obtain ⟨rfl, rfl⟩ := h
    have := subsingleton_whitneyClass 1 2
    have hcount : (1 : ZMod 2) = diskCount SymmetricProductSpace.mk (range ∘ lowerCurve)
        (range ∘ upperCurve) J (gen 1).1 (gen 2).1 fun φ =>
        (∀ μ, HasClassMaslovIndex SymmetricProductSpace.mk (range ∘ lowerCurve)
          (range ∘ upperCurve) φ μ → μ = 1) ∧
        ∀ (_ : Fin 1) n, HasClassMultiplicity SymmetricProductSpace.mk (range ∘ lowerCurve)
          (range ∘ upperCurve) wPoint φ n ↔ n = ((0 : Fin 1 →₀ ℕ) 0 : ℕ) := by
      refine Eq.symm ((finsum_eq_single _ (lensClass (s := -1) (by norm_num) lens_neg_one_I)
        fun ψ hψ => absurd (Subsingleton.elim ψ _) hψ).trans ?_)
      rw [if_pos ⟨(isMaslovIndex_iff _ 1).2 rfl,
        fun μ h => (isMaslovIndex_iff _ μ).1 h, fun _ n => by simp [multiplicity_wPoint_iff]⟩]
      exact (ZMod.natCast_mod _ 2).symm.trans
        ((congrArg (fun m : ℕ => (m : ZMod 2)) (Nat.odd_iff.1 hJ)).trans Nat.cast_one)
    simpa [hatCoeff] using hcount.symm
  · rw [hatCoeff, if_neg h]
    by_cases h' : height i - height j = 1 ∧ (![1, 0, 0] : Fin 3 → ℤ) j - ![1, 0, 0] i = 0
    · exfalso
      revert h h'
      fin_cases i <;> fin_cases j <;> simp [height]
    · rcases not_and_or.1 h' with h1 | h1
      · rw [diskCount_eq_zero J (Or.inl h1), map_zero, map_zero]
      · by_cases h2 : ((![1, 0, 0] : Fin 3 → ℤ) j - ![1, 0, 0] i).toNat = 0
        · rw [diskCount_eq_zero J (Or.inr (by simpa [h2] using h1)), map_zero, map_zero]
        · rw [MvPolynomial.constantCoeff_monomial, if_neg (by simpa using h2)]

/-- **The differential at `U = 0`**: it sends the middle crossing to the last one. -/
theorem constantCoeff_minus_apply {J} (hJ : IsOddPath J)
    (e : Gen →₀ MvPolynomial (Fin 1) (ZMod 2)) (j : Fin 3) :
    MvPolynomial.constantCoeff (delta J e (gen j)) =
      if j = 2 then MvPolynomial.constantCoeff (e (gen 1)) else 0 := by
  induction e using Finsupp.induction_linear with
  | zero => simp
  | add c c' hc hc' =>
    rw [map_add, Finsupp.add_apply, map_add, hc, hc', Finsupp.add_apply, map_add]
    split_ifs <;> simp
  | single x p =>
    obtain ⟨i, rfl⟩ := gen_bijective.2 x
    have hp : Finsupp.single (gen i) p = p • Finsupp.single (gen i) 1 := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    conv_lhs => rw [hp, map_smul, Finsupp.smul_apply, smul_eq_mul, map_mul,
      constantCoeff_delta_single hJ]
    rcases eq_or_ne i 1 with rfl | hi
    · by_cases hj : j = 2 <;> simp [hatCoeff, hj]
    · rw [Finsupp.single_eq_of_ne (fun h => hi (gen_bijective.1 h).symm)]
      simp [hatCoeff, hi]

/-- The first crossing is a cycle. -/
theorem delta_single_first : delta J (Finsupp.single (gen 0) 1) = 0 := by
  ext1 y
  obtain ⟨j, rfl⟩ := gen_bijective.2 y
  rw [delta_single_apply, Finsupp.zero_apply]
  refine finsum_eq_zero_of_forall_eq_zero fun k => ?_
  rw [diskCount_eq_zero J (Or.inl ?_), map_zero]
  fin_cases j <;> simp [height]

/-- The hat differential is zero: every class of index one meets a basepoint. -/
theorem hatFloerDifferential_eq_zero :
    hatFloerDifferential SymmetricProductSpace.mk (range ∘ lowerCurve) (range ∘ upperCurve)
      (fun _ : Fin 1 => wPoint) (fun _ : Fin 1 => zPoint) J = 0 := by
  classical
  refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring ?_
  refine (Finsupp.linearCombination_single _ (1 : ZMod 2) x).trans ((one_smul _ _).trans ?_)
  refine finsum_eq_zero_of_forall_eq_zero fun y => ?_
  rw [Finsupp.single_eq_zero]
  refine finsum_eq_zero_of_forall_eq_zero fun φ => if_neg ?_
  obtain ⟨i, rfl⟩ := gen_bijective.2 x
  obtain ⟨j, rfl⟩ := gen_bijective.2 y
  rintro ⟨hμ, -, h⟩
  have h1 := (isMaslovIndex_iff φ 1).1 hμ
  have h2 := (multiplicity_wPoint_iff φ 0).1 (((h 0).1 0).2 rfl)
  have h3 := (multiplicity_zPoint_iff φ 0).1 (((h 0).2 0).2 rfl)
  revert h1 h2 h3
  fin_cases i <;> fin_cases j <;> simp [height]

/-- The differential of the hat complex. -/
abbrev hatDelta : (Gen →₀ ZMod 2) →ₗ[ZMod 2] (Gen →₀ ZMod 2) :=
  hatFloerDifferential SymmetricProductSpace.mk (range ∘ lowerCurve) (range ∘ upperCurve)
    (fun _ : Fin 1 => wPoint) (fun _ : Fin 1 => zPoint) J

/-- The homology of the hat complex in a bidegree has a basis of the generators there. -/
theorem finrank_bigradedHomology (M : Gen → ℤ) (A : Gen → Fin 1 → ℚ) (e : ℤ) (s : Fin 1 → ℚ) :
    Module.finrank (ZMod 2) (bigradedHomology (hatDelta J) M A e s) =
      Nat.card {x : Gen // M x = e ∧ A x = s} := by
  classical
  rw [show hatDelta J = 0 from hatFloerDifferential_eq_zero J]
  unfold bigradedHomology
  rw [(Submodule.quotEquivOfEqBot _ (by
      rw [Submodule.map_zero, Submodule.comap_bot, Submodule.ker_subtype])).finrank_eq,
    (LinearEquiv.ofEq _ _ (by rw [LinearMap.ker_zero, inf_top_eq])).finrank_eq]
  rw [Nat.card_eq_fintype_card]
  exact ((Finsupp.supportedEquivFinsupp _).finrank_eq).trans
    (Module.finrank_finsupp_self (ZMod 2))

/-- The total rank in an Alexander grading is the number of generators of this grading. -/
theorem finsum_finrank (M : Gen → ℤ) (A : Gen → Fin 1 → ℚ) (s : Fin 1 → ℚ) :
    ∑ᶠ e : ℤ, Module.finrank (ZMod 2) (bigradedHomology (hatDelta J) M A e s) =
      (Finset.univ.filter fun i : Fin 3 => A (gen i) = s).card := by
  classical
  simp only [finrank_bigradedHomology]
  rw [finsum_eq_sum_of_support_subset _ (s := Finset.univ.image M) (fun e he => by
    obtain ⟨⟨x, hx, -⟩⟩ := (Nat.card_ne_zero.1 he).1
    exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨x, Finset.mem_univ _, hx⟩))]
  have h : ∀ e, Nat.card {x : Gen // M x = e ∧ A x = s} =
      ((Finset.univ.filter fun x : Gen => A x = s).filter fun x => M x = e).card := fun e => by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.filter_filter]
    simp only [and_comm]
  simp only [h]
  rw [← Finset.card_eq_sum_card_fiberwise fun x _ => Finset.mem_image.2 ⟨x, Finset.mem_univ _, rfl⟩]
  refine Finset.card_bij (fun x _ => genIndex x) (fun x hx => ?_)
    (fun x _ y _ h => genIndex.injective h) fun i hi => ⟨gen i, ?_, genIndex_gen i⟩
  · obtain ⟨i, rfl⟩ := gen_bijective.2 x
    simpa using hx
  · simpa using hi

/-- With one pair of basepoints the symmetric grading is the negative one. -/
theorem alexanderReflection_id (s : Fin 1 → ℚ) :
    alexanderReflection (id : Fin 1 → Fin 1) s = -s := by
  funext t
  rw [alexanderReflection, Finset.filter_true_of_mem (fun u _ => Subsingleton.elim _ _)]
  simp

/-- **The gradings of the complex.** -/
theorem isGrading {J} (hJ : IsOddPath J) :
    IsGrading (range ∘ lowerCurve) (range ∘ upperCurve) (fun _ : Fin 1 => wPoint)
      (fun _ : Fin 1 => zPoint) J id maslovGrading alexander := by
  refine ⟨fun x y φ μ nw hμ hw => ?_, fun x y φ t nw nz hw hz => ?_, ⟨_, ?_,
    delta_single_first J, ?_⟩, fun e he c hc _ => ?_, fun s => ?_⟩
  · obtain ⟨i, rfl⟩ := gen_bijective.2 x
    obtain ⟨j, rfl⟩ := gen_bijective.2 y
    rw [(isMaslovIndex_iff φ μ).1 hμ, maslovDifference, Fin.sum_univ_one,
      (multiplicity_wPoint_iff φ _).1 (hw 0)]
    simp only [maslovGrading, genIndex_gen]
    fin_cases i <;> fin_cases j <;> rfl
  · obtain ⟨i, rfl⟩ := gen_bijective.2 x
    obtain ⟨j, rfl⟩ := gen_bijective.2 y
    obtain rfl := Subsingleton.elim t 0
    rw [alexanderDifference, Finset.filter_true_of_mem (fun u _ => Subsingleton.elim _ _),
      Fin.sum_univ_one, (multiplicity_wPoint_iff φ _).1 (hw 0 rfl),
      (multiplicity_zPoint_iff φ _).1 (hz 0 rfl)]
    simp only [alexander, genIndex_gen]
    fin_cases i <;> fin_cases j <;> norm_num
  · refine AddSubgroup.subset_closure ⟨gen 0, 0, by simp [maslovGrading], ?_⟩
    rw [MvPolynomial.monomial_zero', map_one]
    rfl
  · rintro ⟨e, he⟩
    have h := constantCoeff_minus_apply hJ e 0
    rw [if_neg (by decide), show delta J e = Finsupp.single (gen 0) 1 from he] at h
    simp at h
  · have hz := (AddSubgroup.closure_le ⊥).2 ?_ hc
    · exact (AddSubgroup.mem_bot.1 hz) ▸ zero_mem _
    rintro _ ⟨x, m, hm, -⟩
    simp only [maslovGrading, Fin.sum_univ_one] at hm
    omega
  · refine (finsum_finrank J _ _ _).trans (Eq.trans ?_ (finsum_finrank J _ _ _).symm)
    refine Finset.card_bij (fun i _ => Fin.rev i) (fun i hi => ?_)
      (fun i _ j _ h => Fin.rev_injective h) fun i hi => ⟨Fin.rev i, ?_, Fin.rev_rev i⟩
    all_goals
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, alexander, genIndex_gen,
        alexanderReflection_id, Pi.neg_apply, funext_iff, Fin.forall_fin_one] at hi ⊢
      fin_cases i <;> simp at hi ⊢ <;> linarith

/-- **Every grading has the same Alexander part.** -/
theorem eq_alexander_of_isGrading {M : Gen → ℤ} {A : Gen → Fin 1 → ℚ}
    (h : IsGrading (range ∘ lowerCurve) (range ∘ upperCurve) (fun _ : Fin 1 => wPoint)
      (fun _ : Fin 1 => zPoint) J id M A) : A = alexander := by
  classical
  obtain ⟨-, hA, -, -, hsym⟩ := h
  have hd : ∀ j : Fin 3, A (gen 1) 0 - A (gen j) 0 =
      ((![0, 0, 1] : Fin 3 → ℤ) j : ℚ) - ((![1, 0, 0] : Fin 3 → ℤ) j : ℚ) := by
    intro j
    obtain ⟨β⟩ := exists_class_from_middle j
    rw [hA (gen 1) (gen j) β 0 (fun _ => (![1, 0, 0] : Fin 3 → ℤ) j)
      (fun _ => (![0, 0, 1] : Fin 3 → ℤ) j)
      (fun _ _ => (multiplicity_wPoint_iff β _).2 (by simp))
      (fun _ _ => (multiplicity_zPoint_iff β _).2 (by simp))]
    rw [alexanderDifference, Finset.filter_true_of_mem (fun u _ => Subsingleton.elim _ _),
      Fin.sum_univ_one]
  have h0 : A (gen 0) 0 = A (gen 1) 0 + 1 := by
    have := hd 0
    simp at this
    linarith
  have h2 : A (gen 2) 0 = A (gen 1) 0 - 1 := by
    have := hd 2
    simp at this
    linarith
  have hmem : ∀ i, ∃ j, A (gen j) 0 = -A (gen i) 0 := by
    intro i
    have hs := (finsum_finrank J M A (A (gen i))).symm.trans
      ((hsym _).trans (finsum_finrank J M A _))
    obtain ⟨j, hj⟩ := Finset.card_pos.1 (hs ▸ Finset.card_pos.2 ⟨i, by simp⟩)
    refine ⟨j, (congrFun (Finset.mem_filter.1 hj).2 0).trans ?_⟩
    simp [alexanderReflection_id]
  obtain ⟨j, hj⟩ := hmem 0
  obtain ⟨k, hk⟩ := hmem 2
  have hv : ∀ i : Fin 3, A (gen i) 0 = A (gen 1) 0 + (1 - ((i : ℕ) : ℚ)) := by
    intro i
    fin_cases i
    exacts [by simpa using h0, by simp, by
      show A (gen 2) 0 = _
      rw [h2]
      norm_num
      ring]
  have hb : A (gen 1) 0 = 0 := by
    rw [hv j, hv 0] at hj
    rw [hv k, hv 2] at hk
    have hj' : ((j : ℕ) : ℚ) ≤ 2 := by exact_mod_cast Nat.le_of_lt_succ j.isLt
    have hk' : (0 : ℚ) ≤ ((k : ℕ) : ℚ) := Nat.cast_nonneg _
    norm_num at hj hk
    linarith
  funext x t
  obtain ⟨i, rfl⟩ := gen_bijective.2 x
  rw [Subsingleton.elim t 0, hv i, hb, zero_add]
  simp [alexander]

end FurtherTheory.TrefoilDiagram
