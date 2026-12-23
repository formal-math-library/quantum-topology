/-
The knot Floer complexes with two variables of the two trefoils.
-/
import Canon.Lemmas.FloerAnalysis.LINK.SquareTransfer
import Canon.Models.FurtherNotions.KnotFloer.TrefoilPaths
import Canon.FurtherNotions.Agreement.ModifiedComplex.Sanity

/-!
# The complexes of the trefoils with two variables

On the diagram of genus one of the right-handed trefoil, with the three crossings `a`, `b`, `c`, the
complex over `F₂[U, V]` sends `b` to `U a + V c`, for a generic path.  With the two curves exchanged
the diagram is one of the left-handed trefoil, and the complex for the reversed path is the
transpose.

## Main results

* `FurtherNotions.TrefoilUpsilon.isGrading_iff`, `FurtherNotions.TrefoilUpsilon.isGrading_dual_iff`: the
  gradings of the two trefoils.
* `FurtherNotions.TrefoilUpsilon.isUpsilonOfComplex_iff`,
  `FurtherNotions.TrefoilUpsilon.isUpsilonOfComplex_dual_iff`: the functions `Υ` of the two complexes.
-/

noncomputable section

namespace FurtherNotions.TrefoilUpsilon

open Set HeegaardFloer FloerAnalysis FurtherTheory.TrefoilDiagram
open scoped Manifold ContDiff

variable {J : ℝ → ∀ x : SymmetricProductSpace AngleTorus 1,
  TangentSpace 𝓘(ℝ, Fin 1 → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin 1 → ℂ) x}

/-- There are regular paths. -/
theorem exists_isRegularPath : ∃ J, IsRegularPath J := by
  obtain ⟨A, -⟩ := exists_analyticData
  have h := KnotFloer.holdsForGenericPath_isRegularPath A.meetsEveryRegion A.disjoint_closure
    A.exists_isNearlySymmetric
  obtain ⟨J, hJ, -⟩ := A.toNearlySymmetricData.exists_of_holdsForGenericPath h h
  exact ⟨J, hJ⟩

/-- The multiplicities at the two basepoints of the classes from the middle crossing. -/
def multiplicity : Fin 2 → Fin 3 → ℤ := ![![1, 0, 0], ![0, 0, 1]]

/-- **The differential of the right-handed trefoil**, for any order of the basepoints: it sends the
middle crossing to the variable of `w` times the first plus that of `z` times the last. -/
theorem minusDifferential_perm_apply (hJ : IsRegularPath J) (σ : Equiv.Perm (Fin 2)) (i j : Fin 3) :
    minusDifferential (range ∘ lowerCurve) (range ∘ upperCurve) (![wPoint, zPoint] ∘ σ) J
      (Finsupp.single (gen i) 1) (gen j) =
        if i = 1 ∧ j = 0 then MvPolynomial.X (σ.symm 0)
        else if i = 1 ∧ j = 2 then MvPolynomial.X (σ.symm 1) else 0 := by
  classical
  have : Finite ↥(torus.model SymmetricProductSpace.mk (range ∘ lowerCurve) ∩
      torus.model SymmetricProductSpace.mk (range ∘ upperCurve)) := inferInstanceAs (Finite Gen)
  refine (MinusDifferential.single_apply (gen i) (gen j)).trans ?_
  have hm : ∀ (φ : WhitneyClass (torus (range ∘ lowerCurve)) (torus (range ∘ upperCurve))
      (gen i).1 (gen j).1) (k : Fin 2) (n : ℤ),
      HasClassMultiplicity SymmetricProductSpace.mk (range ∘ lowerCurve) (range ∘ upperCurve)
        (![wPoint, zPoint] k) φ n ↔ n = multiplicity k j - multiplicity k i := fun φ k n => by
    fin_cases k
    exacts [multiplicity_wPoint_iff φ n, multiplicity_zPoint_iff φ n]
  have hone : ∀ (φ : WhitneyClass (torus (range ∘ lowerCurve)) (torus (range ∘ upperCurve))
      (gen i).1 (gen j).1), Odd (unparametrizedModuli 𝓘(ℝ, Fin 1 → ℂ) J
        (torus (range ∘ lowerCurve)) (torus (range ∘ upperCurve)) (gen i).1 (gen j).1 φ).ncard →
      height i - height j = 1 → ∀ k : Fin 2,
        (∀ l, multiplicity l j - multiplicity l i = if k = l then 1 else 0) →
          ∑ᶠ m : Fin 2 →₀ ℕ, MvPolynomial.monomial m
            (diskCount SymmetricProductSpace.mk (range ∘ lowerCurve) (range ∘ upperCurve) J
              (gen i).1 (gen j).1 fun φ =>
              (∀ μ, HasClassMaslovIndex SymmetricProductSpace.mk (range ∘ lowerCurve)
                (range ∘ upperCurve) φ μ → μ = 1) ∧
              ∀ l n, HasClassMultiplicity SymmetricProductSpace.mk (range ∘ lowerCurve)
                (range ∘ upperCurve) ((![wPoint, zPoint] ∘ σ) l) φ n ↔ n = m l) =
            MvPolynomial.X (σ.symm k) := by
    intro φ hodd hμ k hk
    have hs : ∀ l, (if k = σ l then 1 else 0 : ℤ) = (Finsupp.single (σ.symm k) 1 : Fin 2 →₀ ℕ) l :=
      fun l => by simp [Finsupp.single_apply, Equiv.symm_apply_eq]
    rw [finsum_eq_single _ (Finsupp.single (σ.symm k) 1) fun m hne => ?_, MvPolynomial.X]
    · refine congrArg _ (diskCount_eq_one hodd hμ
        ⟨fun μ h => ((isMaslovIndex_iff _ μ).1 h).trans hμ, fun l n => ?_⟩)
      rw [Function.comp_apply, hm, hk, hs]
    · rw [show diskCount _ _ _ _ _ _ _ = 0 from ?_, map_zero]
      refine finsum_eq_zero_of_forall_eq_zero fun ψ => if_neg fun h => hne (Finsupp.ext fun l => ?_)
      have := (hm ψ (σ l) _).1 ((h.2.2 l _).2 rfl)
      rw [hk, hs] at this
      exact_mod_cast this
  split_ifs with h h'
  · obtain ⟨rfl, rfl⟩ := h
    exact hone _ hJ.odd_pointed (by simp [height]) 0 (by simp [Fin.forall_fin_two, multiplicity])
  · obtain ⟨rfl, rfl⟩ := h'
    exact hone _ hJ.odd_free (by simp [height]) 1 (by simp [Fin.forall_fin_two, multiplicity])
  · refine finsum_eq_zero_of_forall_eq_zero fun k => ?_
    rw [show diskCount _ _ _ _ _ _ _ = 0 from ?_, map_zero]
    refine finsum_eq_zero_of_forall_eq_zero fun ψ => if_neg fun h1 => ?_
    have := (isMaslovIndex_iff ψ 1).1 h1.1
    revert h h' this
    fin_cases i <;> fin_cases j <;> simp [height]

/-- **The differential of the right-handed trefoil**: it sends the middle crossing to `U` times the
first plus `V` times the last. -/
theorem minusDifferential_apply (hJ : IsRegularPath J) (i j : Fin 3) :
    minusDifferential (range ∘ lowerCurve) (range ∘ upperCurve) ![wPoint, zPoint] J
      (Finsupp.single (gen i) 1) (gen j) =
        if i = 1 ∧ j = 0 then MvPolynomial.X 0 else if i = 1 ∧ j = 2 then MvPolynomial.X 1
          else 0 :=
  minusDifferential_perm_apply hJ 1 i j

/-- Two Maslov gradings that differ by a constant are equal, since both have the top class in degree
zero. -/
theorem maslov_unique {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
    [Nonempty S] {d l r : ℕ} {a b : Fin d → Set S} {w z : Fin l → S} {comp : Fin l → Fin r}
    {J : ℝ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
    {M M' : ↥(torus a ∩ torus b) → ℤ} {A A' : ↥(torus a ∩ torus b) → Fin r → ℚ}
    (h : IsGrading a b w z J comp M A) (h' : IsGrading a b w z J comp M' A') {k : ℤ}
    (hk : ∀ x, M' x = M x + k) : M' = M := by
  have key : ∀ {M M' : ↥(torus a ∩ torus b) → ℤ} {A A' : ↥(torus a ∩ torus b) → Fin r → ℚ}
      (_ : IsGrading a b w z J comp M A) (_ : IsGrading a b w z J comp M' A') {k : ℤ}
      (_ : ∀ x, M' x = M x + k), k ≤ 0 := fun h h' k hk => by
    obtain ⟨-, -, ⟨c, hc, hd, hr⟩, -, -⟩ := h
    by_contra! hlt
    refine hr (h'.2.2.2.1 k hlt c (MinusLaws.mem_maslovPiece_iff.2 fun x m hm => ?_) hd)
    have h1 := MinusLaws.mem_maslovPiece_iff.1 hc x m hm
    have h2 := hk x
    omega
  have h1 := key h h' hk
  have h2 := key h' h (k := -k) fun x => by rw [hk]; ring
  funext x
  rw [hk]
  omega

/-- **The gradings of the right-handed trefoil.** -/
theorem isGrading_iff (hJ : IsRegularPath J) {M : Gen → ℤ} {A : Gen → Fin 1 → ℚ} :
    IsGrading (range ∘ lowerCurve) (range ∘ upperCurve) (fun _ : Fin 1 => wPoint)
      (fun _ : Fin 1 => zPoint) J id M A ↔ M = maslovGrading ∧ A = alexander := by
  have h0 := isGrading hJ.odd_free
  refine ⟨fun h => ⟨maslov_unique h0 h (k := M (gen 1) - maslovGrading (gen 1)) fun x => ?_,
    eq_alexander_of_isGrading J h⟩, fun ⟨hM, hA⟩ => hM ▸ hA ▸ h0⟩
  obtain ⟨j, rfl⟩ := gen_bijective.2 x
  obtain ⟨φ⟩ := exists_class_from_middle j
  have e1 := h.1 (gen 1) (gen j) φ _ _ ((isMaslovIndex_iff φ _).2 rfl)
    fun _ => (multiplicity_wPoint_iff φ _).2 rfl
  have e2 := h0.1 (gen 1) (gen j) φ _ _ ((isMaslovIndex_iff φ _).2 rfl)
    fun _ => (multiplicity_wPoint_iff φ _).2 rfl
  omega

/-- **The right-handed trefoil** has `Υ(t) = -1 + |1 - t|`. -/
theorem isUpsilonOfComplex_iff (hJ : IsRegularPath J) (f : Icc (0 : ℝ) 2 → ℝ) :
    IsUpsilonOfComplex (minusDifferential (range ∘ lowerCurve) (range ∘ upperCurve)
      ![wPoint, zPoint] J) maslovGrading (fun x => alexander x 0) f ↔
        f = fun t : Icc (0 : ℝ) 2 => -1 + |1 - (t : ℝ)| := by
  have he : Function.Bijective (Sum.elim ![0, 2] ![1] : Fin 2 ⊕ Fin 1 → Fin 3) := by decide
  rw [UpsilonOfComplexSanity.isUpsilonOfComplex_equiv (Equiv.ofBijective _ (gen_bijective.comp he))
    (δ := UpsilonOfComplexSanity.staircase ![1] ![1]) fun x y => ?_,
    ← UpsilonOfComplexSanity.isUpsilonOfComplex_rightTrefoil_iff]
  · have hM : maslovGrading ∘ gen ∘ (Sum.elim ![0, 2] ![1] : Fin 2 ⊕ Fin 1 → Fin 3) =
        Sum.elim ![0, -2] ![-1] := funext fun x => by
      rcases x with i | i <;> fin_cases i <;> simp [maslovGrading]
    have hA : (fun x => alexander x 0) ∘ gen ∘ (Sum.elim ![0, 2] ![1] : Fin 2 ⊕ Fin 1 → Fin 3) =
        Sum.elim ![1, -1] ![0] := funext fun x => by
      rcases x with i | i <;> fin_cases i <;> norm_num [alexander]
    exact Eq.to_iff (congrArg₂ (fun M A => IsUpsilonOfComplex _ M A f) hM hA)
  · refine (minusDifferential_apply hJ _ _).trans ?_
    rcases x with i | i
    · fin_cases i <;> simp [UpsilonOfComplexSanity.staircase]
    · fin_cases i
      rw [UpsilonOfComplexSanity.staircase_inr]
      rcases y with i | i <;> fin_cases i <;> simp

/-! ### The left-handed trefoil -/

/-- The generators of the diagram with the two curves exchanged. -/
abbrev DualGen : Type := ↥(torus (range ∘ upperCurve) ∩ torus (range ∘ lowerCurve))

/-- The generator at a crossing. -/
def dualGen (i : Fin 3) : DualGen :=
  ⟨(gen i).1, (gen i).2.2, (gen i).2.1⟩

/-- These are all of them. -/
theorem dualGen_bijective : Function.Bijective dualGen :=
  (Duality.dualGenerator diagram).symm.bijective.comp gen_bijective

/-- The reversed path of almost complex structures. -/
abbrev reversed (J : ℝ → ∀ x : SymmetricProductSpace AngleTorus 1,
    TangentSpace 𝓘(ℝ, Fin 1 → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin 1 → ℂ) x) :
    ℝ → ∀ x : SymmetricProductSpace AngleTorus 1,
      TangentSpace 𝓘(ℝ, Fin 1 → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin 1 → ℂ) x :=
  Duality.reversePath 𝓘(ℝ, Fin 1 → ℂ) J

/-- **The differential of the left-handed trefoil** is the transpose. -/
theorem minusDifferential_dual_apply {l : ℕ} (W : Fin l → AngleTorus) (i j : Fin 3) :
    minusDifferential (range ∘ upperCurve) (range ∘ lowerCurve) W (reversed J)
        (Finsupp.single (dualGen i) 1) (dualGen j) =
      minusDifferential (range ∘ lowerCurve) (range ∘ upperCurve) W J
        (Finsupp.single (gen j) 1) (gen i) :=
  Link.minusDifferential_dual_apply (D := diagram) (dualGen i) (dualGen j)

/-- **The left-handed trefoil** has `Υ(t) = 1 - |1 - t|`. -/
theorem isUpsilonOfComplex_dual_iff (hJ : IsRegularPath J)
    {M : DualGen → ℤ} {A : DualGen → ℚ} (hM : M ∘ dualGen = ![0, 1, 2])
    (hA : A ∘ dualGen = ![-1, 0, 1]) (f : Icc (0 : ℝ) 2 → ℝ) :
    IsUpsilonOfComplex (minusDifferential (range ∘ upperCurve) (range ∘ lowerCurve)
      ![wPoint, zPoint] (reversed J)) M A f ↔
        f = fun t : Icc (0 : ℝ) 2 => 1 - |1 - (t : ℝ)| := by
  rw [UpsilonOfComplexSanity.isUpsilonOfComplex_equiv (Equiv.ofBijective _ dualGen_bijective)
    (δ := Finsupp.linearCombination _ ![Finsupp.single 1 (MvPolynomial.X 0), 0,
      Finsupp.single (1 : Fin 3) (MvPolynomial.X 1)]) fun x y => ?_,
    ← UpsilonOfComplexSanity.isUpsilonOfComplex_leftTrefoil_iff]
  · exact Eq.to_iff (congrArg₂ (fun M A => IsUpsilonOfComplex _ M A f) hM hA)
  · refine (minusDifferential_dual_apply _ x y).trans ((minusDifferential_apply hJ _ _).trans ?_)
    fin_cases x <;> fin_cases y <;> simp

/-- Without a differential the total rank in an Alexander grading is the number of generators of
this grading. -/
theorem finsum_finrank_zero {G : Type*} [Finite G] (M : G → ℤ) (A : G → Fin 1 → ℚ)
    (s : Fin 1 → ℚ) :
    ∑ᶠ e : ℤ, Module.finrank (ZMod 2)
      (bigradedHomology (0 : (G →₀ ZMod 2) →ₗ[ZMod 2] (G →₀ ZMod 2)) M A e s) =
        Nat.card {x : G // A x = s} := by
  classical
  have := Fintype.ofFinite G
  have h : ∀ e, Module.finrank (ZMod 2)
      (bigradedHomology (0 : (G →₀ ZMod 2) →ₗ[ZMod 2] (G →₀ ZMod 2)) M A e s) =
        ((Finset.univ.filter fun x : G => A x = s).filter fun x => M x = e).card := fun e => by
    unfold bigradedHomology
    rw [(Submodule.quotEquivOfEqBot _ (by
        rw [Submodule.map_zero, Submodule.comap_bot, Submodule.ker_subtype])).finrank_eq,
      (LinearEquiv.ofEq _ _ (by rw [LinearMap.ker_zero, inf_top_eq])).finrank_eq]
    refine (Finsupp.supportedEquivFinsupp _).finrank_eq.trans
      ((Module.finrank_finsupp_self (ZMod 2)).trans ?_)
    rw [Finset.filter_filter, ← Fintype.card_subtype]
    exact Fintype.card_congr (Equiv.subtypeEquivRight fun _ => and_comm)
  simp only [h]
  rw [finsum_eq_sum_of_support_subset _ (s := Finset.univ.image M) (fun e he => by
    obtain ⟨x, hx⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero he)
    exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨x, Finset.mem_univ _, (Finset.mem_filter.1 hx).2⟩)),
    ← Finset.card_eq_sum_card_fiberwise fun x _ => Finset.mem_image.2 ⟨x, Finset.mem_univ _, rfl⟩,
    Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- The differential of `CF⁻` of the left-handed trefoil. -/
theorem minusDifferential_dual (hJ : IsRegularPath J)
    (v : DualGen →₀ MvPolynomial (Fin 1) (ZMod 2)) :
    minusDifferential (range ∘ upperCurve) (range ∘ lowerCurve) (fun _ : Fin 1 => wPoint)
      (reversed J) v =
        Finsupp.single (dualGen 1) (MvPolynomial.X 0 * v (dualGen 0) + v (dualGen 2)) := by
  classical
  have h : minusDifferential (range ∘ upperCurve) (range ∘ lowerCurve) (fun _ : Fin 1 => wPoint)
      (reversed J) = (Finsupp.lsingle (dualGen 1) : _ →ₗ[MvPolynomial (Fin 1) (ZMod 2)] _) ∘ₗ
        ((MvPolynomial.X 0 : MvPolynomial (Fin 1) (ZMod 2)) • Finsupp.lapply (dualGen 0) +
          Finsupp.lapply (dualGen 2)) := by
    refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring <| Finsupp.ext fun y => ?_
    obtain ⟨i, rfl⟩ := dualGen_bijective.2 x
    obtain ⟨j, rfl⟩ := dualGen_bijective.2 y
    refine (minusDifferential_dual_apply _ i j).trans ((delta_apply hJ j i).trans ?_)
    fin_cases i <;> fin_cases j <;> simp [dualGen_bijective.1.eq_iff]
  exact LinearMap.congr_fun h v

variable (J) in
/-- The hat differential of the left-handed trefoil. -/
abbrev hatDual : (DualGen →₀ ZMod 2) →ₗ[ZMod 2] (DualGen →₀ ZMod 2) :=
  hatFloerDifferential SymmetricProductSpace.mk (range ∘ upperCurve) (range ∘ lowerCurve)
    (fun _ : Fin 1 => wPoint) (fun _ : Fin 1 => zPoint) (reversed J)

/-- It is zero: every class of index one meets a basepoint. -/
theorem hatDual_eq_zero : hatDual J = 0 := by
  classical
  refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring ?_
  refine (Finsupp.linearCombination_single _ (1 : ZMod 2) x).trans ((one_smul _ _).trans ?_)
  refine finsum_eq_zero_of_forall_eq_zero fun y => ?_
  refine Finsupp.single_eq_zero.2 (finsum_eq_zero_of_forall_eq_zero fun φ => if_neg ?_)
  obtain ⟨i, rfl⟩ := dualGen_bijective.2 x
  obtain ⟨j, rfl⟩ := dualGen_bijective.2 y
  obtain ⟨ψ, rfl⟩ := (Duality.classEquiv (Tα := torus (range ∘ lowerCurve))
    (Tβ := torus (range ∘ upperCurve)) (x := (gen j).1) (y := (gen i).1)).surjective φ
  rintro ⟨hμ, -, h⟩
  have h1 := (isMaslovIndex_iff ψ 1).1 ((Duality.hasClassMaslovIndex_classEquiv_iff
    (fun p p' => SymmetricProductSpace.mk_eq_mk_iff p p') diagram.isCurveFamily_lower
    diagram.isCurveFamily_upper diagram.crosses ψ 1).1 hμ)
  have h2 := (multiplicity_wPoint_iff ψ 0).1
    ((Duality.hasClassMultiplicity_classEquiv_iff ψ 0).1 (((h 0).1 0).2 rfl))
  have h3 := (multiplicity_zPoint_iff ψ 0).1
    ((Duality.hasClassMultiplicity_classEquiv_iff ψ 0).1 (((h 0).2 0).2 rfl))
  revert h1 h2 h3
  fin_cases i <;> fin_cases j <;> simp [height]

/-- The total rank in an Alexander grading is the number of generators of this grading. -/
theorem finsum_finrank_dual (M : DualGen → ℤ) (A : DualGen → Fin 1 → ℚ) (s : Fin 1 → ℚ) :
    ∑ᶠ e : ℤ, Module.finrank (ZMod 2) (bigradedHomology (hatDual J) M A e s) =
      Nat.card {x : DualGen // A x = s} := by
  have : Finite DualGen := .of_surjective _ dualGen_bijective.2
  rw [hatDual_eq_zero]
  exact finsum_finrank_zero M A s

/-- **The gradings of the left-handed trefoil.** -/
theorem exists_isGrading_dual (hJ : IsRegularPath J) :
    ∃ M A, IsGrading (range ∘ upperCurve) (range ∘ lowerCurve) (fun _ : Fin 1 => wPoint)
      (fun _ : Fin 1 => zPoint) (reversed J) id M A ∧ M ∘ dualGen = ![0, 1, 2] ∧
        (fun x => A x 0) ∘ dualGen = ![-1, 0, 1] := by
  classical
  have hrel := (DoublyPointed.isRelativeGrading_dual_iff ⟨diagram, 0, rfl, zPoint⟩ maslovGrading
    alexander).2 ⟨(isGrading hJ.odd_free).1, (isGrading hJ.odd_free).2.1⟩
  set M : DualGen → ℤ := fun x => -maslovGrading (Duality.dualGenerator diagram x)
  set A : DualGen → Fin 1 → ℚ := fun x => -alexander (Duality.dualGenerator diagram x)
  have hM : M ∘ dualGen = ![0, 1, 2] := funext fun i => by
    show -maslovGrading (gen i) = _
    fin_cases i <;> simp [maslovGrading]
  have hA : (fun x => A x 0) ∘ dualGen = ![-1, 0, 1] := funext fun i => by
    show -alexander (gen i) 0 = _
    fin_cases i <;> norm_num [alexander]
  have hne : ∀ {i j}, i ≠ j → dualGen i ≠ dualGen j := fun h e => h (dualGen_bijective.1 e)
  have h3 : ∃ c ∈ maslovPiece M 0, minusDifferential (range ∘ upperCurve) (range ∘ lowerCurve)
      (fun _ : Fin 1 => wPoint) (reversed J) c = 0 ∧ c ∉ LinearMap.range (minusDifferential
        (range ∘ upperCurve) (range ∘ lowerCurve) (fun _ : Fin 1 => wPoint) (reversed J)) := by
    refine ⟨Finsupp.single (dualGen 0) 1 + Finsupp.single (dualGen 2) (MvPolynomial.X 0),
      add_mem (AddSubgroup.subset_closure ⟨dualGen 0, 0, ?_, rfl⟩)
        (AddSubgroup.subset_closure ⟨dualGen 2, Finsupp.single 0 1, ?_, rfl⟩), ?_, ?_⟩
    · simpa using congrFun hM 0
    · have := congrFun hM 2
      simp at this ⊢
      omega
    · simp [minusDifferential_dual hJ, hne, CharTwo.add_self_eq_zero]
    · rintro ⟨v, hv⟩
      rw [minusDifferential_dual hJ] at hv
      simpa [hne] using DFunLike.congr_fun hv (dualGen 0)
  have h4 : ∀ e : ℤ, 0 < e → ∀ c ∈ maslovPiece M e, minusDifferential (range ∘ upperCurve)
      (range ∘ lowerCurve) (fun _ : Fin 1 => wPoint) (reversed J) c = 0 → c ∈ LinearMap.range
        (minusDifferential (range ∘ upperCurve) (range ∘ lowerCurve) (fun _ : Fin 1 => wPoint)
          (reversed J)) := by
    intro e he c hc hdc
    have h0 : c (dualGen 0) = 0 := by
      by_contra h0
      obtain ⟨m, hm⟩ := MvPolynomial.support_nonempty.2 h0
      have h1 := MinusLaws.mem_maslovPiece_iff.1 hc _ m hm
      have h2 : M (dualGen 0) = 0 := congrFun hM 0
      simp only [h2, Fin.sum_univ_one] at h1
      omega
    rw [minusDifferential_dual hJ] at hdc
    have h2 : c (dualGen 2) = 0 := by simpa [h0] using hdc
    refine ⟨Finsupp.single (dualGen 2) (c (dualGen 1)), Finsupp.ext fun x => ?_⟩
    obtain ⟨i, rfl⟩ := dualGen_bijective.2 x
    rw [minusDifferential_dual hJ]
    fin_cases i <;> simp [hne, h0, h2]
  refine ⟨M, A, ⟨hrel.1, hrel.2, h3, h4, fun s => ?_⟩, hM, hA⟩
  refine (finsum_finrank_dual M A s).trans (Eq.trans ?_ (finsum_finrank_dual M A _).symm)
  let E : Fin 3 ≃ DualGen := Equiv.ofBijective _ dualGen_bijective
  have hneg : ∀ x, A (E (Fin.rev (E.symm x))) = -A x := fun x => by
    obtain ⟨i, rfl⟩ := E.surjective x
    rw [E.symm_apply_apply]
    refine funext fun k => ?_
    rw [Subsingleton.elim k 0]
    refine (congrFun hA (Fin.rev i)).trans (Eq.trans ?_ (congrArg Neg.neg (congrFun hA i)).symm)
    fin_cases i <;> simp
  refine Nat.card_congr ((E.symm.trans (Fin.revPerm.trans E)).subtypeEquiv fun x => ?_)
  rw [alexanderReflection_id]
  show _ ↔ A (E (Fin.rev (E.symm x))) = -s
  rw [hneg, neg_inj]

/-- The gradings of the left-handed trefoil are the only ones. -/
theorem isGrading_dual_iff (hJ : IsRegularPath J) {M : DualGen → ℤ} {A : DualGen → Fin 1 → ℚ} :
    IsGrading (range ∘ upperCurve) (range ∘ lowerCurve) (fun _ : Fin 1 => wPoint)
      (fun _ : Fin 1 => zPoint) (reversed J) id M A ↔
        M ∘ dualGen = ![0, 1, 2] ∧ (fun x => A x 0) ∘ dualGen = ![-1, 0, 1] := by
  obtain ⟨M₀, A₀, h₀, hM₀, hA₀⟩ := exists_isGrading_dual hJ
  constructor
  · intro h
    have hrel : ∀ j, M (dualGen j) - M (dualGen 1) = M₀ (dualGen j) - M₀ (dualGen 1) ∧
        A (dualGen j) 0 - A (dualGen 1) 0 = A₀ (dualGen j) 0 - A₀ (dualGen 1) 0 := fun j => by
      obtain ⟨ψ⟩ := exists_class_from_middle j
      have hμ := (Duality.hasClassMaslovIndex_classEquiv_iff
        (fun p p' => SymmetricProductSpace.mk_eq_mk_iff p p') diagram.isCurveFamily_lower
        diagram.isCurveFamily_upper diagram.crosses ψ _).2 ((isMaslovIndex_iff ψ _).2 rfl)
      have hw := (Duality.hasClassMultiplicity_classEquiv_iff ψ _).2
        ((multiplicity_wPoint_iff ψ _).2 rfl)
      have hz := (Duality.hasClassMultiplicity_classEquiv_iff ψ _).2
        ((multiplicity_zPoint_iff ψ _).2 rfl)
      exact ⟨(h.1 (dualGen j) (dualGen 1) _ _ (fun _ => _) hμ fun _ => hw).trans
        (h₀.1 (dualGen j) (dualGen 1) _ _ _ hμ fun _ => hw).symm,
        (h.2.1 (dualGen j) (dualGen 1) _ 0 (fun _ => _) (fun _ => _) (fun _ _ => hw)
          fun _ _ => hz).trans (h₀.2.1 (dualGen j) (dualGen 1) _ 0 _ _ (fun _ _ => hw)
            fun _ _ => hz).symm⟩
    obtain rfl := maslov_unique h₀ h (k := M (dualGen 1) - M₀ (dualGen 1)) fun x => by
      obtain ⟨j, rfl⟩ := dualGen_bijective.2 x
      have := (hrel j).1
      omega
    refine ⟨hM₀, ?_⟩
    have hv : ∀ j : Fin 3, A (dualGen j) 0 = A (dualGen 1) 0 + ((j : ℕ) - 1) := fun j => by
      have h1 := (hrel j).2
      rw [show A₀ (dualGen j) 0 = _ from congrFun hA₀ j,
        show A₀ (dualGen 1) 0 = _ from congrFun hA₀ 1, sub_eq_iff_eq_add'] at h1
      refine h1.trans (congrArg _ ?_)
      fin_cases j <;> norm_num
    have hneg : ∀ i : Fin 3, ∃ j : Fin 3, A (dualGen j) 0 = -A (dualGen i) 0 := fun i => by
      have : Finite DualGen := .of_surjective _ dualGen_bijective.2
      have h1 := (finsum_finrank_dual M A (A (dualGen i))).symm.trans
        ((h.2.2.2.2 _).trans (finsum_finrank_dual M A _))
      have : Nonempty {x : DualGen // A x = A (dualGen i)} := ⟨⟨_, rfl⟩⟩
      obtain ⟨x, hx⟩ := (Nat.card_pos_iff.1 (h1 ▸ Nat.card_pos)).1
      obtain ⟨j, rfl⟩ := dualGen_bijective.2 x
      exact ⟨j, by rw [hx, alexanderReflection_id]; rfl⟩
    obtain ⟨k, hk⟩ := hneg 0
    obtain ⟨l, hl⟩ := hneg 2
    rw [hv k, hv 0] at hk
    rw [hv l, hv 2] at hl
    have hk' : ((k : ℕ) : ℚ) ≤ 2 := by exact_mod_cast Nat.le_of_lt_succ k.isLt
    have hl' : (0 : ℚ) ≤ ((l : ℕ) : ℚ) := Nat.cast_nonneg _
    have h1 : A (dualGen 1) 0 = 0 := by
      norm_num at hk hl
      linarith
    funext j
    refine (hv j).trans ?_
    rw [h1]
    fin_cases j <;> norm_num
  · rintro ⟨hM, hA⟩
    obtain rfl : M = M₀ := funext fun x => by
      obtain ⟨i, rfl⟩ := dualGen_bijective.2 x
      exact congrFun (hM.trans hM₀.symm) i
    obtain rfl : A = A₀ := funext fun x => by
      obtain ⟨i, rfl⟩ := dualGen_bijective.2 x
      refine funext fun k => ?_
      rw [Subsingleton.elim k 0]
      exact congrFun (hA.trans hA₀.symm) i
    exact h₀

end FurtherNotions.TrefoilUpsilon
