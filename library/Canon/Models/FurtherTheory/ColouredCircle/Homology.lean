/-
The homology of the closed projector on two strands over any ring, with its torsion.
-/
import Canon.Models.FurtherTheory.ColouredCircle.States
import Mathlib.Data.ZMod.QuotientRing

/-!
# The homology of the closed projector on two strands

The circle of colour two has, with falling differentials, the homology of
`○○ → ○{1} → ○{3} → ⋯`: rank one in the bidegrees `(0, 0)`, `(0, -2)`, `(2 a, 4 a - 2)` and
`(2 a + 1, 4 a + 2)`, and the scalars modulo `2` in `(2 a + 1, 4 a)`, for `a ≥ 1`.  Where `2` is not
a zero divisor there is nothing else.
-/

open CategoryTheory Limits BarNatan BarNatan.TwoStrand Diagram Diagram.PD

noncomputable section

namespace FurtherTheory.ColouredCircle

variable (R : Type) [CommRing R]

/-- The part of degree `q` of the field theory. -/
abbrev part (q : ℤ) : ShiftedDotted R 0 ⥤ ModuleCat.{0} R :=
  ShiftedDotted.tqftPart R ⋙ GradedObject.eval q

attribute [local instance] Abelian.hasFiniteBiproducts

/-- The homology of the closure in a negative degree. -/
theorem nonempty_homology_tracePart (q : ℤ) (k : ℕ) {r : ℤ} (hr : ((k + 1 : ℕ) : ℤ) = -r) :
    Nonempty ((tracePart R q).homology r ≅
      (neighbours (loopObj R) (loopDiff R) (part R q) (loopDiff_comp R) k).homology) := by
  obtain ⟨φ⟩ := nonempty_traceComplex_iso R
  obtain ⟨ψ⟩ := nonempty_homology_sequenceComplex (loopObj R) (loopDiff R) (part R q)
    (loopDiff_comp R) k hr
  exact ⟨(HomologicalComplex.homologyFunctor _ _ r).mapIso
    (((Mat_.lift (part R q)).mapHomologicalComplex (ComplexShape.down ℤ)).mapIso φ) ≪≫ ψ⟩

variable {R} in
/-- A test map for the homology of the closure in a negative degree. -/
theorem nonempty_homology_of_test {M : Type} [AddCommGroup M] [Module R M] {q : ℤ} (k : ℕ) {r : ℤ}
    (hr : ((k + 1 : ℕ) : ℤ) = -r)
    (π : (ShiftedDotted.emptyShifted R q ⟶ loopObj R (k + 1)) →ₗ[R] M)
    (hs : ∀ m, ∃ x, x ≫ loopDiff R (k + 1) = 0 ∧ π x = m)
    (hk : ∀ x, x ≫ loopDiff R (k + 1) = 0 → π x = 0 → ∃ y, y ≫ loopDiff R k = x)
    (hf : ∀ y, π (y ≫ loopDiff R k) = 0) :
    Nonempty ((tracePart R q).homology r ≃ₗ[R] M) := by
  obtain ⟨φ⟩ := nonempty_homology_tracePart R q k hr
  obtain ⟨ψ⟩ := nonempty_homology_linearEquiv (neighbours (loopObj R) (loopDiff R) (part R q)
    (loopDiff_comp R) k) π hs hk hf
  exact ⟨φ.toLinearEquiv ≪≫ₗ ψ⟩

/-- The maps between the circles by parity. -/
theorem loopDiff_succ (k : ℕ) :
    (Even k → loopDiff R (k + 1) = 0) ∧
      (¬ Even k → loopDiff R (k + 1) = loopDot R k + loopDot R k) :=
  ⟨fun h => if_pos h, fun h => if_neg h⟩

/-- **Rank one in `(2 a + 1, 4 a + 2)`**, `a ≥ 1`: the disk. -/
theorem nonempty_homology_disk (a : ℕ) {q r : ℤ} (hq : q = 4 * (a + 1) + 2)
    (hr : r = -(2 * (a + 1) + 1)) :
    Nonempty ((tracePart R q).homology r ≃ₗ[R] R) := by
  have h0 : Subsingleton (ShiftedDotted.emptyShifted R q ⟶ loopObj R (2 * a + 1 + 1)) :=
    subsingleton_loopObj R _ (by push_cast; omega) (by push_cast; omega)
  have hg : loopDiff R (2 * a + 2 + 1) = 0 := (loopDiff_succ R _).1 ⟨a + 1, by ring⟩
  let e := diskPart R (2 * a + 2) (q := q) (by push_cast; omega)
  refine nonempty_homology_of_test (2 * a + 2) (by push_cast; omega) e.toLinearMap
    (fun m => ⟨e.symm m, by rw [hg, comp_zero], e.apply_symm_apply m⟩)
    (fun x _ hx => ⟨0, ?_⟩) fun y => ?_
  · rw [zero_comp]
    exact (e.map_eq_zero_iff.1 hx).symm
  · rw [Subsingleton.elim y 0, zero_comp, map_zero]

/-- **The torsion**: the scalars modulo `2` in `(2 a + 1, 4 a)`, `a ≥ 1`, the dotted disk. -/
theorem nonempty_homology_torsion (a : ℕ) {q r : ℤ} (hq : q = 4 * (a + 1))
    (hr : r = -(2 * (a + 1) + 1)) :
    Nonempty ((tracePart R q).homology r ≃ₗ[R] R ⧸ Ideal.span {(2 : R)}) := by
  have hg : loopDiff R (2 * a + 2 + 1) = 0 := (loopDiff_succ R _).1 ⟨a + 1, by ring⟩
  have hd : loopDiff R (2 * a + 1 + 1) = loopDot R (2 * a + 1) + loopDot R (2 * a + 1) :=
    (loopDiff_succ R _).2 (by simp)
  let e := diskPart R (2 * a + 1) (q := q) (by push_cast; omega)
  let e' := dottedPart R (2 * a + 1 + 1) (q := q) (by push_cast; omega)
  have he : ∀ y, e' (y ≫ loopDiff R (2 * a + 1 + 1)) = 2 * e y := fun y => by
    rw [hd, Preadditive.comp_add, map_add,
      dottedPart_comp_loopDot R (2 * a + 1) (by push_cast; omega) (by push_cast; omega)]
    exact (two_mul _).symm
  refine nonempty_homology_of_test (2 * a + 1 + 1) (by push_cast; omega)
    ((Submodule.mkQ (Ideal.span {(2 : R)})) ∘ₗ e'.toLinearMap) (fun m => ?_) (fun x _ hx => ?_)
    fun y => ?_
  · obtain ⟨m, rfl⟩ := Submodule.mkQ_surjective _ m
    exact ⟨e'.symm m, by rw [hg, comp_zero], congrArg _ (e'.apply_symm_apply m)⟩
  · obtain ⟨m, hm⟩ := Ideal.mem_span_singleton.1 ((Submodule.Quotient.mk_eq_zero _).1 hx)
    refine ⟨e.symm m, e'.injective ?_⟩
    rw [he, LinearEquiv.apply_symm_apply]
    exact hm.symm
  · refine (Submodule.Quotient.mk_eq_zero _).2 (Ideal.mem_span_singleton.2 ⟨e y, he y⟩)

/-- **Rank one in `(2 a, 4 a - 2)`**, `a ≥ 1`: the dotted disk. -/
theorem nonempty_homology_dotted (a : ℕ) {q r : ℤ} (hq : q = 4 * (a + 1) - 2)
    (hr : r = -(2 * (a + 1))) :
    Nonempty ((tracePart R q).homology r ≃ₗ[R] R) := by
  have h0 : Subsingleton (ShiftedDotted.emptyShifted R q ⟶ loopObj R (2 * a + 1 + 1 + 1)) :=
    subsingleton_loopObj R _ (by push_cast; omega) (by push_cast; omega)
  have hf : loopDiff R (2 * a + 1) = 0 := (loopDiff_succ R _).1 (even_two_mul a)
  let e := dottedPart R (2 * a + 1) (q := q) (by push_cast; omega)
  refine nonempty_homology_of_test (2 * a + 1) (by push_cast; omega) e.toLinearMap
    (fun m => ⟨e.symm m, Subsingleton.elim _ _, e.apply_symm_apply m⟩)
    (fun x _ hx => ⟨0, ?_⟩) fun y => ?_
  · rw [zero_comp]
    exact (e.map_eq_zero_iff.1 hx).symm
  · rw [hf, comp_zero, map_zero]

/-- A vanishing homology from a surjective or an injective map. -/
theorem subsingleton_homology {q : ℤ} (k : ℕ) {r : ℤ} (hr : ((k + 1 : ℕ) : ℤ) = -r)
    (hk : ∀ x : ShiftedDotted.emptyShifted R q ⟶ loopObj R (k + 1),
      x ≫ loopDiff R (k + 1) = 0 → ∃ y, y ≫ loopDiff R k = x) :
    Subsingleton ((tracePart R q).homology r) := by
  obtain ⟨φ⟩ := nonempty_homology_of_test (R := R) (M := PUnit) (q := q) k hr 0
    (fun _ => ⟨0, zero_comp, rfl⟩) (fun x hx _ => hk x hx) fun _ => rfl
  exact φ.toEquiv.subsingleton

/-- **Nothing else** in the negative degrees, where `2` is not a zero divisor. -/
theorem subsingleton_homology_tracePart (h2 : ∀ x : R, 2 * x = 0 → x = 0) {q r : ℤ} (hr : r < 0)
    (h₁ : ∀ a : ℕ, ¬ (r = -(2 * (a + 1) + 1) ∧ (q = 4 * (a + 1) + 2 ∨ q = 4 * (a + 1))))
    (h₃ : ∀ a : ℕ, ¬ (r = -(2 * (a + 1)) ∧ q = 4 * (a + 1) - 2)) :
    Subsingleton ((tracePart R q).homology r) := by
  obtain ⟨k, hk⟩ : ∃ k : ℕ, ((k + 1 : ℕ) : ℤ) = -r := ⟨(-r - 1).toNat, by omega⟩
  by_cases hq : q ≠ 2 * k + 2 ∧ q ≠ 2 * k
  · have := subsingleton_loopObj R k hq.1 hq.2
    exact subsingleton_homology R k hk fun x _ => ⟨0, Subsingleton.elim _ _⟩
  rcases Nat.even_or_odd k with ⟨a, ha⟩ | ⟨a, ha⟩
  · -- only the merging is left, which is surjective
    obtain rfl : k = 0 := by
      by_contra hne
      obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
      exact h₁ b ⟨by omega, by omega⟩
    refine subsingleton_homology R 0 hk fun x _ => ?_
    rcases eq_or_ne q 2 with rfl | hne
    · obtain ⟨e, he⟩ := exists_bothPart R
      refine ⟨e.symm (diskPart R 0 (by norm_num) x),
        (diskPart R 0 (q := 2) (by norm_num)).injective ((he _).trans ?_)⟩
      rw [LinearEquiv.apply_symm_apply]
    · obtain rfl : q = 0 := by push_cast at hq; omega
      obtain ⟨T⟩ : Nonempty DottedState := Fintype.card_pos_iff.1 (by rw [card_dottedState]; omega)
      let e := dottedPart R 0 (q := 0) (by norm_num)
      refine ⟨(stateBasis R 0 (closed strands) 0).repr.symm (Finsupp.single T (e x)),
        e.injective ((dottedPart_comp_loopMerge R _).trans ?_)⟩
      rw [LinearEquiv.apply_symm_apply, Fintype.sum_eq_single T fun T' hT' =>
        Finsupp.single_eq_of_ne hT', Finsupp.single_eq_same]
  · -- twice the dot is injective
    have hq' : q = 2 * k + 2 := by
      by_contra hne
      exact h₃ a ⟨by omega, by omega⟩
    have hd : loopDiff R (k + 1) = loopDot R k + loopDot R k :=
      (loopDiff_succ R _).2 (Nat.not_even_iff_odd.2 ⟨a, ha⟩)
    refine subsingleton_homology R k hk fun x hx => ⟨0, ?_⟩
    have hq'' : q = 2 * ((k + 1 : ℕ) : ℤ) := by push_cast; omega
    have h := congrArg (dottedPart R (k + 1) hq'') hx
    rw [hd, Preadditive.comp_add, map_add, dottedPart_comp_loopDot R k hq', map_zero,
      ← two_mul] at h
    rw [zero_comp]
    exact ((diskPart R k hq').map_eq_zero_iff.1 (h2 _ h)).symm

/-- A test map for the homology of the closure in the degree `0`. -/
theorem nonempty_homology_zero_of_test {M : Type} [AddCommGroup M] [Module R M] {q : ℤ}
    (π : (ShiftedDotted.emptyShifted R q ⟶ loopObj R 0) →ₗ[R] M)
    (hs : ∀ m, ∃ x, x ≫ loopMerge R = 0 ∧ π x = m)
    (hk : ∀ x, x ≫ loopMerge R = 0 → π x = 0 → x = 0) :
    Nonempty ((tracePart R q).homology 0 ≃ₗ[R] M) := by
  obtain ⟨φ⟩ := nonempty_traceComplex_iso R
  obtain ⟨χ⟩ := nonempty_homology_sequenceComplex_zero (loopObj R) (loopDiff R) (part R q)
    (loopDiff_comp R) (ModuleCat.isZero_of_subsingleton (ModuleCat.of R PUnit))
  obtain ⟨ψ⟩ := nonempty_homology_linearEquiv (ShortComplex.mk
    (0 : ModuleCat.of R PUnit ⟶ (part R q).obj (loopObj R 0)) ((part R q).map (loopDiff R 0))
    zero_comp) π hs (fun x hx h => ⟨0, (hk x hx h).symm⟩) fun _ => map_zero π
  exact ⟨((HomologicalComplex.homologyFunctor _ _ 0).mapIso
    (((Mat_.lift (part R q)).mapHomologicalComplex (ComplexShape.down ℤ)).mapIso φ) ≪≫
      χ).toLinearEquiv ≪≫ₗ ψ⟩

/-- **Rank one in `(0, 0)` and in `(0, -2)`** and nothing else in the homological degree `0`. -/
theorem homology_zero_tracePart :
    Nonempty ((tracePart R 0).homology 0 ≃ₗ[R] R) ∧
      Nonempty ((tracePart R (-2)).homology 0 ≃ₗ[R] R) ∧
      ∀ q, q ≠ 0 → q ≠ -2 → Subsingleton ((tracePart R q).homology 0) := by
  refine ⟨?_, ?_, fun q h0 h2 => ?_⟩
  · obtain ⟨T, T', hne, hT⟩ := Finset.card_eq_two.1
      ((Finset.card_univ (α := DottedState)).trans card_dottedState)
    let b := (stateBasis R 0 (closed strands) 0).repr
    have hsum : ∀ f : ShiftedDotted.emptyShifted R 0 ⟶ loopObj R 0,
        dottedPart R 0 (q := 0) (by norm_num) (f ≫ loopMerge R) = b f T + b f T' := fun f => by
      rw [dottedPart_comp_loopMerge, hT, Finset.sum_pair hne]
    refine nonempty_homology_zero_of_test R (Finsupp.lapply T ∘ₗ b.toLinearMap) (fun m => ?_)
      fun x hx h => ?_
    · refine ⟨b.symm (Finsupp.single T m - Finsupp.single T' m), ?_, ?_⟩
      · refine (dottedPart R 0 (q := 0) (by norm_num)).injective ((hsum _).trans ?_)
        simp [hne, hne.symm]
      · change b (b.symm _) T = m
        rw [LinearEquiv.apply_symm_apply]
        simp [hne]
    · have h' : b x T' = 0 := by
        have := hsum x
        rwa [hx, map_zero, show b x T = 0 from h, zero_add, eq_comm] at this
      refine b.map_eq_zero_iff.1 (Finsupp.ext fun U => ?_)
      have hU : U ∈ ({T, T'} : Finset DottedState) := hT ▸ Finset.mem_univ U
      rcases Finset.mem_insert.1 hU with rfl | hU
      · exact h
      · rw [Finset.mem_singleton.1 hU]
        exact h'
  · have := subsingleton_loopObj R 0 (q := -2) (by norm_num) (by norm_num)
    let e : (ShiftedDotted.emptyShifted R (-2) ⟶ loopObj R 0) ≃ₗ[R] R :=
      stateEquiv R (closed strands) 0 (-2) Finset.univ fun T => by
        rw [Smoothing.stateDegree, card_closed_strands, ← Finset.card_eq_iff_eq_univ,
          card_closed_strands]
        omega
    exact nonempty_homology_zero_of_test R e.toLinearMap
      (fun m => ⟨e.symm m, Subsingleton.elim _ _, e.apply_symm_apply m⟩)
      fun x _ hx => e.map_eq_zero_iff.1 hx
  · have hx : ∀ x : ShiftedDotted.emptyShifted R q ⟶ loopObj R 0, x ≫ loopMerge R = 0 → x = 0 := by
      intro x hx
      rcases eq_or_ne q 2 with rfl | hne
      · obtain ⟨e, he⟩ := exists_bothPart R
        have h := he x
        rw [hx, map_zero] at h
        exact e.map_eq_zero_iff.1 h.symm
      · have : Subsingleton (ShiftedDotted.emptyShifted R q ⟶ loopObj R 0) := by
          refine subsingleton_tqftPart_obj q (loopObj R 0)
            fun (T : Finset (closed strands).Loop) hT => ?_
          have hT' : (Fintype.card (closed strands).Loop : ℤ) - 2 * T.card = q - 0 := hT
          have h4 := Finset.card_le_univ T
          rw [card_closed_strands] at hT' h4
          omega
        exact Subsingleton.elim _ _
    obtain ⟨φ⟩ := nonempty_homology_zero_of_test R (M := PUnit) (q := q) 0
      (fun _ => ⟨0, zero_comp, rfl⟩) fun x h _ => hx x h
    exact φ.toEquiv.subsingleton

/-- There is nothing in the positive degrees. -/
theorem subsingleton_homology_of_pos (q : ℤ) {r : ℤ} (hr : 0 < r) :
    Subsingleton ((tracePart R q).homology r) := by
  obtain ⟨φ⟩ := nonempty_traceComplex_iso R
  let K := ((Mat_.lift (part R q)).mapHomologicalComplex (ComplexShape.down ℤ)).obj
    (Mat_.sequenceComplex (loopObj R) (loopDiff R) (loopDiff_comp R))
  have hz : IsZero (K.X r) := by
    refine (Mat_.lift (part R q)).map_isZero ?_
    have : IsEmpty (Mat_.sequenceObj (loopObj R) r).ι := ⟨fun (k : Mat_.SequenceIndex r) => by
      have := k.2
      omega⟩
    exact isZero_mat_of_isEmpty (Mat_.sequenceObj (loopObj R) r)
  have h : IsZero (K.homology r) := ShortComplex.isZero_homology_of_isZero_X₂ _ hz
  exact ModuleCat.subsingleton_of_isZero (h.of_iso
    ((HomologicalComplex.homologyFunctor _ _ r).mapIso
      (((Mat_.lift (part R q)).mapHomologicalComplex (ComplexShape.down ℤ)).mapIso φ)))

section Coloured

variable (e : circle.Component ≃ Fin 1) (cut : circle.CutPoints circleOrientation)

/-- **The complex of the circle of colour two**, with falling differentials, is
`○○ → ○{1} → ○{3} → ⋯` with the merging, zero and twice the dot in turn. -/
theorem nonempty_homotopyEquiv_colouredComplex :
    Nonempty (HomotopyEquiv
      (colouredComplex R e colourTwo (fun _ => Nat.two_pos) cut
        (Or.inr rfl : StepsByOne (ComplexShape.down ℤ)))
      (Mat_.sequenceComplex (loopObj R) (loopDiff R) (loopDiff_comp R))) := by
  obtain rfl : e = TwoStrand.loopComponent := Equiv.ext fun _ => Subsingleton.elim _ _
  obtain rfl : cut = loopCut := by
    obtain ⟨d, h₁, h₂⟩ := cut
    obtain rfl : d = loopCut.dart :=
      funext fun q => (Quotient.inductionOn q fun d => d.1.elim0 : False).elim
    rfl
  obtain ⟨E⟩ := nonempty_homotopyEquiv_traceComplex (R := R)
    (fun j => categorifiedProjector R (Or.inr rfl) (colourTwo j))
    (fun j => boundedAbove_categorifiedProjector R _ (colourTwo j))
    fun j => ⟨_, isCategorifiedProjector_categorifiedProjector R _ _, ⟨HomotopyEquiv.refl _⟩⟩
  obtain ⟨φ⟩ := nonempty_traceComplex_iso R
  exact ⟨E.trans (HomotopyEquiv.ofIso φ)⟩

/-- The homology of the circle of colour two is that of the closed projector on two strands. -/
theorem nonempty_colouredHomology_linearEquiv (i j : ℤ) :
    Nonempty (colouredHomology R e colourTwo (fun _ => Nat.two_pos) cut
      (Or.inr rfl : StepsByOne (ComplexShape.down ℤ)) i j ≃ₗ[R]
        (tracePart R j).homology (-i)) := by
  obtain ⟨E⟩ := nonempty_homotopyEquiv_colouredComplex R e cut
  obtain ⟨φ⟩ := nonempty_traceComplex_iso R
  have hP : cableNumPositive circle circleOrientation (colourMult e colourTwo) = 0 := by
    obtain rfl : e = TwoStrand.loopComponent := Equiv.ext fun _ => Subsingleton.elim _ _
    decide +kernel
  have hN : cableNumNegative circle circleOrientation (colourMult e colourTwo) = 0 := by
    obtain rfl : e = TwoStrand.loopComponent := Equiv.ext fun _ => Subsingleton.elim _ _
    decide +kernel
  have key : ∀ (q r : ℤ), q = j → r = -i →
      Nonempty ((((Mat_.lift (part R q)).mapHomologicalComplex (ComplexShape.down ℤ)).obj
          (colouredComplex R e colourTwo (fun _ => Nat.two_pos) cut
            (Or.inr rfl : StepsByOne (ComplexShape.down ℤ)))).homology r ≃ₗ[R]
        (tracePart R j).homology (-i)) := by
    rintro q r rfl rfl
    exact ⟨(((Mat_.lift (part R q)).mapHomotopyEquiv
      (E.trans (HomotopyEquiv.ofIso φ.symm))).toHomologyIso _).toLinearEquiv⟩
  refine key _ _ (by simp [hP, hN]) ?_
  simp only [hN, ChainComplex.next]
  push_cast
  ring

/-- **The integral homology of the circle of colour two**, with falling differentials. -/
theorem colouredHomology_int :
    let H := colouredHomology ℤ e colourTwo (fun _ => Nat.two_pos) cut
      (Or.inr rfl : StepsByOne (ComplexShape.down ℤ))
    (Nonempty (H 0 (-2) ≃ₗ[ℤ] ℤ) ∧ Nonempty (H 0 0 ≃ₗ[ℤ] ℤ)) ∧
      (∀ k : ℕ, 0 < k → Nonempty (H (2 * k) (4 * k - 2) ≃ₗ[ℤ] ℤ) ∧
        Nonempty (H (2 * k + 1) (4 * k + 2) ≃ₗ[ℤ] ℤ) ∧
        Nonempty (H (2 * k + 1) (4 * k) ≃ₗ[ℤ] ZMod 2)) ∧
      ∀ i j : ℤ, ¬ (i = 0 ∧ (j = -2 ∨ j = 0)) →
        (∀ k : ℕ, 0 < k → ¬ (i = 2 * k ∧ j = 4 * k - 2) ∧
          ¬ (i = 2 * k + 1 ∧ (j = 4 * k + 2 ∨ j = 4 * k))) → Subsingleton (H i j) := by
  intro H
  have key := nonempty_colouredHomology_linearEquiv ℤ e cut
  obtain ⟨⟨φ₀⟩, ⟨φ₂⟩, hz⟩ := homology_zero_tracePart ℤ
  refine ⟨⟨?_, ?_⟩, fun k hk => ?_, fun i j h0 hk => ?_⟩
  · obtain ⟨ψ⟩ := key 0 (-2)
    exact ⟨ψ ≪≫ₗ φ₂⟩
  · obtain ⟨ψ⟩ := key 0 0
    exact ⟨ψ ≪≫ₗ φ₀⟩
  · obtain ⟨a, rfl⟩ : ∃ a, k = a + 1 := ⟨k - 1, by omega⟩
    obtain ⟨ψ₁⟩ := key (2 * (a + 1 : ℕ)) (4 * (a + 1 : ℕ) - 2)
    obtain ⟨ψ₂⟩ := key (2 * (a + 1 : ℕ) + 1) (4 * (a + 1 : ℕ) + 2)
    obtain ⟨ψ₃⟩ := key (2 * (a + 1 : ℕ) + 1) (4 * (a + 1 : ℕ))
    obtain ⟨χ₁⟩ := nonempty_homology_dotted ℤ a (q := 4 * (a + 1 : ℕ) - 2)
      (r := -(2 * (a + 1 : ℕ))) (by push_cast; ring) (by push_cast; ring)
    obtain ⟨χ₂⟩ := nonempty_homology_disk ℤ a (q := 4 * (a + 1 : ℕ) + 2)
      (r := -(2 * (a + 1 : ℕ) + 1)) (by push_cast; ring) (by push_cast; ring)
    obtain ⟨χ₃⟩ := nonempty_homology_torsion ℤ a (q := 4 * (a + 1 : ℕ))
      (r := -(2 * (a + 1 : ℕ) + 1)) (by push_cast; ring) (by push_cast; ring)
    exact ⟨⟨ψ₁ ≪≫ₗ χ₁⟩, ⟨ψ₂ ≪≫ₗ χ₂⟩,
      ⟨ψ₃ ≪≫ₗ χ₃ ≪≫ₗ (Int.quotientSpanEquivZMod 2).toAddEquiv.toIntLinearEquiv⟩⟩
  · obtain ⟨ψ⟩ := key i j
    suffices Subsingleton ((tracePart ℤ j).homology (-i)) from ψ.toEquiv.subsingleton
    rcases lt_trichotomy i 0 with hi | rfl | hi
    · exact subsingleton_homology_of_pos ℤ j (by omega)
    · exact hz j (fun h => h0 ⟨rfl, Or.inr h⟩) fun h => h0 ⟨rfl, Or.inl h⟩
    · refine subsingleton_homology_tracePart ℤ (fun x hx => by omega) (by omega)
        (fun a h => (hk (a + 1) a.succ_pos).2 ⟨by push_cast; omega, by push_cast; omega⟩)
        fun a h => (hk (a + 1) a.succ_pos).1 ⟨by push_cast; omega, by push_cast; omega⟩

end Coloured

end FurtherTheory.ColouredCircle
