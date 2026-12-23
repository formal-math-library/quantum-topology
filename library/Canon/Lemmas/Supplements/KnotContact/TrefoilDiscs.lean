/-
A disc with two negative punctures over a trefoil.
-/
import Canon.Lemmas.Braid.TwistGrid
import Canon.Lemmas.FurtherTheory.LinkAugmentation.Trefoil
import Canon.Lemmas.FurtherTheorems.ConormalAugmentation.Coefficients
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.LocalStrips

/-!
# A disc with two negative punctures

Over a generic right-handed trefoil some rigid disc has at least two negative punctures.  Otherwise
the differential of its algebra would be affine, and for real values of the coefficients the real
part of an augmentation to `ℂ` would be one to `ℝ`.  But at `λ = -2`, `μ = 2`, `U = 4` the
augmentations of Ng's algebra of the trefoil are the roots of `4 y² - 2 y + 1`.

## Main result

* `Supplements.exists_isRigid_trefoil`
-/

open ComplementaryLemmas (lineWord lineWord_eq_prod)

noncomputable section

namespace Supplements

open Braid KnotContact FurtherTheorems.ConormalAugmentation NgDGA Windows

variable {K : SpaceKnot} {J : Phase → Phase →L[ℝ] Phase}
  {d : ReebChord K → FreeAlgebra Coefficient (ReebChord K)}

/-- If no rigid disc has two negative punctures, then the algebra has an augmentation to `ℝ` for all
real values of the coefficients for which it has one to `ℂ`. -/
theorem exists_isAugmentation_real (hd : IsFramedDifferential K J d)
    (h : ∀ D : ConeDisc K J, D.IsRigid → D.arity < 2) (φ : Coefficient →+* ℝ)
    (hg : let := (Complex.ofRealHom.comp φ).toAlgebra
      ∃ g : FreeAlgebra Coefficient (ReebChord K) →ₐ[Coefficient] ℂ,
        IsAugmentation ReebChord.degree d g) :
    let := φ.toAlgebra
    ∃ g : FreeAlgebra Coefficient (ReebChord K) →ₐ[Coefficient] ℝ,
      IsAugmentation ReebChord.degree d g := by
  intro i1
  let i2 := (Complex.ofRealHom.comp φ).toAlgebra
  obtain ⟨g, hg⟩ := hg
  let g' : FreeAlgebra Coefficient (ReebChord K) →ₐ[Coefficient] ℝ :=
    FreeAlgebra.lift Coefficient fun c => (g (FreeAlgebra.ι Coefficient c)).re
  refine ⟨g', fun x hx => by simp [g', hg.map_ι x hx], fun x => ?_⟩
  obtain ⟨-, N, hN, cap, path, hsum⟩ := hd
  obtain ⟨n, D, σ, m, hD, -, -, hx⟩ := hsum x
  have h1 (i) : g' (lineWord (D i)) = (g (lineWord (D i))).re := by
    have h2 := h (D i) (hD i).1.2
    rw [lineWord_eq_prod]
    obtain ⟨l, hl⟩ : ∃ l, List.ofFn (D i).negative = l := ⟨_, rfl⟩
    have h3 : l.length < 2 := by rwa [← hl, List.length_ofFn]
    rw [hl]
    match l, h3 with
    | [], _ => simp
    | [c], _ => simp [g']
  have h2 : g' (d x) = (g (d x)).re := by
    rw [hx]
    simp only [map_sum, map_smul, h1, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Algebra.smul_def, Algebra.smul_def]
    exact (Complex.re_ofReal_mul _ _).symm
  rw [h2, hg.map_d, Complex.zero_re]

/-- The algebra of the trefoil at `λ = -2`, `μ = 2`, `U = 4` has no augmentation to `ℝ`. -/
theorem not_isAugmentation_trefoilWord {lam μ U : ℝˣ} (h1 : (lam : ℝ) = -2) (h2 : (μ : ℝ) = 2)
    (h3 : (U : ℝ) = 4) : ¬ ∃ ε : FreeAlgebra ℝ (Generator (Fin 2)) →ₐ[ℝ] ℝ,
      (∀ g : Generator (Fin 2), g.degree ≠ 0 → ε (FreeAlgebra.ι ℝ g) = 0) ∧
        ∀ x, ε (differential 2 lam μ U 1 trefoilWord x) = 0 := by
  rintro ⟨ε, hdeg, hε⟩
  have h4 := (forall_differentialGen_iff lam μ U 1 trefoilWord hdeg).1 fun g => by
    simpa [differential] using hε (FreeAlgebra.ι ℝ g)
  rw [mk_trefoilWord] at h4
  obtain ⟨ε₀, h5⟩ := (isAugmentablePoint_trefoil lam μ U 1).1 ⟨_, h4⟩
  obtain ⟨x, y, rfl⟩ : ∃ x y, ε₀ = pairChar x y := by
    refine ⟨ε₀ (FreeAlgebra.ι ℝ ⟨((0 : Fin 2), (1 : Fin 2)), by decide⟩),
      ε₀ (FreeAlgebra.ι ℝ ⟨((1 : Fin 2), (0 : Fin 2)), by decide⟩), ?_⟩
    ext ⟨⟨i, j⟩, hij⟩
    fin_cases i <;> fin_cases j <;> simp at hij <;> simp [pairChar]
  obtain ⟨⟨hx, -⟩, ⟨-, -, h6, -⟩, -⟩ := (augments_trefoilTwist_iff _ μ U 1 x y).1 h5
  have hc : ((lam * μ ^ 3 * 1 * U⁻¹ : ℝˣ) : ℝ) = -4 := by
    simp [h1, h2, h3]
    norm_num
  rw [hc] at hx
  rw [h2, ← hx, Units.val_one] at h6
  nlinarith [sq_nonneg (4 * y - 1)]

/-- **Over a right-handed trefoil** some rigid disc has at least two negative punctures. -/
theorem exists_isRigid_trefoil : ∃ (K : SpaceKnot) (J : Phase → Phase →L[ℝ] Phase)
    (D : ConeDisc K J), K.IsotopicB Knot.rightTrefoil ∧ IsStandardRegular K J ∧ D.IsRigid ∧
      2 ≤ D.arity := by
  obtain ⟨v, hv⟩ : ∃ v : List (Fin (4 - 1) × Bool),
      IsClosure (BraidGroup.mk 4 (FreeGroup.mk v)) Knot.rightTrefoil := by
    obtain ⟨v, h⟩ := BraidGroup.exists_word _
    exact ⟨v, h ▸ (ClosedBraid.isClosure_rightTrefoil.stabilise ⟨1, by decide⟩ rfl true).stabilise
      ⟨2, by decide⟩ rfl true⟩
  obtain ⟨K, J, d, hK, hd, h⟩ := Thin.exists_isFramedDifferential_differentialGen
    (fun _ _ hn hM _ hδ => Thin.KnotFamily.exists_hasLocalStrips hn hM hδ) (by decide) le_rfl
    ⟨by omega, hv.sameCycle_toPerm⟩
  by_contra! hno
  have hw : IsClosure (BraidGroup.mk 2 (FreeGroup.mk trefoilWord)) Knot.rightTrefoil := by
    rw [mk_trefoilWord]
    exact ClosedBraid.isClosure_rightTrefoil
  replace h := isStableTameIsomorphic_trans h (stableEquiv_differentialGen_reverse _ _ _ 1 v
    trefoilWord hv hw (Knot.Link.Equivalent.refl _)).isStableTameIsomorphic
  rw [trefoilWord, List.reverse_replicate, ← trefoilWord] at h
  have hs := isSemifree_differentialGen (-coefficientUnit 0) (-coefficientUnit 1)
    (coefficientUnit 2) 1 trefoilWord
  obtain ⟨φ, hφ⟩ := exists_ringHom_coefficientUnit
    ![Units.mk0 (2 : ℝ) (by norm_num), Units.mk0 (-2 : ℝ) (by norm_num),
      Units.mk0 (4 : ℝ) (by norm_num)]
  obtain ⟨g, hg⟩ := exists_isAugmentation_real hd
    (hno K J · (Knot.Link.equivalent_iff_isotopic.1 (hK.equivalent hv)) hd.1) φ (by
      intro i2
      have h1 : ![(-2 : ℂ), 2, 4, 1] ∈ augmentationSet 2 trefoilWord :=
        (FurtherTheory.LinkAugmentation.mem_augmentationSet_trefoilWord_iff _).2
          ⟨by simp [Fin.forall_fin_succ], by rw [aeval_trefoilPoly]; simp; norm_num⟩
      have h2 (i) : algebraMap Coefficient ℂ (coefficientUnit i) = _ :=
        congrArg Complex.ofReal (hφ i)
      have h3 := (FurtherTheory.LinkAugmentation.coe_mem_augmentationSet_iff isKnotWord_trefoilWord
        (Units.map (algebraMap Coefficient ℂ : Coefficient →* ℂ) (-coefficientUnit 0))
        (Units.map (algebraMap Coefficient ℂ : Coefficient →* ℂ) (-coefficientUnit 1))
        (Units.map (algebraMap Coefficient ℂ : Coefficient →* ℂ) (coefficientUnit 2))
        (Units.map (algebraMap Coefficient ℂ : Coefficient →* ℂ) 1)).1 (by simpa [h2] using h1)
      obtain ⟨g, hg⟩ := (exists_isAugmentation_iff _ _ _ _ trefoilWord).2 h3
      exact hg.exists hs hd.isSemifree (isStableTameIsomorphic_symm h))
  let := φ.toAlgebra
  obtain ⟨g', hg'⟩ := hg.exists hd.isSemifree hs h
  have h1 := (exists_isAugmentation_iff _ _ _ _ trefoilWord).1 ⟨g', hg'⟩
  rw [map_one] at h1
  have h2 (i) : algebraMap Coefficient ℝ (coefficientUnit i) = _ := hφ i
  exact not_isAugmentation_trefoilWord (by simp [h2]) (by simp [h2]) (by simp [h2]) h1

end Supplements
