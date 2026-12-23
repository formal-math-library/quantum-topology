/-
The holomorphic discs between the real axis and the unit circle for the complex structure of the
plane and for its conjugate.
-/
import Canon.FloerAnalysis.Domain
import Canon.Lemmas.FloerTheory.StripExamples.PlaneBigon
import Canon.Lemmas.FloerAnalysis.CLS.MultiplicityExistence
import Canon.Lemmas.FloerAnalysis.Diagram.BigonSymmetric
import Canon.Lemmas.HeegaardFloer.Conjugation.PathTransfer
import Canon.Lemmas.HeegaardFloer.SphereComplex

/-!
# Discs of the plane for the complex structure and its conjugate

Between the real axis and the unit circle a holomorphic disc is constant or leads from `-1` to `1`,
and those of the second kind have Maslov index one.  Conjugation of the unit disc turns them into
the discs for the conjugate of the complex structure.  These lead from `1` to `-1` and have index
minus one: for this structure there are discs of low index that are not constant.

## Main results

* `StatementNotions.PlaneStrips.eq_or_of_isHolomorphicDisk`: the discs for the complex structure.
* `StatementNotions.PlaneStrips.eq_or_of_isHolomorphicDisk_conj`: those for its conjugate.
* `StatementNotions.PlaneStrips.multiplicity_eq`: the multiplicities.
* `StatementNotions.PlaneStrips.exists_bigon`, `StatementNotions.PlaneStrips.exists_bigon_conj`: discs
  that are not constant.
-/

open Set Metric HeegaardFloer PlaneModel FloerAnalysis FloerAnalysis.BigonSymmetric
open scoped Manifold ContDiff ComplexConjugate

noncomputable section

namespace StatementNotions.PlaneStrips

/-! ### Conjugation of the unit disc -/

/-- Conjugation of the closed unit disc. -/
def conjBall : C(closedBall (0 : ℂ) 1, closedBall (0 : ℂ) 1) where
  toFun z := ⟨conj (z : ℂ), mem_closedBall_zero_iff.2
    ((Complex.norm_conj _).trans_le (mem_closedBall_zero_iff.1 z.2))⟩
  continuous_toFun := by fun_prop

/-- It is an involution. -/
theorem comp_conjBall_conjBall {X : Type*} [TopologicalSpace X] (u : C(closedBall (0 : ℂ) 1, X)) :
    (u.comp conjBall).comp conjBall = u :=
  ContinuousMap.ext fun z => congrArg u (Subtype.ext (Complex.conj_conj (z : ℂ)))

/-- It reverses Whitney discs. -/
theorem isWhitneyDisk_comp_conjBall {X : Type*} [TopologicalSpace X] {A B : Set X} {x y : X}
    {u : C(closedBall (0 : ℂ) 1, X)} (h : IsWhitneyDisk A B x y u) :
    IsWhitneyDisk A B y x (u.comp conjBall) :=
  ⟨fun z hz => h.2.1 _ (by simp [conjBall, hz]), fun z hz => h.1 _ (by simp [conjBall, hz]),
    fun z hz hre => h.2.2.1 _ (by simpa [conjBall] using hz) (by simpa [conjBall] using hre),
    fun z hz hre => h.2.2.2 _ (by simpa [conjBall] using hz) (by simpa [conjBall] using hre)⟩

/-- It carries the holomorphic discs of a structure to those of the negative structure. -/
theorem isHolomorphicDisk_comp_conjBall {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
    [ChartedSpace H X] {J : ∀ p : X, TangentSpace I p →L[ℝ] TangentSpace I p}
    {u : C(closedBall (0 : ℂ) 1, X)} (h : IsHolomorphicDisk I (fun _ => J) u) :
    IsHolomorphicDisk I (fun _ p => -J p) (u.comp conjBall) := by
  have he : diskExtension (u.comp conjBall) = fun z => diskExtension u (conj z) := by
    funext z
    by_cases hz : z ∈ closedBall (0 : ℂ) 1
    · have hz' : conj z ∈ closedBall (0 : ℂ) 1 := by simpa using hz
      rw [diskExtension, diskExtension, dif_pos hz, dif_pos hz']
      rfl
    · have hz' : conj z ∉ closedBall (0 : ℂ) 1 := by simpa using hz
      rw [diskExtension, diskExtension, dif_neg hz, dif_neg hz']
      exact congrArg u (Subtype.ext (map_zero _))
  have hconj : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ fun z : ℂ => conj z :=
    Complex.conjCLE.contDiff.contMDiff
  have hball : ∀ z ∈ ball (0 : ℂ) 1, conj z ∈ ball (0 : ℂ) 1 := fun z hz => by simpa using hz
  refine ⟨he ▸ h.1.comp hconj.contMDiffOn hball, fun z hz => ?_⟩
  have hd : MDifferentiableAt 𝓘(ℝ, ℂ) I (diskExtension u) (conj z) :=
    (h.1.contMDiffAt (isOpen_ball.mem_nhds (hball z hz))).mdifferentiableAt (by simp)
  have hv : ∀ v w : ℂ, conj v = w → mfderiv 𝓘(ℝ, ℂ) I (fun z => diskExtension u (conj z)) z v =
      mfderiv 𝓘(ℝ, ℂ) I (diskExtension u) (conj z) w := fun v w hvw => by
    have := mfderiv_comp z hd (hconj.mdifferentiable (by simp) z)
    rw [show (fun z => diskExtension u (conj z)) = diskExtension u ∘ fun z : ℂ => conj z from rfl,
      this]
    refine congrArg (mfderiv 𝓘(ℝ, ℂ) I (diskExtension u) (conj z)) (Eq.trans ?_ hvw)
    rw [mfderiv_eq_fderiv]
    exact congrArg (fun L : ℂ →L[ℝ] ℂ => L v) (Complex.conjCLE.fderiv (x := z))
  have h2 := h.2 _ (hball z hz)
  rw [he]
  refine (hv Complex.I (-Complex.I) Complex.conj_I).trans ?_
  refine (map_neg _ _).trans ((congrArg Neg.neg h2).trans ?_)
  exact congrArg (fun w => -J (diskExtension u (conj z)) w) (hv 1 1 (map_one _)).symm

/-! ### The discs between the axis and the circle -/

/-- The discs in the symmetric product are those of the plane. -/
theorem exists_plane_disk {x y : ↥(realAxisTorus ∩ puncturedCircleTorus)}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace ℂ 1)}
    (hW : IsWhitneyDisk (torus axisCurve) (torus circleCurve) (genEquiv x) (genEquiv y) u)
    (hu : IsHolomorphicDisk 𝓘(ℝ, Fin 1 → ℂ) (complexStructurePath (SymmetricProductSpace ℂ 1)) u) :
    ∃ U : C(closedBall (0 : ℂ) 1, Fin 1 → ℂ), (∀ z, u z = Φ (U z)) ∧
      IsWhitneyDisk realAxisTorus puncturedCircleTorus (x : Fin 1 → ℂ) y U ∧
      IsHolomorphicDisk 𝓘(ℝ, Fin 1 → ℂ) standardStructure U := by
  obtain ⟨U, rfl⟩ := (ModuliTransport.compEquiv (ModuliTransport.realDiffeomorph Φ)).surjective u
  exact ⟨U, fun _ => rfl, (ComplexTransport.isWhitneyDisk_comp_iff Φ.toHomeomorph
    (CoefficientDiffeomorph.plane_apply ω) _ _ U).1 hW,
    (ModuliTransport.isHolomorphicDisk_comp_iff (ModuliTransport.intertwines_smul_I Φ)).1 hu⟩

/-- A holomorphic disc of the plane from a corner to itself is constant. -/
theorem eq_of_plane_disk {c : ℂ} {U : C(closedBall (0 : ℂ) 1, Fin 1 → ℂ)}
    (hW : IsWhitneyDisk realAxisTorus puncturedCircleTorus (fun _ => c) (fun _ => c) U)
    (hU : IsHolomorphicDisk 𝓘(ℝ, Fin 1 → ℂ) standardStructure U) (z : closedBall (0 : ℂ) 1) :
    U z = fun _ => c := by
  obtain ⟨hα, hβ, hm, hp⟩ := boundary_of_isWhitneyDisk_eval hW
  rw [← planeDisk_eval U] at hU
  have h := FloerTheory.StripExamples.eq_of_corner (A := {w | w.im = 0}) (fun _ => Or.inl)
    (continuousOn_diskExtension _) ((isHolomorphicDisk_planeDisk_iff _).1 hU) hα hβ
    (hp.trans hm.symm) z z.2
  rw [hm, diskExtension_of_mem _ z.2] at h
  exact funext fun i => (congrArg (U z) (Subsingleton.elim i 0)).trans h

/-- **For the complex structure a disc is constant or leads from `-1` to `1`.** -/
theorem eq_or_of_isHolomorphicDisk {x y : Gen}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace ℂ 1)}
    (hW : IsWhitneyDisk (torus axisCurve) (torus circleCurve) x y u)
    (hu : IsHolomorphicDisk 𝓘(ℝ, Fin 1 → ℂ) (complexStructurePath (SymmetricProductSpace ℂ 1)) u) :
    (∀ z, u z = x) ∨ x = minusGen ∧ y = plusGen := by
  obtain ⟨x, rfl⟩ := genEquiv.surjective x
  obtain ⟨y, rfl⟩ := genEquiv.surjective y
  obtain ⟨U, hU, hW, hh⟩ := exists_plane_disk hW hu
  rcases eq_genMinus_or_eq_genPlus x with rfl | rfl <;>
    rcases eq_genMinus_or_eq_genPlus y with rfl | rfl
  · exact Or.inl fun z => (hU z).trans (congrArg Φ (eq_of_plane_disk hW hh z))
  · exact Or.inr ⟨rfl, rfl⟩
  · exact absurd hh (not_isHolomorphicDisk_of_isWhitneyDisk_reversed hW)
  · exact Or.inl fun z => (hU z).trans (congrArg Φ (eq_of_plane_disk hW hh z))

/-- The conjugate of the complex structure. -/
abbrev conjStructure : EndomorphismPath 𝓘(ℝ, Fin 1 → ℂ) (SymmetricProductSpace ℂ 1) :=
  fun s p => -complexStructurePath (SymmetricProductSpace ℂ 1) s p

/-- **For the conjugate structure it is constant or leads from `1` to `-1`.** -/
theorem eq_or_of_isHolomorphicDisk_conj {x y : Gen}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace ℂ 1)}
    (hW : IsWhitneyDisk (torus axisCurve) (torus circleCurve) x y u)
    (hu : IsHolomorphicDisk 𝓘(ℝ, Fin 1 → ℂ) conjStructure u) :
    (∀ z, u z = x) ∨ x = plusGen ∧ y = minusGen := by
  have h := isHolomorphicDisk_comp_conjBall (J := conjStructure 0) hu
  rw [show (fun (_ : ℝ) (p : SymmetricProductSpace ℂ 1) => -conjStructure 0 p) =
    complexStructurePath _ from funext fun _ => funext fun _ => neg_neg _] at h
  refine (eq_or_of_isHolomorphicDisk (isWhitneyDisk_comp_conjBall hW) h).imp (fun hc z => ?_)
    And.symm
  have hy : ∀ z, u z = y := fun z => by
    rw [← comp_conjBall_conjBall u]
    exact hc _
  rw [hy, ← hy ⟨-Complex.I, by simp⟩, hW.1 _ rfl]

/-- At a point off the curves a disc has multiplicity zero or, in the upper half of the unit disc,
the difference of the heights of its ends. -/
theorem multiplicity_eq {p : ℂ} (hp : p ∉ ⋃ i, axisCurve i ∪ circleCurve i) {x y : Gen}
    {φ : WhitneyClass (torus axisCurve) (torus circleCurve) (x : SymmetricProductSpace ℂ 1) y}
    {k : ℤ} (h : IsClassMultiplicity axisCurve circleCurve p φ k) :
    k = if ‖p‖ < 1 ∧ 0 < p.im then height x - height y else 0 := by
  obtain ⟨x, rfl⟩ := genEquiv.surjective x
  obtain ⟨y, rfl⟩ := genEquiv.surjective y
  obtain ⟨φ, rfl⟩ := (classes x y).surjective φ
  replace h := (ComplexTransport.hasClassMultiplicity_classEquiv_iff Φ.toHomeomorph
    (CoefficientDiffeomorph.plane_apply ω) axisCurve circleCurve p φ k).1 h
  simp only [mem_iUnion, mem_union, not_exists, not_or] at hp
  obtain ⟨h1, h2⟩ := hp 0
  split_ifs with hpos
  · rcases eq_genMinus_or_eq_genPlus x with rfl | rfl <;>
      rcases eq_genMinus_or_eq_genPlus y with rfl | rfl
    · exact (eq_zero_of_hasClassMultiplicity_of_im_pos hpos.1 hpos.2 h).trans (sub_self _).symm
    · exact (eq_one_of_hasClassMultiplicity_of_im_pos hpos.1 hpos.2 h).trans
        (congrArg₂ (· - ·) height_minusGen height_plusGen).symm
    · exact (eq_neg_one_of_hasClassMultiplicity_of_im_pos hpos.1 hpos.2 h).trans
        (congrArg₂ (· - ·) height_plusGen height_minusGen).symm
    · exact (eq_zero_of_hasClassMultiplicity_of_im_pos hpos.1 hpos.2 h).trans (sub_self _).symm
  by_cases hn : ‖p‖ = 1
  · -- the boundary of a disc lies above the point `-i`
    obtain rfl : p = -Complex.I := by_contra fun h => h2 ⟨hn, h⟩
    obtain ⟨U, hU, -, hm⟩ := h
    obtain ⟨hα, hβ, -⟩ := boundary_of_isWhitneyDisk_eval (x := x.1 0) (y := y.1 0) (by
      rwa [show (fun _ => x.1 0) = x.1 from funext fun i => congrArg x.1 (Subsingleton.elim 0 i),
        show (fun _ => y.1 0) = y.1 from funext fun i => congrArg y.1 (Subsingleton.elim 0 i)])
    set f := diskExtension (⟨fun z => U z 0, by fun_prop⟩ : C(closedBall (0 : ℂ) 1, ℂ))
    have hI : ∀ z : ℂ, ‖z‖ = 1 → 0 < (f z - -Complex.I).im := fun z hz => by
      rcases le_total 0 z.re with h | h
      · simp [hα z hz h]
      · obtain ⟨h3, h4⟩ := hβ z hz h
        have h5 := Complex.abs_im_le_norm (f z)
        rw [h3, abs_le] at h5
        have h6 : (f z).im ≠ -1 := fun h6 => h4 (Complex.ext (by
          have := Complex.sq_norm (f z)
          rw [h3, Complex.normSq_apply, h6] at this
          have h7 : (f z).re * (f z).re = 0 := by linarith
          simpa using h7) (by simp [h6]))
        have := lt_of_le_of_ne h5.1 (Ne.symm h6)
        simp only [sub_neg_eq_add, Complex.add_im, Complex.I_im]
        linarith
    refine ((ModelDisk.hasWinding_of_slitPlane
      ((continuousOn_diskExtension_sub _ _).mono sphere_subset_closedBall)
      (fun z hz _ => Or.inr (hI z hz).ne') (fun z hz _ => Or.inr (neg_ne_zero.2 (hI z hz).ne'))
      ?_).unique (hasWinding_of_hasMultiplicity_eval hm)).symm
    rw [Complex.arg_neg_eq_arg_sub_pi_of_im_pos (hI _ (by simp)),
      Complex.arg_neg_eq_arg_sub_pi_of_im_pos (hI _ (by simp))]
    exact (show ∀ r s t : ℝ, r - (r - t) - (s - (s - t)) = 2 * t * (0 : ℤ) from
      fun r s t => by push_cast; ring) _ _ _
  · have hoff : ‖p‖ < 1 ∧ p.im < 0 ∨ 1 < ‖p‖ ∧ p.im ≠ 0 := (lt_or_gt_of_ne hn).imp
      (fun h => ⟨h, lt_of_le_of_ne (not_lt.1 fun h' => hpos ⟨h, h'⟩) h1⟩) fun h => ⟨h, h1⟩
    rcases eq_genMinus_or_eq_genPlus x with rfl | rfl <;>
      rcases eq_genMinus_or_eq_genPlus y with rfl | rfl <;>
      exact eq_zero_of_hasClassMultiplicity_of_off hoff h

/-- **The bigon** leads from `-1` to `1`, has Maslov index one and misses the points outside the
unit disc. -/
theorem exists_bigon : ∃ φ : WhitneyClass (torus axisCurve) (torus circleCurve)
      (minusGen : SymmetricProductSpace ℂ 1) plusGen,
    IsMaslovIndex axisCurve circleCurve φ 1 ∧
      IsClassMultiplicity axisCurve circleCurve (2 * Complex.I) φ 0 ∧
      (moduliSpace 𝓘(ℝ, Fin 1 → ℂ) (complexStructurePath (SymmetricProductSpace ℂ 1))
        (torus axisCurve) (torus circleCurve) (minusGen : SymmetricProductSpace ℂ 1) plusGen
        φ).Nonempty := by
  have h := ModuliTransport.intertwines_smul_I Φ
  refine ⟨classes genMinus genPlus bigonClass,
    (ComplexTransport.hasClassMaslovIndex_classEquiv_iff Φ (CoefficientDiffeomorph.plane_apply ω)
      axisCurve circleCurve _ 1).2 ((hasClassMaslovIndex_bigon_iff _ 1).2 rfl),
    (ComplexTransport.hasClassMultiplicity_classEquiv_iff Φ.toHomeomorph
      (CoefficientDiffeomorph.plane_apply ω) axisCurve circleCurve _ _ 0).2
      ((hasClassMultiplicity_bigonClass_iff_of_off (Or.inr ⟨by simp, by simp⟩)).2 rfl),
    ModuliTransport.compEquiv (ModuliTransport.realDiffeomorph Φ) (planeDisk bigonDisk),
    ModuliTransport.isAlmostComplexPath_of_intertwines h isAlmostComplexPath_standardStructure,
    (ComplexTransport.isWhitneyDisk_comp_iff Φ.toHomeomorph (CoefficientDiffeomorph.plane_apply ω)
      _ _ _).2 isWhitneyDisk_planeDisk_bigonDisk, rfl,
    (ModuliTransport.isHolomorphicDisk_comp_iff h).2 isHolomorphicDisk_planeDisk_bigonDisk⟩

/-- **The conjugate bigon** leads from `1` to `-1` and has Maslov index minus one. -/
theorem exists_bigon_conj : ∃ φ : WhitneyClass (torus axisCurve) (torus circleCurve)
      (plusGen : SymmetricProductSpace ℂ 1) minusGen,
    IsMaslovIndex axisCurve circleCurve φ (-1) ∧
      (moduliSpace 𝓘(ℝ, Fin 1 → ℂ) conjStructure (torus axisCurve) (torus circleCurve)
        (plusGen : SymmetricProductSpace ℂ 1) minusGen φ).Nonempty := by
  obtain ⟨-, -, -, u, hJ, hW, -, hu⟩ := exists_bigon
  have hW' := isWhitneyDisk_comp_conjBall hW
  refine ⟨Quot.mk _ ⟨_, hW'⟩, ?_, _, Conjugation.isAlmostComplexPath_neg hJ, hW', rfl,
    isHolomorphicDisk_comp_conjBall hu⟩
  obtain ⟨φ, hφ⟩ := (classes genPlus genMinus).surjective (Quot.mk _ ⟨_, hW'⟩)
  erw [← hφ]
  refine (ComplexTransport.hasClassMaslovIndex_classEquiv_iff Φ
    (CoefficientDiffeomorph.plane_apply ω) axisCurve circleCurve φ (-1)).2 ?_
  induction φ using Quot.ind with
  | mk U => exact ⟨U.1, U.2, rfl, (hasMaslovIndex_iff_neg_one_of_isWhitneyDisk U.2).2 rfl⟩

end StatementNotions.PlaneStrips
