import Canon.Lemmas.DerivedGeometry.ArtinStack.QuasiSmooth
import Canon.Lemmas.DerivedGeometry.SupportConditions.QuasiSmoothPoints
import Canon.Lemmas.MainEquivalence.SingularSupport.Proofs.LocalNilpotence
import Canon.Lemmas.MainEquivalence.SingularSupport.Proofs.PointClasses

/-!
# Eigenvalues of endomorphisms of coherent sheaves as a support condition

An endomorphism of positive degree of a coherent sheaf on a quasi-smooth stack has classes on the
affines smooth over the stack.  If one of them is not nilpotent, the points at which some scalar is
an eigenvalue form a closed part of the singular support that is not empty and does not meet the
zero section.  So if there is no such part, all endomorphisms of positive degree are nilpotent.

## Main results

* `SatakeTheory.MainEquivalence.exists_supportCondition_of_not_nilpotent`: the condition.
* `SatakeTheory.MainEquivalence.exists_shiftedPow_eq_zero_of_zeroSection`: the criterion.
-/

universe u

open CategoryTheory Opposite Simplicial SSet InfinityCat DerivedGeometry DerivedGeometry.Prestack
  DerivedGeometry.DGModule DerivedGeometry.DG LanglandsSpectral

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {Y : Prestack k} {N : SupportCondition Y}

section Values

variable {R : {R : CommDGAlgCat.{u} k // IsSemifree R}} {y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌}

/-- A map of sheaves vanishes at a dg point if it does so among the modules over its algebra. -/
theorem map_underlyingEvaluation_eq_zero (hy : (dgPoints.algebra Y).app _ y = algebraVertex R)
    {A B : StableHomotopy (isStableCategory_qcoh Y)} {f : A ⟶ B} (hf : (stableValue hy).map f = 0) :
    (StableHomotopy.map (isStableCategory_qcoh Y) isStableCategory_underlying_modProj
      (underlyingEvaluation Y y)).map f = 0 := by
  have key : ∀ (v : (DGAlgebra k) _⦋0⦌) (_ : v = algebraVertex R)
      (e : (QCoh Y : SSet.{u + 1}) ⟶ underlying (modProj v)),
      e ≫ (underlying (modProj v)).ι ≫ (DerivedGeometry.Mod v).ι =
          pointValue hy ≫ moduleCategoryIncl R →
        (StableHomotopy.map (isStableCategory_qcoh Y) isStableCategory_underlying_modProj e).map f =
          0 := by
    rintro v rfl e he
    obtain rfl := (cancel_mono (moduleCategoryIncl R)).1 he
    exact hf
  exact key _ hy _ (PerfectStacks.underlyingMap_evaluation_incl hy)

/-- The value of a coherent sheaf at an affine smooth over the prestack is coherent, with the
prescribed support. -/
theorem isCoherent_of_pointValue {x : (QCoh Y : SSet.{u + 1}) _⦋0⦌}
    (hx : x ∈ (supportedCoherent Y N).obj (op ⦋0⦌)) (y : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌)
    (hy : (dgPoints.algebra Y).app _ y.1 =
      algebraVertex (algebraOf ((smoothPoints.algebra Y).app _ y)))
    {M : SemifreeModule (algebraOf ((smoothPoints.algebra Y).app _ y)).1.obj}
    (hM : (pointValue hy).app _ x = moduleObject (algebraOf ((smoothPoints.algebra Y).app _ y)) M) :
    M.toDGModule.IsCoherent ∧ mapSupport M ⊆ N y := by
  have h := (vertex_mem_fullSubcomplex_iff x).1 hx y
  rw [sectionValue_eq_underlyingEvaluation] at h
  rw [← isCoherentWithSupport_moduleObject_iff, ← hM]
  have h' := congrArg (fun f : (QCoh Y : SSet.{u + 1}) ⟶ moduleFamily k => f.app _ x)
    (PerfectStacks.underlyingMap_evaluation_incl hy)
  exact h' ▸ h

end Values

variable [IsAlgClosed k]

/-- **The points of an eigenvalue.**  An endomorphism of positive degree of a coherent sheaf that is
not nilpotent at some affine smooth over the stack gives a closed subset of the singularities that
lies in the support, does not meet the zero section and is not empty. -/
theorem exists_supportCondition_of_not_nilpotent (hY : IsQuasiSmoothStack Y)
    {x : (QCoh Y : SSet.{u + 1}) _⦋0⦌} (hx : x ∈ (supportedCoherent Y N).obj (op ⦋0⦌)) {n : ℕ}
    (hn : n ≠ 0)
    (φ : ShiftedHom (C := StableHomotopy (isStableCategory_qcoh Y)) (hoObj x) (hoObj x) (n : ℤ))
    {y₀ : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌}
    (h : ∀ m, (StableHomotopy.map (isStableCategory_qcoh Y) isStableCategory_underlying_modProj
      (underlyingEvaluation Y y₀.1)).map (shiftedPow φ m) ≠ 0) :
    ∃ Z : SupportCondition Y, (∀ y, IsClosed (Z y)) ∧ (∀ y, Z y ⊆ N y) ∧
      (∀ y, Disjoint (Z y) (zeroSectionCondition Y y)) ∧ (Z y₀).Nonempty := by
  have hy (y : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌) : (dgPoints.algebra Y).app _ y.1 =
      algebraVertex (algebraOf ((smoothPoints.algebra Y).app _ y)) :=
    CoherentNerve.eq_ofNerve_zero _
  choose M c hM hc using fun y => exists_isClassAtPoint φ (hy y)
  have hcoh y := isCoherent_of_pointValue hx y (hy y) (hM y)
  have hft y := finiteType_zeroHomology_smoothPoints hY.2.1 y
  have hd : -(n : ℤ) ≠ 0 := by simpa using hn
  obtain ⟨a, ha, hne⟩ := exists_nonempty_eigenvalueLocus (c := c y₀)
    (algebraOf ((smoothPoints.algebra Y).app _ y₀)).2 (hY.isQuasiSmoothAlgebra y₀) (hcoh y₀).1
    fun h' => by
      obtain ⟨m, hm⟩ := (hc y₀).exists_map_shiftedPow_eq_zero h'
      exact h m (map_underlyingEvaluation_eq_zero (hy y₀) hm)
  have hZ (y) : SupportCondition.ofCharts (fun y => eigenvalueLocus (c y) a) y =
      eigenvalueLocus (c y) a := by
    refine SupportCondition.ofCharts_apply (fun y y' e f hf => ?_) y
    have hs := isFlatMap_and_smooth_of_edge (e.map (smoothPoints Y).ι) (φ := f) hf
      (isSmooth_point_of_smoothPoints e)
    have h₁ := isPullbackLocus_eigenvalueLocus (algebraOf ((smoothPoints.algebra Y).app _ y)).2
      (algebraOf ((smoothPoints.algebra Y).app _ y')).2 (hY.isQuasiSmoothAlgebra y)
      (hY.isQuasiSmoothAlgebra y') hs.1 hs.2 (hcoh y).1 (c y) a
    rw [(hc y).eigenvalueLocus_baseChange (hc y') f (e.map (smoothPoints Y).ι) hf.symm a] at h₁
    exact (isPullbackLocus_iff (algebraOf _).2 (algebraOf _).2 (hY.isQuasiSmoothAlgebra y)
      (hY.isQuasiSmoothAlgebra y') hs.1 hs.2).1 h₁
  refine ⟨.ofCharts fun y => eigenvalueLocus (c y) a, fun y => hZ y ▸ isClosed_eigenvalueLocus
    (algebraOf ((smoothPoints.algebra Y).app _ y)).2 (hY.isQuasiSmoothAlgebra y) (hcoh y).1,
    fun y => hZ y ▸ (eigenvalueLocus_subset_mapSupport (hcoh y).1).trans (hcoh y).2,
    fun y => ?_,
    (hZ y₀).symm ▸ hne⟩
  rw [hZ, zeroSectionCondition_apply Y hft hY.isQuasiSmoothAlgebra]
  exact disjoint_eigenvalueLocus_zeroSectionLocus
    (algebraOf ((smoothPoints.algebra Y).app _ y)).2 (hY.isQuasiSmoothAlgebra y) (hcoh y).1 hd ha

/-- **Endomorphisms of positive degree of coherent sheaves are nilpotent** on a zero locus, if every
closed part of the support that is not empty meets the zero section. -/
theorem exists_shiftedPow_eq_zero_of_zeroSection (hY : IsZeroLocusStack Y)
    (hN : IsConicalSupportCondition Y N)
    (hzero : ∀ Z : SupportCondition Y, (∀ y, IsClosed (Z y)) → (∀ y, Z y ⊆ N y) →
      ∀ y₀, (Z y₀).Nonempty → ∃ y, (Z y ∩ zeroSectionCondition Y y).Nonempty)
    {M : StableHomotopy (isStableCategory_qcoh Y)}
    (hM : M.as.as ∈ (supportedCoherent Y N).obj (op ⦋0⦌)) {m : ℤ} (hm : 0 < m)
    (φ : ShiftedHom M M m) : ∃ n, shiftedPow φ n = 0 := by
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hm.le
  refine exists_shiftedPow_eq_zero_of_smoothPoints hY hN ⟨_, hM, rfl⟩ φ fun y₀ => ?_
  by_contra h
  obtain ⟨Z, hcl, hsub, hdisj, hne⟩ := exists_supportCondition_of_not_nilpotent
    hY.isQuasiSmoothStack hM (Int.natCast_pos.1 hm).ne' φ (not_exists.1 h)
  obtain ⟨y, hy⟩ := hzero Z hcl hsub y₀ hne
  exact hy.ne_empty (hdisj y).inter_eq

end SatakeTheory.MainEquivalence

end
