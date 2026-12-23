import Canon.Lemmas.Skein.Fibred.Implant
import Canon.Topology.Knot.ColoredJones.KauffmanBracket

/-!
# The coordinate balls of the two skein modules

The relations of `Skein.skeinSubmodule` are taken in the image of the cube `[-3, 3]³` under an
orientation-preserving local diffeomorphism of `ℝ³`, those of `Kauffman.skeinRelations` in the
image of the cube `[-1, 1]³` under a chart of `SkeinCube.orientedCharts`.  A map of the first kind,
after a linear isomorphism of positive determinant, is one of the second kind.

## Main statements

* `SharedLemmasB.comp_mem_orientedCharts`: an injective orientation-preserving map of `ℝ³` gives
  oriented charts of the cube.
* `SharedLemmasB.exists_chart_of_isTrivialUnion`: the union of a framed link and a trivial framed
  knot is such a union in a chart of the cube.
-/

open Set Topology
open scoped Manifold ContDiff

noncomputable section

namespace SharedLemmasB

/-- Renumbering the three vectors of a positive basis by equalities of dimensions changes
nothing. -/
theorem reindex_map_reindex {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W]
    [Module ℝ W] (x : Orientation ℝ V (Fin 3)) (A : V ≃ₗ[ℝ] W) {m k : ℕ} (h1 : 3 = m)
    (h2 : m = k) (h3 : k = 3) :
    Orientation.reindex ℝ W (finCongr h3) (Orientation.reindex ℝ W (finCongr h2)
      (Orientation.map (Fin m) A (Orientation.reindex ℝ V (finCongr h1) x))) =
      Orientation.map (Fin 3) A x := by
  subst h1
  subst h2
  simp only [finCongr_refl, Orientation.reindex_refl, Equiv.refl_apply]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold J ∞ M]

omit [FiniteDimensional ℝ E] in
/-- An orientation-preserving map of `ℝ³` into a three-manifold, read in the preferred chart at a
point of its range. -/
theorem exists_hasFDerivAt_of_preservesAt [Fact (Module.finrank ℝ E = 3)]
    {o : Manifold.Orientation J M}
    {φ : EuclideanSpace ℝ (Fin 3) → M} (hφ : ContMDiff (𝓡 3) J ∞ φ)
    {q : EuclideanSpace ℝ (Fin 3)}
    (h : (Manifold.Orientation.euclidean 3).PreservesAt o φ q) :
    ∃ A : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] E,
      HasFDerivAt (fun y => extChartAt J (φ q) (φ y))
        (A : EuclideanSpace ℝ (Fin 3) →L[ℝ] E) q ∧
      Orientation.map (Fin 3) A.toLinearEquiv
          (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation =
        Orientation.reindex ℝ E (finCongr (Fact.out : Module.finrank ℝ E = 3))
          (o.toFun (φ q)) := by
  obtain ⟨A, hA, hAo⟩ : ∃ A : EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] E,
      (∀ v, A v = mfderiv (𝓡 3) J φ q v) ∧
      Orientation.reindex ℝ E (finCongr A.finrank_eq)
        (Orientation.map (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)))) A
          (Orientation.reindex ℝ (EuclideanSpace ℝ (Fin 3))
            (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm)
            (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation)) = o.toFun (φ q) := h
  have hmd : MDifferentiableAt (𝓡 3) J φ q := hφ.mdifferentiableAt (by simp)
  have h1 : HasFDerivAt (fun y => extChartAt J (φ q) (φ y)) (mfderiv (𝓡 3) J φ q) q := by
    have h : HasFDerivWithinAt (fun y => extChartAt J (φ q) (φ y)) (mfderiv (𝓡 3) J φ q)
        (range (𝓡 3)) q := hmd.hasMFDerivAt.2
    exact h.hasFDerivAt (by simp)
  refine ⟨A.toContinuousLinearEquiv, ?_, ?_⟩
  · have e : (A.toContinuousLinearEquiv : EuclideanSpace ℝ (Fin 3) →L[ℝ] E) =
        mfderiv (𝓡 3) J φ q := ContinuousLinearMap.ext hA
    rw [e]
    exact h1
  · have e : A.toContinuousLinearEquiv.toLinearEquiv = A := by ext; rfl
    rw [e, ← hAo]
    exact (reindex_map_reindex _ A _ _ _).symm

/-- The standard basis of `ℝ × ℝ × ℝ`, whose orientation is that of the model ball. -/
theorem exists_basis_standardBall : ∃ b : Module.Basis (Fin 3) ℝ (ℝ × ℝ × ℝ),
    Canon.Skein.StandardBall.orientation = b.orientation ∧ b 0 = (1, 0, 0) ∧ b 1 = (0, 1, 0) ∧
      b 2 = (0, 0, 1) := by
  refine ⟨_, rfl, ?_, ?_, ?_⟩ <;> simp [Module.Basis.coe_ofEquivFun] <;> exact ⟨rfl, rfl⟩

/-- A linear isomorphism of `ℝ × ℝ × ℝ` with Euclidean space preserves the orientation when its
matrix has positive determinant. -/
theorem map_orientation_eq_of_det_pos (B : (ℝ × ℝ × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 3))
    (h : 0 < Matrix.det (Matrix.of ![⇑(B (1, 0, 0)), ⇑(B (0, 1, 0)), ⇑(B (0, 0, 1))])) :
    Orientation.map (Fin 3) B.toLinearEquiv Canon.Skein.StandardBall.orientation =
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation := by
  obtain ⟨b, hb, h0, h1, h2⟩ := exists_basis_standardBall
  rw [hb, ← Module.Basis.orientation_map, eq_comm, Module.Basis.orientation_eq_iff_det_pos,
    Module.Basis.det_apply]
  have e : (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.toMatrix (b.map B.toLinearEquiv) =
      (Matrix.of ![⇑(B (1, 0, 0)), ⇑(B (0, 1, 0)), ⇑(B (0, 0, 1))]).transpose := by
    ext i j
    rw [Module.Basis.toMatrix_apply, Module.Basis.map_apply]
    fin_cases j <;> simp [h0, h1, h2]
  rw [e, Matrix.det_transpose]
  exact h

/-- **Charts of the cube.**  An injective orientation-preserving map of `ℝ³` into an oriented
three-manifold, after a linear isomorphism of positive determinant, is an oriented chart of the
cube. -/
theorem comp_mem_orientedCharts [SecondCountableTopology M] [T2Space M]
    [Fact (Module.finrank ℝ E = 3)] {o : Manifold.Orientation J M} {o' : ManifoldOrientation J M}
    (ho : ∀ x, o'.toFun x = o.toFun x) {φ : EuclideanSpace ℝ (Fin 3) → M}
    (hφ : ContMDiff (𝓡 3) J ∞ φ) (hpres : (Manifold.Orientation.euclidean 3).Preserves o φ)
    (hinj : Function.Injective φ) (B : (ℝ × ℝ × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 3))
    (hB : 0 < Matrix.det (Matrix.of ![⇑(B (1, 0, 0)), ⇑(B (0, 1, 0)), ⇑(B (0, 0, 1))]))
    {β : C(SkeinCube, M)} (hβ : ∀ p, β p = φ (B p.1)) : β ∈ SkeinCube.orientedCharts o' := by
  refine ⟨‹T2Space M›, univ, fun p => φ (B p), isOpen_univ, fun _ => mem_univ _, ?_, ?_,
    fun p _ => ?_, fun q => hβ _⟩
  · exact (hφ.comp B.contDiff.contMDiff).contMDiffOn
  · exact (hinj.comp B.injective).injOn
  · obtain ⟨A, hA, hAo⟩ := exists_hasFDerivAt_of_preservesAt hφ (hpres (B p))
    refine ⟨B.trans A, ?_, ?_⟩
    · have h := (hA.comp p B.hasFDerivAt).fderiv
      exact h.symm
    · rw [ho, ← hAo, ← map_orientation_eq_of_det_pos B hB]
      rfl

/-- A dilation of `ℝ³` preserves the orientation. -/
theorem preserves_smul_euclidean {c : ℝ} (hc : 0 < c) :
    (Manifold.Orientation.euclidean 3).Preserves (Manifold.Orientation.euclidean 3)
      fun x : EuclideanSpace ℝ (Fin 3) => c • x := by
  intro x
  rw [Manifold.Orientation.euclidean_preservesAt_iff_det_pos]
  have hd : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 3) => c • y) x =
      c • ContinuousLinearMap.id ℝ _ := ((hasFDerivAt_id x).const_smul c).fderiv
  have e : (fun j => fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 3) => c • y) x
      (EuclideanSpace.single j (1 : ℝ))) =
      fun j => c • (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis j := by
    funext j
    rw [hd]
    simp
  rw [e, AlternatingMap.map_smul_univ, Module.Basis.det_self]
  simp only [Finset.prod_const, smul_eq_mul, mul_one]
  positivity

/-- The dilated coordinates of `ℝ × ℝ × ℝ`, as a linear isomorphism with Euclidean space. -/
def dilatedCoordinates (c : ℝ) (hc : c ≠ 0) : (ℝ × ℝ × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p => !₂[c * p.1, c * p.2.1, c * p.2.2]
      map_add' := fun p q => by
        ext k
        fin_cases k <;> simp [mul_add]
      map_smul' := fun a p => by
        ext k
        fin_cases k <;> simp [mul_left_comm]
      invFun := fun q => (c⁻¹ * q 0, c⁻¹ * q 1, c⁻¹ * q 2)
      left_inv := fun p => by simp [hc]
      right_inv := fun q => by
        ext k
        fin_cases k <;> simp [hc] }

/-- The dilated coordinates of a point. -/
theorem dilatedCoordinates_apply (c : ℝ) (hc : c ≠ 0) (p : ℝ × ℝ × ℝ) :
    dilatedCoordinates c hc p = !₂[c * p.1, c * p.2.1, c * p.2.2] := rfl

/-- **The trivial annulus.**  If a smooth framed link is the union of another one and a trivial
framed knot, then it is so in an oriented chart of the cube. -/
theorem exists_chart_of_isTrivialUnion [SecondCountableTopology M]
    [Fact (Module.finrank ℝ E = 3)] {o : Manifold.Orientation J M} {o' : ManifoldOrientation J M}
    (ho : ∀ x, o'.toFun x = o.toFun x) {L L' : Skein.FramedLink J M}
    (h : Skein.IsTrivialUnion o L L') :
    ∃ β ∈ SkeinCube.orientedCharts o', Disjoint (range β) (L : Set M) ∧
      (L' : Set M) = (L : Set M) ∪ β '' Kauffman.unknotRibbon := by
  have := L.t2Space
  obtain ⟨φ₀, hφ₀, hdisj, hL'⟩ := h
  obtain ⟨φ, hφ, hinj, hφφ₀⟩ := hφ₀.exists_injective
  -- the ball, squeezed into the image of the standard ball
  obtain ⟨K, hK⟩ : ∃ K : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
      ∀ x, K x = (2 / 3 : ℝ) • Skein.ballCompress 1 x := ⟨_, fun _ => rfl⟩
  have hKs : ContDiff ℝ ∞ K := by
    rw [show K = fun x => (2 / 3 : ℝ) • Skein.ballCompress 1 x from funext hK]
    exact (Skein.contDiff_ballCompress 1).const_smul (2 / 3 : ℝ)
  have hKinj : Function.Injective K := fun x y hxy => by
    rw [hK, hK] at hxy
    exact Skein.injective_ballCompress one_pos (smul_right_injective _ (by norm_num) hxy)
  have hKball : ∀ x, K x ∈ Skein.standardBall := fun x k => by
    rw [hK, PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2 / 3)]
    linarith [Skein.abs_ballCompress_lt one_pos x k]
  have hKid : ∀ x ∈ Skein.standardBall, K x = (2 / 3 : ℝ) • x := fun x hx => by
    rw [hK, Skein.ballCompress_of_mem_standardBall one_pos hx]
  have hKpres : (Manifold.Orientation.euclidean 3).Preserves (Manifold.Orientation.euclidean 3)
      K := fun x => by
    rw [show K = (fun y => (2 / 3 : ℝ) • y) ∘ Skein.ballCompress 1 from funext hK]
    exact Manifold.Orientation.PreservesAt.comp
      (preserves_smul_euclidean (c := 2 / 3) (by norm_num) _)
      (Skein.preserves_ballCompress one_pos x)
      ((contDiff_const_smul (n := ∞) (2 / 3 : ℝ)).contMDiff.mdifferentiableAt (by simp))
      ((Skein.contDiff_ballCompress 1).contMDiff.mdifferentiableAt (by simp))
  have hψ : ContMDiff (𝓡 3) J ∞ fun x => φ (K x) := hφ.1.comp hKs.contMDiff
  have hψpres : (Manifold.Orientation.euclidean 3).Preserves o fun x => φ (K x) := fun x =>
    Manifold.Orientation.PreservesAt.comp (hφ.2.1 _) (hKpres x) (hφ.1.mdifferentiableAt (by simp))
      (hKs.contMDiff.mdifferentiableAt (by simp))
  let B := dilatedCoordinates 6 (by norm_num)
  let β : C(SkeinCube, M) := ⟨fun p => φ (K (B p.1)), hψ.continuous.comp
    (B.continuous.comp continuous_subtype_val)⟩
  refine ⟨β, comp_mem_orientedCharts ho hψ hψpres (hinj.comp hKinj) B ?_ fun _ => rfl, ?_, ?_⟩
  · rw [Matrix.det_fin_three]
    simp [B, dilatedCoordinates_apply]
  · refine hdisj.mono_left ?_
    rintro _ ⟨p, rfl⟩
    exact ⟨K (B p.1), hKball _, (hφφ₀ _ (hKball _)).symm⟩
  · rw [hL']
    congr 1
    have hβ : ∀ (p : SkeinCube) (q : EuclideanSpace ℝ (Fin 3)), B p.1 ∈ Skein.standardBall →
        q ∈ Skein.standardBall → (2 / 3 : ℝ) • B p.1 = q → β p = φ₀ q := fun p q hp hq h => by
      rw [← hφφ₀ q hq, ← h, ← hKid _ hp]
      rfl
    have hsq : ∀ {a b c : ℝ}, 0 ≤ c → a * a + b * b ≤ c * c → |a| ≤ c ∧ |b| ≤ c :=
      fun {a b c} hc h => ⟨abs_le_of_sq_le_sq (by nlinarith [mul_self_nonneg b]) hc,
        abs_le_of_sq_le_sq (by nlinarith [mul_self_nonneg a]) hc⟩
    ext x
    constructor
    · rintro ⟨q, ⟨h2, h1, h4⟩, rfl⟩
      obtain ⟨ha, hb⟩ := hsq (a := q 0) (b := q 1) (c := 2) (by norm_num) (by linarith)
      obtain ⟨ha1, ha2⟩ := abs_le.1 ha
      obtain ⟨hb1, hb2⟩ := abs_le.1 hb
      refine ⟨⟨(q 0 / 4, q 1 / 4, 0), ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩⟩, ⟨rfl, ?_, ?_⟩, hβ _ _ ?_ ?_ ?_⟩
      · show (-1 : ℝ) ≤ q 0 / 4
        linarith
      · show (-1 : ℝ) ≤ q 1 / 4
        linarith
      · show (-1 : ℝ) ≤ 0
        norm_num
      · show q 0 / 4 ≤ (1 : ℝ)
        linarith
      · show q 1 / 4 ≤ (1 : ℝ)
        linarith
      · show (0 : ℝ) ≤ 1
        norm_num
      · show 1 / 16 ≤ (q 0 / 4) ^ 2 + (q 1 / 4) ^ 2
        nlinarith
      · show (q 0 / 4) ^ 2 + (q 1 / 4) ^ 2 ≤ 1 / 4
        nlinarith
      · intro k
        rw [dilatedCoordinates_apply]
        fin_cases k
        · show |6 * (q 0 / 4)| ≤ 3
          exact abs_le.2 ⟨by linarith, by linarith⟩
        · show |6 * (q 1 / 4)| ≤ 3
          exact abs_le.2 ⟨by linarith, by linarith⟩
        · show |6 * (0 : ℝ)| ≤ 3
          norm_num
      · intro k
        fin_cases k
        · exact ha.trans (by norm_num)
        · exact hb.trans (by norm_num)
        · show |q 2| ≤ 3
          rw [h2]
          norm_num
      · rw [dilatedCoordinates_apply]
        ext k
        fin_cases k
        · show 2 / 3 * (6 * (q 0 / 4)) = q 0
          ring
        · show 2 / 3 * (6 * (q 1 / 4)) = q 1
          ring
        · show 2 / 3 * (6 * (0 : ℝ)) = q 2
          rw [h2]
          ring
    · rintro ⟨⟨⟨x, y, z⟩, hp⟩, ⟨h2, h1, h4⟩, rfl⟩
      have h2' : z = 0 := h2
      have h1' : 1 / 16 ≤ x ^ 2 + y ^ 2 := h1
      have h4' : x ^ 2 + y ^ 2 ≤ 1 / 4 := h4
      obtain ⟨ha, hb⟩ := hsq (a := x) (b := y) (c := 1 / 2) (by norm_num) (by nlinarith)
      obtain ⟨ha1, ha2⟩ := abs_le.1 ha
      obtain ⟨hb1, hb2⟩ := abs_le.1 hb
      refine ⟨!₂[4 * x, 4 * y, 0], ⟨rfl, ?_, ?_⟩, (hβ _ _ ?_ ?_ ?_).symm⟩
      · show 1 ≤ 4 * x * (4 * x) + 4 * y * (4 * y)
        nlinarith
      · show 4 * x * (4 * x) + 4 * y * (4 * y) ≤ 4
        nlinarith
      · intro k
        rw [dilatedCoordinates_apply]
        fin_cases k
        · show |6 * x| ≤ 3
          exact abs_le.2 ⟨by linarith, by linarith⟩
        · show |6 * y| ≤ 3
          exact abs_le.2 ⟨by linarith, by linarith⟩
        · show |6 * z| ≤ 3
          rw [h2']
          norm_num
      · intro k
        fin_cases k
        · show |4 * x| ≤ 3
          exact abs_le.2 ⟨by linarith, by linarith⟩
        · show |4 * y| ≤ 3
          exact abs_le.2 ⟨by linarith, by linarith⟩
        · show |(0 : ℝ)| ≤ 3
          norm_num
      · rw [dilatedCoordinates_apply]
        ext k
        fin_cases k
        · show 2 / 3 * (6 * x) = 4 * x
          ring
        · show 2 / 3 * (6 * y) = 4 * y
          ring
        · show 2 / 3 * (6 * z) = 0
          rw [h2']
          ring

end SharedLemmasB
