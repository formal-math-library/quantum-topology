/-
Data on closed pieces.
-/
import Canon.Lemmas.SeibergWitten.ConjugationHomologous
import Canon.Lemmas.SeibergWitten.Cylinder.EndSolutions.Conjugate
import Canon.Lemmas.SeibergWitten.TorsionSide.GeometricSystem.Classes
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.DatumExists.ClosedForm

/-!
# Data on closed pieces

On a closed piece with a positive frame every non-zero class is that of data, up to regularity.
The perturbation of a field is a multiple of one closed two-form on which the class is positive:
the multiple grows with the degree of the field against the class, so that the perturbation lies
in the chamber of the class and takes finitely many values below each degree.  As fields with
conjugate directions have one degree, they have one perturbation.

## Main results

* `SeibergWitten.TorsionSide.TorusManifold.exists_preData_of_numEnds_eq_zero`: the data.
-/

open scoped Manifold ContDiff Quaternion
open Set Quaternion Manifold MeasureTheory Module AlgebraicTopology

noncomputable section

namespace SeibergWitten.TorsionSide.TorusManifold

open Cylinder

variable (P : TorusManifold)

/-- **Data on a closed piece**, all but regularity. -/
theorem exists_preData_of_numEnds_eq_zero [ConnectedSpace P.carrier] (hP : P.numEnds = 0)
    {e : Fin 3 → P.Field} (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (ho : ∀ x, ((he.toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = P.orientation.toFun x)
    {n : ℕ} (b : Basis (Fin n) ℤ P.H) {x : Fin n → ℝ} (hx : x ≠ 0) :
    ∃ d : P.PreData b, d.periods = x := by
  classical
  have := P.compactSpace_of_numEnds_eq_zero hP
  have : LocallyConnectedSpace P.carrier :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 3)) P.carrier
  have hE : ∀ i : Fin P.numEnds, False := fun i => (hP ▸ i : Fin 0).elim0
  choose F hF hw hmon using fun j => P.exists_isWindingHom_monomial (b.coord j).toAddMonoidHom
  obtain ⟨η, κ, hκ, hη⟩ := P.exists_form_pairing_pos he ho hF hw hx
  let D : P.Field → ℝ := fun u =>
    ∑ j, x j * IsTuraevClass.degree P.orientation he (F j) u
  let Q : P.Field → Prop := fun u => ∃ v : P.Field,
    IsEndField he (e 0) v ∧ direction he v = direction he u
  let N : P.Field → ℝ := fun u => 4 * Real.pi / κ * ((⌈D u⌉₊ : ℕ) + 1)
  let form : P.Field → P.TwoForm := fun u => if Q u then η (N u) else η 0
  have hD : ∀ {u v : P.Field}, direction he v = direction he u → D v = D u := fun {u v} h => by
    simp only [D, IsTuraevClass.degree]
    rw [SeibergWitten.halfChernForm_eq_of_direction_eq h]
  have hfield : ∀ u, IsEndField he (e 0) u → form u = η (N u) := fun u hu =>
    if_pos ⟨u, hu, rfl⟩
  -- a conjugate of the direction of a field is that of a field of the same degree
  have hconj : ∀ p q : P.Field × (P.carrier → ℍ[ℝ] × (Fin 3 → ℝ)), IsConjugate he p q →
      Q p.1 → Q q.1 ∧ D p.1 = D q.1 := by
    rintro p q ⟨g, hg, hg1, hgc, -⟩ ⟨v, hv, hvp⟩
    have hdir : ∀ y, direction he q.1 y = conjVec (g y) (direction he v y) := fun y => by
      rw [conjVec, hvp, ← hgc y, imVec_imQ]
    have hsm : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he q.1) := by
      rw [funext hdir]
      refine imVecCLM.contDiff.comp_contMDiff ?_
      exact contMDiff_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ]) (contMDiff_bilin
        (ContinuousLinearMap.mul ℝ ℍ[ℝ]) (contMDiff_star_quaternion hg)
          (imQCLM.contDiff.comp_contMDiff (contMDiff_direction he v hv.contMDiff hv.ne_zero))) hg
    have h1 : ∀ y, ∑ i, direction he q.1 y i ^ 2 = 1 := fun y => by
      have h2 : normSq (imQ (direction he q.1 y)) = normSq (imQ (direction he v y)) := by
        rw [hgc y, hvp, map_mul, map_mul, Quaternion.normSq_star, hg1]
        ring
      have h3 : ∀ a : Fin 3 → ℝ, normSq (imQ a) = ∑ i, a i ^ 2 := fun a => by
        refine (Quaternion.normSq_def' _).trans ?_
        simp [imQ, Fin.sum_univ_three]
      rw [← h3, h2, h3]
      exact sum_direction_sq he v (hv.ne_zero y)
    set w : P.Field := fun y => ∑ i, direction he q.1 y i • e i y with hwdef
    have hwd : direction he w = direction he q.1 := funext fun y => funext fun i => by
      have hc : ∀ i, he.coeff i y (w y) = direction he q.1 y i := fun i =>
        he.coeff_sum_smul (mem_univ y) _ i
      show ((Real.sqrt (∑ k, he.coeff k y (w y) ^ 2))⁻¹ • fun k => he.coeff k y (w y)) i = _
      simp [hc, h1 y]
    have hw0 : ∀ y, w y ≠ 0 := fun y h0 => by
      have hc : ∀ i, direction he q.1 y i = 0 := fun i => by
        have h4 := he.coeff_sum_smul (mem_univ y) (direction he q.1 y) i
        rw [show (∑ k, direction he q.1 y k • e k y) = 0 from h0, map_zero] at h4
        exact h4.symm
      simpa [hc] using h1 y
    have hws : ContMDiff (𝓡 3) (𝓡 3).tangent ∞
        fun y => (⟨y, w y⟩ : TangentBundle (𝓡 3) P.carrier) :=
      ContMDiff.sum_section fun i _ => ((contMDiff_pi_space.1 hsm i).smul_section
        (contMDiff_totalSpace_of_isLocalFrameOn he i))
    refine ⟨⟨w, ⟨hws, hw0, univ, isCompact_univ, fun y hy => absurd (mem_univ y) hy⟩, hwd⟩, ?_⟩
    rw [← hD hvp, ← hD hwd]
    simp only [D, IsTuraevClass.degree]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hhom := homologous_of_conjugation he hv.contMDiff hv.ne_zero hws hw0 hg.continuous hg1
      fun y => by rw [hwd, hvp]; exact hgc y
    rw [integral_wedgeOne_halfChernForm_eq_of_homologous P.orientation he ho (hF j) (hw j).2.1
      hws hw0 hv.contMDiff hv.ne_zero hhom]
  refine ⟨{
    frame := e
    isFrame := he
    orientation_eq := ho
    exhaustion := fun _ => 0
    contMDiff_exhaustion := contMDiff_const
    exhaustion_pos_iff := fun y => ⟨fun h => absurd h (lt_irrefl 0), fun ⟨i, _⟩ => (hE i).elim⟩
    exhaustion_torusEnd := fun i => (hE i).elim
    endField := e 0
    isEndField := ⟨contMDiff_totalSpace_of_isLocalFrameOn he 0,
      fun y => (he.linearIndependent (mem_univ y)).ne_zero 0, univ, isCompact_univ,
      fun y hy => absurd (mem_univ y) hy⟩
    isRotatedFlatRegion := by
      simp only [lt_self_iff_false, ofPred_false]
      exact ⟨isOpen_empty, fun y hy => hy.elim, fun y hy => hy.elim, fun y hy => hy.elim,
        fun y hy => hy.elim, fun y hy => hy.elim⟩
    endCoord := fun i => (hE i).elim
    endCoord_two := fun i => (hE i).elim
    mfderiv_endMap := fun i => (hE i).elim
    dense_periods := fun i => (hE i).elim
    circleMap := F
    contMDiff_circleMap := hF
    isWindingHom_circleMap := hw
    periods := x
    angularForm_eq := fun _ h => absurd h (lt_irrefl 0)
    exists_angularForm_eq := fun i => (hE i).elim
    strength := 1
    strength_pos := one_pos
    form := form
    form_conjugate := fun p q h => ?_
    form_eq := fun h => absurd hP h
    isSmoothForm_form := fun u => ?_
    integral_form := fun u => ?_
    chamber := fun _ u hu => ?_
    finite_form := fun c => ?_
    reference := fun _ => (((2 * Real.sqrt 1 : ℝ) : ℍ[ℝ]), 0)
    contMDiff_reference := contMDiff_const
    reference_spinor := fun _ h => absurd h (lt_irrefl 0)
    reference_equation := fun _ h => absurd h (lt_irrefl 0) }, rfl⟩
  · by_cases hp : Q p.1
    · obtain ⟨hq, hpq⟩ := hconj p q h hp
      simp only [form, if_pos hp, if_pos hq, N, hpq]
    · have hq : ¬ Q q.1 := fun hq => hp (hconj q p h.symm hq).1
      simp only [form, if_neg hp, if_neg hq]
  · simp only [form]
    split_ifs <;> exact (hη _).1
  · simp only [form]
    split_ifs <;> exact (hη _).2.1
  · rw [hfield u hu, (hη _).2.2]
    show 4 * Real.pi * D u < N u * κ
    have hle := Nat.le_ceil (D u)
    calc 4 * Real.pi * D u < 4 * Real.pi * ((⌈D u⌉₊ : ℕ) + 1) :=
          mul_lt_mul_of_pos_left (by linarith) (by positivity)
      _ = N u * κ := by simp only [N]; field_simp
  · refine ((finite_Iic ⌈c⌉₊).image fun m : ℕ => η (4 * Real.pi / κ * ((m : ℝ) + 1))).subset ?_
    rintro _ ⟨u, ⟨hu, huc⟩, rfl⟩
    exact ⟨⌈D u⌉₊, Nat.ceil_le_ceil huc, (hfield u hu).symm⟩

end SeibergWitten.TorsionSide.TorusManifold
