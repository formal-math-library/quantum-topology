/-
The connections on the determinant line of a spin-c structure as an affine space over one-forms.
-/
import Canon.Lemmas.Manifold.DifferentialForm.Linear
import Canon.Lemmas.Manifold.HermitianLineConnection.Curvature
import Canon.Lemmas.Manifold.HodgeDecomposition.Frames
import Canon.Lemmas.Manifold.SpincFour.SmoothConnection
import Canon.SeibergWitten.Four.Equations

/-!
# Moving a connection by a one-form

Adding a smooth real one-form `a` to the connection forms of `A` gives a connection `A + a`, and
every connection is of this form.  Its spin connection is that of `A` plus `(i/2) a` on both
halves, so its Dirac operator is `D ψ + (i/2) γ(a) ψ`, and its curvature is `F + da`.

## Main definitions

* `Manifold.SpincStructureFour.DeterminantConnection.addForm A a ha`: the connection `A + a`.
* `Manifold.SpincStructureFour.oneFormAction S i x a`: Clifford multiplication by a covector.

## Main results

* `DeterminantConnection.exists_eq_addForm`: the connections form an affine space.
* `DeterminantConnection.isDiracOperator_addForm_iff`: the Dirac operator of `A + a`.
* `DeterminantConnection.curvature_addForm`: its curvature.
-/

open Bundle Matrix Module Set Filter
open scoped Manifold ContDiff Matrix Topology

noncomputable section

namespace Manifold.SpincStructureFour

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M]
  {g : ContMDiffRiemannianMetric (𝓡 4) ∞ (EuclideanSpace ℝ (Fin 4))
    (fun x : M => TangentSpace (𝓡 4) x)}
  {o : Orientation (𝓡 4) M}

/-- Clifford multiplication by the vector metrically dual to the covector `a`, in the frame `i`. -/
def oneFormAction (S : SpincStructureFour g o) (i : S.Index) (x : M)
    (a : TangentSpace (𝓡 4) x [⋀^Fin 1]→L[ℝ] ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ∑ k, a ![positiveFrameMap g o x x (FormCoeff.stdBasis 4 k)] •
    S.clifford i x (positiveFrameMap g o x x (FormCoeff.stdBasis 4 k))

variable {S : SpincStructureFour g o}

/-- Clifford multiplication by a covector in any orthonormal basis. -/
theorem oneFormAction_eq_sum {i : S.Index} {x : M} (a : TangentSpace (𝓡 4) x [⋀^Fin 1]→L[ℝ] ℝ)
    {b : Basis (Fin 4) ℝ (TangentSpace (𝓡 4) x)}
    (hb : ∀ k l, g.inner x (b k) (b l) = if k = l then 1 else 0) :
    S.oneFormAction i x a = ∑ k, a ![b k] • S.clifford i x (b k) := by
  obtain ⟨B, hLB, hon, -⟩ :=
    isPosOrthoFrame_positiveFrameMap (g := g) (o := o) (mem_extChartAt_source (I := 𝓡 4) x)
  let _ : RiemannianBundle (fun x : M => TangentSpace (𝓡 4) x) := ⟨g.toRiemannianMetric⟩
  have : FiniteDimensional ℝ (TangentSpace (𝓡 4) x) :=
    inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin 4)))
  let f := (ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace (𝓡 4) x) ℝ (0 : Fin 1)).symm a
  have hf : ∀ v, a ![v] = f v := fun v => by
    exact congrArg a (funext fun t => by fin_cases t; rfl)
  let Q : TangentSpace (𝓡 4) x →ₗ[ℝ] TangentSpace (𝓡 4) x →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℂ :=
    LinearMap.mk₂ ℝ (fun u w => f u • S.clifford i x w)
      (fun u u' w => by simp [add_smul]) (fun c u w => by simp [mul_smul])
      (fun u w w' => by simp only [map_add, smul_add])
      (fun c u w => by rw [map_smul, smul_comm])
  simp only [oneFormAction, hLB, hf]
  simpa [Q] using InnerProductSpace.sum_apply₂_orthonormalBasis_eq Q
    (B.toOrthonormalBasis (orthonormal_iff_ite.2 hon))
    (b.toOrthonormalBasis (orthonormal_iff_ite.2 hb))

/-- Clifford multiplication by covectors is linear. -/
theorem oneFormAction_add (i : S.Index) (x : M) (a a' : TangentSpace (𝓡 4) x [⋀^Fin 1]→L[ℝ] ℝ) :
    S.oneFormAction i x (a + a') = S.oneFormAction i x a + S.oneFormAction i x a' := by
  simp [oneFormAction, add_smul, Finset.sum_add_distrib]

/-- Clifford multiplication by covectors commutes with real scalars. -/
theorem oneFormAction_smul (i : S.Index) (x : M) (r : ℝ)
    (a : TangentSpace (𝓡 4) x [⋀^Fin 1]→L[ℝ] ℝ) :
    S.oneFormAction i x (r • a) = r • S.oneFormAction i x a := by
  simp [oneFormAction, mul_smul, Finset.smul_sum]

/-- Clifford multiplication by a covector is independent of the frame. -/
theorem oneFormAction_coordChange {i j : S.Index} {x : M} (hi : x ∈ S.baseSet i)
    (hj : x ∈ S.baseSet j) (a : TangentSpace (𝓡 4) x [⋀^Fin 1]→L[ℝ] ℝ) :
    S.oneFormAction i x a * S.coordPlus i j x = S.coordMinus i j x * S.oneFormAction j x a := by
  simp [oneFormAction, Finset.sum_mul, Finset.mul_sum, S.clifford_coordChange i j x ⟨hi, hj⟩]

/-- The transition matrix of `S⁺` from the frame chosen at a point to itself is the identity. -/
theorem coordPlus_indexAt_self (S : SpincStructureFour g o) (x : M) :
    S.coordPlus (S.indexAt x) (S.indexAt x) x = 1 := by
  have hx := S.mem_baseSet_at x
  have hu := Unitary.star_mul_self_of_mem (S.coordPlus_mem_unitaryGroup _ _ x ⟨hx, hx⟩)
  have h := congrArg (star (S.coordPlus (S.indexAt x) (S.indexAt x) x) * ·)
    (S.coordPlus_mul (S.indexAt x) (S.indexAt x) (S.indexAt x) x ⟨⟨hx, hx⟩, hx⟩)
  simpa only [← Matrix.mul_assoc, hu, Matrix.one_mul] using h

/-- The transition matrix of `S⁻` from the frame chosen at a point to itself is the identity. -/
theorem coordMinus_indexAt_self (S : SpincStructureFour g o) (x : M) :
    S.coordMinus (S.indexAt x) (S.indexAt x) x = 1 := by
  have hx := S.mem_baseSet_at x
  have hu := Unitary.star_mul_self_of_mem (S.coordMinus_mem_unitaryGroup _ _ x ⟨hx, hx⟩)
  have h := congrArg (star (S.coordMinus (S.indexAt x) (S.indexAt x) x) * ·)
    (S.coordMinus_mul (S.indexAt x) (S.indexAt x) (S.indexAt x) x ⟨⟨hx, hx⟩, hx⟩)
  simpa only [← Matrix.mul_assoc, hu, Matrix.one_mul] using h

namespace DeterminantConnection

variable (A : DeterminantConnection S)

/-- The connection with the forms moved by a smooth global one-form. -/
def addForm (a : (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 1]→L[ℝ] ℝ) (ha : IsSmoothForm (𝓡 4) a) :
    DeterminantConnection S where
  form i x := A.form i x + a x
  contDiffOn_form i x₀ := by
    have h := (A.contDiffOn_form i x₀).add ((ha x₀).mono inter_subset_left)
    refine h.congr fun z _ => ?_
    exact congrFun (formInChart_add x₀ (A.form i) a) z
  mfderiv_det_coordPlus i j x hx v := by
    rw [A.mfderiv_det_coordPlus i j x hx v]
    simp only [ContinuousAlternatingMap.add_apply]
    congr 3
    ring

variable {a : (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 1]→L[ℝ] ℝ} {ha : IsSmoothForm (𝓡 4) a}

/-- The forms of the moved connection. -/
@[simp]
theorem addForm_form (i : S.Index) (x : M) : (A.addForm a ha).form i x = A.form i x + a x :=
  rfl

/-- **The connections form an affine space over the smooth one-forms.** -/
theorem exists_eq_addForm (A' : DeterminantConnection S) :
    ∃ (a : (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 1]→L[ℝ] ℝ) (ha : IsSmoothForm (𝓡 4) a),
      ∀ i, ∀ x ∈ S.baseSet i, A'.form i x = (A.addForm a ha).form i x := by
  set a : (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 1]→L[ℝ] ℝ :=
    fun x => A'.form (S.indexAt x) x - A.form (S.indexAt x) x
  have key : ∀ i, ∀ x ∈ S.baseSet i, a x = A'.form i x - A.form i x := by
    intro i x hx
    have hm : x ∈ S.baseSet (S.indexAt x) ∩ S.baseSet i := ⟨S.mem_baseSet_at x, hx⟩
    refine ContinuousAlternatingMap.ext_fin_one fun v => ?_
    have hne : (S.coordPlus (S.indexAt x) i x).det ≠ 0 := fun h0 => by
      have h1 := CStarRing.norm_of_mem_unitary
        (det_of_mem_unitary (S.coordPlus_mem_unitaryGroup (S.indexAt x) i x hm))
      rw [h0, norm_zero] at h1
      exact zero_ne_one h1
    have h := (A.mfderiv_det_coordPlus _ i x hm v).symm.trans
      (A'.mfderiv_det_coordPlus _ i x hm v)
    have h' := Complex.ofReal_inj.1 (mul_left_cancel₀ Complex.I_ne_zero (mul_right_cancel₀ hne h))
    simp only [a, ContinuousAlternatingMap.sub_apply]
    linarith
  have ha : IsSmoothForm (𝓡 4) a := by
    refine isSmoothForm_of_forall_contDiffWithinAt fun x => ?_
    have hx := S.mem_baseSet_at x
    have h1 := (A'.lineConnection.contDiffWithinAt_form hx).sub
      (A.lineConnection.contDiffWithinAt_form hx)
    have heq : formInChartB (𝓡 4) x a =ᶠ[𝓝[range (𝓡 4)] (extChartAt (𝓡 4) x x)]
        formInChartB (𝓡 4) x (A'.form (S.indexAt x) - A.form (S.indexAt x)) := by
      refine formInChart_eventuallyEq_of_eventuallyEq x (mem_extChartAt_target x) ?_
      rw [extChartAt_to_inv]
      filter_upwards [(S.isOpen_baseSet _).mem_nhds hx] with y hy using key _ y hy
    refine ContDiffWithinAt.congr_of_eventuallyEq ?_ heq
      (heq.self_of_nhdsWithin (mem_range_self _))
    rw [formInChart_sub]
    exact h1
  exact ⟨a, ha, fun i x hx => by rw [addForm_form, key i x hx, add_sub_cancel]⟩

variable {A}

/-- Half of `i a` added to a spin connection of `A` gives one of `A + a`. -/
theorem IsSpinConnectionAt.addForm {i : S.Index} {x : M}
    {ωp ωm : TangentSpace (𝓡 4) x →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℂ}
    (h : A.IsSpinConnectionAt i x ωp ωm) :
    ∃ η : TangentSpace (𝓡 4) x →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℂ,
      (∀ v, η v = (Complex.I / 2 * (a x ![v] : ℂ)) • 1) ∧
      (A.addForm a ha).IsSpinConnectionAt i x (ωp + η) (ωm + η) := by
  let f := (ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace (𝓡 4) x) ℝ (0 : Fin 1)).symm
    (a x)
  let η : TangentSpace (𝓡 4) x →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℂ :=
    LinearMap.smulRight (f : TangentSpace (𝓡 4) x →ₗ[ℝ] ℝ) ((Complex.I / 2) • 1)
  have hη : ∀ v, η v = (Complex.I / 2 * (a x ![v] : ℂ)) • 1 := fun v => by
    have hf : f v = a x ![v] := congrArg (a x) (funext fun t => by fin_cases t; rfl)
    show f v • (Complex.I / 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ) = _
    rw [hf, ← Complex.coe_smul, smul_smul, mul_comm]
  refine ⟨η, hη, fun v => ⟨?_, ?_, ?_⟩, fun Y hY v p q => ?_⟩
  · rw [LinearMap.add_apply, conjTranspose_add, (h.1 v).1, hη, conjTranspose_smul, neg_add]
    simp [neg_div]
  · rw [LinearMap.add_apply, conjTranspose_add, (h.1 v).2.1, hη, conjTranspose_smul, neg_add]
    simp [neg_div]
  · rw [LinearMap.add_apply, trace_add, (h.1 v).2.2, hη, trace_smul, trace_one, addForm_form,
      ContinuousAlternatingMap.add_apply]
    simp
    ring
  · rw [show (ωm + η) v * S.clifford i x (Y x) - S.clifford i x (Y x) * (ωp + η) v =
      ωm v * S.clifford i x (Y x) - S.clifford i x (Y x) * ωp v by
        rw [LinearMap.add_apply, LinearMap.add_apply, hη, Matrix.add_mul, Matrix.mul_add,
          Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
          add_sub_add_right_eq_sub]]
    exact h.2 Y hY v p q

variable (A)

/-- **The Dirac operator of `A + a`.** -/
theorem isDiracOperator_addForm_iff {D D' : S.plusSections →ₗ[ℂ] S.minusSections}
    (hD : A.IsDiracOperator D) :
    (A.addForm a ha).IsDiracOperator D' ↔ ∀ (ψ : S.plusSections) (x : M),
      (D' ψ).1 x = (D ψ).1 x +
        (Complex.I / 2) • (S.oneFormAction (S.indexAt x) x (a x) *ᵥ ψ.1 x) := by
  have key : ∀ (ψ : S.plusSections) (i : S.Index) (x : M), x ∈ S.baseSet i →
      ∀ ωp ωm, (A.addForm a ha).IsSpinConnectionAt i x ωp ωm →
        ∀ b : Basis (Fin 4) ℝ (TangentSpace (𝓡 4) x),
          (∀ k l, g.inner x (b k) (b l) = if k = l then 1 else 0) →
            ∑ k, S.clifford i x (b k) *ᵥ
              ((show Fin 2 → ℂ from mfderiv (𝓡 4) 𝓘(ℝ, Fin 2 → ℂ) (S.plusCoord i ψ.1) x (b k)) +
                ωp (b k) *ᵥ S.plusCoord i ψ.1 x) =
              S.minusCoord i (D ψ).1 x +
                (Complex.I / 2) • (S.oneFormAction i x (a x) *ᵥ S.plusCoord i ψ.1 x) := by
    intro ψ i x hx ωp ωm h b hb
    obtain ⟨η, hη, h'⟩ := (A.isSpinConnectionAt_spin hx).addForm (a := a) (ha := ha)
    rw [(h.eq_spin hx).1, ← (h'.eq_spin hx).1,
      hD ψ i x hx _ _ (A.isSpinConnectionAt_spin hx) b hb, S.oneFormAction_eq_sum (a x) hb,
      sum_mulVec, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [LinearMap.add_apply, hη, Matrix.add_mulVec, ← add_assoc, mulVec_add, smul_mulVec,
      one_mulVec, mulVec_smul, smul_mulVec, ← Complex.coe_smul, smul_smul]
  have trans' : ∀ (ψ : S.plusSections) (i : S.Index) (x : M), x ∈ S.baseSet i →
      S.coordMinus i (S.indexAt x) x *ᵥ
          (S.oneFormAction (S.indexAt x) x (a x) *ᵥ ψ.1 x) =
        S.oneFormAction i x (a x) *ᵥ S.plusCoord i ψ.1 x := fun ψ i x hx => by
    rw [plusCoord, mulVec_mulVec, mulVec_mulVec,
      S.oneFormAction_coordChange hx (S.mem_baseSet_at x)]
  constructor
  · intro hD' ψ x
    have hx := S.mem_baseSet_at x
    obtain ⟨b, -, hb, -⟩ :=
      isPosOrthoFrame_positiveFrameMap (g := g) (o := o) (mem_extChartAt_source (I := 𝓡 4) x)
    have hs := (A.addForm a ha).isSpinConnectionAt_spin hx
    have h := (hD' ψ (S.indexAt x) x hx _ _ hs b hb).trans (key ψ _ x hx _ _ hs b hb)
    simpa only [minusCoord, plusCoord, coordPlus_indexAt_self, coordMinus_indexAt_self,
      one_mulVec] using h
  · intro hf ψ i x hx ωp ωm h b hb
    rw [key ψ i x hx ωp ωm h b hb, minusCoord, minusCoord, hf ψ x, mulVec_add, mulVec_smul,
      trans' ψ i x hx]

/-- **The curvature of `A + a`.** -/
theorem curvature_addForm (x : M) :
    (A.addForm a ha).curvature x = A.curvature x + extDeriv (𝓡 4) a x :=
  extDeriv_add_apply
    ((A.lineConnection.contDiffWithinAt_form (S.mem_baseSet_at x)).differentiableWithinAt
      (by simp))
    (ha.differentiableWithinAt x)

end DeterminantConnection

end Manifold.SpincStructureFour

end
