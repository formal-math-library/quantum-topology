/-
The rotation of a configuration of class `L²_1` under a rotation of the frame.
-/
import Canon.Lemmas.SeibergWitten.ChernSimonsDirac
import Canon.Lemmas.SeibergWitten.FrameRotation.SpinConnection
import Canon.SeibergWitten.Monopole
import Mathlib.LinearAlgebra.Matrix.DotProduct

/-!
# The rotated configuration

Let `e` and `e'` be smooth frames of a compact Hausdorff three-manifold without boundary such
that the matrix `A` of `e'` in `e` is orthogonal at every point, and let `u` be a smooth vector
field without zeros.

* `SeibergWitten.rotatedJet he e' u x J`: the first-order jet in `e'` of the rotation of a
  configuration with the jet `J` in `e`: the spinor `rotQ A ψ`, the one-form `A (a - β)` with
  `β` the one-form `SeibergWitten.frameRotationForm`, and their derivatives along `e'`.
* `SeibergWitten.isWeakFrameDeriv_rotQ`: the weak derivatives of a rotated spinor, by the
  Leibniz rule.
* `SeibergWitten.exists_configuration_rotatedJet`: every configuration of class `L²_1` of `e`
  has a rotation, a configuration of class `L²_1` of `e'` with the rotated jet almost
  everywhere.
-/

open Set Manifold MeasureTheory Matrix Quaternion
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace SeibergWitten

section RotQCalculus

/-- The real part of a quaternion, as a continuous linear map into the quaternions. -/
def reQL : ℍ[ℝ] →L[ℝ] ℍ[ℝ] :=
  LinearMap.toContinuousLinearMap
    { toFun := fun q => (q.re : ℍ[ℝ])
      map_add' := fun p q => by ext <;> simp
      map_smul' := fun c q => by ext <;> simp }

/-- The imaginary quaternion of the product of a matrix and the vector of the imaginary part of
a quaternion, as a continuous bilinear map of the matrix and the quaternion. -/
def rotImL : (Fin 3 → Fin 3 → ℝ) →L[ℝ] ℍ[ℝ] →L[ℝ] ℍ[ℝ] :=
  (LinearMap.mk₂ ℝ (fun (B : Fin 3 → Fin 3 → ℝ) (q : ℍ[ℝ]) => imQ (Matrix.of B *ᵥ imVec q))
    (fun B B' q => by
      ext <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three] <;> ring)
    (fun c B q => by
      ext <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three] <;> ring)
    (fun B p q => by
      ext <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK, imVec] <;> ring)
    (fun c B q => by
      ext <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK, imVec] <;> ring)).toContinuousBilinearMap

/-- The value of the bilinear map `SeibergWitten.rotImL`. -/
theorem rotImL_apply (B : Fin 3 → Fin 3 → ℝ) (q : ℍ[ℝ]) :
    rotImL B q = imQ (Matrix.of B *ᵥ imVec q) :=
  rfl

/-- The action of a matrix on a quaternion is the sum of the real part and of the bilinear map
`SeibergWitten.rotImL`. -/
theorem rotQ_eq_reQL_add_rotImL (A : Matrix (Fin 3) (Fin 3) ℝ) (q : ℍ[ℝ]) :
    rotQ A q = reQL q + rotImL (fun j l => A j l) q := by
  rw [rotImL_apply]
  ext <;> simp [rotQ, reQL, imQ_re, imQ_imI, imQ_imJ, imQ_imK] <;> rfl

/-- The commutator of an imaginary quaternion with a quaternion only sees the imaginary part of
the quaternion. -/
theorem imQ_mul_sub_mul_imQ (w : Fin 3 → ℝ) (q : ℍ[ℝ]) :
    imQ w * q - q * imQ w = imQ w * imQ (imVec q) - imQ (imVec q) * imQ w := by
  ext <;> simp [imVec, imQ_re, imQ_imI, imQ_imJ, imQ_imK] <;> ring

/-- The matrix whose rows are the cross products of the rows of `A` with `w`, applied to `v`,
is `A` applied to the cross product of `w` and `v`. -/
theorem of_cross_mulVec (A : Matrix (Fin 3) (Fin 3) ℝ) (w v : Fin 3 → ℝ) :
    (Matrix.of fun j => A j ⨯₃ w) *ᵥ v = A *ᵥ (w ⨯₃ v) := by
  ext j
  change (A j ⨯₃ w) ⬝ᵥ v = A j ⬝ᵥ (w ⨯₃ v)
  rw [dotProduct_comm, triple_product_permutation]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e e' : Fin 3 → (x : M) → TangentSpace I x}

/-- The matrix of the frame `e'` in the smooth frame `e`, as a function with values in the
space of families of rows, is smooth. -/
theorem contMDiff_frameMatrix_pi (he : IsLocalFrameOn I E ∞ e univ)
    (he' : IsLocalFrameOn I E ∞ e' univ) :
    ContMDiff I 𝓘(ℝ, Fin 3 → Fin 3 → ℝ) ∞
      (fun y j l => frameMatrix he e' y j l) :=
  contMDiff_pi_space.2 fun j => contMDiff_pi_space.2 fun l => contMDiff_frameMatrix he he' j l

/-- **The derivative of a rotation acting on a quaternion.**  The derivative along `e k` of the
matrix `A` of `e'` in `e`, a rotation at every point, acts on the imaginary part of a
quaternion `q` as `A` acts on half the commutator of the angular velocity with `q`. -/
theorem rotImL_frameDeriv_frameMatrix (he : IsLocalFrameOn I E ∞ e univ)
    (he' : IsLocalFrameOn I E ∞ e' univ)
    (hA : ∀ x, frameMatrix he e' x * (frameMatrix he e' x)ᵀ = 1) (k : Fin 3) (x : M)
    (q : ℍ[ℝ]) :
    rotImL (frameDeriv e k (fun y j l => frameMatrix he e' y j l) x) q =
      rotQ (frameMatrix he e' x) ((1 / 2 : ℝ) • (imQ (frameAngularVelocity he e' k x) * q
        - q * imQ (frameAngularVelocity he e' k x))) := by
  set R : Fin 3 → M → Fin 3 → ℝ := fun i z => frameMatrix he e' z i with hRdef
  have hR : ∀ i, ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (R i) := fun i =>
    contMDiff_pi_space.2 fun j => contMDiff_frameMatrix he he' i j
  have hRo : ∀ x i j, R i x ⬝ᵥ R j x = if i = j then 1 else 0 := by
    intro x i j
    have h := congrFun (congrFun (hA x) i) j
    rw [Matrix.mul_apply, Matrix.one_apply] at h
    exact h
  have hrow : ∀ j,
      frameDeriv e k (fun y j l => frameMatrix he e' y j l) x j =
        frameMatrix he e' x j ⨯₃ frameAngularVelocity he e' k x := by
    intro j
    have h := frameDeriv_clm_apply e k
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => Fin 3 → ℝ) j)
      ((contMDiff_frameMatrix_pi he he').mdifferentiableAt (by simp) :
        MDifferentiableAt I 𝓘(ℝ, Fin 3 → Fin 3 → ℝ)
          (fun y j l => frameMatrix he e' y j l) x)
    have h2 := frameDeriv_eq_cross_angularVelocity (e := e)
      (fun i => (hR i).mdifferentiable (by simp)) hRo k j x
    exact h.symm.trans h2
  have hmat : Matrix.of (frameDeriv e k
      (fun y j l => frameMatrix he e' y j l) x) =
      Matrix.of fun j => frameMatrix he e' x j ⨯₃ frameAngularVelocity he e' k x := by
    ext j l
    exact congrFun (hrow j) l
  rw [rotImL_apply, hmat, of_cross_mulVec, imQ_mul_sub_mul_imQ, ← imQ_cross, rotQ_imQ]

end RotQCalculus


section Jets

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M]
  {e e' : Fin 3 → (x : M) → TangentSpace I x}

/-- The first-order jet at `x`, in the frame `e'`, of the rotation of a configuration with the
jet `J = ((ψ, a), (dψ, da))` in the frame `e`: the spinor `rotQ A ψ` and the one-form with the
components `A (a - β)`, with `A` the matrix of `e'` in `e` and `β` the one-form
`SeibergWitten.frameRotationForm`, and their derivatives along `e'` by the Leibniz rule. -/
def rotatedJet (he : IsLocalFrameOn I E ∞ e univ) (e' : Fin 3 → (x : M) → TangentSpace I x)
    (u : (x : M) → TangentSpace I x) (x : M)
    (J : (ℍ[ℝ] × (Fin 3 → ℝ)) × (Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ))) :
    (ℍ[ℝ] × (Fin 3 → ℝ)) × (Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ)) :=
  ((rotQ (frameMatrix he e' x) J.1.1,
      fun m => ∑ n, frameMatrix he e' x m n * (J.1.2 n - frameRotationForm he e' u n x)),
    fun i => (∑ k, frameMatrix he e' x i k • rotQ (frameMatrix he e' x)
        ((J.2 k).1 + (1 / 2 : ℝ) • (imQ (frameAngularVelocity he e' k x) * J.1.1
          - J.1.1 * imQ (frameAngularVelocity he e' k x))),
      fun j => ∑ l, (frameDeriv e' i (fun y => frameMatrix he e' y j l) x
          * (J.1.2 l - frameRotationForm he e' u l x)
        + frameMatrix he e' x j l * ∑ k, frameMatrix he e' x i k
          * ((J.2 k).2 l - frameDeriv e k (frameRotationForm he e' u l) x))))

/-- **The weak derivatives of a rotated spinor.**  Let the matrix `A` of the smooth frame `e'`
in the smooth frame `e` of a sigma compact Hausdorff manifold without boundary be orthogonal at
every point, with the angular velocities `w k` of its rows along `e k`.  If the locally integrable
spinor `ψ` has the weak derivatives `dψ k` along the fields of `e`, the rotated spinor
`rotQ A ψ` has along `e' i` the weak derivative
`∑ k, A i k • rotQ A (dψ k + (1/2) (w k ψ - ψ w k))`, with `w k` read as an imaginary
quaternion. -/
theorem isWeakFrameDeriv_rotQ [T2Space M] [SigmaCompactSpace M]
    (he : IsLocalFrameOn I E ∞ e univ) (he' : IsLocalFrameOn I E ∞ e' univ)
    (hA : ∀ x, frameMatrix he e' x * (frameMatrix he e' x)ᵀ = 1)
    {ψ : M → ℍ[ℝ]} {dψ : Fin 3 → M → ℍ[ℝ]} (hψ : LocallyIntegrable ψ (frameVolume e))
    (hdψ : ∀ k, IsWeakFrameDeriv he k ψ (dψ k)) (i : Fin 3) :
    IsWeakFrameDeriv he' i (fun x => rotQ (frameMatrix he e' x) (ψ x))
      (fun x => ∑ k, frameMatrix he e' x i k • rotQ (frameMatrix he e' x)
        (dψ k x + (1 / 2 : ℝ) • (imQ (frameAngularVelocity he e' k x) * ψ x
          - ψ x * imQ (frameAngularVelocity he e' k x)))) := by
  have h1 : ∀ k, IsWeakFrameDeriv he k (fun x => rotQ (frameMatrix he e' x) (ψ x))
      (fun x => rotQ (frameMatrix he e' x)
        (dψ k x + (1 / 2 : ℝ) • (imQ (frameAngularVelocity he e' k x) * ψ x
          - ψ x * imQ (frameAngularVelocity he e' k x)))) := by
    intro k
    have hb := (hdψ k).bilin_left rotImL (contMDiff_frameMatrix_pi he he') hψ
    refine (((hdψ k).clm_comp reQL).add hb).congr (ae_of_all _ fun x => ?_)
      (ae_of_all _ fun x => ?_)
    · exact (rotQ_eq_reQL_add_rotImL _ _).symm
    · simp only
      rw [rotImL_frameDeriv_frameMatrix he he' hA, rotQ_add,
        rotQ_eq_reQL_add_rotImL _ (dψ k x), add_assoc]
  exact IsWeakFrameDeriv.of_frames he he' h1 i

/-- On a compact space a continuous family of linear maps preserves square-integrability. -/
theorem memLp_clm_apply_of_continuous {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X}
    {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {G : X → V →L[ℝ] W} (hG : Continuous G) {f : X → V} (hf : MemLp f 2 μ) :
    MemLp (fun x => G x (f x)) 2 μ := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hG.continuousOn
  refine hf.of_le_mul (c := C)
    ((ContinuousLinearMap.id ℝ (V →L[ℝ] W)).aestronglyMeasurable_comp₂
      hG.aestronglyMeasurable hf.1) (Filter.Eventually.of_forall fun x => ?_)
  exact (G x).le_of_opNorm_le (hC x (mem_univ x)) (f x)

/-- The quaternion `rotQ A q` is the real part of `q` plus `imQ (A *ᵥ imVec q)`. -/
theorem rotQ_eq_coe_add_imQ (A : Matrix (Fin 3) (Fin 3) ℝ) (q : ℍ[ℝ]) :
    rotQ A q = (q.re : ℍ[ℝ]) + imQ (A *ᵥ imVec q) := by
  ext <;> simp [rotQ, imQ_re, imQ_imI, imQ_imJ, imQ_imK]

/-- On a compact space `rotQ` of a continuous field of matrices preserves square-integrability. -/
theorem memLp_rotQ_of_continuous {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X}
    {A : X → Matrix (Fin 3) (Fin 3) ℝ} (hA : Continuous A) {f : X → ℍ[ℝ]}
    (hf : MemLp f 2 μ) : MemLp (fun x => rotQ (A x) (f x)) 2 μ := by
  have hG : Continuous fun x => LinearMap.toContinuousLinearMap
      ({ toFun := rotQ (A x), map_add' := rotQ_add (A x), map_smul' := rotQ_smul (A x) } :
        ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ]) := by
    refine continuous_clm_apply.2 fun q => ?_
    change Continuous fun x => rotQ (A x) q
    simp only [rotQ_eq_coe_add_imQ]
    exact continuous_const.add (continuous_imQ.comp (hA.matrix_mulVec continuous_const))
  exact memLp_clm_apply_of_continuous hG hf

/-- On a compact space the commutator with a continuous field preserves square-integrability. -/
theorem memLp_mul_sub_mul_of_continuous {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X}
    {a : X → ℍ[ℝ]} (ha : Continuous a) {f : X → ℍ[ℝ]} (hf : MemLp f 2 μ) :
    MemLp (fun x => a x * f x - f x * a x) 2 μ := by
  have hG : Continuous fun x => ContinuousLinearMap.mul ℝ ℍ[ℝ] (a x)
      - (ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip (a x) :=
    ((ContinuousLinearMap.mul ℝ ℍ[ℝ]).continuous.comp ha).sub
      ((ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip.continuous.comp ha)
  exact memLp_clm_apply_of_continuous hG hf

/-- **The rotated configuration.**  For every configuration of the frame `e` there is a
configuration of the rotated frame `e'` with the jet `SeibergWitten.rotatedJet` almost
everywhere. -/
theorem exists_configuration_rotatedJet [T2Space M] [CompactSpace M]
    (he : IsLocalFrameOn I E ∞ e univ) (he' : IsLocalFrameOn I E ∞ e' univ)
    (hA : ∀ x, frameMatrix he e' x * (frameMatrix he e' x)ᵀ = 1)
    {u : (x : M) → TangentSpace I x}
    (hu : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)))
    (hu0 : ∀ x, u x ≠ 0) (c : Configuration he) :
    ∃ c' : Configuration he', ∀ᵐ x ∂frameVolume e', c'.1 x = rotatedJet he e' u x (c.1 x) := by
  have := isLocallyFiniteMeasure_frameVolume he
  have hE : ∀ k, ContMDiff I I.tangent ∞ fun x => (⟨x, e k x⟩ : TangentBundle I M) :=
    fun k => contMDiffOn_univ.1 (he.contMDiffOn k)
  have hE' : ∀ k, ContMDiff I I.tangent ∞ fun x => (⟨x, e' k x⟩ : TangentBundle I M) :=
    fun k => contMDiffOn_univ.1 (he'.contMDiffOn k)
  have hAc : ∀ i j, ContMDiff I 𝓘(ℝ) ∞ fun x => frameMatrix he e' x i j :=
    contMDiff_frameMatrix he he'
  have hAcont : Continuous fun x => frameMatrix he e' x :=
    continuous_matrix fun i j => (hAc i j).continuous
  have hβ : ∀ l, ContMDiff I 𝓘(ℝ) ∞ (frameRotationForm he e' u l) :=
    contMDiff_frameRotationForm he he' hu hu0
  have hw : ∀ k, Continuous fun x => imQ (frameAngularVelocity he e' k x) := fun k =>
    continuous_imQ.comp (contMDiff_angularVelocity hE
      (fun i => contMDiff_pi_space.2 fun j => hAc i j) k).continuous
  have hsm : ∀ {f : M → ℝ}, ContMDiff I 𝓘(ℝ) ∞ f → MemLp f 2 (frameVolume e) := fun hf =>
    hf.continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  -- the components of the configuration and of its derivatives are square-integrable
  have hmem : MemLp (fun x => c.1 x) 2 (frameVolume e) := Lp.memLp c.1
  have hψ : MemFrameL2Sobolev he 0 fun x => (c.1 x).1.1 := hmem.fst.fst
  have hdψ : ∀ k, MemFrameL2Sobolev he 0 fun x => ((c.1 x).2 k).1 :=
    fun k => ((memLp_pi_iff.mp hmem.snd) k).fst
  have hα : ∀ l, MemFrameL2Sobolev he 0
      fun x => (c.1 x).1.2 l - frameRotationForm he e' u l x :=
    fun l => ((memLp_pi_iff.mp hmem.fst.snd) l).sub (hsm (hβ l))
  have hdα : ∀ k l, MemFrameL2Sobolev he 0
      fun x => ((c.1 x).2 k).2 l - frameDeriv e k (frameRotationForm he e' u l) x :=
    fun k l => ((memLp_pi_iff.mp ((memLp_pi_iff.mp hmem.snd) k).snd) l).sub
      (hsm (contMDiff_frameDeriv (hE k) (hβ l)))
  -- the four components of the rotated jet are square-integrable
  have h1 : MemFrameL2Sobolev he 0 fun x => rotQ (frameMatrix he e' x) (c.1 x).1.1 :=
    memLp_rotQ_of_continuous hAcont hψ
  have h2 : ∀ m, MemFrameL2Sobolev he 0 fun x => ∑ n, frameMatrix he e' x m n
      * ((c.1 x).1.2 n - frameRotationForm he e' u n x) := fun m =>
    MemFrameL2Sobolev.sum _ fun n _ => (hα n).smul_of_contMDiff (hAc m n)
  have h3 : ∀ i, MemFrameL2Sobolev he 0 fun x => ∑ k, frameMatrix he e' x i k
      • rotQ (frameMatrix he e' x) (((c.1 x).2 k).1
        + (1 / 2 : ℝ) • (imQ (frameAngularVelocity he e' k x) * (c.1 x).1.1
          - (c.1 x).1.1 * imQ (frameAngularVelocity he e' k x))) := fun i =>
    MemFrameL2Sobolev.sum _ fun k _ => MemFrameL2Sobolev.smul_of_contMDiff (k := 0) (hAc i k)
      (memLp_rotQ_of_continuous hAcont (MemLp.add (hdψ k)
        ((memLp_mul_sub_mul_of_continuous (hw k) hψ).const_smul (1 / 2 : ℝ))))
  have h4 : ∀ i j, MemFrameL2Sobolev he 0 fun x =>
      ∑ l, (frameDeriv e' i (fun y => frameMatrix he e' y j l) x
          * ((c.1 x).1.2 l - frameRotationForm he e' u l x)
        + frameMatrix he e' x j l * ∑ k, frameMatrix he e' x i k
          * (((c.1 x).2 k).2 l - frameDeriv e k (frameRotationForm he e' u l) x)) := fun i j =>
    MemFrameL2Sobolev.sum _ fun l _ => MemFrameL2Sobolev.add
      ((hα l).smul_of_contMDiff (contMDiff_frameDeriv (hE' i) (hAc j l)))
      ((MemFrameL2Sobolev.sum _ fun k _ =>
        (hdα k l).smul_of_contMDiff (hAc i k)).smul_of_contMDiff (hAc j l))
  have hF : MemLp (fun x => rotatedJet he e' u x (c.1 x)) 2 (frameVolume e') :=
    memLp_prod_iff.mpr ⟨memLp_prod_iff.mpr ⟨h1.of_frames he he',
        memLp_pi_iff.mpr fun m => (h2 m).of_frames he he'⟩,
      memLp_pi_iff.mpr fun i => memLp_prod_iff.mpr ⟨(h3 i).of_frames he he',
        memLp_pi_iff.mpr fun j => (h4 i j).of_frames he he'⟩⟩
  have hae := hF.coeFn_toLp
  refine ⟨⟨hF.toLp _, fun i => ?_⟩, hae⟩
  have e1 : (fun x => (hF.toLp _ x).1) =ᵐ[frameVolume e']
      fun x => (rotatedJet he e' u x (c.1 x)).1 := by
    filter_upwards [hae] with x hx
    rw [hx]
  have e2 : (fun x => (hF.toLp _ x).2 i) =ᵐ[frameVolume e']
      fun x => (rotatedJet he e' u x (c.1 x)).2 i := by
    filter_upwards [hae] with x hx
    rw [hx]
  refine IsWeakFrameDeriv.congr ?_ e1.symm e2.symm
  -- the weak derivatives of the spinor and of the one-form `a - β` along the frame `e`
  have hψw : ∀ k, IsWeakFrameDeriv he k (fun x => (c.1 x).1.1) (fun x => ((c.1 x).2 k).1) :=
    fun k => (c.2 k).clm_comp (ContinuousLinearMap.fst ℝ ℍ[ℝ] (Fin 3 → ℝ))
  have hαw : ∀ k l, IsWeakFrameDeriv he k
      (fun x => (c.1 x).1.2 l - frameRotationForm he e' u l x)
      (fun x => ((c.1 x).2 k).2 l - frameDeriv e k (frameRotationForm he e' u l) x) := by
    intro k l
    have h1 := (c.2 k).clm_comp
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) l).comp
        (ContinuousLinearMap.snd ℝ ℍ[ℝ] (Fin 3 → ℝ)))
    have h2 := (isWeakFrameDeriv_frameDeriv he k ((hβ l).of_le (by simp))).const_smul (-1)
    refine (h1.add h2).congr (ae_of_all _ fun x => ?_) (ae_of_all _ fun x => ?_)
    · simp [sub_eq_add_neg]
    · simp [sub_eq_add_neg]
  exact (isWeakFrameDeriv_rotQ he he' hA (MemLp.locallyIntegrable hψ one_le_two) hψw i).prodMk
    (isWeakFrameDeriv_pi fun j => isWeakFrameDeriv_sum_frameMatrix_mul he he'
      (fun l => MemLp.locallyIntegrable (hα l) one_le_two) hαw i j)

end Jets

end SeibergWitten
