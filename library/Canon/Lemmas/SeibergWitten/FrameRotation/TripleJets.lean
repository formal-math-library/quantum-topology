/-
The rotation of triples of class `L²_1` and of their classes modulo null sets.
-/
import Canon.Lemmas.SeibergWitten.FrameRotation.LinearizationSymbol

/-!
# The rotation of triples: Sobolev jets and classes modulo null sets

Let `e` and `e'` be smooth frames of a compact Hausdorff three-manifold without boundary such
that the matrix `A` of `e'` in `e` is orthogonal at every point.  The linearised Seiberg-Witten
operator acts on triples `(φ, b, f)` of a spinor, a one-form and a function, of class `L²_1`,
with values in classes of triples modulo null sets.

* `SeibergWitten.exists_frameSobolevJets_rotatedTripleJet_of_memLp`: on a sigma compact manifold a
  square integrable rotated jet of an element of `L²_1` is one.
* `SeibergWitten.exists_frameSobolevJets_rotatedTripleJet`: every element of `L²_1` of the frame `e`
  has a rotation, an element of `L²_1` of the frame `e'` with the rotated jet almost everywhere.
* `SeibergWitten.rotGerm`: the rotation of classes of triples modulo null sets, a linear map
  from the classes for the volume of `e` to the classes for the volume of `e'`.
* `SeibergWitten.exists_linearEquiv_rotGerm`: it is a linear equivalence.
-/

open Set Manifold MeasureTheory Matrix Quaternion Filter
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace SeibergWitten

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M]
  {e e' : Fin 3 → (x : M) → TangentSpace I x}

/-- **A square integrable rotated jet is a jet of class `L²_1`**: on a sigma compact Hausdorff
manifold without boundary the rotated jet (`SeibergWitten.rotatedTripleJet`) of an element of
`L²_1` of the frame `e` belongs to `L²_1` of the frame `e'` once it is square integrable. -/
theorem exists_frameSobolevJets_rotatedTripleJet_of_memLp [T2Space M] [SigmaCompactSpace M]
    (he : IsLocalFrameOn I E ∞ e univ) (he' : IsLocalFrameOn I E ∞ e' univ)
    (hA : ∀ x, frameMatrix he e' x * (frameMatrix he e' x)ᵀ = 1)
    (J : ↥(frameSobolevJets (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) he))
    (hF : MemLp (fun x => rotatedTripleJet he e' x (J.1 x)) 2 (frameVolume e')) :
    ∃ J' : ↥(frameSobolevJets (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) he'),
      ∀ᵐ x ∂frameVolume e', J'.1 x = rotatedTripleJet he e' x (J.1 x) := by
  have := isLocallyFiniteMeasure_frameVolume he
  have hmem : MemLp (fun x => J.1 x) 2 (frameVolume e) := Lp.memLp J.1
  have hφ : MemLp (fun x => (J.1 x).1.1) 2 (frameVolume e) := hmem.fst.fst
  have hb : ∀ l, MemLp (fun x => (J.1 x).1.2.1 l) 2 (frameVolume e) :=
    fun l => (memLp_pi_iff.mp hmem.fst.snd.fst) l
  have hae := hF.coeFn_toLp
  refine ⟨⟨hF.toLp _, fun i => ?_⟩, hae⟩
  have e1 : (fun x => (hF.toLp _ x).1) =ᵐ[frameVolume e']
      fun x => (rotatedTripleJet he e' x (J.1 x)).1 := by
    filter_upwards [hae] with x hx
    rw [hx]
  have e2 : (fun x => (hF.toLp _ x).2 i) =ᵐ[frameVolume e']
      fun x => (rotatedTripleJet he e' x (J.1 x)).2 i := by
    filter_upwards [hae] with x hx
    rw [hx]
  refine IsWeakFrameDeriv.congr ?_ e1.symm e2.symm
  -- the weak derivatives of the spinor, the one-form and the function along the frame `e`
  have hφw : ∀ k, IsWeakFrameDeriv he k (fun x => (J.1 x).1.1) (fun x => ((J.1 x).2 k).1) :=
    fun k => (J.2 k).clm_comp (ContinuousLinearMap.fst ℝ ℍ[ℝ] ((Fin 3 → ℝ) × ℝ))
  have hbw : ∀ k l, IsWeakFrameDeriv he k (fun x => (J.1 x).1.2.1 l)
      (fun x => ((J.1 x).2 k).2.1 l) := fun k l => (J.2 k).clm_comp
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) l).comp
      ((ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) ℝ).comp
        (ContinuousLinearMap.snd ℝ ℍ[ℝ] ((Fin 3 → ℝ) × ℝ))))
  have hfw : ∀ k, IsWeakFrameDeriv he k (fun x => (J.1 x).1.2.2)
      (fun x => ((J.1 x).2 k).2.2) := fun k => (J.2 k).clm_comp
    ((ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) ℝ).comp
      (ContinuousLinearMap.snd ℝ ℍ[ℝ] ((Fin 3 → ℝ) × ℝ)))
  exact (isWeakFrameDeriv_rotQ he he' hA (MemLp.locallyIntegrable hφ one_le_two) hφw i).prodMk
    ((isWeakFrameDeriv_pi fun j => isWeakFrameDeriv_sum_frameMatrix_mul he he'
      (fun l => MemLp.locallyIntegrable (hb l) one_le_two) hbw i j).prodMk
      (IsWeakFrameDeriv.of_frames he he' hfw i))

/-- **The rotated triples are of class `L²_1`.**  For two smooth frames of a compact Hausdorff
manifold without boundary which differ by an orthogonal matrix at every point, every element `J`
of the space `L²_1` of triples of the frame `e` has a rotation: an element of `L²_1` of the
frame `e'` which is almost everywhere the rotated jet of `J`
(`SeibergWitten.rotatedTripleJet`). -/
theorem exists_frameSobolevJets_rotatedTripleJet [T2Space M] [CompactSpace M]
    (he : IsLocalFrameOn I E ∞ e univ) (he' : IsLocalFrameOn I E ∞ e' univ)
    (hA : ∀ x, frameMatrix he e' x * (frameMatrix he e' x)ᵀ = 1)
    (J : ↥(frameSobolevJets (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) he)) :
    ∃ J' : ↥(frameSobolevJets (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) he'),
      ∀ᵐ x ∂frameVolume e', J'.1 x = rotatedTripleJet he e' x (J.1 x) := by
  have hE : ∀ k, ContMDiff I I.tangent ∞ fun x => (⟨x, e k x⟩ : TangentBundle I M) :=
    fun k => contMDiffOn_univ.1 (he.contMDiffOn k)
  have hE' : ∀ k, ContMDiff I I.tangent ∞ fun x => (⟨x, e' k x⟩ : TangentBundle I M) :=
    fun k => contMDiffOn_univ.1 (he'.contMDiffOn k)
  have hAc : ∀ i j, ContMDiff I 𝓘(ℝ) ∞ fun x => frameMatrix he e' x i j :=
    contMDiff_frameMatrix he he'
  have hAcont : Continuous fun x => frameMatrix he e' x :=
    continuous_matrix fun i j => (hAc i j).continuous
  have hw : ∀ k, Continuous fun x => imQ (frameAngularVelocity he e' k x) := fun k =>
    continuous_imQ.comp (contMDiff_angularVelocity hE
      (fun i => contMDiff_pi_space.2 fun j => hAc i j) k).continuous
  -- the components of the jet are square-integrable
  have hmem : MemLp (fun x => J.1 x) 2 (frameVolume e) := Lp.memLp J.1
  have hφ : MemFrameL2Sobolev he 0 fun x => (J.1 x).1.1 := hmem.fst.fst
  have hdφ : ∀ k, MemFrameL2Sobolev he 0 fun x => ((J.1 x).2 k).1 :=
    fun k => ((memLp_pi_iff.mp hmem.snd) k).fst
  have hb : ∀ l, MemFrameL2Sobolev he 0 fun x => (J.1 x).1.2.1 l :=
    fun l => (memLp_pi_iff.mp hmem.fst.snd.fst) l
  have hdb : ∀ k l, MemFrameL2Sobolev he 0 fun x => ((J.1 x).2 k).2.1 l :=
    fun k l => (memLp_pi_iff.mp ((memLp_pi_iff.mp hmem.snd) k).snd.fst) l
  have hf : MemFrameL2Sobolev he 0 fun x => (J.1 x).1.2.2 := hmem.fst.snd.snd
  have hdf : ∀ k, MemFrameL2Sobolev he 0 fun x => ((J.1 x).2 k).2.2 :=
    fun k => ((memLp_pi_iff.mp hmem.snd) k).snd.snd
  -- the six components of the rotated jet are square-integrable
  have h1 : MemFrameL2Sobolev he 0 fun x => rotQ (frameMatrix he e' x) (J.1 x).1.1 :=
    memLp_rotQ_of_continuous hAcont hφ
  have h2 : ∀ m, MemFrameL2Sobolev he 0
      fun x => ∑ n, frameMatrix he e' x m n * (J.1 x).1.2.1 n := fun m =>
    MemFrameL2Sobolev.sum _ fun n _ => (hb n).smul_of_contMDiff (hAc m n)
  have h3 : ∀ i, MemFrameL2Sobolev he 0 fun x => ∑ k, frameMatrix he e' x i k
      • rotQ (frameMatrix he e' x) (((J.1 x).2 k).1
        + (1 / 2 : ℝ) • (imQ (frameAngularVelocity he e' k x) * (J.1 x).1.1
          - (J.1 x).1.1 * imQ (frameAngularVelocity he e' k x))) := fun i =>
    MemFrameL2Sobolev.sum _ fun k _ => MemFrameL2Sobolev.smul_of_contMDiff (k := 0) (hAc i k)
      (memLp_rotQ_of_continuous hAcont (MemLp.add (hdφ k)
        ((memLp_mul_sub_mul_of_continuous (hw k) hφ).const_smul (1 / 2 : ℝ))))
  have h4 : ∀ i j, MemFrameL2Sobolev he 0 fun x =>
      ∑ l, (frameDeriv e' i (fun y => frameMatrix he e' y j l) x * (J.1 x).1.2.1 l
        + frameMatrix he e' x j l * ∑ k, frameMatrix he e' x i k * ((J.1 x).2 k).2.1 l) :=
    fun i j => MemFrameL2Sobolev.sum _ fun l _ => MemFrameL2Sobolev.add
      ((hb l).smul_of_contMDiff (contMDiff_frameDeriv (hE' i) (hAc j l)))
      ((MemFrameL2Sobolev.sum _ fun k _ =>
        (hdb k l).smul_of_contMDiff (hAc i k)).smul_of_contMDiff (hAc j l))
  have h5 : ∀ i, MemFrameL2Sobolev he 0
      fun x => ∑ k, frameMatrix he e' x i k * ((J.1 x).2 k).2.2 := fun i =>
    MemFrameL2Sobolev.sum _ fun k _ => (hdf k).smul_of_contMDiff (hAc i k)
  have hF : MemLp (fun x => rotatedTripleJet he e' x (J.1 x)) 2 (frameVolume e') :=
    memLp_prod_iff.mpr ⟨memLp_prod_iff.mpr ⟨h1.of_frames he he', memLp_prod_iff.mpr
        ⟨memLp_pi_iff.mpr fun m => (h2 m).of_frames he he', hf.of_frames he he'⟩⟩,
      memLp_pi_iff.mpr fun i => memLp_prod_iff.mpr ⟨(h3 i).of_frames he he', memLp_prod_iff.mpr
        ⟨memLp_pi_iff.mpr fun j => (h4 i j).of_frames he he', (h5 i).of_frames he he'⟩⟩⟩
  exact exists_frameSobolevJets_rotatedTripleJet_of_memLp he he' hA J hF

/-- The rotation of triples is additive. -/
theorem rotTriple_add (A : Matrix (Fin 3) (Fin 3) ℝ) (v w : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) :
    rotTriple A (v + w) = rotTriple A v + rotTriple A w :=
  Prod.ext (rotQ_add A v.1 w.1) (Prod.ext (Matrix.mulVec_add A v.2.1 w.2.1) rfl)

/-- The rotation of triples commutes with real scalars. -/
theorem rotTriple_smul (A : Matrix (Fin 3) (Fin 3) ℝ) (c : ℝ) (v : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) :
    rotTriple A (c • v) = c • rotTriple A v :=
  Prod.ext (rotQ_smul A c v.1) (Prod.ext (Matrix.mulVec_smul A c v.2.1) rfl)

/-- Rotating triples by `A` and then by `B` is rotating by `B * A`. -/
theorem rotTriple_rotTriple (B A : Matrix (Fin 3) (Fin 3) ℝ)
    (v : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) : rotTriple B (rotTriple A v) = rotTriple (B * A) v :=
  Prod.ext (rotQ_rotQ B A v.1) (Prod.ext (Matrix.mulVec_mulVec v.2.1 B A) rfl)

/-- The identity matrix acts trivially on triples. -/
theorem rotTriple_one (v : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) : rotTriple 1 v = v :=
  Prod.ext (rotQ_one v.1) (Prod.ext (Matrix.one_mulVec v.2.1) rfl)

/-- The part of the rotation of triples which does not depend on the matrix, as a continuous
linear map: the real part of the spinor and the function are kept. -/
def rotTripleConst : (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) →L[ℝ] ℍ[ℝ] × (Fin 3 → ℝ) × ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => ((v.1.re : ℍ[ℝ]), (0 : Fin 3 → ℝ), v.2.2)
      map_add' := fun v w => by
        refine Prod.ext ?_ (Prod.ext ?_ rfl)
        · ext <;> simp
        · simp
      map_smul' := fun c v => by
        refine Prod.ext ?_ (Prod.ext ?_ rfl)
        · ext <;> simp
        · simp }

/-- The coefficient of the entry `(i, j)` of the matrix in the rotation of triples, as a
continuous linear map. -/
def rotTripleEntry (i j : Fin 3) : (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) →L[ℝ] ℍ[ℝ] × (Fin 3 → ℝ) × ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => (imVec v.1 j • imQ (Pi.single i 1), v.2.1 j • (Pi.single i 1 : Fin 3 → ℝ),
        (0 : ℝ))
      map_add' := fun v w => by
        have h : imVec (v + w).1 j = imVec v.1 j + imVec w.1 j := by
          fin_cases j <;> simp [imVec]
        refine Prod.ext ?_ (Prod.ext ?_ ?_)
        · change imVec (v + w).1 j • imQ (Pi.single i 1) = _
          rw [h, add_smul]
          rfl
        · change (v + w).2.1 j • (Pi.single i 1 : Fin 3 → ℝ) = _
          rw [Prod.snd_add, Prod.fst_add, Pi.add_apply, add_smul]
          rfl
        · simp
      map_smul' := fun c v => by
        have h : imVec (c • v).1 j = c * imVec v.1 j := by
          fin_cases j <;> simp [imVec]
        refine Prod.ext ?_ (Prod.ext ?_ ?_)
        · change imVec (c • v).1 j • imQ (Pi.single i 1) = _
          rw [h, mul_smul]
          rfl
        · change (c • v).2.1 j • (Pi.single i 1 : Fin 3 → ℝ) = _
          rw [Prod.smul_snd, Prod.smul_fst, Pi.smul_apply, smul_eq_mul, mul_smul]
          rfl
        · simp }

/-- The rotation of triples is affine in the matrix. -/
theorem rotTriple_eq_sum (A : Matrix (Fin 3) (Fin 3) ℝ) (v : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) :
    rotTriple A v = rotTripleConst v + ∑ i, ∑ j, A i j • rotTripleEntry i j v := by
  have h1 : ∀ i j, (rotTripleEntry i j v).1 = imVec v.1 j • imQ (Pi.single i 1) := fun _ _ => rfl
  have h2 : ∀ i j, (rotTripleEntry i j v).2.1 = v.2.1 j • (Pi.single i 1 : Fin 3 → ℝ) :=
    fun _ _ => rfl
  have h3 : ∀ i j, (rotTripleEntry i j v).2.2 = 0 := fun _ _ => rfl
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · change rotQ A v.1 = (v.1.re : ℍ[ℝ]) + (∑ i, ∑ j, A i j • rotTripleEntry i j v).1
    simp only [Prod.fst_sum, Prod.smul_fst, h1]
    ext <;> simp [rotQ, imQ_re, imQ_imI, imQ_imJ, imQ_imK, imVec, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three]
  · change A *ᵥ v.2.1 = (0 : Fin 3 → ℝ) + (∑ i, ∑ j, A i j • rotTripleEntry i j v).2.1
    simp only [Prod.snd_sum, Prod.fst_sum, Prod.smul_snd, Prod.smul_fst, h2]
    funext k
    fin_cases k <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · change v.2.2 = v.2.2 + (∑ i, ∑ j, A i j • rotTripleEntry i j v).2.2
    simp only [Prod.snd_sum, Prod.smul_snd, h3, smul_zero, Finset.sum_const_zero, add_zero]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] in
/-- The matrix of `e` in `e'` is orthogonal at every point if the matrix of `e'` in `e` is. -/
theorem frameMatrix_mul_transpose_symm (he : IsLocalFrameOn I E ∞ e univ)
    (he' : IsLocalFrameOn I E ∞ e' univ)
    (hA : ∀ x, frameMatrix he e' x * (frameMatrix he e' x)ᵀ = 1) (x : M) :
    frameMatrix he' e x * (frameMatrix he' e x)ᵀ = 1 := by
  rw [frameMatrix_eq_transpose he he' (hA x), transpose_transpose]
  exact mul_eq_one_comm.mp (hA x)

/-- On a compact manifold the rotation, by the matrix of `e'` in `e`, of a function of triples
which is square integrable for the volume of `e` is square integrable for the volume of `e'`. -/
theorem memLp_rotTriple_frameMatrix [T2Space M] [CompactSpace M]
    (he : IsLocalFrameOn I E ∞ e univ) (he' : IsLocalFrameOn I E ∞ e' univ)
    {f : M → ℍ[ℝ] × (Fin 3 → ℝ) × ℝ} (hf : MemLp f 2 (frameVolume e)) :
    MemLp (fun x => rotTriple (frameMatrix he e' x) (f x)) 2 (frameVolume e') := by
  have h1 : MemLp (fun x => rotTriple (frameMatrix he e' x) (f x)) 2 (frameVolume e) := by
    have h2 : (fun x => rotTriple (frameMatrix he e' x) (f x)) = fun x => rotTripleConst (f x)
        + ∑ i, ∑ j, frameMatrix he e' x i j • rotTripleEntry i j (f x) :=
      funext fun x => rotTriple_eq_sum _ _
    rw [h2]
    refine (rotTripleConst.comp_memLp' hf).add ?_
    refine memLp_finsetSum _ fun i _ => memLp_finsetSum _ fun j _ => ?_
    exact MemFrameL2Sobolev.smul_of_contMDiff (he := he) (k := 0)
      (contMDiff_frameMatrix he he' i j) ((rotTripleEntry i j).comp_memLp' hf)
  exact MemFrameL2Sobolev.of_frames he he' (k := 0) h1

/-- The rotation of classes of triples modulo equality almost everywhere, from the classes for
the volume of `e` to the classes for the volume of `e'` (the two volumes have the same sets of
measure zero): the class of `g` goes to the class of `x ↦ rotTriple (A x) (g x)`, with `A` the
matrix of `e'` in `e`. -/
def rotGerm [T2Space M] [SigmaCompactSpace M] (he : IsLocalFrameOn I E ∞ e univ)
    (he' : IsLocalFrameOn I E ∞ e' univ) :
    (ae (frameVolume e)).Germ (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) →ₗ[ℝ]
      (ae (frameVolume e')).Germ (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) where
  toFun g := Germ.map₂ (fun (A : Matrix (Fin 3) (Fin 3) ℝ) v => rotTriple A v)
    ((fun x => frameMatrix he e' x : M → Matrix (Fin 3) (Fin 3) ℝ) :
      (ae (frameVolume e')).Germ (Matrix (Fin 3) (Fin 3) ℝ))
    (g.compTendsto id (frameVolume_absolutelyContinuous_of_frames he he').ae_le)
  map_add' g g' := by
    refine Germ.inductionOn₂ g g' fun f f' => ?_
    exact congrArg (Germ.ofFun (l := ae (frameVolume e')))
      (funext fun x => rotTriple_add (frameMatrix he e' x) (f x) (f' x))
  map_smul' c g := by
    refine Germ.inductionOn g fun f => ?_
    exact congrArg (Germ.ofFun (l := ae (frameVolume e')))
      (funext fun x => rotTriple_smul (frameMatrix he e' x) c (f x))

/-- The rotation of the class of a function of triples is the class of the rotated function. -/
theorem rotGerm_coe [T2Space M] [SigmaCompactSpace M] (he : IsLocalFrameOn I E ∞ e univ)
    (he' : IsLocalFrameOn I E ∞ e' univ) (f : M → ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) :
    rotGerm he he' (f : (ae (frameVolume e)).Germ (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ)) =
      ((fun x => rotTriple (frameMatrix he e' x) (f x) : M → ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) :
        (ae (frameVolume e')).Germ (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ)) :=
  rfl

/-- For two frames which differ by an orthogonal matrix at every point, rotating a class of
triples from `e` to `e'` and back gives the class. -/
theorem rotGerm_rotGerm [T2Space M] [SigmaCompactSpace M] (he : IsLocalFrameOn I E ∞ e univ)
    (he' : IsLocalFrameOn I E ∞ e' univ)
    (hA : ∀ x, frameMatrix he e' x * (frameMatrix he e' x)ᵀ = 1)
    (g : (ae (frameVolume e)).Germ (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ)) :
    rotGerm he' he (rotGerm he he' g) = g := by
  refine Germ.inductionOn g fun f => ?_
  rw [rotGerm_coe, rotGerm_coe]
  apply Germ.coe_eq.mpr
  refine Eventually.of_forall fun x => ?_
  change rotTriple (frameMatrix he' e x) (rotTriple (frameMatrix he e' x) (f x)) = f x
  rw [frameMatrix_eq_transpose he he' (hA x), rotTriple_rotTriple, mul_eq_one_comm.mp (hA x),
    rotTriple_one]

/-- The rotation of classes of triples is a linear equivalence, for two frames which differ by
an orthogonal matrix at every point: the rotation back is its inverse. -/
theorem exists_linearEquiv_rotGerm [T2Space M] [SigmaCompactSpace M]
    (he : IsLocalFrameOn I E ∞ e univ) (he' : IsLocalFrameOn I E ∞ e' univ)
    (hA : ∀ x, frameMatrix he e' x * (frameMatrix he e' x)ᵀ = 1) :
    ∃ U : (ae (frameVolume e)).Germ (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) ≃ₗ[ℝ]
        (ae (frameVolume e')).Germ (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ),
      (U : _ →ₗ[ℝ] _) = rotGerm he he' :=
  ⟨LinearEquiv.ofLinearMap (rotGerm he he') (rotGerm he' he)
    (LinearMap.ext fun g =>
      rotGerm_rotGerm he' he (frameMatrix_mul_transpose_symm he he' hA) g)
    (LinearMap.ext fun g => rotGerm_rotGerm he he' hA g), rfl⟩

/-- The actions on the quaternions of two matrices with product one are inverse to each
other. -/
theorem rotQ_rotQ_of_mul_eq_one {A B : Matrix (Fin 3) (Fin 3) ℝ} (h : A * B = 1) (q : ℍ[ℝ]) :
    rotQ A (rotQ B q) = q := by
  have h1 : A *ᵥ imVec (rotQ B q) = imVec q := by
    rw [imVec_rotQ, Matrix.mulVec_mulVec, h, Matrix.one_mulVec]
  have h2 : ∀ i, (A *ᵥ imVec (rotQ B q)) i = imVec q i := fun i => congrFun h1 i
  exact Quaternion.ext _ _ rfl (h2 0) (h2 1) (h2 2)

/-- The rotations of triples by two matrices with product one are inverse to each other. -/
theorem rotTriple_rotTriple_of_mul_eq_one {A B : Matrix (Fin 3) (Fin 3) ℝ} (h : A * B = 1)
    (v : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) : rotTriple A (rotTriple B v) = v := by
  unfold rotTriple
  refine Prod.ext (rotQ_rotQ_of_mul_eq_one h v.1) (Prod.ext ?_ rfl)
  show A *ᵥ (B *ᵥ v.2.1) = v.2.1
  rw [Matrix.mulVec_mulVec, h, Matrix.one_mulVec]

end SeibergWitten
