/-
A closed manifold inside the open unit cube, with a retraction and the fields along it.
-/
import Canon.Lemmas.Parabolic.Ambient
import Canon.Lemmas.Riemannian.CurvatureNaturality

/-!
# Ambient data of a closed manifold

* `Riemannian.Ambient n d M`: an embedding `emb` of `M` in the open unit cube of `ℝᵈ`, a smooth
  retraction `retr` of an open neighbourhood and a cut-off equal to one near the image.
* `Riemannian.Ambient.exists_ambient`: every nonempty closed manifold has such data.
* `Riemannian.Ambient.coord`, `Riemannian.Ambient.lift`: the embedding read in a chart, and the
  derivative of the retraction read in a chart on the standard basis of `ℝᵈ`; with `D` the
  derivative of `coord` one has `∑ c, (D v)_c • lift c = v` (`sum_smul_lift`), so that the fields
  `D (lift c)` span the tangent spaces and no inverse metric is needed to decompose a vector.
* `Riemannian.Ambient.projField`: the periodic vector fields which at the image of `M` are
  `D (lift c)`.
-/

open scoped Manifold ContDiff Topology
open Set Filter

set_option maxSynthPendingDepth 3

noncomputable section

namespace Riemannian

/-- A closed manifold inside the open unit cube of `ℝᵈ`, a smooth retraction and a cut-off. -/
structure Ambient (n d : ℕ) (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] where
  /-- The embedding. -/
  emb : M → Fin d → ℝ
  /-- The neighbourhood of the retraction. -/
  nhd : Set (Fin d → ℝ)
  /-- The retraction. -/
  retr : (Fin d → ℝ) → M
  /-- The cut-off. -/
  cutoff : (Fin d → ℝ) → ℝ
  contMDiff_emb : ContMDiff (𝓡 n) 𝓘(ℝ, Fin d → ℝ) ∞ emb
  isOpen_nhd : IsOpen nhd
  nhd_subset : nhd ⊆ Parabolic.openCube d
  contMDiffOn_retr : ContMDiffOn 𝓘(ℝ, Fin d → ℝ) (𝓡 n) ∞ retr nhd
  emb_mem : ∀ x, emb x ∈ nhd
  retr_emb : ∀ x, retr (emb x) = x
  contDiff_cutoff : ContDiff ℝ ∞ cutoff
  tsupport_cutoff : tsupport cutoff ⊆ nhd
  cutoff_eventually : ∀ x, ∀ᶠ z in 𝓝 (emb x), cutoff z = 1

namespace Ambient

variable {n d : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]

/-- **Every nonempty closed manifold has ambient data.** -/
theorem exists_ambient [CompactSpace M] [T2Space M] [Nonempty M] :
    ∃ d, Nonempty (Ambient n d M) := by
  obtain ⟨N, ι, U, r, χ, hι, hU, hUc, hr, hmem, hinv, hχ, hχU, hχ1⟩ :=
    Parabolic.exists_cubeEmbedding (n := n) (M := M)
  exact ⟨N, ⟨⟨ι, U, r, χ, hι, hU, hUc, hr, hmem, hinv, hχ, hχU, hχ1⟩⟩⟩

variable (A : Ambient n d M) {e e' : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))}
  {y : EuclideanSpace ℝ (Fin n)} {x : M}

/-- The embedding read in a chart. -/
def coord (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))) :
    EuclideanSpace ℝ (Fin n) → Fin d → ℝ :=
  A.emb ∘ e.symm

/-- The retraction read in a chart. -/
def retrCoord (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))) :
    (Fin d → ℝ) → EuclideanSpace ℝ (Fin n) :=
  e ∘ A.retr

/-- The derivative of the retraction at the point with coordinates `y`, on the `c`-th basis
vector of `ℝᵈ`. -/
def lift (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))) (y : EuclideanSpace ℝ (Fin n))
    (c : Fin d) : EuclideanSpace ℝ (Fin n) :=
  fderiv ℝ (A.retrCoord e) (A.coord e y) (Pi.single c 1)

/-- The embedding in a chart of the atlas is smooth. -/
theorem contDiffOn_coord (he : e ∈ atlas (EuclideanSpace ℝ (Fin n)) M) :
    ContDiffOn ℝ ∞ (A.coord e) e.target :=
  contMDiffOn_iff_contDiffOn.1 (A.contMDiff_emb.comp_contMDiffOn
    (contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas he)))

omit [IsManifold (𝓡 n) ∞ M] in
/-- The set on which the retraction has its values in the domain of a chart is open. -/
theorem isOpen_retrDomain (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))) :
    IsOpen (A.nhd ∩ A.retr ⁻¹' e.source) :=
  A.contMDiffOn_retr.continuousOn.isOpen_inter_preimage A.isOpen_nhd e.open_source

/-- The retraction in a chart of the atlas is smooth. -/
theorem contDiffOn_retrCoord (he : e ∈ atlas (EuclideanSpace ℝ (Fin n)) M) :
    ContDiffOn ℝ ∞ (A.retrCoord e) (A.nhd ∩ A.retr ⁻¹' e.source) :=
  contMDiffOn_iff_contDiffOn.1 ((contMDiffOn_of_mem_maximalAtlas
    (IsManifold.subset_maximalAtlas he)).comp (A.contMDiffOn_retr.mono inter_subset_left)
      fun _ hz => hz.2)

omit [IsManifold (𝓡 n) ∞ M] in
/-- The point with coordinates `y` is in the domain of the retraction read in the chart. -/
theorem coord_mem_retrDomain (hy : y ∈ e.target) :
    A.coord e y ∈ A.nhd ∩ A.retr ⁻¹' e.source :=
  ⟨A.emb_mem _, by simpa [coord, A.retr_emb] using e.map_target hy⟩

/-- The retraction in a chart is differentiable at the image of the chart. -/
theorem differentiableAt_retrCoord (he : e ∈ atlas (EuclideanSpace ℝ (Fin n)) M)
    (hy : y ∈ e.target) : DifferentiableAt ℝ (A.retrCoord e) (A.coord e y) :=
  ((A.contDiffOn_retrCoord he).contDiffAt
    ((A.isOpen_retrDomain e).mem_nhds (A.coord_mem_retrDomain hy))).differentiableAt (by simp)

omit [IsManifold (𝓡 n) ∞ M] in
/-- The retraction undoes the embedding. -/
theorem retrCoord_coord (hy : y ∈ e.target) : A.retrCoord e (A.coord e y) = y := by
  simp [retrCoord, coord, A.retr_emb, e.right_inv hy]

/-- The derivative of the retraction is left inverse to that of the embedding. -/
theorem fderiv_retrCoord_fderiv_coord (he : e ∈ atlas (EuclideanSpace ℝ (Fin n)) M)
    (hy : y ∈ e.target) (v : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (A.retrCoord e) (A.coord e y) (fderiv ℝ (A.coord e) y v) = v := by
  have hd : DifferentiableAt ℝ (A.coord e) y :=
    ((A.contDiffOn_coord he).contDiffAt (e.open_target.mem_nhds hy)).differentiableAt (by simp)
  have h := fderiv_comp y (A.differentiableAt_retrCoord he hy) hd
  have e1 : A.retrCoord e ∘ A.coord e =ᶠ[𝓝 y] id :=
    (e.open_target.eventually_mem hy).mono fun z hz => A.retrCoord_coord hz
  rw [e1.fderiv_eq, fderiv_id] at h
  exact congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) => L v) h.symm

/-- **Every tangent vector is the combination of the lifts with the coordinates of its image as
coefficients.** -/
theorem sum_smul_lift (he : e ∈ atlas (EuclideanSpace ℝ (Fin n)) M) (hy : y ∈ e.target)
    (v : EuclideanSpace ℝ (Fin n)) :
    ∑ c, fderiv ℝ (A.coord e) y v c • A.lift e y c = v := by
  conv_rhs => rw [← A.fderiv_retrCoord_fderiv_coord he hy v,
    pi_eq_sum_univ' (fderiv ℝ (A.coord e) y v)]
  simp [lift, map_sum, map_smul]

/-- The embedding is an immersion. -/
theorem injective_fderiv_coord (he : e ∈ atlas (EuclideanSpace ℝ (Fin n)) M) (hy : y ∈ e.target) :
    Function.Injective (fderiv ℝ (A.coord e) y) :=
  Function.LeftInverse.injective (g := fderiv ℝ (A.retrCoord e) (A.coord e y))
    (A.fderiv_retrCoord_fderiv_coord he hy)

/-- The lifts are smooth in the point. -/
theorem contDiffOn_lift (he : e ∈ atlas (EuclideanSpace ℝ (Fin n)) M) (c : Fin d) :
    ContDiffOn ℝ ∞ (fun y => A.lift e y c) e.target :=
  (((A.contDiffOn_retrCoord he).fderiv_of_isOpen (A.isOpen_retrDomain e)
    (m := ∞) (by simp)).comp (A.contDiffOn_coord he) fun _ hz => A.coord_mem_retrDomain hz).clm_apply
      contDiffOn_const

omit [IsManifold (𝓡 n) ∞ M] in
/-- The embeddings read in two charts differ by the transition map. -/
theorem coord_eventuallyEq (hy : y ∈ e.target) (hy' : e.symm y ∈ e'.source) :
    A.coord e =ᶠ[𝓝 y] A.coord e' ∘ (e' ∘ e.symm) := by
  filter_upwards [(e.symm.continuousAt (by simpa using hy)).preimage_mem_nhds
    (e'.open_source.mem_nhds hy')] with z hz
  simp [coord, e'.left_inv hz]

/-- The derivatives of the embedding read in two charts. -/
theorem fderiv_coord_transition (he : e ∈ atlas (EuclideanSpace ℝ (Fin n)) M)
    (he' : e' ∈ atlas (EuclideanSpace ℝ (Fin n)) M) (hy : y ∈ e.target)
    (hy' : e.symm y ∈ e'.source) (v : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (A.coord e) y v =
      fderiv ℝ (A.coord e') (e' (e.symm y)) (fderiv ℝ (e' ∘ e.symm) y v) := by
  rw [(A.coord_eventuallyEq hy hy').fderiv_eq, fderiv_comp y
    (((A.contDiffOn_coord he').contDiffAt (e'.open_target.mem_nhds (e'.map_source hy'))
      ).differentiableAt (by simp))
    ((contDiffAt_transition he he' hy hy').differentiableAt (by simp))]
  rfl

/-- The lifts read in two charts. -/
theorem fderiv_transition_lift (he : e ∈ atlas (EuclideanSpace ℝ (Fin n)) M)
    (he' : e' ∈ atlas (EuclideanSpace ℝ (Fin n)) M) (hy : y ∈ e.target)
    (hy' : e.symm y ∈ e'.source) (c : Fin d) :
    fderiv ℝ (e' ∘ e.symm) y (A.lift e y c) = A.lift e' (e' (e.symm y)) c := by
  have hτ : DifferentiableAt ℝ (e' ∘ e.symm) (A.retrCoord e (A.coord e y)) := by
    rw [A.retrCoord_coord hy]
    exact (contDiffAt_transition he he' hy hy').differentiableAt (by simp)
  have hev : A.retrCoord e' =ᶠ[𝓝 (A.coord e y)] (e' ∘ e.symm) ∘ A.retrCoord e := by
    filter_upwards [(A.isOpen_retrDomain e).mem_nhds (A.coord_mem_retrDomain hy)] with z hz
    simp [retrCoord, e.left_inv hz.2]
  have h1 : A.coord e' (e' (e.symm y)) = A.coord e y := by
    simp [coord, e'.left_inv hy']
  rw [lift, lift, h1, hev.fderiv_eq, fderiv_comp _ hτ (A.differentiableAt_retrCoord he hy),
    A.retrCoord_coord hy]
  rfl

/-! ### The fields on the torus -/

/-- The derivative of `emb ∘ retr` applied to the `c`-th basis vector, cut off. -/
def rawField (c p : Fin d) : (Fin d → ℝ) → ℝ :=
  fun z => A.cutoff z * fderiv ℝ (A.emb ∘ A.retr) z (Pi.single c 1) p

/-- The periodic vector fields which on the image of the manifold are the images of the lifts. -/
def projField (c : Fin d) : (Fin d → ℝ) → Fin d → ℝ :=
  fun z p => Parabolic.periodize (A.rawField c p) z

omit [IsManifold (𝓡 n) ∞ M] in
/-- The supports of the raw fields lie in the open cube. -/
theorem tsupport_rawField_subset (c p : Fin d) :
    tsupport (A.rawField c p) ⊆ Parabolic.openCube d :=
  tsupport_mul_subset_left.trans (A.tsupport_cutoff.trans A.nhd_subset)

omit [IsManifold (𝓡 n) ∞ M] in
/-- The composite of retraction and embedding is smooth. -/
theorem contDiffOn_emb_retr : ContDiffOn ℝ ∞ (A.emb ∘ A.retr) A.nhd :=
  contMDiffOn_iff_contDiffOn.1 (A.contMDiff_emb.comp_contMDiffOn A.contMDiffOn_retr)

omit [IsManifold (𝓡 n) ∞ M] in
/-- A function times the cut-off is smooth once the function is smooth on the neighbourhood. -/
theorem contDiff_cutoff_mul {f : (Fin d → ℝ) → ℝ} (hf : ContDiffOn ℝ ∞ f A.nhd) :
    ContDiff ℝ ∞ fun z => A.cutoff z * f z := by
  refine contDiff_iff_contDiffAt.2 fun z => ?_
  by_cases hz : z ∈ A.nhd
  · exact A.contDiff_cutoff.contDiffAt.mul (hf.contDiffAt (A.isOpen_nhd.mem_nhds hz))
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [notMem_tsupport_iff_eventuallyEq.1 fun h => hz (A.tsupport_cutoff h)] with w hw
    simp [hw]

omit [IsManifold (𝓡 n) ∞ M] in
/-- The fields are smooth. -/
theorem contDiff_projField (c : Fin d) : ContDiff ℝ ∞ (A.projField c) :=
  contDiff_pi.2 fun p => Parabolic.contDiff_periodize (A.tsupport_rawField_subset c p)
    (A.contDiff_cutoff_mul (contDiffOn_pi.1
      ((A.contDiffOn_emb_retr.fderiv_of_isOpen A.isOpen_nhd (m := ∞) (by simp)).clm_apply
        contDiffOn_const) p))

omit [IsManifold (𝓡 n) ∞ M] in
/-- The fields are periodic. -/
theorem projField_periodic (c : Fin d) (z : Fin d → ℝ) (p : Fin d) :
    A.projField c (z + Pi.single p 1) = A.projField c z :=
  funext fun q => Parabolic.isPeriodic_periodize (A.rawField c q) z p

/-- On the image of the manifold the fields are the images of the lifts. -/
theorem projField_coord (he : e ∈ atlas (EuclideanSpace ℝ (Fin n)) M) (hy : y ∈ e.target)
    (c : Fin d) : A.projField c (A.coord e y) = fderiv ℝ (A.coord e) y (A.lift e y c) := by
  have hev : A.emb ∘ A.retr =ᶠ[𝓝 (A.coord e y)] A.coord e ∘ A.retrCoord e := by
    filter_upwards [(A.isOpen_retrDomain e).mem_nhds (A.coord_mem_retrDomain hy)] with z hz
    simp [coord, retrCoord, e.left_inv hz.2]
  have hd : DifferentiableAt ℝ (A.coord e) (A.retrCoord e (A.coord e y)) := by
    rw [A.retrCoord_coord hy]
    exact ((A.contDiffOn_coord he).contDiffAt (e.open_target.mem_nhds hy)).differentiableAt
      (by simp)
  funext p
  rw [projField, Parabolic.periodize_of_mem_openCube (show A.coord e y ∈ Parabolic.openCube d from
      A.nhd_subset (A.emb_mem _)), rawField,
    show A.cutoff (A.coord e y) = 1 from (A.cutoff_eventually (e.symm y)).self_of_nhds, one_mul, hev.fderiv_eq,
    fderiv_comp _ hd (A.differentiableAt_retrCoord he hy), A.retrCoord_coord hy]
  rfl

omit [IsManifold (𝓡 n) ∞ M] in
/-- The cut-off is one on the image. -/
theorem cutoff_emb (x : M) : A.cutoff (A.emb x) = 1 :=
  (A.cutoff_eventually x).self_of_nhds

end Ambient

end Riemannian
