import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.FrameGroup

/-!
# Frames relative to a field of frames

A frame over the foot of another is a positive matrix times it, continuously. So along a field of
frames on a space the class of a closed curve of frames is that of its matrices plus that of the
curve of the field, and the monodromy of a spin structure is the parity of the matrices plus a
homomorphism on the first homology of the space.

## Main results

* `Canon.PositiveFrames.combine_ratio`
* `Canon.ManifoldSpinStructure.monodromy_combine`
-/

noncomputable section

open Module Set Bundle
open scoped Manifold ContDiff Topology

namespace Canon

open SpinBall (PosMatrix turnMatrix matrixParity)
open Skein.FrameParity (E3)

variable {M : Type} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]
  {o : ManifoldOrientation (𝓡 3) M} {X : Type} [TopologicalSpace X]

/-- The components of a tangent vector in the preferred chart at its foot. -/
def vectorComponents (v : TangentBundle (𝓡 3) M) : E3 := v.2

omit [IsManifold (𝓡 3) ∞ M] in
@[simp] lemma vectorComponents_mk (x : M) (w : E3) :
    vectorComponents (⟨x, w⟩ : TangentBundle (𝓡 3) M) = w := rfl

/-- The matrix of the components of three tangent vectors, one in each row. -/
def componentsMatrix (e : Fin 3 → TangentBundle (𝓡 3) M) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => vectorComponents (e i) j

/-- The combinations of three tangent vectors by the rows of a matrix. -/
def combineVectors (A : Matrix (Fin 3) (Fin 3) ℝ) (e : Fin 3 → TangentBundle (𝓡 3) M) :
    Fin 3 → TangentBundle (𝓡 3) M :=
  fun i => ⟨(e i).proj, (∑ j, A i j • vectorComponents (e j) : E3)⟩

omit [IsManifold (𝓡 3) ∞ M] in
@[simp] lemma combineVectors_proj (A : Matrix (Fin 3) (Fin 3) ℝ)
    (e : Fin 3 → TangentBundle (𝓡 3) M) (i : Fin 3) :
    (combineVectors A e i).proj = (e i).proj := rfl

omit [IsManifold (𝓡 3) ∞ M] in
lemma componentsMatrix_combineVectors (A : Matrix (Fin 3) (Fin 3) ℝ)
    (e : Fin 3 → TangentBundle (𝓡 3) M) :
    componentsMatrix (combineVectors A e) = A * componentsMatrix e := by
  ext i k
  simp [componentsMatrix, combineVectors, Matrix.mul_apply]

omit [IsManifold (𝓡 3) ∞ M] in
lemma eq_of_componentsMatrix_eq {e f : Fin 3 → TangentBundle (𝓡 3) M}
    (hp : ∀ i, (e i).proj = (f i).proj) (h : componentsMatrix e = componentsMatrix f) : e = f :=
  funext fun i => TotalSpace.ext (hp i)
    (heq_of_eq (show vectorComponents (e i) = vectorComponents (f i) from
      PiLp.ext fun j => congrFun (congrFun h i) j))

/-- The sign of the determinant of the components decides whether a frame is positive. -/
theorem exists_isPositiveFrame_iff_det (o : ManifoldOrientation (𝓡 3) M) (x : M) :
    ∃ c : ℝ, ∀ v : Fin 3 → E3, IsPositiveFrame (o.orient x)
      (fun i => v (Fin.cast finrank_euclideanSpace_fin i)) ↔
        0 < c * (Matrix.det fun i j => v i j) := by
  obtain ⟨f, hf, hfo⟩ : ∃ f hf, rayOfNeZero ℝ f hf = o.orient x := by
    induction o.orient x using Module.Ray.ind with | h f hf => exact ⟨f, hf, rfl⟩
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.reindex
    (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm)
  refine ⟨f b, fun v => ?_⟩
  rw [← hfo, isPositiveFrame_rayOfNeZero]
  conv_lhs => rw [f.eq_smul_basis_det b]
  rw [AlternatingMap.smul_apply, smul_eq_mul, Basis.det_reindex, Basis.det_apply,
    ← Matrix.det_transpose]
  refine iff_of_eq (congrArg (fun d => 0 < f b * Matrix.det d) ?_)
  ext i j
  simp [Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply]

namespace PositiveFrames

/-- The vectors of a frame have one foot. -/
lemma proj_eq (e : PositiveFrames o 3) (i : Fin 3) : (e.1 i).proj = PositiveFrames.foot o 3 e := by
  obtain ⟨x, -, hx, -⟩ := e.2
  exact (hx i).trans (hx 0).symm

/-- Two frames with one foot have one sign. -/
lemma det_componentsMatrix (e f : PositiveFrames o 3)
    (h : PositiveFrames.foot o 3 e = PositiveFrames.foot o 3 f) :
    0 < (componentsMatrix e.1).det * (componentsMatrix f.1).det := by
  obtain ⟨x, _, hx, he⟩ := e.2
  obtain ⟨y, _, hy, hf⟩ := f.2
  unfold componentsMatrix
  obtain rfl : x = y := ((hx 0).symm.trans h).trans (hy 0)
  obtain ⟨c, hc⟩ := exists_isPositiveFrame_iff_det o x
  have h1 := (hc fun i => vectorComponents (e.1 i)).1 he
  have h2 := (hc fun i => vectorComponents (f.1 i)).1 hf
  have hc0 : c ≠ 0 := fun hc0 => by simp [hc0] at h1
  have : 0 < c * c * ((componentsMatrix e.1).det * (componentsMatrix f.1).det) := by
    have := mul_pos h1 h2
    unfold componentsMatrix
    linarith [show c * c * ((Matrix.det fun i j => vectorComponents (e.1 i) j) *
      (Matrix.det fun i j => vectorComponents (f.1 i) j)) =
      (c * Matrix.det fun i j => vectorComponents (e.1 i) j) *
        (c * Matrix.det fun i j => vectorComponents (f.1 i) j) by ring]
  exact pos_of_mul_pos_right this (mul_self_nonneg c)

/-- A positive matrix times a positive frame. -/
def combine (A : PosMatrix) (e : PositiveFrames o 3) : PositiveFrames o 3 :=
  ⟨combineVectors A.1 e.1, by
    obtain ⟨x, h, hx, he⟩ := e.2
    refine ⟨x, h, hx, ?_⟩
    obtain ⟨c, hc⟩ := exists_isPositiveFrame_iff_det o x
    refine (hc fun i => vectorComponents (combineVectors A.1 e.1 i)).2 ?_
    show 0 < c * (componentsMatrix (combineVectors A.1 e.1)).det
    have h1 : 0 < c * (componentsMatrix e.1).det := (hc fun i => vectorComponents (e.1 i)).1 he
    rw [componentsMatrix_combineVectors, Matrix.det_mul, mul_left_comm]
    exact mul_pos A.2 h1⟩

@[simp] lemma foot_combine (A : PosMatrix) (e : PositiveFrames o 3) :
    PositiveFrames.foot o 3 (combine A e) = PositiveFrames.foot o 3 e := rfl

/-- The matrix that carries one frame to another with the same foot. -/
def ratio (e f : PositiveFrames o 3) (h : PositiveFrames.foot o 3 e = PositiveFrames.foot o 3 f) :
    PosMatrix :=
  ⟨componentsMatrix f.1 * (componentsMatrix e.1)⁻¹, by
    have hd := det_componentsMatrix e f h
    have he : (componentsMatrix e.1).det ≠ 0 := fun h0 => by simp [h0] at hd
    rw [Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
    have : (componentsMatrix f.1).det * (componentsMatrix e.1).det⁻¹ =
        (componentsMatrix e.1).det * (componentsMatrix f.1).det /
          ((componentsMatrix e.1).det * (componentsMatrix e.1).det) := by field_simp
    rw [this]
    exact div_pos hd (mul_self_pos.2 he)⟩

lemma componentsMatrix_det_ne (e : PositiveFrames o 3) : (componentsMatrix e.1).det ≠ 0 :=
  fun h0 => by simpa [h0] using det_componentsMatrix e e rfl

/-- The ratio carries the first frame to the second. -/
theorem combine_ratio (e f : PositiveFrames o 3)
    (h : PositiveFrames.foot o 3 e = PositiveFrames.foot o 3 f) : combine (ratio e f h) e = f := by
  refine Subtype.ext (eq_of_componentsMatrix_eq (fun i => ?_) ?_)
  · exact (proj_eq e i).trans (h.trans (proj_eq f i).symm)
  · show componentsMatrix (combineVectors _ _) = _
    rw [componentsMatrix_combineVectors]
    exact Matrix.nonsing_inv_mul_cancel_right _ _ (componentsMatrix_det_ne e).isUnit

/-- The unit matrix changes no frame. -/
theorem combine_one (e : PositiveFrames o 3) : combine ⟨1, by simp⟩ e = e :=
  Subtype.ext (eq_of_componentsMatrix_eq (fun _ => rfl)
    ((componentsMatrix_combineVectors _ _).trans (Matrix.one_mul _)))

/-- A matrix times a frame varies continuously. -/
theorem continuous_combine {A : X → PosMatrix} {e : X → PositiveFrames o 3} (hA : Continuous A)
    (he : Continuous e) : Continuous fun x => combine (A x) (e x) := by
  refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
  refine continuous_iff_continuousAt.2 fun p₀ => ?_
  have hv : ∀ j, ContinuousAt (fun p => (e p).1 j) p₀ := fun j =>
    ((continuous_apply j).comp (continuous_subtype_val.comp he)).continuousAt
  refine (FiberBundle.continuousAt_totalSpace E3 _).2
    ⟨((FiberBundle.continuousAt_totalSpace E3 _).1 (hv i)).1, ?_⟩
  set T := trivializationAt E3 (TangentSpace (𝓡 3)) ((e p₀).1 i).proj
  have hT : ∀ j, ContinuousAt (fun p => (T ((e p).1 j)).2) p₀ := fun j => by
    have := ((FiberBundle.continuousAt_totalSpace E3 _).1 (hv j)).2
    rwa [show ((e p₀).1 j).proj = ((e p₀).1 i).proj from
      (proj_eq _ j).trans (proj_eq _ i).symm] at this
  have hA' : Continuous fun p => (A p).1 := continuous_subtype_val.comp hA
  have hsum : ContinuousAt (fun p => ∑ j, (A p).1 i j • (T ((e p).1 j)).2) p₀ :=
    tendsto_finsetSum _ fun j _ =>
      (hA'.matrix_elem i j).continuousAt.smul (hT j)
  refine hsum.congr ?_
  filter_upwards [((FiberBundle.continuousAt_totalSpace E3 _).1 (hv i)).1.preimage_mem_nhds
    (T.open_baseSet.mem_nhds (mem_baseSet_trivializationAt E3 (TangentSpace (𝓡 3)) _))] with p hp
  have hl := T.linear ℝ hp
  have hfeet : ∀ j, (e p).1 j =
      (⟨((e p).1 i).proj, vectorComponents ((e p).1 j)⟩ : TangentBundle (𝓡 3) M) :=
    fun j => TotalSpace.ext ((proj_eq _ j).trans (proj_eq _ i).symm) (heq_of_eq rfl)
  symm
  show (hl.mk' _) (∑ j, (A p).1 i j • vectorComponents ((e p).1 j)) = _
  refine (_root_.map_sum (hl.mk' _) _ _).trans ?_
  exact Finset.sum_congr rfl fun j _ => (map_smul (hl.mk' _) _ _).trans
    (congrArg ((A p).1 i j • ·) (congrArg (fun v => (T v).2) (hfeet j).symm))

set_option maxHeartbeats 800000 in
/-- The ratio of two frames varies continuously. -/
theorem continuous_ratio {e f : X → PositiveFrames o 3} (he : Continuous e) (hf : Continuous f)
    (h : ∀ x, PositiveFrames.foot o 3 (e x) = PositiveFrames.foot o 3 (f x)) :
    Continuous fun x => ratio (e x) (f x) (h x) := by
  refine Continuous.subtype_mk (continuous_iff_continuousAt.2 fun p₀ => ?_) _
  set x₀ := PositiveFrames.foot o 3 (e p₀)
  set T := trivializationAt E3 (TangentSpace (𝓡 3)) x₀
  let R : (X → PositiveFrames o 3) → X → Matrix (Fin 3) (Fin 3) ℝ :=
    fun g p k l => (T ((g p).1 k)).2 l
  have hR : ∀ g : X → PositiveFrames o 3, Continuous g →
      PositiveFrames.foot o 3 (g p₀) = x₀ → ContinuousAt (R g) p₀ := fun g hg hx =>
    continuousAt_pi.2 fun k => continuousAt_pi.2 fun l => by
      have := ((FiberBundle.continuousAt_totalSpace E3 _).1
        (((continuous_apply k).comp (continuous_subtype_val.comp hg)).continuousAt (x := p₀))).2
      rw [show ((fun p : Fin 3 → TangentBundle (𝓡 3) M => p k) ∘ Subtype.val ∘ g) p₀ = (g p₀).1 k
        from rfl, show (((g p₀).1 k).proj) = x₀ from (proj_eq _ k).trans hx] at this
      exact (PiLp.continuous_apply 2 _ l).continuousAt.comp this
  have hself : ∀ v : TangentBundle (𝓡 3) M, v.proj = x₀ → (T v).2 = v.2 := by
    rintro ⟨y, w⟩ hv
    change y = x₀ at hv
    subst hv
    exact tangentCoordChange_self (mem_extChartAt_source _)
  have hRe : R e p₀ = componentsMatrix (e p₀).1 := by
    funext k l
    show (T ((e p₀).1 k)).2 l = _
    rw [hself _ (proj_eq _ k)]
    rfl
  have hdet : ContinuousAt (fun p => (R e p).det) p₀ :=
    (continuous_id.matrix_det).continuousAt.comp (hR e he rfl)
  have hd0 : (R e p₀).det ≠ 0 := by rw [hRe]; exact componentsMatrix_det_ne _
  have hinv : ContinuousAt (fun p => R f p * (R e p)⁻¹) p₀ :=
    (continuous_fst.matrix_mul continuous_snd).continuousAt.comp
      ((hR f hf (h p₀).symm).prodMk ((continuousAt_matrix_inv _ (by
        rw [Ring.inverse_eq_inv']
        exact continuousAt_inv₀ hd0)).comp (hR e he rfl)))
  refine hinv.congr ?_
  have hfoot : ContinuousAt (fun p => PositiveFrames.foot o 3 (e p)) p₀ :=
    ((PositiveFrames.foot o 3).continuous.comp he).continuousAt
  filter_upwards [hfoot.preimage_mem_nhds
    (T.open_baseSet.mem_nhds (mem_baseSet_trivializationAt E3 (TangentSpace (𝓡 3)) x₀)),
    hdet.eventually_ne hd0] with p hp hpd
  have hl := T.linear ℝ hp
  set A := ratio (e p) (f p) (h p)
  have hAf : R f p = A.1 * R e p := by
    funext k l
    show (T ((f p).1 k)).2 l = _
    conv_lhs => rw [← combine_ratio (e p) (f p) (h p)]
    show ((T ⟨((e p).1 k).proj, _⟩).2) l = _
    rw [proj_eq]
    have := _root_.map_sum (hl.mk' _) (fun j => A.1 k j • vectorComponents ((e p).1 j))
      Finset.univ
    refine (congrArg (fun v : E3 => v l) this).trans ?_
    simp only [WithLp.ofLp_sum, Finset.sum_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun j _ => (congrArg (fun v : E3 => v l)
      ((hl.mk' _).map_smul (A.1 k j) _)).trans (congrArg (A.1 k j * ·) ?_)
    exact congrArg (fun v => (T v).2 l) (TotalSpace.ext (proj_eq _ j).symm (heq_of_eq rfl) :
      (⟨PositiveFrames.foot o 3 (e p), vectorComponents ((e p).1 j)⟩ : TangentBundle (𝓡 3) M) =
        (e p).1 j)
  rw [hAf]
  exact Matrix.mul_nonsing_inv_cancel_right _ _ hpd.isUnit

/-- A positive matrix of frames times a curve of frames. -/
def combineMap (A : C(X, PosMatrix)) (e : C(X, PositiveFrames o 3)) :
    C(X, PositiveFrames o 3) :=
  ⟨fun x => combine (A x) (e x), continuous_combine A.continuous e.continuous⟩

/-- The matrices that carry one curve of frames to another with the same feet. -/
def ratioMap (e f : C(X, PositiveFrames o 3))
    (h : ∀ x, PositiveFrames.foot o 3 (e x) = PositiveFrames.foot o 3 (f x)) : C(X, PosMatrix) :=
  ⟨fun x => ratio (e x) (f x) (h x), continuous_ratio e.continuous f.continuous h⟩

@[simp] lemma combineMap_apply (A : C(X, PosMatrix)) (e : C(X, PositiveFrames o 3)) (x : X) :
    combineMap A e x = combine (A x) (e x) := rfl

private lemma sum_turnMatrix (t : ℝ) (v : Fin 3 → E3) (i : Fin 3) :
    ∑ j, (turnMatrix (Circle.exp t)).1 i j • v j =
      if i = 0 then Real.cos t • v 0 + Real.sin t • v 1
      else if i = 1 then -Real.sin t • v 0 + Real.cos t • v 1 else v i := by
  fin_cases i <;>
    simp [Fin.sum_univ_three, turnMatrix, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im]

/-- A frame turned by the full turn makes a full turn in a plane. -/
theorem isPlaneTurn_combine_turnMatrix (e : PositiveFrames o 3) :
    IsPlaneTurn (combineMap turnMatrix (ContinuousMap.const Circle e)) :=
  ⟨e, fun t i => ⟨rfl, sum_turnMatrix t (fun j => vectorComponents (e.1 j)) i⟩⟩

/-- A full turn in a plane is the full turn of its first frame. -/
theorem exists_eq_combine_of_isPlaneTurn {γ : C(Circle, PositiveFrames o 3)}
    (hγ : IsPlaneTurn γ) : ∃ e, γ = combineMap turnMatrix (ContinuousMap.const Circle e) := by
  obtain ⟨e, he⟩ := hγ
  refine ⟨e, ContinuousMap.ext fun z => ?_⟩
  obtain ⟨t, rfl⟩ := Circle.exp_surjective z
  exact Subtype.ext (funext fun i => TotalSpace.ext (he t i).1 (heq_of_eq ((he t i).2.trans
    (sum_turnMatrix t (fun j => vectorComponents (e.1 j)) i).symm)))

end PositiveFrames

/-- A homomorphism that is one on the turns has, on the frames of a field, the parity of the
matrices plus its value on the field. -/
theorem apply_combine_eq {Y : Type} [TopologicalSpace Y] (u : singularHomology 1 Y →+ ZMod 2)
    (G : C(X × PosMatrix, Y))
    (hu : ∀ x, u (closedCurveClass (G.comp ((ContinuousMap.const Circle x).prodMk turnMatrix))) = 1)
    (c : C(Circle, X)) (A : C(Circle, PosMatrix)) :
    u (closedCurveClass (G.comp (c.prodMk A))) = matrixParity (closedCurveClass A) +
      u (closedCurveClass (G.comp (c.prodMk (ContinuousMap.const _ ⟨1, by simp⟩)))) := by
  rw [closedCurveClass_comp_prodMk, map_add, add_comm]
  congr 1
  · let J : C(PosMatrix, Y) := G.comp ((ContinuousMap.const _ (c 1)).prodMk (ContinuousMap.id _))
    have hJ : u.comp (singularHomologyMap 1 J) = matrixParity := SpinBall.eq_matrixParity (by
      rw [AddMonoidHom.comp_apply, singularHomologyMap_closedCurveClass]
      exact hu (c 1))
    rw [← hJ, AddMonoidHom.comp_apply, singularHomologyMap_closedCurveClass]
    rfl
  · obtain ⟨p⟩ := PathConnectedSpace.joined (A 1) (⟨1, by simp⟩ : PosMatrix)
    refine congrArg u (closedCurveClass_eq_of_homotopic ?_)
    exact (ContinuousMap.Homotopic.refl G).comp ((ContinuousMap.Homotopic.refl c).prodMk
      ⟨⟨⟨fun y => p y.1, by fun_prop⟩, fun _ => p.source, fun _ => p.target⟩⟩)

open PositiveFrames in
/-- Along a field, the monodromy is the parity of the matrices plus that of the field. -/
theorem ManifoldSpinStructure.monodromy_combine (s : ManifoldSpinStructure o 3)
    (e : C(X, PositiveFrames o 3)) (c : C(Circle, X)) (A : C(Circle, PosMatrix)) :
    s.monodromy (closedCurveClass (combineMap A (e.comp c))) =
      matrixParity (closedCurveClass A) + s.monodromy (closedCurveClass (e.comp c)) := by
  let G : C(X × PosMatrix, PositiveFrames o 3) :=
    ⟨fun p => combine p.2 (e p.1), continuous_combine continuous_snd
      (e.continuous.comp continuous_fst)⟩
  refine (apply_combine_eq s.monodromy G (fun x => ?_) c A).trans ?_
  · exact s.monodromy_planeTurn _ (isPlaneTurn_combine_turnMatrix (e x))
  · congr 3
    exact ContinuousMap.ext fun z => combine_one (e (c z))

end Canon

end
