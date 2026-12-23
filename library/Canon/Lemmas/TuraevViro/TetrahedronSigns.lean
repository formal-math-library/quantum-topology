/-
The signs of the tetrahedra of a triangulated oriented 3-manifold.
-/
import Canon.Lemmas.Ptolemy.SignPairing
import Canon.Lemmas.SimplicialComplex.Barycentric
import Canon.Topology.ThreeManifold.TuraevViro.StateSumTQFT.Extension.InducedOrientation

/-!
# The signs of the tetrahedra of a triangulation

A tetrahedron of a triangulated oriented 3-manifold has a local sign, the same at all points
inside. Two tetrahedra with a common face are parametrised near its centre by one injective map,
so they induce opposite signs on the face.

## Main results

* `OrderedTriangulation.sign_common_face`: two tetrahedra with a common face.
* `OrderedTriangulation.sign_coherent_of_hasLocalSign`: the tetrahedra of a triangulation.
* `OrderedTriangulation.isOrientationPreservingAt_of_mfderiv`: the sign by the images of the edges.
-/

open Set Topology Filter Ptolemy
open scoped Manifold

noncomputable section

namespace OrderedTriangulation


variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {o : Manifold.Orientation I M} {f g : EuclideanSpace ℝ (Fin 3) → M} {σ : Equiv.Perm (Fin 4)}
  {a : Fin 4}

/-- The closed tetrahedron. -/
def closedTetrahedron : Set (EuclideanSpace ℝ (Fin 3)) :=
  {y | simplexPoint y ∈ stdSimplex ℝ (Fin 4)}

theorem openTetrahedron_subset_closedTetrahedron : openTetrahedron ⊆ closedTetrahedron :=
  fun y hy => ⟨fun i => (hy i).le, sum_simplexPoint y⟩

/-- An injective continuous map of a tetrahedron has the same sign at all points inside. -/
theorem hasLocalSign_of_mem_openTetrahedron (hc : ContinuousOn f openTetrahedron)
    (hi : InjOn f openTetrahedron) {y z : EuclideanSpace ℝ (Fin 3)} (hy : y ∈ openTetrahedron)
    (hz : z ∈ openTetrahedron) {s : ℤ} (h : o.HasLocalSign f y s) : o.HasLocalSign f z s :=
  h.of_isPreconnected (by norm_num) isOpen_openTetrahedron hc hi
    convex_openTetrahedron.isPreconnected subset_rfl hy hz

/-- Two tetrahedra mapped into an oriented 3-manifold with a common face and disjoint interiors
induce opposite signs on the face. -/
theorem sign_common_face (hσ : ∀ b c, b ≠ a → c ≠ a → b < c → σ b < σ c)
    (hfc : ContinuousOn f closedTetrahedron) (hgc : ContinuousOn g closedTetrahedron)
    (hfi : InjOn f closedTetrahedron) (hgi : InjOn g closedTetrahedron)
    (hface : ∀ y ∈ closedTetrahedron, simplexPoint y a = 0 → f y = g (reflectThrough σ a y))
    (hdisj : ∀ y ∈ closedTetrahedron, ∀ z ∈ openTetrahedron, f y ≠ g z)
    {y z : EuclideanSpace ℝ (Fin 3)} (hy : y ∈ openTetrahedron) (hz : z ∈ openTetrahedron)
    {s t : ℤ} (hs : o.HasLocalSign f y s) (ht : o.HasLocalSign g z t) :
    s * (-1) ^ (a : ℕ) = -(t * (-1) ^ (σ a : ℕ)) := by
  have hx : Continuous fun y => simplexPoint y a :=
    (continuous_apply a).comp continuous_simplexPoint
  let F : EuclideanSpace ℝ (Fin 3) → M := fun y =>
    if 0 ≤ simplexPoint y a then f y else g (reflectThrough σ a y)
  have hFc : ContinuousOn F (faceNhd a) := by
    refine ContinuousOn.if (fun y hy => ?_) ?_ ?_
    · have h0 : simplexPoint y a = 0 := ((frontier_le_subset_eq continuous_const hx) hy.2).symm
      exact hface y (mem_domain_of_nonneg hy.1 h0.ge).1 h0
    · exact hfc.mono fun y hy => (mem_domain_of_nonneg hy.1
        ((isClosed_le continuous_const hx).closure_subset hy.2)).1
    · refine hgc.comp ?_ fun y hy => (mem_domain_reflectThrough hy.1 ?_).1
      · exact (((reflectLinear σ a).continuous.add continuous_const).congr
          fun y => (reflectThrough_eq y).symm).continuousOn
      · have hsub : closure {z | ¬0 ≤ simplexPoint z a} ⊆ {z | simplexPoint z a ≤ 0} :=
          closure_minimal (fun z hz => le_of_not_ge hz) (isClosed_le hx continuous_const)
        exact hsub hy.2
  have hFi : InjOn F (faceNhd a) := by
    intro y hy z hz e
    dsimp only [F] at e
    split_ifs at e with hy0 hz0 hz0
    · exact hfi (mem_domain_of_nonneg hy hy0).1 (mem_domain_of_nonneg hz hz0).1 e
    · exact absurd e (hdisj y (mem_domain_of_nonneg hy hy0).1 _
        (reflectThrough_mem_openTetrahedron hz (not_le.1 hz0)))
    · exact absurd e.symm (hdisj z (mem_domain_of_nonneg hz hz0).1 _
        (reflectThrough_mem_openTetrahedron hy (not_le.1 hy0)))
    · have h1 := congrArg simplexPoint
        (hgi (mem_domain_reflectThrough hy (not_le.1 hy0).le).1
          (mem_domain_reflectThrough hz (not_le.1 hz0).le).1 e)
      rw [simplexPoint_reflectThrough, simplexPoint_reflectThrough] at h1
      exact simplexPoint_injective (reflectCoord_injective h1)
  set d : ℤ := -(-1) ^ ((a : ℕ) + (σ a : ℕ)) with hd
  have hD : (reflectLinear σ a).det = (d : ℝ) := by
    rw [det_reflectLinear, det_reflectMatrix σ a hσ]
  have hd1 : d = 1 ∨ d = -1 := by
    rcases neg_one_pow_eq_or ℤ ((a : ℕ) + (σ a : ℕ)) with h | h <;> simp [d, h]
  have hne : (reflectLinear σ a).det ≠ 0 := by
    rw [hD]
    rcases hd1 with h | h <;> norm_num [h]
  let L := (reflectLinear σ a).toContinuousLinearEquivOfDetNeZero hne
  -- the sign on the far side
  have hqN : nearFacePoint a (-(1 / 48)) ∈ faceNhd a :=
    nearFacePoint_mem (by norm_num) (by norm_num)
  have hqa : simplexPoint (nearFacePoint a (-(1 / 48))) a < 0 := by
    simp [simplexPoint_nearFacePoint]
  have hfar := hasLocalSign_of_mem_openTetrahedron
    (hgc.mono openTetrahedron_subset_closedTetrahedron)
    (hgi.mono openTetrahedron_subset_closedTetrahedron) hz
    (reflectThrough_mem_openTetrahedron (σ := σ) hqN hqa) ht
  rw [reflectThrough_eq] at hfar
  have hsq : o.HasLocalSign F (nearFacePoint a (-(1 / 48))) (d * t) := by
    refine (Manifold.Orientation.HasLocalSign.comp_linear_add (d := d) L _ ?_ hfar).congr ?_
    · have e : LinearMap.det L.toLinearEquiv.toLinearMap = (d : ℝ) := hD
      rcases hd1 with h | h
      · exact Or.inl ⟨h, by rw [e, h]; norm_num⟩
      · exact Or.inr ⟨h, by rw [e, h]; norm_num⟩
    · filter_upwards [hx.continuousAt.eventually (gt_mem_nhds hqa)] with w hw
      dsimp only [F]
      rw [if_neg hw.not_ge, reflectThrough_eq w]
      rfl
  -- the sign on the near side
  have hpN : nearFacePoint a (1 / 48) ∈ faceNhd a := nearFacePoint_mem (by norm_num) (by norm_num)
  have hpT : nearFacePoint a (1 / 48) ∈ openTetrahedron := fun i => by
    rw [simplexPoint_nearFacePoint]
    dsimp only
    split_ifs <;> norm_num
  have hsp : o.HasLocalSign F (nearFacePoint a (1 / 48)) s := by
    refine (hasLocalSign_of_mem_openTetrahedron
      (hfc.mono openTetrahedron_subset_closedTetrahedron)
      (hfi.mono openTetrahedron_subset_closedTetrahedron) hy hpT hs).congr ?_
    filter_upwards [isOpen_openTetrahedron.mem_nhds hpT] with w hw
    exact (if_pos (hw _).le).symm
  have hkey := hsp.unique isOpen_faceNhd hFc hFi hpN
    (hsq.of_isPreconnected (by norm_num) isOpen_faceNhd hFc hFi convex_faceNhd.isPreconnected
      subset_rfl hqN hpN)
  rw [hkey, hd, pow_add]
  have hsq1 : ((-1 : ℤ) ^ (a : ℕ)) * (-1) ^ (a : ℕ) = 1 := by rw [← mul_pow]; simp
  linear_combination (-t * (-1) ^ (σ a : ℕ)) * hsq1


section Simplex

variable {M : Type*} [TopologicalSpace M] {T : OrderedTriangulation M} {σ τ : T.Simplex 3}
  {y z : EuclideanSpace ℝ (Fin 3)}

theorem Simplex.affineChart_eq_sum (σ : T.Simplex 3) (y : EuclideanSpace ℝ (Fin 3)) :
    σ.affineChart y = ∑ c, simplexPoint y c • T.vertex (σ.1 c) := by
  rw [Fin.sum_univ_succ (n := 3)]
  simp only [Simplex.affineChart, simplexPoint, Fin.cons_zero, Fin.cons_succ, smul_sub,
    Finset.sum_sub_distrib, ← Finset.sum_smul, sub_smul, one_smul]
  abel

/-- The weights of a point of a tetrahedron at the points of the surrounding space. -/
def Simplex.weights (σ : T.Simplex 3) (y : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin T.N) →₀ ℝ :=
  ∑ c, Finsupp.single (T.vertex (σ.1 c)) (simplexPoint y c)

theorem Simplex.weights_vertex (σ : T.Simplex 3) (y : EuclideanSpace ℝ (Fin 3)) (c : Fin 4) :
    σ.weights y (T.vertex (σ.1 c)) = simplexPoint y c := by
  rw [Simplex.weights, Finsupp.finsetSum_apply, Finset.sum_eq_single c
    (fun b _ hb => Finsupp.single_eq_of_ne fun h =>
      hb (σ.2.1.injective (T.vertex.injective h)).symm)
    fun h => absurd (Finset.mem_univ c) h, Finsupp.single_eq_same]

theorem Simplex.weights_of_notMem (σ : T.Simplex 3) (y : EuclideanSpace ℝ (Fin 3))
    {v : EuclideanSpace ℝ (Fin T.N)} (hv : v ∉ (Finset.univ.image σ.1).map T.vertex) :
    σ.weights y v = 0 := by
  rw [Simplex.weights, Finsupp.finsetSum_apply]
  exact Finset.sum_eq_zero fun c _ => Finsupp.single_eq_of_ne fun h => hv (h ▸
    Finset.mem_map_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_univ c)))

open Geometry.SimplicialComplex in
theorem Simplex.weightedSum_weights (σ : T.Simplex 3) (y : EuclideanSpace ℝ (Fin 3)) :
    weightedSum _ (σ.weights y) = σ.affineChart y := by
  simp [Simplex.weights, Simplex.affineChart_eq_sum]

open scoped Classical in
open Geometry.SimplicialComplex in
theorem Simplex.weights_mem (σ : T.Simplex 3) (hy : y ∈ closedTetrahedron) :
    σ.weights y ∈ (onFinsupp (𝕜 := ℝ) T.complex.toPreAbstractSimplicialComplex).space := by
  refine (mem_space_onFinsupp _ _).2 ⟨_, σ.2.2, fun v => ?_, ?_, fun v => σ.weights_of_notMem y⟩
  · rw [Simplex.weights, Finsupp.finsetSum_apply]
    exact Finset.sum_nonneg fun c _ => by
      rw [Finsupp.single_apply]
      split_ifs
      exacts [hy.1 c, le_rfl]
  · rw [Finset.sum_map, Finset.sum_image σ.2.1.injective.injOn]
    exact (Finset.sum_congr rfl fun c _ => σ.weights_vertex y c).trans hy.2

theorem Simplex.affineChart_mem (σ : T.Simplex 3) (hy : y ∈ closedTetrahedron) :
    σ.affineChart y ∈ T.complex.space := by
  classical
  rw [← σ.weightedSum_weights, ← Geometry.SimplicialComplex.image_weightedSum_space]
  exact mem_image_of_mem _ (σ.weights_mem hy)

theorem Simplex.toSpace_of_mem (σ : T.Simplex 3) (hy : y ∈ closedTetrahedron) :
    σ.toSpace y = T.homeo ⟨σ.affineChart y, σ.affineChart_mem hy⟩ := by
  rw [Simplex.toSpace, dif_pos]

/-- Points of two tetrahedra with the same image have the same weights. -/
theorem Simplex.weights_eq_of_toSpace_eq (hy : y ∈ closedTetrahedron) (hz : z ∈ closedTetrahedron)
    (h : σ.toSpace y = τ.toSpace z) : σ.weights y = τ.weights z := by
  classical
  rw [σ.toSpace_of_mem hy, τ.toSpace_of_mem hz] at h
  refine Geometry.SimplicialComplex.injOn_weightedSum T.complex (σ.weights_mem hy)
    (τ.weights_mem hz) ?_
  rw [σ.weightedSum_weights, τ.weightedSum_weights]
  exact congrArg Subtype.val (T.homeo.injective h)

theorem Simplex.injOn_toSpace (σ : T.Simplex 3) : InjOn σ.toSpace closedTetrahedron :=
  fun y hy z hz h => simplexPoint_injective (funext fun c => by
    rw [← σ.weights_vertex, weights_eq_of_toSpace_eq hy hz h, σ.weights_vertex])

theorem Simplex.continuousOn_toSpace (σ : T.Simplex 3) :
    ContinuousOn σ.toSpace closedTetrahedron := by
  rw [continuousOn_iff_continuous_domRestrict]
  have hc : Continuous σ.affineChart := by
    unfold Simplex.affineChart
    fun_prop
  exact (T.homeo.continuous.comp ((hc.comp continuous_subtype_val).subtype_mk fun y =>
    σ.affineChart_mem y.2)).congr fun y => (σ.toSpace_of_mem y.2).symm

/-- The image of the inside of a tetrahedron meets no other tetrahedron. -/
theorem Simplex.eq_of_toSpace_eq (hy : y ∈ closedTetrahedron) (hz : z ∈ openTetrahedron)
    (h : σ.toSpace y = τ.toSpace z) : σ = τ := by
  have hw := weights_eq_of_toSpace_eq hy (openTetrahedron_subset_closedTetrahedron hz) h
  have hsub : ∀ c, ∃ b, σ.1 b = τ.1 c := fun c => by
    by_contra! hc
    refine (hz c).ne' ?_
    rw [← τ.weights_vertex, ← hw]
    refine σ.weights_of_notMem y fun hm => ?_
    obtain ⟨v, hv, e⟩ := Finset.mem_map.1 hm
    obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 hv
    exact hc b (T.vertex.injective e)
  have hr : range τ.1 = range σ.1 := by
    refine eq_of_subset_of_ncard_le (range_subset_iff.2 hsub) ?_
    rw [← image_univ, ← image_univ, ncard_image_of_injective _ σ.2.1.injective,
      ncard_image_of_injective _ τ.2.1.injective]
  exact Subtype.ext (σ.2.1.range_inj τ.2.1 |>.1 hr.symm)

end Simplex

section Face

theorem mem_openTetrahedron_iff {t : EuclideanSpace ℝ (Fin 3)} :
    t ∈ openTetrahedron ↔ (∀ i, 0 < t i) ∧ ∑ i, t i < 1 := by
  simp [openTetrahedron, simplexPoint, Fin.forall_fin_succ (n := 3), and_comm]

/-- The permutation of the vertices that matches the faces opposite to `i` and `j`. -/
def faceMatching (i j : Fin 4) : Equiv.Perm (Fin 4) :=
  (finSuccEquiv' i).trans (finSuccEquiv' j).symm

theorem faceMatching_self (i j : Fin 4) : faceMatching i j i = j := by
  simp [faceMatching]

theorem faceMatching_succAbove (i j : Fin 4) (k : Fin 3) :
    faceMatching i j (i.succAbove k) = j.succAbove k := by
  simp [faceMatching]

theorem faceMatching_lt {i j b c : Fin 4} (hb : b ≠ i) (hc : c ≠ i) (h : b < c) :
    faceMatching i j b < faceMatching i j c := by
  obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hb
  obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hc
  rw [faceMatching_succAbove, faceMatching_succAbove]
  exact Fin.strictMono_succAbove j ((Fin.strictMono_succAbove i).lt_iff_lt.1 h)

/-- The map of a tetrahedron agrees with that of a neighbour on the common face. -/
theorem toSpace_face {M : Type*} [TopologicalSpace M] {T : OrderedTriangulation M}
    {σ τ : T.Simplex 3} {i j : Fin 4} (h : σ.1 ∘ i.succAbove = τ.1 ∘ j.succAbove)
    {y : EuclideanSpace ℝ (Fin 3)} (hy : y ∈ closedTetrahedron) (h0 : simplexPoint y i = 0) :
    σ.toSpace y = τ.toSpace (reflectThrough (faceMatching i j) i y) := by
  have hc : simplexPoint (reflectThrough (faceMatching i j) i y) =
      simplexPoint y ∘ (faceMatching i j).symm := by
    rw [simplexPoint_reflectThrough, reflectCoord_of_eq_zero h0]
  have hy' : reflectThrough (faceMatching i j) i y ∈ closedTetrahedron := by
    rw [closedTetrahedron, mem_ofPred_eq, hc]
    exact ⟨fun c => hy.1 _, (Equiv.sum_comp _ (simplexPoint y)).trans hy.2⟩
  rw [σ.toSpace_of_mem hy, τ.toSpace_of_mem hy']
  refine congrArg T.homeo (Subtype.ext ?_)
  show σ.affineChart y = τ.affineChart _
  rw [σ.affineChart_eq_sum, τ.affineChart_eq_sum, hc, ← Equiv.sum_comp (faceMatching i j)
    fun c => (simplexPoint y ∘ (faceMatching i j).symm) c • T.vertex (τ.1 c)]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Function.comp_apply, Equiv.symm_apply_apply]
  rcases eq_or_ne c i with rfl | hci
  · rw [h0, zero_smul, zero_smul]
  · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hci
    rw [faceMatching_succAbove]
    exact congrArg (fun v => simplexPoint y (i.succAbove k) • T.vertex v) (congrFun h k)

/-- The local signs of the tetrahedra are coherent across the common faces. -/
theorem sign_coherent_of_hasLocalSign {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I 1 M] {o : Manifold.Orientation I M}
    {T : OrderedTriangulation M} {σ τ : T.Simplex 3} {i j : Fin 4} (hne : σ ≠ τ)
    (h : σ.1 ∘ i.succAbove = τ.1 ∘ j.succAbove) {y z : EuclideanSpace ℝ (Fin 3)}
    (hy : y ∈ openTetrahedron) (hz : z ∈ openTetrahedron) {s t : ℤˣ}
    (hs : o.HasLocalSign σ.toSpace y (s : ℤ)) (ht : o.HasLocalSign τ.toSpace z (t : ℤ)) :
    s * (-1) ^ (i : ℕ) = -(t * (-1) ^ (j : ℕ)) := by
  have key := sign_common_face (σ := faceMatching i j) (fun b c => faceMatching_lt)
    σ.continuousOn_toSpace τ.continuousOn_toSpace σ.injOn_toSpace τ.injOn_toSpace
    (fun y hy => toSpace_face h hy)
    (fun y hy z hz e => hne (Simplex.eq_of_toSpace_eq hy hz e)) hy hz hs ht
  rw [faceMatching_self] at key
  exact Units.ext (by push_cast; exact key)

/-- Where the map of a tetrahedron has an invertible derivative, it has local degree one in the
coordinates for the images of the edges. -/
theorem isOrientationPreservingAt_of_mfderiv {W : Type*} [TopologicalSpace W]
    [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin 2)) (EuclideanHalfSpace 1)) W]
    {T : OrderedTriangulation W} {σ : T.Simplex 3} {t : EuclideanSpace ℝ (Fin 3)}
    (ht : t ∈ openTetrahedron)
    {b : Module.Basis (Fin 3) ℝ (TangentSpace ((𝓡 2).prod (𝓡∂ 1)) (σ.toSpace t))}
    (hb : ∀ i, b i = mfderiv (𝓡 3) ((𝓡 2).prod (𝓡∂ 1)) σ.toSpace t (EuclideanSpace.single i 1)) :
    IsOrientationPreservingAt (fun x => WithLp.toLp 2
      (b.equivFun (extChartAt ((𝓡 2).prod (𝓡∂ 1)) (σ.toSpace t) (σ.toSpace x)))) t := by
  have hd : MDifferentiableAt (𝓡 3) ((𝓡 2).prod (𝓡∂ 1)) σ.toSpace t := by
    by_contra hd
    refine b.ne_zero 0 ((hb 0).trans ?_)
    rw [mfderiv_zero_of_not_mdifferentiableAt hd]
    rfl
  let B : Module.Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) := b
  let Λ := (B.equivFun.trans (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm).toContinuousLinearEquiv
  have hF : HasFDerivAt (fun x => extChartAt ((𝓡 2).prod (𝓡∂ 1)) (σ.toSpace t) (σ.toSpace x))
      (mfderiv (𝓡 3) ((𝓡 2).prod (𝓡∂ 1)) σ.toSpace t) t :=
    HasFDerivWithinAt.hasFDerivAt hd.hasMFDerivAt.2 (mem_of_superset univ_mem fun x _ => ⟨x, rfl⟩)
  have hΛ := Λ.hasFDerivAt.comp t hF
  refine isOrientationPreservingAt_of_hasFDerivAt_id (hΛ.congr_fderiv ?_) ?_
  · refine ContinuousLinearMap.coe_injective
      ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.ext fun i => ?_)
    rw [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
    refine (congrArg Λ (hb i).symm).trans ?_
    ext j
    show B.equivFun (B i) j = _
    rw [B.equivFun_self]
    simp [eq_comm]
  · have hc : ContinuousAt σ.toSpace t := hd.continuousAt
    filter_upwards [isOpen_openTetrahedron.mem_nhds ht, hc.eventually
      ((isOpen_extChartAt_source (I := (𝓡 2).prod (𝓡∂ 1)) (σ.toSpace t)).mem_nhds
        (mem_extChartAt_source _))] with z hz hz'
    exact Λ.continuous.continuousAt.comp (((continuousOn_extChartAt _).continuousAt
      ((isOpen_extChartAt_source _).mem_nhds hz')).comp
        ((σ.continuousOn_toSpace.mono openTetrahedron_subset_closedTetrahedron).continuousAt
          (isOpen_openTetrahedron.mem_nhds hz)))

end Face

end OrderedTriangulation

end
