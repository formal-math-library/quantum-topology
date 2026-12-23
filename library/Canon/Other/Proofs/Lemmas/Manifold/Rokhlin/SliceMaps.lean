import Canon.Other.Proofs.Lemmas.Manifold.InjectiveInverse
import Canon.Other.Proofs.Lemmas.Manifold.Punctured.Sum
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.FrameFields
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.Slices
import Mathlib.LinearAlgebra.Alternating.Curry

/-!
# Maps into slices

One positive frame decides the orientation of the completed frames at a point, so a transverse map
of a connected open set of three-space is a slice once one of its frames is positive. Slices
compose with orientation-preserving local diffeomorphisms, and a continuous map into a slice
is smooth where its composite with the slice is.

## Main results

* `Canon.IsFlowSlice.mk_of_exists`, `Canon.isFlowSlice_of_linearIndependent`;
* `Canon.IsFlowSlice.comp`, `Canon.IsFlowSlice.at_image`;
* `Canon.IsFlowSlice.contMDiffAt_lift`, `Canon.IsFlowSlice.preservesOrientationAt_lift`.
-/

noncomputable section

open Module Set Function Bundle Filter TopologicalSpace
open scoped Manifold ContDiff Topology

namespace Canon

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) X]
  [IsManifold (𝓡 4) ∞ X] {oX : ManifoldOrientation (𝓡 4) X}
  {v : X → EuclideanSpace ℝ (Fin 4)}
  {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {o : ManifoldOrientation (𝓡 3) Y} {κ : Y → X}
  {Z : Type} [TopologicalSpace Z] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z]
  [IsManifold (𝓡 3) ∞ Z] {oZ : ManifoldOrientation (𝓡 3) Z}

/-- The form on triples given by completing with a vector and applying a form on quadruples. -/
private theorem exists_snocForm (F : EuclideanSpace ℝ (Fin 4) [⋀^Fin 4]→ₗ[ℝ] ℝ)
    (L : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4))
    (n : EuclideanSpace ℝ (Fin 4)) :
    ∃ g : EuclideanSpace ℝ (Fin 3) [⋀^Fin 3]→ₗ[ℝ] ℝ,
      ∀ w, g w = F (Fin.snoc (fun i => L (w i)) n) := by
  refine ⟨-((AlternatingMap.curryLeft F n).compLinearMap L), fun w => ?_⟩
  have h : (Fin.snoc (fun i => L (w i)) n : Fin 4 → EuclideanSpace ℝ (Fin 4)) =
      Matrix.vecCons n (fun i => L (w i)) ∘ (finRotate 4) := by
    funext k; fin_cases k <;> rfl
  rw [h, F.map_perm, sign_finRotate]
  simp [AlternatingMap.compLinearMap_apply, pow_succ]

/-- Every point carries a positive frame. -/
theorem exists_isPositiveTangentFrame (o : ManifoldOrientation (𝓡 3) Y) (y : Y) :
    ∃ e : Fin 3 → TangentBundle (𝓡 3) Y, (∀ i, (e i).proj = y) ∧ IsPositiveTangentFrame o e := by
  obtain ⟨c, hc⟩ := exists_isPositiveFrame_iff_det o y
  have hc0 : c ≠ 0 := fun h0 => by
    induction ho : o.orient y using Module.Ray.ind with | h f hf =>
    obtain ⟨u, hu⟩ : ∃ u, 0 < f u := by
      by_contra! hle
      refine hf (AlternatingMap.ext fun w => le_antisymm (hle w) ?_)
      have := hle (update w (Fin.cast finrank_euclideanSpace_fin.symm 0)
        (-w (Fin.cast finrank_euclideanSpace_fin.symm 0)))
      rw [f.map_update_neg, update_eq_self] at this
      exact neg_nonpos.1 this
    have := hc fun i => u (Fin.cast finrank_euclideanSpace_fin.symm i)
    rw [ho, isPositiveFrame_rayOfNeZero, h0, zero_mul] at this
    exact lt_irrefl _ (this.1 (by simpa using hu))
  let s : ℝ := if 0 < c then 1 else -1
  let w : Fin 3 → EuclideanSpace ℝ (Fin 3) := fun i =>
    EuclideanSpace.single i (if i = 0 then s else 1)
  have hdet : Matrix.det (Matrix.of fun i j => w i j) = s := by
    simp [Matrix.det_fin_three, w]
  refine ⟨fun i => ⟨y, w i⟩, fun _ => rfl, y, finrank_euclideanSpace_fin, fun _ => rfl,
    (hc w).2 (lt_of_lt_of_eq ?_ (congrArg (c * ·) hdet.symm))⟩
  by_cases h : 0 < c
  · simp [s, h]
  · simp [s, h, (not_lt.1 h).lt_of_ne hc0]

omit [IsManifold (𝓡 4) ∞ X] [IsManifold (𝓡 3) ∞ Y] in
/-- The last vector of a completed tuple. -/
theorem sliceTuple_snd_last (a : Fin 3 → TangentBundle (𝓡 3) Y) :
    ((sliceTuple v κ a (Fin.last 3)).2 : EuclideanSpace ℝ (Fin 4)) = -v (κ (a 0).proj) := by
  rw [sliceTuple_last]

omit [IsManifold (𝓡 4) ∞ X] [IsManifold (𝓡 3) ∞ Y] in
/-- The other vectors of a completed tuple. -/
theorem sliceTuple_snd_castSucc (a : Fin 3 → TangentBundle (𝓡 3) Y) (j : Fin 3) :
    ((sliceTuple v κ a j.castSucc).2 : EuclideanSpace ℝ (Fin 4)) =
      differential (𝓡 3) (𝓡 4) κ (a j).proj (a j).2 := by
  rw [sliceTuple_castSucc]
  rfl

omit [IsManifold (𝓡 3) ∞ Y] in
/-- At a point the sign of the determinant of a tuple decides whether its completion is
positive. -/
theorem exists_sliceTuple_iff_det (oX : ManifoldOrientation (𝓡 4) X)
    (v : X → EuclideanSpace ℝ (Fin 4)) (κ : Y → X) (y : Y) :
    ∃ d : ℝ, ∀ a : Fin 3 → TangentBundle (𝓡 3) Y, (∀ i, (a i).proj = y) →
      (IsPositiveTangentFrame oX (sliceTuple v κ a) ↔ 0 < d * (componentsMatrix a).det) := by
  obtain ⟨F, hF, hFo⟩ : ∃ F hF, rayOfNeZero ℝ F hF = oX.orient (κ y) := by
    induction oX.orient (κ y) using Module.Ray.ind with | h f hf => exact ⟨f, hf, rfl⟩
  have h4 : finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 4 := finrank_euclideanSpace_fin
  set L := (differential (𝓡 3) (𝓡 4) κ y).toLinearMap with hL
  obtain ⟨g, hg⟩ := exists_snocForm (F.domDomCongr (finCongr h4)) L (-v (κ y))
  set β := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  refine ⟨g β, fun a ha => ?_⟩
  have hdet : g (fun i => vectorComponents (a i)) = g β * (componentsMatrix a).det := by
    conv_lhs => rw [g.eq_smul_basis_det β]
    rw [AlternatingMap.smul_apply, smul_eq_mul, Basis.det_apply, ← Matrix.det_transpose]
    refine congrArg (fun d => g β * Matrix.det d) ?_
    ext i j
    simp [β, componentsMatrix, Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply]
  rw [← hdet, hg]
  have htuple : (fun i => ((sliceTuple v κ a i).2 : EuclideanSpace ℝ (Fin 4))) =
      Fin.snoc (fun i => L (vectorComponents (a i))) (-v (κ y)) := by
    funext k
    refine Fin.lastCases ?_ (fun j => ?_) k
    · refine (sliceTuple_snd_last a).trans ?_
      rw [ha 0]
      exact (Fin.snoc_last (α := fun _ => EuclideanSpace ℝ (Fin 4)) _ _).symm
    · refine (sliceTuple_snd_castSucc a j).trans ?_
      rw [ha j]
      exact (Fin.snoc_castSucc (α := fun _ => EuclideanSpace ℝ (Fin 4))
        (-v (κ y)) (fun i => L (vectorComponents (a i))) j).symm
  have key : (F.domDomCongr (finCongr h4))
      (Fin.snoc (fun i => L (vectorComponents (a i))) (-v (κ y))) =
      F fun i => ((sliceTuple v κ a (Fin.cast h4 i)).2 : EuclideanSpace ℝ (Fin 4)) :=
    (congrArg (F.domDomCongr (finCongr h4)) htuple).symm
  rw [key]
  constructor
  · rintro ⟨x, h, hx, hp⟩
    obtain rfl : κ y = x := by rw [← hx (Fin.last 3), sliceTuple_last, ha 0]
    rw [← hFo] at hp
    exact (isPositiveFrame_rayOfNeZero hF).1 hp
  · intro hp
    refine ⟨κ y, h4, fun k => ?_, F, hF, hFo, hp⟩
    refine Fin.lastCases ?_ (fun j => ?_) k
    · rw [sliceTuple_last, ha 0]
    · rw [sliceTuple_castSucc]; exact congrArg κ (ha j)

omit [IsManifold (𝓡 4) ∞ X] in
/-- At a point the sign of the determinant of a tuple decides whether it is positive. -/
theorem exists_isPositiveTangentFrame_iff_det (o : ManifoldOrientation (𝓡 3) Y) (y : Y) :
    ∃ c : ℝ, ∀ a : Fin 3 → TangentBundle (𝓡 3) Y, (∀ i, (a i).proj = y) →
      (IsPositiveTangentFrame o a ↔ 0 < c * (componentsMatrix a).det) := by
  obtain ⟨c, hc⟩ := exists_isPositiveFrame_iff_det o y
  refine ⟨c, fun a ha => ⟨?_, fun hp => ⟨y, finrank_euclideanSpace_fin, ha,
    (hc fun i => vectorComponents (a i)).2 hp⟩⟩⟩
  rintro ⟨x, h, hx, hp⟩
  obtain rfl : y = x := (ha 0).symm.trans (hx 0)
  exact (hc fun i => vectorComponents (a i)).1 hp

/-- If one positive frame at a point completes to a positive frame, every one does. -/
theorem isPositiveTangentFrame_sliceTuple_of_one {y : Y} {e e' : Fin 3 → TangentBundle (𝓡 3) Y}
    (hy : ∀ i, (e i).proj = y) (hy' : ∀ i, (e' i).proj = y) (he : IsPositiveTangentFrame o e)
    (he' : IsPositiveTangentFrame o e')
    (h : IsPositiveTangentFrame oX (sliceTuple v κ e)) :
    IsPositiveTangentFrame oX (sliceTuple v κ e') := by
  obtain ⟨c, hc⟩ := exists_isPositiveTangentFrame_iff_det o y
  obtain ⟨d, hd⟩ := exists_sliceTuple_iff_det oX v κ y
  rw [hc e hy] at he
  rw [hc e' hy'] at he'
  rw [hd e hy] at h
  rw [hd e' hy']
  have := mul_pos (mul_pos he he') h
  have hpos : 0 < (d * (componentsMatrix e').det) *
      ((c * (componentsMatrix e).det) ^ 2) := by
    linarith [show (d * (componentsMatrix e').det) * ((c * (componentsMatrix e).det) ^ 2) =
      c * (componentsMatrix e).det * (c * (componentsMatrix e').det) *
        (d * (componentsMatrix e).det) by ring]
  exact pos_of_mul_pos_left hpos (sq_nonneg _)

namespace IsFlowSlice

/-- A smooth map with one positive completed frame at every point is a slice. -/
theorem mk_of_exists (hκ : ContMDiff (𝓡 3) (𝓡 4) ∞ κ)
    (h : ∀ y, ∃ e : Fin 3 → TangentBundle (𝓡 3) Y, (∀ i, (e i).proj = y) ∧
      IsPositiveTangentFrame o e ∧ IsPositiveTangentFrame oX (sliceTuple v κ e)) :
    IsFlowSlice oX v o κ where
  contMDiff := hκ
  oriented e he := by
    obtain ⟨x, h3, hx, hp⟩ := id he
    obtain ⟨e₀, he₀, hpos₀, ht⟩ := h x
    exact isPositiveTangentFrame_sliceTuple_of_one he₀ hx hpos₀ he ht

omit [IsManifold (𝓡 4) ∞ X] [IsManifold (𝓡 3) ∞ Y] [IsManifold (𝓡 3) ∞ Z] in
/-- The completed frames of a composite. -/
theorem sliceTuple_comp {g : Z → Y} {z : Z} (hκ : MDifferentiableAt (𝓡 3) (𝓡 4) κ (g z))
    (hg : MDifferentiableAt (𝓡 3) (𝓡 3) g z) {e : Fin 3 → TangentBundle (𝓡 3) Z}
    (hz : ∀ i, (e i).proj = z) :
    sliceTuple v κ (fun i => tangentMap (𝓡 3) (𝓡 3) g (e i)) = sliceTuple v (κ ∘ g) e := by
  funext k
  refine Fin.lastCases ?_ (fun j => ?_) k
  · rw [sliceTuple_last, sliceTuple_last]
    rfl
  · rw [sliceTuple_castSucc, sliceTuple_castSucc,
      tangentMap_comp_at (e j) (by rw [hz j]; exact hκ) (by rw [hz j]; exact hg)]

omit [IsManifold (𝓡 4) ∞ X] in
/-- A map preserving orientation carries positive frames to positive frames. -/
theorem _root_.Canon.PreservesOrientationAt.isPositiveTangentFrame_map {g : Z → Y} {z : Z}
    (hg : PreservesOrientationAt oZ o g z) {e : Fin 3 → TangentBundle (𝓡 3) Z}
    (hz : ∀ i, (e i).proj = z) (he : IsPositiveTangentFrame oZ e) :
    IsPositiveTangentFrame o fun i => tangentMap (𝓡 3) (𝓡 3) g (e i) := by
  obtain ⟨x, h3, hx, hp⟩ := he
  obtain rfl : z = x := (hz 0).symm.trans (hx 0)
  obtain ⟨hfr, hiff⟩ := hg
  refine ⟨g z, h3, fun i => congrArg g (hx i), ?_⟩
  refine (congrArg (IsPositiveFrame (o.orient (g z))) (funext fun i => ?_)).mpr ((hiff _).1 hp)
  show differential (𝓡 3) (𝓡 3) g (e (Fin.cast h3 i)).proj (e (Fin.cast h3 i)).2 = _
  rw [hx]
  rfl

/-- A slice composed with an orientation-preserving local diffeomorphism is a slice. -/
theorem comp (h : IsFlowSlice oX v o κ) {g : Z → Y} (hg : ContMDiff (𝓡 3) (𝓡 3) ∞ g)
    (hgo : IsOrientationPreserving oZ o g) : IsFlowSlice oX v oZ (κ ∘ g) where
  contMDiff := h.contMDiff.comp hg
  oriented e he := by
    obtain ⟨z, h3, hz, hp⟩ := id he
    rw [← sliceTuple_comp (h.contMDiff.mdifferentiable (by simp) _)
      (hg.mdifferentiable (by simp) z) hz]
    exact h.oriented _ (PreservesOrientationAt.isPositiveTangentFrame_map (hgo z) hz he)

/-- Being a slice at the image of a point under an orientation-preserving local diffeomorphism is
inherited from the composite. -/
theorem at_image {g : Z → Y} {z : Z} (h : IsFlowSlice oX v oZ (κ ∘ g))
    (hg : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ g z) (hgo : PreservesOrientationAt oZ o g z) :
    ContMDiffAt (𝓡 3) (𝓡 4) ∞ κ (g z) ∧ ∃ e : Fin 3 → TangentBundle (𝓡 3) Y,
      (∀ i, (e i).proj = g z) ∧ IsPositiveTangentFrame o e ∧
      IsPositiveTangentFrame oX (sliceTuple v κ e) := by
  have hκ : ContMDiffAt (𝓡 3) (𝓡 4) ∞ κ (g z) :=
    hg.contMDiffAt_comp_iff_o.1 h.contMDiff.contMDiffAt
  obtain ⟨e, hez, he⟩ := exists_isPositiveTangentFrame oZ z
  refine ⟨hκ, fun i => tangentMap (𝓡 3) (𝓡 3) g (e i), fun i => congrArg g (hez i),
    hgo.isPositiveTangentFrame_map hez he, ?_⟩
  rw [sliceTuple_comp (hκ.mdifferentiableAt (by simp)) (hg.mdifferentiableAt (by simp)) hez]
  exact h.oriented e he

omit [IsManifold (𝓡 3) ∞ Z] in
/-- A map into a slice is smooth where it is continuous and its composite with the slice is
smooth. -/
theorem contMDiffAt_lift (h : IsFlowSlice oX v o κ) {g : Z → Y} {z : Z}
    (hg : ContinuousAt g z) (hs : ContMDiffAt (𝓡 3) (𝓡 4) ∞ (κ ∘ g) z) :
    ContMDiffAt (𝓡 3) (𝓡 3) ∞ g z := by
  set y := g z
  set χ := chartAt (EuclideanSpace ℝ (Fin 4)) (κ y)
  have hat : χ ∈ IsManifold.maximalAtlas (𝓡 4) ∞ X := IsManifold.chart_mem_maximalAtlas _
  have hsrc : κ y ∈ χ.source := mem_chart_source _ _
  have hχ : ContMDiffAt (𝓡 4) (𝓡 4) ∞ χ (κ y) := contMDiffAt_of_mem_maximalAtlas hat hsrc
  set D := mfderiv (𝓡 3) (𝓡 4) (χ ∘ κ) y with hD
  have hinj : Injective D := by
    rw [hD, mfderiv_comp y (hχ.mdifferentiableAt (by simp))
      (h.contMDiff.mdifferentiable (by simp) y)]
    have h1 : Injective (mfderiv (𝓡 4) (𝓡 4) χ (κ y)) :=
      (bijective_differential (I := 𝓡 4) (J := 𝓡 4) (f := χ) (x := κ y) (n := ∞)
        ⟨⟨χ.toPartialEquiv, χ.open_source, χ.open_target, contMDiffOn_of_mem_maximalAtlas hat,
          contMDiffOn_symm_of_mem_maximalAtlas hat⟩, hsrc, fun _ _ => rfl⟩ (by simp)).1
    have h2 : Injective (mfderiv (𝓡 3) (𝓡 4) κ y) := (injective_iff_map_eq_zero _).2 fun w hw =>
      h.eq_zero_of_differential_eq (r := 0) (by rw [zero_smul]; exact hw)
    exact h1.comp h2
  let D₀ : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 4) := D
  obtain ⟨L, hL⟩ := D₀.toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 hinj)
  let L' : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 3) := L.toContinuousLinearMap
  set P := L' ∘ χ ∘ κ
  have hU : IsOpen (κ ⁻¹' χ.source) := χ.open_source.preimage h.contMDiff.continuous
  have hPs : ContMDiffOn (𝓡 3) (𝓡 3) ∞ P (κ ⁻¹' χ.source) :=
    L'.contDiff.contMDiff.comp_contMDiffOn ((contMDiffOn_of_mem_maximalAtlas hat).comp
      h.contMDiff.contMDiffOn subset_rfl)
  have hPd : Bijective (mfderiv (𝓡 3) (𝓡 3) P y) := by
    have e : mfderiv (𝓡 3) (𝓡 3) P y = L'.comp D := by
      show mfderiv (𝓡 3) (𝓡 3) (L' ∘ (χ ∘ κ)) y = _
      rw [mfderiv_comp y ((L'.contDiff (n := ∞)).contMDiff.contMDiffAt.mdifferentiableAt (by simp))
        ((hχ.comp y h.contMDiff.contMDiffAt).mdifferentiableAt (by simp)),
        mfderiv_eq_fderiv, L'.fderiv]
      rfl
    rw [e]
    have : ∀ w, L' (D₀ w) = w := fun w => DFunLike.congr_fun hL w
    exact ⟨fun a b hab => (this a).symm.trans ((Eq.trans hab (this b) :)), fun w => ⟨w, this w⟩⟩
  have hloc : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ P y :=
    isLocalDiffeomorphAt_of_bijective_mfderiv_of_interior_image BoundarylessManifold.isInteriorPoint
      BoundarylessManifold.isInteriorPoint (hU.mem_nhds hsrc) hPs hPd
  exact hloc.contMDiffAt_of_comp_o hg
    ((L'.contDiff.contMDiff.contMDiffAt.comp _ (hχ.comp z hs) :))

/-- A lift of a slice to a slice has an invertible differential and preserves orientation. -/
theorem preservesOrientationAt_lift (h : IsFlowSlice oX v o κ) {g : Z → Y} {z : Z}
    (hg : MDifferentiableAt (𝓡 3) (𝓡 3) g z) (h' : IsFlowSlice oX v oZ (κ ∘ g)) :
    Bijective (differential (𝓡 3) (𝓡 3) g z) ∧ PreservesOrientationAt oZ o g z := by
  have hκ : MDifferentiableAt (𝓡 3) (𝓡 4) κ (g z) := h.contMDiff.mdifferentiable (by simp) _
  have hinj : Injective (differential (𝓡 3) (𝓡 3) g z) := (injective_iff_map_eq_zero _).2
    fun w hw => h'.eq_zero_of_differential_eq (r := 0) (by
      rw [zero_smul]
      show mfderiv (𝓡 3) (𝓡 4) (κ ∘ g) z w = 0
      rw [mfderiv_comp z hκ hg]
      exact (congrArg (mfderiv (𝓡 3) (𝓡 4) κ (g z)) hw).trans (map_zero _))
  have hb : Bijective (differential (𝓡 3) (𝓡 3) g z) :=
    ⟨hinj, ((differential (𝓡 3) (𝓡 3) g z).toLinearMap.injective_iff_surjective).1 hinj⟩
  refine ⟨hb, (preservesOrientationAt_or_neg hb).resolve_right fun hn => ?_⟩
  obtain ⟨e, hez, he⟩ := exists_isPositiveTangentFrame oZ z
  set a := fun i => tangentMap (𝓡 3) (𝓡 3) g (e i) with ha
  have hay : ∀ i, (a i).proj = g z := fun i => congrArg g (hez i)
  obtain ⟨c, hc⟩ := exists_isPositiveTangentFrame_iff_det o (g z)
  obtain ⟨d, hd⟩ := exists_sliceTuple_iff_det oX v κ (g z)
  obtain ⟨b, hby, hb'⟩ := exists_isPositiveTangentFrame o (g z)
  have hdb := (hd b hby).1 (h.oriented b hb')
  rw [hc b hby] at hb'
  have hda : 0 < d * (componentsMatrix a).det := (hd a hay).1 (by
    rw [ha, sliceTuple_comp hκ hg hez]; exact h'.oriented e he)
  have hneg : ¬ IsPositiveTangentFrame o a := by
    rintro ⟨x, h3, hx, hp⟩
    obtain ⟨x', _, hx', hp'⟩ := hn.isPositiveTangentFrame_map hez he
    obtain rfl : x = x' := (hx 0).symm.trans (hx' 0)
    exact hp.not_neg hp'
  refine hneg ((hc a hay).2 ?_)
  have hpos : 0 < (c * (componentsMatrix a).det) * ((d * (componentsMatrix b).det) ^ 2) := by
    have := mul_pos (mul_pos hdb hb') hda
    linarith [show (c * (componentsMatrix a).det) * ((d * (componentsMatrix b).det) ^ 2) =
      d * (componentsMatrix b).det * (c * (componentsMatrix b).det) *
        (d * (componentsMatrix a).det) by ring]
  exact pos_of_mul_pos_left hpos (sq_nonneg _)

end IsFlowSlice

/-- A transverse smooth map of a connected open set of three-space, one of whose standard frames
completes to a positive frame, is a slice for the standard orientation. -/
theorem isFlowSlice_of_linearIndependent
    (hv : ContMDiff (𝓡 4) (𝓡 4).tangent ∞ fun x => (⟨x, v x⟩ : TangentBundle (𝓡 4) X))
    {U : Opens (EuclideanSpace ℝ (Fin 3))} [PreconnectedSpace U]
    {γ : EuclideanSpace ℝ (Fin 3) → X} (hγ : ContMDiffOn (𝓡 3) (𝓡 4) ∞ γ U)
    (hli : ∀ y ∈ U, LinearIndependent ℝ (Fin.snoc (α := fun _ => EuclideanSpace ℝ (Fin 4))
      (fun i => differential (𝓡 3) (𝓡 4) γ y (EuclideanSpace.single i 1)) (-v (γ y)) :
        Fin 4 → EuclideanSpace ℝ (Fin 4)))
    {y₀ : U} (h : IsPositiveTangentFrame oX
      (sliceTuple v γ fun i => ⟨(y₀ : EuclideanSpace ℝ (Fin 3)), EuclideanSpace.single i 1⟩)) :
    IsFlowSlice oX v ((standardOrientation 3).restrict U) (γ ∘ Subtype.val) := by
  have hval : ContMDiff (𝓡 3) (𝓡 3) ∞ (Subtype.val : U → EuclideanSpace ℝ (Fin 3)) :=
    contMDiff_subtype_val
  refine IsFlowSlice.mk_of_exists (hγ.comp_contMDiff hval fun y => y.2) fun y => ?_
  have hpos : ∀ z : U, IsPositiveTangentFrame oX
      (sliceTuple v γ fun i => ⟨(z : EuclideanSpace ℝ (Fin 3)), EuclideanSpace.single i 1⟩) := by
    intro z
    let w : U → Fin 4 → EuclideanSpace ℝ (Fin 4) := fun z =>
      Fin.snoc (α := fun _ => EuclideanSpace ℝ (Fin 4))
        (fun i => differential (𝓡 3) (𝓡 4) γ z.1 (EuclideanSpace.single i 1)) (-v (γ z.1))
    have heq : ∀ z : U, (fun k => (⟨γ z.1, w z k⟩ : TangentBundle (𝓡 4) X)) =
        sliceTuple v γ fun i => ⟨z.1, EuclideanSpace.single i 1⟩ := fun z => by
      funext k
      refine Fin.lastCases ?_ (fun j => ?_) k
      · simp only [w, Fin.snoc_last, sliceTuple_last]
      · simp only [w, Fin.snoc_castSucc, sliceTuple_castSucc]
        rfl
    rw [← heq]
    refine IsPositiveTangentFrame.of_path (b := fun z : U => γ z.1) (w := w)
      finrank_euclideanSpace_fin (fun k => ?_) (fun z => hli z z.2) (s₀ := y₀) (heq y₀ ▸ h) z
    refine Fin.lastCases ?_ (fun j => ?_) k
    · simp only [w, Fin.snoc_last]
      exact continuous_neg_field hv (hγ.comp_contMDiff hval fun y => y.2).continuous
    · simp only [w, Fin.snoc_castSucc]
      have hpair : Continuous fun z : U =>
          (⟨z.1, EuclideanSpace.single j 1⟩ : TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3))) :=
        (tangentBundleModelSpaceHomeomorph (𝓡 3)).symm.continuous.comp
          (continuous_subtype_val.prodMk continuous_const)
      refine ((hγ.continuousOn_tangentMapWithin (by simp) U.isOpen.uniqueMDiffOn).comp_continuous
        hpair fun z => z.2).congr fun z => ?_
      refine (tangentMapWithin_eq_tangentMap (U.isOpen.uniqueMDiffWithinAt z.2)
        ((hγ.contMDiffAt (U.isOpen.mem_nhds z.2)).mdifferentiableAt (by simp))).trans ?_
      rfl
  have hb := ManifoldOrientation.bijective_differential_val (I := 𝓡 3) U y
  choose e₀ he₀ using fun i : Fin 3 => hb.2 (EuclideanSpace.single i 1)
  let e : Fin 3 → TangentBundle (𝓡 3) U := fun i => ⟨y, e₀ i⟩
  have hmap : (fun i => tangentMap (𝓡 3) (𝓡 3) (Subtype.val : U → _) (e i)) =
      fun i => (⟨y.1, EuclideanSpace.single i 1⟩ : TangentBundle (𝓡 3) _) :=
    funext fun i => TotalSpace.ext rfl (heq_of_eq (he₀ i))
  refine ⟨e, fun _ => rfl, ⟨y, finrank_euclideanSpace_fin, fun _ => rfl, ?_⟩, ?_⟩
  · obtain ⟨hfr, hiff⟩ := (standardOrientation 3).isOrientationPreserving_restrict U y
    refine (hiff _).2 ?_
    refine (congrArg (IsPositiveFrame _) (funext fun i => ?_)).mpr
      (PuncturedSum.isPositiveFrame_single 3 y.1)
    exact (he₀ _).trans rfl
  · rw [← IsFlowSlice.sliceTuple_comp ((hγ.contMDiffAt (U.isOpen.mem_nhds y.2)).mdifferentiableAt
      (by simp)) (hval.mdifferentiable (by simp) y) (fun _ => rfl), hmap]
    exact hpos y

end Canon

end
