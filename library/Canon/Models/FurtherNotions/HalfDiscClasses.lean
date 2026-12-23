/-
The isomorphism classes of half-discs without smaller half-discs.
-/
import Canon.Lemmas.FurtherNotions.CircleCapping.CapEmbeddings
import Canon.Lemmas.StatementNotions.OpenModuli.Discs.Existence
import Canon.Models.StatementNotions.OpenModuli.StripsAndDiscs

/-!
# Isomorphisms of half-discs

The class of a half-disc without smaller half-discs is given by the centres and the radii, up to
similarity.

## Main definitions

* `FurtherNotions.HalfDiscClasses.dilate`: half-discs `r` times as large.

## Main results

* `FurtherNotions.HalfDiscClasses.exists_isIso_iff`: half-discs are isomorphic if and only if they are
  similar.
* `FurtherNotions.HalfDiscClasses.enlarge_ne_dilate`: a strip that is glued to the outer boundary
  changes the class.
-/

open Set Filter Topology TopologicalSpace Manifold StatementNotions.OpenModuli
open scoped Manifold ContDiff

universe u

noncomputable section

namespace FurtherNotions.HalfDiscClasses

section Dilations

variable {k : ℕ} (D : HalfDiscs k) {r : ℝ} (hr : 0 < r)

theorem ext {D D' : HalfDiscs k} (h : D.point = D'.point) (h' : D.size = D'.size)
    (ho : D.outer = D'.outer) : D = D' := by
  cases D
  cases D'
  congr

/-- Half-discs `r` times as large. -/
def dilate : HalfDiscs k where
  point i := r * D.point i
  size i := r * D.size i
  outer := r * D.outer
  size_pos i := mul_pos hr (D.size_pos i)
  outer_pos := mul_pos hr D.outer_pos
  abs_add_le i := by
    rw [abs_mul, abs_of_pos hr, ← mul_add]
    exact mul_le_mul_of_nonneg_left (D.abs_add_le i) hr.le
  add_le i j h := by
    have := mul_le_mul_of_nonneg_left (D.add_le i j h) hr.le
    linarith

theorem affineMap_mem_region_dilate {x : EuclideanHalfSpace 2} :
    affineMap 0 r hr.le x ∈ (dilate D hr).region ↔ x ∈ D.region := by
  have h (i) : (affineMap 0 r hr.le x).1 - realPoint (r * D.point i) =
      r • (x.1 - realPoint (D.point i)) := by
    show realPoint 0 + r • x.1 - _ = _
    ext j
    fin_cases j <;> simp [realPoint, mul_sub]
  show ‖(affineMap 0 r hr.le x).1‖ < 8 * (r * D.outer) ∧
    (∀ i, r * D.size i < ‖(affineMap 0 r hr.le x).1 - realPoint (r * D.point i)‖) ↔
      ‖x.1‖ < 8 * D.outer ∧ ∀ i, D.size i < ‖x.1 - realPoint (D.point i)‖
  simp only [h, norm_smul, Real.norm_of_nonneg hr.le, norm_affineMap_zero, mul_left_comm (8 : ℝ) r,
    mul_lt_mul_iff_right₀ hr]

/-- The dilation of the surfaces. -/
def dilation (x : D.region) : (dilate D hr).region := ⟨_, (affineMap_mem_region_dilate D hr).2 x.2⟩

theorem surjective_dilation : Function.Surjective (dilation D hr) := fun x =>
  have e : affineMap 0 r hr.le ((affineDiffeo 0 r hr).symm x.1) = x.1 :=
    (affineDiffeo 0 r hr).apply_symm_apply x.1
  ⟨⟨_, (affineMap_mem_region_dilate D hr).1 (e.symm ▸ x.2)⟩, Subtype.ext e⟩

theorem count_dilate (t : ℝ) : (dilate D hr).count (r * t) = D.count t :=
  Fin.ext <| by
    rw [HalfDiscs.coe_count, HalfDiscs.coe_count]
    exact congrArg Finset.card (Finset.filter_congr fun i _ => mul_lt_mul_iff_right₀ hr)

/-- Half-discs in a larger one are not similar to the same half-discs in a smaller one. -/
theorem enlarge_ne_dilate {R : ℝ} (hR : 1 < R) (i : Fin k) : D.enlarge hR.le ≠ dilate D hr :=
  fun h => by
    have h1 : D.size i = r * D.size i := congrArg (fun D : HalfDiscs k => D.size i) h
    have h2 : D.outer * R = r * D.outer := congrArg HalfDiscs.outer h
    rw [(mul_eq_right₀ (D.size_pos i).ne').1 h1.symm, one_mul, mul_eq_left₀ D.outer_pos.ne'] at h2
    exact hR.ne' h2

end Dilations

/-- An affine map of the half-plane is determined by its value at an interior point. -/
theorem eq_of_affineMap_eq {p r p' r' : ℝ} {hr : 0 ≤ r} {hr' : 0 ≤ r'} {z : EuclideanHalfSpace 2}
    (hz : z.1 0 ≠ 0) (h : affineMap p r hr z = affineMap p' r' hr' z) : p = p' ∧ r = r' := by
  have h' : realPoint p + r • z.1 = realPoint p' + r' • z.1 := congrArg Subtype.val h
  have h0 := congrArg (fun v : Plane => v 0) h'
  have h1 := congrArg (fun v : Plane => v 1) h'
  simp only [realPoint, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
    Matrix.cons_val_one, zero_add, mul_eq_mul_right_iff, hz, or_false] at h0 h1
  exact ⟨add_right_cancel (h0 ▸ h1), h0⟩

variable {L : Type u} {α : OpenClosedBoundary L} (hα : α.numClosed = 0) (D D' : HalfDiscs α.numOpen)
  (a : Fin (α.numOpen + 1) → L) (hs : ∀ i, α.src i = a i.castSucc) (ht : ∀ i, α.tgt i = a i.succ)
  (n : ℕ)

/-- Half-discs are isomorphic to similar ones. -/
theorem isIso_dilation {r : ℝ} (hr : 0 < r) : SurfaceFamily.IsIso (D.family hα a hs ht n)
    ((dilate D hr).family hα a hs ht n) fun _ => dilation D hr := by
  have h := SurfaceFamily.isEmbedding_of_holomorphic
    (X := D.family hα a hs ht n) (Y := (dilate D hr).family hα a hs ht n)
    (isEmbeddingFamily_of_coe_eq_affineMap (f := dilation D hr) hr (fun _ => rfl) n)
    (fun _ => mfderiv_planeI_of_coe_eq_affineMap (f := dilation D hr) hr fun _ => rfl)
    fun b x y h => by
      have h' : y.1.1 = affineMap 0 r hr.le x.1.1 := congrArg Subtype.val h.symm
      show a ((dilate D hr).count (y.1.1.1 1)) = a (D.count (x.1.1.1 1))
      rw [h', HalfDiscs.affineMap_apply_one, zero_add, count_dilate]
  refine ⟨h.1, fun _ => surjective_dilation D hr, fun b x _ => h.2 b x,
    fun i b z => Subtype.ext ?_, fun j b z => Subtype.ext ?_⟩
  · exact (affineMap_affineMap hr.le (D.size_pos i).le z.1).trans (by simp only [zero_add]; rfl)
  · exact (affineMap_affineMap hr.le D.outer_pos.le z.1).trans (by
      simp only [mul_zero, add_zero]; rfl)

variable {hα D D' a hs ht n}

/-- Isomorphic half-discs are similar, if there are smaller half-discs in them. -/
theorem exists_eq_dilate_of_isIso {φ : ExtendedSimplex n → D.region → D'.region}
    (h : SurfaceFamily.IsIso (D.family hα a hs ht n) (D'.family hα a hs ht n) φ)
    (i₀ : Fin α.numOpen) : ∃ (r : ℝ) (hr : 0 < r), D' = dilate D hr := by
  let b : ExtendedSimplex n := (ExtendedSimplex.chart n).symm 0
  let r := D'.size i₀ / D.size i₀
  have hr : 0 < r := div_pos (D'.size_pos i₀) (D.size_pos i₀)
  let c := D'.point i₀ - r * D.point i₀
  have : SimplyConnectedSpace D.region := D.simplyConnectedSpace_region
  let z : halfAnnulus := ⟨⟨!₂[2, 0], by simp⟩, by simp [EuclideanSpace.norm_eq], by
    simp [EuclideanSpace.norm_eq]; norm_num⟩
  let ι : D'.region → (⊤ : Opens (EuclideanHalfSpace 2)) := fun x => ⟨x.1, trivial⟩
  let ψ : D.region → (⊤ : Opens (EuclideanHalfSpace 2)) := fun x =>
    ⟨affineMap c r hr.le x.1, trivial⟩
  have hι : ∀ x, (ι x).1 = affineMap 0 1 zero_le_one x.1 := fun x => (affineMap_zero_one x.1).symm
  have hφ := h.isSmoothEmbedding.1.isLocalDiffeomorph_apply b
  have hι' := isLocalDiffeomorph_of_coe_eq_affineMap one_pos hι
  have hx (x : D.region) : ¬ IsExceptional x := by
    have h1 : ¬ IsExceptional (D.outgoing z) :=
      FurtherNotions.CircleCapping.not_isExceptional_outgoing (SurfaceFamily.toOpenClosed
        (α := ⟨α, hα⟩) (β := ⟨.interval (a 0) (a (Fin.last _)), rfl⟩) (D.family hα a hs ht n))
          (0 : Fin 1) b z
    rw [IsExceptional, PreconnectedSpace.connectedComponent_eq_univ] at h1 ⊢
    exact h1
  have key : ι ∘ φ b = ψ := by
    refine FurtherNotions.CircleCapping.eq_of_eventually_eq
      (isComplexFamily_planeI 0 (M := D.region) fun _ _ => rfl)
      (isComplexFamily_planeI 0 (M := (⊤ : Opens (EuclideanHalfSpace 2))) fun _ _ => rfl)
      (fun x => IsLocalDiffeomorphAt.comp (hf := hφ x) (hg := hι' (φ b x)))
      (isLocalDiffeomorph_of_coe_eq_affineMap hr fun _ => rfl) (fun x v => ?_)
      (mfderiv_planeI_of_coe_eq_affineMap hr fun _ => rfl)
      (x₀ := D.incoming i₀ z) ?_
    · have h1 := mfderiv_comp (I := 𝓡∂ 2) (I' := 𝓡∂ 2) (I'' := 𝓡∂ 2) (g := ι) (f := φ b) x
        (hι'.mdifferentiable (by simp) _) (hφ.mdifferentiable (by simp) x)
      exact (DFunLike.congr_fun h1 _).trans (((congrArg _ (h.holomorphic b x (hx x) v)).trans
        (mfderiv_planeI_of_coe_eq_affineMap one_pos hι _ _)).trans
          (congrArg planeI (DFunLike.congr_fun h1 v).symm))
    · have ho : IsOpen (range (D.incoming i₀)) :=
        (isLocalDiffeomorph_of_coe_eq_affineMap (D.size_pos i₀) fun _ => rfl).isOpen_range
      filter_upwards [ho.mem_nhds (mem_range_self z)]
      rintro _ ⟨w, rfl⟩
      refine Subtype.ext ((congrArg Subtype.val (h.incoming i₀ b w)).trans ?_)
      refine Eq.trans ?_ (affineMap_affineMap hr.le (D.size_pos i₀).le w.1).symm
      show affineMap (D'.point i₀) (D'.size i₀) (D'.size_pos i₀).le w.1 = _
      congr 1
      · exact (sub_add_cancel _ _).symm
      · exact (div_mul_cancel₀ _ (D.size_pos i₀).ne').symm
  have hz : z.1.1 0 ≠ 0 := by simp [z]
  have ho := eq_of_affineMap_eq (hr := D'.outer_pos.le) hz
    ((congrArg Subtype.val (h.outgoing (0 : Fin 1) b z)).symm.trans
      ((congrArg Subtype.val (congrFun key (D.outgoing z))).trans
        (affineMap_affineMap hr.le D.outer_pos.le z.1)))
  have hi (i) := eq_of_affineMap_eq (hr := (D'.size_pos i).le) hz
    ((congrArg Subtype.val (h.incoming i b z)).symm.trans
      ((congrArg Subtype.val (congrFun key (D.incoming i z))).trans
        (affineMap_affineMap hr.le (D.size_pos i).le z.1)))
  have hc : c = 0 := by simpa using ho.1.symm
  exact ⟨r, hr, ext (funext fun i => (hi i).1.trans (by rw [hc, zero_add]; rfl))
    (funext fun i => (hi i).2) ho.2⟩

/-- Half-discs are isomorphic if and only if they are similar. -/
theorem exists_isIso_iff :
    (∃ φ, SurfaceFamily.IsIso (D.family hα a hs ht n) (D'.family hα a hs ht n) φ) ↔
      ∃ (r : ℝ) (hr : 0 < r), D' = dilate D hr := by
  refine ⟨fun ⟨φ, h⟩ => ?_, fun ⟨r, hr, h⟩ => h ▸ ⟨_, isIso_dilation hα D a hs ht n hr⟩⟩
  rcases isEmpty_or_nonempty (Fin α.numOpen) with hi | ⟨⟨i₀⟩⟩
  · exact ⟨D'.outer / D.outer, div_pos D'.outer_pos D.outer_pos, ext (Subsingleton.elim _ _)
      (Subsingleton.elim _ _) (div_mul_cancel₀ _ D.outer_pos.ne').symm⟩
  · exact exists_eq_dilate_of_isIso h i₀

end FurtherNotions.HalfDiscClasses

end
