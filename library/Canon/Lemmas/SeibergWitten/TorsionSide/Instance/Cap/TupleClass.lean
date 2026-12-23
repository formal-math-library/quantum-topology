/-
The class of a field of a closed cut manifold from the classes on the pieces.
-/
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.CutDatum.Neck
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Degree.Cut

/-!
# The class of a tuple

For a neck of matched data the frames of the pieces keep the planes of the data far out on the
ends.  So a field of a closed cut manifold which is horizontal along the seams, with the
directions of fields of the data on the pieces, has as class the sum of their pushed classes,
shifted by half the difference of the pushed centres and the centre of the manifold.

## Main results

* `SeibergWitten.TorsionSide.TorusCut.Neck.coeff_two_pieceFrame`: the planes.
* `SeibergWitten.TorsionSide.TorusCut.Neck.fieldClass_eq_add_sum`: the class.
-/

open scoped Manifold ContDiff Topology Matrix
open Set Filter Function Module Manifold

noncomputable section

namespace SeibergWitten.TorsionSide.TorusCut.Neck

open Cylinder

variable {M : TorusManifold} {ι : Type} {P : ι → TorusManifold} {C : TorusCut M P}
  {n : ι → ℕ} {b : ∀ a, Basis (Fin (n a)) ℤ (P a).H} {d : ∀ a, (P a).Data (b a)} {r : ℝ}

/-- **Far out the frame of a piece has the horizontal plane of its datum.** -/
theorem coeff_two_pieceFrame (N : C.Neck d) (h : C.IsMatched d r) (a : ι) {z : (P a).carrier}
    (hz : 5 / 2 < (d a).exhaustion z) :
    (d a).isFrame.coeff 2 z (N.pieceFrame a 0 z) = 0 ∧
      (d a).isFrame.coeff 2 z (N.pieceFrame a 1 z) = 0 := by
  obtain ⟨i, u, hu, rfl⟩ := (d a).exists_endMap_eq (show 0 < (d a).exhaustion z by linarith)
  rw [(d a).exhaustion_endMap i hu] at hz
  have hs : -1 < seamPush (u 2) := by
    have h1 := strictMono_seamPush hz
    rw [seamPush_eq_sub_three (by norm_num) le_rfl] at h1
    linarith
  obtain ⟨k, y, ε, hy, -, hε, -, hxy, hd⟩ := h.exists_mfderiv_pushed_flatField a i hs
  set z := (P a).endMap i ((d a).endCoord i) u
  have hframe : (d a).frame 2 z = ε 2 • N.pieceFrame a 2 z := by
    refine (C.isLocalDiffeomorph_pushed d a z).mfderivToContinuousLinearEquiv
      (by simp) |>.injective ?_
    show mfderiv (𝓡 3) (𝓡 3) (C.pushed d a) z ((d a).frame 2 z) =
      mfderiv (𝓡 3) (𝓡 3) (C.pushed d a) z (ε 2 • N.pieceFrame a 2 z)
    refine Eq.trans ?_ (map_smul (mfderiv (𝓡 3) (𝓡 3) (C.pushed d a) z) _ _).symm
    rw [← flatField_two (he := (d a).isFrame) (u := (d a).endField) z]
    refine (hd 2).trans ?_
    rw [N.mfderiv_pushed a z 2, hxy, smul_smul, mul_comm (ε 2)]
    congr 1
    refine Eq.trans ?_ ((N.isAdaptedFrame k).apply_eq y hy 2).symm
    simp [axisRotation_eq, Fin.sum_univ_three]
  let Q : Fin 3 → Fin 3 → ℝ := fun j l => (d a).isFrame.coeff l z (N.pieceFrame a j z)
  have hrow : N.pieceFrame a 2 z = ε 2 • (d a).frame 2 z := by
    rw [hframe, smul_smul, hε 2, one_smul]
  have h22 : ∀ l, Q 2 l = if l = 2 then ε 2 else 0 := fun l => by
    have hsum : N.pieceFrame a 2 z =
        ∑ j, (if j = 2 then ε 2 else 0) • (d a).frame j z := by simp [hrow]
    show (d a).isFrame.coeff l z (N.pieceFrame a 2 z) = _
    rw [hsum, (d a).isFrame.coeff_sum_smul (mem_univ z)]
  have key : ∀ j : Fin 3, j ≠ 2 → Q j 2 = 0 := fun j hj => by
    have h0 := congrFun (congrFun (N.frameMatrix_mul_transpose a z) j) 2
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_ne hj] at h0
    change ∑ l, Q j l * Q 2 l = 0 at h0
    rw [Fin.sum_univ_three, h22, h22, h22] at h0
    simp only [Fin.reduceEq, if_false, if_true, mul_zero, zero_add] at h0
    exact (mul_eq_zero.1 h0).resolve_right fun h' => by simpa [h'] using hε 2
  exact ⟨key 0 (by decide), key 1 (by decide)⟩

variable [Fintype ι] [∀ a, ConnectedSpace (P a).carrier]

/-- **The class of a tuple** on a closed cut manifold. -/
theorem fieldClass_eq_add_sum (N : C.Neck d) (h : C.IsMatched d r) (hM : M.numEnds = 0) {k : ℕ}
    {bM : Basis (Fin k) ℤ M.H} (dM : M.Data bM) {m : ∀ a, (P a).H}
    (hm : ∀ a, (P a).IsCentre (m a)) {mM : M.H} (hmM : M.IsCentre mM) {s : M.H}
    (hs : 2 • s + mM = ∑ a, TorusManifold.mapH (C.incl a) (m a)) {v : M.Field}
    (hv : IsEndField dM.isFrame dM.endField v)
    (hv2 : ∀ x ∈ C.seamRegion d 1, direction N.isFrame v x 2 = 0) {w : ∀ a, (P a).Field}
    (hw : ∀ a, IsEndField (d a).isFrame (d a).endField (w a))
    (hdir : ∀ a z, direction (N.isFrame_piece a) (w a) z =
      direction N.isFrame v (C.pushed d a z)) :
    dM.fieldClass mM v =
      s + ∑ a, TorusManifold.mapH (C.incl a) ((d a).fieldClass (m a) (w a)) := by
  classical
  have := M.compactSpace_of_numEnds_eq_zero hM
  have ho' : ∀ a z, (((N.isFrame_piece a).toBasisAt (mem_univ z)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = (P a).orientation.toFun z :=
    fun a z => (orientation_eq_of_det_frameMatrix_pos _ (d a).isFrame (N.isFrame_piece a)
      (by rw [N.det_frameMatrix]; exact zero_lt_one)).trans ((d a).orientation_eq z)
  have hout : ∀ x, (∀ a, x ∉ range (C.pushed d a)) →
      ∀ᶠ y in 𝓝 x, direction N.isFrame v y 2 = 0 := fun x hx => by
    have hmid : x ∈ C.seamMiddle d := by
      have h1 : x ∉ ⋃ a, range (C.pushed d a) := fun hm => by
        obtain ⟨a, ha⟩ := mem_iUnion.1 hm
        exact hx a ha
      rwa [IsMatched.iUnion_range_pushed, mem_compl_iff, not_not] at h1
    exact eventually_of_mem ((IsMatched.isOpen_seamRegion 1).mem_nhds
      (seamMiddle_subset_seamRegion one_pos hmid)) hv2
  refine bM.ext_elem fun j => ?_
  have hj : (bM.coord j (dM.fieldClass mM v) : ℝ) =
      bM.coord j (s + ∑ a, TorusManifold.mapH (C.incl a) ((d a).fieldClass (m a) (w a))) := by
    rw [TorusManifold.IsCentre.coord_fieldClass hmM dM hv j, TorusManifold.Data.degree,
      ← degree_eq_of_plane (K := univ) M.orientation N.isFrame N.orientation_eq dM.isFrame
        dM.orientation_eq (dM.contMDiff_circleMap j) (dM.isWindingHom_circleMap j).2.1
        hv.contMDiff hv.ne_zero isCompact_univ (fun x hx => absurd (mem_univ x) hx)
        (fun x hx => absurd (mem_univ x) hx) (fun x hx => absurd (mem_univ x) hx),
      TorusManifold.degree_eq_sum_fieldClass d N.isFrame N.orientation_eq N.isFrame_piece ho'
        (L := fun a => {z | (d a).exhaustion z ≤ 5 / 2}) (fun a => (d a).isCompact_le _)
        (fun a z hz => N.coeff_two_pieceFrame h a (not_le.1 hz))
        (fun a => (C.isLocalDiffeomorph_pushed d a).contMDiff) (C.isOpenEmbedding_pushed d)
        (C.preserves_pushed d) (C.disjoint_range_pushed d) hv.contMDiff hv.ne_zero isCompact_univ
        (fun x hx => absurd (mem_univ x) hx) hout hw hdir hm (dM.contMDiff_circleMap j)
        (α := (bM.coord j).toAddMonoidHom) (dM.isWindingHom_circleMap j)]
    simp only [C.mapH_pushed, ← hs, LinearMap.toAddMonoidHom_coe, map_add, map_nsmul,
      Int.cast_add]
    push_cast [nsmul_eq_mul]
    ring
  simpa [Basis.coord_apply] using Int.cast_injective hj

end SeibergWitten.TorsionSide.TorusCut.Neck

end
