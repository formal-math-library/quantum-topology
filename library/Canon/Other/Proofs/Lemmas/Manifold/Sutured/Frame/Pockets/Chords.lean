import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Pockets.Groups
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Pockets.OuterParts
import Canon.Other.Proofs.Lemmas.Topology.CircleGaps

/-!
# The chords of a pocket

The rim of the piece of a pocket alternates between arcs of the sheet and segments in the edge. The
rim of a patch alternates between arcs of the piece and chords, which are the components of the
edge in the patch. So each end of an arc is joined by a chord to one other end, and a patch without
arcs has as rim one circle of the edge off the piece.

## Main results

* `Canon.Sutured.Frame.IsPocket.exists_piece_circle`
* `Canon.Sutured.Frame.IsPocket.exists_chord`
* `Canon.Sutured.Frame.IsPocket.disjoint_patch_of_disjoint`
-/

noncomputable section

open Set Filter Topology Function Metric
open scoped Manifold ContDiff Real

namespace Canon.Sutured.Frame.IsPocket

/-- A component of a part of a set stays in one component of the set. -/
private theorem component_eq {X : Type*} [TopologicalSpace X] {A B E : Set X} {x : X}
    (hx : x ∈ A ∩ E ∩ B) :
    connectedComponentIn (A ∩ E ∩ B) x =
      connectedComponentIn (connectedComponentIn (A ∩ B) x ∩ E) x := by
  refine Subset.antisymm (isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn hx) fun y hy => ⟨?_, (connectedComponentIn_subset _ _ hy).1.2⟩)
    (connectedComponentIn_mono _ fun y hy =>
      ⟨⟨(connectedComponentIn_subset _ _ hy.1).1, hy.2⟩, (connectedComponentIn_subset _ _ hy.1).2⟩)
  exact connectedComponentIn_mono _ (fun v hv => show v ∈ A ∩ B from ⟨hv.1.1, hv.2⟩) hy

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [T2Space N] [IsManifold (𝓡 3) ∞ N] [SigmaCompactSpace N]
  {O : Set N} {P : Piece N} {φ : N → ℂ} {F : Frame O P} {z : N} {s σ : ℝ} {R : Set N}
  {n : ℕ} {arc part : Fin n → Set N}
  (h : F.IsPocket φ z s σ R) (hφ : P.IsSheet φ) (hpos : F.IsTransversal φ)
  (A : F.HasOuterParts φ z arc part)
include h hφ hpos A

omit [SigmaCompactSpace N] in
/-- An arc is an embedded path with its two ends in the edge alone. -/
theorem exists_arc_path (j : Fin n) : ∃ e : ℝ → N, ContinuousOn e (Icc 0 1) ∧
    InjOn e (Icc 0 1) ∧ e '' Icc 0 1 = arc j ∧ arc j ∩ P.edge = {e 0, e 1} := by
  obtain ⟨g, hg, hgi, hup, hlow⟩ := A.exists_discMap j
  have hπ := Real.pi_pos
  have hm : MapsTo (fun t => anglePoint (π * t)) (Icc 0 1) (closedBall 0 1) :=
    fun t _ => mem_closedBall_zero_iff.2 (norm_anglePoint _).le
  have him : ∀ t, (anglePoint (π * t)).im = Real.sin (π * t) := fun t =>
    Complex.exp_ofReal_mul_I_im _
  have harc : (fun t => g (anglePoint (π * t))) '' Icc 0 1 = arc j := by
    rw [← hup]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨t, ht, rfl⟩
      exact mem_image_of_mem g ⟨norm_anglePoint _, him t ▸
        Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [ht.1]) (by nlinarith [ht.2])⟩
    · rintro _ ⟨w, ⟨hw, hwi⟩, rfl⟩
      have he : anglePoint w.arg = w := by
        simpa [anglePoint, hw] using Complex.norm_mul_exp_arg_mul_I w
      refine ⟨w.arg / π, ⟨div_nonneg (Complex.arg_nonneg_iff.2 hwi) hπ.le,
        (div_le_one hπ).2 (Complex.arg_le_pi w)⟩, ?_⟩
      show g (anglePoint (π * (w.arg / π))) = g w
      rw [mul_div_cancel₀ _ hπ.ne', he]
  refine ⟨_, hg.continuousOn.comp (by fun_prop : Continuous fun t : ℝ => anglePoint (π * t)
    ).continuousOn hm, fun u hu v hv huv => ?_, harc, ?_⟩
  · have := injOn_anglePoint (w := -(π / 2)) (a := 0) (b := π) (by linarith) (by linarith)
      ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩ ⟨by nlinarith [hv.1], by nlinarith [hv.2]⟩
      (hg.injOn (hm hu) (hm hv) huv)
    exact mul_left_cancel₀ hπ.ne' this
  refine Subset.antisymm ?_ (fun x hx => ?_)
  · intro x hx
    obtain ⟨t, ht, rfl⟩ := harc.ge hx.1
    obtain ⟨w, ⟨hw, hwi⟩, hwe⟩ :=
      hlow.ge ⟨A.arc_subset_part j hx.1, .inl hx.2⟩
    obtain rfl : w = anglePoint (π * t) :=
      hg.injOn (mem_closedBall_zero_iff.2 hw.le) (hm ht) hwe
    rw [him] at hwi
    rcases ht.1.eq_or_lt with rfl | h0
    · exact .inl rfl
    rcases ht.2.eq_or_lt with rfl | h1
    · exact .inr rfl
    exact absurd hwi (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith)).not_ge
  · obtain ⟨t, ht, rfl⟩ : ∃ t ∈ ({0, 1} : Set ℝ), g (anglePoint (π * t)) = x := by
      rcases hx with rfl | rfl
      exacts [⟨0, .inl rfl, rfl⟩, ⟨1, .inr rfl, rfl⟩]
    have hti : t ∈ Icc (0 : ℝ) 1 := by rcases ht with rfl | rfl <;> simp
    have hmem := harc.subset (mem_image_of_mem _ hti)
    refine ⟨hmem, ?_⟩
    have hl := hlow.subset (mem_image_of_mem g
      (show ‖anglePoint (π * t)‖ = 1 ∧ (anglePoint (π * t)).im ≤ 0 from
        ⟨norm_anglePoint _, by rw [him]; rcases ht with rfl | rfl <;> simp⟩))
    refine hl.2.resolve_right fun hc => ?_
    obtain ⟨i, hi⟩ := mem_iUnion.1 hc
    exact (h.core_neg_of_mem_closure_piece hpos hφ.contMDiff.continuous
      (A.arc_subset_closure j hmem) i).ne hi

/-- The rim of the piece is run round by angles with the arcs as intervals. -/
theorem exists_piece_circle : ∃ (q : ℂ → N) (a b : Fin n → ℝ)
    (hC : CircleArcsData (fun t => q (anglePoint t)) a b),
    IsDiscMap q ∧ q '' closedBall 0 1 = closure (F.openPiece φ z) ∧
    q '' ball 0 1 = F.openPiece φ z ∧
    q '' sphere 0 1 = closure (F.openPiece φ z) ∩ (P.edge ∪ φ ⁻¹' {1}) ∧
    range (fun t => q (anglePoint t)) = q '' sphere 0 1 ∧
    hC.rest = closure (F.openPiece φ z) ∩ P.edge ∧
    hC.ends = closure (F.openPiece φ z) ∩ (P.edge ∩ φ ⁻¹' {1}) ∧
    ∀ k, (fun t => q (anglePoint t)) '' Icc (a k) (b k) = arc k ∧
      ({q (anglePoint (a k)), q (anglePoint (b k))} : Set N) = arc k ∩ P.edge := by
  obtain ⟨q, hq, hqc, hqb, hqs⟩ := h.exists_disc_closure_piece hφ hpos
  obtain ⟨a, b, hC, hrange, hrest, hends, hk⟩ := hq.exists_circleArcsData (E := P.edge) (A := arc)
    (h.exists_arc_path hφ hpos A)
    (fun k x hx => hqs.ge ⟨A.arc_subset_closure k hx, .inr (A.eq_one_of_mem_arc hx)⟩)
    (fun i j hij => (A.disjoint hij).mono (A.arc_subset_part i) (A.arc_subset_part j))
    fun x hx => by
      obtain ⟨hxK, hx | hx⟩ := hqs.subset hx
      exacts [.inl hx, .inr (A.iUnion_arc.subset ⟨hxK, hx⟩)]
  refine ⟨q, a, b, hC, hq, hqc, hqb, hqs, hrange, ?_, ?_, hk⟩
  · rw [hrest, hqs, inter_assoc, union_inter_cancel_left]
  · rw [hends, ← A.iUnion_arc, inter_assoc, inter_comm (φ ⁻¹' {1})]

variable [SimplyConnectedSpace N]
  (hm : P.MeetsEdge φ)
  (hinc : ∀ a : {y | 0 < P.height y ∧ φ y = 1}, Injective (FundamentalGroup.map
    (⟨Set.inclusion fun _ h => h.1, continuous_inclusion _⟩ :
      C({y | 0 < P.height y ∧ φ y = 1}, {y | 0 < P.height y})) a))
include hm hinc

/-- The rim of a patch with arcs is run round by angles with its arcs as intervals. -/
private theorem exists_patch_circle {x : N} (hx : x ∈ closure R ∩ φ ⁻¹' {1}) :
    ∃ (g : ℂ → N)
      (a b : {j // arc j ⊆ connectedComponentIn (closure R ∩ φ ⁻¹' {1}) x} → ℝ)
      (hC : CircleArcsData (fun t => g (anglePoint t)) a b),
      hC.rest = connectedComponentIn (closure R ∩ φ ⁻¹' {1}) x ∩ P.edge ∧
      hC.ends = connectedComponentIn (closure R ∩ φ ⁻¹' {1}) x ∩
        (closure (F.openPiece φ z) ∩ P.edge) ∧
      ∀ k, ({g (anglePoint (a k)), g (anglePoint (b k))} : Set N) = arc k ∩ P.edge := by
  obtain ⟨g, hg, -, hgs⟩ := h.exists_patch hφ hpos hm hinc hx
  set C := connectedComponentIn (closure R ∩ φ ⁻¹' {1}) x
  have hcov : C ∩ closure (F.openPiece φ z) = ⋃ k : {j // arc j ⊆ C}, arc k := by
    refine Subset.antisymm (fun y hy => ?_) (iUnion_subset fun k => subset_inter k.2
      (A.arc_subset_closure k))
    obtain ⟨j, hyj, hjC⟩ := h.exists_arc_of_mem_patch hφ A hy.1 hy.2
    exact mem_iUnion_of_mem ⟨j, hjC⟩ hyj
  obtain ⟨a, b, hC, -, hrest, hends, hk⟩ := hg.exists_circleArcsData (E := P.edge)
    (A := fun k : {j // arc j ⊆ C} => arc k)
    (fun k => h.exists_arc_path hφ hpos A k)
    (fun k y hy => hgs.ge ⟨k.2 hy, .inr (A.arc_subset_closure k hy)⟩)
    (fun i j hij => (A.disjoint fun e => hij (Subtype.ext e)).mono
      (A.arc_subset_part i) (A.arc_subset_part j))
    (fun y hy => by
      obtain ⟨hyC, hy | hy⟩ := hgs.subset hy
      exacts [.inl hy, .inr (hcov.subset ⟨hyC, hy⟩)])
  refine ⟨g, a, b, hC, ?_, ?_, fun k => (hk k).2⟩
  · rw [hrest, hgs, inter_assoc, union_inter_cancel_left]
  · rw [hends, ← hcov, inter_assoc]

/-- An end of an arc is joined by a chord to one other end, and to the other end of its arc only if
the patch has no other arc. -/
theorem exists_chord {x : N} (hx : x ∈ closure (F.openPiece φ z) ∩ (P.edge ∩ φ ⁻¹' {1})) :
    ∃ y ∈ closure (F.openPiece φ z) ∩ (P.edge ∩ φ ⁻¹' {1}), y ≠ x ∧
      connectedComponentIn (closure R ∩ P.edge ∩ φ ⁻¹' {1}) x ∩ closure (F.openPiece φ z) =
        {x, y} ∧
      (∃ e : ℝ → N, Continuous e ∧ InjOn e (Icc 0 1) ∧ e 0 = x ∧ e 1 = y ∧
        e '' Icc 0 1 = connectedComponentIn (closure R ∩ P.edge ∩ φ ⁻¹' {1}) x) ∧
      ∀ j, x ∈ arc j → y ∈ arc j → ∀ k,
        arc k ⊆ connectedComponentIn (closure R ∩ φ ⁻¹' {1}) x → k = j := by
  obtain ⟨hxK, hxe, hx1⟩ := hx
  have hxT : x ∈ closure R ∩ P.edge ∩ φ ⁻¹' {1} :=
    ⟨⟨h.closure_piece_subset hφ hxK, hxe⟩, hx1⟩
  have hxG : x ∈ closure R ∩ φ ⁻¹' {1} := ⟨hxT.1.1, hx1⟩
  obtain ⟨g, a, b, hC, hrest, hends, hk⟩ := h.exists_patch_circle hφ hpos A hm hinc hxG
  obtain ⟨j, hxj, hjC⟩ := h.exists_arc_of_mem_patch hφ A (mem_connectedComponentIn hxG) hxK
  have hxp : x ∈ arc j ∩ P.edge := ⟨hxj, hxe⟩
  rw [← hk ⟨j, hjC⟩] at hxp
  obtain ⟨y, hy, hne, hcomp, hpath, hself⟩ := hC.exists_partner (j := ⟨j, hjC⟩) hxp
  have hG := component_eq hxT
  rw [← hrest] at hG
  rw [← hG] at hcomp hpath
  rw [hends] at hy
  refine ⟨y, ⟨hy.2.1, hy.2.2, (connectedComponentIn_subset _ _ hy.1).2⟩, hne, ?_, hpath,
    fun i hxi hyi k hk' => ?_⟩
  · rw [← hcomp, hends]
    refine Subset.antisymm (fun v hv => ⟨hv.1, ?_, hv.2, ?_⟩) fun v hv => ⟨hv.1, hv.2.2.1⟩
    · rw [hG] at hv
      exact (hrest.subset (connectedComponentIn_subset _ _ hv.1)).1
    · exact (connectedComponentIn_subset _ _ hv.1).1.2
  · obtain rfl : i = j := by_contra fun hij => disjoint_left.1 (A.disjoint hij)
      (A.arc_subset_part i hxi) (A.arc_subset_part j hxj)
    have hyp : y ∈ arc i ∩ P.edge := ⟨hyi, hy.2.2⟩
    rw [← hk ⟨i, hjC⟩] at hyp
    exact congrArg Subtype.val (hself hyp ⟨k, hk'⟩)

/-- A component of the edge at the sheet off the piece is in a patch off the piece. -/
theorem disjoint_patch_of_disjoint {x : N} (hx : x ∈ closure R ∩ P.edge ∩ φ ⁻¹' {1})
    (hK : Disjoint (connectedComponentIn (closure R ∩ P.edge ∩ φ ⁻¹' {1}) x)
      (closure (F.openPiece φ z))) :
    Disjoint (connectedComponentIn (closure R ∩ φ ⁻¹' {1}) x) (closure (F.openPiece φ z)) := by
  have hxG : x ∈ closure R ∩ φ ⁻¹' {1} := ⟨hx.1.1, hx.2⟩
  set C := connectedComponentIn (closure R ∩ φ ⁻¹' {1}) x
  refine disjoint_left.2 fun v hv hvK => ?_
  obtain ⟨g, a, b, hC, hrest, hends, -⟩ := h.exists_patch_circle hφ hpos A hm hinc hxG
  obtain ⟨j, -, hjC⟩ := h.exists_arc_of_mem_patch hφ A hv hvK
  have : Nonempty {j // arc j ⊆ C} := ⟨⟨j, hjC⟩⟩
  obtain ⟨y, hy, hyc⟩ :=
    hC.exists_end_mem_component (hrest.ge ⟨mem_connectedComponentIn hxG, hx.1.2⟩)
  rw [hrest, ← component_eq hx] at hyc
  exact disjoint_left.1 hK hyc (hends.subset hy).2.1

end Canon.Sutured.Frame.IsPocket

end
