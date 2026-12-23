/-
The two ends of a segment of the boundary of an open-closed surface, in the order in which the
boundary runs.
-/
import Canon.AlgebraicTopology.TQFT.OpenClosed.FieldTheory
import Canon.Lemmas.Checks.Skein.BoundaryEdges
import Canon.Lemmas.Manifold.Orientation.UniformSign
import Canon.Lemmas.Skein.CornerOrder
import Canon.Lemmas.StatementNotions.OpenModuli.BoundaryCollars

/-!
# The ends of the segments of a surface

The boundary of a compact oriented surface consists of circles, and a segment of the boundary is an
arc of one of them.  Hence every segment runs along the boundary orientation or against it, and it
has an upper end, where the boundary orientation enters it, and a lower end, where it leaves it.
Different segments of an open-closed surface have different upper and different lower ends, since
near a common end they would share more than their ends.

## Main definitions and results

* `OpenClosedTFT.CircleCovers`: the boundary circles, each with an orientation-preserving map of the
  half-plane round its collar.
* `OpenClosedTFT.CircleCovers.exists_isOrientedHalfDisc`: an arc is the edge of a chart.
* `OpenClosedTFT.CircleCovers.exists_arc`: a segment is an arc.
* `OpenClosedTFT.exists_ends`: the lower and the upper ends of the segments of a surface.
-/

open Set Function Topology Manifold
open scoped Manifold ContDiff

noncomputable section

namespace OpenClosedTFT

open Skein Skein.HalfPlaneBoundary

variable {S : Type*} [TopologicalSpace S] [T2Space S] [CompactSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]

/-- The boundary circles of an oriented surface, each with a map of the half-plane that runs round
its collar. -/
structure CircleCovers (o : Manifold.Orientation (𝓡∂ 2) S) (ι : Type*) where
  /-- The circles. -/
  circle : ι → Circle → S
  /-- The maps of the half-plane. -/
  cover : ι → EuclideanHalfSpace 2 → S
  /-- The circles are continuous. -/
  continuous_circle : ∀ i, Continuous (circle i)
  /-- The circles are injective and disjoint. -/
  eq_of_circle_eq : ∀ i z j w, circle i z = circle j w → i = j ∧ z = w
  /-- The circles cover the boundary. -/
  exists_circle_eq : ∀ x ∈ (𝓡∂ 2).boundary S, ∃ i z, circle i z = x
  /-- The boundary line runs round the circle. -/
  cover_bpt : ∀ i u, cover i (bpt u) = circle i (Circle.exp u)
  /-- The maps of the half-plane are smooth. -/
  contMDiff_cover : ∀ i, ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ (cover i)
  /-- The maps of the half-plane preserve orientation. -/
  preserves_cover : ∀ i, halfPlaneOrientation.Preserves o (cover i)
  /-- Only the boundary line goes to the boundary. -/
  cover_mem_boundary_iff : ∀ i x, cover i x ∈ (𝓡∂ 2).boundary S ↔ x.1 0 = 0
  /-- Points with the same image differ by full turns. -/
  eq_of_cover_eq : ∀ i x y, cover i x = cover i y →
    x.1 0 = y.1 0 ∧ Circle.exp (x.1 1) = Circle.exp (y.1 1)

/-- The boundary of a compact oriented surface has such circles. -/
theorem nonempty_circleCovers (o : Manifold.Orientation (𝓡∂ 2) S) :
    Nonempty (CircleCovers o (ConnectedComponents ((𝓡∂ 2).boundary S))) := by
  obtain ⟨c, hc, hci, hcd, hcs⟩ := StatementNotions.OpenModuli.exists_circle_collars o
  -- the map of the half-plane before its direction is chosen
  let R : ConnectedComponents ((𝓡∂ 2).boundary S) → EuclideanHalfSpace 2 → S := fun i x =>
    c i (Prod.map id Circle.exp (Checks.BoundaryEdges.halfPlaneProd x))
  have hR : ∀ i, IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ (R i) := fun i x => by
    have h2 := (Diffeomorph.refl (𝓡∂ 1) (EuclideanHalfSpace 1) ∞).isLocalDiffeomorph.prodMap
      Manifold.isLocalDiffeomorph_circleExp
    exact IsLocalDiffeomorphAt.comp (𝓡∂ 2) S (IsLocalDiffeomorphAt.comp ((𝓡∂ 1).prod (𝓡 1))
      (EuclideanHalfSpace 1 × Circle)
      (Checks.BoundaryEdges.halfPlaneProd.isLocalDiffeomorph x) (h2 _)) (hc i _)
  have hb : ∀ i x, R i x ∈ (𝓡∂ 2).boundary S ↔ x.1 0 = 0 := fun i x => by
    rw [← mem_preimage, (hR i).preimage_boundary (by simp)]
    exact Manifold.mem_boundary_euclideanHalfSpace_iff x
  have hinj : ∀ i x y, R i x = R i y → x.1 0 = y.1 0 ∧ Circle.exp (x.1 1) = Circle.exp (y.1 1) := by
    intro i x y h
    obtain ⟨h1, h2⟩ := Prod.mk.inj (hci i h)
    exact ⟨congrArg (fun p : EuclideanHalfSpace 1 => p.1 0) h1, h2⟩
  have hbpt : ∀ i u, R i (bpt u) = c i (halfLineMk 0, Circle.exp u) := fun i u => by
    refine congrArg (c i) (Prod.ext (halfLine_ext ?_) ?_)
    · exact (bpt_val_zero u).trans (by simp)
    · exact congrArg Circle.exp (bpt_val_one u)
  have hpc : IsPreconnected (univ : Set (EuclideanHalfSpace 2)) := isPreconnected_univ
  have hsign : ∀ i, halfPlaneOrientation.Preserves o (R i) ∨
      halfPlaneOrientation.Preserves (-o) (R i) := fun i =>
    (halfPlaneOrientation.forall_preservesAt_or_forall_neg o (n := ∞) (by simp) hpc
      fun x _ => hR i x).imp (fun h x => h x (mem_univ x)) fun h x => h x (mem_univ x)
  have hcirc : ∀ i, Continuous fun z => c i (halfLineMk 0, z) := fun i =>
    (hc i).contMDiff.continuous.comp (Continuous.prodMk_right _)
  have heq : ∀ i z j w, c i (halfLineMk 0, z) = c j (halfLineMk 0, w) → i = j ∧ z = w := by
    intro i z j w h
    have hij : i = j := by
      by_contra hne
      exact Set.disjoint_left.1 (hcd hne) ⟨_, rfl⟩ ⟨_, h.symm⟩
    subst hij
    exact ⟨rfl, (Prod.mk.inj (hci i h)).2⟩
  open Classical in
  refine ⟨{
    circle := fun i z => if halfPlaneOrientation.Preserves o (R i) then c i (halfLineMk 0, z)
      else c i (halfLineMk 0, z⁻¹)
    cover := fun i => if halfPlaneOrientation.Preserves o (R i) then R i else R i ∘ mirror
    continuous_circle := fun i => ?_
    eq_of_circle_eq := fun i z j w h => ?_
    exists_circle_eq := fun x hx => ?_
    cover_bpt := fun i u => ?_
    contMDiff_cover := fun i => ?_
    preserves_cover := fun i => ?_
    cover_mem_boundary_iff := fun i x => ?_
    eq_of_cover_eq := fun i x y h => ?_ }⟩
  · split_ifs
    · exact hcirc i
    · exact (hcirc i).comp continuous_inv
  · have h' : ∀ i z, (if halfPlaneOrientation.Preserves o (R i) then c i (halfLineMk 0, z)
      else c i (halfLineMk 0, z⁻¹)) = c i (halfLineMk 0,
        if halfPlaneOrientation.Preserves o (R i) then z else z⁻¹) := fun i z => by
      split_ifs <;> rfl
    rw [h', h'] at h
    obtain ⟨rfl, h2⟩ := heq _ _ _ _ h
    refine ⟨rfl, ?_⟩
    split_ifs at h2
    · exact h2
    · exact inv_injective h2
  · obtain ⟨i, y, hy⟩ := hcs x hx
    by_cases hi : halfPlaneOrientation.Preserves o (R i)
    · exact ⟨i, y, (if_pos hi).trans hy⟩
    · exact ⟨i, y⁻¹, (if_neg hi).trans (by rw [inv_inv]; exact hy)⟩
  · split_ifs
    · exact hbpt i u
    · have h1 : mirror (bpt u) = bpt (-u) := by
        have h := eq_bpt (x := mirror (bpt u)) (by rw [mirror_val_zero, bpt_val_zero])
        rwa [mirror_val_one, bpt_val_one] at h
      rw [comp_apply, h1, hbpt, Circle.exp_neg]
  · split_ifs
    · exact (hR i).contMDiff
    · exact (hR i).contMDiff.comp contMDiff_mirror
  · split_ifs with hi
    · exact hi
    · intro x
      have h2 : halfPlaneOrientation.PreservesAt (-halfPlaneOrientation) mirror x :=
        preserves_neg_mirror _ x
      have h1 : (-halfPlaneOrientation).PreservesAt o (R i) (mirror x) :=
        ((hsign i).resolve_left hi (mirror x)).of_neg_right
      exact Manifold.Orientation.PreservesAt.comp h1 h2
        ((hR i).contMDiff.mdifferentiableAt (by simp))
        (contMDiff_mirror.mdifferentiableAt (by simp))
  · split_ifs
    · exact hb i x
    · rw [comp_apply, hb, mirror_val_zero]
  · split_ifs at h
    · exact hinj i x y h
    · obtain ⟨h1, h2⟩ := hinj i _ _ h
      rw [mirror_val_zero, mirror_val_zero] at h1
      rw [mirror_val_one, mirror_val_one, Circle.exp_neg, Circle.exp_neg] at h2
      exact ⟨h1, inv_injective h2⟩

namespace CircleCovers

variable {o : Manifold.Orientation (𝓡∂ 2) S} {ι : Type*} (C : CircleCovers o ι)

/-- For `s < t < s + 2 π` there is an orientation-preserving map of the half-plane that carries the
boundary line into an interval of length `2 π`, with `(0, 0)` over `t` and `(0, -1)` over `s`. -/
theorem exists_turn {s t : ℝ} (h : s < t) (h' : t < s + 2 * Real.pi) :
    ∃ (T : EuclideanHalfSpace 2 → EuclideanHalfSpace 2) (f : ℝ → ℝ),
      ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ T ∧ halfPlaneOrientation.Preserves halfPlaneOrientation T ∧
      (∀ x, (T x).1 0 = x.1 0 ∧ (T x).1 1 = f (x.1 1)) ∧ Continuous f ∧ StrictMono f ∧
      f 0 = t ∧ f (-1) = s ∧ ∀ u v, Circle.exp (f u) = Circle.exp (f v) → u = v := by
  have hpi := Real.pi_pos
  set k : ℝ := Real.tan ((t - s) / 4) with hk
  have hk0 : 0 < k := Real.tan_pos_of_pos_of_lt_pi_div_two (by linarith) (by linarith)
  have hak : Real.arctan k = (t - s) / 4 := Real.arctan_tan (by linarith) (by linarith)
  set f : ℝ → ℝ := fun u => 2 * Real.arctan (2 * k * u + k) + (s + t) / 2 with hf
  have hmono : StrictMono f := fun u v huv => by
    have h1 : 2 * k * u + k < 2 * k * v + k := by nlinarith
    have h2 := Real.arctan_strictMono h1
    simp only [hf]
    linarith
  have hs1 := isOrientedHalfDisc_stretch (show (0 : ℝ) < 2 * k by linarith) k
  have hs2 := isOrientedHalfDisc_stretch (show (0 : ℝ) < 2 by norm_num) ((s + t) / 2)
  refine ⟨stretch 2 ((s + t) / 2) ∘ TwoPunctures.squash 0 ∘ stretch (2 * k) k, f,
    hs2.1.comp ((TwoPunctures.contMDiff_squash 0).comp hs1.1), fun x => ?_, fun x => ⟨?_, ?_⟩, ?_,
    hmono, ?_, ?_, fun u v huv => ?_⟩
  · refine Manifold.Orientation.PreservesAt.comp (hs2.2.1 _) ?_
      (hs2.1.mdifferentiableAt (by simp))
      (((TwoPunctures.contMDiff_squash 0).comp hs1.1).mdifferentiableAt (by simp))
    exact Manifold.Orientation.PreservesAt.comp (TwoPunctures.preserves_squash 0 _) (hs1.2.1 x)
      ((TwoPunctures.contMDiff_squash 0).mdifferentiableAt (by simp))
      (hs1.1.mdifferentiableAt (by simp))
  · simp only [comp_apply, stretch_val_zero, TwoPunctures.squash_val_zero]
  · simp only [comp_apply, stretch_val_one, TwoPunctures.squash_val_one, hf, zero_add]
  · simp only [hf]
    fun_prop
  · simp only [hf, mul_zero, zero_add, hak]
    ring
  · simp only [hf, mul_neg, mul_one, show -(2 * k) + k = -k by ring, Real.arctan_neg, hak]
    ring
  · have hb : ∀ u, -Real.pi < f u - (s + t) / 2 ∧ f u - (s + t) / 2 < Real.pi := fun u => by
      have h1 := Real.neg_pi_div_two_lt_arctan (2 * k * u + k)
      have h2 := Real.arctan_lt_pi_div_two (2 * k * u + k)
      simp only [hf]
      constructor <;> linarith
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 huv
    have h1 : (m : ℝ) < 1 := by nlinarith [hb u, hb v]
    have h2 : (-1 : ℝ) < m := by nlinarith [hb u, hb v]
    have h3 : m = 0 := le_antisymm (Int.lt_add_one_iff.1 (by exact_mod_cast h1))
      (Int.lt_iff_add_one_le.1 (by exact_mod_cast h2 : (-1 : ℤ) < m))
    exact hmono.injective (by simpa [h3] using hm)

omit [T2Space S] [CompactSpace S] in
/-- An arc of a boundary circle is the edge of an orientation-preserving chart, run by decreasing
angle. -/
theorem exists_isOrientedHalfDisc (i : ι) {s t : ℝ} (h : s < t) (h' : t < s + 2 * Real.pi) :
    ∃ ψ : EuclideanHalfSpace 2 → S, IsOrientedHalfDisc o ψ ∧
      ψ (bpt 0) = C.circle i (Circle.exp t) ∧ ψ (bpt (-1)) = C.circle i (Circle.exp s) ∧
      range (fun u : unitInterval => ψ (bpt (-(u : ℝ)))) =
        (fun θ => C.circle i (Circle.exp θ)) '' Icc s t := by
  obtain ⟨T, f, hT, hTo, hTx, hf, hmono, hf0, hf1, hinj⟩ := exists_turn h h'
  have hbpt : ∀ u, C.cover i (T (bpt u)) = C.circle i (Circle.exp (f u)) := fun u => by
    have h1 := eq_bpt (x := T (bpt u)) (by rw [(hTx _).1, bpt_val_zero])
    rw [(hTx _).2, bpt_val_one] at h1
    rw [h1, C.cover_bpt]
  refine ⟨C.cover i ∘ T, ⟨(C.contMDiff_cover i).comp hT, fun x => ?_, fun x _ y _ hxy => ?_,
    fun x => ?_⟩, (hbpt 0).trans (by rw [hf0]), (hbpt (-1)).trans (by rw [hf1]), ?_⟩
  · exact Manifold.Orientation.PreservesAt.comp (C.preserves_cover i _) (hTo x)
      ((C.contMDiff_cover i).mdifferentiableAt (by simp)) (hT.mdifferentiableAt (by simp))
  · obtain ⟨h1, h2⟩ := C.eq_of_cover_eq i _ _ hxy
    rw [(hTx _).1, (hTx _).1] at h1
    rw [(hTx _).2, (hTx _).2] at h2
    exact PuncturedHalfPlane.ext_val h1 (hinj _ _ h2)
  · rw [comp_apply, C.cover_mem_boundary_iff, (hTx x).1]
  · have himg : f '' Icc (-1) 0 = Icc s t := by
      rw [hf.continuousOn.image_Icc_of_monotoneOn (by norm_num) (hmono.monotone.monotoneOn _), hf0,
        hf1]
    rw [← himg, image_image]
    ext z
    constructor
    · rintro ⟨u, rfl⟩
      exact ⟨-(u : ℝ), ⟨by linarith [u.2.2], by linarith [u.2.1]⟩, (hbpt _).symm⟩
    · rintro ⟨u, hu, rfl⟩
      refine ⟨⟨-u, by linarith [hu.2], by linarith [hu.1]⟩, ?_⟩
      simp only [neg_neg]
      exact hbpt u

omit [CompactSpace S] in
include C in
/-- A segment of the boundary is an arc of a boundary circle. -/
theorem exists_arc [Finite ι] {I : Set S} {x y : S}
    (hP : OpenClosedBorderedSurface.Piece.IsPieceOf ((𝓡∂ 2).boundary S) (I, Sum.inr (x, y))) :
    ∃ i s t, s < t ∧ t < s + 2 * Real.pi ∧
      I = (fun θ => C.circle i (Circle.exp θ)) '' Icc s t ∧
      ((x = C.circle i (Circle.exp t) ∧ y = C.circle i (Circle.exp s)) ∨
        (x = C.circle i (Circle.exp s) ∧ y = C.circle i (Circle.exp t))) := by
  obtain ⟨hI, γ, hγ, hr, h0, h1⟩ := hP
  have hpi := Real.pi_pos
  choose idx z hz using fun u => C.exists_circle_eq (γ u) (hI (hr ▸ mem_range_self u))
  have hemb : ∀ i, IsClosedEmbedding (C.circle i) := fun i =>
    (C.continuous_circle i).isClosedEmbedding fun z w h => (C.eq_of_circle_eq _ _ _ _ h).2
  -- the segment lies on one circle
  have hidx : ∀ u, idx u = idx 0 := by
    let _ : TopologicalSpace ι := ⊥
    have : DiscreteTopology ι := ⟨rfl⟩
    have hpre : ∀ i, idx ⁻¹' {i} = γ ⁻¹' range (C.circle i) := fun i => by
      ext u
      constructor
      · rintro rfl
        exact ⟨z u, hz u⟩
      · rintro ⟨w, hw⟩
        exact ((C.eq_of_circle_eq _ _ _ _ (hw.trans (hz u).symm)).1).symm
    have hcl : ∀ A : Set ι, IsClosed (idx ⁻¹' A) := fun A => by
      rw [← biUnion_preimage_singleton]
      exact A.toFinite.isClosed_biUnion fun i _ => by
        rw [hpre]
        exact (hemb i).isClosed_range.preimage hγ.continuous
    have hc : Continuous idx := continuous_iff_isClosed.2 fun A _ => hcl A
    exact fun u => PreconnectedSpace.constant inferInstance hc
  set i := idx 0 with hi
  have hz' : ∀ u, C.circle i (z u) = γ u := fun u => by rw [← hidx u]; exact hz u
  have hzc : Continuous z := (hemb i).isInducing.continuous_iff.2 (by
    convert hγ.continuous using 1
    exact funext hz')
  obtain ⟨θ, hθ⟩ := Circle.exp_surjective (z (projIcc 0 1 zero_le_one (0 : ℝ)))
  obtain ⟨G, ⟨-, hG⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
    ⟨fun u : ℝ => z (projIcc 0 1 zero_le_one u), hzc.comp continuous_projIcc⟩ 0 θ hθ
  have hG' : ∀ u : unitInterval, Circle.exp (G u) = z u := fun u => by
    have := congrFun hG u
    simpa using this
  have hγG : ∀ u : unitInterval, γ u = C.circle i (Circle.exp (G u)) := fun u => by
    rw [hG', hz']
  have key : ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1, Circle.exp (G u) = Circle.exp (G v) →
      u = v := fun u hu v hv e => by
    have h : γ ⟨u, hu⟩ = γ ⟨v, hv⟩ := by rw [hγG, hγG, e]
    exact congrArg Subtype.val (hγ.injective h)
  have hinj : InjOn G (Icc 0 1) := fun u hu v hv e => key u hu v hv (congrArg _ e)
  have hI' : I = (fun θ => C.circle i (Circle.exp θ)) '' (G '' Icc 0 1) := by
    rw [← hr, image_image]
    ext w
    constructor
    · rintro ⟨u, rfl⟩
      exact ⟨u, u.2, (hγG u).symm⟩
    · rintro ⟨u, hu, rfl⟩
      exact ⟨⟨u, hu⟩, hγG ⟨u, hu⟩⟩
  have hx : x = C.circle i (Circle.exp (G 0)) := h0.symm.trans (hγG 0)
  have hy : y = C.circle i (Circle.exp (G 1)) := h1.symm.trans (hγG 1)
  have hl : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hr' : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  rcases G.continuous.continuousOn.strictMonoOn_of_injOn_Icc' zero_le_one hinj with hm | hm
  · refine ⟨i, G 0, G 1, hm hl hr' one_pos, ?_, ?_, Or.inr ⟨hx, hy⟩⟩
    · by_contra! hle
      obtain ⟨u, hu, hu'⟩ := intermediate_value_Icc zero_le_one G.continuous.continuousOn
        (show G 0 + 2 * Real.pi ∈ Icc (G 0) (G 1) from ⟨by linarith, hle⟩)
      have h2 := key u hu 0 hl (by rw [hu', Circle.exp_add_two_pi])
      rw [h2] at hu'
      linarith
    · rw [hI', G.continuous.continuousOn.image_Icc_of_monotoneOn zero_le_one hm.monotoneOn]
  · refine ⟨i, G 1, G 0, hm hl hr' one_pos, ?_, ?_, Or.inl ⟨hx, hy⟩⟩
    · by_contra! hle
      obtain ⟨u, hu, hu'⟩ := intermediate_value_Icc' zero_le_one G.continuous.continuousOn
        (show G 1 + 2 * Real.pi ∈ Icc (G 1) (G 0) from ⟨by linarith, hle⟩)
      have h2 := key u hu 1 hr' (by rw [hu', Circle.exp_add_two_pi])
      rw [h2] at hu'
      linarith
    · rw [hI', G.continuous.continuousOn.image_Icc_of_antitoneOn zero_le_one hm.antitoneOn]

omit [T2Space S] [CompactSpace S] in
/-- Two arcs of boundary circles with a common end, on the same side of it, have infinitely many
common points. -/
theorem infinite_inter {i j : ι} {s t s' t' : ℝ} (h : s < t) (h' : s' < t')
    (e : C.circle i (Circle.exp t) = C.circle j (Circle.exp t') ∨
      C.circle i (Circle.exp s) = C.circle j (Circle.exp s')) (hl : t < s + 2 * Real.pi) :
    ((fun θ => C.circle i (Circle.exp θ)) '' Icc s t ∩
      (fun θ => C.circle j (Circle.exp θ)) '' Icc s' t').Infinite := by
  have key : ∀ (m : ℤ) (a b : ℝ), i = j → a < b → s ≤ a → b ≤ t → s' + m * (2 * Real.pi) ≤ a →
      b ≤ t' + m * (2 * Real.pi) → ((fun θ => C.circle i (Circle.exp θ)) '' Icc s t ∩
        (fun θ => C.circle j (Circle.exp θ)) '' Icc s' t').Infinite := by
    rintro m a b rfl hab h1 h2 h3 h4
    refine Set.Infinite.mono (s := (fun θ => C.circle i (Circle.exp θ)) '' Ico a b) ?_ ?_
    · rintro _ ⟨θ, hθ, rfl⟩
      refine ⟨⟨θ, ⟨h1.trans hθ.1, hθ.2.le.trans h2⟩, rfl⟩, θ - m * (2 * Real.pi),
        ⟨by linarith [hθ.1], by linarith [hθ.2]⟩, ?_⟩
      refine congrArg (C.circle i) (Circle.exp_eq_exp.2 ⟨-m, ?_⟩)
      push_cast
      ring
    · refine (Ico_infinite hab).image fun u hu v hv huv => ?_
      obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 (C.eq_of_circle_eq _ _ _ _ huv).2
      have hpi := Real.pi_pos
      have h5 : (n : ℝ) < 1 := by nlinarith [hu.1, hu.2, hv.1, hv.2]
      have h6 : (-1 : ℝ) < n := by nlinarith [hu.1, hu.2, hv.1, hv.2]
      have h7 : n = 0 := le_antisymm (Int.lt_add_one_iff.1 (by exact_mod_cast h5))
        (Int.lt_iff_add_one_le.1 (by exact_mod_cast h6 : (-1 : ℤ) < n))
      simpa [h7] using hn
  rcases e with e | e
  · obtain ⟨hij, hz⟩ := C.eq_of_circle_eq _ _ _ _ e
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 hz
    exact key m (max s (s' + m * (2 * Real.pi))) t hij (max_lt h (by linarith)) (le_max_left _ _)
      le_rfl (le_max_right _ _) hm.le
  · obtain ⟨hij, hz⟩ := C.eq_of_circle_eq _ _ _ _ e
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 hz
    exact key m s (min t (t' + m * (2 * Real.pi))) hij (lt_min h (by linarith)) le_rfl
      (min_le_left _ _) hm.ge (min_le_right _ _)

end CircleCovers

open OpenClosedTopologicalFieldTheory

/-- **The ends of the segments of a surface.**  Every segment has a lower end `lo` and an upper end
`hi`.  It runs along the boundary orientation from the upper to the lower end, or against it from
the lower to the upper end.  Different segments have different lower and different upper ends. -/
theorem exists_ends {L : Type*} (S : OpenClosedBorderedSurface L) :
    ∃ lo hi : Fin S.n → S.W, (∀ k, (S.piece k).ends.Nonempty →
      (HasDirection S.orientation true (S.piece k) ∧
        ∃ I, S.piece k = (I, Sum.inr (hi k, lo k))) ∨
      (HasDirection S.orientation false (S.piece k) ∧
        ∃ I, S.piece k = (I, Sum.inr (lo k, hi k)))) ∧
      ∀ k j, (S.piece k).ends.Nonempty → (S.piece j).ends.Nonempty → k ≠ j →
        lo k ≠ lo j ∧ hi k ≠ hi j := by
  obtain ⟨C⟩ := nonempty_circleCovers S.orientation
  have : Finite (ConnectedComponents ((𝓡∂ 2).boundary S.W)) :=
    StatementNotions.OpenModuli.finite_connectedComponents_boundary
  have key : ∀ k, ∃ lo hi : S.W, (S.piece k).ends.Nonempty →
      ∃ i s t, s < t ∧ t < s + 2 * Real.pi ∧
        (S.piece k).carrier = (fun θ => C.circle i (Circle.exp θ)) '' Icc s t ∧
        hi = C.circle i (Circle.exp t) ∧ lo = C.circle i (Circle.exp s) ∧
        ((HasDirection S.orientation true (S.piece k) ∧
          ∃ I, S.piece k = (I, Sum.inr (hi, lo))) ∨
        (HasDirection S.orientation false (S.piece k) ∧
          ∃ I, S.piece k = (I, Sum.inr (lo, hi)))) := by
    intro k
    have hP := S.isPieceOf k
    rcases hk : S.piece k with ⟨I, δ | ⟨x, y⟩⟩
    · rw [hk] at hP
      obtain ⟨x, -, -⟩ := hP
      exact ⟨x, x, fun h => h.elim fun _ h => h.elim⟩
    · rw [hk] at hP
      obtain ⟨i, s, t, hst, hts, hI, h⟩ := C.exists_arc hP
      obtain ⟨ψ, hψ, h0, h1, hr⟩ := C.exists_isOrientedHalfDisc i hst hts
      refine ⟨C.circle i (Circle.exp s), C.circle i (Circle.exp t), fun _ =>
        ⟨i, s, t, hst, hts, hI, rfl, rfl, ?_⟩⟩
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨⟨ψ, hψ, hr.trans hI.symm, h0, h1⟩, I, rfl⟩
      · exact Or.inr ⟨⟨ψ, hψ, hr.trans hI.symm, h0, h1⟩, I, rfl⟩
  choose lo hi h using key
  refine ⟨lo, hi, fun k hk => ?_, fun k j hk hj hkj => ?_⟩
  · obtain ⟨-, -, -, -, -, -, -, -, h'⟩ := h k hk
    exact h'
  · obtain ⟨i, s, t, hst, hts, hI, ht, hs, h1⟩ := h k hk
    obtain ⟨i', s', t', hst', hts', hI', ht', hs', -⟩ := h j hj
    have hfin : ((S.piece k).carrier ∩ (S.piece j).carrier).Finite := by
      have hsub : (S.piece k).carrier ∩ (S.piece j).carrier ⊆ {lo k, hi k} := by
        intro z hz
        have h2 := (S.meet k j hkj z hz).1
        rcases h1 with ⟨-, I, e⟩ | ⟨-, I, e⟩
        · rw [e] at h2
          exact (Set.pair_comm _ _).subset h2
        · rw [e] at h2
          exact h2
      exact (Set.toFinite _).subset hsub
    rw [hI, hI'] at hfin
    constructor
    · intro e
      exact C.infinite_inter hst hst' (Or.inr (hs.symm.trans (e.trans hs'))) hts hfin
    · intro e
      exact C.infinite_inter hst hst' (Or.inl (ht.symm.trans (e.trans ht'))) hts hfin

end OpenClosedTFT
