import Canon.Other.Proofs.Lemmas.Manifold.TopologicalManifold
import Canon.Other.Proofs.Manifold.HeegaardSplitting
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Homotopy.Lifting

/-!
# Real lifts of circle-valued maps on Heegaard splittings

A circle-valued map on a handlebody lifts to the line as soon as it does so on the boundary, so on
a space with a Heegaard splitting it lifts as soon as it does so on the connected splitting
surface.
-/

noncomputable section

open Set Metric Topology

namespace Canon

variable {X M : Type*} [TopologicalSpace X] [TopologicalSpace M]

/-- A map to the circle with a real lift at the start of a deformation has one at its end. -/
theorem exists_lift_of_homotopy {H : unitInterval × X → Circle} (hH : Continuous H) {l : X → ℝ}
    (hl : Continuous l) (h : ∀ x, Circle.exp (l x) = H (0, x)) :
    ∃ L : unitInterval × X → ℝ, Continuous L ∧ (∀ p, Circle.exp (L p) = H p) ∧
      ∀ x, L (0, x) = l x := by
  refine ⟨Circle.isCoveringMap_exp.liftHomotopy ⟨H, hH⟩ ⟨l, hl⟩ fun x => (h x).symm,
    ContinuousMap.continuous _, fun p => ?_, fun x => ?_⟩
  · exact congrFun (Circle.isCoveringMap_exp.liftHomotopy_lifts ⟨H, hH⟩ ⟨l, hl⟩ _) p
  · exact Circle.isCoveringMap_exp.liftHomotopy_zero ⟨H, hH⟩ ⟨l, hl⟩ _ x

/-- Two real lifts of one map to the circle on a connected space differ by a constant. -/
theorem sub_eq_sub_of_exp_eq [PreconnectedSpace X] {a b : X → ℝ} (ha : Continuous a)
    (hb : Continuous b) (h : ∀ x, Circle.exp (a x) = Circle.exp (b x)) (x y : X) :
    a x - b x = a y - b y := by
  have hd := Circle.isCoveringMap_exp.eq_of_comp_eq ha (hb.add (continuous_const (y := a y - b y)))
    (funext fun z => by
      show Circle.exp (a z) = Circle.exp (b z + (a y - b y))
      rw [Circle.exp_add, Circle.exp_sub, ← h y, div_self', mul_one, h z]) y (by simp)
  linarith [show a x = b x + (a y - b y) from congrFun hd x]

/-- A circle-valued map on a star convex set of a vector space has a real lift. -/
theorem exists_lift_of_starConvex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set E}
    (hs : StarConvex ℝ 0 s) (h0 : (0 : E) ∈ s) {f : s → Circle} (hf : Continuous f) :
    ∃ l : s → ℝ, Continuous l ∧ ∀ x, Circle.exp (l x) = f x := by
  let c : unitInterval × s → s := fun p =>
    ⟨(p.1 : ℝ) • (p.2 : E), hs.smul_mem p.2.2 p.1.2.1 p.1.2.2⟩
  obtain ⟨t, ht⟩ := Circle.exp_surjective (f ⟨0, h0⟩)
  obtain ⟨L, hL, hLf, -⟩ := exists_lift_of_homotopy (H := f ∘ c) (hf.comp (by fun_prop))
    (l := fun _ => t) continuous_const fun x => by simp [c, ht]
  exact ⟨fun x => L (1, x), hL.comp (by fun_prop), fun x => (hLf _).trans (by simp [c])⟩

/-- The disc with holes is the closure of its interior. -/
theorem subset_closure_interior_discWithHoles (g : ℕ) :
    discWithHoles g ⊆ closure (interior (discWithHoles g)) := by
  intro z hz
  set c : Fin g → ℂ := fun i => 3 * ((i : ℂ) + 1)
  set R : ℝ := 3 * g + 2
  obtain ⟨hzR, hzc⟩ := hz
  rw [mem_closedBall_zero_iff] at hzR
  simp only [mem_iUnion, not_exists, mem_ball, not_lt] at hzc
  have hU : ball (0 : ℂ) R ∩ ⋂ i, (closedBall (c i) 1)ᶜ ⊆ interior (discWithHoles g) :=
    (isOpen_ball.inter (isOpen_iInter_of_finite fun _ => isClosed_closedBall.isOpen_compl)
      ).subset_interior_iff.2 fun w hw => ⟨ball_subset_closedBall hw.1, fun h => by
        obtain ⟨i, hi⟩ := mem_iUnion.1 h
        exact mem_iInter.1 hw.2 i (ball_subset_closedBall hi)⟩
  have hcn : ∀ i : Fin g, c i = ((3 * ((i : ℕ) + 1) : ℝ) : ℂ) := fun i => by simp [c]
  refine closure_mono hU ?_
  rcases eq_or_lt_of_le hzR with hR | hR
  · have hout : z ∈ ⋂ i, (closedBall (c i) 1)ᶜ := mem_iInter.2 fun i => by
      have hi : ((i : ℕ) : ℝ) + 1 ≤ g := by exact_mod_cast i.2
      have hn : ‖c i‖ = 3 * ((i : ℕ) + 1) := by
        rw [hcn, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have := norm_sub_norm_le z (c i)
      simp only [mem_compl_iff, mem_closedBall, not_le, dist_eq_norm]
      linarith
    have ho : IsOpen (⋂ i, (closedBall (c i) 1)ᶜ) :=
      isOpen_iInter_of_finite fun _ => isClosed_closedBall.isOpen_compl
    rw [inter_comm]
    exact ho.inter_closure ⟨hout, by
      rw [closure_ball _ (by positivity)]; exact mem_closedBall_zero_iff.2 hzR⟩
  · by_cases hj : ∃ j, dist z (c j) = 1
    · obtain ⟨j, hj⟩ := hj
      set V : Set ℂ := ball 0 R ∩ ⋂ (i) (_ : i ≠ j), (closedBall (c i) 1)ᶜ
      have hV : IsOpen V := isOpen_ball.inter
        (isOpen_iInter_of_finite fun _ => isOpen_iInter_of_finite fun _ =>
          isClosed_closedBall.isOpen_compl)
      have hzV : z ∈ V := ⟨mem_ball_zero_iff.2 hR, mem_iInter₂.2 fun i hi => by
        have h3 : 3 ≤ dist (c i) (c j) := by
          rw [hcn, hcn, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
          rcases Fin.lt_or_lt_of_ne hi with h | h
          · have : ((i : ℕ) : ℝ) + 1 ≤ (j : ℕ) := by exact_mod_cast h
            rw [abs_of_nonpos (by linarith)]
            linarith
          · have : ((j : ℕ) : ℝ) + 1 ≤ (i : ℕ) := by exact_mod_cast h
            rw [abs_of_nonneg (by linarith)]
            linarith
        have := dist_triangle (c i) z (c j)
        rw [dist_comm (c i) z] at this
        simp only [mem_compl_iff, mem_closedBall, not_le]
        linarith⟩
      have hcl : z ∈ closure (closedBall (c j) 1)ᶜ := by
        rw [closure_compl, interior_closedBall _ one_ne_zero]
        simp [hj]
      refine closure_mono ?_ (hV.inter_closure ⟨hzV, hcl⟩)
      rintro w ⟨⟨hwR, hwV⟩, hwj⟩
      refine ⟨hwR, mem_iInter.2 fun i => ?_⟩
      by_cases hi : i = j
      · exact hi ▸ hwj
      · exact mem_iInter₂.1 hwV i hi
    · simp only [not_exists] at hj
      exact subset_closure ⟨mem_ball_zero_iff.2 hR, mem_iInter.2 fun i => by
        simpa using lt_of_le_of_ne (hzc i) (Ne.symm (hj i))⟩

/-- The bottom of the standard handlebody lies in its boundary. -/
theorem bottom_mem_manifoldBoundary {g : ℕ} (p : standardHandlebody g) (hp : p.1.2 = 0) :
    p ∈ manifoldBoundary 3 (standardHandlebody g) := by
  let toHalf : standardHandlebody g → EuclideanHalfSpace 3 := fun q =>
    ⟨!₂[q.1.2, q.1.1.re, q.1.1.im], by simpa using q.2.2.1⟩
  have htc : Continuous toHalf := by fun_prop
  let W : Set (EuclideanHalfSpace 3) :=
    {y | (⟨y.1 1, y.1 2⟩ : ℂ) ∈ interior (discWithHoles g) ∧ y.1 0 < 1}
  classical
  let back : EuclideanHalfSpace 3 → standardHandlebody g := fun y =>
    if h : y ∈ W then ⟨(⟨y.1 1, y.1 2⟩, y.1 0), interior_subset h.1, y.2, h.2.le⟩ else p
  have hc : Continuous fun y : EuclideanHalfSpace 3 => (⟨y.1 1, y.1 2⟩ : ℂ) :=
    (Complex.equivRealProdCLM.symm.continuous.comp
      (((PiLp.continuous_apply 2 _ 1).comp continuous_subtype_val).prodMk
        ((PiLp.continuous_apply 2 _ 2).comp continuous_subtype_val))).congr fun y => by
      refine Complex.ext ?_ ?_ <;> simp
  have hc0 : Continuous fun y : EuclideanHalfSpace 3 => y.1 0 :=
    (PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val
  let φ : OpenPartialHomeomorph (standardHandlebody g) (EuclideanHalfSpace 3) :=
    { toFun := toHalf
      invFun := back
      source := {q | q.1.1 ∈ interior (discWithHoles g) ∧ q.1.2 < 1}
      target := W
      map_source' := fun q hq => by simpa [toHalf, W] using hq
      map_target' := fun y hy => by
        simp only [back, dif_pos hy]
        exact hy
      left_inv' := fun q hq => by
        have : toHalf q ∈ W := by simpa [toHalf, W] using hq
        simp only [back, dif_pos this]
        simp [toHalf]
      right_inv' := fun y hy => by
        simp only [back, dif_pos hy]
        refine Subtype.ext ?_
        ext i
        fin_cases i <;> simp [toHalf]
      open_source := (isOpen_interior.preimage (continuous_fst.comp continuous_subtype_val)).inter
        (isOpen_lt (continuous_snd.comp continuous_subtype_val) continuous_const)
      open_target := (isOpen_interior.preimage hc).inter (isOpen_lt hc0 continuous_const)
      continuousOn_toFun := htc.continuousOn
      continuousOn_invFun := by
        rw [IsEmbedding.subtypeVal.continuousOn_iff]
        refine (hc.prodMk hc0).continuousOn.congr fun y hy => ?_
        simp [back, hy] }
  let emb : discWithHoles g → standardHandlebody g := fun z => ⟨(z, 0), z.2, le_rfl, zero_le_one⟩
  have hint : ∀ z : discWithHoles g, (z : ℂ) ∈ interior (discWithHoles g) →
      emb z ∈ manifoldBoundary 3 (standardHandlebody g) := fun z hz => by
    rw [OpenPartialHomeomorph.mem_manifoldBoundary_iff φ (show emb z ∈ φ.source from ⟨hz, one_pos⟩),
      mem_manifoldBoundary_halfSpace_iff]
    rfl
  have hpe : p = emb ⟨p.1.1, p.2.1⟩ := Subtype.ext (Prod.ext rfl hp)
  have hz : (⟨p.1.1, p.2.1⟩ : discWithHoles g) ∈
      closure (Subtype.val ⁻¹' interior (discWithHoles g)) := by
    rw [closure_subtype, Subtype.image_preimage_coe, inter_eq_self_of_subset_right interior_subset]
    exact subset_closure_interior_discWithHoles g p.2.1
  rw [hpe]
  exact map_mem_closure (f := emb) (by fun_prop) hz (fun z hz => hint z hz) |>
    isClosed_manifoldBoundary.closure_eq.subset

/-- A circle-valued map on a handlebody lifts to the line if it does so on the boundary. -/
theorem IsHandlebody.exists_lift {g : ℕ} (h : IsHandlebody g X) {f : X → Circle} (hf : Continuous f)
    {l : manifoldBoundary 3 X → ℝ} (hl : Continuous l) (hlf : ∀ x, Circle.exp (l x) = f x) :
    ∃ L : X → ℝ, Continuous L ∧ ∀ x, Circle.exp (L x) = f x := by
  obtain ⟨e⟩ := h
  let mk : unitInterval × discWithHoles g → standardHandlebody g := fun q =>
    ⟨((q.2 : ℂ), (q.1 : ℝ)), q.2.2, q.1.2⟩
  let l₀ : discWithHoles g → ℝ := fun z => l ⟨e.symm (mk (0, z)),
    image_manifoldBoundary e.symm ▸ mem_image_of_mem _ (bottom_mem_manifoldBoundary _ rfl)⟩
  obtain ⟨L, hL, hLf, -⟩ := exists_lift_of_homotopy (H := f ∘ e.symm ∘ mk)
    (hf.comp (e.symm.continuous.comp (by fun_prop))) (l := l₀)
    (hl.comp (Continuous.subtype_mk (e.symm.continuous.comp (by fun_prop)) _)) fun z => hlf _
  refine ⟨fun x => L (⟨(e x).1.2, (e x).2.2⟩, ⟨(e x).1.1, (e x).2.1⟩), by fun_prop, fun x => ?_⟩
  rw [hLf]
  exact congrArg f (e.symm_apply_apply x)

/-- A circle-valued map on a space with a Heegaard splitting lifts to the line if it does so on the
connected splitting surface. -/
theorem IsHeegaardSplitting.exists_lift [ConnectedSpace X] {g : ℕ} {U V : Set M}
    (h : IsHeegaardSplitting g U V) {ι : X → M} (hι : IsEmbedding ι) (hr : range ι = U ∩ V)
    {f : M → Circle} (hf : Continuous f) {l : X → ℝ} (hl : Continuous l)
    (hlf : ∀ x, Circle.exp (l x) = f (ι x)) :
    ∃ L : M → ℝ, Continuous L ∧ ∀ x, Circle.exp (L x) = f x := by
  have key : ∀ W : Set M, IsHandlebody g W → Subtype.val '' manifoldBoundary 3 W = U ∩ V →
      ∃ L : W → ℝ, Continuous L ∧ (∀ w : W, Circle.exp (L w) = f w) ∧
        ∀ x, ∀ hx : ι x ∈ W, L ⟨ι x, hx⟩ = l x := by
    intro W hW hb
    have hmem : ∀ x, ι x ∈ Subtype.val '' manifoldBoundary 3 W := fun x =>
      hb.symm ▸ hr ▸ mem_range_self x
    have hW' : ∀ x, ι x ∈ W := fun x => Subtype.coe_image_subset _ _ (hmem x)
    have hmem' : ∀ w : manifoldBoundary 3 W, (w : M) ∈ range ι := fun w =>
      hr.symm ▸ hb ▸ mem_image_of_mem _ w.2
    let s := hι.toHomeomorph
    let lb : manifoldBoundary 3 W → ℝ := fun w => l (s.symm ⟨_, hmem' w⟩)
    have hlb : Continuous lb := hl.comp (s.symm.continuous.comp (by fun_prop))
    obtain ⟨L, hL, hLf⟩ := IsHandlebody.exists_lift hW (f := fun w : W => f w)
      (hf.comp continuous_subtype_val) hlb fun w => (hlf _).trans
        (congrArg f (congrArg Subtype.val (s.apply_symm_apply ⟨_, hmem' w⟩)))
    obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
    set d := l x₀ - L ⟨ι x₀, hW' x₀⟩
    have hd : ∀ x, L ⟨ι x, hW' x⟩ + d = l x := fun x => by
      have := sub_eq_sub_of_exp_eq hl (hL.comp (hι.continuous.subtype_mk hW'))
        (fun y => (hlf y).trans (hLf ⟨ι y, hW' y⟩).symm) x x₀
      simp only [Function.comp_apply, d] at this ⊢
      linarith
    have hed : Circle.exp d = 1 := by
      rw [Circle.exp_sub, hlf, hLf, div_self']
    exact ⟨fun w => L w + d, hL.add continuous_const,
      fun w => by rw [Circle.exp_add, hed, mul_one, hLf], fun x _ => hd x⟩
  obtain ⟨L₁, h1, h1f, h1l⟩ := key U h.isHandlebody_left h.inter_eq_boundary_left
  obtain ⟨L₂, h2, h2f, h2l⟩ := key V h.isHandlebody_right h.inter_eq_boundary_right
  classical
  let L : M → ℝ := fun x => if hx : x ∈ U then L₁ ⟨x, hx⟩ else
    L₂ ⟨x, (h.union_eq_univ.ge (mem_univ x)).resolve_left hx⟩
  have hU : ∀ x (hx : x ∈ U), L x = L₁ ⟨x, hx⟩ := fun x hx => dif_pos hx
  have hV : ∀ x (hx : x ∈ V), L x = L₂ ⟨x, hx⟩ := fun x hx => by
    by_cases hxU : x ∈ U
    · obtain ⟨y, rfl⟩ : x ∈ range ι := hr.symm ▸ ⟨hxU, hx⟩
      rw [hU _ hxU, h1l, h2l]
    · exact dif_neg hxU
  refine ⟨L, ?_, fun x => ?_⟩
  · rw [← continuousOn_univ, ← h.union_eq_univ]
    refine ContinuousOn.union_of_isClosed ?_ ?_ h.isClosed_left h.isClosed_right <;>
      rw [continuousOn_iff_continuous_domRestrict]
    · exact h1.congr fun x => (hU _ x.2).symm
    · exact h2.congr fun x => (hV _ x.2).symm
  · rcases h.union_eq_univ.ge (mem_univ x) with hx | hx
    · rw [hU x hx, h1f]
    · rw [hV x hx, h2f]

end Canon

end
