import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.SurfaceSlab
import Mathlib.Topology.Homotopy.Basic
import Mathlib.Topology.Order.MonotoneContinuity

/-!
# Sliding a surface along its slab

A level near the middle of the slab of a surface is moved onto the surface by a homeomorphism of
the manifold that moves points along the fibres of the slab only, homotopic to the identity by
such maps.

## Main results

* `Canon.CutFrame.exists_shift`
-/

noncomputable section

open Set Filter Topology
open scoped Manifold ContDiff

namespace Canon.CutFrame

/-- The motion of the heights that carries `0` to `r` and keeps heights beyond five halves. -/
private def slideHeight (r t : ℝ) : ℝ := t + r * max 0 (1 - |t| / (5 / 2))

private theorem slideHeight_of_le {r t : ℝ} (h : 5 / 2 ≤ |t|) : slideHeight r t = t := by
  rw [slideHeight, max_eq_left (by linarith), mul_zero, add_zero]

private theorem continuous_slideHeight : Continuous fun q : ℝ × ℝ => slideHeight q.1 q.2 := by
  unfold slideHeight
  fun_prop

private theorem strictMono_slideHeight {r : ℝ} (hr : |r| ≤ 3 / 2) : StrictMono (slideHeight r) := by
  intro a b hab
  have h1 : |max 0 (1 - |b| / (5 / 2)) - max 0 (1 - |a| / (5 / 2))| ≤ (b - a) / (5 / 2) := by
    refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le
      (by rw [sub_self, abs_zero]; exact div_nonneg (sub_nonneg.2 hab.le) (by norm_num)) ?_)
    rw [show 1 - |b| / (5 / 2) - (1 - |a| / (5 / 2)) = (|a| - |b|) / (5 / 2) by ring, abs_div,
      abs_of_pos (show (0 : ℝ) < 5 / 2 by norm_num)]
    gcongr
    rw [← abs_of_pos (sub_pos.2 hab), abs_sub_comm b a]
    exact abs_abs_sub_abs_le_abs_sub a b
  have h2 := mul_le_mul hr h1 (abs_nonneg _) (by norm_num)
  rw [← abs_mul] at h2
  have h3 := (abs_le.1 h2).1
  unfold slideHeight
  nlinarith

private theorem mem_Ioo_slideHeight {r t : ℝ} (hr : |r| ≤ 3 / 2) (ht : t ∈ Ioo (-3 : ℝ) 3) :
    slideHeight r t ∈ Ioo (-3 : ℝ) 3 := by
  have hm := strictMono_slideHeight hr
  exact ⟨(slideHeight_of_le (r := r) (t := -3) (by norm_num)).symm.trans_lt (hm ht.1),
    (hm ht.2).trans_eq (slideHeight_of_le (by norm_num))⟩

private theorem surjective_slideHeight (r : ℝ) : Function.Surjective (slideHeight r) := by
  refine Continuous.surjective (continuous_slideHeight.comp (continuous_const.prodMk continuous_id))
    (tendsto_id.congr' ?_) (tendsto_id.congr' ?_)
  · filter_upwards [eventually_ge_atTop (5 / 2 : ℝ)] with t ht
    exact (slideHeight_of_le (ht.trans (le_abs_self t))).symm
  · filter_upwards [eventually_le_atBot (-(5 / 2) : ℝ)] with t ht
    exact (slideHeight_of_le (le_trans (by linarith) (neg_le_abs t))).symm

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] {S : Set M}
  (D : CutFrame S)

open scoped Classical in
/-- The map moving the heights in the slab by `f`. -/
private def move (f : ℝ → ℝ) (y : M) : M :=
  if h : y ∈ range D.slab then
    if hf : f (D.level y) ∈ Ioo (-3 : ℝ) 3 then D.slab (h.choose.1, ⟨_, hf⟩) else y
  else y

private theorem move_slab (f : ℝ → ℝ) (p : S × Ioo (-3 : ℝ) 3) (hf : f p.2 ∈ Ioo (-3 : ℝ) 3) :
    D.move f (D.slab p) = D.slab (p.1, ⟨f p.2, hf⟩) := by
  have hp : D.slab p ∈ range D.slab := mem_range_self p
  have hf' : f (D.level (D.slab p)) ∈ Ioo (-3 : ℝ) 3 := by rwa [D.level_slab]
  rw [move, dif_pos hp, dif_pos hf']
  refine congrArg D.slab (Prod.ext ?_ (Subtype.ext (congrArg f (D.level_slab p))))
  have h := D.isOpenEmbedding.injective hp.choose_spec
  show hp.choose.1 = p.1
  rw [h]

private theorem move_of_notMem {f : ℝ → ℝ} (hf : ∀ t, 5 / 2 ≤ |t| → f t = t) {y : M}
    (hy : y ∉ D.slab '' {p | |(p.2 : ℝ)| ≤ 5 / 2}) : D.move f y = y := by
  by_cases h : y ∈ range D.slab
  · obtain ⟨p, rfl⟩ := h
    have ht : f p.2 = p.2 :=
      hf _ (le_of_not_ge fun hle => hy ⟨p, hle, rfl⟩)
    rw [D.move_slab f p (by rw [ht]; exact p.2.2)]
    exact congrArg D.slab (Prod.ext rfl (Subtype.ext ht))
  · rw [move, dif_neg h]

/-- A continuous family of motions of the heights gives a continuous family of maps. -/
private theorem continuous_move [T2Space M] (hS : IsCompact S) {X : Type*} [TopologicalSpace X]
    (f : X → ℝ → ℝ) (hf : Continuous fun q : X × ℝ => f q.1 q.2)
    (hfix : ∀ x t, 5 / 2 ≤ |t| → f x t = t)
    (hI : ∀ x t, t ∈ Ioo (-3 : ℝ) 3 → f x t ∈ Ioo (-3 : ℝ) 3) :
    Continuous fun q : X × M => D.move (f q.1) q.2 := by
  set K := D.slab '' {p | |(p.2 : ℝ)| ≤ 5 / 2}
  have hK : IsClosed K := by
    have : CompactSpace S := isCompact_iff_compactSpace.1 hS
    have hc : IsCompact (range fun q : S × Icc (-(5 / 2) : ℝ) (5 / 2) =>
        D.slab (q.1, ⟨q.2, by constructor <;> linarith [q.2.2.1, q.2.2.2]⟩)) :=
      isCompact_range (D.isOpenEmbedding.continuous.comp (continuous_fst.prodMk
        ((continuous_subtype_val.comp continuous_snd).subtype_mk _)))
    convert hc.isClosed using 1
    ext y
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨(p.1, ⟨p.2, abs_le.1 hp⟩), rfl⟩
    · rintro ⟨q, rfl⟩
      exact ⟨(q.1, ⟨q.2, by constructor <;> linarith [q.2.2.1, q.2.2.2]⟩),
        abs_le.2 q.2.2, rfl⟩
  refine continuous_iff_continuousAt.2 fun ⟨x, y⟩ => ?_
  by_cases hy : y ∈ range D.slab
  · let e := IsOpenEmbedding.id (X := X) |>.prodMap D.isOpenEmbedding
    obtain ⟨p, rfl⟩ := hy
    refine (e.continuousAt_iff (x := (x, p))).1 ?_
    have hcont : Continuous fun q : X × (S × Ioo (-3 : ℝ) 3) =>
        D.slab (q.2.1, ⟨f q.1 q.2.2, hI _ _ q.2.2.2⟩) :=
      D.isOpenEmbedding.continuous.comp ((continuous_fst.comp continuous_snd).prodMk
        (Continuous.subtype_mk (hf.comp (continuous_fst.prodMk (continuous_subtype_val.comp
          (continuous_snd.comp continuous_snd)))) _))
    exact hcont.continuousAt.congr (Eventually.of_forall fun q =>
      (D.move_slab (f q.1) q.2 (hI _ _ q.2.2.2)).symm)
  · have hyK : y ∈ Kᶜ := fun ⟨p, _, hp⟩ => hy ⟨p, hp⟩
    refine continuousAt_snd.congr ?_
    filter_upwards [continuousAt_snd.preimage_mem_nhds (hK.isOpen_compl.mem_nhds hyK)] with q hq
    exact (D.move_of_notMem (hfix q.1) hq).symm

private theorem move_move {f g : ℝ → ℝ} (hI : ∀ t ∈ Ioo (-3 : ℝ) 3, f t ∈ Ioo (-3 : ℝ) 3)
    (hg : ∀ t ∈ Ioo (-3 : ℝ) 3, g (f t) = t) (y : M) : D.move g (D.move f y) = y := by
  by_cases h : y ∈ range D.slab
  · obtain ⟨p, rfl⟩ := h
    rw [D.move_slab f p (hI _ p.2.2), D.move_slab g _ (by rw [hg _ p.2.2]; exact p.2.2)]
    exact congrArg D.slab (Prod.ext rfl (Subtype.ext (hg _ p.2.2)))
  · rw [move, dif_neg (by rwa [move, dif_neg h]), move, dif_neg h]

/-- A homeomorphism that carries the level `r` of the slab to the surface along the fibres,
homotopic to the identity along the fibres and fixed off the slab of half width five halves. -/
theorem exists_shift [T2Space M] (hS : IsCompact S) {r : ℝ} (hr : |r| ≤ 3 / 2) :
    ∃ (G : M ≃ₜ M) (F : ContinuousMap.Homotopy (ContinuousMap.id M) (G : C(M, M))),
      (∀ y, y ∉ D.slab '' {p | |(p.2 : ℝ)| ≤ 5 / 2} → ∀ u, F (u, y) = y) ∧
      (∀ y ∈ range D.slab, ∀ u, F (u, y) ∈ range D.slab) ∧
      (∀ y ∈ range D.slab,
        (D.level (G y) < 0 ↔ D.level y < r) ∧ (0 < D.level (G y) ↔ r < D.level y) ∧
          (D.level (G y) = 0 ↔ D.level y = r)) ∧
      ∀ y, G y ∈ manifoldBoundary 3 M ↔ y ∈ manifoldBoundary 3 M := by
  let o : ℝ ≃o ℝ := (strictMono_slideHeight hr).orderIsoOfSurjective _ (surjective_slideHeight r)
  have ho : ∀ t, slideHeight r (o.symm t) = t := o.apply_symm_apply
  have hfix : ∀ t, 5 / 2 ≤ |t| → o.symm t = t := fun t ht =>
    o.symm_apply_eq.2 (slideHeight_of_le ht).symm
  have hI : ∀ t ∈ Ioo (-3 : ℝ) 3, o.symm t ∈ Ioo (-3 : ℝ) 3 := fun t ht =>
    ⟨(hfix (-3) (by norm_num)).symm.trans_lt (o.symm.strictMono ht.1),
      (o.symm.strictMono ht.2).trans_eq (hfix 3 (by norm_num))⟩
  have hfwd : Continuous fun q : ℝ × M =>
    D.move (slideHeight (max (-(3 / 2)) (min (3 / 2) q.1))) q.2 :=
    D.continuous_move hS (fun s => slideHeight (max (-(3 / 2)) (min (3 / 2) s)))
      (continuous_slideHeight.comp
        (((continuous_const.max (continuous_const.min continuous_id)).comp
        continuous_fst).prodMk continuous_snd))
      (fun s t => slideHeight_of_le)
      fun s t => mem_Ioo_slideHeight (abs_le.2 ⟨le_max_left _ _,
        max_le (by norm_num) (min_le_left _ _)⟩)
  have hclamp : ∀ s, |s| ≤ (3 / 2 : ℝ) → max (-(3 / 2)) (min (3 / 2) s) = s := fun s hs => by
    rw [min_eq_right (abs_le.1 hs).2, max_eq_right (abs_le.1 hs).1]
  have hback : Continuous (D.move o.symm) := by
    have := D.continuous_move hS (fun _ : Unit => (o.symm : ℝ → ℝ))
      (o.symm.continuous.comp continuous_snd) (fun _ => hfix) fun _ => hI
    exact this.comp ((continuous_const (y := ())).prodMk continuous_id)
  let G : M ≃ₜ M :=
    { toFun := D.move o.symm
      invFun := D.move (slideHeight r)
      left_inv := D.move_move hI fun t _ => ho t
      right_inv := D.move_move (fun t ht => mem_Ioo_slideHeight hr ht) fun t _ =>
        o.symm_apply_apply t
      continuous_toFun := hback
      continuous_invFun := by
        have := hfwd.comp ((continuous_const (y := r)).prodMk continuous_id)
        simpa [Function.comp_def, hclamp r hr] using this }
  have hsr : ∀ u : unitInterval, |(1 - (u : ℝ)) * r| ≤ 3 / 2 := fun u => by
    rw [abs_mul, abs_of_nonneg (by linarith [u.2.2] : (0 : ℝ) ≤ 1 - u)]
    nlinarith [abs_nonneg r, u.2.1]
  let F : ContinuousMap.Homotopy (ContinuousMap.id M) (G : C(M, M)) :=
    { toFun := fun q => D.move (slideHeight ((1 - (q.1 : ℝ)) * r)) (G q.2)
      continuous_toFun := by
        have := hfwd.comp ((((continuous_const (y := (1 : ℝ))).sub
          (continuous_subtype_val.comp continuous_fst)).mul (continuous_const (y := r))).prodMk
          (G.continuous.comp (continuous_snd (X := unitInterval) (Y := M))))
        refine this.congr fun q => ?_
        show D.move (slideHeight (max (-(3 / 2)) (min (3 / 2) ((1 - (q.1 : ℝ)) * r)))) (G q.2) = _
        rw [hclamp _ (hsr q.1)]
      map_zero_left := fun y => by
        simp only [Icc.coe_zero, sub_zero, one_mul, ContinuousMap.id_apply]
        exact G.left_inv y
      map_one_left := fun y => by
        have h0 : slideHeight 0 = id := funext fun t => by simp [slideHeight]
        simp only [Icc.coe_one, sub_self, zero_mul, h0]
        by_cases h : G y ∈ range D.slab
        · obtain ⟨p, hp⟩ := h
          show D.move id (G y) = G y
          rw [← hp, D.move_slab id p p.2.2]
          rfl
        · show D.move id (G y) = G y
          rw [move, dif_neg h] }
  have hG : ∀ p : S × Ioo (-3 : ℝ) 3, G (D.slab p) = D.slab (p.1, ⟨o.symm p.2, hI _ p.2.2⟩) :=
    fun p => D.move_slab _ p (hI _ p.2.2)
  refine ⟨G, F, fun y hy u => ?_, ?_, ?_, fun y => ?_⟩
  · show D.move (slideHeight ((1 - (u : ℝ)) * r)) (G y) = y
    rw [show G y = y from D.move_of_notMem hfix hy,
      D.move_of_notMem (fun t => slideHeight_of_le) hy]
  · rintro _ ⟨p, rfl⟩ u
    show D.move (slideHeight ((1 - (u : ℝ)) * r)) (G (D.slab p)) ∈ _
    rw [hG, D.move_slab _ _ (mem_Ioo_slideHeight (hsr u) (hI _ p.2.2))]
    exact mem_range_self _
  · rintro _ ⟨p, rfl⟩
    rw [hG, D.level_slab, D.level_slab]
    have h0 : slideHeight r 0 = r := by simp [slideHeight]
    have h1 : o 0 = r := h0
    refine ⟨?_, ?_, ?_⟩
    · show o.symm p.2 < 0 ↔ _
      rw [o.symm_apply_lt, h1]
    · show 0 < o.symm p.2 ↔ _
      rw [o.lt_symm_apply, h1]
    · show o.symm p.2 = 0 ↔ _
      rw [o.symm_apply_eq, h1]
  · by_cases h : y ∈ range D.slab
    · obtain ⟨p, rfl⟩ := h
      rw [hG, D.slab_mem_boundary, D.slab_mem_boundary]
    · rw [show G y = y from D.move_of_notMem hfix fun ⟨p, _, hp⟩ => h ⟨p, hp⟩]

end Canon.CutFrame

end
