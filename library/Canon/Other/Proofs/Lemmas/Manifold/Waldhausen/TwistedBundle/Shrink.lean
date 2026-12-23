import Canon.Other.Proofs.Lemmas.Manifold.HandlebodyExtension.ThinSlabs
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.TwistedBundle.Minimal

/-!
# Carvings with thinner slabs

The slabs of a carving may be thinned linearly towards their middles. The surface, the colours
and the crossings stay, and the balls grow by collars of the faces in which the seam is straight.

## Main definitions

* `Canon.Carving.shrink`
-/

noncomputable section

open Set Metric Function Topology

namespace Canon

/-- The space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The plane. -/
private abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-- A disc times an interval. -/
private abbrev Slab : Type := closedBall (0 : E2) 1 × Icc (-1 : ℝ) 1

/-- The interval scaled towards its middle. -/
def scaleLevel {r : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1) (t : Icc (-1 : ℝ) 1) : Icc (-1 : ℝ) 1 :=
  ⟨r * t, by constructor <;> nlinarith [hr.1, hr.2, t.2.1, t.2.2]⟩

theorem scaleLevel_zero {r : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1) :
    scaleLevel hr ⟨0, by norm_num⟩ = ⟨0, by norm_num⟩ :=
  Subtype.ext (mul_zero r)

/-- Pressing both halves scales the interval. -/
theorem pressHalf_pressHalf {r : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1) (t : Icc (-1 : ℝ) 1) :
    pressHalf true hr (pressHalf false hr t) = scaleLevel hr t := by
  refine Subtype.ext ?_
  have h1 := faceLevel_mul_pressHalf false hr t
  have h2 := faceLevel_mul_pressHalf true hr (pressHalf false hr t)
  simp only [pressed_height, faceLevel, if_true, Bool.false_eq_true, if_false, one_mul,
    neg_one_mul] at h1 h2
  show (pressHalf true hr (pressHalf false hr t) : ℝ) = r * t
  split_ifs at h1 h2 <;> nlinarith [hr.1]

variable {X : Type*} [TopologicalSpace X] [T2Space X] {m : ℕ} {e : Fin m → Slab → X}
  {U F : Set X}

/-- Slabs which cut a body into balls may all be scaled towards their middles. -/
theorem SlabsInBody.forall_nonempty_homeomorph_scale (h : SlabsInBody e U F)
    (hball : ∀ z ∈ slabComplement e U,
      Nonempty (connectedComponentIn (slabComplement e U) z ≃ₜ closedBall (0 : E3) 1))
    {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    SlabsInBody (fun i => e i ∘ Prod.map id (scaleLevel (Ioo_subset_Ioc_self hr))) U F ∧
      ∀ z ∈ slabComplement (fun i => e i ∘ Prod.map id (scaleLevel (Ioo_subset_Ioc_self hr))) U,
        Nonempty (connectedComponentIn
          (slabComplement (fun i => e i ∘ Prod.map id (scaleLevel (Ioo_subset_Ioc_self hr))) U)
            z ≃ₜ closedBall (0 : E3) 1) := by
  classical
  set φ := scaleLevel (Ioo_subset_Ioc_self hr)
  suffices H : ∀ s : Finset (Fin m),
      SlabsInBody (fun i => if i ∈ s then e i ∘ Prod.map id φ else e i) U F ∧
      ∀ z ∈ slabComplement (fun i => if i ∈ s then e i ∘ Prod.map id φ else e i) U,
        Nonempty (connectedComponentIn
          (slabComplement (fun i => if i ∈ s then e i ∘ Prod.map id φ else e i) U)
            z ≃ₜ closedBall (0 : E3) 1) by
    have hu := H Finset.univ
    rwa [show (fun i => if i ∈ (Finset.univ : Finset (Fin m)) then e i ∘ Prod.map id φ else e i) =
      fun i => e i ∘ Prod.map id φ from funext fun i => if_pos (Finset.mem_univ i)] at hu
  intro s
  induction s using Finset.induction_on with
  | empty =>
    rw [show (fun i => if i ∈ (∅ : Finset (Fin m)) then e i ∘ Prod.map id φ else e i) = e from
      funext fun i => if_neg (Finset.notMem_empty i)]
    exact ⟨h, hball⟩
  | @insert i s hi ih =>
    set e' := fun l => if l ∈ s then e l ∘ Prod.map id φ else e l with he'
    obtain ⟨h₁, hb₁⟩ := ih.1.forall_nonempty_homeomorph_pressHalf ih.2 i true hr
    obtain ⟨h₂, hb₂⟩ := h₁.forall_nonempty_homeomorph_pressHalf hb₁ i false hr
    have heq : update (update e' i (e' i ∘ Prod.map id (pressHalf true (Ioo_subset_Ioc_self hr)))) i
        (update e' i (e' i ∘ Prod.map id (pressHalf true (Ioo_subset_Ioc_self hr))) i ∘
          Prod.map id (pressHalf false (Ioo_subset_Ioc_self hr))) =
        fun l => if l ∈ insert i s then e l ∘ Prod.map id φ else e l := by
      funext l
      rcases eq_or_ne l i with rfl | hl
      · funext w
        simp [he', hi, φ]
        exact congrArg (e l) (Prod.ext rfl (pressHalf_pressHalf _ _))
      · simp [he', hl]
    rw [heq] at h₂ hb₂
    exact ⟨h₂, hb₂⟩

namespace Carving

variable {W : Type} [TopologicalSpace W] [T2Space W] (K : Carving W) {r : ℝ}

omit [T2Space W] in
/-- A point of the body off the thinned slabs is joined there to a point off the slabs, which lies
in the same piece of the body. -/
theorem exists_mem_balls_of_scale {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) {x : W}
    (hx : x ∈ slabComplement
      (fun i => K.slab i ∘ Prod.map id (scaleLevel (Ioo_subset_Ioc_self hr))) K.body) :
    ∃ y ∈ K.balls, y ∈ connectedComponentIn (slabComplement
      (fun i => K.slab i ∘ Prod.map id (scaleLevel (Ioo_subset_Ioc_self hr))) K.body) x := by
  by_cases hK : x ∈ K.balls
  · exact ⟨x, hK, mem_connectedComponentIn hx⟩
  obtain ⟨i, w, hw, rfl⟩ := mem_iUnion.1 (not_not.1 fun hn => hK ⟨hx.1, hn⟩)
  have hh := K.slabsInBody
  have hout : ∀ {t : Icc (-1 : ℝ) 1}, r ≤ |(t : ℝ)| → K.slab i (w.1, t) ∈ slabComplement
      (fun i => K.slab i ∘ Prod.map id (scaleLevel (Ioo_subset_Ioc_self hr))) K.body := by
    refine fun {t} ht => ⟨hh.range_subset i (mem_range_self _), fun hm => ?_⟩
    obtain ⟨l, v, hv, hv'⟩ := mem_iUnion.1 hm
    obtain ⟨rfl, hvw⟩ := slab_apply_eq hh.isEmbedding hh.disjoint hv'
    have e2 : r * (v.2 : ℝ) = t := congrArg (fun q : Slab => (q.2 : ℝ)) hvw
    have h1 : |r * (v.2 : ℝ)| < r := by
      rw [abs_mul, abs_of_pos hr.1]
      exact mul_lt_of_lt_one_right hr.1 hv
    exact (e2 ▸ h1).not_ge ht
  have hrw : r ≤ |(w.2 : ℝ)| := by
    by_contra hlt
    have hlt' := not_le.1 hlt
    refine hx.2 (mem_iUnion.2 ⟨i, (w.1, ⟨(w.2 : ℝ) / r, ?_⟩), ?_, ?_⟩)
    · rw [mem_Icc, ← abs_le, abs_div, abs_of_pos hr.1, div_le_one hr.1]
      exact hlt'.le
    · show |(w.2 : ℝ) / r| < 1
      rw [abs_div, abs_of_pos hr.1, div_lt_one hr.1]
      exact hlt'
    · exact congrArg (K.slab i) (Prod.ext rfl (Subtype.ext (mul_div_cancel₀ _ hr.1.ne')))
  -- the segment to the face on the same side
  obtain ⟨b, hb⟩ : ∃ b, (faceLevel b : ℝ) * w.2 = |(w.2 : ℝ)| := by
    rcases le_total 0 (w.2 : ℝ) with h0 | h0
    · exact ⟨true, by simp [faceLevel, abs_of_nonneg h0]⟩
    · exact ⟨false, by simp [faceLevel, abs_of_nonpos h0]⟩
  refine ⟨slabFace K.slab (i, b) w.1,
    slabFace_mem_slabComplement hh.isEmbedding hh.range_subset hh.disjoint _ _, ?_⟩
  have hmem : ∀ u : unitInterval,
      (1 - (u : ℝ)) * w.2 + u * faceLevel b ∈ Icc (-1 : ℝ) 1 := fun u =>
    (convex_Icc (-1 : ℝ) 1) w.2.2 (faceLevel b).2 (sub_nonneg.2 u.2.2) u.2.1 (sub_add_cancel 1 _)
  let g : unitInterval → W := fun u => K.slab i (w.1, ⟨_, hmem u⟩)
  have hgc : Continuous g := (hh.isEmbedding i).continuous.comp (by fun_prop)
  refine (isPreconnected_range hgc).subset_connectedComponentIn ⟨0, by simp [g]⟩
    (range_subset_iff.2 fun u => hout ?_) ⟨1, by simp [g, slabFace]⟩
  show r ≤ |(1 - (u : ℝ)) * w.2 + u * faceLevel b|
  rw [← abs_faceLevel_mul b]
  refine le_trans ?_ (le_abs_self _)
  have h1 := mul_add (faceLevel b : ℝ) ((1 - (u : ℝ)) * w.2) (u * faceLevel b)
  have hw1 : |(w.2 : ℝ)| < 1 := hw
  nlinarith [faceLevel_mul_self b, u.2.1, u.2.2, hr.2]

/-- The carving with the slabs scaled towards their middles. -/
def shrink (hr : r ∈ Ioo (0 : ℝ) 1) : Carving W :=
  { K with
    slab := fun i => K.slab i ∘ Prod.map id (scaleLevel (Ioo_subset_Ioc_self hr))
    slabsInBody :=
      (K.slabsInBody.forall_nonempty_homeomorph_scale K.nonempty_homeomorph_ball hr).1
    nonempty_homeomorph_ball :=
      (K.slabsInBody.forall_nonempty_homeomorph_scale K.nonempty_homeomorph_ball hr).2
    subset_ball := fun z hz y hy => by
      obtain ⟨z', hz', hzz'⟩ := K.exists_mem_balls_of_scale hr hz
      obtain ⟨y', hy', hyy'⟩ := K.exists_mem_balls_of_scale hr hy.2
      set C := slabComplement
        (fun i => K.slab i ∘ Prod.map id (scaleLevel (Ioo_subset_Ioc_self hr))) K.body
      show y ∈ connectedComponentIn C z
      have hyb : y ∈ connectedComponentIn K.body z := hy.1
      have hbody : ∀ {a b}, b ∈ connectedComponentIn C a →
          b ∈ connectedComponentIn K.body a := fun {a b} h =>
        connectedComponentIn_mono a (fun v hv => hv.1) h
      have hsub : K.balls ⊆ C := fun v hv => ⟨hv.1, fun hm => hv.2 ?_⟩
      · have h1 : y' ∈ connectedComponentIn K.balls z' := K.subset_ball z' hz' ⟨?_, hy'⟩
        · rw [connectedComponentIn_eq hzz', connectedComponentIn_eq
            (connectedComponentIn_mono z' hsub h1), ← connectedComponentIn_eq hyy']
          exact mem_connectedComponentIn hy.2
        · show y' ∈ connectedComponentIn K.body z'
          rw [← connectedComponentIn_eq (hbody hzz'), connectedComponentIn_eq hyb]
          exact hbody hyy'
      · obtain ⟨i, w, hw, rfl⟩ := mem_iUnion.1 hm
        exact (slab_mem_iUnion_slabInterior_iff K.slabsInBody.isEmbedding
          K.slabsInBody.disjoint).2 (by
            show |r * (w.2 : ℝ)| < 1
            rw [abs_mul, abs_of_pos hr.1]
            exact lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg _) hr.2.le) hw) }

variable (hr : r ∈ Ioo (0 : ℝ) 1)

theorem crossings_shrink (i : Fin K.numSlabs) : (K.shrink hr).crossings i = K.crossings i := by
  ext z
  show _ ∧ K.slab i (z, scaleLevel _ _) ∈ K.seam ↔ _
  rw [scaleLevel_zero]
  rfl

theorem crossingCount_shrink : (K.shrink hr).crossingCount = K.crossingCount :=
  Finset.sum_congr rfl fun i _ => congrArg ncard (K.crossings_shrink hr i)

theorem isTransverse_shrink (h : K.IsTransverse) : (K.shrink hr).IsTransverse where
  finite_crossings i := (K.crossings_shrink hr i).symm ▸ h.finite_crossings i
  slab_mem_seam_iff i z t hz := by
    show K.slab i (z, scaleLevel _ t) ∈ K.seam ↔ K.slab i (z, scaleLevel _ _) ∈ K.seam
    rw [scaleLevel_zero]
    exact h.slab_mem_seam_iff i z _ hz

theorem isCrossingMinimal_shrink (h : K.IsCrossingMinimal) : (K.shrink hr).IsCrossingMinimal where
  isTransverse := K.isTransverse_shrink hr h.isTransverse
  crossingCount_le K' h₁ h₂ h₃ h₄ h₅ :=
    (K.crossingCount_shrink hr).trans_le (h.crossingCount_le K' h₁ h₂ h₃ h₄ h₅)

end Carving

end Canon

end
