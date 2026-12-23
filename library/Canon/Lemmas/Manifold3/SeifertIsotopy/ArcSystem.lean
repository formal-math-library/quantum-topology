/-
Systems of arcs that cut a surface less a disc into discs, radial at the rim.
-/
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Arc systems

An arc system outside a disc of a surface, given by a chart, consists of strips about disjoint
proper arcs, radial in the chart near the rim, and of closed discs, round in charts, into which the
arcs cut the outside; the marked points of the surface are at most the centres of the discs.

## Main definitions

* `Manifold3.SeifertIsotopy.ArcSystem`: the systems.
* `Manifold3.SeifertIsotopy.ArcSystem.map`: the image under a homeomorphism that is radial near
  the disc.
-/

open Set Function Topology Metric

noncomputable section

namespace Manifold3.SeifertIsotopy

variable {B : Type*} [TopologicalSpace B]

/-- Strips and discs outside the open unit disc of the chart `J`; the marked points `C` are at
most centres of discs. -/
structure ArcSystem (J : ℂ → B) (C : Set B) where
  /-- The number of arcs. -/
  arcs : ℕ
  /-- The strips: the second coordinate runs across. -/
  strip : Fin arcs → ℝ × ℝ → B
  /-- The strips are open. -/
  isOpenEmbedding_strip : ∀ i, IsOpenEmbedding (strip i)
  /-- The strips miss the marked points. -/
  strip_notMem : ∀ i q, strip i q ∉ C
  /-- A strip is outside the open disc exactly between its ends. -/
  strip_mem_ball_iff : ∀ i q, strip i q ∈ J '' ball 0 1 ↔ q.1 ∉ Icc (0 : ℝ) 1
  /-- Outside the disc the strips are disjoint. -/
  disjoint_strip : Pairwise fun i j => Disjoint (strip i '' (Icc (0 : ℝ) 1 ×ˢ univ))
    (strip j '' (Icc (0 : ℝ) 1 ×ˢ univ))
  /-- Near the rim the strips are radial. -/
  radial : ∀ i, ∃ ε > (0 : ℝ), ∃ a b : ℝ → Circle, IsOpenEmbedding a ∧ IsOpenEmbedding b ∧
    ∀ t s, (t ∈ Icc 0 ε → strip i (t, s) = J ((1 + t : ℝ) * (a s : ℂ))) ∧
      (t ∈ Icc (1 - ε) 1 → strip i (t, s) = J ((2 - t : ℝ) * (b s : ℂ)))
  /-- The number of discs. -/
  pieces : ℕ
  /-- The charts of the discs. -/
  disc : Fin pieces → ℂ → B
  /-- The charts are open. -/
  isOpenEmbedding_disc : ∀ j, IsOpenEmbedding (disc j)
  /-- The charts have no marked point off the centre. -/
  disc_notMem : ∀ j v, v ≠ 0 → disc j v ∉ C
  /-- The discs are outside the open disc. -/
  disjoint_ball : ∀ j, Disjoint (disc j '' closedBall 0 1) (J '' ball 0 1)
  /-- The discs cover the outside. -/
  cover : (J '' ball 0 1)ᶜ ⊆ ⋃ j, disc j '' closedBall 0 1
  /-- The open discs miss the arcs and the disc. -/
  ball_subset : ∀ j, disc j '' ball 0 1 ⊆
    (J '' closedBall 0 1 ∪ ⋃ i, (fun t => strip i (t, 0)) '' Icc (0 : ℝ) 1)ᶜ
  /-- The rims of the discs are on the arcs and the disc. -/
  sphere_subset : ∀ j, disc j '' sphere 0 1 ⊆
    J '' closedBall 0 1 ∪ ⋃ i, (fun t => strip i (t, 0)) '' Icc (0 : ℝ) 1
  /-- Two discs meet on the arcs alone. -/
  inter_subset : Pairwise fun j k => disc j '' closedBall 0 1 ∩ disc k '' closedBall 0 1 ⊆
    ⋃ i, (fun t => strip i (t, 0)) '' Icc (0 : ℝ) 1

namespace ArcSystem

variable {J J' : ℂ → B} {C : Set B} (A : ArcSystem J C)

/-- The arcs. -/
def arcSet : Set B := ⋃ i, (fun t => A.strip i (t, 0)) '' Icc (0 : ℝ) 1

/-- The ends of the arcs. -/
def endSet : Set B := ⋃ i, {A.strip i (0, 0), A.strip i (1, 0)}

/-- There are finitely many ends. -/
theorem finite_endSet : A.endSet.Finite := finite_iUnion fun _ => toFinite _

/-- The arcs meet the closed disc in their ends. -/
theorem arcSet_inter_subset (hJ : IsOpenEmbedding J) :
    A.arcSet ∩ J '' closedBall 0 1 ⊆ A.endSet := by
  rintro x ⟨hx, v, hv, hvx⟩
  obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.1 hx
  refine mem_iUnion.2 ⟨i, ?_⟩
  by_contra hne
  simp only [mem_insert_iff, mem_singleton_iff, not_or] at hne
  have h0 : 0 < t := lt_of_le_of_ne ht.1 fun h => hne.1 (by rw [h])
  have h1 : t < 1 := lt_of_le_of_ne ht.2 fun h => hne.2 (by rw [h])
  -- an interior point of an arc is no point of the rim
  have hU : IsOpen (A.strip i '' (Ioo (0 : ℝ) 1 ×ˢ univ)) :=
    (A.isOpenEmbedding_strip i).isOpenMap _ (isOpen_Ioo.prod isOpen_univ)
  obtain ⟨_, ⟨q, hq, rfl⟩, hball⟩ := mem_closure_iff.1
    (hJ.continuous.continuousWithinAt.mem_closure_image
      (show v ∈ closure (ball (0 : ℂ) 1) by rwa [closure_ball _ one_ne_zero]))
    _ hU (hvx ▸ ⟨(t, 0), ⟨⟨h0, h1⟩, trivial⟩, rfl⟩)
  exact (A.strip_mem_ball_iff i q).1 hball ⟨hq.1.1.le, hq.1.2.le⟩

/-- **The image of a system** under a homeomorphism that carries one chart radially to another
near their closed discs. -/
def map (h : B ≃ₜ B) {η : ℝ} (hη : 0 < η) (σ : Circle ≃ₜ Circle)
    (hh : ∀ (t : ℝ) (u : Circle), t ∈ Icc 0 (1 + η) →
      h (J ((t : ℂ) * (u : ℂ))) = J' ((t : ℂ) * (σ u : ℂ))) :
    ArcSystem J' (h '' C) :=
  have hball : ∀ (s : Set ℝ), s ⊆ Icc 0 (1 + η) →
      h '' (J '' {v | ‖v‖ ∈ s}) = J' '' {v | ‖v‖ ∈ s} := fun s hs => by
    ext x
    constructor
    · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
      have he : v = (‖v‖ : ℂ) * (Circle.exp (Complex.arg v) : ℂ) := by
        rw [Circle.coe_exp, Complex.norm_mul_exp_arg_mul_I]
      refine ⟨(‖v‖ : ℂ) * (σ (Circle.exp (Complex.arg v)) : ℂ), ?_, ?_⟩
      · simpa [mem_ofPred_eq, Circle.norm_coe] using hv
      · rw [← hh _ _ (hs hv), ← he]
    · rintro ⟨v, hv, rfl⟩
      refine ⟨_, ⟨(‖v‖ : ℂ) * (σ.symm (Circle.exp (Complex.arg v)) : ℂ), ?_, rfl⟩, ?_⟩
      · simpa [mem_ofPred_eq, Circle.norm_coe] using hv
      · rw [hh _ _ (hs hv), σ.apply_symm_apply, Circle.coe_exp, Complex.norm_mul_exp_arg_mul_I]
  have hopen : h '' (J '' ball 0 1) = J' '' ball 0 1 := by
    have := hball (Ico 0 1) fun x hx => ⟨hx.1, by linarith [hx.2]⟩
    simpa [ball, dist_zero_right] using this
  have hclosed : h '' (J '' closedBall 0 1) = J' '' closedBall 0 1 := by
    have := hball (Icc 0 1) fun x hx => ⟨hx.1, by linarith [hx.2]⟩
    simpa [closedBall, dist_zero_right] using this
  have hmid : h '' (⋃ i, (fun t => A.strip i (t, 0)) '' Icc (0 : ℝ) 1) =
      ⋃ i, (fun t => (h ∘ A.strip i) (t, 0)) '' Icc (0 : ℝ) 1 := by
    simp only [image_iUnion, image_image, Function.comp_apply]
  { arcs := A.arcs
    strip := fun i => h ∘ A.strip i
    isOpenEmbedding_strip := fun i => h.isOpenEmbedding.comp (A.isOpenEmbedding_strip i)
    strip_notMem := fun i q => fun hq => A.strip_notMem i q (h.injective.mem_set_image.1 hq)
    strip_mem_ball_iff := fun i q => by
      rw [← hopen, Function.comp_apply, h.injective.mem_set_image]
      exact A.strip_mem_ball_iff i q
    disjoint_strip := fun i j hij => by
      simp only [image_comp]
      exact (disjoint_image_iff h.injective).2 (A.disjoint_strip hij)
    radial := fun i => by
      obtain ⟨ε, hε, a, b, ha, hb, hab⟩ := A.radial i
      refine ⟨min ε η, lt_min hε hη, σ ∘ a, σ ∘ b, σ.isOpenEmbedding.comp ha,
        σ.isOpenEmbedding.comp hb, fun t s => ⟨fun ht => ?_, fun ht => ?_⟩⟩
      · rw [Function.comp_apply, (hab t s).1 ⟨ht.1, ht.2.trans (min_le_left _ _)⟩]
        exact hh _ _ ⟨by linarith [ht.1], by linarith [ht.2.trans (min_le_right ε η)]⟩
      · rw [Function.comp_apply, (hab t s).2 ⟨by linarith [ht.1, min_le_left ε η], ht.2⟩]
        exact hh _ _ ⟨by linarith [ht.2], by linarith [ht.1, min_le_right ε η]⟩
    pieces := A.pieces
    disc := fun j => h ∘ A.disc j
    isOpenEmbedding_disc := fun j => h.isOpenEmbedding.comp (A.isOpenEmbedding_disc j)
    disc_notMem := fun j v hv => fun hq => A.disc_notMem j v hv (h.injective.mem_set_image.1 hq)
    disjoint_ball := fun j => by
      rw [image_comp, ← hopen]
      exact (disjoint_image_iff h.injective).2 (A.disjoint_ball j)
    cover := by
      intro x hx
      obtain ⟨y, rfl⟩ := h.surjective x
      obtain ⟨j, hj⟩ := mem_iUnion.1 (A.cover (fun hy => hx (hopen ▸ mem_image_of_mem h hy)))
      exact mem_iUnion.2 ⟨j, by rw [image_comp]; exact mem_image_of_mem h hj⟩
    ball_subset := fun j => by
      rw [image_comp, ← hclosed, ← hmid, ← image_union]
      exact (image_mono (A.ball_subset j)).trans (image_compl_subset h.injective)
    sphere_subset := fun j => by
      rw [image_comp, ← hclosed, ← hmid, ← image_union]
      exact image_mono (A.sphere_subset j)
    inter_subset := fun j k hjk => by
      simp only []
      rw [image_comp, image_comp, ← image_inter h.injective, ← hmid]
      exact image_mono (A.inter_subset hjk) }

end ArcSystem

end Manifold3.SeifertIsotopy

end
