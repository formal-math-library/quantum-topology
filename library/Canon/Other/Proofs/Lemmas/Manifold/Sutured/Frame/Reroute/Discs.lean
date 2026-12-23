import Canon.Other.Proofs.Lemmas.Manifold.Surface.ComponentInheritance
import Canon.Other.Proofs.Lemmas.Manifold.Surface.SimplyConnectedClassification
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.DiscSurface
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Reroute.Smoothing
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Recursion.ZeroDiscs

/-!
# The discs after a rerouting

The ones of the smoothed map are transversal to everything a frame asks for, and the shift carries
their components to those of the other discs and of what stays with the patches. So they are discs,
with the crossings and the bottoms of these.

## Main results

* `Canon.Sutured.Frame.Smoothed.image_component_of_other`
* `Canon.Sutured.Frame.Smoothed.image_component_of_moved`
* `Canon.Sutured.Frame.Smoothed.isDisc`
-/

noncomputable section

open Set Filter Topology Function Metric
open scoped Manifold ContDiff

namespace Canon.Sutured.Frame

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {O : Set N} {P : Piece N} {F : Frame O P} {b : N → ℝ} {s : ℝ} {D B G X : Set N}
  (σ : F.Smoothed b s D B G X)

namespace Smoothed

/-- A point of a core or a suture rests under the shift and under its inverse. -/
theorem shift_eq {x : N} (hx : (∃ i, 0 ≤ F.core i x) ∨ x ∈ P.sutures) :
    σ.shift x = x ∧ σ.shift.symm x = x := by
  have key : ∀ y, σ.shift y ≠ y → x ≠ y ∧ x ≠ σ.shift y := fun y hy => by
    have h := (σ.shift_moves y).2.2
    obtain ⟨hc, hs, hs'⟩ := h hy
    constructor <;> rintro rfl <;> rcases hx with ⟨i, hi⟩ | hx'
    exacts [(hc i).1.not_ge hi, hs hx', (hc i).2.not_ge hi, hs' hx']
  refine ⟨by_contra fun h => (key x h).1 rfl, by_contra fun h => ?_⟩
  refine (key (σ.shift.symm x) ?_).2 (σ.shift.apply_symm_apply x).symm
  rwa [σ.shift.apply_symm_apply, ne_comm]

/-- The shift keeps the side, the edge and the part off the cores. -/
theorem shift_keeps (x : N) : (0 ≤ P.height (σ.shift x) ↔ 0 ≤ P.height x) ∧
    (P.height (σ.shift x) = 0 ↔ P.height x = 0) ∧
    (σ.shift x ∈ offCores P F.core ↔ x ∈ offCores P F.core) := by
  have h := σ.shift_moves x
  refine ⟨h.1, h.2.1, and_congr h.1 (forall_congr' fun i => ?_)⟩
  by_cases hx : σ.shift x = x
  · rw [hx]
  · exact iff_of_true ((h.2.2 hx).1 i).2.le ((h.2.2 hx).1 i).1.le

/-- A point is one of the new ones just when it is carried to the other discs, the part that stays
or the patches. -/
theorem mem_iff {x : N} :
    x ∈ discSet P F.core σ.disc ↔ σ.shift x ∈ discSet P F.core F.disc \ D ∪ B ∪ G := by
  rw [← σ.image_discSet, σ.shift.injective.mem_set_image]

/-- The new discs are regular. -/
theorem regular {x : N} (hx : x ∈ discSet P F.core σ.disc) :
    mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (σ.disc y).im) x ≠ 0 := by
  rcases σ.differential x hx with ⟨hd, he⟩ | h
  · rw [he]; exact F.regular x hd
  · exact h.2.2.1

/-- The differential of a pair depends on the second map through its differential alone. -/
private theorem surjective_congr {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {g : N → V} {f f' : N → W} {x : N}
    (hg : MDifferentiableAt (𝓡 3) 𝓘(ℝ, V) g x) (hf : MDifferentiableAt (𝓡 3) 𝓘(ℝ, W) f x)
    (hf' : MDifferentiableAt (𝓡 3) 𝓘(ℝ, W) f' x)
    (he : mfderiv (𝓡 3) 𝓘(ℝ, W) f' x = mfderiv (𝓡 3) 𝓘(ℝ, W) f x)
    (hs : Surjective (mfderiv (𝓡 3) 𝓘(ℝ, V × W) (fun y => (g y, f y)) x)) :
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, V × W) (fun y => (g y, f' y)) x) := fun z => by
  obtain ⟨v, hv⟩ := hs z
  refine ⟨v, (mfderiv_pair_apply hg hf' v).trans (Eq.trans ?_ hv)⟩
  refine Eq.trans ?_ (mfderiv_pair_apply hg hf v).symm
  exact congrArg (fun w : W => ((show V from mfderiv (𝓡 3) 𝓘(ℝ, V) g x v), w))
    (DFunLike.congr_fun he v)

/-- Maps with one differential make pairs with one differential. -/
private theorem mfderiv_pair_congr {g : N → ℝ} {f f' : N → ℝ} {x : N}
    (hg : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) g x) (hf : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) f x)
    (hf' : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) f' x)
    (he : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f' x = mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f x) :
    mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (g y, f' y)) x =
      mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (g y, f y)) x :=
  ContinuousLinearMap.ext fun v => (mfderiv_pair_apply hg hf' v).trans
    (Eq.trans (congrArg (fun w : ℝ => ((show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) g x v), w))
      (DFunLike.congr_fun he v)) (mfderiv_pair_apply hg hf v).symm)

/-- The imaginary part of the new map is smooth. -/
private theorem mdifferentiableAt_im (x : N) :
    MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (σ.disc y).im) x :=
  (Complex.imCLM.contMDiff.comp σ.contMDiff x).mdifferentiableAt (by simp)

/-- The imaginary part of the old map is smooth. -/
private theorem mdifferentiableAt_im_old (F : Frame O P) (x : N) :
    MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (F.disc y).im) x :=
  (Complex.imCLM.contMDiff.comp F.contMDiff x).mdifferentiableAt (by simp)

/-- The new discs cross the edge transversely. -/
theorem transverse_edge {x : N} (hx : x ∈ discSet P F.core σ.disc) (h0 : P.height x = 0) :
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (P.height y, (σ.disc y).im)) x) := by
  rcases σ.differential x hx with ⟨hd, he⟩ | h
  · exact surjective_congr ((P.isCompactSide.contMDiff x).mdifferentiableAt (by simp))
      (mdifferentiableAt_im_old F x) (σ.mdifferentiableAt_im x) he (F.transverse_edge x hd h0)
  · exact h.2.2.2 h0

/-- The new discs cross the sutures transversely. -/
theorem transverse_sutures {x : N} (hx : x ∈ discSet P F.core σ.disc) (h0 : P.height x = 0)
    (hs : P.sign x = 0) : Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ)
      (fun y => (P.height y, P.sign y, (σ.disc y).im)) x) := by
  rcases σ.differential x hx with ⟨hd, he⟩ | h
  · have hh : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) P.height x :=
      (P.isCompactSide.contMDiff x).mdifferentiableAt (by simp)
    have hsg : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) P.sign x :=
      (P.contMDiff_sign x).mdifferentiableAt (by simp)
    exact surjective_congr hh (hsg.prodMk_space (mdifferentiableAt_im_old F x))
      (hsg.prodMk_space (σ.mdifferentiableAt_im x))
      (mfderiv_pair_congr hsg (mdifferentiableAt_im_old F x) (σ.mdifferentiableAt_im x) he)
      (F.transverse_sutures x hd h0 hs)
  · exact absurd ⟨h0, hs⟩ h.1

/-- The new discs cross the cores transversely. -/
theorem transverse_core (i : Fin F.card) {x : N} (hx : x ∈ discSet P F.core σ.disc)
    (hi : F.core i x = 0) :
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (F.core i y, (σ.disc y).im)) x) := by
  rcases σ.differential x hx with ⟨hd, he⟩ | h
  · exact surjective_congr (((F.isStage i).isCompactSide.contMDiff x).mdifferentiableAt (by simp))
      (mdifferentiableAt_im_old F x) (σ.mdifferentiableAt_im x) he (F.transverse_core i x hd hi)
  · exact absurd hi (h.2.1 i).ne

/-- The new discs cross the mouths transversely. -/
theorem transverse_mouth (i : Fin F.card) {x : N} (hx : x ∈ discSet P F.core σ.disc)
    (h0 : P.height x = 0) (hi : F.core i x = 0) :
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ)
      (fun y => (P.height y, F.core i y, (σ.disc y).im)) x) := by
  rcases σ.differential x hx with ⟨hd, he⟩ | h
  · have hh : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) P.height x :=
      (P.isCompactSide.contMDiff x).mdifferentiableAt (by simp)
    have hc : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (F.core i) x :=
      ((F.isStage i).isCompactSide.contMDiff x).mdifferentiableAt (by simp)
    exact surjective_congr hh (hc.prodMk_space (mdifferentiableAt_im_old F x))
      (hc.prodMk_space (σ.mdifferentiableAt_im x))
      (mfderiv_pair_congr hc (mdifferentiableAt_im_old F x) (σ.mdifferentiableAt_im x) he)
      (F.transverse_mouth i x hd h0 hi)
  · exact absurd hi (h.2.1 i).ne

end Smoothed

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] in
/-- In a union of two disjoint closed sets the component of a point of the first lies in it. -/
private theorem connectedComponentIn_union_of_mem {A C : Set N} (hA : IsClosed A) (hC : IsClosed C)
    (hd : Disjoint A C) {x : N} (hx : x ∈ A) :
    connectedComponentIn (A ∪ C) x = connectedComponentIn A x := by
  refine (isPreconnected_connectedComponentIn.subset_connectedComponentIn
    (mem_connectedComponentIn (show x ∈ A ∪ C from .inl hx))
      fun y hy => by_contra fun hyA => ?_).antisymm
      (connectedComponentIn_mono x (subset_union_left (s := A) (t := C)))
  obtain ⟨z, -, hzA, hzC⟩ := isPreconnected_closed_iff.1 isPreconnected_connectedComponentIn A C
    hA hC (connectedComponentIn_subset _ _) ⟨x, mem_connectedComponentIn (Or.inl hx), hx⟩
    ⟨y, hy, (connectedComponentIn_subset _ _ hy).resolve_left hyA⟩
  exact disjoint_left.1 hd hzA hzC

variable [IsManifold (𝓡 3) ∞ N]

omit [IsManifold (𝓡 3) ∞ N] in
/-- A component of the other discs is a disc. -/
theorem connectedComponentIn_discSet_diff (F : Frame O P) {D : Set N} (hD : D ∈ F.discs) {x : N}
    (hx : x ∈ discSet P F.core F.disc \ D) :
    connectedComponentIn (discSet P F.core F.disc \ D) x =
      connectedComponentIn (discSet P F.core F.disc) x := by
  refine (connectedComponentIn_mono x sdiff_subset).antisymm
    (isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn hx.1) fun y hy => ⟨connectedComponentIn_subset _ _ hy,
        fun hyD => hx.2 ?_⟩)
  rw [← F.eq_of_mem_discs hD hyD, ← connectedComponentIn_eq hy]
  exact mem_connectedComponentIn hx.1

omit [IsManifold (𝓡 3) ∞ N] in
/-- The other discs and the moved one with its patches are apart. -/
theorem IsReroute.disjoint_other (h : F.IsReroute b s D B G X) :
    Disjoint (discSet P F.core F.disc \ D) (B ∪ G) :=
  disjoint_left.2 fun _ hx hx' => hx.2 (hx'.elim (fun hB => h.subset_disc hB)
    fun hG => h.subset_disc (h.inter_discSet ⟨hG, hx.1⟩))

namespace Smoothed

variable [T2Space N] (h : F.IsReroute b s D B G X)
include h

/-- A new disc carried among the other discs is carried onto one. -/
theorem image_component_of_other {x : N} (hx : x ∈ discSet P F.core σ.disc)
    (hT : σ.shift x ∈ discSet P F.core F.disc \ D) :
    σ.shift '' connectedComponentIn (discSet P F.core σ.disc) x =
      connectedComponentIn (discSet P F.core F.disc) (σ.shift x) := by
  rw [σ.shift.image_connectedComponentIn hx, σ.image_discSet, union_assoc,
    connectedComponentIn_union_of_mem (F.isClosed_discSet_diff h.mem_discs)
      (h.isClosed_kept.union h.isCompact_patches.isClosed) h.disjoint_other hT,
    F.connectedComponentIn_discSet_diff h.mem_discs hT]

/-- Another new disc is carried onto a component of what stays and the patches. -/
theorem image_component_of_moved {x : N} (hx : x ∈ discSet P F.core σ.disc)
    (hT : σ.shift x ∈ B ∪ G) :
    σ.shift '' connectedComponentIn (discSet P F.core σ.disc) x =
      connectedComponentIn (B ∪ G) (σ.shift x) := by
  rw [σ.shift.image_connectedComponentIn hx, σ.image_discSet, union_assoc, union_comm,
    connectedComponentIn_union_of_mem (h.isClosed_kept.union h.isCompact_patches.isClosed)
      (F.isClosed_discSet_diff h.mem_discs) h.disjoint_other.symm hT]

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] h in
/-- A new disc is carried into one of the two kinds. -/
theorem shift_mem {x : N} (hx : x ∈ discSet P F.core σ.disc) :
    σ.shift x ∈ discSet P F.core F.disc \ D ∨ σ.shift x ∈ B ∪ G := by
  rcases σ.mem_iff.1 hx with (h1 | h1) | h1
  exacts [.inl h1, .inr (.inl h1), .inr (.inr h1)]

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] h in
/-- A set of cores and sutures is met by a new disc where it is met by its image. -/
theorem inter_eq {C S : Set N} (hS : ∀ y ∈ S, (∃ i, 0 ≤ F.core i y) ∨ y ∈ P.sutures) :
    C ∩ S = σ.shift '' C ∩ S := by
  ext y
  refine ⟨fun hy => ⟨⟨y, hy.1, (σ.shift_eq (hS y hy.2)).1⟩, hy.2⟩, ?_⟩
  rintro ⟨⟨z, hz, rfl⟩, hy⟩
  have := (σ.shift_eq (hS _ hy)).2
  rw [σ.shift.symm_apply_apply] at this
  exact ⟨this ▸ hz, hy⟩

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] h in
/-- A new disc has the crossings of its image. -/
theorem inter_sutures (C : Set N) : C ∩ P.sutures = σ.shift '' C ∩ P.sutures :=
  σ.inter_eq fun _ hy => .inr hy

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] h in
/-- A new disc meets the edge of a core where its image does. -/
theorem inter_core (C : Set N) (i : Fin F.card) :
    C ∩ {y | F.core i y = 0} = σ.shift '' C ∩ {y | F.core i y = 0} :=
  σ.inter_eq fun _ hy => .inl ⟨i, hy.ge⟩

/-- A free new disc crosses the sutures at least twice. -/
theorem two_le_crossings {x : N} (hx : x ∈ discSet P F.core σ.disc)
    (hd : ∀ i, Disjoint (connectedComponentIn (discSet P F.core σ.disc) x)
      {y | F.core i y = 0}) :
    2 ≤ (connectedComponentIn (discSet P F.core σ.disc) x ∩ P.sutures).ncard := by
  have hd' : ∀ i, Disjoint (σ.shift '' connectedComponentIn (discSet P F.core σ.disc) x)
      {y | F.core i y = 0} := fun i => by
    rw [disjoint_iff_inter_eq_empty, ← σ.inter_core, ← disjoint_iff_inter_eq_empty]
    exact hd i
  rw [σ.inter_sutures]
  rcases σ.shift_mem hx with hT | hT
  · rw [σ.image_component_of_other h hx hT] at hd' ⊢
    exact F.two_le_crossings _ hT.1 hd'
  · rw [σ.image_component_of_moved h hx hT] at hd' ⊢
    exact h.two_le_crossings _ hT hd'

/-- A new disc meets the cores in a connected set. -/
theorem isPreconnected_bottom {x : N} (hx : x ∈ discSet P F.core σ.disc) :
    IsPreconnected (connectedComponentIn (discSet P F.core σ.disc) x ∩
      {y | ∃ i, F.core i y = 0}) := by
  rw [σ.inter_eq (S := {y | ∃ i, F.core i y = 0}) fun y ⟨i, hy⟩ => .inl ⟨i, hy.ge⟩]
  rcases σ.shift_mem hx with hT | hT
  · rw [σ.image_component_of_other h hx hT]
    exact F.isPreconnected_bottom _ hT.1
  · rw [σ.image_component_of_moved h hx hT]
    set C := connectedComponentIn (B ∪ G) (σ.shift x)
    by_cases hne : (C ∩ {y | ∃ i, F.core i y = 0}).Nonempty
    swap
    · rw [not_nonempty_iff_eq_empty.1 hne]; exact isPreconnected_empty
    have hsub : ∀ y ∈ D ∩ {y | ∃ i, F.core i y = 0}, y ∈ B := fun y ⟨hyD, i, hy⟩ =>
      by_contra fun hB => (h.core_neg y (.inl ⟨hyD, hB⟩) i).ne hy
    have heq : C ∩ {y | ∃ i, F.core i y = 0} = D ∩ {y | ∃ i, F.core i y = 0} := by
      refine Subset.antisymm (fun y hy => ⟨?_, hy.2⟩) fun y hy => ⟨?_, hy.2⟩
      · obtain ⟨i, hi⟩ := hy.2
        exact h.subset_disc ((connectedComponentIn_subset _ _ hy.1).resolve_right
          fun hG => (h.core_neg y (.inr hG) i).ne hi)
      · obtain ⟨z, hz, i, hi⟩ := hne
        have hzD : z ∈ D := h.subset_disc ((connectedComponentIn_subset _ _ hz).resolve_right
          fun hG => (h.core_neg z (.inr hG) i).ne hi)
        have hb := F.isPreconnected_bottom z (F.subset_discSet h.mem_discs hzD)
        rw [F.eq_of_mem_discs h.mem_discs hzD] at hb
        show y ∈ connectedComponentIn (B ∪ G) (σ.shift x)
        rw [connectedComponentIn_eq hz]
        exact hb.subset_connectedComponentIn ⟨hzD, i, hi⟩ (fun w hw => .inl (hsub w hw)) hy
    obtain ⟨z, hz⟩ := heq ▸ hne
    have hb := F.isPreconnected_bottom z (F.subset_discSet h.mem_discs hz.1)
    rw [F.eq_of_mem_discs h.mem_discs hz.1] at hb
    rwa [heq]

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] in
/-- The edge of each core off the new discs is as before. -/
theorem collar_eq (i : Fin F.card) :
    {x | 0 < P.height x ∧ F.core i x = 0 ∧ σ.disc x ≠ 1} =
      {x | 0 < P.height x ∧ F.core i x = 0 ∧ F.disc x ≠ 1} := by
  ext x
  refine and_congr_right fun h0 => and_congr_right fun hi => not_congr ?_
  have hoff : x ∈ offCores P F.core := ⟨h0.le, fun j => by
    by_cases hji : j = i
    · rw [hji, hi]
    · exact le_of_lt (not_le.1 fun hj => (F.disjoint hji).le_bot ⟨hj, hi.ge⟩)⟩
  have hT := (σ.shift_eq (x := x) (.inl ⟨i, hi.ge⟩)).1
  have hmv : x ∉ D \ B ∪ G := fun hm => (h.core_neg x hm i).ne hi
  constructor
  · intro h1
    have hS := σ.mem_iff.1 (⟨hoff, h1⟩ : x ∈ discSet P F.core σ.disc)
    rw [hT] at hS
    rcases hS with (h2 | h2) | h2
    exacts [h2.1.2, (F.subset_discSet h.mem_discs (h.subset_disc h2)).2, absurd (Or.inr h2) hmv]
  · intro h1
    refine (show x ∈ discSet P F.core σ.disc from σ.mem_iff.2 ?_).2
    rw [hT]
    by_cases hxD : x ∈ D
    · exact .inl (.inr (by_contra fun hB => hmv (.inl ⟨hxD, hB⟩)))
    · exact .inl (.inl ⟨⟨hoff, h1⟩, hxD⟩)

variable [SigmaCompactSpace N]

/-- The new discs are discs. -/
theorem isDisc {x : N} (hx : x ∈ discSet P F.core σ.disc) :
    Nonempty (connectedComponentIn (discSet P F.core σ.disc) x ≃ₜ closedBall (0 : ℂ) 1) := by
  set S := discSet P F.core σ.disc
  rcases σ.shift_mem hx with hT | hT
  · obtain ⟨e⟩ := F.isDisc _ hT.1
    exact ⟨((σ.shift.image (connectedComponentIn S x)).trans
      (Homeomorph.setCongr (σ.image_component_of_other h hx hT))).trans e⟩
  have hne : ((∃ i, (connectedComponentIn (B ∪ G) (σ.shift x) ∩
      {y | F.core i y = 0}).Nonempty)) ∨
      (connectedComponentIn (B ∪ G) (σ.shift x) ∩ P.sutures).Nonempty := by
    by_cases hd : ∀ i, Disjoint (connectedComponentIn (B ∪ G) (σ.shift x)) {y | F.core i y = 0}
    · exact .inr (nonempty_of_ncard_ne_zero
        (two_pos.trans_le (h.two_le_crossings _ hT hd)).ne')
    · push Not at hd
      obtain ⟨i, hi⟩ := hd
      exact .inl ⟨i, not_disjoint_iff_nonempty_inter.1 hi⟩
  have : SimplyConnectedSpace (connectedComponentIn (B ∪ G) (σ.shift x)) :=
    h.simplyConnected _ hT
  have : SimplyConnectedSpace (connectedComponentIn S x) :=
    ((σ.shift.image (connectedComponentIn S x)).trans
      (Homeomorph.setCongr (σ.image_component_of_moved h hx hT))).toHomotopyEquiv
        |>.simplyConnectedSpace
  have hSc : IsCompact S :=
    F.isCompact_offCores.inter_right (isClosed_singleton.preimage σ.contMDiff.continuous)
  have : CompactSpace (connectedComponentIn S x) := isCompact_iff_compactSpace.1
    (hSc.of_isClosed_subset (TwoSidedLift.isClosed_connectedComponentIn_of_isClosed hSc.isClosed x)
      (connectedComponentIn_subset _ _))
  obtain ⟨hM, hbd⟩ := isTopologicalManifoldWithBoundary_ones_inter
    (fun i => (F.isStage i).isCompactSide.contMDiff) F.disjoint σ.contMDiff σ.norm_eq_one
    (fun y hy => σ.regular hy) (fun i y hy hi => σ.transverse_core i hy hi)
    P.isCompactSide.contMDiff (fun _ h => h) (fun y hy h0 => σ.transverse_edge hy h0)
    (fun i y hy h0 hi => σ.transverse_mouth i hy h0 hi)
  rw [show discSet P F.core σ.disc ∩ {y | 0 ≤ P.height y} = S from
    inter_eq_left.2 fun y hy => hy.1.1] at hM hbd
  refine nonempty_homeomorph_closedBall_of_simplyConnected (hM.connectedComponentIn hx) ?_
  obtain ⟨z, hz, hzb⟩ : ∃ z ∈ connectedComponentIn S x,
      P.height z = 0 ∨ ∃ i, F.core i z = 0 := by
    rw [← σ.image_component_of_moved h hx hT] at hne
    rcases hne with ⟨i, hi⟩ | hs
    · rw [← σ.inter_core] at hi
      obtain ⟨z, hz, hzi⟩ := hi
      exact ⟨z, hz, .inr ⟨i, hzi⟩⟩
    · rw [← σ.inter_sutures] at hs
      obtain ⟨z, hz, hzs⟩ := hs
      exact ⟨z, hz, .inl hzs.1⟩
  refine ⟨⟨z, hz⟩, (mem_manifoldBoundary_iff_of_isOpenEmbedding
    (hM.isOpenEmbedding_inclusion_component hx) _).1 ?_⟩
  rw [hbd]
  exact hzb

end Smoothed

end Canon.Sutured.Frame

end
