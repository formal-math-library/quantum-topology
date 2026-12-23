/-
The ends of the diagram of a link.
-/
import Canon.Lemmas.Skein.HalfTwistBand
import Canon.Lemmas.Skein.Relative.Push
import Canon.Lemmas.MixedLemmas.Skein.ForwardFlow

/-!
# The ends of a diagram

The push along a forward flow carries the points of a link over the marked points one to one onto
the ends of its diagram, and the ends of an arc of the link to the ends of an arc of the diagram.

## Main results

* `MixedLemmas.Skein.exists_end_eq_of_fst_mem`: the points of a link over the marked points are the
  end points of its centre lines, if these end over marked points.
* `MixedLemmas.Skein.IsForwardFlow.joinedIn_push`: the arcs of a link are pushed to arcs.
* `MixedLemmas.Skein.IsDrawnBy.exists_push_ends`: the ends of the diagram.
-/

open scoped Manifold ContDiff Topology
open Set _root_.Skein

noncomputable section

namespace MixedLemmas.Skein

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F] {B : Set F}

/-- If the centre lines of the bands of a link end over marked points, then the points of the link
over the marked points are end points of centre lines. -/
theorem exists_end_eq_of_fst_mem {n m : ℕ} {c : Fin n → ℝ × ℝ → F × ℝ}
    {a : Fin m → ℝ × ℝ → F × ℝ} (h : IsMarkedLinkParam (𝓡∂ 2) B c a)
    (hB : B ⊆ (𝓡∂ 2).boundary F) (hends : ∀ j, (a j (0, 0)).1 ∈ B ∧ (a j (1, 0)).1 ∈ B)
    {x : F × ℝ} (hx : x ∈ bandSystemSet c a) (hxB : x.1 ∈ B) :
    ∃ j, ∃ t ∈ Icc (0 : ℝ) 1, a j (t, 0) = x := by
  have hb : x ∈ ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).boundary (F × ℝ) :=
    TangleStack.mem_boundary_prod_real_iff.2 (hB hxB)
  rcases hx with ⟨i, s, t, ht, rfl⟩ | hx
  · exact absurd (h.1.1.2.2.2.2 i s t ht) (disjoint_left.1
      (ModelWithCorners.disjoint_interior_boundary (I := (𝓡∂ 2).prod 𝓘(ℝ, ℝ))) · hb)
  · obtain ⟨j, p, hp, rfl⟩ := mem_iUnion.1 hx
    have h01 := (h.1.2.2.2.2.1 j p hp).1 hb
    have hB0 : (a j (p.1, 0)).1 ∈ B := by
      rcases h01 with e | e <;> rw [e]
      exacts [(hends j).1, (hends j).2]
    obtain ⟨q, -, hq⟩ := h.2.2.1 j p.1 h01
    exact ⟨j, p.1, hp.1, congrArg (a j) ((hq (p.1, 0) ⟨⟨hp.1, by norm_num⟩, rfl, hB0⟩).trans
      (hq p ⟨hp, rfl, hxB⟩).symm)⟩

variable [IsManifold (𝓡∂ 2) ∞ F] {o : Manifold.Orientation (𝓡∂ 2) F}

/-- The vertical lines over the marked points are pushed to disjoint arcs, each injectively. -/
theorem IsForwardFlow.injOn_push {φ : ℝ → F → F} (h : IsForwardFlow o B φ) :
    InjOn (push φ) {x | x.1 ∈ B} := by
  rintro ⟨b, s⟩ hb ⟨b', s'⟩ hb' e
  obtain ⟨ψ, -, hd, -, hm⟩ := h.2.2.2
  obtain ⟨y, hy, -, -, hby⟩ := hm ⟨b, hb⟩ (Real.exp s) (Real.exp_pos s)
  obtain ⟨y', hy', -, -, hby'⟩ := hm ⟨b', hb'⟩ (Real.exp s') (Real.exp_pos s')
  obtain rfl : b = b' := by
    by_contra hne
    exact disjoint_left.1 (hd fun h => hne (congrArg Subtype.val h)) (mem_image_of_mem _ hy)
      ⟨y', hy', hby'.symm.trans (e.symm.trans hby)⟩
  exact Prod.ext rfl (Real.exp_injective (h.injective hb e))

/-- A link with a diagram has a parametrisation by bands, with centre lines that end over marked
points, such that the push along a forward flow carries the centre lines onto the curves of the
diagram. -/
theorem IsDrawnBy.exists_push {L : MarkedLink (𝓡∂ 2) B} {D : SurfaceDiagram B}
    (h : IsDrawnBy o L D) : ∃ (φ : ℝ → F → F) (n m : ℕ) (c : Fin n → ℝ × ℝ → F × ℝ)
      (a : Fin m → ℝ × ℝ → F × ℝ), IsForwardFlow o B φ ∧ IsMarkedLinkParam (𝓡∂ 2) B c a ∧
      L.1 = bandSystemSet c a ∧ (∀ j, (a j (0, 0)).1 ∈ B ∧ (a j (1, 0)).1 ∈ B) ∧
      D.carrier = push φ '' relCoreSet c a := by
  obtain ⟨φ, η, n, m, c, a, hφ, -, hp, hL, hends, -, -, -, hC, -⟩ := h
  rw [relCoreSet_comp (fibrePush φ η) c a, image_image] at hC
  exact ⟨φ, n, m, c, a, hφ, hp, hL, hends, hC⟩

section Param

variable {φ : ℝ → F → F} {n m : ℕ} {c : Fin n → ℝ × ℝ → F × ℝ} {a : Fin m → ℝ × ℝ → F × ℝ}

/-- The push of the centre lines of a link meets the boundary in the points that come from the
points of the link over the marked points. -/
theorem IsForwardFlow.push_inter_boundary (hφ : IsForwardFlow o B φ)
    (hp : IsMarkedLinkParam (𝓡∂ 2) B c a)
    (hends : ∀ j, (a j (0, 0)).1 ∈ B ∧ (a j (1, 0)).1 ∈ B) :
    push φ '' relCoreSet c a ∩ (𝓡∂ 2).boundary F =
      push φ '' {x ∈ bandSystemSet c a | x.1 ∈ B} := by
  ext y
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, hy⟩
    have hxb : x ∈ ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).boundary (F × ℝ) :=
      TangleStack.mem_boundary_prod_real_iff.2 ((hφ.mem_boundary_iff _).1 hy)
    refine ⟨x, ?_, rfl⟩
    rcases hx with ⟨i, s, rfl⟩ | ⟨j, s, h0, h1, rfl⟩
    · exact absurd (hp.1.1.2.2.2.2 i s 0 (by simp)) (disjoint_left.1
        (ModelWithCorners.disjoint_interior_boundary (I := (𝓡∂ 2).prod 𝓘(ℝ, ℝ))) · hxb)
    · have hm : ((s, 0) : ℝ × ℝ) ∈ bandRect := ⟨⟨h0, h1⟩, by norm_num⟩
      refine ⟨Or.inr (mem_iUnion.2 ⟨j, _, hm, rfl⟩), ?_⟩
      rcases (hp.1.2.2.2.2.1 j _ hm).1 hxb with e | e <;> obtain rfl : s = _ := e
      exacts [(hends j).1, (hends j).2]
  · rintro ⟨x, ⟨hx, hxB⟩, rfl⟩
    obtain ⟨j, t, ht, rfl⟩ := exists_end_eq_of_fst_mem hp hφ.subset_boundary hends hx hxB
    exact ⟨⟨_, Or.inr ⟨j, t, ht.1, ht.2, rfl⟩, rfl⟩,
      (hφ.mem_boundary_iff _).2 (hφ.subset_boundary hxB)⟩

/-- Points of a link over marked points which are joined in the link are pushed to points which are
joined in the push of its centre lines. -/
theorem IsForwardFlow.joinedIn_push [T2Space F] (hφ : IsForwardFlow o B φ)
    (hp : IsMarkedLinkParam (𝓡∂ 2) B c a)
    (hends : ∀ j, (a j (0, 0)).1 ∈ B ∧ (a j (1, 0)).1 ∈ B) {x y : F × ℝ} (hx : x.1 ∈ B)
    (hy : y.1 ∈ B) (h : JoinedIn (bandSystemSet c a) x y) :
    JoinedIn (push φ '' relCoreSet c a) (push φ x) (push φ y) := by
  obtain ⟨j, t, ht, rfl⟩ := exists_end_eq_of_fst_mem hp hφ.subset_boundary hends h.source_mem hx
  obtain ⟨j', t', ht', rfl⟩ := exists_end_eq_of_fst_mem hp hφ.subset_boundary hends h.target_mem hy
  have hm : ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) 1 → ((t, 0) : ℝ × ℝ) ∈ bandRect := fun ht =>
    ⟨ht, by norm_num⟩
  obtain ⟨p, hpm, e⟩ := HalfPlaneBand.subset_arc_of_isPreconnected hp.1
    (isPreconnected_range h.somePath.continuous) (range_subset_iff.2 h.somePath_mem)
    (x := a j (t, 0)) ⟨0, h.somePath.source⟩ (mem_image_of_mem _ (hm ht))
    ⟨1, h.somePath.target⟩
  obtain rfl := (hp.1.2.2.2.1 j j' p hpm _ (hm ht') e).1
  have hc : ContinuousOn (fun s : ℝ => push φ (a j (s, 0))) (Icc 0 1) := by
    have h1 : Continuous (push φ) := hφ.1.continuous.comp
      ((Real.continuous_exp.comp continuous_snd).prodMk continuous_fst)
    exact h1.comp_continuousOn ((hp.1.2.1 j).continuousOn.comp (by fun_prop) fun s hs => hm hs)
  refine ((((convex_Icc (0 : ℝ) 1).isPathConnected ⟨t, ht⟩).image' hc).joinedIn _ ⟨t, ht, rfl⟩ _
    ⟨t', ht', rfl⟩).mono ?_
  rintro _ ⟨s, hs, rfl⟩
  exact mem_image_of_mem _ (Or.inr ⟨j, s, hs.1, hs.2, rfl⟩)

end Param

/-- **The ends of a diagram.**  The push which turns a link into a link with a diagram carries the
points of the link over the marked points one to one onto the ends of the diagram. -/
theorem IsDrawnBy.exists_push_ends {L : MarkedLink (𝓡∂ 2) B} {D : SurfaceDiagram B}
    (h : IsDrawnBy o L D) : ∃ φ, IsForwardFlow o B φ ∧ InjOn (push φ) {x ∈ L.1 | x.1 ∈ B} ∧
      D.carrier ∩ (𝓡∂ 2).boundary F = push φ '' {x ∈ L.1 | x.1 ∈ B} := by
  obtain ⟨φ, n, m, c, a, hφ, hp, hL, hends, hC⟩ := h.exists_push
  exact ⟨φ, hφ, hφ.injOn_push.mono fun x hx => hx.2,
    by rw [hC, hL, hφ.push_inter_boundary hp hends]⟩

end MixedLemmas.Skein
