/-
Disjoint closed arcs on circles and boundary intervals.
-/
import Canon.Lemmas.OpenClosedTFT.Boundary.CircleArcs
import Canon.Published3.OpenClosed.BoundaryIntervals

/-!
# Arcs on circles and boundary intervals

Finitely many disjoint closed arcs on the circles `P × Circle`, given by lifts of their end points,
are boundary intervals in `P × Circle`, parametrised with constant speed. Up to the parametrisation
all boundary intervals in `P × Circle` are of this kind, and both notions leave the same free part.

## Main definitions and results

* `Published3.Links.BoundaryIntervals.ofCircleArcs`: the arcs as boundary intervals.
* `Published3.Links.BoundaryIntervals.free_ofCircleArcs`: the free parts agree.
* `Published3.Links.BoundaryIntervals.exists_ofCircleArcs`: all boundary intervals on circles are
  such arcs, up to the parametrisation.
-/

open Set OpenClosedTFT
open scoped Real unitInterval

noncomputable section

namespace Published3.Links.BoundaryIntervals

/-- A homeomorphism of the unit interval preserves the interior points. -/
theorem apply_mem_Ioo_iff (h : I ≃ₜ I) (t : I) : h t ∈ Ioo 0 1 ↔ t ∈ Ioo 0 1 := by
  rcases h.continuous.strictMono_of_inj_boundedOrder' h.injective with hm | hm
  · let e := hm.orderIsoOfSurjective h h.surjective
    have h0 : h 0 = 0 := e.map_bot
    have h1 : h 1 = 1 := e.map_top
    have := hm.lt_iff_lt (a := 0) (b := t)
    have := hm.lt_iff_lt (a := t) (b := 1)
    simp_all only [mem_Ioo]
  · let e := hm.dual_right.orderIsoOfSurjective _ (OrderDual.toDual.surjective.comp h.surjective)
    have h0 : h 0 = 1 := e.map_bot
    have h1 : h 1 = 0 := e.map_top
    have := hm.lt_iff_gt (a := t) (b := 0)
    have := hm.lt_iff_gt (a := 1) (b := t)
    simp_all only [mem_Ioo, and_comm]

/-- The parametrisation of an interval with constant speed preserves the interior points. -/
theorem iccHomeoI_symm_mem_Ioo_iff {a b : ℝ} (hab : a < b) (t : I) :
    ((iccHomeoI a b hab).symm t : ℝ) ∈ Ioo a b ↔ t ∈ Ioo 0 1 := by
  have h : 0 < b - a := sub_pos.2 hab
  have h' : (b - a) * t + a < b ↔ t < 1 := by
    rw [← lt_sub_iff_add_lt, mul_lt_iff_lt_one_right h]
    rfl
  rw [iccHomeoI_symm_apply_coe, mem_Ioo, lt_add_iff_pos_left, mul_pos_iff_of_pos_left h, h']
  rfl

variable {P ι : Type*} [TopologicalSpace P] [DiscreteTopology P]

/-- A path embedded in circles runs, up to the parametrisation, through a closed arc. -/
theorem exists_arc {f : I → P × Circle} (hf : Topology.IsEmbedding f) :
    ∃ (p : P) (a b : ℝ) (hab : a < b) (h : I ≃ₜ I), b < a + 2 * π ∧
      ∀ t, f t = (p, Circle.exp ((iccHomeoI a b hab).symm (h t))) := by
  have hc := hf.continuous
  obtain ⟨p, hp⟩ : ∃ p, ∀ t, (f t).1 = p := ⟨_, fun t =>
    PreconnectedSpace.constant (y := 0) inferInstance (by fun_prop : Continuous fun t => (f t).1)⟩
  obtain ⟨c, hc⟩ := Circle.exp_surjective (f 0).2
  obtain ⟨θ, hθ, -⟩ := Circle.isCoveringMap_exp.exists_path_lifts
    ⟨fun t => (f t).2, by fun_prop⟩ c hc.symm
  have hfθ (t : I) : f t = (p, Circle.exp (θ t)) := Prod.ext (hp t) (congrFun hθ t).symm
  have hi : Function.Injective θ := fun s t h => hf.injective (by rw [hfθ, hfθ, h])
  have hr := eq_Icc_of_connected_compact (isConnected_range θ.continuous)
    (isCompact_range θ.continuous)
  set a := sInf (range θ)
  set b := sSup (range θ)
  have hab : a < b := not_le.1 fun h => zero_ne_one (hi (subsingleton_Icc_of_ge h
    (hr ▸ mem_range_self (0 : I)) (hr ▸ mem_range_self 1)))
  let e : I ≃ₜ Icc a b := (θ.continuous.isClosedEmbedding hi).isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr hr)
  refine ⟨p, a, b, hab, e.trans (iccHomeoI a b hab), not_le.1 fun h => ?_, fun t => ?_⟩
  · have := Real.pi_pos
    obtain ⟨s, hs⟩ : a ∈ range θ := hr ▸ left_mem_Icc.2 hab.le
    obtain ⟨t, ht⟩ : a + 2 * π ∈ range θ := hr ▸ ⟨by linarith, h⟩
    obtain rfl : s = t := hf.injective (by rw [hfθ, hfθ, hs, ht, Circle.exp_add_two_pi])
    linarith
  · rw [hfθ, Homeomorph.trans_apply, Homeomorph.symm_apply_apply]
    rfl

variable [Finite ι]

/-- The arcs of a family, parametrised with constant speed, as boundary intervals. -/
def ofCircleArcs (A : CircleArcs P ι) : BoundaryIntervals (P × Circle) ι where
  finite := inferInstance
  interval i t := (A.comp i, Circle.exp ((iccHomeoI (A.lo i) (A.hi i) (A.lo_lt_hi i)).symm t))
  isEmbedding i := by
    refine (Continuous.isClosedEmbedding (by fun_prop) fun s t h => ?_).isEmbedding
    exact (iccHomeoI _ _ _).symm.injective (Subtype.ext (A.eq_of_exp_eq (Subtype.coe_prop _)
      (Subtype.coe_prop _) (Prod.ext_iff.1 h).2))
  eq_of_interval_eq i j s t h := A.disjoint i j _ _ (Subtype.coe_prop _) (Subtype.coe_prop _)
    (Prod.ext_iff.1 h).1 (Prod.ext_iff.1 h).2

/-- **The free part.** The free part of a family of arcs is the free part left by them as boundary
intervals. -/
theorem free_ofCircleArcs (A : CircleArcs P ι) : (ofCircleArcs A).free = A.free := by
  ext q
  rw [BoundaryIntervals.free, mem_compl_iff, mem_iUnion, not_exists]
  refine forall_congr' fun i => ⟨fun h t ht hq => h ?_, ?_⟩
  · let s := iccHomeoI _ _ (A.lo_lt_hi i) ⟨t, Ioo_subset_Icc_self ht⟩
    have hs : ((iccHomeoI _ _ (A.lo_lt_hi i)).symm s : ℝ) = t :=
      congrArg Subtype.val ((iccHomeoI _ _ _).symm_apply_apply _)
    exact ⟨s, (iccHomeoI_symm_mem_Ioo_iff _ s).1 (hs ▸ ht), by rw [hq, ← hs]; rfl⟩
  · rintro h ⟨t, ht, rfl⟩
    exact h _ ((iccHomeoI_symm_mem_Ioo_iff _ t).2 ht) rfl

/-- **Arcs on circles.** Boundary intervals in a union of circles are, up to their parametrisation,
the arcs of a family, and they leave the same free part. -/
theorem exists_ofCircleArcs (S : BoundaryIntervals (P × Circle) ι) :
    ∃ (A : CircleArcs P ι) (h : ι → I ≃ₜ I),
      (∀ i t, S.interval i t = (ofCircleArcs A).interval i (h i t)) ∧ S.free = A.free := by
  choose p a b hab h hb hS using fun i => exists_arc (S.isEmbedding i)
  let A : CircleArcs P ι :=
    { comp := p
      lo := a
      hi := b
      lo_lt_hi := hab
      hi_lt := hb
      disjoint := fun i j t u ht hu hp he => by
        refine S.eq_of_interval_eq i j ((h i).symm (iccHomeoI _ _ (hab i) ⟨t, ht⟩))
          ((h j).symm (iccHomeoI _ _ (hab j) ⟨u, hu⟩)) ?_
        simp only [hS, Homeomorph.apply_symm_apply, Homeomorph.symm_apply_apply, hp, he] }
  have hA : ∀ i t, S.interval i t = (ofCircleArcs A).interval i (h i t) := hS
  refine ⟨A, h, hA, ?_⟩
  rw [← free_ofCircleArcs, BoundaryIntervals.free, BoundaryIntervals.free]
  refine congrArg _ (iUnion_congr fun i => ?_)
  ext q
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨h i t, (apply_mem_Ioo_iff _ _).2 ht, (hA i t).symm⟩
  · rintro ⟨t, ht, rfl⟩
    refine ⟨(h i).symm t, (apply_mem_Ioo_iff _ _).2 ht, ?_⟩
    rw [hA, Homeomorph.apply_symm_apply]

end Published3.Links.BoundaryIntervals
