import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.Graphs.LabelledRegions
import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.Graphs.RegionDisc

/-!
# The disc of a Scharlemann cycle

In a drawn labelled graph a face all whose corners lie between the same two labels, at vertices of
one sign joined in a cycle by edges from the one label to the next, is the inside of a closed disc
bounded by those edges and corners. The disc is read along the increasing or the decreasing
vertices of the cycle, by the sign.

## Main results

* `Canon.PropertyR.SphereGraph.exists_disc_of_cycle`
-/

noncomputable section

open Set Metric Function

namespace Canon.PropertyR.SphereGraph

variable {V : Type} {m : ℕ} {Γ : LabelledGraph V m} (G : SphereGraph V (GraphDart V m))

/-- The walk of the face of a Scharlemann cycle. -/
theorem exists_walk_of_cycle (hflip : ∀ d, G.flip d = Γ.edge d)
    (hrot : ∀ d, Γ.before (G.rotation d) = Γ.after d) (hm : 1 < m) {p : ℕ} [NeZero p]
    {v : ZMod p → V} {i : ZMod m} (hv : Injective v)
    (hsign : ∀ k, Γ.sign (v k) = Γ.sign (v 0)) (hedge : ∀ k, Γ.edge (v k, i + 1) = (v (k + 1), i))
    (hface : ∀ c, G.cornerRegion Γ c = G.cornerRegion Γ (v 0, i) ↔ ∃ k, c = (v k, i)) :
    ∃ (d : ZMod p → GraphDart V m) (π : Equiv.Perm (ZMod p)), Injective d ∧
      (∀ j k, G.flip (d j) ≠ d k) ∧ (∀ k, G.sideStep (d k) = d (k + 1)) ∧
      (∀ e, G.sector e = G.sector (d 0) → e ∈ range d) ∧
      (∀ k, d k = (v (π k), i + 1) ∨ G.flip (d k) = (v (π k), i + 1)) ∧
      range d = range fun k => Γ.after.symm (v k, i) := by
  have : Fact (1 < m) := ⟨hm⟩
  have hi : i + 1 ≠ i := fun h => one_ne_zero (α := ZMod m) (add_eq_left.1 h)
  have hall : ∀ e k, G.sector e = G.sector (Γ.after.symm (v k, i)) →
      e ∈ range fun k => Γ.after.symm (v k, i) := fun e k he => by
    obtain ⟨l, hl⟩ := (hface (Γ.after e)).1 ((Subtype.ext
      ((G.cornerRegion_after e).trans he) : G.cornerRegion Γ (Γ.after e) =
        G.cornerRegion Γ (v k, i)).trans ((hface _).2 ⟨k, rfl⟩))
    exact ⟨l, by simp [← hl]⟩
  have hstep : ∀ e, Γ.after (G.sideStep e) = Γ.before (Γ.edge e) := fun e => by
    rw [sideStep_apply, ← hrot, G.rotation.apply_symm_apply, hflip]
  cases hs : Γ.sign (v 0) with
  | false =>
    have hd : ∀ k, Γ.after.symm (v k, i) = (v k, i + 1) := fun k => by
      simp [LabelledGraph.after, hsign k, hs]
    refine ⟨fun k => Γ.after.symm (v k, i), Equiv.refl _,
      fun a b h => hv (congrArg Prod.fst (Γ.after.symm.injective h)), fun j k h => ?_, fun k => ?_,
      fun e he => hall e 0 he, fun k => Or.inl (hd k), rfl⟩
    · simp only [hflip, hd, hedge] at h
      exact hi (congrArg Prod.snd h).symm
    · apply Γ.after.injective
      simp only [hstep, Equiv.apply_symm_apply]
      rw [hd, hedge]
      simp [LabelledGraph.before, hsign (k + 1), hs]
  | true =>
    have hd : ∀ k, Γ.after.symm (v k, i) = (v k, i) := fun k => by
      simp [LabelledGraph.after, hsign k, hs]
    have hback : ∀ k, Γ.edge (v (-k), i) = (v (-(k + 1)), i + 1) := fun k => by
      rw [show -k = -(k + 1) + 1 by ring, ← hedge, Γ.edge_edge]
    refine ⟨fun k => Γ.after.symm (v (-k), i), (Equiv.addRight 1).trans (Equiv.neg _),
      fun a b h => neg_injective (hv (congrArg Prod.fst (Γ.after.symm.injective h))),
      fun j k h => ?_, fun k => ?_, fun e he => ?_,
      fun k => Or.inr (by simp only [hflip, hd, hback]; rfl),
      (Equiv.neg (ZMod p)).surjective.range_comp fun k => Γ.after.symm (v k, i)⟩
    · simp only [hflip, hd, hback] at h
      exact hi (congrArg Prod.snd h)
    · apply Γ.after.injective
      simp only [hstep, Equiv.apply_symm_apply]
      rw [hd, hback]
      simp [LabelledGraph.before, hsign, hs]
    · obtain ⟨l, hl⟩ := hall e 0 (by simpa using he)
      exact ⟨-l, by simpa using hl⟩

/-- **The disc of a Scharlemann cycle**, with the edges as intervals of angles on its rim. -/
theorem exists_disc_of_cycle [Finite V] [NeZero m] (hbase : ∀ d, G.base d = d.1)
    (hflip : ∀ d, G.flip d = Γ.edge d) (hrot : ∀ d, Γ.before (G.rotation d) = Γ.after d)
    (hm : 1 < m) {p : ℕ} [NeZero p] {v : ZMod p → V} {i : ZMod m} (hv : Injective v)
    (hsign : ∀ k, Γ.sign (v k) = Γ.sign (v 0)) (hedge : ∀ k, Γ.edge (v k, i + 1) = (v (k + 1), i))
    (hface : ∀ c, G.cornerRegion Γ c = G.cornerRegion Γ (v 0, i) ↔ ∃ k, c = (v k, i)) :
    ∃ g : ℂ → Sphere2, ContinuousOn g (closedBall 0 1) ∧ InjOn g (closedBall 0 1) ∧
      g '' ball 0 1 = (G.cornerRegion Γ (v 0, i) : Set Sphere2) ∧
      g '' sphere 0 1 = ⋃ k, G.arc (v k, i + 1) '' Icc 0 1 ∪ G.corner (Γ.after.symm (v k, i)) ∧
      ∀ k, ∃ α β : ℝ, g (Circle.exp α : ℂ) = G.arc (v k, i + 1) 0 ∧
        g (Circle.exp β : ℂ) = G.arc (v k, i + 1) 1 ∧
        ∀ t ∈ uIcc α β, g (Circle.exp t : ℂ) ∈ G.arc (v k, i + 1) '' Icc 0 1 := by
  obtain ⟨d, π, hd, hne, hstep, hall, harc, hrange⟩ :=
    G.exists_walk_of_cycle hflip hrot hm hv hsign hedge hface
  obtain ⟨g, hgc, hgi, hball, hsphere, hang⟩ :=
    G.exists_regionDisc (fun v => ⟨(v, 0), hbase _⟩) hd hne hstep hall
  have himg : ∀ k, G.arc (d k) '' Icc 0 1 = G.arc (v (π k), i + 1) '' Icc 0 1 := fun k => by
    rcases harc k with h | h
    · rw [h]
    · rw [← G.image_arc_flip (d k), h]
  refine ⟨g, hgc, hgi, ?_, ?_, fun k => ?_⟩
  · obtain ⟨l, hl⟩ : d 0 ∈ range fun k => Γ.after.symm (v k, i) := hrange ▸ mem_range_self _
    have := congrArg Subtype.val ((hface (v l, i)).2 ⟨l, rfl⟩)
    rw [hball, ← hl]
    exact this
  · rw [hsphere, walkCurve]
    simp only [iUnion_union_distrib, himg]
    congr 1
    · exact π.surjective.iUnion_comp fun k => G.arc (v k, i + 1) '' Icc 0 1
    · simp only [← sUnion_range]
      congr 1
      change range (G.corner ∘ d) = range (G.corner ∘ fun k => Γ.after.symm (v k, i))
      rw [range_comp, range_comp, hrange]
  · obtain ⟨l, rfl⟩ := π.surjective k
    obtain ⟨α, β, hα, hβ, hI⟩ := hang l
    rcases harc l with h | h
    · exact ⟨α, β, h ▸ hα, h ▸ hβ, h ▸ hI⟩
    · refine ⟨β, α, ?_, ?_, fun t ht => himg l ▸ hI t (uIcc_comm α β ▸ ht)⟩
      · rw [hβ, ← h, G.arc_flip, sub_zero]
      · rw [hα, ← h, G.arc_flip, sub_self]

end Canon.PropertyR.SphereGraph

end
