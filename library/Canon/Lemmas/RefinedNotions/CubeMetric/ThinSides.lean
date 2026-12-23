/-
Finite convex sets of vertices of a halfspace system.
-/
import Canon.Lemmas.CubeComplex.Filling.Convex

/-!
# Thin sides of convex sets

A finite convex set of vertices of a halfspace system is a vertex, or it has a side all of whose
vertices are next to the other side.  So it can be taken apart into smaller convex sets.

## Main results

* `RefinedNotions.CubeMetric.exists_thin_side`
* `RefinedNotions.CubeMetric.finite_hull`: the convex hull of a finite set is finite.
-/

open Set CubeComplex HalfspaceSystem

namespace RefinedNotions.CubeMetric

variable {V P : Type*} {S : HalfspaceSystem V P} {T : Set V}

/-- A step from a vertex of a convex set towards another of its vertices stays in the set. -/
theorem mem_of_step (hT : S.IsConvex T) {v w t : V} {p : P} (hv : v ∈ T) (ht : t ∈ T)
    (h : S.Step v p w) (hp : S.side p v ≠ S.side p t) : w ∈ T :=
  hT v hv t ht w fun _ hq => (h.side_eq fun e => hp (e ▸ hq)).symm

/-- **Thin sides.**  A finite convex set with two vertices has a side all of whose vertices are next
to the other side. -/
theorem exists_thin_side (hT : S.IsConvex T) (hfin : T.Finite) (hne : T.Nontrivial) :
    ∃ w b, (∃ v ∈ T, S.side w v ≠ b) ∧ (∃ v ∈ T, S.side w v = b) ∧
      ∀ v ∈ T, S.side w v = b → ∃ u, S.Step v w u := by
  obtain ⟨v₀, hv₀, u₀, hu₀, hvu⟩ := hne
  obtain ⟨p₀, hp₀⟩ : ∃ p, S.side p v₀ ≠ S.side p u₀ := by
    by_contra! h
    exact hvu (S.ext_side v₀ u₀ h)
  obtain ⟨⟨w, b⟩, ⟨⟨u, hu, hub⟩, hin⟩, hmin⟩ := exists_minimalFor_of_wellFoundedLT
    (fun i : P × Bool => (∃ v ∈ T, S.side i.1 v ≠ i.2) ∧ ∃ v ∈ T, S.side i.1 v = i.2)
    (fun i => {v ∈ T | S.side i.1 v = i.2}.ncard)
    ⟨(p₀, S.side p₀ v₀), ⟨u₀, hu₀, hp₀.symm⟩, v₀, hv₀, rfl⟩
  refine ⟨w, b, ⟨u, hu, hub⟩, hin, fun v hv hvb => by_contra fun hno => ?_⟩
  -- the last vertex on the way to the other side that is not next to it
  obtain ⟨f, f', p, hf, hfb, hf', hs, hno', x, hx⟩ : ∃ f f' p, f ∈ T ∧ S.side w f = b ∧ f' ∈ T ∧
      S.Step f p f' ∧ (¬∃ x, S.Step f w x) ∧ ∃ x, S.Step f' w x := by
    obtain ⟨l, hl, hnd⟩ := S.exists_geodesic v u
    clear hmin
    induction hl with
    | nil v => exact (hub hvb).elim
    | @cons v v' u q l hs hl ih =>
      have hv' : v' ∈ T := mem_of_step hT hv hu hs
        ((IsPath.cons hs hl).side_ne_of_mem hnd List.mem_cons_self)
      by_cases hx : ∃ x, S.Step v' w x
      · exact ⟨v, v', q, hv, hvb, hv', hs, hno, hx⟩
      · have hqw : w ≠ q := fun e => hno ⟨v', e ▸ hs⟩
        exact ih hu hub hv' ((hs.side_eq hqw).symm.trans hvb) hx (List.nodup_cons.1 hnd).2
  have hcr : ¬S.Crosses p w := fun h =>
    hno' ((exists_step_square hs hx h).imp fun _ h => h.1)
  have hpw : w ≠ p := fun e => hno' ⟨f', e ▸ hs⟩
  have hsub : {x ∈ T | S.side p x = S.side p f} ⊂ {x ∈ T | S.side w x = b} := by
    refine ⟨fun y hy => ⟨hy.1, by_contra fun hyb => hcr ?_⟩, fun h => ?_⟩
    · exact crosses_of_quadrants hs.side_ne (hs.side_eq hpw) (c := y) hy.2.symm
        (by rw [hfb]; exact Ne.symm hyb) (hx.side_eq hpw.symm) hx.side_ne
    · exact hs.side_ne (h ⟨hf', (hs.side_eq hpw).symm.trans hfb⟩).2.symm
  have hlt := Set.ncard_lt_ncard hsub (hfin.subset fun y hy => hy.1)
  exact (hmin (j := (p, S.side p f)) ⟨⟨f', hf', hs.side_ne.symm⟩, f, hf, rfl⟩ hlt.le).not_gt hlt

/-- **The convex hull** of a finite set is finite. -/
theorem finite_hull (hT : T.Finite) : (S.hull T).Finite := by
  set W : Set P := {p | ∃ t ∈ T, ∃ t' ∈ T, S.side p t ≠ S.side p t'}
  have hW : W.Finite := (hT.biUnion fun t _ => hT.biUnion fun t' _ =>
    S.finite_separating t t').subset fun p ⟨t, ht, t', ht', h⟩ =>
      mem_iUnion₂.2 ⟨t, ht, mem_iUnion₂.2 ⟨t', ht', h⟩⟩
  have := hW.to_subtype
  refine Set.Finite.of_injOn (f := fun v (p : W) => S.side p v) (mapsTo_univ _ _)
    (fun v hv u hu h => S.ext_side v u fun p => ?_) finite_univ
  by_cases hp : p ∈ W
  · exact congrFun h ⟨p, hp⟩
  by_cases hb : ∃ t ∈ T, S.side p t = true
  · obtain ⟨t, ht, hb⟩ := hb
    have key : ∀ s ∈ T, S.side p s = true := fun s hs => by_contra fun h =>
      hp ⟨s, hs, t, ht, fun e => h (e.trans hb)⟩
    rw [hv p _ key, hu p _ key]
  · have key : ∀ s ∈ T, S.side p s = false := fun s hs =>
      Bool.eq_false_of_not_eq_true fun e => hb ⟨s, hs, e⟩
    rw [hv p _ key, hu p _ key]

end RefinedNotions.CubeMetric
