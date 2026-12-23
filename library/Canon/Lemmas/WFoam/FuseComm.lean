import Canon.Lemmas.WFoam.RelSpan.Fuse
import Canon.Lemmas.WFoam.WenParityOps

/-!
# The order in which edges are joined at several ends

Joining the edges at two ends in either order gives the same diagram on a skeleton, so the edges
may be joined at several different ends in any order.

## Main results

* `WFoamB.Diagram.same_fuse_comm`, `WFoamB.Diagram.same_foldr_fuse_of_perm`.
-/

namespace WFoamB

namespace Diagram

variable {σ : Type}

/-- The edge that stops at an end of an edge, when no two stop at one end. -/
theorem strandInto_of_mem_of_nodup {d : Diagram σ} (ht : d.stops.Nodup) {x : Strand}
    (hx : x ∈ d.strands) : d.strandInto x.2.2 = some x := by
  unfold strandInto
  cases h : d.strands.find? (fun s => decide (s.2.2 = x.2.2)) with
  | none => simpa using List.find?_eq_none.1 h x hx
  | some y =>
    exact congrArg some (List.inj_on_of_nodup_map ht (List.mem_of_find?_eq_some h) hx
      (of_decide_eq_true (List.find?_some h :)))

/-- An end at which no edge stops, or none starts, stays so when two edges are joined. -/
theorem not_mem_fuse {d : Diagram σ} (hs : d.starts.Nodup) (ht : d.stops.Nodup) {e : End}
    (ε : End) (h : e ∉ d.stops ∨ e ∉ d.starts) :
    e ∉ (fuse ε d).stops ∨ e ∉ (fuse ε d).starts := by
  by_cases h1 : ε ∈ d.stops
  · by_cases h2 : ε ∈ d.starts
    · exact h.imp (fun h h' => h ((mem_fuse hs ht h1 h2 e).2.1 h').1)
        fun h h' => h ((mem_fuse hs ht h1 h2 e).1.1 h').1
    · rwa [fuse_of_strandFrom_eq_none (Option.not_isSome_iff_eq_none.1
        fun h' => h2 (strandFrom_isSome_iff.1 h'))]
  · rwa [fuse_of_strandInto_eq_none (Option.not_isSome_iff_eq_none.1
      fun h' => h1 (strandInto_isSome_iff.1 h'))]

/-- Joining at an end at which no edge stops, or none starts, changes nothing. -/
theorem fuse_of_not_mem {d : Diagram σ} {e : End} (h : e ∉ d.stops ∨ e ∉ d.starts) :
    fuse e d = d :=
  h.elim
    (fun h => fuse_of_strandInto_eq_none (Option.not_isSome_iff_eq_none.1
      fun h' => h (strandInto_isSome_iff.1 h')))
    fun h => fuse_of_strandFrom_eq_none (Option.not_isSome_iff_eq_none.1
      fun h' => h (strandFrom_isSome_iff.1 h'))

/-- Joining two different edges, for any order of the list of edges. -/
theorem same_fuse_of_perm {d : Diagram σ} (hs : d.starts.Nodup) (ht : d.stops.Nodup) {ε : End}
    {x y : Strand} {R : List Strand} (hp : d.strands.Perm (x :: y :: R)) (hx : x.2.2 = ε)
    (hy : y.1 = ε) :
    Same (fuse ε d) (d.setStrands ((x.1, x.2.1 ++ y.2.1, y.2.2) :: R)) := by
  have hxy : x ≠ y := fun h => by
    have hn : d.strands.Nodup := List.Nodup.of_map _ hs
    rw [hp.nodup_iff, h] at hn
    exact (List.nodup_cons.1 hn).1 (List.mem_cons_self ..)
  have hxm : x ∈ d.strands := hp.symm.subset (List.mem_cons_self ..)
  have hym : y ∈ d.strands := hp.symm.subset (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have hi : d.strandInto ε = some x := hx ▸ strandInto_of_mem_of_nodup ht hxm
  have ho : d.strandFrom ε = some y := hy ▸ strandFrom_eq_some_of_mem hs hym
  rw [fuse_of_ne hi ho hxy]
  refine ⟨rfl, rfl, rfl, rfl, (List.Perm.cons _ ?_).symm, List.Perm.refl _⟩
  have h := (hp.erase x).erase y
  rwa [List.erase_cons_head, List.erase_cons_head] at h

/-- Joining an edge to itself, for any order of the list of edges. -/
theorem same_fuse_self {d : Diagram σ} (hs : d.starts.Nodup) (ht : d.stops.Nodup) {ε : End}
    {x : Strand} {R : List Strand} (hp : d.strands.Perm (x :: R)) (hx : x.2.2 = ε)
    (hy : x.1 = ε) :
    Same (fuse ε d) ((d.setStrands R).setLoops (x.2.1 :: d.loops)) := by
  have hxm : x ∈ d.strands := hp.symm.subset (List.mem_cons_self ..)
  rw [fuse_of_eq (hx ▸ strandInto_of_mem_of_nodup ht hxm)
    (hy ▸ strandFrom_eq_some_of_mem hs hxm)]
  refine ⟨rfl, rfl, rfl, rfl, ?_, List.Perm.refl _⟩
  have h := hp.erase x
  rw [List.erase_cons_head] at h
  exact h.symm

/-- Two joinings in a row, each computed up to the order of the edges. -/
theorem same_fuse_fuse {d d₁ d₂ : Diagram σ} (hs : d.starts.Nodup) (ht : d.stops.Nodup)
    {a b : End} (h₁ : Same (fuse b d) d₁)
    (h₂ : d₁.starts.Nodup → d₁.stops.Nodup → Same (fuse a d₁) d₂) :
    Same (fuse a (fuse b d)) d₂ :=
  have hn := nodup_fuse (ε := b) hs ht
  (h₁.fuse hn.1 hn.2 a).trans (h₂ ((h₁.2.2.2.2.1.map _).nodup_iff.2 hn.1)
    ((h₁.2.2.2.2.1.map _).nodup_iff.2 hn.2))

/-- The edges that stop and start at `ε` in front of the others. -/
theorem exists_perm_cons {L : List Strand} {x : Strand} (h : x ∈ L) :
    ∃ R, L.Perm (x :: R) :=
  ⟨L.erase x, List.perm_cons_erase h⟩

/-- **Joining the edges at two ends in either order** gives the same diagram on a skeleton. -/
theorem same_fuse_comm {d : Diagram σ} (hs : d.starts.Nodup) (ht : d.stops.Nodup) {a b : End}
    (hab : a ≠ b) : Same (fuse a (fuse b d)) (fuse b (fuse a d)) := by
  have hid : ∀ e e' : End, (e ∉ d.stops ∨ e ∉ d.starts) → fuse e (fuse e' d) = fuse e' d :=
    fun e e' h => fuse_of_not_mem (not_mem_fuse hs ht e' h)
  have hrefl : ∀ X : Diagram σ, Same X X := fun X =>
    ⟨rfl, rfl, rfl, rfl, List.Perm.refl _, List.Perm.refl _⟩
  by_cases ha : a ∈ d.stops ∧ a ∈ d.starts
  swap
  · rw [not_and_or] at ha
    rw [hid a b ha, fuse_of_not_mem ha]
    exact hrefl _
  by_cases hb : b ∈ d.stops ∧ b ∈ d.starts
  swap
  · rw [not_and_or] at hb
    rw [hid b a hb, fuse_of_not_mem hb]
    exact hrefl _
  obtain ⟨xa, hxa, rfl⟩ := List.mem_map.1 ha.1
  obtain ⟨ya, hya, eya⟩ := List.mem_map.1 ha.2
  obtain ⟨xb, hxb, rfl⟩ := List.mem_map.1 hb.1
  obtain ⟨yb, hyb, eyb⟩ := List.mem_map.1 hb.2
  have hL : d.strands.Nodup := List.Nodup.of_map _ hs
  have nx : xa ≠ xb := fun h => hab (h ▸ rfl)
  have ny : ya ≠ yb := fun h => hab (eya.symm.trans (h ▸ eyb))
  obtain ⟨R₀, p₀⟩ := exists_perm_cons hxa
  have mem₀ : ∀ {s}, s ∈ d.strands → s ≠ xa → s ∈ R₀ := fun hs' hne =>
    (List.mem_cons.1 (p₀.subset hs')).resolve_left hne
  obtain ⟨R₁, p₁⟩ := exists_perm_cons (mem₀ hxb nx.symm)
  have p : d.strands.Perm (xa :: xb :: R₁) := p₀.trans (p₁.cons xa)
  have mem₁ : ∀ {s}, s ∈ d.strands → s ≠ xa → s ≠ xb → s ∈ R₁ := fun hs' h h' =>
    (List.mem_cons.1 (p₁.subset (mem₀ hs' h))).resolve_left h'
  by_cases e₁ : ya = xa
  · subst e₁
    by_cases e₂ : yb = xb
    · subst e₂
      exact (same_fuse_fuse hs ht (same_fuse_self hs ht (p.trans (List.Perm.swap ..)) rfl eyb)
        fun s t => same_fuse_self s t (List.Perm.refl _) rfl eya).trans <| Same.symm <|
        (same_fuse_fuse hs ht (same_fuse_self hs ht p rfl eya)
          fun s t => same_fuse_self s t (List.Perm.refl _) rfl eyb).trans
          ⟨rfl, rfl, rfl, rfl, List.Perm.refl _, by simpa using List.Perm.swap ..⟩
    · obtain ⟨R, q⟩ := exists_perm_cons (mem₁ hyb ny.symm e₂)
      have p' := p.trans ((q.cons _).cons _)
      exact (same_fuse_fuse hs ht
          (same_fuse_of_perm hs ht (p'.trans ((List.Perm.swap ..).trans
            ((List.Perm.swap ..).cons _))) rfl eyb)
          fun s t => same_fuse_self s t (List.Perm.swap ..) rfl eya).trans <| Same.symm <|
        same_fuse_fuse hs ht (same_fuse_self hs ht p' rfl eya)
          fun s t => same_fuse_of_perm s t (List.Perm.refl _) rfl eyb
  · by_cases e₂ : yb = xb
    · subst e₂
      obtain ⟨R, q⟩ := exists_perm_cons (mem₁ hya e₁ ny)
      have p' := p.trans ((q.cons _).cons _)
      exact (same_fuse_fuse hs ht
          (same_fuse_self hs ht (p'.trans (List.Perm.swap ..)) rfl eyb)
          fun s t => same_fuse_of_perm s t (List.Perm.refl _) rfl eya).trans <| Same.symm <|
        same_fuse_fuse hs ht (same_fuse_of_perm hs ht (p'.trans ((List.Perm.swap ..).cons _))
            rfl eya)
          fun s t => same_fuse_self s t (List.Perm.swap ..) rfl eyb
    · by_cases e₃ : ya = xb
      · subst e₃
        by_cases e₄ : yb = xa
        · subst e₄
          refine (same_fuse_fuse hs ht
              (same_fuse_of_perm hs ht (p.trans (List.Perm.swap ..)) rfl eyb)
              fun s t => same_fuse_self s t (List.Perm.refl _) rfl eya).trans <| Same.symm <|
            (same_fuse_fuse hs ht (same_fuse_of_perm hs ht p rfl eya)
              fun s t => same_fuse_self s t (List.Perm.refl _) rfl eyb).trans
              ⟨rfl, rfl, rfl, rfl, List.Perm.refl _, ?_⟩
          simp [Cycle.coe_eq_coe.2 List.isRotated_append]
        · obtain ⟨R, q⟩ := exists_perm_cons (mem₁ hyb e₄ e₂)
          have p' := p.trans ((q.cons _).cons _)
          refine (same_fuse_fuse hs ht
              (same_fuse_of_perm hs ht (p'.trans ((List.Perm.swap ..).trans
                ((List.Perm.swap ..).cons _))) rfl eyb)
              fun s t => same_fuse_of_perm s t (List.Perm.swap ..) rfl eya).trans <| Same.symm <|
            (same_fuse_fuse hs ht (same_fuse_of_perm hs ht p' rfl eya)
              fun s t => same_fuse_of_perm s t (List.Perm.refl _) rfl eyb).trans
              ⟨rfl, rfl, rfl, rfl, ?_, List.Perm.refl _⟩
          simp
      · obtain ⟨R, q⟩ := exists_perm_cons (mem₁ hya e₁ e₃)
        by_cases e₄ : yb = xa
        · subst e₄
          have p' := p.trans ((q.cons _).cons _)
          refine (same_fuse_fuse hs ht
              (same_fuse_of_perm hs ht (p'.trans (List.Perm.swap ..)) rfl eyb)
              fun s t => same_fuse_of_perm s t (List.Perm.refl _) rfl eya).trans <| Same.symm <|
            (same_fuse_fuse hs ht
              (same_fuse_of_perm hs ht (p'.trans ((List.Perm.swap ..).cons _)) rfl eya)
              fun s t => same_fuse_of_perm s t (List.Perm.swap ..) rfl eyb).trans
              ⟨rfl, rfl, rfl, rfl, ?_, List.Perm.refl _⟩
          simp
        · obtain ⟨R', q'⟩ := exists_perm_cons ((List.mem_cons.1
            (q.subset (mem₁ hyb e₄ e₂))).resolve_left ny.symm)
          have p' : d.strands.Perm (xa :: xb :: ya :: yb :: R') :=
            p.trans (((q.trans (q'.cons _)).cons _).cons _)
          refine (same_fuse_fuse hs ht
              (same_fuse_of_perm hs ht (p'.trans ?_) rfl eyb (R := xa :: ya :: R'))
              fun s t => same_fuse_of_perm s t ?_ rfl eya (R := (_, _, _) :: R')).trans <|
            Same.symm <| (same_fuse_fuse hs ht
              (same_fuse_of_perm hs ht (p'.trans ?_) rfl eya (R := xb :: yb :: R'))
              fun s t => same_fuse_of_perm s t ?_ rfl eyb (R := (_, _, _) :: R')).trans
              ⟨rfl, rfl, rfl, rfl, List.Perm.swap .., List.Perm.refl _⟩
          all_goals simp [List.perm_iff_count, List.count_cons]
          all_goals intros; omega

/-- **Joining the edges at several different ends in any order** gives the same diagram on a
skeleton. -/
theorem same_foldr_fuse_of_perm {d : Diagram σ} (hs : d.starts.Nodup) (ht : d.stops.Nodup)
    {εs εs' : List End} (hn : εs.Nodup) (h : εs.Perm εs') :
    Same (εs.foldr fuse d) (εs'.foldr fuse d) := by
  induction h with
  | nil => exact ⟨rfl, rfl, rfl, rfl, List.Perm.refl _, List.Perm.refl _⟩
  | cons x _ ih =>
    exact (ih (List.nodup_cons.1 hn).2).fuse (nodup_foldr_fuse _ hs ht).1
      (nodup_foldr_fuse _ hs ht).2 x
  | swap x y l =>
    have hn' := nodup_foldr_fuse l hs ht
    exact same_fuse_comm hn'.1 hn'.2 fun e => (List.nodup_cons.1 hn).1 (e ▸ List.mem_cons_self ..)
  | trans h₁ _ ih₁ ih₂ => exact (ih₁ hn).trans (ih₂ (h₁.nodup_iff.1 hn))

end Diagram

end WFoamB
