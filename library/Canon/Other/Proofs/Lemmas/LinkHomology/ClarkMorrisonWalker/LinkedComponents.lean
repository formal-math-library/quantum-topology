import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.FilledRenaming
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.StackLaws

/-!
# The components of a disoriented surface

Regions that share a seam belong to one component of the surface underneath. Its components are
recorded by the circles and marks of both ends that they contain, with the sums of the degrees and
dots of their regions, so that the degree of a component is four times its Euler characteristic.
Gluing surfaces glues components along the middle circles and marks.

## Main definitions

* `Canon.ClarkMorrisonWalker.DisorientedSurface.linked`: the regions glued along seams;
* `Canon.ClarkMorrisonWalker.DisorientedSurface.components`: read on circles and marks.

## Main results

* `Canon.ClarkMorrisonWalker.DisorientedSurface.components_stack`: components glue.
-/

namespace Canon.BarNatan

open ComponentData

variable {A A' : Type*} [DecidableEq A] [DecidableEq A'] [Fintype A']

/-- Forgetting atoms commutes with gluing if any forgotten atom is on one piece only, or on the
same pieces as an atom that is kept. -/
theorem amalgamate_map_comap_of_paired (f : A' → A) {Z : Multiset (ComponentData A)}
    (h : ∀ a, a ∉ Set.range f → Z.countP (fun p => a ∈ p.boundary) ≤ 1 ∨
      ∃ a' ∈ Set.range f, ∀ p ∈ Z, a ∈ p.boundary ↔ a' ∈ p.boundary) :
    amalgamate (Z.map (comap f)) = (amalgamate Z).map (comap f) := by
  induction Z using Multiset.induction with
  | empty => rfl
  | cons p Z ih =>
    have ih' := ih fun a ha => (h a ha).imp
      (fun hc => (Multiset.countP_le_of_le _ (Multiset.le_cons_self _ _)).trans hc)
      fun ⟨a', ha', hp⟩ => ⟨a', ha', fun q hq => hp q (Multiset.mem_cons_of_mem hq)⟩
    have hp : ∀ q ∈ amalgamate Z, Meets (p.comap f) (q.comap f) ↔ Meets p q := by
      intro q hq
      simp only [meets_iff, mem_comap_boundary]
      refine ⟨fun ⟨a, ha, hb⟩ => ⟨f a, ha, hb⟩, fun ⟨a, ha, hb⟩ => ?_⟩
      by_cases hr : a ∈ Set.range f
      · obtain ⟨c, rfl⟩ := hr
        exact ⟨c, ha, hb⟩
      obtain ⟨r, hr', har⟩ := exists_mem_amalgamate_iff.1 ⟨q, hq, hb⟩
      rcases h a hr with hc | ⟨_, ⟨c, rfl⟩, hpair⟩
      · rw [Multiset.countP_cons, if_pos ha] at hc
        have := Multiset.countP_pos_of_mem (p := fun r => a ∈ r.boundary) hr' har
        omega
      · exact ⟨c, (hpair p (Multiset.mem_cons_self _ _)).1 ha,
          mem_boundary_of_share hq hr' har ((hpair r (Multiset.mem_cons_of_mem hr')).1 har) hb⟩
    simp only [amalgamate] at ih' hp
    simp only [amalgamate, Multiset.map_cons, Multiset.foldr_cons, ih', insertComponent, comap_add,
      comap_sum, Multiset.filter_map, Function.comp_def]
    rw [Multiset.filter_congr hp, Multiset.filter_congr fun q hq => not_congr (hp q hq)]

omit [Fintype A'] in
/-- Pieces may be enlarged within their glued components. -/
theorem amalgamate_map_eq_of_glued {X : Multiset (ComponentData A)}
    (e : ComponentData A → ComponentData A)
    (hd : ∀ p ∈ X, (e p).degree = p.degree ∧ (e p).dots = p.dots)
    (hsub : ∀ p ∈ X, p.boundary ⊆ (e p).boundary)
    (hglue : ∀ p ∈ X, ∀ a ∈ (e p).boundary, ∃ b ∈ p.boundary, GluedTogether X b a) :
    amalgamate (X.map e) = amalgamate X := by
  classical
  let z : ComponentData A → ComponentData A := fun p => ⟨(e p).boundary, 0, 0⟩
  let Zs : Multiset (ComponentData A) → Multiset (ComponentData A) := fun W =>
    (W.filter fun p => p.boundary.Nonempty).map z
  have merge : ∀ (W : Multiset (ComponentData A)), (∀ p ∈ W, p ∈ X) →
      ∀ Y, amalgamate (W.map e + Y) = amalgamate (Zs W + (W + Y)) := by
    intro W
    induction W using Multiset.induction with
    | empty => intro _ Y; simp [Zs]
    | cons p W ih =>
      intro hW Y
      have hp := hW p (Multiset.mem_cons_self _ _)
      have hW' : ∀ q ∈ W, q ∈ X := fun q hq => hW q (Multiset.mem_cons_of_mem hq)
      rw [Multiset.map_cons, Multiset.cons_add, ← Multiset.add_cons, ih hW']
      by_cases hne : p.boundary.Nonempty
      · obtain ⟨a, ha⟩ := hne
        have hm : Meets p (z p) := meets_iff.2 ⟨a, ha, hsub p hp ha⟩
        have he : p + z p = e p := ComponentData.ext (Finset.union_eq_right.2 (hsub p hp))
          (by simp [z, (hd p hp).1]) (by simp [z, (hd p hp).2])
        simp only [Zs,
          Multiset.filter_cons_of_pos (p := fun q : ComponentData A => q.boundary.Nonempty) _
            ⟨a, ha⟩,
          Multiset.map_cons, Multiset.cons_add, Multiset.add_cons]
        rw [amalgamate_cons_cons_of_meets hm, he]
      · have he : e p = p := by
          refine ComponentData.ext ?_ (hd p hp).1 (hd p hp).2
          refine (Finset.eq_empty_of_forall_notMem fun a ha => ?_).trans
            (Finset.not_nonempty_iff_eq_empty.1 hne).symm
          obtain ⟨b, hb, -⟩ := hglue p hp a ha
          exact hne ⟨b, hb⟩
        simp only [Zs,
          Multiset.filter_cons_of_neg (p := fun q : ComponentData A => q.boundary.Nonempty) _ hne,
          he, Multiset.cons_add, Multiset.add_cons]
  rw [← add_zero (X.map e), merge X (fun _ h => h) 0, add_zero]
  refine amalgamate_add_of_forall_subset fun q hq => ?_
  obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.1 hq
  obtain ⟨hp, a, ha⟩ := Multiset.mem_filter.1 hp
  obtain ⟨Q, hQ, hsubQ⟩ := exists_subset_of_mem hp ⟨a, ha⟩
  refine ⟨rfl, rfl, ⟨a, hsub p hp ha⟩, Q, hQ, fun c hc => ?_⟩
  obtain ⟨b, hb, hbc⟩ := hglue p hp c hc
  exact (hbc Q hQ).1 (hsubQ hb)

end Canon.BarNatan

namespace Canon.ClarkMorrisonWalker

open BarNatan Sum ComponentData

variable {S T U : DisorientedSmoothing}

/-- The circles and marks of a diagram. -/
abbrev SmoothingLabel (S : DisorientedSmoothing) : Type :=
  S.Circle ⊕ S.Mark

/-- The circles and marks of both ends. -/
abbrev EndLabel (S T : DisorientedSmoothing) : Type :=
  SmoothingLabel S ⊕ SmoothingLabel T

namespace DisorientedSurface

/-- The atom of a circle, or the fringed side of the seam at a mark. -/
def labelAtom (Y : DisorientedSurface S T) : EndLabel S T → SurfaceAtom S T Y.Seam :=
  Sum.elim (Sum.elim inl fun m => inr (inr (Y.seamOf (inl m), true)))
    (Sum.elim (inr ∘ inl) fun m => inr (inr (Y.seamOf (inr m), true)))

/-- One piece without degree on the two sides of each seam. -/
def seamLinks (Y : DisorientedSurface S T) :
    Multiset (ComponentData (SurfaceAtom S T Y.Seam)) :=
  (Finset.univ : Finset Y.Seam).val.map fun z =>
    ⟨{inr (inr (z, true)), inr (inr (z, false))}, 0, 0⟩

/-- The regions glued along seams. -/
def linked (Y : DisorientedSurface S T) : Multiset (ComponentData (SurfaceAtom S T Y.Seam)) :=
  amalgamate (Y.regions + Y.seamLinks)

/-- The components of a surface, on the circles and marks of its ends. -/
def components (Y : DisorientedSurface S T) : Multiset (ComponentData (EndLabel S T)) :=
  Y.linked.map (comap Y.labelAtom)

theorem mem_linked_seam (Y : DisorientedSurface S T) {Q : ComponentData (SurfaceAtom S T Y.Seam)}
    (hQ : Q ∈ Y.linked) (z : Y.Seam) (b b' : Bool) (h : inr (inr (z, b)) ∈ Q.boundary) :
    inr (inr (z, b')) ∈ Q.boundary :=
  mem_boundary_of_share hQ (p := ⟨{inr (inr (z, true)), inr (inr (z, false))}, 0, 0⟩)
    (Multiset.mem_add.2 (.inr (Multiset.mem_map_of_mem _ (Finset.mem_univ z))))
    (a := inr (inr (z, b))) (by cases b <;> simp) (by cases b' <;> simp) h

theorem countP_linked (Y : DisorientedSurface S T) (a : SurfaceAtom S T Y.Seam) :
    Y.linked.countP (fun p => a ∈ p.boundary) = 1 := by
  refine countP_amalgamate ?_
  obtain ⟨p, hp, ha⟩ := Multiset.countP_pos.1 (lt_of_lt_of_eq Nat.one_pos (Y.countP_eq_one a).symm)
  exact ⟨p, Multiset.mem_add.2 (.inl hp), ha⟩

section stack

variable (f : DisorientedSurface S T) (g : DisorientedSurface T U)

/-- The labels of three levels. -/
abbrev StackLabel (S T U : DisorientedSmoothing) : Type :=
  SmoothingLabel S ⊕ (SmoothingLabel T ⊕ SmoothingLabel U)

/-- The labels of the lower surface among three levels. -/
def lowerLabel : EndLabel S T → StackLabel S T U :=
  Sum.map id inl

/-- The labels of the upper surface among three levels. -/
def upperLabel : EndLabel T U → StackLabel S T U :=
  inr

/-- The labels of the ends among three levels. -/
def outerLabel : EndLabel S U → StackLabel S T U :=
  Sum.map id inr

/-- The atom of the stack at a label of three levels. -/
def stackLabelAtom : StackLabel S T U → f.StackAtom g :=
  Sum.elim (fun l => lowerAtom f g (f.labelAtom (inl l)))
    (Sum.elim (fun l => lowerAtom f g (f.labelAtom (inr l)))
      fun l => upperAtom f g (g.labelAtom (inr l)))

theorem stackLabelAtom_lowerLabel (l : EndLabel S T) :
    stackLabelAtom f g (lowerLabel l) = lowerAtom f g (f.labelAtom l) := by
  rcases l with l | l <;> rfl

theorem stackLabelAtom_upperLabel (l : EndLabel T U) :
    stackLabelAtom f g (upperLabel l) = upperAtom f g (g.labelAtom l) := by
  rcases l with (c | m) | l
  · rfl
  · exact congrArg (fun z => inr (inr (inr (z, true)))) (Quot.sound ⟨m, rfl, rfl⟩)
  · rfl

theorem linked_stack_aux :
    (f.stack g).components = (amalgamate (f.linked.map (ComponentData.map (lowerAtom f g)) +
      g.linked.map (ComponentData.map (upperAtom f g)))).map
        (comap (stackLabelAtom f g ∘ outerLabel)) := by
  classical
  let L : Multiset (ComponentData (f.StackAtom g)) :=
    (Finset.univ : Finset (f.StackedSeam g)).val.map fun z =>
      ⟨{inr (inr (inr (z, true))), inr (inr (inr (z, false)))}, 0, 0⟩
  have hL : L.map (comap (outerAtom f g)) = (f.stack g).seamLinks := by
    show _ = Multiset.map _ _
    rw [Multiset.map_map]
    have key : ∀ z : f.StackedSeam g,
        (⟨{inr (inr (inr (z, true))), inr (inr (inr (z, false)))}, 0, 0⟩ :
          ComponentData (f.StackAtom g)).comap (outerAtom f g) =
        (⟨{inr (inr (z, true)), inr (inr (z, false))}, 0, 0⟩ :
          ComponentData (SurfaceAtom S U (f.StackedSeam g))) := fun z => by
      refine ComponentData.ext (Finset.ext fun a => ?_) rfl rfl
      rcases a with a | a | ⟨w, b⟩ <;> simp [outerAtom]
    exact Multiset.map_congr rfl fun z _ => key z
  have hX : ∀ p ∈ L, ∀ a ∈ p.boundary, a ∈ Set.range (outerAtom f g) := by
    intro p hp a ha
    obtain ⟨z, -, rfl⟩ := Multiset.mem_map.1 hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl <;> exact ⟨inr (inr (z, _)), rfl⟩
  have h1 : (f.stack g).linked =
      (amalgamate (stackPieces f g + L)).map (comap (outerAtom f g)) := by
    refine Eq.trans ?_ (amalgamate_map_comap_add (outerAtom f g) _ hX)
    exact congrArg amalgamate (congrArg₂ (· + ·) rfl hL.symm)
  have h2 : amalgamate (f.linked.map (ComponentData.map (lowerAtom f g)) +
      g.linked.map (ComponentData.map (upperAtom f g))) = amalgamate (stackPieces f g + L) := by
    rw [linked, linked, amalgamate_map_amalgamate_add, add_comm, amalgamate_map_amalgamate_add,
      Multiset.map_add, Multiset.map_add,
      show (g.regions.map (ComponentData.map (upperAtom f g)) +
          g.seamLinks.map (ComponentData.map (upperAtom f g))) +
        (f.regions.map (ComponentData.map (lowerAtom f g)) +
          f.seamLinks.map (ComponentData.map (lowerAtom f g))) =
        (f.seamLinks.map (ComponentData.map (lowerAtom f g)) +
          g.seamLinks.map (ComponentData.map (upperAtom f g))) + stackPieces f g from by
        rw [stackPieces]; abel]
    set M := f.seamLinks.map (ComponentData.map (lowerAtom f g)) +
      g.seamLinks.map (ComponentData.map (upperAtom f g))
    -- the two families of links have the same members, repetitions aside
    have hM : ∀ p, p ∈ M ↔ p ∈ L := by
      intro p
      simp only [M, L, seamLinks, Multiset.mem_add, Multiset.mem_map, Multiset.map_map,
        Finset.mem_val, Finset.mem_univ, true_and, Function.comp_apply]
      constructor
      · rintro (⟨z, rfl⟩ | ⟨z, rfl⟩)
        · exact ⟨Quot.mk _ (inl z), ComponentData.ext (by simp [lowerAtom]) rfl rfl⟩
        · exact ⟨Quot.mk _ (inr z), ComponentData.ext (by simp [upperAtom]) rfl rfl⟩
      · rintro ⟨z, rfl⟩
        induction z using Quot.ind with | mk z => ?_
        rcases z with z | z
        · exact .inl ⟨z, ComponentData.ext (by simp [lowerAtom]) rfl rfl⟩
        · exact .inr ⟨z, ComponentData.ext (by simp [upperAtom]) rfl rfl⟩
    have absorb : ∀ P P' : Multiset (ComponentData (f.StackAtom g)), (∀ p, p ∈ P → p ∈ L) →
        (∀ p, p ∈ L → p ∈ P') →
        amalgamate (P + (P' + stackPieces f g)) = amalgamate (P' + stackPieces f g) := by
      intro P P' hP hP'
      refine amalgamate_add_of_forall_subset fun q hq => ?_
      have hL' := hP q hq
      obtain ⟨z, -, rfl⟩ := Multiset.mem_map.1 hL'
      refine ⟨rfl, rfl, Finset.insert_nonempty _ _, ?_⟩
      exact exists_subset_of_mem (Multiset.mem_add.2 (.inl (hP' _ hL')))
        (Finset.insert_nonempty _ _)
    rw [add_comm (stackPieces f g) L, ← absorb L M (fun _ h => h) fun p h => (hM p).2 h,
      ← absorb M L (fun p h => (hM p).1 h) fun _ h => h, add_left_comm]
  rw [components, h1, h2]
  refine (Multiset.map_map _ _ _).trans (Multiset.map_congr rfl fun p _ => ?_)
  refine (comap_comap (outerAtom f g) (f.stack g).labelAtom p).trans ?_
  congr 1
  funext l
  rcases l with (c | m) | (c | m) <;> rfl

/-- The components of a stack are glued along the circles and marks in the middle. -/
theorem components_stack :
    (f.stack g).components = (amalgamate (f.components.map (ComponentData.map lowerLabel) +
      g.components.map (ComponentData.map upperLabel))).map (comap outerLabel) := by
  classical
  set P := f.linked.map (ComponentData.map (lowerAtom f g)) +
    g.linked.map (ComponentData.map (upperAtom f g)) with hP
  have hside : ∀ p ∈ P, ∀ z b b', inr (inr (inr (z, b))) ∈ p.boundary →
      inr (inr (inr (z, b'))) ∈ p.boundary := by
    intro p hp z b b' h
    rcases Multiset.mem_add.1 hp with hp | hp <;> obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.1 hp <;>
      obtain ⟨a, ha, he⟩ := Finset.mem_image.1 h <;>
      rcases a with a | a | ⟨w, c⟩ <;> simp [lowerAtom, upperAtom] at he <;>
      obtain ⟨rfl, rfl⟩ := he
    · exact Finset.mem_image.2 ⟨_, f.mem_linked_seam hq w c b' ha, rfl⟩
    · exact Finset.mem_image.2 ⟨_, g.mem_linked_seam hq w c b' ha, rfl⟩
  have hforget : ∀ a, a ∉ Set.range (stackLabelAtom f g) →
      P.countP (fun p => a ∈ p.boundary) ≤ 1 ∨
        ∃ a' ∈ Set.range (stackLabelAtom f g), ∀ p ∈ P, a ∈ p.boundary ↔ a' ∈ p.boundary := by
    rintro (c | c | c | ⟨z, b⟩) ha
    · exact absurd ⟨inl (inl c), rfl⟩ ha
    · exact absurd ⟨inr (inl (inl c)), rfl⟩ ha
    · exact absurd ⟨inr (inr (inl c)), rfl⟩ ha
    by_cases hz : (inr (inr (inr (z, true))) : f.StackAtom g) ∈ Set.range (stackLabelAtom f g)
    · exact .inr ⟨_, hz, fun p hp => ⟨hside p hp z b true, hside p hp z true b⟩⟩
    left
    induction z using Quot.ind with | mk o => ?_
    have ho : o ∉ Set.range (oldSeam f g) := by
      rintro ⟨x, rfl⟩
      rcases x with (m | m) | (m | m)
      · exact hz ⟨inl (inr m), rfl⟩
      · exact hz ⟨inr (inl (inr m)), rfl⟩
      · exact hz ⟨inr (inl (inr m)), congrArg (fun z => inr (inr (inr (z, true))))
          (Quot.sound ⟨m, rfl, rfl⟩)⟩
      · exact hz ⟨inr (inr (inr m)), rfl⟩
    have only := fun {o'} => eq_of_mk_eq_of_free f g (o' := o') ho
    rw [hP, Multiset.countP_add]
    rcases o with w | w
    · rw [countP_map_eq_zero (upperAtom f g) fun x hx => ?_, add_zero,
        countP_map_of_iff (lowerAtom f g) (d := inr (inr (w, b))) fun x => ?_, countP_linked]
      · constructor
        · rcases x with x | x | ⟨w', c⟩ <;> intro hx <;> simp [lowerAtom] at hx
          rw [Sum.inl_injective (only hx.1), hx.2]
        · rintro rfl; rfl
      · rcases x with x | x | ⟨w', c⟩ <;> simp [upperAtom] at hx
        exact absurd (only hx.1) Sum.inr_ne_inl
    · rw [countP_map_eq_zero (lowerAtom f g) fun x hx => ?_, zero_add,
        countP_map_of_iff (upperAtom f g) (d := inr (inr (w, b))) fun x => ?_, countP_linked]
      · constructor
        · rcases x with x | x | ⟨w', c⟩ <;> intro hx <;> simp [upperAtom] at hx
          rw [Sum.inr_injective (only hx.1), hx.2]
        · rintro rfl; rfl
      · rcases x with x | x | ⟨w', c⟩ <;> simp [lowerAtom] at hx
        exact absurd (only hx.1) Sum.inl_ne_inr
  set K := f.components.map (ComponentData.map lowerLabel) +
    g.components.map (ComponentData.map upperLabel) with hK
  -- labels at one seam of the stack are glued
  let at' : f.Seam ⊕ g.Seam → StackLabel S T U → Prop := fun o l =>
    Sum.elim (fun z => ∃ l₀, lowerLabel l₀ = l ∧ f.labelAtom l₀ = inr (inr (z, true)))
      (fun z => ∃ l₀, upperLabel l₀ = l ∧ g.labelAtom l₀ = inr (inr (z, true))) o
  have same : ∀ o l l', at' o l → at' o l' → GluedTogether K l l' := by
    rintro (z | z) _ _ ⟨l, rfl, hl⟩ ⟨l', rfl, hl'⟩
    · obtain ⟨Q, hQ, hz⟩ := Multiset.countP_pos.1 (lt_of_lt_of_eq Nat.one_pos
        (f.countP_linked (inr (inr (z, true)))).symm)
      exact GluedTogether.of_mem (Multiset.mem_add.2 (.inl (Multiset.mem_map_of_mem _
        (Multiset.mem_map_of_mem _ hQ))))
        (Finset.mem_image_of_mem _ ((mem_comap_boundary _).2 (hl ▸ hz)))
        (Finset.mem_image_of_mem _ ((mem_comap_boundary _).2 (hl' ▸ hz)))
    · obtain ⟨Q, hQ, hz⟩ := Multiset.countP_pos.1 (lt_of_lt_of_eq Nat.one_pos
        (g.countP_linked (inr (inr (z, true)))).symm)
      exact GluedTogether.of_mem (Multiset.mem_add.2 (.inr (Multiset.mem_map_of_mem _
        (Multiset.mem_map_of_mem _ hQ))))
        (Finset.mem_image_of_mem _ ((mem_comap_boundary _).2 (hl ▸ hz)))
        (Finset.mem_image_of_mem _ ((mem_comap_boundary _).2 (hl' ▸ hz)))
  let R : f.Seam ⊕ g.Seam → f.Seam ⊕ g.Seam → Prop := fun o o' => o = o' ∨
    (∃ l, at' o l) ∧ (∃ l, at' o' l) ∧ ∀ l l', at' o l → at' o' l' → GluedTogether K l l'
  have hR : ∀ o o', (Quot.mk _ o : f.StackedSeam g) = Quot.mk _ o' → R o o' := by
    intro o o' h
    have h' := Quot.eqvGen_exact h
    clear h
    induction h' with
    | rel a b hab =>
      obtain ⟨m, rfl, rfl⟩ := hab
      have hl : at' (inl (f.seamOf (inr m))) (inr (inl (inr m))) := ⟨inr (inr m), rfl, rfl⟩
      have hu : at' (inr (g.seamOf (inl m))) (inr (inl (inr m))) := ⟨inl (inr m), rfl, rfl⟩
      exact .inr ⟨⟨_, hl⟩, ⟨_, hu⟩, fun l l' h h' Q hQ =>
        (same _ _ _ h hl Q hQ).trans (same _ _ _ hu h' Q hQ)⟩
    | refl => exact .inl rfl
    | symm a b _ ih =>
      rcases ih with rfl | ⟨ha, hb, ih⟩
      · exact .inl rfl
      · exact .inr ⟨hb, ha, fun l l' h h' Q hQ => (ih l' l h' h Q hQ).symm⟩
    | trans a b c _ _ ih ih' =>
      rcases ih with rfl | ⟨ha, ⟨m, hm⟩, ih⟩
      · exact ih'
      rcases ih' with rfl | ⟨-, hc, ih'⟩
      · exact .inr ⟨ha, ⟨m, hm⟩, ih⟩
      · exact .inr ⟨ha, hc, fun l l' h h' Q hQ =>
          (ih l m h hm Q hQ).trans (ih' m l' hm h' Q hQ)⟩
  have key : ∀ o o' (l : StackLabel S T U), (Quot.mk _ o : f.StackedSeam g) = Quot.mk _ o' →
      at' o' l → ∃ l₀, at' o l₀ ∧ GluedTogether K l₀ l := by
    intro o o' l h hl
    rcases hR o o' h with rfl | ⟨⟨l₀, h₀⟩, -, hglue⟩
    · exact ⟨l, hl, fun _ _ => Iff.rfl⟩
    · exact ⟨l₀, h₀, hglue _ _ h₀ hl⟩
  have seamOfLabel : ∀ l z b, stackLabelAtom f g l = inr (inr (inr (z, b))) →
      b = true ∧ ∃ o', at' o' l ∧ Quot.mk _ o' = z := by
    rintro ((c | m) | (c | m) | (c | m)) z b h <;>
      simp [stackLabelAtom, labelAtom, lowerAtom, upperAtom] at h <;>
      obtain ⟨rfl, rfl⟩ := h
    · exact ⟨rfl, inl (f.seamOf (inl m)), ⟨inl (inr m), rfl, rfl⟩, rfl⟩
    · exact ⟨rfl, inl (f.seamOf (inr m)), ⟨inr (inr m), rfl, rfl⟩, rfl⟩
    · exact ⟨rfl, inr (g.seamOf (inr m)), ⟨inr (inr m), rfl, rfl⟩, rfl⟩
  let e : ComponentData (StackLabel S T U) → ComponentData (StackLabel S T U) := fun p =>
    ⟨Finset.univ.filter fun l => ∃ b ∈ p.boundary, stackLabelAtom f g b = stackLabelAtom f g l,
      p.degree, p.dots⟩
  have hlo : ∀ Q ∈ f.linked, (Q.map (lowerAtom f g)).comap (stackLabelAtom f g) =
      e ((Q.comap f.labelAtom).map lowerLabel) := by
    intro Q _
    refine ComponentData.ext (Finset.ext fun l => ?_) rfl rfl
    simp only [mem_comap_boundary, map_boundary, Finset.mem_image, e, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨a, ha, hal⟩
      rcases a with c | c | ⟨w, b⟩
      · exact ⟨_, ⟨inl (inl c), ha, rfl⟩, (stackLabelAtom_lowerLabel f g _).trans hal⟩
      · exact ⟨_, ⟨inr (inl c), ha, rfl⟩, (stackLabelAtom_lowerLabel f g _).trans hal⟩
      · obtain ⟨rfl, o', ho', he⟩ := seamOfLabel l _ b hal.symm
        obtain ⟨_, ⟨l₀, rfl, hl₀⟩, -⟩ := key (inl w) o' l he.symm ho'
        exact ⟨_, ⟨l₀, hl₀ ▸ ha, rfl⟩,
          (stackLabelAtom_lowerLabel f g _).trans (by rw [hl₀]; exact hal)⟩
    · rintro ⟨_, ⟨l₀, hl₀, rfl⟩, h⟩
      exact ⟨_, hl₀, (stackLabelAtom_lowerLabel f g l₀).symm.trans h⟩
  have hup : ∀ Q ∈ g.linked, (Q.map (upperAtom f g)).comap (stackLabelAtom f g) =
      e ((Q.comap g.labelAtom).map upperLabel) := by
    intro Q _
    refine ComponentData.ext (Finset.ext fun l => ?_) rfl rfl
    simp only [mem_comap_boundary, map_boundary, Finset.mem_image, e, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨a, ha, hal⟩
      rcases a with c | c | ⟨w, b⟩
      · exact ⟨_, ⟨inl (inl c), ha, rfl⟩, (stackLabelAtom_upperLabel f g _).trans hal⟩
      · exact ⟨_, ⟨inr (inl c), ha, rfl⟩, (stackLabelAtom_upperLabel f g _).trans hal⟩
      · obtain ⟨rfl, o', ho', he⟩ := seamOfLabel l _ b hal.symm
        obtain ⟨_, ⟨l₀, rfl, hl₀⟩, -⟩ := key (inr w) o' l he.symm ho'
        exact ⟨_, ⟨l₀, hl₀ ▸ ha, rfl⟩,
          (stackLabelAtom_upperLabel f g _).trans (by rw [hl₀]; exact hal)⟩
    · rintro ⟨_, ⟨l₀, hl₀, rfl⟩, h⟩
      exact ⟨_, hl₀, (stackLabelAtom_upperLabel f g l₀).symm.trans h⟩
  have hPK : P.map (comap (stackLabelAtom f g)) = K.map e := by
    simp only [hP, hK, components, Multiset.map_add, Multiset.map_map]
    exact congrArg₂ (· + ·) (Multiset.map_congr rfl fun Q hQ => hlo Q hQ)
      (Multiset.map_congr rfl fun Q hQ => hup Q hQ)
  have hK' : amalgamate (K.map e) = amalgamate K := by
    refine amalgamate_map_eq_of_glued e (fun _ _ => ⟨rfl, rfl⟩)
      (fun p _ l hl => Finset.mem_filter.2 ⟨Finset.mem_univ _, l, hl, rfl⟩) fun p _ l hl => ?_
    obtain ⟨-, b, hb, hbl⟩ := Finset.mem_filter.1 hl
    refine ⟨b, hb, ?_⟩
    rcases hμ : stackLabelAtom f g l with c | c | c | ⟨z, s⟩
    rotate_right
    · obtain ⟨-, o, ho, e₁⟩ := seamOfLabel b z s (hbl.trans hμ)
      obtain ⟨-, o', ho', e₂⟩ := seamOfLabel l z s hμ
      obtain ⟨l₀, hl₀, hglue⟩ := key o o' l (e₁.trans e₂.symm) ho'
      exact fun Q hQ => (same o b l₀ ho hl₀ Q hQ).trans (hglue Q hQ)
    all_goals
      suffices b = l from this ▸ fun _ _ => Iff.rfl
      rw [hμ] at hbl
      rcases b with (b | b) | (b | b) | (b | b) <;> rcases l with (l | l) | (l | l) | (l | l) <;>
        simp [stackLabelAtom, labelAtom, lowerAtom, upperAtom] at hμ hbl ⊢
      all_goals exact hbl.trans hμ.symm
  rw [linked_stack_aux, ← hP, ← hK', ← hPK, amalgamate_map_comap_of_paired _ hforget,
    Multiset.map_map]
  exact Multiset.map_congr rfl fun Q _ => (comap_comap _ _ _).symm

end stack

end DisorientedSurface

end Canon.ClarkMorrisonWalker
