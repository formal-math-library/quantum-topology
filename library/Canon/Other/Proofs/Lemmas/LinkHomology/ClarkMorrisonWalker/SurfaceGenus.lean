import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.RegionTransfer
import Canon.Other.Proofs.LinkHomology.BarNatan.Cobordism
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.StackingInvariants

/-!
# A stack of disoriented surfaces is a disoriented surface

Each region of the stack has a genus. Its Euler characteristic is that of its pieces less one for
each middle interval inside it, and the orientations of the intervals make the three matchings of
its sides of marks, by intervals, by seams and by the gluing, a two-coloured triple, so the count
of orbits of three matchings bounds the number of boundary curves and fixes its parity.
-/

namespace Canon.ClarkMorrisonWalker

open BarNatan Sum Relation ComponentData

variable {S T U : DisorientedSmoothing}

/-- Sizes of finite sets add up to the number of times each element occurs in them. -/
theorem sum_card_eq_sum_countP {α β : Type*} [DecidableEq β] (F : Multiset α) (φ : α → Finset β)
    (W : Finset β) (hsub : ∀ x ∈ F, φ x ⊆ W) :
    (F.map fun x => (φ x).card).sum = ∑ b ∈ W, F.countP fun x => b ∈ φ x := by
  induction F using Multiset.induction with
  | empty => simp
  | cons x F ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, ih fun y hy => hsub y (Multiset.mem_cons_of_mem hy)]
    simp only [Multiset.countP_cons, Finset.sum_add_distrib, Finset.sum_boole, Nat.cast_id,
      Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 (hsub x (Multiset.mem_cons_self _ _))]
    rw [add_comm]

namespace DisorientedSurface

variable (f : DisorientedSurface S T) (g : DisorientedSurface T U)

/-- The moves along a seam, on sides of marks. -/
def sideMate : Equiv.Perm (BoundarySide S T) :=
  (Function.Involutive.toPerm f.mate f.mate_mate).prodCongr (Equiv.refl Bool)

open scoped Classical in
/-- The boundary curves of a family of atoms are the orbits of its sides of marks under intervals
and seams, and its atoms without marks. -/
theorem card_boundaryCurves (Y : DisorientedSurface S T)
    (p : ComponentData (SurfaceAtom S T Y.Seam)) :
    (p.boundary.image (boundaryCurve Y.seamOf)).card =
      orbitCount [boundaryInterval S T, sideMate Y] (regionSides Y.seamOf p) +
        (p.boundary.filter fun a => a ∉ Set.range (sideAtom Y.seamOf)).card := by
  refine card_image_classes (R := IntervalStep Y.seamOf) (fun a b => boundaryCurve_eq_iff)
    ?_ ?_ ?_ fun v => by simp [regionSides]
  · rintro a b ⟨x, rfl, rfl⟩
    exact ⟨x, _, rfl, rfl, .rel _ _ ⟨_, List.mem_cons_self, rfl⟩⟩
  · intro σ hσ v
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hσ
    rcases hσ with rfl | rfl
    · exact .rel _ _ ⟨v, rfl, rfl⟩
    · have : sideAtom Y.seamOf (sideMate Y v) = sideAtom Y.seamOf v :=
        congrArg (fun z => inr (inr (z, v.2))) (seamOf_mate Y v.1)
      rw [this]; exact .refl _
  · rintro ⟨v, b⟩ ⟨w, b'⟩ h
    simp only [sideAtom, inr.injEq, Prod.mk.injEq] at h
    obtain ⟨h, rfl⟩ := h
    rcases (seamOf_eq_iff _).1 h.symm with rfl | rfl
    · exact .refl _
    · exact .rel _ _ ⟨sideMate Y, List.mem_cons_of_mem _ (List.mem_singleton_self _), rfl⟩

/-- The sides of the marks of two stacked surfaces. -/
abbrev StackSide (S T U : DisorientedSmoothing) : Type :=
  StackMark S T U × Bool

/-- The intervals of both surfaces. -/
def stackInterval : Equiv.Perm (StackSide S T U) :=
  (Equiv.sumProdDistrib _ _ _).trans
    (((boundaryInterval S T).sumCongr (boundaryInterval T U)).trans
      (Equiv.sumProdDistrib _ _ _).symm)

/-- The moves along seams, on sides. -/
noncomputable def stackSideMate : Equiv.Perm (StackSide S T U) :=
  (stackMate_stackMate f g).toPerm.prodCongr (Equiv.refl Bool)

/-- To the other copy at a middle mark, along the interval at an outer one. -/
def glueMove : StackSide S T U → StackSide S T U
  | (inl (inl m), b) => (inl (inl (S.interval (m, b)).1), (S.interval (m, b)).2)
  | (inl (inr m), b) => (inr (inl m), b)
  | (inr (inl m), b) => (inl (inr m), b)
  | (inr (inr m), b) => (inr (inr (U.interval (m, b)).1), (U.interval (m, b)).2)

theorem glueMove_glueMove : Function.Involutive (glueMove (S := S) (T := T) (U := U)) := by
  rintro ⟨(m | m) | (m | m), b⟩ <;> simp [glueMove, S.interval_interval, U.interval_interval]

/-- The gluing, as a permutation of sides. -/
def gluePerm : Equiv.Perm (StackSide S T U) :=
  glueMove_glueMove.toPerm

theorem stackInterval_stackInterval (x : StackSide S T U) :
    stackInterval (stackInterval x) = x := by
  rcases x with ⟨m | m, b⟩ <;> simp [stackInterval, boundaryInterval_boundaryInterval]

theorem stackEntry_stackInterval (x : StackSide S T U) :
    stackEntry (stackInterval x).1 = !stackEntry x.1 := by
  rcases x with ⟨m | m, b⟩ <;> simp [stackInterval, stackEntry, isEntry_boundaryInterval]

theorem stackEntry_glueMove (x : StackSide S T U) :
    stackEntry (glueMove x).1 = !stackEntry x.1 := by
  rcases x with ⟨(m | m) | (m | m), b⟩ <;>
    simp [glueMove, stackEntry, isEntry, S.isSink_interval, U.isSink_interval]

theorem stackSideMate_stackSideMate (x : StackSide S T U) :
    stackSideMate f g (stackSideMate f g x) = x :=
  Prod.ext (stackMate_stackMate f g x.1) rfl

/-- Whether a side is at a mark of the middle diagram. -/
def IsMiddle : StackSide S T U → Prop
  | (inl (inl _), _) => False
  | (inl (inr _), _) => True
  | (inr (inl _), _) => True
  | (inr (inr _), _) => False

instance : DecidablePred (IsMiddle (S := S) (T := T) (U := U))
  | (inl (inl _), _) => .isFalse id
  | (inl (inr _), _) => .isTrue trivial
  | (inr (inl _), _) => .isTrue trivial
  | (inr (inr _), _) => .isFalse id

open scoped Classical in
/-- The orbits under intervals and gluing: a middle interval with its two copies, or an outer
interval. -/
theorem four_mul_orbitCount_glue {W : Finset (StackSide S T U)}
    (hi : ∀ x ∈ W, stackInterval x ∈ W) (hu : ∀ x ∈ W, gluePerm x ∈ W) :
    4 * orbitCount [stackInterval, gluePerm] W =
      W.card + (W.filter fun x => ¬IsMiddle x).card := by
  let l : List (Equiv.Perm (StackSide S T U)) := [stackInterval, gluePerm]
  let w : StackSide S T U → ℕ := fun x => if IsMiddle x then 1 else 2
  have hw : ∑ x ∈ W, w x = W.card + (W.filter fun x => ¬IsMiddle x).card := by
    rw [Finset.card_eq_sum_ones W, Finset.card_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases h : IsMiddle x <;> simp [w, h]
  have hclosed : ∀ σ ∈ l, ∀ a, σ a ∈ W ↔ a ∈ W := by
    intro σ hσ a
    simp only [l, List.mem_cons, List.not_mem_nil, or_false] at hσ
    rcases hσ with rfl | rfl
    · exact ⟨fun h => by simpa [stackInterval_stackInterval] using hi _ h, hi a⟩
    · exact ⟨fun h => by simpa [gluePerm, glueMove_glueMove _] using hu _ h, hu a⟩
  have horb : ∀ x, ∑ y ∈ orbitSet l x, w y = 4 := by
    intro x
    have hE : orbitSet l x =
        {x, stackInterval x, gluePerm x, gluePerm (stackInterval x)} := by
      refine le_antisymm (orbitSet_subset (fun σ hσ a => ?_) (Finset.mem_insert_self _ _)) ?_
      · have key : ∀ a, a ∈ ({x, stackInterval x, gluePerm x, gluePerm (stackInterval x)} :
            Finset (StackSide S T U)) → σ a ∈ ({x, stackInterval x, gluePerm x,
              gluePerm (stackInterval x)} : Finset (StackSide S T U)) := by
          intro a ha
          simp only [l, List.mem_cons, List.not_mem_nil, or_false] at hσ
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha ⊢
          rcases hσ with rfl | rfl <;> rcases ha with h | h | h | h <;> rw [h] <;>
            rcases x with ⟨(m | m) | (m | m), b⟩ <;>
            simp [stackInterval, gluePerm, glueMove, boundaryInterval, S.interval_interval,
              T.interval_interval, U.interval_interval]
        have hinv : σ (σ a) = a := by
          simp only [l, List.mem_cons, List.not_mem_nil, or_false] at hσ
          rcases hσ with rfl | rfl
          exacts [stackInterval_stackInterval a, glueMove_glueMove a]
        exact ⟨fun h => by simpa [hinv] using key _ h, key a⟩
      · simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff,
          mem_orbitSet]
        refine ⟨.refl _, .rel _ _ ⟨_, List.mem_cons_self, rfl⟩,
          .rel _ _ ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), rfl⟩,
          .trans _ (stackInterval x) _ (.rel _ _ ⟨_, List.mem_cons_self, rfl⟩)
            (.rel _ _ ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), rfl⟩)⟩
    rw [hE]
    have hST := T.interval_ne
    have hSS := S.interval_ne
    have hUU := U.interval_ne
    rcases x with ⟨(m | m) | (m | m), b⟩
    · simp [stackInterval, gluePerm, glueMove, boundaryInterval, S.interval_interval,
        Finset.sum_insert, Prod.ext_iff, w, IsMiddle, eq_comm (a := m), eq_comm (a := b),
        show ¬((S.interval (m, b)).1 = m ∧ (S.interval (m, b)).2 = b) from fun h =>
          hSS (m, b) (Prod.ext h.1 h.2)]
    · simp [stackInterval, gluePerm, glueMove, boundaryInterval, w, IsMiddle, Prod.ext_iff,
        Finset.sum_insert, eq_comm (a := m), eq_comm (a := b),
        show ¬((T.interval (m, b)).1 = m ∧ (T.interval (m, b)).2 = b) from fun h =>
          hST (m, b) (Prod.ext h.1 h.2)]
    · simp [stackInterval, gluePerm, glueMove, boundaryInterval, w, IsMiddle, Prod.ext_iff,
        Finset.sum_insert, eq_comm (a := m), eq_comm (a := b),
        show ¬((T.interval (m, b)).1 = m ∧ (T.interval (m, b)).2 = b) from fun h =>
          hST (m, b) (Prod.ext h.1 h.2)]
    · simp [stackInterval, gluePerm, glueMove, boundaryInterval, U.interval_interval,
        Finset.sum_insert, Prod.ext_iff, w, IsMiddle, eq_comm (a := m), eq_comm (a := b),
        show ¬((U.interval (m, b)).1 = m ∧ (U.interval (m, b)).2 = b) from fun h =>
          hUU (m, b) (Prod.ext h.1 h.2)]
  rw [← hw, ← Finset.sum_fiberwise_of_maps_to (t := W.image (orbitSet l))
    (g := orbitSet l) (fun x hx => Finset.mem_image_of_mem _ hx), orbitCount]
  rw [Finset.sum_congr rfl (g := fun _ => 4), Finset.sum_const, smul_eq_mul, mul_comm]
  intro c hc
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hc
  refine Eq.trans (Finset.sum_congr ?_ fun _ _ => rfl) (horb x)
  ext y
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨-, h⟩
    rw [← h]; exact mem_orbitSet_self
  · intro h
    exact ⟨orbitSet_subset hclosed hx h, (orbitSet_eq_iff.2 (mem_orbitSet.1 h)).symm⟩

/-- The atom on which a side of the stack lies. -/
def stackSideAtom (x : StackSide S T U) : StackAtom f g :=
  inr (inr (inr (stackedSeamAt f g x.1, x.2)))

/-- The side of the stack at a side of the lower surface. -/
def lowerSide : BoundarySide S T → StackSide S T U :=
  Prod.map inl id

/-- The side of the stack at a side of the upper surface. -/
def upperSide : BoundarySide T U → StackSide S T U :=
  Prod.map inr id

/-- An old seam without marks is joined to no other. -/
theorem eq_of_mk_eq_of_free {o o' : f.Seam ⊕ g.Seam} (ho : o ∉ Set.range (oldSeam f g))
    (h : (Quot.mk _ o' : f.StackedSeam g) = Quot.mk _ o) : o' = o :=
  eq_of_eqvGen_of_notMem_range (A := oldSeam f g) (R := f.SeamsJoined g)
    (by rintro a b ⟨m, rfl, rfl⟩; exact ⟨⟨inl (inr m), rfl⟩, ⟨inr (inl m), rfl⟩⟩)
    (Quot.eqvGen_exact h.symm) ho

theorem lowerAtom_injOn_free {a b : SurfaceAtom S T f.Seam}
    (ha : a ∉ Set.range (sideAtom f.seamOf)) (h : lowerAtom f g b = lowerAtom f g a) : b = a := by
  rcases a with a | a | ⟨z, s⟩ <;> rcases b with b | b | ⟨z', s'⟩ <;>
    simp [lowerAtom] at h
  · rw [h]
  · rw [h]
  · obtain ⟨h, rfl⟩ := h
    have := eq_of_mk_eq_of_free f g (o := inl z) (o' := inl z') ?_ h
    · rw [Sum.inl_injective this]
    · rintro ⟨m | m, hm⟩ <;> simp [oldSeam] at hm
      exact ha ⟨(m, s'), by simp [sideAtom, hm]⟩

theorem upperAtom_injOn_free {a b : SurfaceAtom T U g.Seam}
    (ha : a ∉ Set.range (sideAtom g.seamOf)) (h : upperAtom f g b = upperAtom f g a) : b = a := by
  rcases a with a | a | ⟨z, s⟩ <;> rcases b with b | b | ⟨z', s'⟩ <;>
    simp [upperAtom] at h
  · rw [h]
  · rw [h]
  · obtain ⟨h, rfl⟩ := h
    have := eq_of_mk_eq_of_free f g (o := inr z) (o' := inr z') ?_ h
    · rw [Sum.inr_injective this]
    · rintro ⟨m | m, hm⟩ <;> simp [oldSeam] at hm
      exact ha ⟨(m, s'), by simp [sideAtom, hm]⟩

theorem lowerAtom_notMem_range {a : SurfaceAtom S T f.Seam}
    (ha : a ∉ Set.range (sideAtom f.seamOf)) :
    lowerAtom f g a ∉ Set.range (stackSideAtom f g) := by
  rintro ⟨⟨m | m, s⟩, hm⟩
  · have e : lowerAtom f g (sideAtom f.seamOf (m, s)) = lowerAtom f g a := hm
    exact ha ⟨_, lowerAtom_injOn_free f g ha e⟩
  · rcases a with a | a | ⟨z, s'⟩ <;> simp [lowerAtom, stackSideAtom, stackedSeamAt] at hm
    have := eq_of_mk_eq_of_free f g (o := inl z) (o' := inr (g.seamOf m)) ?_ hm.1
    · simp at this
    · rintro ⟨m' | m', hm'⟩ <;> simp [oldSeam] at hm'
      exact ha ⟨(m', s'), by simp [sideAtom, hm']⟩

theorem upperAtom_notMem_range {a : SurfaceAtom T U g.Seam}
    (ha : a ∉ Set.range (sideAtom g.seamOf)) :
    upperAtom f g a ∉ Set.range (stackSideAtom f g) := by
  rintro ⟨⟨m | m, s⟩, hm⟩
  · rcases a with a | a | ⟨z, s'⟩ <;> simp [upperAtom, stackSideAtom, stackedSeamAt] at hm
    have := eq_of_mk_eq_of_free f g (o := inr z) (o' := inl (f.seamOf m)) ?_ hm.1
    · simp at this
    · rintro ⟨m' | m', hm'⟩ <;> simp [oldSeam] at hm'
      exact ha ⟨(m', s'), by simp [sideAtom, hm']⟩
  · have e : upperAtom f g (sideAtom g.seamOf (m, s)) = upperAtom f g a := hm
    exact ha ⟨_, upperAtom_injOn_free f g ha e⟩

/-- Whether an atom of the stack is a middle circle. -/
def IsMiddleCircle : StackAtom f g → Bool
  | inr (inl _) => true
  | _ => false

open scoped Classical in
/-- An atom without marks lies on one piece, a middle circle on two. -/
theorem countP_stackPieces_free {a : StackAtom f g} (ha : a ∉ Set.range (stackSideAtom f g)) :
    (stackPieces f g).countP (fun p => a ∈ p.boundary) =
      if IsMiddleCircle f g a then 2 else 1 := by
  have hl : ∀ b, lowerAtom f g b = a →
      (f.regions.map (ComponentData.map (lowerAtom f g))).countP (fun p => a ∈ p.boundary) = 1 := by
    rintro b rfl
    have hb : b ∉ Set.range (sideAtom f.seamOf) := by
      rintro ⟨x, rfl⟩; exact ha ⟨lowerSide x, rfl⟩
    rw [Multiset.countP_map, ← Multiset.countP_eq_card_filter]
    refine Eq.trans (Multiset.countP_congr rfl fun p _ => ?_) (f.countP_eq_one b)
    simp only [map_boundary, Finset.mem_image]
    exact propext ⟨fun ⟨c, hc, e⟩ => lowerAtom_injOn_free f g hb e ▸ hc, fun h => ⟨b, h, rfl⟩⟩
  have hu : ∀ b, upperAtom f g b = a →
      (g.regions.map (ComponentData.map (upperAtom f g))).countP (fun p => a ∈ p.boundary) = 1 := by
    rintro b rfl
    have hb : b ∉ Set.range (sideAtom g.seamOf) := by
      rintro ⟨x, rfl⟩; exact ha ⟨upperSide x, rfl⟩
    rw [Multiset.countP_map, ← Multiset.countP_eq_card_filter]
    refine Eq.trans (Multiset.countP_congr rfl fun p _ => ?_) (g.countP_eq_one b)
    simp only [map_boundary, Finset.mem_image]
    exact propext ⟨fun ⟨c, hc, e⟩ => upperAtom_injOn_free f g hb e ▸ hc, fun h => ⟨b, h, rfl⟩⟩
  have hl₀ : (∀ b, lowerAtom f g b ≠ a) →
      (f.regions.map (ComponentData.map (lowerAtom f g))).countP (fun p => a ∈ p.boundary) = 0 := by
    intro h
    simp only [Multiset.countP_eq_zero, Multiset.mem_map]
    rintro _ ⟨p, -, rfl⟩ hmem
    obtain ⟨b, -, hb⟩ := Finset.mem_image.1 hmem
    exact h b hb
  have hu₀ : (∀ b, upperAtom f g b ≠ a) →
      (g.regions.map (ComponentData.map (upperAtom f g))).countP (fun p => a ∈ p.boundary) = 0 := by
    intro h
    simp only [Multiset.countP_eq_zero, Multiset.mem_map]
    rintro _ ⟨p, -, rfl⟩ hmem
    obtain ⟨b, -, hb⟩ := Finset.mem_image.1 hmem
    exact h b hb
  rw [stackPieces, Multiset.countP_add]
  rcases a with c | c | c | ⟨z, s⟩
  · rw [hl (inl c) rfl, hu₀ fun b h => by simp [upperAtom] at h]; rfl
  · rw [hl (inr (inl c)) rfl, hu (inl c) rfl]; rfl
  · rw [hu (inr (inl c)) rfl, hl₀ fun b h => by rcases b with b | b | b <;> simp [lowerAtom] at h]
    rfl
  · induction z using Quot.ind with | mk z => ?_
    rcases z with z | z
    · rw [hl (inr (inr (z, s))) rfl, hu₀]
      · rfl
      · intro b h
        have hz : (inl z : f.Seam ⊕ g.Seam) ∉ Set.range (oldSeam f g) := by
          rintro ⟨x, hx⟩
          exact ha ⟨(x, s), by rw [stackSideAtom, ← mk_oldSeam, hx]⟩
        rcases b with b | b | ⟨z', s'⟩ <;> simp [upperAtom] at h
        simpa using eq_of_mk_eq_of_free f g hz h.1
    · rw [hu (inr (inr (z, s))) rfl, hl₀]
      · rfl
      · intro b h
        have hz : (inr z : f.Seam ⊕ g.Seam) ∉ Set.range (oldSeam f g) := by
          rintro ⟨x, hx⟩
          exact ha ⟨(x, s), by rw [stackSideAtom, ← mk_oldSeam, hx]⟩
        rcases b with b | b | ⟨z', s'⟩ <;> simp [lowerAtom] at h
        simpa using eq_of_mk_eq_of_free f g hz h.1

open scoped Classical in
/-- A class of a side with its label: the orbit of the side, or the label itself. -/
noncomputable def stackNode (a : StackAtom f g) :
    StackAtom f g ⊕ Finset (StackSide S T U) :=
  if h : ∃ v, stackSideAtom f g v = a then
    inr (orbitSet [stackInterval, stackSideMate f g, gluePerm] h.choose) else inl a

theorem eqvGen_of_stackSideAtom_eq {v w : StackSide S T U}
    (h : stackSideAtom f g v = stackSideAtom f g w) :
    EqvGen (Step [stackSideMate f g, gluePerm]) v w := by
  obtain ⟨x, b⟩ := v
  obtain ⟨y, b'⟩ := w
  simp only [stackSideAtom, inr.injEq, Prod.mk.injEq] at h
  obtain ⟨h, rfl⟩ := h
  have := (stackedSeamAt_eq_iff f g).1 h
  clear h
  induction this with
  | rel x y h =>
    rcases h with rfl | rfl
    · exact .rel _ _ ⟨_, List.mem_cons_self, rfl⟩
    · rcases x with (m | m) | (m | m)
      · exact .refl _
      · exact .rel _ _ ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), rfl⟩
      · exact .rel _ _ ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), rfl⟩
      · exact .refl _
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih ih' => exact .trans _ _ _ ih ih'

theorem stackNode_stackSideAtom (v : StackSide S T U) :
    stackNode f g (stackSideAtom f g v) =
      inr (orbitSet [stackInterval, stackSideMate f g, gluePerm] v) := by
  have h : ∃ w, stackSideAtom f g w = stackSideAtom f g v := ⟨v, rfl⟩
  rw [stackNode, dif_pos h]
  exact congrArg inr <| orbitSet_eq_of_subset (l := [stackSideMate f g, gluePerm]) (by simp)
    (orbitSet_eq_iff.2 (eqvGen_of_stackSideAtom_eq f g h.choose_spec))

open scoped Classical in
/-- Every region of a stack is a connected oriented surface of some genus. -/
theorem isRegion_stackedRegions {q : ComponentData (SurfaceAtom S U (f.StackedSeam g))}
    (hq : q ∈ stackedRegions f g) : IsRegion (stackedSeamOf f g) q := by
  obtain ⟨Q, hQ, rfl⟩ := Multiset.mem_map.1 hq
  obtain ⟨P, hPle, hPsum, hPcount, hconn⟩ := exists_pieces_of_mem_amalgamate hQ
  obtain ⟨f₀, g₀, hf₀, hg₀, rfl⟩ : ∃ f₀ g₀, f₀ ≤ f.regions ∧ g₀ ≤ g.regions ∧
      P = f₀.map (ComponentData.map (lowerAtom f g)) +
        g₀.map (ComponentData.map (upperAtom f g)) := by
    obtain ⟨f₀, hf₀, e₁⟩ := Cobordism.exists_le_of_le_map _
      (Multiset.inter_le_right (s := P) (t := f.regions.map (ComponentData.map (lowerAtom f g))))
    obtain ⟨g₀, hg₀, e₂⟩ := Cobordism.exists_le_of_le_map _
      (show P - f.regions.map (ComponentData.map (lowerAtom f g)) ≤
        g.regions.map (ComponentData.map (upperAtom f g)) from tsub_le_iff_left.2 hPle)
    refine ⟨f₀, g₀, hf₀, hg₀, ?_⟩
    rw [← e₁, ← e₂, Multiset.ext]
    intro x
    simp only [Multiset.count_add, Multiset.count_inter, Multiset.count_sub]
    omega
  have hfQ : ∀ p ∈ f₀, ∀ a ∈ p.boundary, lowerAtom f g a ∈ Q.boundary := fun p hp a ha => by
    rw [← hPsum]
    exact mem_boundary_sum.2 ⟨_, Multiset.mem_add.2 (.inl (Multiset.mem_map_of_mem _ hp)),
      Finset.mem_image_of_mem _ ha⟩
  have hgQ : ∀ p ∈ g₀, ∀ a ∈ p.boundary, upperAtom f g a ∈ Q.boundary := fun p hp a ha => by
    rw [← hPsum]
    exact mem_boundary_sum.2 ⟨_, Multiset.mem_add.2 (.inr (Multiset.mem_map_of_mem _ hp)),
      Finset.mem_image_of_mem _ ha⟩
  obtain ⟨rf, hrf⟩ := Multiset.le_iff_exists_add.1 hf₀
  obtain ⟨rg, hrg⟩ := Multiset.le_iff_exists_add.1 hg₀
  have hsplit : ∀ a ∈ Q.boundary,
      (rf.map (ComponentData.map (lowerAtom f g))).countP (fun p => a ∈ p.boundary) = 0 ∧
      (rg.map (ComponentData.map (upperAtom f g))).countP (fun p => a ∈ p.boundary) = 0 := by
    intro a ha
    have h := hPcount a ha
    rw [stackPieces, hrf, hrg, Multiset.map_add, Multiset.map_add] at h
    simp only [Multiset.countP_add] at h
    omega
  have hcf : ∀ b, lowerAtom f g b ∈ Q.boundary →
      f₀.countP (fun p => b ∈ p.boundary) = 1 := by
    intro b hb
    have h := f.countP_eq_one b
    rw [hrf, Multiset.countP_add] at h
    have h₀ : rf.countP (fun p => b ∈ p.boundary) = 0 := by
      have h₂ := (hsplit _ hb).1
      simp only [Multiset.countP_eq_zero, Multiset.mem_map] at h₂ ⊢
      exact fun p hp hbp => h₂ _ ⟨p, hp, rfl⟩ (Finset.mem_image_of_mem _ hbp)
    omega
  have hcg : ∀ b, upperAtom f g b ∈ Q.boundary →
      g₀.countP (fun p => b ∈ p.boundary) = 1 := by
    intro b hb
    have h := g.countP_eq_one b
    rw [hrg, Multiset.countP_add] at h
    have h₀ : rg.countP (fun p => b ∈ p.boundary) = 0 := by
      have h₂ := (hsplit _ hb).2
      simp only [Multiset.countP_eq_zero, Multiset.mem_map] at h₂ ⊢
      exact fun p hp hbp => h₂ _ ⟨p, hp, rfl⟩ (Finset.mem_image_of_mem _ hbp)
    omega
  set W : Finset (StackSide S T U) := {x | stackSideAtom f g x ∈ Q.boundary} with hW
  have memW : ∀ x, x ∈ W ↔ stackSideAtom f g x ∈ Q.boundary := by simp [hW]
  have hWi : ∀ x ∈ W, stackInterval x ∈ W := by
    rintro ⟨m | m, b⟩ hx
    · obtain ⟨p, hp, hbp⟩ := Multiset.countP_pos.1
        (by rw [hcf (sideAtom f.seamOf (m, b)) ((memW _).1 hx)]; exact Nat.one_pos)
      have := (f.isRegion p (Multiset.mem_of_le hf₀ hp)).1 (m, b) (by simpa [regionSides] using hbp)
      exact (memW _).2 (hfQ p hp _ (Finset.mem_filter.1 this).2)
    · obtain ⟨p, hp, hbp⟩ := Multiset.countP_pos.1
        (by rw [hcg (sideAtom g.seamOf (m, b)) ((memW _).1 hx)]; exact Nat.one_pos)
      have := (g.isRegion p (Multiset.mem_of_le hg₀ hp)).1 (m, b) (by simpa [regionSides] using hbp)
      exact (memW _).2 (hgQ p hp _ (Finset.mem_filter.1 this).2)
  have hWt : ∀ x ∈ W, stackSideMate f g x ∈ W := fun x hx => by
    rw [memW] at hx ⊢
    convert hx using 1
    simp [stackSideAtom, stackSideMate, stackedSeamAt_stackMate]
  have hWu : ∀ x ∈ W, gluePerm x ∈ W := by
    rintro ⟨(m | m) | (m | m), b⟩ hx
    · exact hWi _ hx
    · rw [memW] at hx ⊢
      convert hx using 1
      exact congrArg (fun z => inr (inr (inr (z, b))))
        (stackedSeamAt_otherCopy f g (inl (inr m)))
    · rw [memW] at hx ⊢
      convert hx using 1
      exact congrArg (fun z => inr (inr (inr (z, b))))
        (stackedSeamAt_otherCopy f g (inr (inl m)))
    · exact hWi _ hx
  have e : regionSides (stackedSeamOf f g) (Q.comap (outerAtom f g)) =
      (Finset.univ : Finset (BoundarySide S U)).filter fun x => Prod.map outerMark id x ∈ W := by
    ext x
    simp [regionSides, memW, sideAtom, outerAtom, stackSideAtom, stackedSeamOf]
  have hclosed : ∀ x ∈ regionSides (stackedSeamOf f g) (Q.comap (outerAtom f g)),
      boundaryInterval S U x ∈ regionSides (stackedSeamOf f g) (Q.comap (outerAtom f g)) := by
    rw [e]
    rintro ⟨m | m, b⟩ hx <;> simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢ <;>
      exact hWu _ hx
  refine ⟨hclosed, ?_⟩
  -- the orientable surface of the three matchings
  obtain ⟨g₃, hg₃⟩ := exists_genus_matchings_on (col := fun x : StackSide S T U => stackEntry x.1)
    (s := stackInterval) (t := stackSideMate f g) (u := gluePerm) (W := W)
    stackInterval_stackInterval (stackSideMate_stackSideMate f g)
    (fun x => glueMove_glueMove x) stackEntry_stackInterval
    (fun x => stackEntry_stackMate f g x.1) stackEntry_glueMove hWi hWt hWu
  have hiu := four_mul_orbitCount_glue hWi hWu
  -- atoms without marks, and middle circles among them
  set Φ := Q.boundary.filter fun a => a ∉ Set.range (stackSideAtom f g) with hΦ
  set C := Φ.filter fun a => IsMiddleCircle f g a = true with hC
  let free₁ : ComponentData (SurfaceAtom S T f.Seam) → Finset (SurfaceAtom S T f.Seam) :=
    fun p => p.boundary.filter fun a => a ∉ Set.range (sideAtom f.seamOf)
  let free₂ : ComponentData (SurfaceAtom T U g.Seam) → Finset (SurfaceAtom T U g.Seam) :=
    fun p => p.boundary.filter fun a => a ∉ Set.range (sideAtom g.seamOf)
  have sumΦ : (f₀.map fun p => (free₁ p).card).sum + (g₀.map fun p => (free₂ p).card).sum =
      Φ.card + C.card := by
    have hl : ∀ p, (free₁ p).card = ((free₁ p).image (lowerAtom f g)).card := fun p =>
      (Finset.card_image_of_injOn fun a ha b _ h =>
        (lowerAtom_injOn_free f g (Finset.mem_filter.1 ha).2 h.symm).symm).symm
    have hu : ∀ p, (free₂ p).card = ((free₂ p).image (upperAtom f g)).card := fun p =>
      (Finset.card_image_of_injOn fun a ha b _ h =>
        (upperAtom_injOn_free f g (Finset.mem_filter.1 ha).2 h.symm).symm).symm
    simp only [hl, hu]
    rw [sum_card_eq_sum_countP f₀ (fun p => (free₁ p).image (lowerAtom f g)) Φ,
      sum_card_eq_sum_countP g₀ (fun p => (free₂ p).image (upperAtom f g)) Φ,
      ← Finset.sum_add_distrib, Finset.card_eq_sum_ones Φ, hC, Finset.card_filter,
      ← Finset.sum_add_distrib]
    · refine Finset.sum_congr rfl fun a ha => ?_
      obtain ⟨haQ, hfree⟩ := Finset.mem_filter.1 ha
      have h := (hPcount a haQ).trans (countP_stackPieces_free f g hfree)
      rw [Multiset.countP_add, Multiset.countP_map, Multiset.countP_map,
        ← Multiset.countP_eq_card_filter, ← Multiset.countP_eq_card_filter] at h
      refine Eq.trans ?_ (h.trans (by cases IsMiddleCircle f g a <;> rfl))
      congr 1
      · refine Multiset.countP_congr rfl fun p _ => propext ?_
        simp only [map_boundary, Finset.mem_image, free₁, Finset.mem_filter]
        refine ⟨fun ⟨b, hb, e⟩ => ⟨b, hb.1, e⟩, fun ⟨b, hb, e⟩ => ⟨b, ⟨hb, ?_⟩, e⟩⟩
        rintro ⟨x, rfl⟩; exact hfree ⟨lowerSide x, e⟩
      · refine Multiset.countP_congr rfl fun p _ => propext ?_
        simp only [map_boundary, Finset.mem_image, free₂, Finset.mem_filter]
        refine ⟨fun ⟨b, hb, e⟩ => ⟨b, hb.1, e⟩, fun ⟨b, hb, e⟩ => ⟨b, ⟨hb, ?_⟩, e⟩⟩
        rintro ⟨x, rfl⟩; exact hfree ⟨upperSide x, e⟩
    · intro p hp a ha
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 ha
      obtain ⟨hb, hbf⟩ := Finset.mem_filter.1 hb
      exact Finset.mem_filter.2 ⟨hgQ p hp b hb, upperAtom_notMem_range f g hbf⟩
    · intro p hp a ha
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 ha
      obtain ⟨hb, hbf⟩ := Finset.mem_filter.1 hb
      exact Finset.mem_filter.2 ⟨hfQ p hp b hb, lowerAtom_notMem_range f g hbf⟩
  -- the sides of the pieces
  let F : Multiset (Finset (StackSide S T U)) :=
    f₀.map (fun p => (regionSides f.seamOf p).image lowerSide) +
      g₀.map fun p => (regionSides g.seamOf p).image upperSide
  have hFsub : ∀ X ∈ F, X ⊆ W := by
    intro X hX
    rcases Multiset.mem_add.1 hX with hX | hX <;> obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.1 hX <;>
      intro x hx <;> obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
    · exact (memW _).2 (hfQ p hp _ (Finset.mem_filter.1 hy).2)
    · exact (memW _).2 (hgQ p hp _ (Finset.mem_filter.1 hy).2)
  have hFone : ∀ x ∈ W, F.countP (fun X => x ∈ X) = 1 := by
    rintro ⟨m | m, b⟩ hx
    · rw [Multiset.countP_add, Multiset.countP_map, Multiset.countP_map,
        ← Multiset.countP_eq_card_filter, ← Multiset.countP_eq_card_filter]
      have h₁ := hcf (sideAtom f.seamOf (m, b)) ((memW _).1 hx)
      simp [lowerSide, upperSide, regionSides, sideAtom] at h₁ ⊢
      refine Eq.trans ?_ h₁
      refine Multiset.countP_congr rfl fun q _ => propext ?_
      exact Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))
    · rw [Multiset.countP_add, Multiset.countP_map, Multiset.countP_map,
        ← Multiset.countP_eq_card_filter, ← Multiset.countP_eq_card_filter]
      have h₁ := hcg (sideAtom g.seamOf (m, b)) ((memW _).1 hx)
      simp [lowerSide, upperSide, regionSides, sideAtom] at h₁ ⊢
      refine Eq.trans ?_ h₁
      refine Multiset.countP_congr rfl fun q _ => propext ?_
      exact Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))
  have sumW : (f₀.map fun p => (regionSides f.seamOf p).card).sum +
      (g₀.map fun p => (regionSides g.seamOf p).card).sum = W.card := by
    rw [← sum_card_eq_card F id W hFsub hFone, Multiset.map_add, Multiset.sum_add,
      Multiset.map_map, Multiset.map_map]
    simp [Finset.card_image_of_injective _
      (show Function.Injective (lowerSide (S := S) (T := T) (U := U)) from
        Sum.inl_injective.prodMap Function.injective_id), Finset.card_image_of_injective _
      (show Function.Injective (upperSide (S := S) (T := T) (U := U)) from
        Sum.inr_injective.prodMap Function.injective_id)]
  have sumL : (f₀.map fun p =>
        orbitCount [boundaryInterval S T, sideMate f] (regionSides f.seamOf p)).sum +
      (g₀.map fun p =>
        orbitCount [boundaryInterval T U, sideMate g] (regionSides g.seamOf p)).sum =
      orbitCount [stackInterval, stackSideMate f g] W := by
    set l := [stackInterval, stackSideMate f g] with hl
    have e₁ : ∀ p, orbitCount [boundaryInterval S T, sideMate f] (regionSides f.seamOf p) =
        (((regionSides f.seamOf p).image lowerSide).image (orbitSet l)).card := fun p => by
      rw [Finset.image_image, orbitCount]
      refine card_image_eq_card_image fun a b => ?_
      rw [Function.comp_apply, Function.comp_apply, orbitSet_eq_iff, orbitSet_eq_iff]
      refine (eqvGen_step_map_iff (Sum.inl_injective.prodMap Function.injective_id) ?_ ?_).symm
      · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        exact ⟨⟨stackInterval, by simp [hl], fun w => rfl⟩,
          ⟨stackSideMate f g, by simp [hl], fun w => rfl⟩⟩
      · simp only [hl, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        exact ⟨⟨_, .inl rfl, fun w => rfl⟩, ⟨_, .inr rfl, fun w => rfl⟩⟩
    have e₂ : ∀ p, orbitCount [boundaryInterval T U, sideMate g] (regionSides g.seamOf p) =
        (((regionSides g.seamOf p).image upperSide).image (orbitSet l)).card := fun p => by
      rw [Finset.image_image, orbitCount]
      refine card_image_eq_card_image fun a b => ?_
      rw [Function.comp_apply, Function.comp_apply, orbitSet_eq_iff, orbitSet_eq_iff]
      refine (eqvGen_step_map_iff (Sum.inr_injective.prodMap Function.injective_id) ?_ ?_).symm
      · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        exact ⟨⟨stackInterval, by simp [hl], fun w => rfl⟩,
          ⟨stackSideMate f g, by simp [hl], fun w => rfl⟩⟩
      · simp only [hl, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        exact ⟨⟨_, .inl rfl, fun w => rfl⟩, ⟨_, .inr rfl, fun w => rfl⟩⟩
    have hinv : ∀ X ∈ F, ∀ σ ∈ l, ∀ x ∈ X, σ x ∈ X := by
      intro X hX σ hσ x hx
      simp only [hl, List.mem_cons, List.not_mem_nil, or_false] at hσ
      rcases Multiset.mem_add.1 hX with hX | hX <;> obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.1 hX <;>
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx <;> rcases hσ with rfl | rfl
      · exact Finset.mem_image.2 ⟨_, (f.isRegion p (Multiset.mem_of_le hf₀ hp)).1 y hy, rfl⟩
      · refine Finset.mem_image.2 ⟨sideMate f y, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, rfl⟩
        exact (congrArg (fun z => (inr (inr (z, y.2)) : SurfaceAtom _ _ _) ∈ p.boundary)
          (seamOf_mate f y.1)).mpr (Finset.mem_filter.1 hy).2
      · exact Finset.mem_image.2 ⟨_, (g.isRegion p (Multiset.mem_of_le hg₀ hp)).1 y hy, rfl⟩
      · refine Finset.mem_image.2 ⟨sideMate g y, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, rfl⟩
        exact (congrArg (fun z => (inr (inr (z, y.2)) : SurfaceAtom _ _ _) ∈ p.boundary)
          (seamOf_mate g y.1)).mpr (Finset.mem_filter.1 hy).2
    have hinvol : ∀ σ ∈ l, ∀ x, σ (σ x) = x := by
      intro σ hσ x
      simp only [hl, List.mem_cons, List.not_mem_nil, or_false] at hσ
      rcases hσ with rfl | rfl
      · exact stackInterval_stackInterval x
      · exact stackSideMate_stackSideMate f g x
    simp only [e₁, e₂]
    rw [orbitCount, ← sum_card_eq_card F (fun X => X.image (orbitSet l)) _
      (fun X hX => Finset.image_subset_image (hFsub X hX)), Multiset.map_add, Multiset.sum_add,
      Multiset.map_map, Multiset.map_map]
    · rfl
    · intro c hc
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hc
      refine Eq.trans ?_ (hFone x hx)
      refine @Multiset.countP_congr _ _ _ rfl _ _ (_) (_) fun X hX => propext ?_
      refine ⟨fun h => ?_, fun h => Finset.mem_image_of_mem _ h⟩
      obtain ⟨y, hy, hyx⟩ := Finset.mem_image.1 h
      refine orbitSet_subset (fun σ hσ a => ⟨fun ha => ?_, hinv X hX σ hσ a⟩) hy
        (hyx ▸ mem_orbitSet_self)
      simpa [hinvol σ hσ a] using hinv X hX σ hσ _ ha
  -- the boundary curves of the new region
  let A : StackSide S T U → SurfaceAtom S U (f.StackedSeam g) :=
    fun x => inr (inr (stackedSeamAt f g x.1, x.2))
  have hnew : ((Q.comap (outerAtom f g)).boundary.image
      (boundaryCurve (stackedSeamOf f g))).card =
        orbitCount [stackSideMate f g, gluePerm] W + (Φ.card - C.card) := by
    have hc : ∀ a b, boundaryCurve (stackedSeamOf f g) a = boundaryCurve (stackedSeamOf f g) b ↔
        EqvGen (IntervalStep (stackedSeamOf f g)) a b := by
      intro a b
      refine ⟨fun h => ?_, fun h => ?_⟩
      · have : b ∈ boundaryCurve (stackedSeamOf f g) b := by simp [boundaryCurve, EqvGen.refl]
        rw [← h] at this
        simpa [boundaryCurve] using this
      · ext d
        simp only [boundaryCurve, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun hd => .trans _ _ _ (.symm _ _ h) hd, fun hd => .trans _ _ _ h hd⟩
    rw [card_image_classes (A := A) (l := [stackSideMate f g, gluePerm]) (W := W) hc]
    · congr 1
      rw [← Finset.card_sdiff_of_subset (Finset.filter_subset _ _)]
      refine Finset.card_nbij (outerAtom f g) ?_
        ((Function.injective_id.sumMap Sum.inr_injective).injOn) ?_
      · intro a ha
        simp only [Finset.coe_filter, mem_comap_boundary, Set.mem_ofPred_eq] at ha
        refine Finset.mem_sdiff.2 ⟨Finset.mem_filter.2 ⟨ha.1, ?_⟩, ?_⟩
        · rintro ⟨x, hx⟩
          refine ha.2 ⟨x, (Function.injective_id.sumMap Sum.inr_injective : Function.Injective
            (outerAtom f g)) ?_⟩
          exact hx
        · rcases a with a | a <;> exact fun h => Bool.false_ne_true (Finset.mem_filter.1 h).2
      · intro a ha
        obtain ⟨haΦ, haC⟩ := Finset.mem_sdiff.1 ha
        obtain ⟨haQ, hfree⟩ := Finset.mem_filter.1 haΦ
        rcases a with c | c | a
        · exact ⟨inl c, by simp [outerAtom, haQ, A], rfl⟩
        · exact absurd (Finset.mem_filter.2
            ⟨haΦ, (rfl : IsMiddleCircle f g (inr (inl c)) = true)⟩) haC
        · refine ⟨inr a, ?_, rfl⟩
          simp only [Finset.coe_filter, mem_comap_boundary, Set.mem_ofPred_eq]
          refine ⟨haQ, ?_⟩
          rintro ⟨x, hx⟩
          exact hfree ⟨x, congrArg (outerAtom f g) hx⟩
    · rintro a b ⟨x, rfl, rfl⟩
      refine ⟨Prod.map outerMark id x, gluePerm (Prod.map outerMark id x), rfl, ?_,
        .rel _ _ ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), rfl⟩⟩
      rcases x with ⟨m | m, b⟩ <;> rfl
    · intro σ hσ v
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hσ
      rcases hσ with rfl | rfl
      · have : A (stackSideMate f g v) = A v := by
          simp [A, stackSideMate, stackedSeamAt_stackMate]
        rw [this]; exact .refl _
      · rcases v with ⟨(m | m) | (m | m), b⟩
        · exact .rel _ _ ⟨(inl m, b), rfl, rfl⟩
        · have : A (gluePerm (inl (inr m), b)) = A (inl (inr m), b) :=
            congrArg (fun z => inr (inr (z, b))) (stackedSeamAt_otherCopy f g (inl (inr m)))
          rw [this]; exact .refl _
        · have : A (gluePerm (inr (inl m), b)) = A (inr (inl m), b) :=
            congrArg (fun z => inr (inr (z, b))) (stackedSeamAt_otherCopy f g (inr (inl m)))
          rw [this]; exact .refl _
        · exact .rel _ _ ⟨(inr m, b), rfl, rfl⟩
    · exact fun v w h => eqvGen_of_stackSideAtom_eq f g (congrArg (outerAtom f g) h)
    · exact fun v => by simp [memW, A, outerAtom, stackSideAtom]
  have houter : (regionSides (stackedSeamOf f g) (Q.comap (outerAtom f g))).card =
      (W.filter fun x => ¬IsMiddle x).card := by
    rw [e]
    refine Finset.card_nbij (Prod.map outerMark id) ?_
      (((Sum.inl_injective.sumMap Sum.inr_injective).prodMap Function.injective_id).injOn) ?_
    · rintro ⟨m | m, b⟩ hx <;> simp at hx ⊢ <;> exact ⟨hx, id⟩
    · rintro ⟨(m | m) | (m | m), b⟩ hx <;> obtain ⟨hxW, hmid⟩ := Finset.mem_filter.1 hx
      · exact ⟨(inl m, b), Finset.mem_filter.2 ⟨Finset.mem_univ _, hxW⟩, rfl⟩
      · exact absurd trivial hmid
      · exact absurd trivial hmid
      · exact ⟨(inr m, b), Finset.mem_filter.2 ⟨Finset.mem_univ _, hxW⟩, rfl⟩
  -- connectedness
  have hν := hconn (N := StackAtom f g ⊕ Finset (StackSide S T U)) (stackNode f g)
  have νQ : (Q.boundary.image (stackNode f g)).card =
      Φ.card + orbitCount [stackInterval, stackSideMate f g, gluePerm] W := by
    rw [← Finset.filter_union_filter_not_eq
      (fun a => a ∉ Set.range (stackSideAtom f g)) Q.boundary, Finset.image_union,
      Finset.card_union_of_disjoint]
    · congr 1
      · refine Finset.card_image_of_injOn fun a ha b hb h => ?_
        have ha' : ¬∃ v, stackSideAtom f g v = a := (Finset.mem_filter.1 ha).2
        have hb' : ¬∃ v, stackSideAtom f g v = b := (Finset.mem_filter.1 hb).2
        rw [stackNode, dif_neg ha', stackNode, dif_neg hb'] at h
        exact Sum.inl_injective h
      · rw [orbitCount, ← Finset.card_image_of_injective
          (W.image (orbitSet [stackInterval, stackSideMate f g, gluePerm]))
          (Sum.inr_injective (α := StackAtom f g))]
        refine congrArg Finset.card ?_
        ext d
        simp only [Finset.mem_image, Finset.mem_filter, not_not, Finset.image_image,
          Function.comp_apply]
        constructor
        · rintro ⟨_, ⟨hQa, v, rfl⟩, rfl⟩
          exact ⟨v, (memW v).2 hQa, (stackNode_stackSideAtom f g v).symm⟩
        · rintro ⟨v, hv, rfl⟩
          exact ⟨_, ⟨(memW v).1 hv, v, rfl⟩, stackNode_stackSideAtom f g v⟩
    · simp only [Finset.disjoint_left, Finset.mem_image, Finset.mem_filter, not_not]
      rintro _ ⟨a, ⟨-, ha⟩, rfl⟩ ⟨b, ⟨-, v, rfl⟩, h⟩
      rw [stackNode_stackSideAtom, stackNode, dif_neg (show ¬∃ v, stackSideAtom f g v = a from ha)]
        at h
      exact Sum.inl_ne_inr h.symm
  have νf : ∀ p : ComponentData (SurfaceAtom S T f.Seam),
      ((p.map (lowerAtom f g)).boundary.image (stackNode f g)).card ≤
        (p.boundary.image (boundaryCurve f.seamOf)).card := by
    intro p
    rw [map_boundary, Finset.image_image]
    refine Cobordism.card_image_le_of_factors _ fun a b h => ?_
    replace h := boundaryCurve_eq_iff.1 h
    induction h with
    | rel a b h =>
      obtain ⟨x, rfl, rfl⟩ := h
      show stackNode f g (stackSideAtom f g (lowerSide x)) =
        stackNode f g (stackSideAtom f g (lowerSide (boundaryInterval S T x)))
      rw [stackNode_stackSideAtom, stackNode_stackSideAtom]
      exact congrArg inr (orbitSet_apply (σ := stackInterval) (by simp) (lowerSide x)).symm
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  have νg : ∀ p : ComponentData (SurfaceAtom T U g.Seam),
      ((p.map (upperAtom f g)).boundary.image (stackNode f g)).card ≤
        (p.boundary.image (boundaryCurve g.seamOf)).card := by
    intro p
    rw [map_boundary, Finset.image_image]
    refine Cobordism.card_image_le_of_factors _ fun a b h => ?_
    replace h := boundaryCurve_eq_iff.1 h
    induction h with
    | rel a b h =>
      obtain ⟨x, rfl, rfl⟩ := h
      show stackNode f g (stackSideAtom f g (upperSide x)) =
        stackNode f g (stackSideAtom f g (upperSide (boundaryInterval T U x)))
      rw [stackNode_stackSideAtom, stackNode_stackSideAtom]
      exact congrArg inr (orbitSet_apply (σ := stackInterval) (by simp) (upperSide x)).symm
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  have hsumν : ((f₀.map (ComponentData.map (lowerAtom f g)) +
      g₀.map (ComponentData.map (upperAtom f g))).map fun p =>
        (p.boundary.image (stackNode f g)).card).sum ≤
      (f₀.map fun p => (p.boundary.image (boundaryCurve f.seamOf)).card).sum +
        (g₀.map fun p => (p.boundary.image (boundaryCurve g.seamOf)).card).sum := by
    rw [Multiset.map_add, Multiset.sum_add, Multiset.map_map, Multiset.map_map]
    exact Nat.add_le_add (Multiset.sum_map_le_sum_map _ _ fun p _ => νf p)
      (Multiset.sum_map_le_sum_map _ _ fun p _ => νg p)
  -- total degree of the pieces
  have genus : ∀ {A B : DisorientedSmoothing} (Y : DisorientedSurface A B)
      (F : Multiset (ComponentData (SurfaceAtom A B Y.Seam))),
      (∀ p ∈ F, p ∈ Y.regions) → ∃ G : ℕ,
        (F.map ComponentData.degree).sum +
            ((F.map fun p => (regionSides Y.seamOf p).card).sum : ℕ) =
          4 * (2 * (Multiset.card F : ℤ) - 2 * G -
            ((F.map fun p => (p.boundary.image (boundaryCurve Y.seamOf)).card).sum : ℕ)) := by
    intro A B Y F hF
    induction F using Multiset.induction with
    | empty => exact ⟨0, by simp⟩
    | cons p F ih =>
      obtain ⟨G, hG⟩ := ih fun q hq => hF q (Multiset.mem_cons_of_mem hq)
      obtain ⟨-, g', hg'⟩ := Y.isRegion p (hF p (Multiset.mem_cons_self _ _))
      refine ⟨g' + G, ?_⟩
      simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Nat.cast_add,
        Nat.cast_one]
      omega
  obtain ⟨Gf, hGf⟩ := genus f f₀ fun p hp => Multiset.mem_of_le hf₀ hp
  obtain ⟨Gg, hGg⟩ := genus g g₀ fun p hp => Multiset.mem_of_le hg₀ hp
  have hcyc : (f₀.map fun p => (p.boundary.image (boundaryCurve f.seamOf)).card).sum +
      (g₀.map fun p => (p.boundary.image (boundaryCurve g.seamOf)).card).sum =
      orbitCount [stackInterval, stackSideMate f g] W + (Φ.card + C.card) := by
    rw [← sumL, ← sumΦ, funext (card_boundaryCurves f), funext (card_boundaryCurves g),
      Multiset.sum_map_add, Multiset.sum_map_add]
    simp only [free₁, free₂]
    omega
  have hdeg : Q.degree = (f₀.map ComponentData.degree).sum + (g₀.map ComponentData.degree).sum := by
    rw [← hPsum, Cobordism.degree_sum, Multiset.map_add, Multiset.sum_add, Multiset.map_map,
      Multiset.map_map]
    rfl
  have hCle : C.card ≤ Φ.card := Finset.card_filter_le _ _
  rw [νQ, Multiset.card_add, Multiset.card_map, Multiset.card_map] at hν
  refine ⟨(Gf + Gg + g₃ + orbitCount [stackInterval, stackSideMate f g] W + C.card + 1) -
    (Multiset.card f₀ + Multiset.card g₀ +
      orbitCount [stackInterval, stackSideMate f g, gluePerm] W), ?_⟩
  rw [hnew, houter, comap_degree, hdeg]
  omega

end DisorientedSurface

end Canon.ClarkMorrisonWalker
