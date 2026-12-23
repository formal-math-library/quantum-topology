import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Amalgamation

/-!
# Tubes between the boundary curves of a cobordism

A tube attached next to two boundary labels joins their components, or adds a handle if they lie
on one component. Up to moving a foot within its component, tubes commute with stacking. This is
enough to compute every composite that the local proof of invariance needs.
-/

namespace Canon.BarNatan

open ComponentData Sum

section Gluing

variable {A A' : Type*} [DecidableEq A] [DecidableEq A']

/-- A tube with its feet next to two labels. -/
def ComponentData.bridge (a b : A) : ComponentData A :=
  ⟨{a, b}, -2, 0⟩

theorem ComponentData.bridge_comm (a b : A) : bridge a b = bridge b a :=
  ComponentData.ext (Finset.pair_comm a b) rfl rfl

theorem ComponentData.map_bridge (f : A → A') (a b : A) : (bridge a b).map f = bridge (f a) (f b) :=
  ComponentData.ext (by simp [bridge, Finset.image_insert]) rfl rfl

theorem ComponentData.comap_bridge [Fintype A'] {f : A' → A} (hf : Function.Injective f)
    (a b : A') :
    (bridge (f a) (f b)).comap f = bridge a b :=
  ComponentData.ext (by ext; simp [bridge, hf.eq_iff]) rfl rfl

/-- Two labels lie on one member of a family. -/
def SameComponent (F : Multiset (ComponentData A)) (a b : A) : Prop :=
  ∃ q ∈ F, a ∈ q.boundary ∧ b ∈ q.boundary

omit [DecidableEq A] in
theorem SameComponent.symm {F : Multiset (ComponentData A)} {a b : A} (h : SameComponent F a b) :
    SameComponent F b a :=
  let ⟨q, hq, ha, hb⟩ := h; ⟨q, hq, hb, ha⟩

theorem IsSeparated.sameComponent_trans {F : Multiset (ComponentData A)} (hF : IsSeparated F)
    {a b c : A} (h : SameComponent F a b) (h' : SameComponent F b c) : SameComponent F a c := by
  obtain ⟨q, hq, ha, hb⟩ := h
  obtain ⟨r, hr, hb', hc⟩ := h'
  obtain rfl := hF.eq_of_mem hq hr hb hb'
  exact ⟨q, hq, ha, hc⟩

/-- A piece of a glued surface lies in one glued component. -/
theorem sameComponent_amalgamate {X : Multiset (ComponentData A)} {p : ComponentData A} (hp : p ∈ X)
    {a b : A} (ha : a ∈ p.boundary) (hb : b ∈ p.boundary) :
    SameComponent (amalgamate X) a b := by
  obtain ⟨Q, hQ, haQ⟩ := exists_mem_amalgamate_iff.2 ⟨p, hp, ha⟩
  exact ⟨Q, hQ, haQ, mem_boundary_of_share hQ hp ha hb haQ⟩

theorem IsSeparated.amalgamate_cons {F : Multiset (ComponentData A)} (hF : IsSeparated F)
    (p : ComponentData A) : amalgamate (p ::ₘ F) = insertComponent p F := by
  rw [amalgamate, Multiset.foldr_cons, ← amalgamate, hF.amalgamate_eq]

theorem IsSeparated.mem_iff {F : Multiset (ComponentData A)} (hF : IsSeparated F)
    {Q r : ComponentData A}
    (hQ : Q ∈ F) (hr : r ∈ F) {a a' : A} (ha : a ∈ Q.boundary) (ha' : a' ∈ Q.boundary) :
    a ∈ r.boundary ↔ a' ∈ r.boundary :=
  ⟨fun h => hF.eq_of_mem hQ hr ha h ▸ ha', fun h => hF.eq_of_mem hQ hr ha' h ▸ ha⟩

/-- A foot of a tube may be moved within its component. -/
theorem IsSeparated.insertComponent_bridge_congr {F : Multiset (ComponentData A)}
    (hF : IsSeparated F)
    {a a' : A} (h : SameComponent F a a') (b : A) :
    insertComponent (bridge a b) F = insertComponent (bridge a' b) F := by
  obtain ⟨Q, hQ, ha, ha'⟩ := h
  have hm : ∀ r ∈ F, Meets (bridge a b) r ↔ Meets (bridge a' b) r := fun r hr => by
    simp [meets_iff, bridge, hF.mem_iff hQ hr ha ha']
  rw [insertComponent, insertComponent, Multiset.filter_congr hm,
    Multiset.filter_congr (p := fun q => ¬Meets (bridge a b) q) fun r hr => not_congr (hm r hr)]
  congr 1
  refine ComponentData.ext ?_ rfl rfl
  have hQm : Q ∈ F.filter (Meets (bridge a' b)) :=
    Multiset.mem_filter.2 ⟨hQ, meets_iff.2 ⟨a', by simp [bridge], ha'⟩⟩
  have key : ∀ x ∈ Q.boundary, x ∈ (F.filter (Meets (bridge a' b))).sum.boundary := fun x hx =>
    mem_boundary_sum.2 ⟨Q, hQm, hx⟩
  ext x
  simp only [add_boundary, Finset.mem_union, bridge, Finset.mem_insert, Finset.mem_singleton]
  constructor <;> rintro ((rfl | rfl) | hx)
  exacts [.inr (key _ ha), .inl (.inr rfl), .inr hx, .inr (key _ ha'), .inl (.inr rfl), .inr hx]

/-- A foot of a tube glued onto pieces may be moved within a glued component. -/
theorem amalgamate_bridge_congr {X : Multiset (ComponentData A)} {a a' b b' : A}
    (ha : SameComponent (amalgamate X) a a') (hb : SameComponent (amalgamate X) b b') :
    amalgamate (bridge a b ::ₘ X) = amalgamate (bridge a' b' ::ₘ X) := by
  have e : ∀ p, amalgamate (p ::ₘ X) = insertComponent p (amalgamate X) := fun p => by
    rw [amalgamate, Multiset.foldr_cons]; rfl
  rw [e, e, (isSeparated_amalgamate X).insertComponent_bridge_congr ha, bridge_comm,
    (isSeparated_amalgamate X).insertComponent_bridge_congr hb, bridge_comm]

end Gluing

variable {n : ℕ} {S T U : Smoothing n}

/-- A union of whole boundary curves contains the curve of each of its ends. -/
theorem closureUnder_subset_walls {p : ComponentData (Atom S T)} (hp : p.IsSurface) {i : Fin n}
    (hi : i ∈ walls p) : closureUnder S.arc T.arc i ⊆ walls p := by
  intro j hj
  rw [mem_closureUnder_iff S.arc.injective T.arc.injective] at hj
  suffices ∀ x y, generatedSetoid S.arc T.arc x y →
      (x ∈ walls p ↔ y ∈ walls p) from (this _ _ hj).1 hi
  intro x y h
  induction h with
  | rel x y h =>
    rcases h with rfl | rfl
    · exact ⟨fun hx => (hp.1 x hx).1, fun hy => by simpa [S.arc_arc] using (hp.1 _ hy).1⟩
    · exact ⟨fun hx => (hp.1 x hx).2, fun hy => by simpa [T.arc_arc] using (hp.1 _ hy).2⟩
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

namespace Cobordism

variable (f : Cobordism S T)

/-- Every label lies on one component. -/
theorem exists_mem_component (a : Atom S T) : ∃ p ∈ f.components, a ∈ p.boundary :=
  Multiset.countP_pos.1 (by rw [f.countP_eq_one a]; exact Nat.one_pos)

theorem sameComponent_self (a : Atom S T) : SameComponent f.components a a :=
  let ⟨p, hp, ha⟩ := f.exists_mem_component a; ⟨p, hp, ha, ha⟩

theorem filter_mem_eq {p : ComponentData (Atom S T)} (hp : p ∈ f.components) {a : Atom S T}
    (ha : a ∈ p.boundary) : f.components.filter (fun q => a ∈ q.boundary) = {p} := by
  have h := f.countP_eq_one a
  rw [Multiset.countP_eq_card_filter, Multiset.card_eq_one] at h
  obtain ⟨q, hq⟩ := h
  have hm : p ∈ f.components.filter fun q => a ∈ q.boundary := Multiset.mem_filter.2 ⟨hp, ha⟩
  rw [hq, Multiset.mem_singleton] at hm
  rw [hq, hm]

theorem isSurface_insert_bridge (a b : Atom S T) {q : ComponentData (Atom S T)}
    (hq : q ∈ insertComponent (bridge a b) f.components) : q.IsSurface := by
  classical
  rw [insertComponent, Multiset.mem_cons] at hq
  rcases hq with rfl | hq
  swap
  · exact f.isSurface q (Multiset.mem_of_mem_filter hq)
  obtain ⟨P, hP, haP⟩ := f.exists_mem_component a
  obtain ⟨R, hR, hbR⟩ := f.exists_mem_component b
  have hsum : (f.components.filter (Meets (bridge a b))).sum = if P = R then P else P + R := by
    rw [Multiset.filter_congr (q := fun q => a ∈ q.boundary ∨ b ∈ q.boundary)
      fun q _ => by simp [meets_iff, bridge]]
    have h := Multiset.filter_add_filter (fun q : ComponentData (Atom S T) => a ∈ q.boundary)
      (fun q => b ∈ q.boundary) f.components
    rw [f.filter_mem_eq hP haP, f.filter_mem_eq hR hbR, ← Multiset.filter_filter,
      f.filter_mem_eq hR hbR, Multiset.filter_singleton] at h
    split_ifs with e
    · subst e
      rw [if_pos haP] at h
      rw [← add_right_cancel h, Multiset.sum_singleton]
    · rw [if_neg fun haR => e (f.isSeparated.eq_of_mem hP hR haP haR),
        Multiset.empty_eq_zero, add_zero] at h
      rw [← h, Multiset.sum_add, Multiset.sum_singleton, Multiset.sum_singleton]
  rw [hsum]
  obtain ⟨hcP, gP, hgP⟩ := f.isSurface P hP
  obtain ⟨hcR, gR, hgR⟩ := f.isSurface R hR
  split_ifs with e
  · subst e
    have hb : (bridge a b + P).boundary = P.boundary :=
      Finset.union_eq_right.2 (Finset.insert_subset haP (Finset.singleton_subset_iff.2 hbR))
    have hw : walls (bridge a b + P) = walls P := by simp only [walls, hb]
    refine ⟨hw ▸ hcP, gP + 1, ?_⟩
    simp only [boundaryCircles, hw, hb] at hgP ⊢
    rw [add_degree, show (bridge a b).degree = -2 from rfl]
    push_cast at hgP ⊢
    linarith
  · have hb : (bridge a b + (P + R)).boundary = P.boundary ∪ R.boundary :=
      Finset.union_eq_right.2 (Finset.insert_subset (Finset.mem_union_left _ haP)
        (Finset.singleton_subset_iff.2 (Finset.mem_union_right _ hbR)))
    have hd : Disjoint P.boundary R.boundary := Finset.disjoint_left.2 fun x hx hx' =>
      e (f.isSeparated.eq_of_mem hP hR hx hx')
    have hw : walls (bridge a b + (P + R)) = walls P ∪ walls R := by
      simp only [walls, hb]; ext; simp
    have hdw : Disjoint (walls P) (walls R) := by
      simp only [walls, Finset.disjoint_left, Finset.mem_toRight]
      exact fun i hi hi' => Finset.disjoint_left.1 hd hi hi'
    refine ⟨fun i hi => ?_, gP + gR, ?_⟩
    · rw [hw, Finset.mem_union] at hi ⊢
      simp only [Finset.mem_union]
      rcases hi with hi | hi
      exacts [⟨.inl (hcP i hi).1, .inl (hcP i hi).2⟩, ⟨.inr (hcR i hi).1, .inr (hcR i hi).2⟩]
    · have hl : (P.boundary ∪ R.boundary).toLeft.card =
          P.boundary.toLeft.card + R.boundary.toLeft.card := by
        rw [← Finset.card_union_of_disjoint]
        · congr 1; ext; simp
        · exact Finset.disjoint_left.2 fun x hx hx' =>
            Finset.disjoint_left.1 hd (Finset.mem_toLeft.1 hx) (Finset.mem_toLeft.1 hx')
      have hr : (P.boundary ∪ R.boundary).toRight.toLeft.card =
          P.boundary.toRight.toLeft.card + R.boundary.toRight.toLeft.card := by
        rw [← Finset.card_union_of_disjoint]
        · congr 1; ext; simp
        · refine Finset.disjoint_left.2 fun x hx hx' => ?_
          simp only [Finset.mem_toLeft, Finset.mem_toRight] at hx hx'
          exact Finset.disjoint_left.1 hd hx hx'
      have hc : ((walls P ∪ walls R).image (closureUnder S.arc T.arc)).card =
          ((walls P).image (closureUnder S.arc T.arc)).card +
            ((walls R).image (closureUnder S.arc T.arc)).card := by
        rw [Finset.image_union, Finset.card_union_of_disjoint]
        simp only [Finset.disjoint_left, Finset.mem_image]
        rintro _ ⟨i, hi, rfl⟩ ⟨j, hj, e'⟩
        have hji : j ∈ closureUnder S.arc T.arc i :=
          e' ▸ (mem_closureUnder_iff S.arc.injective T.arc.injective).2 (.refl j)
        exact Finset.disjoint_left.1 hdw (closureUnder_subset_walls (f.isSurface P hP) hi hji) hj
      simp only [boundaryCircles, hw, hb, hl, hr, hc,
        Finset.card_union_of_disjoint hdw] at hgP hgR ⊢
      rw [add_degree, add_degree, show (bridge a b).degree = -2 from rfl]
      push_cast at hgP hgR ⊢
      linarith

/-- Attach a tube next to two labels. -/
def addTube (a b : Atom S T) : Cobordism S T where
  components := insertComponent (bridge a b) f.components
  countP_eq_one x := by
    rw [← f.isSeparated.amalgamate_cons]
    refine countP_amalgamate ?_
    obtain ⟨p, hp, hx⟩ := f.exists_mem_component x
    exact ⟨p, Multiset.mem_cons_of_mem hp, hx⟩
  isSurface _ := f.isSurface_insert_bridge a b

variable {f}

theorem addTube_comm (a b : Atom S T) : f.addTube a b = f.addTube b a :=
  Cobordism.ext (congrArg (insertComponent · f.components) (bridge_comm a b))

theorem addTube_congr {a a' b b' : Atom S T} (ha : SameComponent f.components a a')
    (hb : SameComponent f.components b b') : f.addTube a b = f.addTube a' b' :=
  Cobordism.ext <| by
    show insertComponent (bridge a b) f.components = insertComponent (bridge a' b') f.components
    rw [f.isSeparated.insertComponent_bridge_congr ha, bridge_comm,
      f.isSeparated.insertComponent_bridge_congr hb, bridge_comm]

/-- The pieces of a stack of two cobordisms. -/
def stack (f : Cobordism S T) (g : Cobordism T U) :
    Multiset (ComponentData (S.Circle ⊕ (T.Circle ⊕ (U.Circle ⊕ Fin n)))) :=
  f.components.map (ComponentData.map lowerIncl) + g.components.map (ComponentData.map upperIncl)

/-- Two labels of a stack lie on one component of the glued surface. -/
def Joined (f : Cobordism S T) (g : Cobordism T U)
    (a b : S.Circle ⊕ (T.Circle ⊕ (U.Circle ⊕ Fin n))) : Prop :=
  SameComponent (amalgamate (stack f g)) a b

theorem Joined.symm {g : Cobordism T U} {a b : S.Circle ⊕ (T.Circle ⊕ (U.Circle ⊕ Fin n))}
    (h : Joined f g a b) : Joined f g b a :=
  SameComponent.symm h

theorem Joined.trans {g : Cobordism T U} {a b c : S.Circle ⊕ (T.Circle ⊕ (U.Circle ⊕ Fin n))}
    (h : Joined f g a b) (h' : Joined f g b c) : Joined f g a c :=
  (isSeparated_amalgamate _).sameComponent_trans h h'

theorem joined_lower (g : Cobordism T U) {a b : Atom S T}
    (h : SameComponent f.components a b) : Joined f g (lowerIncl a) (lowerIncl b) := by
  obtain ⟨p, hp, ha, hb⟩ := h
  exact sameComponent_amalgamate (Multiset.mem_add.2 (.inl (Multiset.mem_map_of_mem _ hp)))
    (Finset.mem_image_of_mem _ ha) (Finset.mem_image_of_mem _ hb)

theorem joined_upper (f : Cobordism S T) {g : Cobordism T U} {a b : Atom T U}
    (h : SameComponent g.components a b) : Joined f g (upperIncl a) (upperIncl b) := by
  obtain ⟨p, hp, ha, hb⟩ := h
  exact sameComponent_amalgamate (Multiset.mem_add.2 (.inr (Multiset.mem_map_of_mem _ hp)))
    (Finset.mem_image_of_mem _ ha) (Finset.mem_image_of_mem _ hb)

theorem outerIncl_injective :
    Function.Injective (outerIncl : Atom S U → S.Circle ⊕ (T.Circle ⊕ (U.Circle ⊕ Fin n))) :=
  Function.injective_id.sumMap Sum.inr_injective

/-- A tube on outer labels may be attached before or after forgetting the middle. -/
theorem comp_addTube_eq (g : Cobordism T U) (a b : Atom S U) :
    ((f.comp g).addTube a b).components =
      (amalgamate (bridge (outerIncl a) (outerIncl b) ::ₘ stack f g)).map
        (ComponentData.comap outerIncl) := by
  show insertComponent (bridge a b) (f.comp g).components = _
  rw [← (f.comp g).isSeparated.amalgamate_cons, ← Multiset.singleton_add, add_comm,
    ← Multiset.singleton_add (bridge (outerIncl (T := T) a) (outerIncl b)),
    add_comm {bridge (outerIncl (T := T) a) _}]
  rw [← amalgamate_map_comap_add outerIncl (stack f g)]
  · rw [Multiset.map_singleton, comap_bridge outerIncl_injective]
    rfl
  · simp only [Multiset.mem_singleton, forall_eq]
    intro x hx
    simp only [bridge, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> exact ⟨_, rfl⟩

/-- A tube on the lower cobordism becomes a tube on the stack. -/
theorem addTube_comp {a b : Atom S T} (g : Cobordism T U) {a' b' : Atom S U}
    (ha : Joined f g (lowerIncl a) (outerIncl a'))
    (hb : Joined f g (lowerIncl b) (outerIncl b')) :
    (f.addTube a b).comp g = (f.comp g).addTube a' b' := by
  refine Cobordism.ext ?_
  rw [comp_components, comp_addTube_eq, ← amalgamate_bridge_congr ha hb, compComponents]
  have e : (f.addTube a b).components.map (ComponentData.map (lowerIncl (U := U))) =
      amalgamate ((bridge a b ::ₘ f.components).map (ComponentData.map (lowerIncl (U := U)))) := by
    rw [amalgamate_map lowerIncl_injective, f.isSeparated.amalgamate_cons]
    rfl
  rw [e, amalgamate_amalgamate_add, Multiset.map_cons, map_bridge, Multiset.cons_add]
  rfl

/-- A tube on the upper cobordism becomes a tube on the stack. -/
theorem comp_addTube {g : Cobordism T U} (f : Cobordism S T) {a b : Atom T U} {a' b' : Atom S U}
    (ha : Joined f g (upperIncl a) (outerIncl a'))
    (hb : Joined f g (upperIncl b) (outerIncl b')) :
    f.comp (g.addTube a b) = (f.comp g).addTube a' b' := by
  refine Cobordism.ext ?_
  rw [comp_components, comp_addTube_eq, ← amalgamate_bridge_congr ha hb, compComponents]
  have e : (g.addTube a b).components.map (ComponentData.map (upperIncl (S := S))) =
      amalgamate ((bridge a b ::ₘ g.components).map (ComponentData.map (upperIncl (S := S)))) := by
    rw [amalgamate_map upperIncl_injective, g.isSeparated.amalgamate_cons]
    rfl
  rw [e, add_comm, amalgamate_amalgamate_add, Multiset.map_cons, map_bridge, Multiset.cons_add,
    add_comm]
  rfl

end Cobordism

end Canon.BarNatan
