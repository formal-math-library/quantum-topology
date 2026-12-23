import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.FourTube

/-!
# A circle beside an arc modulo the sphere and four tube relations

Splitting a circle off and capping it is the identity, a born and capped circle is zero, and the
four tube relation writes the identity of the smoothing with one further circle through the
smoothing without it.
-/

namespace Canon.BarNatan

open ComponentData Sum CategoryTheory

variable {n : ℕ} {S T : Smoothing n}

namespace Cobordism

theorem isUndotted_addTube {f : Cobordism S T} (hf : f.IsUndotted) (a b : Atom S T) :
    (f.addTube a b).IsUndotted := by
  intro p hp
  rcases Multiset.mem_cons.1 hp with rfl | hp
  · rw [add_dots, show (bridge a b).dots = 0 from rfl, dots_sum, zero_add]
    refine Multiset.sum_eq_zero fun d hd => ?_
    obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.1 hd
    exact hf q (Multiset.mem_of_mem_filter hq)
  · exact hf p (Multiset.mem_of_mem_filter hp)

theorem isUndotted_capOff (S : Smoothing n) (C : Type) [Fintype C] [DecidableEq C] :
    (capOff S C).IsUndotted := by
  intro p hp
  rcases Multiset.mem_add.1 hp with hp | hp <;> obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.1 hp
  · exact isUndotted_id S q hq
  · obtain ⟨c, -, rfl⟩ := Multiset.mem_map.1 hq
    rfl

theorem isUndotted_cupOn (S : Smoothing n) (C : Type) [Fintype C] [DecidableEq C] :
    (cupOn S C).IsUndotted :=
  flip_dots (isUndotted_capOff S C)

theorem isUndotted_mergeAt (S : Smoothing n) (x : S.Circle ⊕ Fin n) :
    (mergeAt S x).IsUndotted :=
  isUndotted_addTube (isUndotted_capOff S Unit) _ _

theorem isUndotted_splitAt (S : Smoothing n) (x : S.Circle ⊕ Fin n) :
    (splitAt S x).IsUndotted :=
  isUndotted_addTube (isUndotted_cupOn S Unit) _ _

theorem sameComponent_addTube (f : Cobordism S T) (a b : Atom S T) :
    SameComponent (f.addTube a b).components a b :=
  ⟨_, Multiset.mem_cons_self _ _, Finset.mem_union_left _ (by simp [bridge]),
    Finset.mem_union_left _ (by simp [bridge])⟩

theorem sameComponent_id (S : Smoothing n) (c : S.Circle) :
    SameComponent (Cobordism.id S).components (inl c : Atom S S) (inr (inl c)) :=
  ⟨cylinder c, Multiset.mem_add.2 (.inl (Multiset.mem_map_of_mem _ (Finset.mem_univ c))),
    by simp [cylinder], by simp [cylinder]⟩

theorem sameComponent_capOff (S : Smoothing n) (C : Type) [Fintype C] [DecidableEq C]
    (c : S.Circle) :
    SameComponent (capOff S C).components (inl (inl c) : Atom (S.addCircles C) S)
      (inr (inl c)) := by
  obtain ⟨p, hp, h₁, h₂⟩ := sameComponent_id S c
  exact ⟨p.map (atomMap inl id id), Multiset.mem_add.2 (.inl (Multiset.mem_map_of_mem _ hp)),
    Finset.mem_image.2 ⟨_, h₁, rfl⟩, Finset.mem_image.2 ⟨_, h₂, rfl⟩⟩

theorem sameComponent_cupOn (S : Smoothing n) (C : Type) [Fintype C] [DecidableEq C]
    (c : S.Circle) :
    SameComponent (cupOn S C).components (inl c : Atom S (S.addCircles C))
      (inr (inl (inl c))) := by
  obtain ⟨p, hp, h₁, h₂⟩ := sameComponent_capOff S C c
  exact ⟨p.map flipAtom, Multiset.mem_map_of_mem _ hp, Finset.mem_image.2 ⟨_, h₂, rfl⟩,
    Finset.mem_image.2 ⟨_, h₁, rfl⟩⟩

/-- A born circle that is split off and capped is a product. -/
theorem splitAt_comp_capOff (S : Smoothing n) (x : S.Circle ⊕ Fin n) :
    (splitAt S x).comp (capOff S Unit) = Cobordism.id S := by
  refine Cobordism.ext ?_
  let a : Atom S S := Sum.map id inr x
  have ha : (Sum.map id inr x : Atom S (S.addCircles Unit)) = keepIncl a := by
    rcases x with c | i <;> rfl
  have hsplit : (splitAt S x).components = amalgamate (bridge (keepIncl a) (newCircle ()) ::ₘ
      ((Cobordism.id S).components.map (ComponentData.map keepIncl) +
        {⟨{newCircle ()}, 1, 0⟩})) := by
    rw [← ha,
      show ({⟨{newCircle ()}, 1, 0⟩} : Multiset (ComponentData (Atom S (S.addCircles Unit)))) =
        (Finset.univ : Finset Unit).val.map fun c => ⟨{newCircle c}, 1, 0⟩ from rfl,
      ← withDiscs_components, withDiscs_id, (cupOn S Unit).isSeparated.amalgamate_cons]
    rfl
  have hcap : (caps (C := Unit) fun _ => 0).components.map (ComponentData.map pictureIncl) =
      {(⟨{newCircle ()}, 1, 0⟩ : ComponentData (Atom S (S.addCircles Unit)))} :=
    rfl
  rw [fill_components, hsplit, hcap, amalgamate_amalgamate_add,
    show (bridge (keepIncl a) (newCircle ()) ::ₘ ((Cobordism.id S).components.map
        (ComponentData.map keepIncl) + {⟨{newCircle ()}, 1, 0⟩})) + {⟨{newCircle ()}, 1, 0⟩} =
      (bridge (keepIncl a) (newCircle ()) ::ₘ {⟨{newCircle ()}, 1, 0⟩, ⟨{newCircle ()}, 1, 0⟩}) +
        (Cobordism.id S).components.map (ComponentData.map keepIncl) from by
      simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; abel,
    ← amalgamate_amalgamate_add, amalgamate_disc_tube_disc, Multiset.singleton_add, amalgamate,
    Multiset.foldr_cons, ← amalgamate, amalgamate_map keepIncl_injective,
    (Cobordism.id S).isSeparated.amalgamate_eq, map_comap_insertComponent_of_fresh,
    map_comap_keepIncl, comap_keepIncl_singleton, insert_neutral]
  intro y _ hy
  exact not_mem_map_keepIncl _ hy

/-- A born circle that is merged is a product. -/
theorem cupOn_comp_mergeAt (S : Smoothing n) (x : S.Circle ⊕ Fin n) :
    (cupOn S Unit).comp (mergeAt S x) = Cobordism.id S := by
  rw [← flip_flip (mergeAt S x), ← flip_comp, mergeAt_flip, splitAt_comp_capOff, flip_id]

/-- A born and capped circle is a sphere. -/
theorem cupOn_comp_capOff (S : Smoothing n) :
    ((cupOn S Unit).comp (capOff S Unit)).components =
      ⟨∅, 2, 0⟩ ::ₘ (Cobordism.id S).components := by
  have hcap : (caps (C := Unit) fun _ => 0).components.map (ComponentData.map pictureIncl) =
      {(⟨{newCircle ()}, 1, 0⟩ : ComponentData (Atom S (S.addCircles Unit)))} :=
    rfl
  rw [fill_components, ← withDiscs_id, withDiscs_components, hcap,
    show (Finset.univ : Finset Unit).val = {()} from rfl, Multiset.map_singleton, add_assoc,
    add_comm, ← amalgamate_amalgamate_add,
    show ({⟨{newCircle ()}, 1, 0⟩} + {⟨{newCircle ()}, 1, 0⟩} :
        Multiset (ComponentData (Atom S (S.addCircles Unit)))) =
      ⟨{newCircle ()}, 1, 0⟩ ::ₘ {⟨{newCircle ()}, 1, 0⟩} from rfl,
    amalgamate_star _ (fun q hq => by rw [Multiset.mem_singleton] at hq; subst hq; simp)
      fun q hq => by rw [Multiset.mem_singleton] at hq; subst hq; simp [meets_iff],
    Multiset.singleton_add, amalgamate, Multiset.foldr_cons, ← amalgamate,
    amalgamate_map keepIncl_injective, (Cobordism.id S).isSeparated.amalgamate_eq,
    map_comap_insertComponent_of_fresh, map_comap_keepIncl, Multiset.sum_singleton]
  · have hempty : ((⟨{newCircle ()}, 1, 0⟩ : ComponentData (Atom S (S.addCircles Unit))) +
        ⟨{newCircle ()}, 1, 0⟩).comap keepIncl = ⟨∅, 2, 0⟩ := by
      refine ComponentData.ext (Finset.eq_empty_of_forall_notMem fun y hy => ?_) rfl rfl
      simp only [mem_comap_boundary, add_boundary, Finset.union_self, Finset.mem_singleton] at hy
      exact not_mem_range_keepIncl () ⟨y, hy⟩
    rw [hempty, insertComponent, Multiset.filter_eq_nil.2, Multiset.filter_eq_self.2]
    · rfl
    · intro q _; simp [meets_iff]
    · intro q _; simp [meets_iff]
  · intro y _ hy
    exact not_mem_map_keepIncl _ hy

/-- Splitting off at one curve and merging into another adds a tube between the two. -/
theorem splitAt_comp_mergeAt (S : Smoothing n) (x y : S.Circle ⊕ Fin n) :
    (splitAt S x).comp (mergeAt S y) =
      (Cobordism.id S).addTube (Sum.map id inr x) (Sum.map id inr y) := by
  rw [addTube_comp (mergeAt S y) (a' := Sum.map id inr x) (b' := Sum.map id inr y),
    cupOn_comp_mergeAt]
  · rcases x with c | i <;> exact joined_lower _ (sameComponent_self _ _)
  · have h := joined_upper (cupOn S Unit)
      (SameComponent.symm (sameComponent_addTube (capOff S Unit)
        (Sum.elim (inl ∘ inl) (inr ∘ inr) y : Atom (S.addCircles Unit) S) (inl (inr ()))))
    rcases y with c | i
    · exact h.trans (joined_lower _ (sameComponent_cupOn S Unit c).symm)
    · exact h

/-- The product of the smoothing with one further circle is the tube between its two discs. -/
theorem addTube_discs (S : Smoothing n) :
    ((capOff S Unit).comp (cupOn S Unit)).addTube (inl (inr ())) (inr (inl (inr ()))) =
      Cobordism.id (S.addCircles Unit) := by
  refine Cobordism.ext ?_
  rw [sideBySide_id_comp]
  show insertComponent _ (sideBySide (cupOn S Unit) (caps fun _ => 0)).components = _
  let φ : Atom S S → Atom (S.addCircles Unit) (S.addCircles Unit) := atomMap inl inl id
  let bot : ComponentData (Atom (S.addCircles Unit) (S.addCircles Unit)) :=
    ⟨{inl (inr ())}, 1, 0⟩
  let top : ComponentData (Atom (S.addCircles Unit) (S.addCircles Unit)) :=
    ⟨{inr (inl (inr ()))}, 1, 0⟩
  have hF : (sideBySide (cupOn S Unit) (caps fun _ => 0)).components =
      top ::ₘ bot ::ₘ (Cobordism.id S).components.map (ComponentData.map φ) := by
    simp only [sideBySide]
    rw [← withDiscs_id, withDiscs_components]
    simp only [caps, Multiset.map_add, Multiset.map_map]
    rw [show (Finset.univ : Finset Unit).val = {()} from rfl]
    simp only [Multiset.map_singleton, Function.comp_apply, ← Multiset.singleton_add, top, bot]
    rw [show ((Cobordism.id S).components.map fun p =>
        (p.map keepIncl).map
          (atomMap (S := S.addCircles Unit) (T := S.addCircles Unit) inl id id)) =
      (Cobordism.id S).components.map (ComponentData.map φ) from
      Multiset.map_congr rfl fun p _ => by
        rw [ComponentData.map_map]
        congr 1
        funext y
        rcases y with y | y | y <;> rfl]
    simp only [ComponentData.map, Finset.image_singleton]
    abel
  have hid : (Cobordism.id (S.addCircles Unit)).components =
      (⟨{inl (inr ()), inr (inl (inr ()))}, 0, 0⟩ :
        ComponentData (Atom (S.addCircles Unit) (S.addCircles Unit))) ::ₘ
        (Cobordism.id S).components.map (ComponentData.map φ) := by
    simp only [id_components, idComponents, Multiset.map_add, Multiset.map_map]
    rw [show (Finset.univ : Finset (S.Circle ⊕ Unit)).val =
      (Finset.univ : Finset S.Circle).val.map inl + {inr ()} from rfl]
    simp only [Multiset.map_add, Multiset.map_map, Multiset.map_singleton,
      ← Multiset.singleton_add]
    rw [add_right_comm, add_comm]
    congr 2
    · exact Multiset.map_congr rfl fun i _ => ComponentData.ext
        (by simp [curtain, φ, atomMap, show (S.addCircles Unit).arc = S.arc from rfl]) rfl rfl
  have hno : ∀ q ∈ (Cobordism.id S).components.map (ComponentData.map φ),
      ¬Meets (bridge (inl (inr ()) : Atom (S.addCircles Unit) (S.addCircles Unit))
        (inr (inl (inr ())))) q := by
    intro q hq hm
    obtain ⟨p, -, rfl⟩ := Multiset.mem_map.1 hq
    obtain ⟨y, hy, hy'⟩ := meets_iff.1 hm
    obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 hy'
    rcases z with z | z | z <;> simp [bridge, φ, atomMap] at hy
  have htop : Meets (bridge (inl (inr ())) (inr (inl (inr ())))) top :=
    meets_iff.2 ⟨inr (inl (inr ())), by simp [bridge], by simp [top]⟩
  have hbot : Meets (bridge (inl (inr ())) (inr (inl (inr ())))) bot :=
    meets_iff.2 ⟨inl (inr ()), by simp [bridge], by simp [bot]⟩
  rw [hF, hid, insertComponent]
  simp only [Multiset.filter_cons, htop, hbot, if_true, not_true_eq_false, if_false, zero_add,
    Multiset.filter_eq_nil.2 hno, Multiset.filter_eq_self.2 hno]
  congr 1
  refine ComponentData.ext ?_ ?_ ?_
  · ext y; simp [bridge, top, bot]; tauto
  all_goals simp [bridge, top, bot]

end Cobordism

open Cobordism

variable {k : Type*} [CommRing k]

namespace UndottedCob

variable (S : Smoothing n) (x : S.Circle ⊕ Fin n)

/-- Splitting a circle off and capping it is the identity. -/
theorem splitAt_capOff :
    ofCobordism (X := (⟨S⟩ : UndottedCob k n)) (Y := ⟨S.addCircles Unit⟩) (splitAt S x)
        (isUndotted_splitAt S x) ≫
      ofCobordism (Y := (⟨S⟩ : UndottedCob k n)) (capOff S Unit) (isUndotted_capOff S Unit) = 𝟙 _ :=
  (ofCobordism_comp _ _ _ _).trans
    (Subtype.ext (congrArg (localClass _) (splitAt_comp_capOff S x)))

/-- A born circle that is merged is the identity. -/
theorem cupOn_mergeAt :
    ofCobordism (X := (⟨S⟩ : UndottedCob k n)) (Y := ⟨S.addCircles Unit⟩) (cupOn S Unit)
        (isUndotted_cupOn S Unit) ≫
      ofCobordism (Y := (⟨S⟩ : UndottedCob k n)) (mergeAt S x) (isUndotted_mergeAt S x) = 𝟙 _ :=
  (ofCobordism_comp _ _ _ _).trans
    (Subtype.ext (congrArg (localClass _) (cupOn_comp_mergeAt S x)))

/-- A born and capped circle is zero. -/
theorem cupOn_capOff :
    ofCobordism (X := (⟨S⟩ : UndottedCob k n)) (Y := ⟨S.addCircles Unit⟩) (cupOn S Unit)
        (isUndotted_cupOn S Unit) ≫
      ofCobordism (Y := (⟨S⟩ : UndottedCob k n)) (capOff S Unit) (isUndotted_capOff S Unit) = 0 :=
  (ofCobordism_comp _ _ _ _).trans
    (Subtype.ext (localClass_eq_zero_of_sphere _ _ (cupOn_comp_capOff S)))

variable (y : S.Circle ⊕ Fin n)

/-- The identity of a smoothing with one further circle, through the smoothing without it, with the
circle split off at one curve and merged into another. -/
theorem circle_resolution :
    ofCobordism (X := (⟨S.addCircles Unit⟩ : UndottedCob k n)) (Y := ⟨S⟩) (capOff S Unit)
          (isUndotted_capOff S Unit) ≫
        ofCobordism (Y := (⟨S.addCircles Unit⟩ : UndottedCob k n))
          (splitAt S x) (isUndotted_splitAt S x) +
      ofCobordism (X := (⟨S.addCircles Unit⟩ : UndottedCob k n)) (Y := ⟨S⟩) (mergeAt S y)
          (isUndotted_mergeAt S y) ≫
        ofCobordism (Y := (⟨S.addCircles Unit⟩ : UndottedCob k n))
          (cupOn S Unit) (isUndotted_cupOn S Unit) -
      ofCobordism (X := (⟨S.addCircles Unit⟩ : UndottedCob k n)) (Y := ⟨S⟩) (capOff S Unit)
          (isUndotted_capOff S Unit) ≫
        ofCobordism (Y := (⟨S.addCircles Unit⟩ : UndottedCob k n))
          (splitAt S x) (isUndotted_splitAt S x) ≫
        ofCobordism (Y := (⟨S⟩ : UndottedCob k n)) (mergeAt S y) (isUndotted_mergeAt S y) ≫
        ofCobordism (Y := (⟨S.addCircles Unit⟩ : UndottedCob k n))
          (cupOn S Unit) (isUndotted_cupOn S Unit) =
      𝟙 _ := by
  rw [ofCobordism_comp, ofCobordism_comp, ofCobordism_comp, ofCobordism_comp]
  refine Subtype.ext ?_
  show localClass _ _ + localClass _ _ - localClass _ _ = localClass _ (Cobordism.id _)
  let W := (capOff S Unit).comp (cupOn S Unit)
  let lo : S.Circle ⊕ Fin n → Atom (S.addCircles Unit) (S.addCircles Unit) :=
    Sum.elim (inl ∘ inl) (inr ∘ inr)
  let hi : S.Circle ⊕ Fin n → Atom (S.addCircles Unit) (S.addCircles Unit) :=
    Sum.elim (inr ∘ inl ∘ inl) (inr ∘ inr)
  let bot : Atom (S.addCircles Unit) (S.addCircles Unit) := inl (inr ())
  let top : Atom (S.addCircles Unit) (S.addCircles Unit) := inr (inl (inr ()))
  have hcap : ∀ z, (capOff S Unit).comp (splitAt S z) = W.addTube top (lo z) := fun z => by
    rw [addTube_comm top (lo z)]
    refine comp_addTube (capOff S Unit) ?_ (joined_upper _ (sameComponent_self _ _))
    rcases z with c | i
    · exact joined_lower _ (sameComponent_capOff S Unit c).symm
    · exact joined_upper _ (sameComponent_self _ _)
  have hW : W.flip = W := by rw [flip_comp, Cobordism.flip_flip]
  have hlohi : ∀ z, SameComponent W.components (hi z) (lo z) := fun z => by
    rcases z with c | i
    · rw [show W.components = _ from
        congrArg Cobordism.components (sideBySide_id_comp (cupOn S Unit) _)]
      obtain ⟨p, hp, h₁, h₂⟩ := sameComponent_cupOn S Unit c
      exact ⟨p.map (atomMap inl id id), Multiset.mem_add.2 (.inl (Multiset.mem_map_of_mem _ hp)),
        Finset.mem_image.2 ⟨_, h₂, rfl⟩, Finset.mem_image.2 ⟨_, h₁, rfl⟩⟩
    · exact sameComponent_self _ _
  have hmerge : (mergeAt S y).comp (cupOn S Unit) = W.addTube bot (lo y) := by
    rw [← Cobordism.flip_flip ((mergeAt S y).comp (cupOn S Unit)), flip_comp, Cobordism.flip_flip,
      mergeAt_flip, hcap, flip_addTube, hW]
    refine addTube_congr (sameComponent_self _ _) ?_
    rcases y with c | i
    · exact hlohi (inl c)
    · exact hlohi (inr i)
  have hjoin : ∀ z : S.Circle ⊕ Fin n, Joined (capOff S Unit) (cupOn S Unit)
      (upperIncl (Sum.map id inr z)) (outerIncl (lo z)) := fun z => by
    rcases z with c | i
    · exact joined_lower _ (sameComponent_capOff S Unit c).symm
    · exact joined_upper _ (sameComponent_self _ _)
  have hhandle : (capOff S Unit).comp ((splitAt S x).comp ((mergeAt S y).comp (cupOn S Unit))) =
      W.addTube (lo x) (lo y) := by
    rw [← Cobordism.assoc (splitAt S x), splitAt_comp_mergeAt,
      addTube_comp (cupOn S Unit) (a' := Sum.map id inr x) (b' := Sum.map id inr y),
      Cobordism.id_comp]
    · exact comp_addTube _ (hjoin x) (hjoin y)
    · rcases x with c | i <;> exact joined_lower _ (sameComponent_self _ _)
    · rcases y with c | i <;> exact joined_lower _ (sameComponent_self _ _)
  rw [hhandle, hcap, hmerge, ← addTube_discs S]
  have h := localClass_four_tube (k := k) W bot top (lo y) (lo x)
  rw [addTube_comm (lo x) (lo y), add_comm, ← h, add_sub_cancel_right]

end UndottedCob

end Canon.BarNatan
