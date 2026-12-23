import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.CircleSurgery
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Filling
import Canon.Other.Proofs.LinkHomology.BarNatan.Undotted

/-!
# The sphere and four tube relations on cobordisms

A sphere component kills a cobordism, and of the tubes between four places on a cobordism the
first and second plus the third and fourth are the first and third plus the second and fourth.
-/

namespace Canon.BarNatan

open ComponentData Sum

section Gluing

variable {A A' : Type*} [DecidableEq A] [DecidableEq A']

/-- Gluing keeps the total. -/
theorem sum_amalgamate (X : Multiset (ComponentData A)) : (amalgamate X).sum = X.sum := by
  induction X using Multiset.induction with
  | empty => rfl
  | cons p X ih =>
    rw [amalgamate, Multiset.foldr_cons, ← amalgamate, insertComponent, Multiset.sum_cons,
      Multiset.sum_cons, ← ih, add_assoc, ← Multiset.sum_add, Multiset.filter_add_not]

/-- Pieces that all meet one of them form one component. -/
theorem amalgamate_star (p : ComponentData A) {Y : Multiset (ComponentData A)}
    (hne : ∀ q ∈ Y, q.boundary.Nonempty) (h : ∀ q ∈ Y, Meets p q) :
    amalgamate (p ::ₘ Y) = {p + Y.sum} := by
  have hall : ∀ Q ∈ amalgamate Y, Meets p Q := by
    intro Q hQ
    obtain ⟨a, ha⟩ := nonempty_of_mem_amalgamate hne hQ
    obtain ⟨q, hq, haq⟩ := exists_mem_amalgamate_iff.1 ⟨Q, hQ, ha⟩
    obtain ⟨x, hxp, hxq⟩ := meets_iff.1 (h q hq)
    exact meets_iff.2 ⟨x, hxp, mem_boundary_of_share hQ hq haq hxq ha⟩
  rw [amalgamate, Multiset.foldr_cons, ← amalgamate, insertComponent,
    Multiset.filter_eq_self.2 hall, sum_amalgamate,
    Multiset.filter_eq_nil.2 fun Q hQ => not_not.2 (hall Q hQ)]
  rfl

theorem exists_mem_insertComponent {p : ComponentData A} {F : Multiset (ComponentData A)}
    {r : ComponentData A}
    (hr : r ∈ insertComponent p F) {a : A} (ha : a ∈ r.boundary) :
    a ∈ p.boundary ∨ ∃ q ∈ F, a ∈ q.boundary := by
  rw [insertComponent, Multiset.mem_cons] at hr
  rcases hr with rfl | hr
  · rcases Finset.mem_union.1 ha with ha | ha
    · exact .inl ha
    · obtain ⟨q, hq, haq⟩ := mem_boundary_sum.1 ha
      exact .inr ⟨q, Multiset.mem_of_mem_filter hq, haq⟩
  · exact .inr ⟨r, Multiset.mem_of_mem_filter hr, ha⟩

/-- Forgetting labels commutes with gluing a piece whose forgotten labels are new. -/
theorem map_comap_insertComponent_of_fresh [Fintype A'] (f : A' → A) {p : ComponentData A}
    {F : Multiset (ComponentData A)}
    (h : ∀ a ∈ p.boundary, a ∉ Set.range f → ∀ r ∈ F, a ∉ r.boundary) :
    (insertComponent p F).map (comap f) = insertComponent (p.comap f) (F.map (comap f)) := by
  have hm : ∀ r ∈ F, Meets (p.comap f) (r.comap f) ↔ Meets p r := by
    intro r hr
    simp only [meets_iff, mem_comap_boundary]
    refine ⟨fun ⟨a, ha, hb⟩ => ⟨f a, ha, hb⟩, fun ⟨a, ha, hb⟩ => ?_⟩
    by_cases hr' : a ∈ Set.range f
    · obtain ⟨c, rfl⟩ := hr'
      exact ⟨c, ha, hb⟩
    · exact absurd hb (h a ha hr' r hr)
  simp only [insertComponent, Multiset.map_cons, comap_add, comap_sum, Multiset.filter_map,
    Function.comp_def]
  have e₁ : F.filter (fun r => Meets (p.comap f) (r.comap f)) = F.filter (Meets p) :=
    Multiset.filter_congr hm
  have e₂ : F.filter (fun r => ¬Meets (p.comap f) (r.comap f)) =
      F.filter fun r => ¬Meets p r :=
    Multiset.filter_congr fun r hr => not_congr (hm r hr)
  simp only [e₁, e₂]

end Gluing

variable {n : ℕ} {S T : Smoothing n} {C : Type} [Fintype C] [DecidableEq C]

namespace Cobordism

/-- A piece without degree and dots at one label changes nothing. -/
theorem insert_neutral (f : Cobordism S T) (a : Atom S T) :
    insertComponent ⟨{a}, 0, 0⟩ f.components = f.components := by
  have hc : f.components.countP (Meets ⟨{a}, 0, 0⟩) = 1 :=
    (Multiset.countP_congr rfl fun r _ => by simp [meets_iff]).trans (f.countP_eq_one a)
  rw [insertComponent_eq_map hc]
  conv_rhs => rw [← Multiset.map_id' f.components]
  refine Multiset.map_congr rfl fun r _ => ?_
  split_ifs with h
  · obtain ⟨x, hx, hr⟩ := meets_iff.1 h
    rw [Finset.mem_singleton] at hx
    subst hx
    exact ComponentData.ext (Finset.union_eq_right.2 (Finset.singleton_subset_iff.2 hr))
      (zero_add _)
      (zero_add _)
  · rfl

/-- The label of a further target circle. -/
abbrev newCircle (c : C) : Atom S (T.addCircles C) :=
  inr (inl (inr c))

theorem not_mem_range_keepIncl (c : C) :
    (newCircle c : Atom S (T.addCircles C)) ∉ Set.range keepIncl := by
  rintro ⟨x, hx⟩
  rcases x with x | x | x <;> simp [keepIncl] at hx

/-- A cobordism with discs born on further circles. -/
abbrev withDiscs (g : Cobordism S T) (C : Type) [Fintype C] [DecidableEq C] :
    Cobordism S (T.addCircles C) :=
  (sideBySide g.flip (caps fun _ => 0)).flip

theorem withDiscs_components (g : Cobordism S T) :
    (withDiscs g C).components = g.components.map (ComponentData.map keepIncl) +
      (Finset.univ : Finset C).val.map fun c => ⟨{newCircle c}, 1, 0⟩ := by
  simp only [flip_components, sideBySide, caps, Multiset.map_add, Multiset.map_map]
  congr 1
  · refine Multiset.map_congr rfl fun p _ => ?_
    simp only [Function.comp_apply, ComponentData.map_map]
    congr 1
    funext x
    rcases x with x | x | x <;> rfl

theorem withDiscs_id (S : Smoothing n) :
    withDiscs (Cobordism.id S) C = cupOn S C := by
  simp only [withDiscs, flip_id]

/-- A disc, a tube and a disc make a piece without degree. -/
theorem amalgamate_disc_tube_disc (a : Atom S (T.addCircles C)) (c : C) :
    amalgamate (bridge a (newCircle c) ::ₘ
      {⟨{newCircle c}, 1, 0⟩, ⟨{newCircle c}, 1, 0⟩}) =
      {(⟨{a, newCircle c}, 0, 0⟩ : ComponentData (Atom S (T.addCircles C)))} := by
  rw [amalgamate_star]
  · refine congrArg ({·}) (ComponentData.ext ?_ ?_ ?_) <;>
      simp [bridge, Multiset.insert_eq_cons]
  all_goals
    intro q hq
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton, or_self] at hq
    subst hq
  exacts [⟨_, Finset.mem_singleton_self _⟩,
    meets_iff.2 ⟨newCircle c, by simp [bridge], Finset.mem_singleton_self _⟩]

theorem comap_keepIncl_singleton (a : Atom S T) (c : C) :
    (⟨{keepIncl a, newCircle c}, 0, 0⟩ : ComponentData (Atom S (T.addCircles C))).comap keepIncl =
      ⟨{a}, 0, 0⟩ := by
  refine ComponentData.ext (Finset.ext fun x => ?_) rfl rfl
  simp only [mem_comap_boundary, Finset.mem_insert, Finset.mem_singleton,
    keepIncl_injective.eq_iff]
  exact or_iff_left fun e => not_mem_range_keepIncl c ⟨x, e⟩

theorem not_mem_map_keepIncl (g : Cobordism S T) {a : Atom S (T.addCircles C)}
    (ha : a ∉ Set.range keepIncl) :
    ∀ r ∈ g.components.map (ComponentData.map keepIncl), a ∉ r.boundary := by
  rintro _ hr har
  obtain ⟨q, -, rfl⟩ := Multiset.mem_map.1 hr
  obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 har
  exact ha ⟨x, rfl⟩

theorem map_comap_keepIncl (g : Cobordism S T) :
    (g.components.map (ComponentData.map (keepIncl (C := C)))).map (ComponentData.comap keepIncl) =
      g.components := by
  rw [Multiset.map_map]
  conv_rhs => rw [← Multiset.map_id' g.components]
  exact Multiset.map_congr rfl fun p _ => comap_map _ keepIncl_injective

/-- The pieces of a cobordism with punctures at four places. -/
def puncturePieces (g : Cobordism S T) (a : Fin 4 → Atom S T) :
    Multiset (ComponentData (Atom S (T.addCircles (Fin 4)))) :=
  bridge (keepIncl (a 0)) (newCircle 0) ::ₘ bridge (keepIncl (a 1)) (newCircle 1) ::ₘ
    bridge (keepIncl (a 2)) (newCircle 2) ::ₘ bridge (keepIncl (a 3)) (newCircle 3) ::ₘ
      (withDiscs g (Fin 4)).components

/-- A cobordism punctured at four places. -/
def puncture (g : Cobordism S T) (a : Fin 4 → Atom S T) : Cobordism S (T.addCircles (Fin 4)) :=
  ((((withDiscs g (Fin 4)).addTube (keepIncl (a 3)) (newCircle 3)).addTube
    (keepIncl (a 2)) (newCircle 2)).addTube (keepIncl (a 1)) (newCircle 1)).addTube
      (keepIncl (a 0)) (newCircle 0)

theorem puncture_components (g : Cobordism S T) (a : Fin 4 → Atom S T) :
    (puncture g a).components = amalgamate (puncturePieces g a) := by
  rw [puncturePieces, amalgamate, Multiset.foldr_cons, Multiset.foldr_cons, Multiset.foldr_cons,
    Multiset.foldr_cons, ← amalgamate, (withDiscs g (Fin 4)).isSeparated.amalgamate_eq]
  rfl

/-- Filling the punctures with a tube and two discs leaves a tube. -/
theorem puncture_fill (g : Cobordism S T) (a : Fin 4 → Atom S T)
    {i j k l : Fin 4} (hu : ({i, j, k, l} : Finset (Fin 4)) = Finset.univ)
    (hd : [i, j, k, l].Nodup)
    (P : Cobordism (Smoothing.ofCircles (Fin 4)) Smoothing.empty)
    (hP : P.components = ⟨{inl i, inl j}, 0, 0⟩ ::ₘ ⟨{inl k}, 1, 0⟩ ::ₘ {⟨{inl l}, 1, 0⟩}) :
    (puncture g a).comp (sideBySide (Cobordism.id T) P) = g.addTube (a i) (a j) := by
  refine Cobordism.ext ?_
  rw [fill_components, puncture_components, amalgamate_amalgamate_add, puncturePieces,
    withDiscs_components, hP]
  set G := g.components.map (ComponentData.map (keepIncl (C := Fin 4))) with hG
  let disc : Fin 4 → ComponentData (Atom S (T.addCircles (Fin 4))) := fun c => ⟨{newCircle c}, 1, 0⟩
  let spoke : Fin 4 → ComponentData (Atom S (T.addCircles (Fin 4))) := fun c =>
    bridge (keepIncl (a c)) (newCircle c)
  let pipe : ComponentData (Atom S (T.addCircles (Fin 4))) := ⟨{newCircle i, newCircle j}, 0, 0⟩
  let M₁ := pipe ::ₘ {spoke i, disc i, spoke j, disc j}
  let M₂ := spoke k ::ₘ {disc k, disc k}
  let M₃ := spoke l ::ₘ {disc l, disc l}
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true, not_false_eq_true] at hd
  have huv : (Finset.univ : Finset (Fin 4)).val = i ::ₘ j ::ₘ k ::ₘ {l} := by
    rw [← hu, Finset.insert_val_of_notMem, Finset.insert_val_of_notMem,
      Finset.insert_val_of_notMem, Finset.singleton_val] <;> simp [hd]
  have hall : ∀ {β : Type} (φ : Fin 4 → β),
      φ 0 ::ₘ φ 1 ::ₘ φ 2 ::ₘ {φ 3} = φ i ::ₘ φ j ::ₘ φ k ::ₘ {φ l} := fun φ => by
    have := congrArg (Multiset.map φ)
      ((show (Finset.univ : Finset (Fin 4)).val = 0 ::ₘ 1 ::ₘ 2 ::ₘ {3} from by
        decide).symm.trans huv)
    simpa using this
  have hX : spoke 0 ::ₘ spoke 1 ::ₘ spoke 2 ::ₘ spoke 3 ::ₘ
        (G + (Finset.univ : Finset (Fin 4)).val.map disc) +
      (⟨{inl i, inl j}, 0, 0⟩ ::ₘ ⟨{inl k}, 1, 0⟩ ::ₘ
        ({⟨{inl l}, 1, 0⟩} : Multiset (ComponentData _))).map (ComponentData.map pictureIncl) =
      M₁ + M₂ + M₃ + G := by
    rw [huv]
    have hs := hall spoke
    simp only [← Multiset.singleton_add, Multiset.insert_eq_cons, M₁, M₂, M₃,
      Multiset.map_add, Multiset.map_singleton] at hs ⊢
    rw [show ∀ (p q r u : Multiset (ComponentData (Atom S (T.addCircles (Fin 4))))) x,
      p + (q + (r + (u + x))) = (p + (q + (r + u))) + x from fun _ _ _ _ _ => by abel, hs]
    simp only [map, pictureIncl, pipe, disc, Finset.image_insert, Finset.image_singleton,
      Sum.elim_inl]
    abel
  rw [hX, show amalgamate (M₁ + M₂ + M₃ + G) =
    amalgamate (amalgamate M₁ + amalgamate M₂ + amalgamate M₃ + G) by
      have e : ∀ U V W : Multiset (ComponentData (Atom S (T.addCircles (Fin 4)))),
          amalgamate (U + (amalgamate V + W)) = amalgamate (U + (V + W)) := fun U V W => by
        rw [add_left_comm, amalgamate_amalgamate_add, add_left_comm]
      rw [add_assoc (amalgamate M₁ + amalgamate M₂), add_assoc (amalgamate M₁),
        amalgamate_amalgamate_add, e, ← add_assoc M₁ M₂, e, ← add_assoc]]
  have h₁ : amalgamate M₁ =
      {(⟨{keepIncl (a i), keepIncl (a j), newCircle i, newCircle j}, -2, 0⟩ :
        ComponentData (Atom S (T.addCircles (Fin 4))))} := by
    rw [amalgamate_star]
    · refine congrArg ({·}) (ComponentData.ext ?_ ?_ ?_)
      · ext x; simp [pipe, spoke, disc, bridge, Multiset.insert_eq_cons]; tauto
      all_goals simp [pipe, spoke, disc, bridge, Multiset.insert_eq_cons]
    all_goals
      intro q hq
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hq
      rcases hq with rfl | rfl | rfl | rfl
    exacts [⟨newCircle i, by simp [spoke, bridge]⟩, ⟨newCircle i, Finset.mem_singleton_self _⟩,
      ⟨newCircle j, by simp [spoke, bridge]⟩, ⟨newCircle j, Finset.mem_singleton_self _⟩,
      meets_iff.2 ⟨newCircle i, by simp [pipe], by simp [spoke, bridge]⟩,
      meets_iff.2 ⟨newCircle i, by simp [pipe], Finset.mem_singleton_self _⟩,
      meets_iff.2 ⟨newCircle j, by simp [pipe], by simp [spoke, bridge]⟩,
      meets_iff.2 ⟨newCircle j, by simp [pipe], Finset.mem_singleton_self _⟩]
  rw [h₁, amalgamate_disc_tube_disc, amalgamate_disc_tube_disc]
  simp only [Multiset.singleton_add, Multiset.cons_add]
  rw [amalgamate, Multiset.foldr_cons, Multiset.foldr_cons, Multiset.foldr_cons, ← amalgamate]
  have hsep : amalgamate G = G := by
    rw [hG, amalgamate_map keepIncl_injective, g.isSeparated.amalgamate_eq]
  have hnotG : ∀ c : Fin 4, ∀ r ∈ G, newCircle c ∉ r.boundary := fun c =>
    not_mem_map_keepIncl g (not_mem_range_keepIncl c)
  rw [hsep, map_comap_insertComponent_of_fresh, map_comap_insertComponent_of_fresh,
    map_comap_insertComponent_of_fresh, hG, map_comap_keepIncl, comap_keepIncl_singleton,
    comap_keepIncl_singleton, insert_neutral, insert_neutral]
  · show insertComponent _ _ = insertComponent _ _
    congr 1
    refine ComponentData.ext (Finset.ext fun x => ?_) rfl rfl
    simp only [mem_comap_boundary, Finset.mem_insert, Finset.mem_singleton, bridge,
      keepIncl_injective.eq_iff]
    have h₀ : ∀ c : Fin 4, keepIncl x ≠ newCircle c := fun c e =>
      not_mem_range_keepIncl c ⟨x, e⟩
    simp [h₀]
  all_goals
    intro x hx hnr r hr hxr
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  · rcases hx with rfl | rfl
    exacts [hnr ⟨_, rfl⟩, hnotG l r hr hxr]
  · rcases hx with rfl | rfl
    · exact hnr ⟨_, rfl⟩
    · rcases exists_mem_insertComponent hr hxr with h | ⟨q, hq, h⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton] at h
        rcases h with h | h
        · exact hnr ⟨_, h.symm⟩
        · simp [hd] at h
      · exact hnotG k q hq h
  · rcases exists_mem_insertComponent hr hxr with h | ⟨q, hq, h⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at h
      rcases hx with rfl | rfl | rfl | rfl <;> first
        | exact hnr ⟨_, rfl⟩
        | (rcases h with h | h <;> first | exact hnr ⟨_, h.symm⟩ | simp [hd] at h)
    · rcases exists_mem_insertComponent hq h with h | ⟨q', hq', h⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton] at h
        rcases hx with rfl | rfl | rfl | rfl <;> first
          | exact hnr ⟨_, rfl⟩
          | (rcases h with h | h <;> first | exact hnr ⟨_, h.symm⟩ | simp [hd] at h)
      · rcases hx with rfl | rfl | rfl | rfl <;> first
          | exact hnr ⟨_, rfl⟩
          | exact hnotG _ q' hq' h

end Cobordism

open Cobordism

variable {k : Type*} [CommRing k]

/-- The four tube relation at four places on a cobordism. -/
theorem localClass_four_tube (g : Cobordism S T) (a b c d : Atom S T) :
    localClass (localRelations k) (g.addTube a b) + localClass (localRelations k) (g.addTube c d) =
      localClass (localRelations k) (g.addTube a c) +
        localClass (localRelations k) (g.addTube b d) := by
  have key : ∀ {i j : Fin 4} (h : i ≠ j) {k l : Fin 4},
      ({i, j, k, l} : Finset (Fin 4)) = Finset.univ → [i, j, k, l].Nodup →
      (({i, j} : Finset (Fin 4))ᶜ).val = k ::ₘ {l} →
      (puncture g ![a, b, c, d]).comp (sideBySide (Cobordism.id T) (Cobordism.tube i j h)) =
        g.addTube (![a, b, c, d] i) (![a, b, c, d] j) := fun h _ _ hu hd hc =>
    puncture_fill g _ hu hd _ (by
      simp only [Cobordism.tube]
      simp only [hc, Multiset.map_cons, Multiset.map_singleton])
  have h := glueLocal_mem (R := localRelations k)
    (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
    (puncture g ![a, b, c, d])
  simp only [glueLocal, Finsupp.mapDomain_sub, Finsupp.mapDomain_add, Finsupp.mapDomain_single,
    key (by decide : (0 : Fin 4) ≠ 1) (k := 2) (l := 3) (by decide) (by decide) (by decide),
    key (by decide : (2 : Fin 4) ≠ 3) (k := 0) (l := 1) (by decide) (by decide) (by decide),
    key (by decide : (0 : Fin 4) ≠ 2) (k := 1) (l := 3) (by decide) (by decide) (by decide),
    key (by decide : (1 : Fin 4) ≠ 3) (k := 0) (l := 2) (by decide) (by decide) (by decide)] at h
  rw [localClass, localClass, localClass, localClass, ← Submodule.Quotient.mk_add,
    ← Submodule.Quotient.mk_add, Submodule.Quotient.eq, ← sub_sub]
  exact h

/-- A cobordism with a sphere among its components is zero. -/
theorem localClass_eq_zero_of_sphere (f g : Cobordism S T)
    (h : g.components = ⟨∅, 2, 0⟩ ::ₘ f.components) :
    localClass (localRelations k) g = 0 := by
  refine (Submodule.Quotient.mk_eq_zero _).2 ?_
  have hm := glueLocal_mem (R := localRelations k)
    (r := ⟨0, Finsupp.single (closedSurface 0 0) (1 : k)⟩) (Set.mem_insert _ _)
    (withDiscs f (Fin 0))
  rw [glueLocal, Finsupp.mapDomain_single] at hm
  suffices e : g = (withDiscs f (Fin 0)).comp
      (sideBySide (Cobordism.id T) (closedSurface 0 0)) by rwa [e]
  refine Cobordism.ext ?_
  rw [h, fill_components, withDiscs_components, show (Finset.univ : Finset (Fin 0)).val = 0 from
    rfl, Multiset.map_zero, add_zero]
  simp only [closedSurface, Multiset.map_singleton]
  rw [add_comm, Multiset.singleton_add, amalgamate, Multiset.foldr_cons, ← amalgamate,
    amalgamate_map keepIncl_injective, f.isSeparated.amalgamate_eq,
    map_comap_insertComponent_of_fresh, map_comap_keepIncl, insertComponent,
    Multiset.filter_eq_nil.2, Multiset.filter_eq_self.2]
  · refine congrArg (· ::ₘ f.components) (ComponentData.ext ?_ ?_ ?_)
    · ext x; simp
    all_goals simp
  · intro q _; simp [meets_iff]
  · intro q _; simp [meets_iff]
  · simp

end Canon.BarNatan
