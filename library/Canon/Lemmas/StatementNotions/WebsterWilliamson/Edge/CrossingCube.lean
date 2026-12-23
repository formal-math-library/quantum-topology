import Canon.Lemmas.StatementNotions.WebsterWilliamson.Edge.IteratedCone

/-!
# The cube of the crossings of a braid

Every index has two functors with maps `τ : A ⟶ 𝟭` and `η : 𝟭 ⟶ C`. A positive crossing is the edge
`τ` of a cube, and a negative crossing is the edge `η`. The cube is applied to the first member of a
family of objects `Λ`, and then a functor `H` with a family of parameters. If these families absorb
the functors, then a vertex is the value of `H` for the positive crossings outside the vertex at the
member of `Λ` for the negative crossings in the vertex.

## Main definitions and results

* `StatementNotions.WebsterWilliamson.Edge.crossingLetter`: the edges.
* `StatementNotions.WebsterWilliamson.Edge.exists_crossingCube_iso`: the vertices.
-/

universe v u

open CategoryTheory Limits Opposite

noncomputable section

namespace StatementNotions.WebsterWilliamson.Edge

variable {D : Type u} [Category.{v} D] {ι : Type*} {A C : ι → D ⥤ D}

section Letters

/-- The letter of a crossing: the part with support for a positive one, the restriction for a
negative one. -/
def crossingLetter (τ : ∀ c, A c ⟶ 𝟭 D) (η : ∀ c, 𝟭 D ⟶ C c) : ι × Bool → Letter D
  | (c, true) => { source := A c, target := 𝟭 D, edge := τ c, shift := 0 }
  | (c, false) => { source := 𝟭 D, target := C c, edge := η c, shift := -1 }

variable {α : Type*} {f : ι × Bool → α} (M : List (ι × Bool))

/-- The crossing with a given place. -/
def place (i : Fin (M.map f).length) : ι × Bool := M.get (i.cast (M.length_map f))

/-- The positive crossings that do not belong to a vertex. -/
def supportSet (T : Finset (Fin (M.map f).length)) : Set ι := {c | ∃ i ∉ T, place M i = (c, true)}

/-- The negative crossings that belong to a vertex. -/
def restrictionSet (T : Finset (Fin (M.map f).length)) : Set ι :=
  {c | ∃ i ∈ T, place M i = (c, false)}

/-- The vertex of the positive crossings. -/
def centre : Finset (Fin (M.map f).length) := Finset.univ.filter fun i ↦ (place M i).2

variable {M} {x : ι × Bool}

theorem mem_centre {i : Fin (M.map f).length} : i ∈ centre M ↔ (place M i).2 = true := by
  simp [centre]

theorem mem_tail {m : ℕ} {T : Finset (Fin (m + 1))} {i : Fin m} : i ∈ tail.obj T ↔ i.succ ∈ T := by
  simp [tail, Monotone.functor]

theorem mem_head {m : ℕ} {T : Finset (Fin (m + 1))} : head.obj T = true ↔ 0 ∈ T :=
  decide_eq_true_iff

theorem mem_restrictionSet_cons {T : Finset (Fin ((x :: M).map f).length)} {c : ι} :
    c ∈ restrictionSet (x :: M) T ↔
      (head.obj T = true ∧ x = (c, false)) ∨ c ∈ restrictionSet (f := f) M (tail.obj T) := by
  constructor
  · rintro ⟨i, hi, h⟩
    induction i using Fin.cases with
    | zero => exact .inl ⟨mem_head.2 hi, h⟩
    | succ i => exact .inr ⟨i, mem_tail.2 hi, h⟩
  · rintro (⟨h, h'⟩ | ⟨i, hi, h⟩)
    · exact ⟨(0 : Fin (_ + 1)), mem_head.1 h, h'⟩
    · exact ⟨i.succ, mem_tail.1 hi, h⟩

theorem mem_supportSet_cons {T : Finset (Fin ((x :: M).map f).length)} {c : ι} :
    c ∈ supportSet (x :: M) T ↔
      (head.obj T = false ∧ x = (c, true)) ∨ c ∈ supportSet (f := f) M (tail.obj T) := by
  rw [← Bool.not_eq_true, mem_head]
  constructor
  · rintro ⟨i, hi, h⟩
    induction i using Fin.cases with
    | zero => exact .inl ⟨hi, h⟩
    | succ i => exact .inr ⟨i, fun h' ↦ hi (mem_tail.1 h'), h⟩
  · rintro (⟨h, h'⟩ | ⟨i, hi, h⟩)
    · exact ⟨(0 : Fin (_ + 1)), h, h'⟩
    · exact ⟨i.succ, fun h' ↦ hi (mem_tail.2 h'), h⟩

theorem place_mem (i : Fin (M.map f).length) : place M i ∈ M := M.get_mem _

theorem restrictionSet_eq_empty (hM : ∀ x ∈ M, x.2 = true) (T : Finset (Fin (M.map f).length)) :
    restrictionSet M T = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ ⟨i, _, h⟩ ↦
    Bool.false_ne_true ((congrArg Prod.snd h).symm.trans (hM _ (place_mem i)))

end Letters

section Squares

variable {X Y Z W : D} {a : X ⟶ Y} {b : Y ⟶ W} {c : X ⟶ Z} {d : Z ⟶ W}

theorem isIso_of_square (h : a ≫ b = c ≫ d) (ha : IsIso a) (hc : IsIso c) (hd : IsIso d) :
    IsIso b := by
  have : IsIso (a ≫ b) := h ▸ IsIso.comp_isIso
  exact IsIso.of_isIso_comp_left a b

theorem isIso_of_square' (h : a ≫ b = c ≫ d) (hb : IsIso b) (hc : IsIso c) (hd : IsIso d) :
    IsIso a := by
  have : IsIso (a ≫ b) := h ▸ IsIso.comp_isIso
  exact IsIso.of_isIso_comp_right a b

end Squares

section Vertices

variable (τ : ∀ c, A c ⟶ 𝟭 D) (η : ∀ c, 𝟭 D ⟶ C c) {Λ : Set ι ⥤ D}

/-- A vertex does not change along a map of the family that adds negative crossings of the vertex.
-/
theorem isIso_vertex_map (h₁ : ∀ c Z, c ∈ Z → IsIso ((η c).app (Λ.obj Z)))
    (h₂ : ∀ c Z, IsIso ((C c).map (Λ.map (homOfLE (Set.subset_insert c Z)))))
    {M : List (ι × Bool)} (hM : M.Pairwise fun x y ↦ x.2 = true → y.2 = true)
    (T : Finset (Fin (M.map (crossingLetter τ η)).length)) {Z Z' : Set ι} (h : Z ≤ Z')
    (h' : Z' ⊆ Z ∪ restrictionSet M T) :
    IsIso (((vertex (M.map (crossingLetter τ η))).obj T).map (Λ.map (homOfLE h))) := by
  have key {Y Y' : Set ι} (h : Y ≤ Y') (h' : Y' ⊆ Y) : IsIso (Λ.map (homOfLE h)) :=
    have := isIso_homOfLE (h.antisymm h')
    inferInstance
  induction M generalizing Z Z' with
  | nil =>
    have := key h fun c hc ↦ (h' hc).resolve_right fun ⟨i, _⟩ ↦ i.elim0
    infer_instance
  | cons x M ih =>
    obtain ⟨c, _ | _⟩ := x
    · obtain ⟨-, hM⟩ := List.pairwise_cons.1 hM
      let V := (vertex (M.map (crossingLetter τ η))).obj (tail.obj T)
      change IsIso (V.map (((crossingLetter τ η (c, false)).side.obj (head.obj T)).map
        (Λ.map (homOfLE h))))
      cases hT : head.obj T with
      | false =>
        refine ih hM _ h fun d hd ↦ (h' hd).imp_right fun hd ↦ ?_
        exact (mem_restrictionSet_cons.1 hd).resolve_left fun ⟨e, _⟩ ↦ by simp [hT] at e
      | true =>
        change IsIso (V.map ((C c).map (Λ.map (homOfLE h))))
        let g := Λ.map (homOfLE (Set.insert_subset_insert h : insert c Z ≤ insert c Z'))
        have hg : IsIso (V.map g) := ih hM _ _ fun d hd ↦ by
          obtain rfl | hd := hd
          · exact .inl (Set.mem_insert _ _)
          · obtain hd | hd := h' hd
            · exact .inl (Set.mem_insert_of_mem _ hd)
            · obtain ⟨-, hd⟩ | hd := mem_restrictionSet_cons.1 hd
              · exact .inl (.inl (congrArg Prod.fst hd).symm)
              · exact .inr hd
        have := h₁ c (insert c Z) (Set.mem_insert _ _)
        have := h₁ c (insert c Z') (Set.mem_insert _ _)
        have := h₂ c Z
        have := h₂ c Z'
        have e₁ : (η c).app _ ≫ (C c).map g = g ≫ (η c).app _ := ((η c).naturality g).symm
        have e₂ : (C c).map (Λ.map (homOfLE h)) ≫
            (C c).map (Λ.map (homOfLE (Set.subset_insert c Z'))) =
              (C c).map (Λ.map (homOfLE (Set.subset_insert c Z))) ≫ (C c).map g := by
          rw [← (C c).map_comp, ← (C c).map_comp, ← Λ.map_comp, ← Λ.map_comp]
          rfl
        have i : IsIso (V.map ((C c).map g)) :=
          isIso_of_square (by rw [← V.map_comp, e₁, V.map_comp]) inferInstance hg inferInstance
        exact isIso_of_square' (by rw [← V.map_comp, e₂, V.map_comp]) inferInstance inferInstance i
    · have := key h fun c hc ↦ (h' hc).resolve_right fun h ↦ by
        rw [restrictionSet_eq_empty] at h
        · exact h
        · simpa using (List.pairwise_cons.1 hM).1
      infer_instance

/-- A vertex with all negative crossings in the index of the family does not change, if negative
crossings leave the vertex. -/
theorem isIso_vertex_map_app (h₁ : ∀ c Z, c ∈ Z → IsIso ((η c).app (Λ.obj Z)))
    {M : List (ι × Bool)} (hM : M.Pairwise fun x y ↦ x.2 = true → y.2 = true)
    {U T : Finset (Fin (M.map (crossingLetter τ η)).length)} (h : U ≤ T)
    (h' : ∀ i ∈ T, (place M i).2 = true → i ∈ U) {Z : Set ι} (hZ : restrictionSet M T ⊆ Z) :
    IsIso (((vertex (M.map (crossingLetter τ η))).map (homOfLE h)).app (Λ.obj Z)) := by
  induction M with
  | nil => exact inferInstanceAs (IsIso (𝟙 _))
  | cons x M ih =>
    obtain ⟨hM', hM''⟩ := List.pairwise_cons.1 hM
    obtain ⟨c, _ | _⟩ := x
    · let l := crossingLetter τ η (c, false)
      let V := vertex (M.map (crossingLetter τ η))
      have hc (h : head.obj T = true) : IsIso ((η c).app (Λ.obj Z)) :=
        h₁ c Z (hZ (mem_restrictionSet_cons.2 (.inl ⟨h, rfl⟩)))
      have i₁ : IsIso ((V.map (tail.map (homOfLE h))).app (Λ.obj Z)) :=
        ih hM'' (tail.map (homOfLE h)).le (fun i hi hi' ↦ mem_tail.2 (h' _ (mem_tail.1 hi) hi'))
          fun d hd ↦ hZ (mem_restrictionSet_cons.2 (.inr hd))
      change IsIso ((V.map (tail.map (homOfLE h))).app ((l.side.obj (head.obj U)).obj (Λ.obj Z)) ≫
        (V.obj (tail.obj T)).map ((l.side.map (head.map (homOfLE h))).app (Λ.obj Z)))
      generalize tail.map (homOfLE h) = t at *
      generalize head.map (homOfLE h) = t' at *
      generalize head.obj U = a at *
      generalize head.obj T = b at *
      cases a <;> cases b
      · obtain rfl : t' = 𝟙 _ := Subsingleton.elim _ _
        rw [l.side.map_id]
        exact IsIso.comp_isIso' i₁ inferInstance
      · have := hc rfl
        exact IsIso.comp_isIso' i₁ (inferInstanceAs
          (IsIso ((V.obj (tail.obj T)).map ((η c).app (Λ.obj Z)))))
      · exact absurd t'.le (by decide)
      · obtain rfl : t' = 𝟙 _ := Subsingleton.elim _ _
        have := hc rfl
        rw [l.side.map_id]
        exact IsIso.comp_isIso' ((NatTrans.isIso_app_iff_of_iso _ (asIso ((η c).app _))).1 i₁)
          inferInstance
    · obtain rfl : U = T := h.antisymm fun i hi ↦ h' i hi (by
        obtain h | h := List.mem_cons.1 (place_mem i)
        · rw [h]
        · exact hM' _ h rfl)
      have := isIso_homOfLE (rfl : U = U)
      infer_instance

variable {τ η}

/-- The vertex with the positive crossings applies no functor. -/
theorem nonempty_vertex_iso {M : List (ι × Bool)}
    {T : Finset (Fin (M.map (crossingLetter τ η)).length)}
    (hT : ∀ i, i ∈ T ↔ (place M i).2 = true) :
    Nonempty ((vertex (M.map (crossingLetter τ η))).obj T ≅ 𝟭 D) := by
  induction M with
  | nil => exact ⟨Iso.refl _⟩
  | cons x M ih =>
    obtain ⟨e⟩ := ih (T := tail.obj T) fun i ↦ mem_tail.trans (hT i.succ)
    have hx : head.obj T = x.2 := Bool.eq_iff_iff.2 (mem_head.trans (hT (0 : Fin (_ + 1))))
    have e' : Nonempty ((crossingLetter τ η x).side.obj (head.obj T) ≅ 𝟭 D) := by
      rw [hx]
      obtain ⟨c, _ | _⟩ := x <;> exact ⟨Iso.refl _⟩
    obtain ⟨e'⟩ := e'
    exact ⟨Functor.isoWhiskerRight e' _ ≪≫ e⟩

variable {V : Type*} [Category* V] {H : (Set ι)ᵒᵖ ⥤ D ⥤ V}

/-- The functor with all positive crossings outside a vertex in its index does not change, if these
crossings enter the vertex. -/
theorem isIso_map_vertex_map
    (h₂ : ∀ c Z E, c ∈ Z → IsIso ((H.obj (op Z)).map ((τ c).app E)))
    {M : List (ι × Bool)} {U T : Finset (Fin (M.map (crossingLetter τ η)).length)} (h : U ≤ T)
    (hT : ∀ i, i ∈ T ↔ (place M i).2 = true) {Z : Set ι} (hZ : supportSet M U ⊆ Z) (E : D) :
    IsIso ((H.obj (op Z)).map (((vertex (M.map (crossingLetter τ η))).map (homOfLE h)).app E)) := by
  induction M generalizing E with
  | nil => exact inferInstanceAs (IsIso ((H.obj (op Z)).map (𝟙 _)))
  | cons x M ih =>
    let l := crossingLetter τ η x
    let V := vertex (M.map (crossingLetter τ η))
    have hT' : ∀ i, i ∈ tail.obj T ↔ (place M i).2 = true := fun i ↦ mem_tail.trans (hT i.succ)
    obtain ⟨e⟩ := nonempty_vertex_iso hT'
    have i₁ (E : D) : IsIso ((H.obj (op Z)).map ((V.map (tail.map (homOfLE h))).app E)) :=
      ih (tail.map (homOfLE h)).le hT' (fun d hd ↦ hZ (mem_supportSet_cons.2 (.inr hd))) E
    have i₂ : IsIso ((H.obj (op Z)).map ((l.side.map (head.map (homOfLE h))).app E)) := by
      have hx : head.obj T = x.2 := Bool.eq_iff_iff.2 (mem_head.trans (hT (0 : Fin (_ + 1))))
      have hc (hU : head.obj U = false) {c} (hc : x = (c, true)) :=
        h₂ c Z E (hZ (mem_supportSet_cons.2 (.inl ⟨hU, hc⟩)))
      generalize head.map (homOfLE h) = t at *
      generalize head.obj U = a at *
      generalize head.obj T = b at *
      subst hx
      by_cases ha : a = x.2
      · subst ha
        obtain rfl : t = 𝟙 _ := Subsingleton.elim _ _
        rw [l.side.map_id]
        infer_instance
      · obtain ⟨c, _ | _⟩ := x
        · exact absurd (Bool.eq_false_of_le_false t.le) ha
        · obtain rfl := Bool.eq_false_of_not_eq_true ha
          exact hc rfl rfl
    have i₃ : IsIso ((H.obj (op Z)).map ((V.obj (tail.obj T)).map
        ((l.side.map (head.map (homOfLE h))).app E))) :=
      (NatIso.isIso_map_iff (Functor.isoWhiskerRight e (H.obj (op Z))) _).2 i₂
    change IsIso ((H.obj (op Z)).map ((V.map (tail.map (homOfLE h))).app _ ≫
      (V.obj (tail.obj T)).map ((l.side.map (head.map (homOfLE h))).app E)))
    rw [Functor.map_comp]
    exact IsIso.comp_isIso' (i₁ _) i₃

theorem map_app_comp {X₁ X₂ X₂' X₃ : (Set ι)ᵒᵖ} (a : X₁ ⟶ X₂) (b : X₂ ⟶ X₃) (a' : X₁ ⟶ X₂')
    (b' : X₂' ⟶ X₃) (E : D) :
    (H.map a).app E ≫ (H.map b).app E = (H.map a').app E ≫ (H.map b').app E := by
  rw [← NatTrans.comp_app, ← NatTrans.comp_app, ← H.map_comp, ← H.map_comp]
  rfl

theorem isIso_map_app_of_subset_insert
    (h₁ : ∀ c Z E, IsIso ((H.map (homOfLE (Set.subset_insert c Z)).op).app ((A c).obj E)))
    {c : ι} {Z Z' : Set ι} (h : Z ≤ Z') (h' : Z' ⊆ insert c Z) (E : D) :
    IsIso ((H.map (homOfLE h).op).app ((A c).obj E)) := by
  have e : insert c Z = insert c Z' :=
    (Set.insert_subset_insert h).antisymm (Set.insert_subset (Set.mem_insert _ _) h')
  have i₁ := isIso_homOfLE e
  have i₂ := h₁ c Z E
  have i₃ := h₁ c Z' E
  exact isIso_of_square (map_app_comp _ _ (homOfLE e.le).op (homOfLE (Set.subset_insert c Z)).op _)
    i₃ inferInstance i₂

/-- The functor at a vertex does not change, if positive crossings outside the vertex are added to
its index. -/
theorem isIso_map_app_vertex
    (h₁ : ∀ c Z E, IsIso ((H.map (homOfLE (Set.subset_insert c Z)).op).app ((A c).obj E)))
    (h₂ : ∀ c Z E, c ∈ Z → IsIso ((H.obj (op Z)).map ((τ c).app E)))
    {M : List (ι × Bool)} {U T : Finset (Fin (M.map (crossingLetter τ η)).length)} (h : U ≤ T)
    (hT : ∀ i, i ∈ T ↔ (place M i).2 = true) {Z Z' : Set ι} (hZ : Z ≤ Z')
    (hZ' : Z' ⊆ Z ∪ supportSet M U) (E : D) :
    IsIso ((H.map (homOfLE hZ).op).app (((vertex (M.map (crossingLetter τ η))).obj U).obj E)) := by
  have key {Y Y' : Set ι} (h : Y ≤ Y') (h' : Y' ⊆ Y) : IsIso (homOfLE h) :=
    isIso_homOfLE (h.antisymm h')
  induction M generalizing E Z Z' with
  | nil =>
    have := key hZ fun c hc ↦ (hZ' hc).resolve_right fun ⟨i, _⟩ ↦ i.elim0
    infer_instance
  | cons x M ih =>
    let l := crossingLetter τ η x
    let V := vertex (M.map (crossingLetter τ η))
    have hT' : ∀ i, i ∈ tail.obj T ↔ (place M i).2 = true := fun i ↦ mem_tail.trans (hT i.succ)
    have h' := (tail.map (homOfLE h)).le
    obtain ⟨e⟩ := nonempty_vertex_iso hT'
    let s : Set ι := supportSet M (tail.obj U)
    let E' := (l.side.obj (head.obj U)).obj E
    have hs : Z ∪ s ≤ Z' ∪ s := Set.union_subset_union_left s hZ
    have i₀ : IsIso ((H.map (homOfLE hs).op).app E') := by
      by_cases hx : head.obj U = false ∧ x.2 = true
      · obtain ⟨c, _⟩ := x
        obtain ⟨hU, rfl⟩ := hx
        have hE : E' = (A c).obj E := by
          change (l.side.obj (head.obj U)).obj E = _
          rw [hU]
          rfl
        rw [hE]
        refine isIso_map_app_of_subset_insert h₁ hs (Set.union_subset (fun d hd ↦ ?_)
          (Set.subset_union_right.trans (Set.subset_insert _ _))) E
        obtain hd | hd := hZ' hd
        · exact .inr (.inl hd)
        · obtain ⟨-, hd⟩ | hd := mem_supportSet_cons.1 hd
          · exact .inl (congrArg Prod.fst hd).symm
          · exact .inr (.inr hd)
      · have := key hs (Set.union_subset (fun d hd ↦ (hZ' hd).imp_right fun hd ↦
          (mem_supportSet_cons.1 hd).resolve_left fun h ↦ hx (h.imp_right fun h ↦ by rw [h]))
            Set.subset_union_right)
        infer_instance
    have i₁ : IsIso ((H.map (homOfLE hs).op).app ((V.obj (tail.obj T)).obj E')) :=
      (NatTrans.isIso_app_iff_of_iso _ (e.app E')).2 i₀
    have i₂ : IsIso ((H.map (homOfLE hs).op).app ((V.obj (tail.obj U)).obj E')) := by
      have j₁ := isIso_map_vertex_map h₂ h' hT' (Set.subset_union_right (s := Z)) E'
      have j₂ := isIso_map_vertex_map h₂ h' hT' (Set.subset_union_right (s := Z')) E'
      exact isIso_of_square' ((H.map (homOfLE hs).op).naturality _).symm j₁ j₂ i₁
    have i₃ := ih h' hT' (Set.subset_union_left (s := Z) (t := s)) le_rfl E'
    have i₄ := ih h' hT' (Set.subset_union_left (s := Z') (t := s)) le_rfl E'
    exact isIso_of_square (map_app_comp _ (homOfLE hZ).op _ _ _) i₄ i₂ i₃

end Vertices

section Natural

variable {J P V : Type*} [Category* J] [Category* P] [Category* V] {Ψ : P ⥤ V}

variable (Ψ) in
/-- Two functors to an ordered set become isomorphic, in a way that is compatible with all
endomorphisms, after a functor to another category. -/
def Agree (α β : J ⥤ P) : Prop :=
  ∃ e : α ⋙ Ψ ≅ β ⋙ Ψ, ∀ t : Ψ ⟶ Ψ,
    Functor.whiskerLeft α t ≫ e.hom = e.hom ≫ Functor.whiskerLeft β t

theorem Agree.of_isIso [Quiver.IsThin P] {α β : J ⥤ P}
    (h : ∀ T, ∃ f : α.obj T ⟶ β.obj T, IsIso (Ψ.map f)) : Agree Ψ α β := by
  choose f hf using h
  refine ⟨NatIso.ofComponents (fun T ↦ asIso (Ψ.map (f T))) fun g ↦ ?_, fun t ↦ ?_⟩
  · change Ψ.map _ ≫ Ψ.map _ = Ψ.map _ ≫ Ψ.map _
    rw [← Ψ.map_comp, ← Ψ.map_comp, Subsingleton.elim (α.map g ≫ f _) (f _ ≫ β.map g)]
  · ext T
    exact (t.naturality (f T)).symm

theorem Agree.symm {α β : J ⥤ P} (h : Agree Ψ α β) : Agree Ψ β α := by
  obtain ⟨e, he⟩ := h
  exact ⟨e.symm, fun t ↦ by
    rw [Iso.symm_hom, Iso.eq_inv_comp, ← Category.assoc, ← he, Category.assoc, e.hom_inv_id,
      Category.comp_id]⟩

theorem Agree.trans {α β γ : J ⥤ P} (h : Agree Ψ α β) (h' : Agree Ψ β γ) : Agree Ψ α γ := by
  obtain ⟨e, he⟩ := h
  obtain ⟨e', he'⟩ := h'
  exact ⟨e ≪≫ e', fun t ↦ by simp [reassoc_of% (he t), he']⟩

end Natural

section Comparison

variable {α : Type*} {f : ι × Bool → α} (M : List (ι × Bool))

/-- The positive crossings outside a vertex, as a functor. -/
def crossingSupport : Finset (Fin (M.map f).length) ⥤ (Set ι)ᵒᵖ where
  obj T := op (supportSet M T)
  map g := (homOfLE fun _ ⟨i, hi, h⟩ ↦ ⟨i, fun h' ↦ hi (g.le h'), h⟩).op

/-- The negative crossings in a vertex, as a functor. -/
def crossingRestriction : Finset (Fin (M.map f).length) ⥤ Set ι where
  obj T := restrictionSet M T
  map g := homOfLE fun _ ⟨i, hi, h⟩ ↦ ⟨i, g.le hi, h⟩

variable {τ : ∀ c, A c ⟶ 𝟭 D} {η : ∀ c, 𝟭 D ⟶ C c} {Λ : Set ι ⥤ D} {V : Type*} [Category* V]
  {H : (Set ι)ᵒᵖ ⥤ D ⥤ V}

/-- **The cube of the crossings of a braid.** The functor `H` at a vertex is its value for the
positive crossings outside the vertex at the member of the family for the negative crossings in the
vertex. This is compatible with all endomorphisms of `H`. -/
theorem exists_crossingCube_iso
    (h₁ : ∀ c Z E, IsIso ((H.map (homOfLE (Set.subset_insert c Z)).op).app ((A c).obj E)))
    (h₂ : ∀ c Z E, c ∈ Z → IsIso ((H.obj (op Z)).map ((τ c).app E)))
    (h₃ : ∀ c Z, c ∈ Z → IsIso ((η c).app (Λ.obj Z)))
    (h₄ : ∀ c Z, IsIso ((C c).map (Λ.map (homOfLE (Set.subset_insert c Z)))))
    (hM : M.Pairwise fun x y ↦ x.2 = true → y.2 = true) :
    ∃ e : (vertex (M.map (crossingLetter τ η))).flip.obj (Λ.obj ∅) ⋙ H.obj (op ∅) ≅
        (crossingSupport M).prod' (crossingRestriction M ⋙ Λ) ⋙ Functor.uncurry.obj H,
      ∀ t : H ⟶ H, Functor.whiskerLeft _ (t.app (op ∅)) ≫ e.hom =
        e.hom ≫ Functor.whiskerLeft _ (Functor.uncurry.map t) := by
  let W := vertex (M.map (crossingLetter τ η))
  let Ψ : (Set ι)ᵒᵖ × (Finset (Fin (M.map (crossingLetter τ η)).length) × Set ι) ⥤ V :=
    (𝟭 _).prod (Functor.uncurry.obj (W ⋙ (Functor.whiskeringLeft _ _ D).obj Λ)) ⋙
      Functor.uncurry.obj H
  have : Quiver.IsThin ((Set ι)ᵒᵖ × (Finset (Fin (M.map (crossingLetter τ η)).length) × Set ι)) :=
    fun _ _ ↦ ⟨fun _ _ ↦ Prod.ext (Subsingleton.elim _ _)
      (Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _))⟩
  have key {X Y : (Set ι)ᵒᵖ × Finset (Fin (M.map (crossingLetter τ η)).length) × Set ι}
      (f : X ⟶ Y) (i₁ : IsIso ((H.map f.1).app ((W.obj X.2.1).obj (Λ.obj X.2.2))))
      (i₂ : IsIso ((H.obj Y.1).map ((W.map f.2.1).app (Λ.obj X.2.2))))
      (i₃ : IsIso ((W.obj Y.2.1).map (Λ.map f.2.2))) : IsIso (Ψ.map f) := by
    change IsIso ((H.map f.1).app _ ≫ (H.obj Y.1).map ((W.map f.2.1).app _ ≫
      (W.obj Y.2.1).map (Λ.map f.2.2)))
    rw [Functor.map_comp]
    infer_instance
  let O : Finset (Fin (M.map (crossingLetter τ η)).length) ⥤ (Set ι)ᵒᵖ :=
    (Functor.const _).obj (op ∅)
  let O' : Finset (Fin (M.map (crossingLetter τ η)).length) ⥤ Set ι := (Functor.const _).obj ∅
  let c : Finset (Fin (M.map (crossingLetter τ η)).length) ⥤
    Finset (Fin (M.map (crossingLetter τ η)).length) := (Functor.const _).obj (centre M)
  let p : Finset (Fin (M.map (crossingLetter τ η)).length) ⥤
    Finset (Fin (M.map (crossingLetter τ η)).length) :=
    Monotone.functor (f := fun T ↦ T ∩ centre M) fun _ _ h ↦ Finset.inter_subset_inter_right h
  have hs (T : Finset (Fin (M.map (crossingLetter τ η)).length)) :
      supportSet M T = supportSet M (T ∩ centre M) :=
    Set.ext fun d ↦ exists_congr fun i ↦ and_congr_left fun h ↦ not_congr
      ⟨fun h' ↦ Finset.mem_inter.2 ⟨h', mem_centre.2 (congrArg Prod.snd h)⟩,
        fun h' ↦ (Finset.mem_inter.1 h').1⟩
  have s₁ : Agree Ψ (O.prod' ((𝟭 _).prod' O')) (O.prod' ((𝟭 _).prod' (crossingRestriction M))) := by
    refine Agree.of_isIso fun T ↦ ⟨(𝟙 _, 𝟙 _, homOfLE (Set.empty_subset _)),
      key _ inferInstance inferInstance ?_⟩
    exact isIso_vertex_map τ η h₃ h₄ hM T (Set.empty_subset _) Set.subset_union_right
  have s₂ : Agree Ψ (O.prod' (p.prod' (crossingRestriction M)))
      (O.prod' ((𝟭 _).prod' (crossingRestriction M))) := by
    refine Agree.of_isIso fun T ↦ ⟨(𝟙 _, homOfLE Finset.inter_subset_left, 𝟙 _),
      key _ inferInstance ?_ inferInstance⟩
    exact @Functor.map_isIso _ _ _ _ _ _ _ _ (isIso_vertex_map_app τ η h₃ hM
      (Finset.inter_subset_left (s₁ := T) (s₂ := centre M))
      (fun i hi h ↦ Finset.mem_inter.2 ⟨hi, mem_centre.2 h⟩) le_rfl)
  have s₃ : Agree Ψ ((crossingSupport M).prod' (p.prod' (crossingRestriction M)))
      (O.prod' (p.prod' (crossingRestriction M))) := by
    refine Agree.of_isIso fun T ↦ ⟨((homOfLE (Set.empty_subset _)).op, 𝟙 _, 𝟙 _),
      key _ ?_ inferInstance inferInstance⟩
    exact isIso_map_app_vertex h₁ h₂ Finset.inter_subset_right (fun _ ↦ mem_centre) _
      ((hs T).le.trans Set.subset_union_right) _
  have s₄ : Agree Ψ ((crossingSupport M).prod' (p.prod' (crossingRestriction M)))
      ((crossingSupport M).prod' (c.prod' (crossingRestriction M))) := by
    refine Agree.of_isIso fun T ↦ ⟨(𝟙 _, homOfLE Finset.inter_subset_right, 𝟙 _),
      key _ inferInstance ?_ inferInstance⟩
    exact isIso_map_vertex_map h₂ Finset.inter_subset_right (fun _ ↦ mem_centre) (hs T).ge _
  obtain ⟨e, he⟩ := s₁.trans (s₂.symm.trans (s₃.symm.trans s₄))
  obtain ⟨i⟩ := nonempty_vertex_iso (M := M) (τ := τ) (η := η) fun _ ↦ mem_centre
  let a : W.flip.obj (Λ.obj ∅) ⋙ H.obj (op ∅) ≅ O.prod' ((𝟭 _).prod' O') ⋙ Ψ :=
    NatIso.ofComponents (fun T ↦ Iso.refl _) fun {T T'} f ↦ by
      simp [Ψ, O, O']
  let b : (crossingSupport M).prod' (c.prod' (crossingRestriction M)) ⋙ Ψ ≅
      (crossingSupport M).prod' (crossingRestriction M ⋙ Λ) ⋙ Functor.uncurry.obj H :=
    NatIso.ofComponents (fun T ↦ (H.obj _).mapIso (i.app _)) fun {T T'} f ↦ by
      simp [Ψ, c, ← Functor.map_comp]
  have h {X Y Z : V} {t₁ : X ⟶ X} {t₂ : Y ⟶ Y} {t₃ : Z ⟶ Z} {u : X ⟶ Y} {v : Y ⟶ Z}
      (hu : t₁ ≫ u = u ≫ t₂) (hv : t₂ ≫ v = v ≫ t₃) : t₁ ≫ 𝟙 X ≫ u ≫ v = (𝟙 X ≫ u ≫ v) ≫ t₃ := by
    simp [reassoc_of% hu, hv]
  refine ⟨a ≪≫ e ≪≫ b, fun t ↦ NatTrans.ext (funext fun T ↦ ?_)⟩
  exact h (congr_app (he (Functor.whiskerLeft _ (Functor.uncurry.map t))) T)
    ((t.app _).naturality _).symm

end Comparison

end StatementNotions.WebsterWilliamson.Edge
