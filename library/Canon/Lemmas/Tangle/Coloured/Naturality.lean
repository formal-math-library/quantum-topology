import Canon.Lemmas.Tangle.Coloured.Unipotent

/-!
# The value of a coloured class of framed tangles is natural in the colour of a string

Let `C` be a ribbon category and `f` a class of framed tangles without closed components, with
a string that joins a letter of its lower word to a letter of its upper word. For a morphism
`g : X ⟶ Y` of `C`, the value of `f` with this string coloured `X`, followed by `g` at the upper
end of the string, is `g` at the lower end of the string followed by the value of `f` with the
string coloured `Y`, when the two letters have the sign `true`
(`TangleB.FramedHom.cval_comp_letterMap_true`). When they have the sign `false` the string
contributes the duals of its colours, and the dual of `g` passes through the value in the other
direction (`TangleB.FramedHom.cval_comp_letterMap_false`).

That the two letters are the two ends of one string is said with colours: the class admits the
colours of the two coloured words in which these two letters get a new colour, written `none`,
and all other letters keep their colours. For a member of the class this holds as soon as the
end points in the two places are the ends of one arc
(`TangleB.FramedHom.IsClassOf.admits_none_of_faceEnds`,
`TangleB.FramedHom.IsClassOf.admits_none_of_getElem?`).

The proof evaluates the class in the additive envelope `Mat_ C` at the family of the colours
of the arcs of a member, together with two further members `x` and `y` for the objects `X` and
`Y`. The elementary unipotent automorphism of this family given by `g` acts on the evaluation
functor by a natural automorphism (`TangleB.RibbonCat.eval_map_comp_listMap_autLetter`).
Reading its naturality at the entry from the member that chooses `x` at the lower end of the
string to the member that chooses `y` at its upper end, only one intermediate member
contributes on each side (`TangleB.FramedHom.evalMat_apply_comp_listMap_apply`), because a
nonzero entry of the matrix of the class joins two members which the class admits as colours,
and the two ends of a string have one colour.
-/

universe v u

open CategoryTheory MonoidalCategory Autonomous Autonomous.WordCat

attribute [local instance] CategoryTheory.Mat_.instMonoidalCategoryStruct_canon
  CategoryTheory.Mat_.instMonoidalCategory_canon

namespace TangleB

variable {a c : ℕ} {S : Type*}

/-! ### Arcs with an end point on each face -/

/-- The list of the end points of a face has no repetitions. -/
theorem nodup_faceEnds (T : TangleB a c) (top : Bool) : (T.faceEnds top).Nodup :=
  (T.pairwise_faceEnds top).imp fun {e e'} h he => by
    rw [he] at h
    exact lt_irrefl _ h

/-- The colours along a face for colours of the arcs: the colours of the arcs of the end points
of the face. -/
theorem colWord_map_fst (T : TangleB a c) (col : Fin a → S) (top : Bool) :
    (T.colWord col top).map Prod.fst = (T.faceEnds top).map fun e => col e.1 := by
  unfold colWord
  rw [List.map_map]
  rfl

/-- When an arc has an end point on each of the two faces, no other end point on the faces is an
end point of that arc. -/
theorem fst_ne_of_faceEnds_eq_append (T : TangleB a c) {β : Fin a} {e₀ e₁ : Bool}
    {L₁ L₂ R₁ R₂ : List (Fin a × Bool)} (hb : T.faceEnds false = L₁ ++ (β, e₀) :: L₂)
    (ht : T.faceEnds true = R₁ ++ (β, e₁) :: R₂) :
    (∀ e ∈ L₁ ++ L₂, e.1 ≠ β) ∧ ∀ e ∈ R₁ ++ R₂, e.1 ≠ β := by
  have m₀ : (β, e₀) ∈ T.faceEnds false := by rw [hb]; simp
  have m₁ : (β, e₁) ∈ T.faceEnds true := by rw [ht]; simp
  have t₀ : ¬ T.IsTopEnd (β, e₀) := fun h => Bool.noConfusion (((T.mem_faceEnds false _).1 m₀).1 h)
  have t₁ : T.IsTopEnd (β, e₁) := ((T.mem_faceEnds true _).1 m₁).2 rfl
  have hne : e₀ ≠ e₁ := fun h => t₀ (h ▸ t₁)
  have n₀ := T.nodup_faceEnds false
  have n₁ := T.nodup_faceEnds true
  rw [hb, List.nodup_middle, List.nodup_cons] at n₀
  rw [ht, List.nodup_middle, List.nodup_cons] at n₁
  constructor
  · rintro ⟨i, b⟩ he rfl
    have hm : (i, b) ∈ T.faceEnds false := by
      rw [hb]
      rcases List.mem_append.1 he with h | h
      · exact List.mem_append_left _ h
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ h)
    have tb : ¬ T.IsTopEnd (i, b) :=
      fun h => Bool.noConfusion (((T.mem_faceEnds false _).1 hm).1 h)
    have hb' : b = e₀ := by
      have h1 : b ≠ e₁ := fun h => tb (h ▸ t₁)
      revert h1 hne
      cases b <;> cases e₀ <;> cases e₁ <;> simp
    exact n₀.1 (hb' ▸ he)
  · rintro ⟨i, b⟩ he rfl
    have hm : (i, b) ∈ T.faceEnds true := by
      rw [ht]
      rcases List.mem_append.1 he with h | h
      · exact List.mem_append_left _ h
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ h)
    have tb : T.IsTopEnd (i, b) := ((T.mem_faceEnds true _).1 hm).2 rfl
    have hb' : b = e₁ := by
      have h1 : b ≠ e₀ := fun h => t₀ (h ▸ tb)
      revert h1 hne
      cases b <;> cases e₀ <;> cases e₁ <;> simp
    exact n₁.1 (hb' ▸ he)

/-- When colours of the arcs read a colour `none` at exactly one end point of each of the two
faces, these two end points are the two ends of one arc. -/
theorem exists_faceEnds_eq_append_of_colWord (T : TangleB a c) (col : Fin a → Option S)
    {a₁ a₂ b₁ b₂ : List S}
    (hb : (T.colWord col false).map Prod.fst = a₁.map some ++ none :: a₂.map some)
    (ht : (T.colWord col true).map Prod.fst = b₁.map some ++ none :: b₂.map some) :
    ∃ (β : Fin a) (e₀ e₁ : Bool) (L₁ L₂ R₁ R₂ : List (Fin a × Bool)),
      T.faceEnds false = L₁ ++ (β, e₀) :: L₂ ∧ T.faceEnds true = R₁ ++ (β, e₁) :: R₂ ∧
        col β = none ∧ L₁.map (fun e => col e.1) = a₁.map some ∧
        L₂.map (fun e => col e.1) = a₂.map some ∧ R₁.map (fun e => col e.1) = b₁.map some ∧
        R₂.map (fun e => col e.1) = b₂.map some := by
  classical
  rw [colWord_map_fst] at hb ht
  obtain ⟨L₁, L', hF₀, hL₁, hL'⟩ := List.map_eq_append_iff.1 hb
  obtain ⟨⟨β, e₀⟩, L₂, rfl, hβ, hL₂⟩ := List.map_eq_cons_iff.1 hL'
  obtain ⟨R₁, R', hF₁, hR₁, hR'⟩ := List.map_eq_append_iff.1 ht
  obtain ⟨⟨β', e₁⟩, R₂, rfl, hβ', hR₂⟩ := List.map_eq_cons_iff.1 hR'
  have key : ∀ {l : List (Fin a × Bool)} {l' : List S} {b : Bool},
      l.map (fun e => col e.1) = l'.map some → (β, b) ∉ l := by
    intro l l' b h hm
    have h1 : col β ∈ l.map (fun e => col e.1) := List.mem_map.2 ⟨_, hm, rfl⟩
    rw [h, hβ] at h1
    obtain ⟨x, -, hx⟩ := List.mem_map.1 h1
    exact Option.some_ne_none x hx
  have hmem := T.mem_faceEnds_decide (β, !e₀)
  have hββ' : β' = β ∧ e₁ = !e₀ := by
    cases hd : decide (T.IsTopEnd (β, !e₀)) with
    | true =>
      rw [hd, hF₁] at hmem
      rcases List.mem_append.1 hmem with h | h
      · exact absurd h (key hR₁)
      · rcases List.mem_cons.1 h with h | h
        · exact ⟨(Prod.mk.inj h).1.symm, (Prod.mk.inj h).2.symm⟩
        · exact absurd h (key hR₂)
    | false =>
      rw [hd, hF₀] at hmem
      rcases List.mem_append.1 hmem with h | h
      · exact absurd h (key hL₁)
      · rcases List.mem_cons.1 h with h | h
        · exact absurd (Prod.mk.inj h).2 (by cases e₀ <;> simp)
        · exact absurd h (key hL₂)
  obtain ⟨rfl, rfl⟩ := hββ'
  exact ⟨β', e₀, !e₀, L₁, L₂, R₁, R₂, hF₀, hF₁, hβ, hL₁, hL₂, hR₁, hR₂⟩

/-- The colours along a face for colours of the arcs which are `z` on the arc `β` and given by
`d` on the other arcs, when the arc `β` has one end point on the face. -/
theorem colWord_ite_map_fst [DecidableEq (Fin a)] (T : TangleB a c) {top : Bool} {β : Fin a}
    {e : Bool} {L₁ L₂ : List (Fin a × Bool)} (hF : T.faceEnds top = L₁ ++ (β, e) :: L₂)
    (hL : ∀ e' ∈ L₁ ++ L₂, e'.1 ≠ β) (d : Fin a → S) (z : S) :
    (T.colWord (fun i => if i = β then z else d i) top).map Prod.fst =
      L₁.map (fun e' => d e'.1) ++ z :: L₂.map (fun e' => d e'.1) := by
  rw [colWord_map_fst, hF, List.map_append, List.map_cons, if_pos rfl]
  congr 1
  · exact List.map_congr_left fun e' he' => if_neg (hL e' (List.mem_append_left _ he'))
  · congr 1
    exact List.map_congr_left fun e' he' => if_neg (hL e' (List.mem_append_right _ he'))

/-- Let the arc `β` have an end point on the lower line, and colour the arcs by `d` except the
arc `β`, coloured `x` or `y`, two colours that `d` does not take. Colours on the upper line
which are admitted together with the colours on the lower line for `x`, and which agree letter
by letter, up to an exchange of `x` and `y`, with the colours on the upper line for `y`, are
the colours on the upper line for `x`. -/
theorem Admits.eq_colWord_of_forall₂_top [DecidableEq (Fin a)] {T : TangleB a c} {β : Fin a}
    {e₀ : Bool} (m₀ : (β, e₀) ∈ T.faceEnds false) (d : Fin a → S) {x y : S}
    (hx : ∀ i, d i ≠ x) (hy : ∀ i, d i ≠ y) {γ : List S}
    (h : T.Admits ((T.colWord (fun i => if i = β then x else d i) false).map Prod.fst) γ)
    (hR : List.Forall₂ (fun p q => p = q ∨ (p = x ∧ q = y) ∨ (p = y ∧ q = x)) γ
      ((T.colWord (fun i => if i = β then y else d i) true).map Prod.fst)) :
    γ = (T.colWord (fun i => if i = β then x else d i) true).map Prod.fst := by
  obtain ⟨col, h₁, rfl⟩ := h.exists_colWord
  rw [colWord_map_fst, colWord_map_fst] at h₁
  rw [colWord_map_fst, colWord_map_fst, List.forall₂_map_left_iff, List.forall₂_map_right_iff,
    List.forall₂_same] at hR
  rw [colWord_map_fst, colWord_map_fst]
  have hβ : col β = x := by
    have := List.map_inj_left.1 h₁ (β, e₀) m₀
    simpa using this
  refine List.map_congr_left fun e' he' => ?_
  by_cases he : e'.1 = β
  · rw [he, hβ, if_pos rfl]
  · have h2 := hR e' he'
    simp only [if_neg he] at h2 ⊢
    rcases h2 with h2 | ⟨-, h2⟩ | ⟨-, h2⟩
    · exact h2
    · exact absurd h2 (hy _)
    · exact absurd h2 (hx _)

/-- Let the arc `β` have an end point on the upper line, and colour the arcs by `d` except the
arc `β`, coloured `x` or `y`, two colours that `d` does not take. Colours on the lower line
which are admitted together with the colours on the upper line for `y`, and which agree letter
by letter, up to an exchange of `x` and `y`, with the colours on the lower line for `x`, are
the colours on the lower line for `y`. -/
theorem Admits.eq_colWord_of_forall₂_bot [DecidableEq (Fin a)] {T : TangleB a c} {β : Fin a}
    {e₁ : Bool} (m₁ : (β, e₁) ∈ T.faceEnds true) (d : Fin a → S) {x y : S}
    (hx : ∀ i, d i ≠ x) (hy : ∀ i, d i ≠ y) {γ : List S}
    (h : T.Admits γ ((T.colWord (fun i => if i = β then y else d i) true).map Prod.fst))
    (hR : List.Forall₂ (fun p q => p = q ∨ (p = x ∧ q = y) ∨ (p = y ∧ q = x))
      ((T.colWord (fun i => if i = β then x else d i) false).map Prod.fst) γ) :
    γ = (T.colWord (fun i => if i = β then y else d i) false).map Prod.fst := by
  obtain ⟨col, rfl, h₁⟩ := h.exists_colWord
  rw [colWord_map_fst, colWord_map_fst] at h₁
  rw [colWord_map_fst, colWord_map_fst, List.forall₂_map_left_iff, List.forall₂_map_right_iff,
    List.forall₂_same] at hR
  rw [colWord_map_fst, colWord_map_fst]
  have hβ : col β = y := by
    have := List.map_inj_left.1 h₁ (β, e₁) m₁
    simpa using this
  refine List.map_congr_left fun e' he' => ?_
  by_cases he : e'.1 = β
  · rw [he, hβ, if_pos rfl]
  · have h2 := hR e' he'
    simp only [if_neg he] at h2 ⊢
    rcases h2 with h2 | ⟨h2, -⟩ | ⟨h2, -⟩
    · exact h2.symm
    · exact absurd h2 (hx _)
    · exact absurd h2 (hy _)

/-- The end points of a face, split at the end point in a given place. -/
theorem faceEnds_eq_append_of_getElem? (T : TangleB a c) {top : Bool} {n : ℕ}
    {e : Fin a × Bool} (h : (T.faceEnds top)[n]? = some e) :
    ∃ L₁ L₂, T.faceEnds top = L₁ ++ e :: L₂ ∧ L₁.length = n := by
  obtain ⟨hn, rfl⟩ := List.getElem?_eq_some_iff.1 h
  refine ⟨(T.faceEnds top).take n, (T.faceEnds top).drop (n + 1), ?_, ?_⟩
  · rw [← List.drop_eq_getElem_cons hn, List.take_append_drop]
  · rw [List.length_take, min_eq_left hn.le]

/-- The colours of the letters on the two sides of an end point of a face, in the coloured word
of the face for colours of the arcs, are the colours of the arcs of the end points on the two
sides. -/
theorem map_fst_eq_of_colWord_eq_append (T : TangleB a c) {top : Bool} {col : Fin a → S}
    {e : Fin a × Bool} {L₁ L₂ : List (Fin a × Bool)} {l₁ l₂ : List (S × Bool)} {q : S × Bool}
    (hF : T.faceEnds top = L₁ ++ e :: L₂) (hw : T.colWord col top = l₁ ++ q :: l₂)
    (hl : L₁.length = l₁.length) :
    l₁.map Prod.fst = L₁.map (fun e' => col e'.1) ∧
      l₂.map Prod.fst = L₂.map fun e' => col e'.1 := by
  unfold colWord at hw
  rw [hF, List.map_append, List.map_cons] at hw
  obtain ⟨h₁, h₂⟩ := List.append_inj hw (by rw [List.length_map, hl])
  rw [← h₁, ← (List.cons.inj h₂).2, List.map_map, List.map_map]
  exact ⟨rfl, rfl⟩

end TangleB

namespace TangleB

namespace FramedHom

open RibbonCat CategoryTheory.Mat_

/-! ### A string through a tangle carries a fresh colour -/

section Bridge

variable {S : Type*} {v w : List Bool} {a c : ℕ}

/-- **A string through a tangle carries a fresh colour.** When an arc of a member of a class of
framed tangles has an end point on each of the two lines, the class admits, for all colours of
the arcs, the colours in which the two end points of this arc get a new colour `none` and all
other end points keep their colours. -/
theorem IsClassOf.admits_none_of_faceEnds {f : FramedHom v w} {T : FramedTangleB a c}
    (hT : f.IsClassOf T) {β : Fin a} {e₀ e₁ : Bool} {L₁ L₂ R₁ R₂ : List (Fin a × Bool)}
    (hb : T.toTangleB.faceEnds false = L₁ ++ (β, e₀) :: L₂)
    (ht : T.toTangleB.faceEnds true = R₁ ++ (β, e₁) :: R₂) (col : Fin a → S) :
    f.Admits ((L₁.map fun e => col e.1).map some ++ none :: (L₂.map fun e => col e.1).map some)
      ((R₁.map fun e => col e.1).map some ++ none :: (R₂.map fun e => col e.1).map some) := by
  classical
  obtain ⟨hLβ, hRβ⟩ := T.toTangleB.fst_ne_of_faceEnds_eq_append hb ht
  have h := hT.admits_iff.2 (T.toTangleB.admits_colWord
    (fun i => if i = β then none else some (col i)))
  rw [T.toTangleB.colWord_ite_map_fst hb hLβ, T.toTangleB.colWord_ite_map_fst ht hRβ] at h
  simp only [List.map_map]
  exact h

/-- **A string through a tangle carries a fresh colour**, in terms of the places of its end
points: when the end points in given places of the two lines of a member of a class of framed
tangles are the two ends of one arc, the class admits the colours of the coloured words of the
member in which the letters in these two places get a new colour `none`. -/
theorem IsClassOf.admits_none_of_getElem? {f : FramedHom v w} {T : FramedTangleB a c}
    (hT : f.IsClassOf T) (col : Fin a → S) {β : Fin a} {e₀ e₁ : Bool}
    {l₁ l₂ r₁ r₂ : List (S × Bool)} {q q' : S × Bool}
    (hb : T.toTangleB.colWord col false = l₁ ++ q :: l₂)
    (ht : T.toTangleB.colWord col true = r₁ ++ q' :: r₂)
    (h₀ : (T.toTangleB.faceEnds false)[l₁.length]? = some (β, e₀))
    (h₁ : (T.toTangleB.faceEnds true)[r₁.length]? = some (β, e₁)) :
    f.Admits ((l₁.map Prod.fst).map some ++ none :: (l₂.map Prod.fst).map some)
      ((r₁.map Prod.fst).map some ++ none :: (r₂.map Prod.fst).map some) := by
  obtain ⟨L₁, L₂, hF₀, hL⟩ := T.toTangleB.faceEnds_eq_append_of_getElem? h₀
  obtain ⟨R₁, R₂, hF₁, hR⟩ := T.toTangleB.faceEnds_eq_append_of_getElem? h₁
  obtain ⟨a₁, a₂⟩ := T.toTangleB.map_fst_eq_of_colWord_eq_append hF₀ hb hL
  obtain ⟨b₁, b₂⟩ := T.toTangleB.map_fst_eq_of_colWord_eq_append hF₁ ht hR
  rw [a₁, a₂, b₁, b₂]
  exact hT.admits_none_of_faceEnds hF₀ hF₁ col

end Bridge

/-! ### Coloured words of joined members -/

/-- Colours of end points which are `some` of the colours of a coloured word, read with a
default colour, are the colours of the word. -/
private theorem map_getD_eq {C : Type u} {a : ℕ} {L : List (Fin a × Bool)}
    {l : List (C × Bool)} {col : Fin a → Option C} (X : C)
    (h : L.map (fun e => col e.1) = (l.map Prod.fst).map some) :
    L.map (fun e => (col e.1).getD X) = l.map Prod.fst := by
  have h' := congrArg (List.map fun o : Option C => o.getD X) h
  simpa [List.map_map, Function.comp_def] using h'

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [MonoidalPreadditive C] [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}

omit [BraidedCategory C] in
/-- The coloured word of a member joined from a member for the letters on the left, a member of
the family for one letter, and a member for the letters on the right. -/
theorem memberWord_join_cons (U : Mat_ C) (l r : List Bool) (s : Bool)
    (kL : (listObj (valuationObj U) l).ι) (a : (valuationObj U s).ι)
    (kR : (listObj (valuationObj U) r).ι) :
    memberWord U (l ++ s :: r) (join (valuationObj U) l (s :: r) (kL, (a, kR))) =
      memberWord U l kL ++ (U.X (letterColour U ⟨s, a⟩), s) :: memberWord U r kR :=
  memberWord_join U l (s :: r) (kL, (a, kR))

omit [BraidedCategory C] in
/-- The members of the family chosen by a member joined from a member for the letters on the
left, a member of the family for one letter, and a member for the letters on the right. -/
theorem memberColours_join_cons (U : Mat_ C) (l r : List Bool) (s : Bool)
    (kL : (listObj (valuationObj U) l).ι) (a : (valuationObj U s).ι)
    (kR : (listObj (valuationObj U) r).ι) :
    memberColours U (l ++ s :: r) (join (valuationObj U) l (s :: r) (kL, (a, kR))) =
      memberColours U l kL ++ letterColour U ⟨s, a⟩ :: memberColours U r kR :=
  memberColours_join U l (s :: r) (kL, (a, kR))

/-! ### Naturality of the evaluation in the additive envelope, read at one entry -/

/-- Naturality of the evaluation in the additive envelope with respect to an automorphism of the
family, read at one entry: when only one intermediate member contributes on each side, the
entry of the matrix of a class followed by an entry of the action of the automorphism on the
upper word is an entry of the action on the lower word followed by an entry of the matrix. -/
theorem evalMat_apply_comp_listMap_apply (hθ : TensorCat.IsRibbon θ) (U : Mat_ C) [Nonempty U.ι]
    (φ : U ≅ U) {v w : List Bool} (f : FramedHom v w)
    {i i' : (listObj (valuationObj U) v).ι} {k k' : (listObj (valuationObj U) w).ι}
    (ht : ∀ j, f.Admits (memberColours U v i) (memberColours U w j) →
      listMap (autLetter φ) w j k' ≠ 0 → j = k)
    (hb : ∀ j, listMap (autLetter φ) v i j ≠ 0 →
      f.Admits (memberColours U v j) (memberColours U w k') → j = i') :
    evalMat hθ U (FT.wordHom (v := ofList v) (w := ofList w) f) i k ≫
        listMap (autLetter φ) w k k' =
      listMap (autLetter φ) v i i' ≫
        evalMat hθ U (FT.wordHom (v := ofList v) (w := ofList w) f) i' k' := by
  obtain ⟨m, hm⟩ : ∃ m, m = FT.wordHom (v := ofList v) (w := ofList w) f := ⟨_, rfl⟩
  rw [← hm]
  have hreal : FramedHom.stacking.real m = f := hm ▸ real_wordHom f
  have nat : evalMat hθ U m ≫ listMap (autLetter φ) w = listMap (autLetter φ) v ≫ evalMat hθ U m :=
    eval_map_comp_listMap_autLetter (Mat_.isRibbon_twist hθ) U φ m
  have eL : (evalMat hθ U m ≫ listMap (autLetter φ) w) i k' =
      evalMat hθ U m i k ≫ listMap (autLetter φ) w k k' := by
    refine comp_apply_eq_of_forall_ne _ _ i k' k fun j hj => ?_
    by_contra hne
    have n₁ : evalMat hθ U m i j ≠ 0 := fun e => hne (by rw [e, Limits.zero_comp])
    have n₂ : listMap (autLetter φ) w j k' ≠ 0 := fun e => hne (by rw [e, Limits.comp_zero])
    have a₁ := evalMat_apply_ne_zero FramedHom.stacking U hθ m n₁
    rw [hreal] at a₁
    exact hj (ht j a₁ n₂)
  have eR : (listMap (autLetter φ) v ≫ evalMat hθ U m) i k' =
      listMap (autLetter φ) v i i' ≫ evalMat hθ U m i' k' := by
    refine comp_apply_eq_of_forall_ne _ _ i k' i' fun j hj => ?_
    by_contra hne
    have n₁ : listMap (autLetter φ) v i j ≠ 0 := fun e => hne (by rw [e, Limits.zero_comp])
    have n₂ : evalMat hθ U m j k' ≠ 0 := fun e => hne (by rw [e, Limits.comp_zero])
    have a₁ := evalMat_apply_ne_zero FramedHom.stacking U hθ m n₂
    rw [hreal] at a₁
    exact hj (hb j n₁ a₁)
  exact eL.symm.trans ((congrArg (fun F => F i k') nat).trans eR)

/-- From entries to values: when an entry of the matrix of a class without closed components,
followed by a morphism, is a morphism followed by another entry, at members which the class
admits as colours, the values of the class at the coloured words of the members satisfy the
same identity with the morphisms transported to the list tensor products of the words. -/
theorem cval_comp_eq_of_heq (hθ : TensorCat.IsRibbon θ) {v w : List Bool} {f : FramedHom v w}
    (hc : f.NoCircles) (U : Mat_ C) (hU : Nonempty U.ι)
    {i i' : (listObj (valuationObj U) v).ι} {k k' : (listObj (valuationObj U) w).ι}
    {vb vt vb' vt' : List (C × Bool)} (wi : memberWord U v i = vb) (wk : memberWord U w k = vt)
    (wi' : memberWord U v i' = vb') (wk' : memberWord U w k' = vt')
    (ha : f.Admits (memberColours U v i) (memberColours U w k))
    (ha' : f.Admits (memberColours U v i') (memberColours U w k'))
    {PB : (listObj (valuationObj U) v).X i ⟶ (listObj (valuationObj U) v).X i'}
    {PT : (listObj (valuationObj U) w).X k ⟶ (listObj (valuationObj U) w).X k'}
    {GB : listObj signedObj vb ⟶ listObj signedObj vb'}
    {GT : listObj signedObj vt ⟶ listObj signedObj vt'} (hB : HEq PB GB) (hT : HEq PT GT)
    (key : evalMat hθ U (FT.wordHom (v := ofList v) (w := ofList w) f) i k ≫ PT =
      PB ≫ evalMat hθ U (FT.wordHom (v := ofList v) (w := ofList w) f) i' k') :
    f.cval hθ vb vt ≫ GT = GB ≫ f.cval hθ vb' vt' := by
  rw [cval_eq_entry hθ hc ⟨U, hU, i, k, wi, wk, ha⟩,
    cval_eq_entry hθ hc ⟨U, hU, i', k', wi', wk', ha'⟩]
  have oi := ((listObj_X_eq_listObj_memberWord U _ i).trans
    (congrArg (listObj signedObj) wi)).symm
  have oi' := ((listObj_X_eq_listObj_memberWord U _ i').trans
    (congrArg (listObj signedObj) wi')).symm
  have ok := ((listObj_X_eq_listObj_memberWord U _ k).trans
    (congrArg (listObj signedObj) wk)).symm
  have ok' := ((listObj_X_eq_listObj_memberWord U _ k').trans
    (congrArg (listObj signedObj) wk')).symm
  rw [(conj_eqToHom_iff_heq _ _ ok ok').2 hT.symm, (conj_eqToHom_iff_heq _ _ oi oi').2 hB.symm]
  simp only [ColourSystem.entry, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
    Category.id_comp]
  rw [reassoc_of% key]

/-- The value of a class at coloured words of joined members that differ in one letter of sign
`true`, for a family with two members `x ≠ y` and a morphism `g` between them: the morphism `g`
at that letter passes through the value, when the class admits the two choices of members and
the members at the two marked letters are tied to each other. -/
theorem cval_comp_letterMap_of_members (hθ : TensorCat.IsRibbon θ) (U : Mat_ C) {x y : U.ι}
    (hxy : x ≠ y) (g : U.X x ⟶ U.X y) {wl wr wl' wr' : List Bool}
    {f : FramedHom (wl ++ true :: wr) (wl' ++ true :: wr')} (hc : f.NoCircles)
    (kL : (listObj (valuationObj U) wl).ι) (kR : (listObj (valuationObj U) wr).ι)
    (kL' : (listObj (valuationObj U) wl').ι) (kR' : (listObj (valuationObj U) wr').ι)
    (h₀ : f.Admits (memberColours U wl kL ++ x :: memberColours U wr kR)
      (memberColours U wl' kL' ++ x :: memberColours U wr' kR'))
    (h₁ : f.Admits (memberColours U wl kL ++ y :: memberColours U wr kR)
      (memberColours U wl' kL' ++ y :: memberColours U wr' kR'))
    (ht : ∀ γ : List U.ι, f.Admits (memberColours U wl kL ++ x :: memberColours U wr kR) γ →
      List.Forall₂ (fun a b => a = b ∨ (a = x ∧ b = y) ∨ (a = y ∧ b = x)) γ
        (memberColours U wl' kL' ++ y :: memberColours U wr' kR') →
      γ = memberColours U wl' kL' ++ x :: memberColours U wr' kR')
    (hb : ∀ γ : List U.ι,
      List.Forall₂ (fun a b => a = b ∨ (a = x ∧ b = y) ∨ (a = y ∧ b = x))
        (memberColours U wl kL ++ x :: memberColours U wr kR) γ →
      f.Admits γ (memberColours U wl' kL' ++ y :: memberColours U wr' kR') →
      γ = memberColours U wl kL ++ y :: memberColours U wr kR) :
    f.cval hθ (memberWord U wl kL ++ (U.X x, true) :: memberWord U wr kR)
        (memberWord U wl' kL' ++ (U.X x, true) :: memberWord U wr' kR') ≫
        letterMap signedObj (memberWord U wl' kL') (x := (U.X x, true)) (y := (U.X y, true)) g
          (memberWord U wr' kR') =
      letterMap signedObj (memberWord U wl kL) (x := (U.X x, true)) (y := (U.X y, true)) g
          (memberWord U wr kR) ≫
        f.cval hθ (memberWord U wl kL ++ (U.X y, true) :: memberWord U wr kR)
          (memberWord U wl' kL' ++ (U.X y, true) :: memberWord U wr' kR') := by
  have hU : Nonempty U.ι := ⟨x⟩
  have ci := fun z : U.ι => memberColours_join_cons U wl wr true kL z kR
  have ck := fun z : U.ι => memberColours_join_cons U wl' wr' true kL' z kR'
  refine cval_comp_eq_of_heq hθ hc U hU (memberWord_join_cons U wl wr true kL x kR)
    (memberWord_join_cons U wl' wr' true kL' x kR') (memberWord_join_cons U wl wr true kL y kR)
    (memberWord_join_cons U wl' wr' true kL' y kR') ((ci x).symm ▸ (ck x).symm ▸ h₀)
    ((ci y).symm ▸ (ck y).symm ▸ h₁) (listMap_autLetter_unipotent_apply_join_heq hxy g wl wr kL kR)
    (listMap_autLetter_unipotent_apply_join_heq hxy g wl' wr' kL' kR') ?_
  refine evalMat_apply_comp_listMap_apply hθ U (Mat_.unipotent U hxy g) f (fun j a₁ n => ?_)
    (fun j n a₁ => ?_)
  · have a₂ := listMap_autLetter_unipotent_apply_ne_zero hxy g _ n
    rw [ci x] at a₁
    rw [ck y] at a₂
    exact memberColours_injective U _ ((ht _ a₁ a₂).trans (ck x).symm)
  · have a₂ := listMap_autLetter_unipotent_apply_ne_zero hxy g _ n
    rw [ck y] at a₁
    rw [ci x] at a₂
    exact memberColours_injective U _ ((hb _ a₂ a₁).trans (ci y).symm)

/-- The value of a class at coloured words of joined members that differ in one letter of sign
`false`, for a family with two members `x ≠ y` and a morphism `g` between them: the dual of `g`
at that letter passes through the value, when the class admits the two choices of members and
the members at the two marked letters are tied to each other. -/
theorem cval_comp_letterMap_of_members_false (hθ : TensorCat.IsRibbon θ) (U : Mat_ C)
    {x y : U.ι} (hxy : x ≠ y) (g : U.X x ⟶ U.X y) {wl wr wl' wr' : List Bool}
    {f : FramedHom (wl ++ false :: wr) (wl' ++ false :: wr')} (hc : f.NoCircles)
    (kL : (listObj (valuationObj U) wl).ι) (kR : (listObj (valuationObj U) wr).ι)
    (kL' : (listObj (valuationObj U) wl').ι) (kR' : (listObj (valuationObj U) wr').ι)
    (h₀ : f.Admits (memberColours U wl kL ++ x :: memberColours U wr kR)
      (memberColours U wl' kL' ++ x :: memberColours U wr' kR'))
    (h₁ : f.Admits (memberColours U wl kL ++ y :: memberColours U wr kR)
      (memberColours U wl' kL' ++ y :: memberColours U wr' kR'))
    (ht : ∀ γ : List U.ι, f.Admits (memberColours U wl kL ++ y :: memberColours U wr kR) γ →
      List.Forall₂ (fun a b => a = b ∨ (a = x ∧ b = y) ∨ (a = y ∧ b = x)) γ
        (memberColours U wl' kL' ++ x :: memberColours U wr' kR') →
      γ = memberColours U wl' kL' ++ y :: memberColours U wr' kR')
    (hb : ∀ γ : List U.ι,
      List.Forall₂ (fun a b => a = b ∨ (a = x ∧ b = y) ∨ (a = y ∧ b = x))
        (memberColours U wl kL ++ y :: memberColours U wr kR) γ →
      f.Admits γ (memberColours U wl' kL' ++ x :: memberColours U wr' kR') →
      γ = memberColours U wl kL ++ x :: memberColours U wr kR) :
    f.cval hθ (memberWord U wl kL ++ (U.X y, false) :: memberWord U wr kR)
        (memberWord U wl' kL' ++ (U.X y, false) :: memberWord U wr' kR') ≫
        letterMap signedObj (memberWord U wl' kL') (x := (U.X y, false)) (y := (U.X x, false))
          (rightAdjointMate g) (memberWord U wr' kR') =
      letterMap signedObj (memberWord U wl kL) (x := (U.X y, false)) (y := (U.X x, false))
          (rightAdjointMate g) (memberWord U wr kR) ≫
        f.cval hθ (memberWord U wl kL ++ (U.X x, false) :: memberWord U wr kR)
          (memberWord U wl' kL' ++ (U.X x, false) :: memberWord U wr' kR') := by
  have hU : Nonempty U.ι := ⟨x⟩
  have ci := fun z : U.ι => memberColours_join_cons U wl wr false kL z kR
  have ck := fun z : U.ι => memberColours_join_cons U wl' wr' false kL' z kR'
  refine cval_comp_eq_of_heq hθ hc U hU (memberWord_join_cons U wl wr false kL y kR)
    (memberWord_join_cons U wl' wr' false kL' y kR') (memberWord_join_cons U wl wr false kL x kR)
    (memberWord_join_cons U wl' wr' false kL' x kR') ((ci y).symm ▸ (ck y).symm ▸ h₁)
    ((ci x).symm ▸ (ck x).symm ▸ h₀)
    (listMap_autLetter_unipotent_symm_apply_join_heq hxy g wl wr kL kR)
    (listMap_autLetter_unipotent_symm_apply_join_heq hxy g wl' wr' kL' kR') ?_
  refine evalMat_apply_comp_listMap_apply hθ U (Mat_.unipotent U hxy g).symm f (fun j a₁ n => ?_)
    (fun j n a₁ => ?_)
  · have a₂ := listMap_autLetter_unipotent_symm_apply_ne_zero hxy g _ n
    rw [ci y] at a₁
    rw [ck x] at a₂
    exact memberColours_injective U _ ((ht _ a₁ a₂).trans (ck y).symm)
  · have a₂ := listMap_autLetter_unipotent_symm_apply_ne_zero hxy g _ n
    rw [ck x] at a₁
    rw [ci y] at a₂
    exact memberColours_injective U _ ((hb _ a₂ a₁).trans (ci x).symm)

/-! ### The two members of a string -/

omit [BraidedCategory C] in
/-- A class without closed components which admits a fresh colour `none` at one letter of each
of its two coloured words, and the given colours at the other letters, has a family of objects
with two members `x ≠ y`, the given objects `X` and `Y`, and members for the letters on the
left and on the right of the marked letters of the two words which realise the coloured words:
the class admits `x` at both marked letters and `y` at both, and the members at the two marked
letters are tied to each other, as the two ends of one string. -/
theorem exists_members_of_admits_none {s : Bool} {l₁ l₂ r₁ r₂ : List (C × Bool)}
    {f : FramedHom (l₁.map Prod.snd ++ s :: l₂.map Prod.snd)
      (r₁.map Prod.snd ++ s :: r₂.map Prod.snd)} (hc : f.NoCircles)
    (hA : f.Admits ((l₁.map Prod.fst).map some ++ none :: (l₂.map Prod.fst).map some)
      ((r₁.map Prod.fst).map some ++ none :: (r₂.map Prod.fst).map some)) (X Y : C) :
    ∃ (U : Mat_ C) (x y : U.ι), x ≠ y ∧ U.X x = X ∧ U.X y = Y ∧
      ∃ (kL : (listObj (valuationObj U) (l₁.map Prod.snd)).ι)
        (kR : (listObj (valuationObj U) (l₂.map Prod.snd)).ι)
        (kL' : (listObj (valuationObj U) (r₁.map Prod.snd)).ι)
        (kR' : (listObj (valuationObj U) (r₂.map Prod.snd)).ι),
        memberWord U _ kL = l₁ ∧ memberWord U _ kR = l₂ ∧ memberWord U _ kL' = r₁ ∧
        memberWord U _ kR' = r₂ ∧
        ∀ z z' : U.ι, (z = x ∧ z' = y ∨ z = y ∧ z' = x) →
          f.Admits (memberColours U _ kL ++ z :: memberColours U _ kR)
            (memberColours U _ kL' ++ z :: memberColours U _ kR') ∧
          (∀ γ : List U.ι, f.Admits (memberColours U _ kL ++ z :: memberColours U _ kR) γ →
            List.Forall₂ (fun a b => a = b ∨ (a = x ∧ b = y) ∨ (a = y ∧ b = x)) γ
              (memberColours U _ kL' ++ z' :: memberColours U _ kR') →
            γ = memberColours U _ kL' ++ z :: memberColours U _ kR') ∧
          ∀ γ : List U.ι,
            List.Forall₂ (fun a b => a = b ∨ (a = x ∧ b = y) ∨ (a = y ∧ b = x))
              (memberColours U _ kL ++ z :: memberColours U _ kR) γ →
            f.Admits γ (memberColours U _ kL' ++ z' :: memberColours U _ kR') →
            γ = memberColours U _ kL ++ z' :: memberColours U _ kR := by
  classical
  have hc' := hc
  obtain ⟨a, T, hT⟩ := hc'
  obtain ⟨c', hb, ht⟩ := (hT.admits_iff.1 hA).exists_colWord
  obtain ⟨β, e₀, e₁, L₁, L₂, R₁, R₂, hF₀, hF₁, hβ, hL₁, hL₂, hR₁, hR₂⟩ :=
    T.toTangleB.exists_faceEnds_eq_append_of_colWord c' hb ht
  obtain ⟨hLβ, hRβ⟩ := T.toTangleB.fst_ne_of_faceEnds_eq_append hF₀ hF₁
  have m₀ : (β, e₀) ∈ T.toTangleB.faceEnds false := by rw [hF₀]; simp
  have m₁ : (β, e₁) ∈ T.toTangleB.faceEnds true := by rw [hF₁]; simp
  let U : Mat_ C := ⟨Fin a ⊕ Bool, Sum.elim (fun i => (c' i).getD X) fun b => cond b Y X⟩
  have hU : Nonempty U.ι := ⟨Sum.inr false⟩
  have len : ∀ {L : List (Fin a × Bool)} {l : List (C × Bool)},
      L.map (fun e => c' e.1) = (l.map Prod.fst).map some →
      (L.map fun e => (Sum.inl e.1 : U.ι)).length = (l.map Prod.snd).length := by
    intro L l h
    have := congrArg List.length h
    simpa using this
  obtain ⟨kL, hkL⟩ := exists_memberColours_eq U (len hL₁)
  obtain ⟨kR, hkR⟩ := exists_memberColours_eq U (len hL₂)
  obtain ⟨kL', hkL'⟩ := exists_memberColours_eq U (len hR₁)
  obtain ⟨kR', hkR'⟩ := exists_memberColours_eq U (len hR₂)
  have word : ∀ {L : List (Fin a × Bool)} {l : List (C × Bool)}
      (k : (listObj (valuationObj U) (l.map Prod.snd)).ι),
      L.map (fun e => c' e.1) = (l.map Prod.fst).map some →
      memberColours U (l.map Prod.snd) k = L.map (fun e => (Sum.inl e.1 : U.ι)) →
      memberWord U (l.map Prod.snd) k = l := by
    intro L l k h hk
    refine (memberWord_eq_iff U).2 ⟨?_, rfl⟩
    rw [hk, List.map_map]
    exact map_getD_eq X h
  refine ⟨U, Sum.inr false, Sum.inr true, fun h => Bool.noConfusion (Sum.inr.inj h), rfl, rfl,
    kL, kR, kL', kR', word kL hL₁ hkL, word kR hL₂ hkR, word kL' hR₁ hkL', word kR' hR₂ hkR',
    fun z z' hz => ?_⟩
  have hzz : ∀ i : Fin a, (Sum.inl i : U.ι) ≠ z ∧ (Sum.inl i : U.ι) ≠ z' := by
    rcases hz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact fun i => ⟨Sum.inl_ne_inr, Sum.inl_ne_inr⟩
  have hrel : ∀ p q : U.ι,
      (p = q ∨ (p = Sum.inr false ∧ q = Sum.inr true) ∨ (p = Sum.inr true ∧ q = Sum.inr false)) →
      (p = q ∨ (p = z ∧ q = z') ∨ (p = z' ∧ q = z)) := by
    rcases hz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact fun p q h => h
    · exact fun p q h => h.imp id Or.symm
  rw [hkL, hkR, hkL', hkR']
  refine ⟨?_, fun γ h hR => ?_, fun γ hR h => ?_⟩
  · have h := hT.admits_iff.2 (T.toTangleB.admits_colWord
      (fun i => if i = β then z else (Sum.inl i : U.ι)))
    rw [T.toTangleB.colWord_ite_map_fst hF₀ hLβ, T.toTangleB.colWord_ite_map_fst hF₁ hRβ] at h
    exact h
  · rw [← T.toTangleB.colWord_ite_map_fst hF₀ hLβ] at h
    rw [← T.toTangleB.colWord_ite_map_fst hF₁ hRβ] at hR ⊢
    exact Admits.eq_colWord_of_forall₂_top m₀ Sum.inl (fun i => (hzz i).1) (fun i => (hzz i).2)
      (hT.admits_iff.1 h) (hR.imp hrel)
  · rw [← T.toTangleB.colWord_ite_map_fst hF₁ hRβ] at h
    rw [← T.toTangleB.colWord_ite_map_fst hF₀ hLβ] at hR ⊢
    exact Admits.eq_colWord_of_forall₂_bot m₁ Sum.inl (fun i => (hzz i).1) (fun i => (hzz i).2)
      (hT.admits_iff.1 h) (hR.imp hrel)

/-! ### Naturality of the value in the colour of a string -/

/-- **Naturality of the value in the colour of a string, sign `true`.** Let `f` be a class of
framed tangles without closed components in which one string joins a letter of sign `true` of
the lower word to a letter of sign `true` of the upper word: the class admits the colours of
the two coloured words with a new colour `none` at these two letters. For a morphism
`g : X ⟶ Y`, the value of `f` with the string coloured `X`, followed by `g` at the letter of
the upper word, is `g` at the letter of the lower word followed by the value of `f` with the
string coloured `Y`. -/
theorem cval_comp_letterMap_true (hθ : TensorCat.IsRibbon θ) {v w : List Bool}
    {f : FramedHom v w} (hc : f.NoCircles) {l₁ l₂ r₁ r₂ : List (C × Bool)} {X Y : C} (g : X ⟶ Y)
    (hA : f.Admits ((l₁.map Prod.fst).map some ++ none :: (l₂.map Prod.fst).map some)
      ((r₁.map Prod.fst).map some ++ none :: (r₂.map Prod.fst).map some))
    (hv : (l₁ ++ (X, true) :: l₂).map Prod.snd = v)
    (hw : (r₁ ++ (X, true) :: r₂).map Prod.snd = w) :
    f.cval hθ (l₁ ++ (X, true) :: l₂) (r₁ ++ (X, true) :: r₂) ≫
        letterMap signedObj r₁ (x := (X, true)) (y := (Y, true)) g r₂ =
      letterMap signedObj l₁ (x := (X, true)) (y := (Y, true)) g l₂ ≫
        f.cval hθ (l₁ ++ (Y, true) :: l₂) (r₁ ++ (Y, true) :: r₂) := by
  have hv' : l₁.map Prod.snd ++ true :: l₂.map Prod.snd = v := by
    rw [← hv, List.map_append, List.map_cons]
  have hw' : r₁.map Prod.snd ++ true :: r₂.map Prod.snd = w := by
    rw [← hw, List.map_append, List.map_cons]
  subst hv' hw'
  obtain ⟨U, x, y, hxy, rfl, rfl, kL, kR, kL', kR', wL, wR, wL', wR', H⟩ :=
    exists_members_of_admits_none hc hA X Y
  obtain ⟨h₀, ht, hb⟩ := H x y (Or.inl ⟨rfl, rfl⟩)
  have key := cval_comp_letterMap_of_members hθ U hxy g hc kL kR kL' kR' h₀
    (H y x (Or.inr ⟨rfl, rfl⟩)).1 ht hb
  rw [wL, wR, wL', wR'] at key
  exact key

/-- **Naturality of the value in the colour of a string, sign `false`.** Let `f` be a class of
framed tangles without closed components in which one string joins a letter of sign `false` of
the lower word to a letter of sign `false` of the upper word: the class admits the colours of
the two coloured words with a new colour `none` at these two letters. The string contributes
the dual of its colour. For a morphism `g : X ⟶ Y`, the value of `f` with the string coloured
`Y`, followed by the dual of `g` at the letter of the upper word, is the dual of `g` at the
letter of the lower word followed by the value of `f` with the string coloured `X`. -/
theorem cval_comp_letterMap_false (hθ : TensorCat.IsRibbon θ) {v w : List Bool}
    {f : FramedHom v w} (hc : f.NoCircles) {l₁ l₂ r₁ r₂ : List (C × Bool)} {X Y : C} (g : X ⟶ Y)
    (hA : f.Admits ((l₁.map Prod.fst).map some ++ none :: (l₂.map Prod.fst).map some)
      ((r₁.map Prod.fst).map some ++ none :: (r₂.map Prod.fst).map some))
    (hv : (l₁ ++ (X, false) :: l₂).map Prod.snd = v)
    (hw : (r₁ ++ (X, false) :: r₂).map Prod.snd = w) :
    f.cval hθ (l₁ ++ (Y, false) :: l₂) (r₁ ++ (Y, false) :: r₂) ≫
        letterMap signedObj r₁ (x := (Y, false)) (y := (X, false)) (rightAdjointMate g) r₂ =
      letterMap signedObj l₁ (x := (Y, false)) (y := (X, false)) (rightAdjointMate g) l₂ ≫
        f.cval hθ (l₁ ++ (X, false) :: l₂) (r₁ ++ (X, false) :: r₂) := by
  have hv' : l₁.map Prod.snd ++ false :: l₂.map Prod.snd = v := by
    rw [← hv, List.map_append, List.map_cons]
  have hw' : r₁.map Prod.snd ++ false :: r₂.map Prod.snd = w := by
    rw [← hw, List.map_append, List.map_cons]
  subst hv' hw'
  obtain ⟨U, x, y, hxy, rfl, rfl, kL, kR, kL', kR', wL, wR, wL', wR', H⟩ :=
    exists_members_of_admits_none hc hA X Y
  obtain ⟨h₁, ht, hb⟩ := H y x (Or.inr ⟨rfl, rfl⟩)
  have key := cval_comp_letterMap_of_members_false hθ U hxy g hc kL kR kL' kR'
    (H x y (Or.inl ⟨rfl, rfl⟩)).1 h₁ ht hb
  rw [wL, wR, wL', wR'] at key
  exact key

end FramedHom

end TangleB
