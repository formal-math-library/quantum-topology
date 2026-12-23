/-
Contractions of one graph carried out in another one, vertex by vertex.
-/
import Canon.Lemmas.StringNet.Planar.Ring
import Canon.Lemmas.StringNet.WordPairing

/-!
# Contractions in stages

Let the darts of a cell decomposition be darts of another one, with the same edges, and let every
vertex of the first dual graph be contracted from vertices of the second one.  Then a contraction of
the first graph is carried to the second one, where every vertex is contracted in its turn.

## Main definitions

* `StringNet.Contraction.append`: a contraction in front of further ends.

## Main results

* `StringNet.Contraction.exists_map`: the contraction that is carried to the other graph.
* `StringNet.Contraction.exists_join_map`: a vertex that is a vertex of the other graph.
-/

universe v u t

namespace StringNet.Contraction

open CategoryTheory MonoidalCategory Autonomous

variable {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F} {base : F → D}

/-- A contraction in front of the ends `c`. -/
def append (c : List D) : ∀ {a b : List D} (_ : Contraction M base a b),
    Contraction M base (a ++ c) (b ++ c)
  | _, _, refl a => refl (a ++ c)
  | _, _, trans s s' => (append c s).trans (append c s')
  | _, _, cons d s => (append c s).cons d
  | _, _, cap d a => cap d (a ++ c)
  | _, _, join f d w a h => (join f d w (a ++ c) h).trans (ofEq (List.append_assoc w a c).symm)

/-- A contraction in front of further ends uses the same vertices. -/
theorem faces_append (c : List D) {a b : List D} (s : Contraction M base a b) :
    (s.append c).faces = s.faces := by
  induction s with
  | refl a => rfl
  | trans s s' ih ih' => simp only [append, faces, ih, ih']
  | cons d s ih => exact ih
  | cap d a => rfl
  | join f d w a h => simp only [append, faces, faces_ofEq, List.append_nil]

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {L : D → C}
  {e : ∀ d, L (M.flip d) ⊗ L d ⟶ 𝟙_ C} {ψ : ∀ f, 𝟙_ C ⟶ listObj L (walk M (base f))}

omit [Finite D] in
private theorem append_aux {X Y W W' A : C} (i : W' ≅ W ⊗ A) (c : X ⊗ Y ⟶ 𝟙_ C) :
    (α_ _ _ _).inv ≫ c ▷ W' ≫ (λ_ _).hom =
      (X ◁ (Y ◁ i.hom ≫ (α_ _ _ _).inv) ≫ (α_ _ _ _).inv) ≫
        ((α_ _ _ _).inv ≫ c ▷ W ≫ (λ_ _).hom) ▷ A ≫ i.inv := by
  calc
    _ = (α_ _ _ _).inv ≫ (c ▷ W' ≫ 𝟙_ C ◁ i.hom) ≫ (λ_ _).hom ≫ i.inv := by simp
    _ = _ := by
      rw [← whisker_exchange]
      monoidal

/-- The morphism of a contraction in front of further ends. -/
theorem eval_append (c : List D) {a b : List D} (s : Contraction M base a b) :
    (s.append c).eval L e ψ =
      (appIso L a c).hom ≫ s.eval L e ψ ▷ listObj L c ≫ (appIso L b c).inv := by
  induction s with
  | refl a => simp [append, eval]
  | trans s s' ih ih' => simp [append, eval, ih, ih']
  | cons d s ih =>
    simp only [append, eval, ih, appIso_cons_hom, appIso_cons_inv, List.cons_append]
    monoidal
  | cap d a => exact append_aux (appIso L a c) (e d)
  | join f d w a h =>
    have h' : (appIso L w (a ++ c)).inv ≫ (castIso L (List.append_assoc w a c).symm).hom =
        _ ◁ (appIso L a c).hom ≫ (α_ _ _ _).inv ≫ (appIso L w a).inv ▷ listObj L c ≫
          (appIso L (w ++ a) c).inv := by
      rw [Iso.inv_comp_eq, appIso_eq L w a c]
      simp
    change (_ ▷ _ ≫ (appIso L w (a ++ c)).inv) ≫ (ofEq _).eval L e ψ = _
    rw [eval_ofEq, Category.assoc, h', ← whisker_exchange_assoc]
    simp only [eval, appIso_cons_hom, List.cons_append]
    monoidal

variable {D' V' E' F' : Type t} [Finite D'] {M' : CombinatorialMapB D' V' E' F'} {base' : F' → D'}

omit [Finite D] in
private theorem castIso_comp_heq {a b : List D} (h : a = b) {X : C} (f : listObj L b ⟶ X) :
    HEq ((castIso L h).hom ≫ f) f := by
  subst h
  simp

omit [Finite D] in
private theorem comp_castIso_heq {a b : List D} (h : a = b) {X : C} (f : X ⟶ listObj L a) :
    HEq (f ≫ (castIso L h).hom) f := by
  subst h
  simp

private theorem heq_cons {X Y X' Y' : C} (hX : X = X') (hY : Y = Y') (Z : C) {f : X ⟶ Y}
    {f' : X' ⟶ Y'} (h : HEq f f') : HEq (Z ◁ f) (Z ◁ f') := by
  subst hX hY
  rw [eq_of_heq h]

private theorem heq_cap {X X' Y A A' : C} (hX : X = X') (hA : A = A') {c : X ⊗ Y ⟶ 𝟙_ C}
    {c' : X' ⊗ Y ⟶ 𝟙_ C} (h : HEq c c') :
    HEq ((α_ _ _ _).inv ≫ c ▷ A ≫ (λ_ _).hom) ((α_ _ _ _).inv ≫ c' ▷ A' ≫ (λ_ _).hom) := by
  subst hX hA
  rw [eq_of_heq h]

private theorem heq_join {X X' A A' W W' Z Z' : C} (hX : X = X') (hA : A = A') (hW : W = W')
    (hZ : Z = Z') {g : X ⊗ 𝟙_ C ⟶ W} {J : X' ⟶ W'} (hg : HEq g ((ρ_ X').hom ≫ J))
    {i : Z ≅ W ⊗ A} {i' : Z' ≅ W' ⊗ A'} (hi : HEq i.hom i'.hom) :
    HEq ((X ◁ (λ_ A).inv ≫ (α_ _ _ _).inv) ≫ g ▷ A ≫ i.inv) (J ▷ A' ≫ i'.inv) := by
  subst hX hA hW hZ
  rw [eq_of_heq hg, Iso.ext (eq_of_heq hi)]
  refine heq_of_eq ?_
  simp

private theorem heq_contractLeg {X X' A A' B B' : C} (hX : X = X') (hA : A = A') (hB : B = B')
    {c : X ⊗ A ⟶ 𝟙_ C} {c' : X' ⊗ A' ⟶ 𝟙_ C} (hc : HEq c c') {φ : 𝟙_ C ⟶ A ⊗ B}
    {φ' : 𝟙_ C ⟶ A' ⊗ B'} (hφ : HEq φ φ') :
    HEq ((ρ_ _).hom ≫ contractLeg c φ) ((ρ_ _).hom ≫ contractLeg c' φ') := by
  subst hX hA hB
  rw [eq_of_heq hc, eq_of_heq hφ]

/-- A vertex that is a vertex of the other graph is joined there. -/
theorem exists_join_map (κ : D' → D) (hκ : ∀ x, κ (M'.flip x) = M.flip (κ x)) {L' : D' → C}
    (hL : ∀ x, L' x = L (κ x)) {e' : ∀ x, L' (M'.flip x) ⊗ L' x ⟶ 𝟙_ C}
    (he : ∀ x, HEq (e' x) (e (κ x))) {ψ' : ∀ f, 𝟙_ C ⟶ listObj L' (walk M' (base' f))}
    {f : F} {f' : F'} (hf : walk M (base f) = (walk M' (base' f')).map κ) (hψ : HEq (ψ' f') (ψ f))
    (d : D') (w : List D') (h : walk M' (base' f') = d :: w) :
    ∃ g : Contraction M base [M.flip (κ d)] (w.map κ), g.faces = [f] ∧
      HEq (g.eval L e ψ) ((ρ_ _).hom ≫ contractLeg (e' d) (ψ' f' ≫ (castIso L' h).hom)) := by
  obtain rfl : L' = fun x => L (κ x) := funext hL
  have hm (l : List D') : listObj L (l.map κ) = listObj (fun x => L (κ x)) l := listObj_map L κ l
  have h₁ : walk M (base f) = κ d :: w.map κ := by rw [hf, h, List.map_cons]
  refine ⟨(join f (κ d) (w.map κ) [] h₁).trans (ofEq (List.append_nil _)), by
    simp [faces, faces_ofEq], ?_⟩
  have h₂ : (appIso L (w.map κ) []).inv ≫ (castIso L (List.append_nil _)).hom = (ρ_ _).hom := by
    rw [Iso.inv_comp_eq, appIso_nil_right]
    simp
  rw [eval, eval_ofEq, eval, Category.assoc, h₂, rightUnitor_naturality]
  refine heq_contractLeg (congrArg L (hκ d).symm) rfl (hm w) (he d).symm ?_
  exact (comp_castIso_heq h₁ _).trans (hψ.symm.trans (comp_castIso_heq h _).symm)

/-- **A contraction of a graph is carried to another graph** whose vertices can be contracted to the
vertices of the first one. -/
theorem exists_map (κ : D' → D) (hκ : ∀ x, κ (M'.flip x) = M.flip (κ x)) {L' : D' → C}
    (hL : ∀ x, L' x = L (κ x)) {e' : ∀ x, L' (M'.flip x) ⊗ L' x ⟶ 𝟙_ C}
    (he : ∀ x, HEq (e' x) (e (κ x))) {ψ' : ∀ f, 𝟙_ C ⟶ listObj L' (walk M' (base' f))}
    {G : F' → List F} {a b : List D'} (s : Contraction M' base' a b)
    (hG : ∀ f ∈ s.faces, ∀ d w (h : walk M' (base' f) = d :: w),
      ∃ g : Contraction M base [M.flip (κ d)] (w.map κ), g.faces = G f ∧
        HEq (g.eval L e ψ) ((ρ_ _).hom ≫ contractLeg (e' d) (ψ' f ≫ (castIso L' h).hom))) :
    ∃ t : Contraction M base (a.map κ) (b.map κ), t.faces = s.faces.flatMap G ∧
      HEq (t.eval L e ψ) (s.eval L' e' ψ') := by
  obtain rfl : L' = fun x => L (κ x) := funext hL
  have hm (l : List D') : listObj L (l.map κ) = listObj (fun x => L (κ x)) l := listObj_map L κ l
  induction s with
  | refl a =>
    refine ⟨refl _, rfl, ?_⟩
    simp only [eval]
    rw [hm]
  | trans s s' ih ih' =>
    obtain ⟨t, ht, h⟩ := ih fun f hf => hG f (List.mem_append_left _ hf)
    obtain ⟨t', ht', h'⟩ := ih' fun f hf => hG f (List.mem_append_right _ hf)
    exact ⟨t.trans t', by simp only [faces, ht, ht', List.flatMap_append],
      heq_comp (hm _) (hm _) (hm _) h h'⟩
  | cons d s ih =>
    obtain ⟨t, ht, h⟩ := ih hG
    exact ⟨t.cons (κ d), ht, heq_cons (hm _) (hm _) _ h⟩
  | cap d a =>
    have h : (M'.flip d :: d :: a).map κ = M.flip (κ d) :: κ d :: a.map κ := by simp [hκ]
    refine ⟨(ofEq h).trans (cap (κ d) _), by simp [faces, faces_ofEq], ?_⟩
    rw [eval, eval_ofEq]
    exact (castIso_comp_heq h _).trans (heq_cap (congrArg L (hκ d).symm) (hm a) (he d).symm)
  | join f d w a hw =>
    obtain ⟨g, hg, h⟩ := hG f (List.mem_singleton_self f) d w hw
    have h₁ : (M'.flip d :: a).map κ = [M.flip (κ d)] ++ a.map κ := by simp [hκ]
    have h₂ : w.map κ ++ a.map κ = (w ++ a).map κ := List.map_append.symm
    refine ⟨(ofEq h₁).trans ((g.append (a.map κ)).trans (ofEq h₂)), ?_, ?_⟩
    · simp [faces, faces_ofEq, faces_append, hg]
    · rw [eval, eval_ofEq, eval, eval_ofEq, eval_append]
      refine (castIso_comp_heq h₁ _).trans ((comp_castIso_heq h₂ _).trans ?_)
      exact heq_join (congrArg L (hκ d).symm) (hm a) (hm w) (by rw [h₂, hm]) h
        (heq_appIso_map κ L w a)

end StringNet.Contraction
