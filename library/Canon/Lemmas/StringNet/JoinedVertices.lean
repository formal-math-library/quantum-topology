import Canon.Lemmas.StringNet.SphereJoin

/-!
# Joined vertices in terms of letters

Two vertices of a coloured graph at the ends of one strand are joined along the last leg of the
first one and the first leg of the second one. The legs are written as letters, their signs and
labels.

## Main definitions

* `StringNet.joinLetters`: the joined vertex.
* `StringNet.IsJoined`: the relation between the two vertices and the joined one.
-/

universe w v u t

namespace StringNet

open CategoryTheory MonoidalCategory Autonomous TensorCat

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- Joined vertices, up to equalities of the legs. -/
theorem heq_joinVertices {A A' Y Y' X X' B B' T T' : C} (hA : A = A') (hY : Y = Y') (hX : X = X')
    (hB : B = B') (hT : T = T') {e : Y ⊗ X ⟶ 𝟙_ C} {e' : Y' ⊗ X' ⟶ 𝟙_ C} (he : HEq e e')
    {φ₁ : 𝟙_ C ⟶ A ⊗ Y} {φ₁' : 𝟙_ C ⟶ A' ⊗ Y'} (h₁ : HEq φ₁ φ₁') {φ₂ : 𝟙_ C ⟶ X ⊗ B}
    {φ₂' : 𝟙_ C ⟶ X' ⊗ B'} (h₂ : HEq φ₂ φ₂') {i : A ⊗ B ⟶ T} {i' : A' ⊗ B' ⟶ T'} (hi : HEq i i') :
    HEq (joinVertices e φ₁ φ₂ ≫ i) (joinVertices e' φ₁' φ₂' ≫ i') := by
  subst hA hY hX hB hT
  rw [eq_of_heq he, eq_of_heq h₁, eq_of_heq h₂, eq_of_heq hi]

/-- Joined vertices and a renaming of the legs. -/
theorem heq_joinWords_map {D D' : Type*} (g : D → D') (L : D' → C) {x y : D}
    {e : L (g y) ⊗ L (g x) ⟶ 𝟙_ C} {A B : List D}
    {φ₁ : 𝟙_ C ⟶ listObj L (A.map g ++ [g y])} {φ₂ : 𝟙_ C ⟶ listObj L (g x :: B.map g)}
    {φ₁' : 𝟙_ C ⟶ listObj (fun d => L (g d)) (A ++ [y])}
    {φ₂' : 𝟙_ C ⟶ listObj (fun d => L (g d)) (x :: B)} (h₁ : HEq φ₁ φ₁') (h₂ : HEq φ₂ φ₂') :
    HEq (joinWords L e (A.map g) (B.map g) φ₁ φ₂) (joinWords (fun d => L (g d)) e A B φ₁' φ₂') := by
  have hA := listObj_map L g A
  have hB := listObj_map L g B
  have hAy : listObj L (A.map g ++ [g y]) = listObj (fun d => L (g d)) (A ++ [y]) :=
    (congrArg (listObj L) List.map_append.symm).trans (listObj_map L g (A ++ [y]))
  have hAB : listObj L (A.map g ++ B.map g) = listObj (fun d => L (g d)) (A ++ B) :=
    (congrArg (listObj L) List.map_append.symm).trans (listObj_map L g (A ++ B))
  have key : ∀ {P P' : C} (_ : P = P') (Z : C), HEq (P ◁ (ρ_ Z).hom) (P' ◁ (ρ_ Z).hom) := by
    rintro P _ rfl Z
    rfl
  refine heq_joinVertices hA rfl rfl hB hAB HEq.rfl ?_ h₂ ?_
  · exact heq_comp rfl hAy (congrArg (fun P : C => P ⊗ L (g y)) hA) h₁
      (heq_comp hAy (congrArg (fun P : C => P ⊗ (L (g y) ⊗ 𝟙_ C)) hA)
        (congrArg (fun P : C => P ⊗ L (g y)) hA) (heq_appIso_map g L A [y]) (key hA _))
  · exact (heq_inv hAB (congrArg₂ (fun P Q : C => P ⊗ Q) hA hB) (heq_appIso_map g L A B)).symm

variable [RightRigidCategory C] [PivotalCategoryB C]

/-- Two vertices joined along the last leg of the first one and the first leg of the second one, the
two ends of one strand. -/
def joinLetters (s : Bool) (Z : C) (A B : List (Bool × C))
    (φ₁ : 𝟙_ C ⟶ listObj (fun p : Bool × C => signed p.1 p.2) (A ++ [(s, Z)]))
    (φ₂ : 𝟙_ C ⟶ listObj (fun p : Bool × C => signed p.1 p.2) ((!s, Z) :: B)) :
    𝟙_ C ⟶ listObj (fun p : Bool × C => signed p.1 p.2) (A ++ B) :=
  joinWords (fun p : Bool × C => signed p.1 p.2) (signedDualityBack s Z).evaluation A B φ₁ φ₂

/-- The vertex `φ` is made of the vertices `φ₁` and `φ₂` with the letters `w₁` and `w₂`, joined
along the last leg of the first one and the first leg of the second one. -/
def IsJoined (w₁ w₂ : List (Bool × C)) {P₁ P₂ P : C} (φ₁ : 𝟙_ C ⟶ P₁) (φ₂ : 𝟙_ C ⟶ P₂)
    (φ : 𝟙_ C ⟶ P) : Prop :=
  ∃ (s : Bool) (Z : C) (A B : List (Bool × C))
    (ψ₁ : 𝟙_ C ⟶ listObj (fun p : Bool × C => signed p.1 p.2) (A ++ [(s, Z)]))
    (ψ₂ : 𝟙_ C ⟶ listObj (fun p : Bool × C => signed p.1 p.2) ((!s, Z) :: B)),
    w₁ = A ++ [(s, Z)] ∧ w₂ = (!s, Z) :: B ∧ HEq φ₁ ψ₁ ∧ HEq φ₂ ψ₂ ∧
      HEq φ (joinLetters s Z A B ψ₁ ψ₂)

variable {w₁ w₂ w₁' w₂' : List (Bool × C)} {P₁ P₂ P P₁' P₂' P' : C} {φ₁ : 𝟙_ C ⟶ P₁}
  {φ₂ : 𝟙_ C ⟶ P₂} {φ : 𝟙_ C ⟶ P} {φ₁' : 𝟙_ C ⟶ P₁'} {φ₂' : 𝟙_ C ⟶ P₂'} {φ' : 𝟙_ C ⟶ P'}

/-- The joined vertex is determined by the two vertices. -/
theorem IsJoined.heq (h : IsJoined w₁ w₂ φ₁ φ₂ φ) (h' : IsJoined w₁ w₂ φ₁' φ₂' φ')
    (h₁ : HEq φ₁ φ₁') (h₂ : HEq φ₂ φ₂') : HEq φ φ' := by
  obtain ⟨s, Z, A, B, ψ₁, ψ₂, rfl, rfl, hψ₁, hψ₂, hφ⟩ := h
  obtain ⟨s', Z', A', B', ψ₁', ψ₂', e₁, e₂, hψ₁', hψ₂', hφ'⟩ := h'
  obtain ⟨rfl, e⟩ := List.append_inj' e₁ rfl
  obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (List.singleton_injective e)
  obtain rfl := (List.cons.inj e₂).2
  obtain rfl := eq_of_heq (hψ₁.symm.trans (h₁.trans hψ₁'))
  obtain rfl := eq_of_heq (hψ₂.symm.trans (h₂.trans hψ₂'))
  exact hφ.trans hφ'.symm

/-- Equal vertices. -/
theorem IsJoined.congr (h : IsJoined w₁ w₂ φ₁ φ₂ φ) (e₁ : w₁' = w₁) (e₂ : w₂' = w₂)
    (h₁ : HEq φ₁' φ₁) (h₂ : HEq φ₂' φ₂) (h' : HEq φ' φ) : IsJoined w₁' w₂' φ₁' φ₂' φ' := by
  obtain ⟨s, Z, A, B, ψ₁, ψ₂, rfl, rfl, hψ₁, hψ₂, hφ⟩ := h
  exact ⟨s, Z, A, B, ψ₁, ψ₂, e₁, e₂, h₁.trans hψ₁, h₂.trans hψ₂, h'.trans hφ⟩

/-- Two vertices with opposite letters at the ends of their words can be joined. -/
theorem exists_isJoined_of_letters {s : Bool} {Z : C} {A B : List (Bool × C)}
    (h₁ : w₁ = A ++ [(s, Z)]) (h₂ : w₂ = (!s, Z) :: B)
    (e₁ : P₁ = listObj (fun p : Bool × C => signed p.1 p.2) w₁)
    (e₂ : P₂ = listObj (fun p : Bool × C => signed p.1 p.2) w₂)
    (e : P = listObj (fun p : Bool × C => signed p.1 p.2) (A ++ B)) (φ₁ : 𝟙_ C ⟶ P₁)
    (φ₂ : 𝟙_ C ⟶ P₂) : ∃ φ : 𝟙_ C ⟶ P, IsJoined w₁ w₂ φ₁ φ₂ φ := by
  subst h₁ h₂ e₁ e₂ e
  exact ⟨_, s, Z, A, B, φ₁, φ₂, rfl, rfl, HEq.rfl, HEq.rfl, HEq.rfl⟩

/-- The joined vertex. -/
theorem isJoined_joinWords {D : Type*} (g : D → Bool × C) {x y : D}
    (hx : g x = (!(g y).1, (g y).2)) {A B : List D}
    {e : signed (g y).1 (g y).2 ⊗ signed (g x).1 (g x).2 ⟶ 𝟙_ C}
    (he : HEq e (signedDualityBack (g y).1 (g y).2).evaluation)
    (φ₁ : 𝟙_ C ⟶ listObj (fun d => signed (g d).1 (g d).2) (A ++ [y]))
    (φ₂ : 𝟙_ C ⟶ listObj (fun d => signed (g d).1 (g d).2) (x :: B)) :
    IsJoined ((A ++ [y]).map g) ((x :: B).map g) φ₁ φ₂
      (joinWords (fun d => signed (g d).1 (g d).2) e A B φ₁ φ₂) := by
  have key : ∀ {q : Bool × C} (_ : g x = q)
      {e' : signed (g y).1 (g y).2 ⊗ signed q.1 q.2 ⟶ 𝟙_ C} (_ : HEq e e')
      {φ₁' : 𝟙_ C ⟶ listObj (fun p : Bool × C => signed p.1 p.2) (A.map g ++ [g y])}
      {φ₂' : 𝟙_ C ⟶ listObj (fun p : Bool × C => signed p.1 p.2) (q :: B.map g)}
      (_ : HEq φ₁' φ₁) (_ : HEq φ₂' φ₂),
      HEq (joinWords (fun p : Bool × C => signed p.1 p.2) e' (A.map g) (B.map g) φ₁' φ₂')
        (joinWords (fun d => signed (g d).1 (g d).2) e A B φ₁ φ₂) := by
    rintro _ rfl e' he' φ₁' φ₂' h₁ h₂
    obtain rfl := eq_of_heq he'
    exact heq_joinWords_map g (fun p : Bool × C => signed p.1 p.2) h₁ h₂
  have hl (l : List D) : listObj (fun d => signed (g d).1 (g d).2) l =
      listObj (fun p : Bool × C => signed p.1 p.2) (l.map g) :=
    (listObj_map (fun p : Bool × C => signed p.1 p.2) g l).symm
  have h₁ := (hl (A ++ [y])).trans (congrArg (listObj _) List.map_append)
  have h₂ := (hl (x :: B)).trans (congrArg (fun p => listObj _ (p :: B.map g)) hx)
  exact ⟨(g y).1, (g y).2, A.map g, B.map g, φ₁ ≫ eqToHom h₁, φ₂ ≫ eqToHom h₂,
    List.map_append, congrArg (· :: B.map g) hx, (comp_eqToHom_heq _ _).symm,
    (comp_eqToHom_heq _ _).symm,
    (key hx he (comp_eqToHom_heq _ _) (comp_eqToHom_heq _ _)).symm⟩

/-- The pairing of the two ends of a strand, in terms of letters. -/
theorem heq_legPairing_flip {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F}
    (o : Orientation M) (X : E → C) (d : D) :
    HEq (legPairing o X (M.flip d)) (signedDualityBack (o.1 d) (X (M.edge d))).evaluation := by
  have hs : ∀ (b : Bool) (Z : C),
      HEq (signedPairing (!b) Z) (signedDualityBack b Z).evaluation := by
    rintro (_ | _) Z <;> rfl
  refine (eqToHom_comp_heq _ _).trans ?_
  rw [o.2, M.edge_flip_eq]
  exact hs _ _

end StringNet
