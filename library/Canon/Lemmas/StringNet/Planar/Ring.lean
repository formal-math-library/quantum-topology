/-
The contraction of a graph made of a ring of vertices between two vertices.
-/
import Canon.Lemmas.StringNet.Planar.Crossing

/-!
# A ring of vertices between two vertices

A graph on the sphere has two vertices and, between them, a ring of vertices with four legs, each
joined to the two vertices and to its neighbours in the ring.  Its value is that of the first vertex
with the ring around it, paired with the second vertex.

## Main definitions

* `StringNet.Contraction.ring`: the contraction of the graph.

## Main results

* `StringNet.Contraction.comp_eval_ring`: its value.
-/

universe v u t t'

namespace StringNet

open CategoryTheory MonoidalCategory Autonomous

namespace Contraction

variable {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F} {base : F → D}

/-- Words that are equal. -/
def ofEq {a b : List D} (h : a = b) : Contraction M base a b :=
  h ▸ refl a

/-- The morphism between words that are equal. -/
theorem eval_ofEq {C : Type u} [Category.{v} C] [MonoidalCategory C] (L : D → C)
    (e : ∀ d, L (M.flip d) ⊗ L d ⟶ 𝟙_ C) (ψ : ∀ f, 𝟙_ C ⟶ listObj L (walk M (base f)))
    {a b : List D} (h : a = b) :
    (ofEq h : Contraction M base a b).eval L e ψ = (castIso L h).hom := by
  subst h
  rfl

/-- Words that are equal need no vertices. -/
theorem faces_ofEq {a b : List D} (h : a = b) : (ofEq h : Contraction M base a b).faces = [] := by
  subst h
  rfl

variable {ι : Type t'} {s : ι → ι} {B R T : ι → D} {W : ι → F}
  (h : ∀ x, walk M (base (W x)) = [B x, R x, T x, M.flip (R (s x))])

/-- The first vertex with the ring of the vertices `W x` around it, and the vertex in the face `f`
at the end. -/
def ring (n : ℕ) (x : ι) (f : F) (d : D) (w : List D) (hf : walk M (base f) = d :: w)
    (hT : (List.iterate s x (n + 1)).map T ++ [M.flip (R (s^[n + 1] x))] =
      ((d :: w).map M.flip).reverseAux [M.flip (R x)]) :
    Contraction M base ((List.iterate s x (n + 1)).map fun x => M.flip (B x)) [] :=
  (join (W x) (B x) _ _ (h x)).trans <| (((crossings h n (s x)).cons (T x)).cons (R x)).trans <|
    (((ofEq hT).trans (close f d w [M.flip (R x)] hf)).cons (R x)).trans <|
      (ofEq (by rw [M.flip_flip])).trans (cap (M.flip (R x)) [])

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- A morphism to a product with an object that has a dual, from the outside. -/
theorem comp_whiskerLeft_eq {K P S Y Z : C} [ExactPairing K P] (X : S ⟶ K ⊗ Y) (g : Y ⟶ Z) :
    X ≫ K ◁ g = (λ_ S).inv ≫ η_ K P ▷ S ≫ (α_ _ _ _).hom ≫
      K ◁ (P ◁ X ≫ (α_ _ _ _).inv ≫ ε_ K P ▷ Y ≫ (λ_ _).hom ≫ g) := by
  have h : (λ_ S).inv ≫ η_ K P ▷ S ≫ (α_ _ _ _).hom ≫
      K ◁ (P ◁ X ≫ (α_ _ _ _).inv ≫ ε_ K P ▷ Y ≫ (λ_ _).hom) = X :=
    (tensorLeftHomEquiv S K P Y).apply_symm_apply X
  conv_lhs => rw [← h]
  simp only [Category.assoc, MonoidalCategory.whiskerLeft_comp]

variable {L : D → C} {e : ∀ d, L (M.flip d) ⊗ L d ⟶ 𝟙_ C}
  {ψ : ∀ f, 𝟙_ C ⟶ listObj L (walk M (base f))} (p : ∀ d, ExactPairing (L d) (L (M.flip d)))

/-- The nested pairing with the vertex in the face `f`. -/
noncomputable def closing (ψ : ∀ f, 𝟙_ C ⟶ listObj L (walk M (base f))) (f : F) {w : List D}
    (hf : walk M (base f) = w) : listObj (fun d => L (M.flip d)) w.reverse ⟶ 𝟙_ C :=
  (ρ_ _).inv ≫ _ ◁ (ψ f ≫ (castIso L hf).hom) ≫ wordEval L (fun d => L (M.flip d)) p w

/-- The last vertex closes the word in front of an end. -/
theorem appIso_inv_comp_eval_close (hp : ∀ d, (p d).evaluation = e d) (f : F) (d : D) (w : List D)
    (hf : walk M (base f) = d :: w) {t : List D} {b b' : D} (hb : b = b')
    (ht : t = (d :: w).reverse.map M.flip)
    (h' : t ++ [b] = ((d :: w).map M.flip).reverseAux [b']) :
    (appIso L t [b]).inv ≫ (castIso L h').hom ≫ (close f d w [b'] hf).eval L e ψ =
      ((castIso L ht).hom ≫ (mapIso L M.flip (d :: w).reverse).inv ≫ closing p ψ f hf) ▷ _ ≫
        (λ_ _).hom ≫ (castIso L (congrArg (fun b => [b]) hb)).hom := by
  subst hb ht
  have h1 := reverseIso_comp_eval_close (e := e) (ψ := ψ) L p hp f d w [b] hf
  rw [reverseIso_hom, Category.assoc, Category.assoc] at h1
  refine (cancel_epi ((mapIso L M.flip (d :: w).reverse).hom ▷ listObj L [b])).1 (h1.trans ?_)
  rw [castIso_refl, castIso_refl, Iso.refl_hom, Iso.refl_hom, Category.comp_id, Category.id_comp,
    ← comp_whiskerRight_assoc, Iso.hom_inv_id_assoc, closing]
  monoidal

private theorem ring_aux {K P P' S A B Y : C} [ExactPairing K P] (φ : 𝟙_ C ⟶ A) (m : A ⟶ S)
    (X : S ⟶ K ⊗ Y) (Z : Y ⟶ P ⊗ 𝟙_ C) (c : K ⊗ P ⟶ 𝟙_ C) (cl : 𝟙_ C ⟶ P ⊗ K)
    (hcl : ∀ g : P ⟶ P, η_ K P ≫ K ◁ g ≫ c = cl ≫ g ▷ K ≫ ε_ K P) (cr : P ⊗ A ⟶ B ⊗ P')
    (j : P' ⟶ P) (τ : B ⟶ 𝟙_ C)
    (h : P ◁ m ≫ P ◁ X ≫ (α_ _ _ _).inv ≫ ε_ K P ▷ Y ≫ (λ_ _).hom ≫ Z =
      cr ≫ τ ▷ P' ≫ (λ_ _).hom ≫ j ≫ (ρ_ P).inv) :
    φ ≫ m ≫ X ≫ K ◁ Z ≫ K ◁ (ρ_ P).hom ≫ c =
      (cl ≫ ((ρ_ P).inv ≫ P ◁ φ ≫ cr) ▷ K ≫ (α_ _ _ _).hom ≫ B ◁ (j ▷ K ≫ ε_ K P) ≫
        (ρ_ _).hom) ≫ τ := by
  have h1 := comp_whiskerLeft_eq (K := K) (P := P) X Z
  have h2 := hcl ((ρ_ P).inv ≫ P ◁ φ ≫ cr ≫ τ ▷ P' ≫ (λ_ _).hom ≫ j)
  calc
    _ = φ ≫ m ≫ (X ≫ K ◁ Z) ≫ K ◁ (ρ_ P).hom ≫ c := by simp only [Category.assoc]
    _ = η_ K P ⊗≫ K ◁ (P ◁ φ ≫ P ◁ m ≫ P ◁ X ≫ (α_ _ _ _).inv ≫ ε_ K P ▷ Y ≫ (λ_ _).hom ≫ Z ≫
        (ρ_ P).hom) ≫ c := by
      rw [h1]
      calc
        _ = 𝟙 _ ⊗≫ (𝟙_ C ◁ (φ ≫ m) ≫ η_ K P ▷ S) ⊗≫
            K ◁ (P ◁ X ≫ (α_ _ _ _).inv ≫ ε_ K P ▷ Y ≫ (λ_ _).hom ≫ Z ≫ (ρ_ P).hom) ≫ c := by
          monoidal
        _ = _ := by
          rw [whisker_exchange]
          monoidal
    _ = η_ K P ≫ K ◁ ((ρ_ P).inv ≫ P ◁ φ ≫ cr ≫ τ ▷ P' ≫ (λ_ _).hom ≫ j) ≫ c := by
      rw [reassoc_of% h]
      monoidal
    _ = _ := by
      rw [h2]
      calc
        _ = cl ≫ ((ρ_ P).inv ≫ P ◁ φ ≫ cr) ▷ K ⊗≫
            (τ ▷ (P' ⊗ K) ≫ 𝟙_ C ◁ (j ▷ K ≫ ε_ K P)) ⊗≫ 𝟙 _ := by
          monoidal
        _ = _ := by
          rw [← whisker_exchange]
          monoidal

/-- **The value of a graph with a ring of vertices between two vertices**: the first vertex with the
ring around it, paired with the second one. -/
theorem comp_eval_ring (hp : ∀ d, (p d).evaluation = e d) (n : ℕ) (x : ι) (f : F) (d : D)
    (w : List D) (hf : walk M (base f) = d :: w) (hx : s^[n + 1] x = x)
    (ht : (List.iterate s x (n + 1)).map T = (d :: w).reverse.map M.flip)
    (hT : (List.iterate s x (n + 1)).map T ++ [M.flip (R (s^[n + 1] x))] =
      ((d :: w).map M.flip).reverseAux [M.flip (R x)])
    [E : ExactPairing (L (R x)) (L (M.flip (R x)))] (hE : E.evaluation = e (R x))
    (cl : 𝟙_ C ⟶ L (M.flip (R x)) ⊗ L (R x))
    (hcl : ∀ g : L (M.flip (R x)) ⟶ L (M.flip (R x)),
      η_ (L (R x)) (L (M.flip (R x))) ≫ L (R x) ◁ g ≫
        eqToHom (by rw [M.flip_flip]) ≫ e (M.flip (R x)) = cl ≫ g ▷ L (R x) ≫ e (R x))
    (φ : 𝟙_ C ⟶ listObj (fun x => L (M.flip (B x))) (List.iterate s x (n + 1))) :
    φ ≫ (mapIso L (fun x => M.flip (B x)) _).hom ≫ (ring h n x f d w hf hT).eval L e ψ =
      (cl ≫ ((ρ_ _).inv ≫ _ ◁ φ ≫ crossThread (A := fun x => L (M.flip (B x)))
          (P := fun x => L (M.flip (R x))) s (pass e ψ h) (n + 1) x) ▷ L (R x) ≫
            (α_ _ _ _).hom ≫ _ ◁ (eqToHom (congrArg (fun x => L (M.flip (R x))) hx) ▷ L (R x) ≫
              e (R x)) ≫ (ρ_ _).hom) ≫
        (mapIso L T _).hom ≫ (castIso L ht).hom ≫ (mapIso L M.flip (d :: w).reverse).inv ≫
          closing p ψ f hf := by
  have h1 := mapIso_comp_eval_crossings (L := L) e ψ h (n + 1) x
  have h2 := appIso_inv_comp_eval_close (e := e) (ψ := ψ) p hp f d w hf
    (congrArg (fun x => M.flip (R x)) hx) ht hT
  have h3 : ∀ {r : D} (hr : R x = r) (c : L r ⊗ L (M.flip (R x)) ⟶ 𝟙_ C),
      (castIso L (congrArg (fun r => [r, M.flip (R x)]) hr)).hom ≫ (α_ _ _ _).inv ≫ c ▷ 𝟙_ C ≫
          (λ_ _).hom = L (R x) ◁ (ρ_ _).hom ≫ eqToHom (by rw [hr]) ≫ c := by
    rintro _ rfl c
    change 𝟙 _ ≫ _ = _ ≫ 𝟙 _ ≫ c
    monoidal
  have h4 : ∀ {b b' : D} (hb : b = b') {X X' : C} (m : X ⟶ X') (t : X' ⟶ 𝟙_ C),
      (m ⊗ₘ (ρ_ (L b)).inv) ≫ t ▷ _ ≫ (λ_ _).hom ≫ (castIso L (congrArg (fun b => [b]) hb)).hom =
        (m ≫ t) ▷ _ ≫ (λ_ _).hom ≫ eqToHom (congrArg L hb) ≫ (ρ_ _).inv := by
    rintro _ _ rfl X X' m t
    change _ ≫ _ ≫ _ ≫ 𝟙 _ = _ ≫ _ ≫ 𝟙 _ ≫ _
    rw [tensorHom_def]
    monoidal
  rw [← hE]
  refine Eq.trans ?_ (ring_aux (P := L (M.flip (R x))) φ
    (mapIso L (fun x => M.flip (B x)) (List.iterate s x (n + 1))).hom
    ((join (W x) (B x) _ _ (h x)).eval L e ψ)
    (((crossings h n (s x)).cons (T x)).eval L e ψ ≫ (castIso L hT).hom ≫
      (close f d w [M.flip (R x)] hf).eval L e ψ)
    _ cl (fun g => (hcl g).trans (by rw [hE])) _ _ _ ?_)
  · have h5 : (ring h n x f d w hf hT).eval L e ψ = (join (W x) (B x) _ _ (h x)).eval L e ψ ≫
        L (R x) ◁ ((crossings h n (s x)).cons (T x)).eval L e ψ ≫
          L (R x) ◁ ((ofEq hT).eval L e ψ ≫ (close f d w [M.flip (R x)] hf).eval L e ψ) ≫
            (ofEq (congrArg (fun r => [r, M.flip (R x)]) (M.flip_flip (R x)).symm)).eval L e ψ ≫
              (cap (M.flip (R x)) []).eval L e ψ := rfl
    rw [h5, eval_ofEq, eval_ofEq]
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [← h3 (M.flip_flip (R x)).symm]
    rfl
  · have h5 : (crossings h (n + 1) x).eval L e ψ = _ ◁ (join (W x) (B x) _ _ (h x)).eval L e ψ ≫
        ((α_ _ _ _).inv ≫ e (R x) ▷ _ ≫ (λ_ _).hom) ≫
          ((crossings h n (s x)).cons (T x)).eval L e ψ := rfl
    have h6 := congrArg (· ≫ (castIso L hT).hom ≫ (close f d w [M.flip (R x)] hf).eval L e ψ) h1
    rw [h5, ← hE] at h6
    have h7 : ∀ {X₀ X₁ X₂ X₃ X₄ X₅ X₆ X₇ : C} (f₁ : X₀ ⟶ X₁) (f₂ : X₁ ⟶ X₂) (f₃ : X₂ ⟶ X₃)
        (f₄ : X₃ ⟶ X₄) (f₅ : X₄ ⟶ X₅) (f₆ : X₅ ⟶ X₆) (f₇ : X₆ ⟶ X₇), f₁ ≫ f₂ ≫ f₃ ≫ f₄ ≫ f₅ ≫
          f₆ ≫ f₇ = (f₁ ≫ f₂ ≫ (f₃ ≫ f₄ ≫ f₅) ≫ f₆) ≫ f₇ := by
      intros
      simp only [Category.assoc]
    refine (h7 _ _ _ _ _ _ _).trans (h6.trans ?_)
    simp only [Category.assoc]
    exact congrArg (_ ≫ ·) ((congrArg (_ ≫ ·) h2).trans
      (h4 (congrArg (fun x => M.flip (R x)) hx) _ _))

end Contraction

end StringNet
