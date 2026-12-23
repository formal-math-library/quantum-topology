/-
A strand that passes the strands of a vertex one after the other.
-/
import Canon.Lemmas.StringNet.PassThread
import Canon.Lemmas.StringNet.Planar.Closing

/-!
# Passing the strands of a vertex

In a graph on a surface let the strands of a vertex end at vertices with four legs that stand around
it in a ring, each joined to the next by a strand.  Contracted one after the other, these vertices
are a strand that passes the strands of the first vertex.

## Main definitions

* `StringNet.crossThread`: a strand passes a word of legs.
* `StringNet.Contraction.crossings`: the contraction of the ring.

## Main results

* `StringNet.Contraction.mapIso_comp_eval_crossings`: its morphism.
-/

universe v u t t'

namespace StringNet

open CategoryTheory MonoidalCategory Autonomous

section Thread

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {ι : Type t} {A B P : ι → C}

/-- A strand that passes the legs of a vertex one after the other, the leg `i` by `T i`. -/
def crossThread (s : ι → ι) (T : ∀ i, P i ⊗ A i ⟶ B i ⊗ P (s i)) : ∀ (n : ℕ) (i : ι),
    P i ⊗ listObj A (List.iterate s i n) ⟶ listObj B (List.iterate s i n) ⊗ P (s^[n] i)
  | 0, _ => (ρ_ _).hom ≫ (λ_ _).inv
  | n + 1, i => (α_ _ _ _).inv ≫ T i ▷ _ ≫ (α_ _ _ _).hom ≫ B i ◁ crossThread s T n (s i) ≫
      (α_ _ _ _).inv

end Thread

namespace Contraction

variable {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F} {base : F → D}
  {ι : Type t'} {s : ι → ι} {B R T : ι → D} {W : ι → F}

/-- The vertices `W x` around a vertex with the strands `M.flip (B x)` are contracted one after the
other.  The strand `R x` joins the vertex `W x` to the one before it. -/
def crossings (h : ∀ x, walk M (base (W x)) = [B x, R x, T x, M.flip (R (s x))]) :
    ∀ (n : ℕ) (x : ι), Contraction M base
      (M.flip (R x) :: (List.iterate s x n).map fun x => M.flip (B x))
      ((List.iterate s x n).map T ++ [M.flip (R (s^[n] x))])
  | 0, _ => refl _
  | n + 1, x => ((join (W x) (B x) _ _ (h x)).cons (M.flip (R x))).trans
      ((cap (R x) (T x :: M.flip (R (s x)) :: _)).trans ((crossings h n (s x)).cons (T x)))

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {L : D → C}
  (e : ∀ d, L (M.flip d) ⊗ L d ⟶ 𝟙_ C) (ψ : ∀ f, 𝟙_ C ⟶ listObj L (walk M (base f)))

/-- The strand between the vertices of the ring passes a strand. -/
noncomputable def pass (h : ∀ x, walk M (base (W x)) = [B x, R x, T x, M.flip (R (s x))]) (x : ι) :
    L (M.flip (R x)) ⊗ L (M.flip (B x)) ⟶ L (T x) ⊗ L (M.flip (R (s x))) :=
  _ ◁ contractLeg (e (B x)) (ψ (W x) ≫ (castIso L (h x)).hom) ≫ (α_ _ _ _).inv ≫
    e (R x) ▷ _ ≫ (λ_ _).hom ≫ L (T x) ◁ (ρ_ _).hom

private theorem crossings_aux {P A R T Q W W' X X' Y Y' Z : C} (J : A ⟶ R ⊗ (T ⊗ (Q ⊗ 𝟙_ C)))
    (c : P ⊗ R ⟶ 𝟙_ C) (m : W' ⟶ W) (E : Q ⊗ W ⟶ Z) (f : Q ⊗ W' ⟶ X ⊗ Y) (g : X ⟶ X')
    (u : Y ⟶ Y') (i : X' ⊗ Y' ⟶ Z) (h : Q ◁ m ≫ E = f ≫ (g ⊗ₘ u) ≫ i) :
    P ◁ A ◁ m ≫ P ◁ (J ▷ W ≫ (α_ _ _ _).hom ≫ R ◁ ((α_ _ _ _).hom ≫ T ◁ ((α_ _ _ _).hom ≫
        Q ◁ (λ_ _).hom))) ≫ ((α_ _ _ _).inv ≫ c ▷ _ ≫ (λ_ _).hom) ≫ T ◁ E =
      ((α_ _ _ _).inv ≫ (P ◁ J ≫ (α_ _ _ _).inv ≫ c ▷ _ ≫ (λ_ _).hom ≫ T ◁ (ρ_ _).hom) ▷ _ ≫
        (α_ _ _ _).hom ≫ T ◁ f ≫ (α_ _ _ _).inv) ≫ (T ◁ g ⊗ₘ u) ≫ (α_ _ _ _).hom ≫ T ◁ i := by
  calc
    _ = 𝟙 _ ⊗≫ P ◁ (A ◁ m ≫ J ▷ W) ⊗≫ c ▷ (T ⊗ (Q ⊗ W)) ⊗≫ T ◁ E := by monoidal
    _ = 𝟙 _ ⊗≫ P ◁ J ▷ W' ⊗≫ ((P ⊗ R) ◁ (T ◁ Q ◁ m) ≫ c ▷ (T ⊗ (Q ⊗ W))) ⊗≫ T ◁ E := by
      rw [whisker_exchange]
      monoidal
    _ = 𝟙 _ ⊗≫ P ◁ J ▷ W' ⊗≫ c ▷ (T ⊗ (Q ⊗ W')) ⊗≫ T ◁ (Q ◁ m ≫ E) := by
      rw [whisker_exchange]
      monoidal
    _ = _ := by
      rw [h, tensorHom_def, tensorHom_def]
      monoidal

/-- **The contraction of a ring of vertices** is a strand that passes the strands inside it. -/
theorem mapIso_comp_eval_crossings
    (h : ∀ x, walk M (base (W x)) = [B x, R x, T x, M.flip (R (s x))]) :
    ∀ (n : ℕ) (x : ι), _ ◁ (mapIso L (fun x => M.flip (B x)) (List.iterate s x n)).hom ≫
        (crossings h n x).eval L e ψ =
      crossThread (A := fun x => L (M.flip (B x))) (P := fun x => L (M.flip (R x))) s
          (pass e ψ h) n x ≫
        ((mapIso L T (List.iterate s x n)).hom ⊗ₘ (ρ_ _).inv) ≫
          (appIso L ((List.iterate s x n).map T) [M.flip (R (s^[n] x))]).inv
  | 0, x => by
    change L (M.flip (R x)) ◁ 𝟙 (𝟙_ C) ≫ 𝟙 _ =
      ((ρ_ _).hom ≫ (λ_ _).inv) ≫ (𝟙 (𝟙_ C) ⊗ₘ (ρ_ _).inv) ≫
        (λ_ (L (M.flip (R x)) ⊗ 𝟙_ C)).hom
    monoidal
  | n + 1, x => by
    refine Eq.trans ?_ ((crossings_aux (contractLeg (e (B x)) (ψ (W x) ≫ (castIso L (h x)).hom))
      (e (R x)) _ _ _ _ _ _ (mapIso_comp_eval_crossings h n (s x))).trans ?_)
    · rfl
    · rfl

end Contraction

end StringNet
