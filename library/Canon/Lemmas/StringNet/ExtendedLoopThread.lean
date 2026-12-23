import Canon.StringNet.ExtendedClosedSpace
import Canon.Lemmas.StringNet.ThreadCompose
import Canon.Lemmas.StringNet.ThreadCorner
import Canon.Lemmas.StringNet.ExtendedFunctorial

/-!
# A strand laid around a vertex with an incoming strand: calculus

`StringNet.crossClose` lays a strand around a vertex that has an incoming strand, which the
new strand crosses. This file proves the rules by which such strands are manipulated, in the
generality of an arbitrary crossing morphism, as `StringNet.close` and `StringNet.dressWord`
are manipulated for a vertex without an incoming strand.

## Main results

* `StringNet.crossClose_comp_whiskerRight`: a morphism on the legs after the strand has been
  carried through them may be applied after the strand is closed.
* `StringNet.crossClose_crossClose`: laying a strand around a vertex and then a second strand
  outside the first is laying the pair of strands, which crosses the incoming strand by the
  composite of the two crossings.
* `StringNet.crossClose_natural_strand`, `StringNet.crossClose_natural_strand_closing`,
  `StringNet.crossClose_thread_natural_strand_closing`: the strand may change its colour by
  morphisms that commute with the crossing.
* `StringNet.discCross_natural`, `StringNet.discCross_tensor`: the crossing of the strand from
  the marked point of a 2-cell is natural and multiplicative in the strand that it crosses.
-/

universe v u t

namespace StringNet

open CategoryTheory MonoidalCategory Autonomous

section Cross

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- A morphism on the legs, applied after the strand has been carried through them, may be
applied after the strand is closed around the vertex. -/
theorem crossClose_comp_whiskerRight {P H W L L' P' Q : C} (c : H ⊗ P ⟶ P ⊗ H)
    (cl : 𝟙_ C ⟶ P ⊗ Q) (ev : P' ⊗ Q ⟶ 𝟙_ C) (t : P ⊗ W ⟶ L ⊗ P') (w : L ⟶ L') (ψ : H ⟶ W) :
    crossClose c cl ev (t ≫ w ▷ P') ψ = crossClose c cl ev t ψ ≫ w := by
  have hT : c ≫ P ◁ ψ ≫ t ≫ w ▷ P' = (c ≫ P ◁ ψ ≫ t) ≫ w ▷ P' := by
    simp only [Category.assoc]
  unfold crossClose
  rw [hT, comp_whiskerRight, Category.assoc, associator_naturality_left_assoc,
    ← whisker_exchange_assoc, rightUnitor_naturality]
  simp only [Category.assoc]

/-- The crossing of an incoming strand `H` with a pair of strands `P₂ ⊗ P₁`: it crosses `P₂`
by `c₂` and then `P₁` by `c₁`. -/
def nestCross {H P₂ P₁ : C} (c₂ : H ⊗ P₂ ⟶ P₂ ⊗ H) (c₁ : H ⊗ P₁ ⟶ P₁ ⊗ H) :
    H ⊗ (P₂ ⊗ P₁) ⟶ (P₂ ⊗ P₁) ⊗ H :=
  (α_ H P₂ P₁).inv ≫ c₂ ▷ P₁ ≫ (α_ P₂ H P₁).hom ≫ P₂ ◁ c₁ ≫ (α_ P₂ P₁ H).inv

/-- Laying a strand around a vertex with an incoming strand and then a second strand outside
the first is laying the pair of strands around the vertex once: the pair crosses the incoming
strand by the composite of the two crossings and is carried through the legs by the two
threadings one after the other. -/
theorem crossClose_crossClose {H W P₁ P₁' Q₁ L₁ P₂ P₂' Q₂ L₂ : C} (c₁ : H ⊗ P₁ ⟶ P₁ ⊗ H)
    (cl₁ : 𝟙_ C ⟶ P₁ ⊗ Q₁) (ev₁ : P₁' ⊗ Q₁ ⟶ 𝟙_ C) (t₁ : P₁ ⊗ W ⟶ L₁ ⊗ P₁')
    (c₂ : H ⊗ P₂ ⟶ P₂ ⊗ H) (cl₂ : 𝟙_ C ⟶ P₂ ⊗ Q₂) (ev₂ : P₂' ⊗ Q₂ ⟶ 𝟙_ C)
    (t₂ : P₂ ⊗ L₁ ⟶ L₂ ⊗ P₂') (ψ : H ⟶ W) :
    crossClose c₂ cl₂ ev₂ t₂ (crossClose c₁ cl₁ ev₁ t₁ ψ) =
      crossClose (nestCross c₂ c₁) (nestCorner cl₂ cl₁) (nestEval ev₂ ev₁)
        (stack t₁ t₂ (𝟙 L₂)) ψ := by
  calc
    _ = 𝟙 _ ⊗≫ H ◁ cl₂ ⊗≫ (c₂ ▷ Q₂ ≫ (P₂ ⊗ H) ◁ ((λ_ Q₂).inv ≫ cl₁ ▷ Q₂)) ⊗≫
          P₂ ◁ c₁ ▷ (Q₁ ⊗ Q₂) ⊗≫ (P₂ ⊗ P₁) ◁ ψ ▷ (Q₁ ⊗ Q₂) ⊗≫ P₂ ◁ t₁ ▷ (Q₁ ⊗ Q₂) ⊗≫
          ((P₂ ⊗ L₁) ◁ (ev₁ ▷ Q₂) ≫ t₂ ▷ (𝟙_ C ⊗ Q₂)) ⊗≫ L₂ ◁ ev₂ ⊗≫ 𝟙 _ := by
      dsimp only [crossClose]
      monoidal
    _ = 𝟙 _ ⊗≫ H ◁ cl₂ ⊗≫ ((H ⊗ P₂) ◁ ((λ_ Q₂).inv ≫ cl₁ ▷ Q₂) ≫ c₂ ▷ ((P₁ ⊗ Q₁) ⊗ Q₂)) ⊗≫
          P₂ ◁ c₁ ▷ (Q₁ ⊗ Q₂) ⊗≫ (P₂ ⊗ P₁) ◁ ψ ▷ (Q₁ ⊗ Q₂) ⊗≫ P₂ ◁ t₁ ▷ (Q₁ ⊗ Q₂) ⊗≫
          (t₂ ▷ ((P₁' ⊗ Q₁) ⊗ Q₂) ≫ (L₂ ⊗ P₂') ◁ (ev₁ ▷ Q₂)) ⊗≫ L₂ ◁ ev₂ ⊗≫ 𝟙 _ := by
      rw [whisker_exchange, whisker_exchange]
    _ = _ := by
      dsimp only [crossClose, nestCross, nestCorner, nestEval, insertCorner, stack]
      monoidal

/-- A strand laid around a vertex with an incoming strand is natural in the strand: morphisms
`p`, `p'` of the strand before and after the legs and `r` of the closing strand, which commute
with the crossings, with the morphisms that create and close the strand and with the
threadings, may be absorbed. -/
theorem crossClose_natural_strand {H W P P₂ P' P₂' Q Q₂ L L₂ : C} {c : H ⊗ P ⟶ P ⊗ H}
    {c' : H ⊗ P₂ ⟶ P₂ ⊗ H} {cl : 𝟙_ C ⟶ P ⊗ Q} {cl' : 𝟙_ C ⟶ P₂ ⊗ Q₂} {ev : P' ⊗ Q ⟶ 𝟙_ C}
    {ev' : P₂' ⊗ Q₂ ⟶ 𝟙_ C} {t : P ⊗ W ⟶ L ⊗ P'} {t' : P₂ ⊗ W ⟶ L₂ ⊗ P₂'} (p : P ⟶ P₂)
    (p' : P' ⟶ P₂') (r : Q ⟶ Q₂) (w : L ⟶ L₂) (hc : c ≫ p ▷ H = H ◁ p ≫ c')
    (hcl : cl ≫ (p ⊗ₘ r) = cl') (hev : (p' ⊗ₘ r) ≫ ev' = ev)
    (ht : t ≫ (w ⊗ₘ p') = p ▷ W ≫ t') (ψ : H ⟶ W) :
    crossClose c cl ev t ψ ≫ w = crossClose c' cl' ev' t' ψ := by
  have hT : (c ≫ P ◁ ψ ≫ t) ≫ (w ⊗ₘ p') = H ◁ p ≫ c' ≫ P₂ ◁ ψ ≫ t' := by
    rw [Category.assoc, Category.assoc, ht, whisker_exchange_assoc, reassoc_of% hc]
  have hA : (α_ H P Q).inv ≫ ((H ◁ p) ⊗ₘ r) = H ◁ (p ⊗ₘ r) ≫ (α_ H P₂ Q₂).inv := by
    rw [← id_tensorHom, ← id_tensorHom, associator_inv_naturality]
  unfold crossClose
  simp only [Category.assoc]
  rw [← rightUnitor_naturality, whisker_exchange_assoc, ← hev, whiskerLeft_comp, Category.assoc,
    ← tensorHom_def_assoc, ← associator_naturality_assoc, whiskerRight_comp_tensorHom'_assoc, hT,
    ← tensorHom_comp_whiskerRight'_assoc, reassoc_of% hA, ← whiskerLeft_comp_assoc, hcl]

/-- A strand laid around a vertex with an incoming strand is natural in the strand, also when
the closing strand changes its colour against the direction of the morphisms: the threading
`t`, followed by a morphism `w` of the legs, factors through a morphism `T` in which the strand
that enters has its new colour and the strand that leaves still has its old one. -/
theorem crossClose_natural_strand_closing {H W P P₂ P' P₂' Q Q₂ L L₂ : C} {c : H ⊗ P ⟶ P ⊗ H}
    {c' : H ⊗ P₂ ⟶ P₂ ⊗ H} {cl : 𝟙_ C ⟶ P ⊗ Q} {cl' : 𝟙_ C ⟶ P₂ ⊗ Q₂} {ev : P' ⊗ Q ⟶ 𝟙_ C}
    {ev' : P₂' ⊗ Q₂ ⟶ 𝟙_ C} {t : P ⊗ W ⟶ L ⊗ P'} {t' : P₂ ⊗ W ⟶ L₂ ⊗ P₂'} (p : P ⟶ P₂)
    (p' : P' ⟶ P₂') (r : Q₂ ⟶ Q) (w : L ⟶ L₂) (T : P₂ ⊗ W ⟶ L₂ ⊗ P')
    (hc : c ≫ p ▷ H = H ◁ p ≫ c') (hcl : cl ≫ p ▷ Q = cl' ≫ P₂ ◁ r)
    (hev : P' ◁ r ≫ ev = p' ▷ Q₂ ≫ ev') (ht₁ : t ≫ w ▷ P' = p ▷ W ≫ T)
    (ht₂ : T ≫ L₂ ◁ p' = t') (ψ : H ⟶ W) :
    crossClose c cl ev t ψ ≫ w = crossClose c' cl' ev' t' ψ := by
  rw [← crossClose_comp_whiskerRight, ht₁, ← ht₂]
  calc
    _ = 𝟙 _ ⊗≫ H ◁ cl ⊗≫ ((c ≫ p ▷ H) ≫ P₂ ◁ ψ ≫ T) ▷ Q ⊗≫ L₂ ◁ ev ⊗≫ 𝟙 _ := by
      dsimp only [crossClose]
      rw [Category.assoc, whisker_exchange_assoc]
      monoidal
    _ = 𝟙 _ ⊗≫ H ◁ (cl ≫ p ▷ Q) ⊗≫ (c' ≫ P₂ ◁ ψ ≫ T) ▷ Q ⊗≫ L₂ ◁ ev ⊗≫ 𝟙 _ := by
      rw [hc]
      monoidal
    _ = 𝟙 _ ⊗≫ H ◁ cl' ⊗≫ ((H ⊗ P₂) ◁ r ≫ (c' ≫ P₂ ◁ ψ ≫ T) ▷ Q) ⊗≫ L₂ ◁ ev ⊗≫ 𝟙 _ := by
      rw [hcl]
      monoidal
    _ = 𝟙 _ ⊗≫ H ◁ cl' ⊗≫ (c' ≫ P₂ ◁ ψ ≫ T) ▷ Q₂ ⊗≫ L₂ ◁ (P' ◁ r ≫ ev) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]
      monoidal
    _ = _ := by
      rw [hev]
      dsimp only [crossClose]
      monoidal

/-- The crossing of the strand from the marked point of a 2-cell is natural in the strand
that it crosses. -/
theorem discCross_natural (y : Option (Center C)) {P P' : C} (p : P ⟶ P') :
    discCross y P ≫ p ▷ discSource y = discSource y ◁ p ≫ discCross y P' := by
  cases y with
  | none =>
    change ((λ_ P).hom ≫ (ρ_ P).inv) ≫ p ▷ 𝟙_ C = 𝟙_ C ◁ p ≫ (λ_ P').hom ≫ (ρ_ P').inv
    rw [Category.assoc, ← rightUnitor_inv_naturality, leftUnitor_naturality_assoc]
  | some y => exact (y.2.naturality p).symm

/-- The crossing of the strand from the marked point of a 2-cell with a pair of strands is the
crossing with the first followed by the crossing with the second. -/
theorem discCross_tensor (y : Option (Center C)) (P₂ P₁ : C) :
    discCross y (P₂ ⊗ P₁) = nestCross (discCross y P₂) (discCross y P₁) := by
  cases y with
  | none =>
    change (λ_ (P₂ ⊗ P₁)).hom ≫ (ρ_ (P₂ ⊗ P₁)).inv =
      nestCross ((λ_ P₂).hom ≫ (ρ_ P₂).inv) ((λ_ P₁).hom ≫ (ρ_ P₁).inv)
    dsimp only [nestCross]
    monoidal
  | some y => exact y.2.monoidal P₂ P₁

end Cross

section Thread

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {ι : Type t}
  {A P P₂ S S₂ : ι → C} (s : ι → ι)

/-- A vertex with an incoming strand, dressed by strands between its legs, is natural in these
strands, also when the strand that closes the thread up changes its colour against the
direction of the morphisms: the morphisms on the strands are absorbed in the corner morphisms,
the crossing with the incoming strand is replaced by one that the first morphism commutes
with, and the two morphisms that close the thread up are replaced by any two that are related
to them by a morphism `r` between the colours of the closing strand. -/
theorem crossClose_thread_natural_strand_closing (κ : ∀ i, 𝟙_ C ⟶ S i ⊗ P (s i))
    (p : ∀ i, P i ⟶ P₂ i) (q : ∀ i, S i ⟶ S₂ i) {n : ℕ} (hn : n ≠ 0) (i : ι) {H Q Q₂ : C}
    (r : Q₂ ⟶ Q) {c : H ⊗ P i ⟶ P i ⊗ H} {c' : H ⊗ P₂ i ⟶ P₂ i ⊗ H}
    (hc : c ≫ p i ▷ H = H ◁ p i ≫ c') (cl : 𝟙_ C ⟶ P i ⊗ Q) (ev : P (s^[n] i) ⊗ Q ⟶ 𝟙_ C)
    (cl' : 𝟙_ C ⟶ P₂ i ⊗ Q₂) (ev' : P₂ (s^[n] i) ⊗ Q₂ ⟶ 𝟙_ C)
    (hcl : cl ≫ p i ▷ Q = cl' ≫ P₂ i ◁ r)
    (hev : P (s^[n] i) ◁ r ≫ ev = p (s^[n] i) ▷ Q₂ ≫ ev')
    (ψ : H ⟶ listObj A (List.iterate s i n)) :
    crossClose c cl ev (thread s κ n i) ψ ≫
        listMap (fun j => (p j ▷ A j) ⊗ₘ q j) (List.iterate s i n) =
      crossClose c' cl' ev' (thread s (fun j => κ j ≫ (q j ⊗ₘ p (s j))) n i) ψ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  obtain ⟨T, hT₁, hT₂⟩ := exists_thread_factor (A := A) s κ p q m i
  exact crossClose_natural_strand_closing (p i) (p (s^[m + 1] i)) r _ T hc hcl hev hT₁ hT₂ ψ

end Thread

end StringNet
