/-
Renaming the legs of a dressed vertex.
-/
import Canon.Lemmas.StringNet.ExtendedCylinderCells
import Canon.Lemmas.StringNet.Relabel

/-!
# Dressed vertices and renamed legs

A map `φ` of the index sets of legs that carries one successor map to the other and one family
of colours to the other carries the threads and the dressed vertices to each other, up to the
equalities of objects.

## Main results

* `ShortProofs.TuraevViro.thread_map`: threads.
* `ShortProofs.TuraevViro.discDressWord_map`: dressed vertices of 2-cells and of discs.
-/

universe v u t

namespace ShortProofs.TuraevViro

open CategoryTheory MonoidalCategory Autonomous StringNet

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- A step of a thread respects equalities of its objects. -/
theorem threadStep_congr {P₀ P A₀ A S₀ S P'₀ P' W₀ W W'₀ W' P''₀ P'' : C} (hP : P₀ = P)
    (hA : A₀ = A) (hS : S₀ = S) (hP' : P'₀ = P') (hW : W₀ = W) (hW' : W'₀ = W')
    (hP'' : P''₀ = P'') (κ₀ : 𝟙_ C ⟶ S₀ ⊗ P'₀) (κ : 𝟙_ C ⟶ S ⊗ P')
    (hκ : κ₀ ≫ eqToHom (congrArg₂ (fun X Y : C => X ⊗ Y) hS hP') = κ)
    (t₀ : P'₀ ⊗ W₀ ⟶ W'₀ ⊗ P''₀) (t : P' ⊗ W ⟶ W' ⊗ P'')
    (ht : t₀ ≫ eqToHom (congrArg₂ (fun X Y : C => X ⊗ Y) hW' hP'') =
      eqToHom (congrArg₂ (fun X Y : C => X ⊗ Y) hP' hW) ≫ t) :
    threadStep (A := A₀) (P := P₀) κ₀ t₀ ≫ eqToHom (congrArg₂ (fun X Y : C => X ⊗ Y)
        (congrArg₂ (fun X Y : C => X ⊗ Y) (congrArg₂ (fun X Y : C => X ⊗ Y)
          (congrArg₂ (fun X Y : C => X ⊗ Y) hP hA) hS) hW') hP'') =
      eqToHom (congrArg₂ (fun X Y : C => X ⊗ Y) hP (congrArg₂ (fun X Y : C => X ⊗ Y) hA hW)) ≫
        threadStep κ t := by
  subst hP hA hS hP' hW hW' hP''
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp] at hκ ht ⊢
  rw [hκ, ht]

variable {L₀ L : Type t} {φ : L₀ → L} {s₀ : L₀ → L₀} {s : L → L}
  (hs : ∀ i, φ (s₀ i) = s (φ i))

include hs in
/-- A map that carries one successor map to the other carries the orbit lists to each other. -/
theorem map_iterate_eq : ∀ (n : ℕ) (i : L₀) (j : L), φ i = j →
    (List.iterate s₀ i n).map φ = List.iterate s j n
  | 0, _, _, _ => rfl
  | n + 1, i, j, h => congrArg₂ List.cons h
      (map_iterate_eq n (s₀ i) (s j) ((hs i).trans (congrArg s h)))

include hs in
/-- A map that carries one successor map to the other carries iterates to iterates. -/
theorem iterate_eq : ∀ (n : ℕ) (i : L₀) (j : L), φ i = j → φ (s₀^[n] i) = s^[n] j
  | 0, _, _, h => h
  | n + 1, i, j, h => iterate_eq n (s₀ i) (s j) ((hs i).trans (congrArg s h))

variable {A₀ P₀ S₀ : L₀ → C} {A P S : L → C} (hA : ∀ i, A₀ i = A (φ i))
  (hP : ∀ i, P₀ i = P (φ i)) (hS : ∀ i, S₀ i = S (φ i))

include hA hP hS in
/-- The colours of a leg between its two strands are carried along. -/
theorem dressedLeg_eq (i : L₀) :
    ((P₀ i ⊗ A₀ i) ⊗ S₀ i : C) = (P (φ i) ⊗ A (φ i)) ⊗ S (φ i) := by
  rw [hA, hP, hS]

variable {κ₀ : ∀ i, 𝟙_ C ⟶ S₀ i ⊗ P₀ (s₀ i)} {κ : ∀ i, 𝟙_ C ⟶ S i ⊗ P (s i)}
  (hκ : ∀ i, κ₀ i ≫ eqToHom (congrArg₂ (fun X Y : C => X ⊗ Y) (hS i)
    ((hP (s₀ i)).trans (congrArg P (hs i)))) = κ (φ i))

include hA hP hS hκ in
/-- **Threads are carried to threads.** -/
theorem thread_map : ∀ (n : ℕ) (i : L₀) (j : L) (h : φ i = j),
    thread (A := A₀) s₀ κ₀ n i ≫ eqToHom (congrArg₂ (fun X Y : C => X ⊗ Y)
        (listObj_eq_of_map (P := fun x => (P x ⊗ A x) ⊗ S x) (dressedLeg_eq hA hP hS)
          (map_iterate_eq hs n i j h))
        ((hP _).trans (congrArg P (iterate_eq hs n i j h)))) =
      eqToHom (congrArg₂ (fun X Y : C => X ⊗ Y) ((hP i).trans (congrArg P h))
        (listObj_eq_of_map hA (map_iterate_eq hs n i j h))) ≫ thread s κ n j
  | 0, i, j, h => by
    have key : ∀ {Q₀ Q : C} (hQ : Q₀ = Q),
        ((ρ_ Q₀).hom ≫ (λ_ Q₀).inv) ≫
            eqToHom (congrArg₂ (fun X Y : C => X ⊗ Y) (rfl : 𝟙_ C = 𝟙_ C) hQ) =
          eqToHom (congrArg₂ (fun X Y : C => X ⊗ Y) hQ (rfl : 𝟙_ C = 𝟙_ C)) ≫
            (ρ_ Q).hom ≫ (λ_ Q).inv := by
      rintro Q₀ Q rfl
      simp
    exact key ((hP i).trans (congrArg P h))
  | n + 1, i, j, h => by
    subst h
    exact threadStep_congr (hP i) (hA i) (hS i) ((hP _).trans (congrArg P (hs i)))
      (listObj_eq_of_map hA (map_iterate_eq hs n (s₀ i) (s (φ i)) (hs i)))
      (listObj_eq_of_map (P := fun x => (P x ⊗ A x) ⊗ S x) (dressedLeg_eq hA hP hS)
        (map_iterate_eq hs n (s₀ i) (s (φ i)) (hs i)))
      ((hP _).trans (congrArg P (iterate_eq hs n (s₀ i) (s (φ i)) (hs i))))
      (κ₀ i) (κ (φ i)) (hκ i) _ _ (thread_map n (s₀ i) (s (φ i)) (hs i))

/-- A vertex closed by a strand respects equalities of its objects. -/
theorem closeStrand_congr {P₀ P Q₀ Q W₀ W W'₀ W' P'₀ P' : C} (hP : P₀ = P) (hQ : Q₀ = Q)
    (hW : W₀ = W) (hW' : W'₀ = W') (hP' : P'₀ = P') (cl₀ : 𝟙_ C ⟶ P₀ ⊗ Q₀) (cl : 𝟙_ C ⟶ P ⊗ Q)
    (hcl : cl₀ ≫ eqToHom (congrArg₂ (fun X Y : C => X ⊗ Y) hP hQ) = cl)
    (ev₀ : P'₀ ⊗ Q₀ ⟶ 𝟙_ C) (ev : P' ⊗ Q ⟶ 𝟙_ C)
    (hev : ev₀ = eqToHom (congrArg₂ (fun X Y : C => X ⊗ Y) hP' hQ) ≫ ev)
    (ψ₀ : 𝟙_ C ⟶ W₀) (ψ : 𝟙_ C ⟶ W) (hψ : ψ₀ ≫ eqToHom hW = ψ)
    (t₀ : P₀ ⊗ W₀ ⟶ W'₀ ⊗ P'₀) (t : P ⊗ W ⟶ W' ⊗ P')
    (ht : t₀ ≫ eqToHom (congrArg₂ (fun X Y : C => X ⊗ Y) hW' hP') =
      eqToHom (congrArg₂ (fun X Y : C => X ⊗ Y) hP hW) ≫ t) :
    (cl₀ ≫ ((ρ_ P₀).inv ≫ P₀ ◁ ψ₀ ≫ t₀) ▷ Q₀ ≫ (α_ W'₀ P'₀ Q₀).hom ≫ W'₀ ◁ ev₀ ≫
        (ρ_ W'₀).hom) ≫ eqToHom hW' =
      cl ≫ ((ρ_ P).inv ≫ P ◁ ψ ≫ t) ▷ Q ≫ (α_ W' P' Q).hom ≫ W' ◁ ev ≫ (ρ_ W').hom := by
  subst hP hQ hW hW' hP'
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp] at hcl hev hψ ht ⊢
  rw [hcl, hev, hψ, ht]

/-- The crossing of a strand with the leg of a disc respects equalities of its objects. -/
theorem crossing_congr (y : Center C) {P₀ P W₀ W W'₀ W' P'₀ P' : C} (hP : P₀ = P)
    (hW : W₀ = W) (hW' : W'₀ = W') (hP' : P'₀ = P') (t₀ : P₀ ⊗ W₀ ⟶ W'₀ ⊗ P'₀)
    (t : P ⊗ W ⟶ W' ⊗ P')
    (ht : t₀ ≫ eqToHom (congrArg₂ (fun X Y : C => X ⊗ Y) hW' hP') =
      eqToHom (congrArg₂ (fun X Y : C => X ⊗ Y) hP hW) ≫ t) :
    ((α_ P₀ y.1 W₀).inv ≫ (y.2.β P₀).inv ▷ W₀ ≫ (α_ y.1 P₀ W₀).hom ≫ y.1 ◁ t₀ ≫
        (α_ y.1 W'₀ P'₀).inv) ≫ eqToHom (congrArg₂ (fun X Y : C => X ⊗ Y)
          (congrArg (fun X : C => y.1 ⊗ X) hW') hP') =
      eqToHom (congrArg₂ (fun X Y : C => X ⊗ Y) hP (congrArg (fun X : C => y.1 ⊗ X) hW)) ≫
        (α_ P y.1 W).inv ≫ (y.2.β P).inv ▷ W ≫ (α_ y.1 P W).hom ≫ y.1 ◁ t ≫
          (α_ y.1 W' P').inv := by
  subst hP hW hW' hP'
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp] at ht ⊢
  rw [ht]

include hA hP hS hκ in
/-- **Dressed vertices are carried to dressed vertices.** -/
theorem discDressWord_map (n : ℕ) (i : L₀) (j : L) (h : φ i = j) {Q₀ Q : C} (hQ : Q₀ = Q)
    (cl₀ : 𝟙_ C ⟶ P₀ i ⊗ Q₀) (cl : 𝟙_ C ⟶ P j ⊗ Q)
    (hcl : cl₀ ≫ eqToHom (congrArg₂ (fun X Y : C => X ⊗ Y) ((hP i).trans (congrArg P h)) hQ) = cl)
    (ev₀ : P₀ (s₀^[n] i) ⊗ Q₀ ⟶ 𝟙_ C) (ev : P (s^[n] j) ⊗ Q ⟶ 𝟙_ C)
    (hev : ev₀ = eqToHom (congrArg₂ (fun X Y : C => X ⊗ Y)
      ((hP _).trans (congrArg P (iterate_eq hs n i j h))) hQ) ≫ ev) :
    ∀ (y : Option (Center C)) (ψ₀ : 𝟙_ C ⟶ discWord y (listObj A₀ (List.iterate s₀ i n))),
      discDressWord s₀ κ₀ n i cl₀ ev₀ y ψ₀ ≫ eqToHom (congrArg (discWord y)
          (listObj_eq_of_map (P := fun x => (P x ⊗ A x) ⊗ S x) (dressedLeg_eq hA hP hS)
            (map_iterate_eq hs n i j h))) =
        discDressWord s κ n j cl ev y (ψ₀ ≫ eqToHom (congrArg (discWord y)
          (listObj_eq_of_map hA (map_iterate_eq hs n i j h))))
  | none, ψ₀ => closeStrand_congr ((hP i).trans (congrArg P h)) hQ
      (listObj_eq_of_map hA (map_iterate_eq hs n i j h)) _
      ((hP _).trans (congrArg P (iterate_eq hs n i j h))) cl₀ cl hcl ev₀ ev hev ψ₀ _ rfl _ _
      (thread_map hs hA hP hS hκ n i j h)
  | some y, ψ₀ => closeStrand_congr ((hP i).trans (congrArg P h)) hQ
      (congrArg (fun X : C => y.1 ⊗ X) (listObj_eq_of_map hA (map_iterate_eq hs n i j h))) _
      ((hP _).trans (congrArg P (iterate_eq hs n i j h))) cl₀ cl hcl ev₀ ev hev ψ₀ _ rfl _ _
      (crossing_congr y ((hP i).trans (congrArg P h))
        (listObj_eq_of_map hA (map_iterate_eq hs n i j h))
        (listObj_eq_of_map (P := fun x => (P x ⊗ A x) ⊗ S x) (dressedLeg_eq hA hP hS)
          (map_iterate_eq hs n i j h))
        ((hP _).trans (congrArg P (iterate_eq hs n i j h))) _ _
        (thread_map hs hA hP hS hκ n i j h))

end ShortProofs.TuraevViro
