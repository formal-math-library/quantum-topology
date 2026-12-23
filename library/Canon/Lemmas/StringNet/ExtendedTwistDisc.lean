import Canon.Lemmas.StringNet.CouponCollapse
import Canon.Lemmas.StringNet.CrossNull
import Canon.Lemmas.StringNet.ExtendedCrossSpan
import Canon.Lemmas.StringNet.ExtendedScalarDisc

/-!
# Discs coloured by the unit object with two half-braidings that cancel

A half-braiding of the unit object of `C` is the unitors followed by an automorphism of every
object, natural and monoidal: its twist. A disc of a combinatorial map coloured by the unit
object with such a half-braiding has the vertices of an ordinary 2-cell, and a loop around its
marked point carries the twist of its colour where it crosses the strand from the marked
point. This file shows that on the sphere with one vertex whose two faces are such discs the
two twists on a loop around the vertex meet through the edge, so that the relations that fill
the vertex in are those of the closed sphere when the two twists are inverse to each other.

## Main results

* `StringNet.unitTwist`: the twist of a half-braiding of the unit object.
* `StringNet.discCornerDress_some_unit_of_minimalPeriod_one`: in a disc with one side the
  vertex with a loop is that of an ordinary 2-cell with the inverse twist in the corner.
* `StringNet.extendedCrossRelations_loopSphere_eq_crossRelations`: on the sphere with one
  vertex the relations are those of the closed sphere when the two twists cancel.
-/

universe w v u t

namespace StringNet

open CategoryTheory MonoidalCategory Autonomous TensorCat CombinatorialMapB

section Twist

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The twist of a half-braiding of the unit object: the automorphism of an object `X` by
which the half-braiding differs from the unitors on `X`. -/
def unitTwist (β : HalfBraiding (𝟙_ C)) (X : C) : X ≅ X :=
  (λ_ X).symm ≪≫ β.β X ≪≫ ρ_ X

/-- A half-braiding of the unit object is the unitors with its twist between them. -/
theorem halfBraiding_unit_hom (β : HalfBraiding (𝟙_ C)) (X : C) :
    (β.β X).hom = (λ_ X).hom ≫ (unitTwist β X).hom ≫ (ρ_ X).inv := by
  simp [unitTwist]

/-- The twist of a half-braiding of the unit object is natural. -/
theorem unitTwist_hom_naturality (β : HalfBraiding (𝟙_ C)) {X Y : C} (f : X ⟶ Y) :
    (unitTwist β X).hom ≫ f = f ≫ (unitTwist β Y).hom := by
  simp only [unitTwist, Iso.trans_hom, Iso.symm_hom, Category.assoc]
  rw [← rightUnitor_naturality, ← β.naturality_assoc, leftUnitor_inv_naturality_assoc]

/-- The twist of a half-braiding of the unit object is monoidal. -/
theorem unitTwist_hom_tensor (β : HalfBraiding (𝟙_ C)) (X Y : C) :
    (unitTwist β (X ⊗ Y)).hom = (unitTwist β X).hom ▷ Y ≫ X ◁ (unitTwist β Y).hom := by
  simp only [unitTwist, Iso.trans_hom, Iso.symm_hom, β.monoidal, comp_whiskerRight,
    MonoidalCategory.whiskerLeft_comp, Category.assoc]
  monoidal

/-- The twist of a half-braiding of the unit object is the identity on the unit object. -/
theorem unitTwist_hom_unit (β : HalfBraiding (𝟙_ C)) :
    (unitTwist β (𝟙_ C)).hom = 𝟙 (𝟙_ C) := by
  have h1 := unitTwist_hom_naturality β (λ_ (𝟙_ C)).hom
  rw [unitTwist_hom_tensor, Category.assoc, leftUnitor_naturality, unitors_equal,
    rightUnitor_naturality_assoc, cancel_epi] at h1
  exact (cancel_epi (unitTwist β (𝟙_ C)).hom).1 (h1.trans (Category.comp_id _).symm)

/-- Two half-braidings of the unit object whose composite on `X` through the unitors is the
unitors have twists that are inverse to each other on `X`. -/
theorem unitTwist_hom_comp_unitTwist_hom (β β' : HalfBraiding (𝟙_ C)) (X : C)
    (h : (β.β X).hom ≫ (ρ_ X).hom ≫ (λ_ X).inv ≫ (β'.β X).hom = (λ_ X).hom ≫ (ρ_ X).inv) :
    (unitTwist β X).hom ≫ (unitTwist β' X).hom = 𝟙 X := by
  simp only [unitTwist, Iso.trans_hom, Iso.symm_hom, Category.assoc]
  rw [reassoc_of% h, Iso.inv_hom_id, Category.comp_id, Iso.inv_hom_id]

/-- A morphism from the unit object does not see the twist. -/
theorem comp_unitTwist_hom (β : HalfBraiding (𝟙_ C)) {X : C} (w : 𝟙_ C ⟶ X) :
    w ≫ (unitTwist β X).hom = w := by
  rw [← unitTwist_hom_naturality, unitTwist_hom_unit, Category.id_comp]

/-- A morphism to the unit object does not see the twist. -/
theorem unitTwist_hom_comp (β : HalfBraiding (𝟙_ C)) {X : C} (e : X ⟶ 𝟙_ C) :
    (unitTwist β X).hom ≫ e = e := by
  rw [unitTwist_hom_naturality, unitTwist_hom_unit, Category.comp_id]

/-- The twist moves from one strand of a cup to the other, where it is inverted. -/
theorem comp_unitTwist_hom_whiskerRight (β : HalfBraiding (𝟙_ C)) {X Y : C}
    (w : 𝟙_ C ⟶ X ⊗ Y) :
    w ≫ (unitTwist β X).hom ▷ Y = w ≫ X ◁ (unitTwist β Y).inv := by
  have h := comp_unitTwist_hom β w
  rw [unitTwist_hom_tensor] at h
  rw [← cancel_mono (X ◁ (unitTwist β Y).hom), Category.assoc, Category.assoc, h,
    ← MonoidalCategory.whiskerLeft_comp, Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id,
    Category.comp_id]

/-- The twist moves from one strand of a cup to the other, where it is inverted. -/
theorem comp_whiskerLeft_unitTwist_hom (β : HalfBraiding (𝟙_ C)) {X Y : C}
    (w : 𝟙_ C ⟶ X ⊗ Y) :
    w ≫ X ◁ (unitTwist β Y).hom = w ≫ (unitTwist β X).inv ▷ Y := by
  have h := comp_unitTwist_hom β w
  rw [unitTwist_hom_tensor, ← whisker_exchange] at h
  rw [← cancel_mono ((unitTwist β X).hom ▷ Y), Category.assoc, Category.assoc, h,
    ← comp_whiskerRight, Iso.inv_hom_id, id_whiskerRight, Category.comp_id]

/-- The twist moves from one strand of a cap to the other, where it is inverted. -/
theorem whiskerLeft_unitTwist_inv_comp (β : HalfBraiding (𝟙_ C)) {X Y : C}
    (e : X ⊗ Y ⟶ 𝟙_ C) :
    X ◁ (unitTwist β Y).inv ≫ e = (unitTwist β X).hom ▷ Y ≫ e := by
  have h := unitTwist_hom_comp β e
  rw [unitTwist_hom_tensor, ← whisker_exchange, Category.assoc] at h
  rw [← cancel_epi (X ◁ (unitTwist β Y).hom), ← MonoidalCategory.whiskerLeft_comp_assoc,
    Iso.hom_inv_id, MonoidalCategory.whiskerLeft_id, Category.id_comp, h]

/-- A strand laid around a vertex whose incoming strand is coloured by the unit object, which
it crosses by a half-braiding of the unit object, carries the twist where it leaves the
legs. -/
theorem crossClose_halfBraiding_unit (β : HalfBraiding (𝟙_ C)) {P W L P' Q : C}
    (cl : 𝟙_ C ⟶ P ⊗ Q) (ev : P' ⊗ Q ⟶ 𝟙_ C) (t : P ⊗ W ⟶ L ⊗ P') (ψ : 𝟙_ C ⟶ W) :
    crossClose (β.β P).hom cl ev t ψ =
      cl ≫ ((ρ_ P).inv ≫ P ◁ ψ ≫ t ≫ L ◁ (unitTwist β P').hom) ▷ Q ≫ (α_ L P' Q).hom ≫
        L ◁ ev ≫ (ρ_ L).hom := by
  have h : (ρ_ (𝟙_ C)).inv ≫ 𝟙_ C ◁ cl ≫ (α_ (𝟙_ C) P Q).inv ≫ (λ_ P).hom ▷ Q = cl := by
    rw [← unitors_inv_equal, ← leftUnitor_inv_naturality_assoc]
    monoidal
  have h1 : cl ≫ (unitTwist β P).hom ▷ Q = cl ≫ P ◁ (unitTwist β Q).inv :=
    comp_unitTwist_hom_whiskerRight β cl
  have h2 : P' ◁ (unitTwist β Q).inv ≫ ev = (unitTwist β P').hom ▷ Q ≫ ev :=
    whiskerLeft_unitTwist_inv_comp β ev
  calc crossClose (β.β P).hom cl ev t ψ
      = ((ρ_ (𝟙_ C)).inv ≫ 𝟙_ C ◁ cl ≫ (α_ (𝟙_ C) P Q).inv ≫ (λ_ P).hom ▷ Q) ≫
          (unitTwist β P).hom ▷ Q ≫ ((ρ_ P).inv ≫ P ◁ ψ ≫ t) ▷ Q ≫ (α_ L P' Q).hom ≫
          L ◁ ev ≫ (ρ_ L).hom := by
        unfold crossClose
        rw [halfBraiding_unit_hom]
        simp only [comp_whiskerRight, Category.assoc]
    _ = (cl ≫ P ◁ (unitTwist β Q).inv) ≫ ((ρ_ P).inv ≫ P ◁ ψ ≫ t) ▷ Q ≫ (α_ L P' Q).hom ≫
          L ◁ ev ≫ (ρ_ L).hom := by
        rw [h, ← h1, Category.assoc]
    _ = cl ≫ ((ρ_ P).inv ≫ P ◁ ψ ≫ t) ▷ Q ≫ (α_ L P' Q).hom ≫
          L ◁ (P' ◁ (unitTwist β Q).inv ≫ ev) ≫ (ρ_ L).hom := by
        rw [Category.assoc, whisker_exchange_assoc]
        simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
        monoidal
    _ = _ := by
        rw [h2]
        simp only [MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc]
        monoidal

/-- A twist on the strand that leaves a single leg is a twist in the corner after the leg. -/
theorem threadStep_comp_whiskerLeft {P A S P' : C} (κ : 𝟙_ C ⟶ S ⊗ P') (g : P' ⟶ P') :
    threadStep (P := P) (A := A) κ ((ρ_ P').hom ≫ (λ_ P').inv) ≫
        (((P ⊗ A) ⊗ S) ⊗ 𝟙_ C) ◁ g =
      threadStep (κ ≫ S ◁ g) ((ρ_ P').hom ≫ (λ_ P').inv) := by
  dsimp only [threadStep, insertCorner]
  monoidal

end Twist

section Dress

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C]
  {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F} (o : Orientation M)
  (base : F → D)

/-- In a disc with one side coloured by the unit object with a half-braiding, the vertex with
a loop around the marked point is that of an ordinary 2-cell with the inverse of the twist of
the colour of the loop in its corner. -/
theorem discCornerDress_some_unit_of_minimalPeriod_one (a : V → C)
    (κ κ' : ∀ d : D, 𝟙_ C ⟶ a (M.vert ((M.rot⁻¹ * M.flip) d)) ⊗
      (a (M.vert ((M.rot⁻¹ * M.flip) d)))ᘁ)
    (X : E → C) (f : F) (β : HalfBraiding (𝟙_ C))
    (h1 : Function.minimalPeriod (⇑(M.rot⁻¹ * M.flip)) (base f) = 1)
    (hκ : κ' (base f) = κ (base f) ≫
      (unitTwist β (a (M.vert ((M.rot⁻¹ * M.flip) (base f))))).inv ▷ _)
    (ψ : 𝟙_ C ⟶ boundaryWord M o base X f) :
    discCornerDress o base a κ X f (some ⟨𝟙_ C, β⟩) ψ = cornerDress o base a κ' X f ψ := by
  have key : ∀ (n : ℕ) (_ : n = 1) {Q : C} (cl : 𝟙_ C ⟶ (a (M.vert (base f)))ᘁ ⊗ Q)
      (ev : (a (M.vert ((⇑(M.rot⁻¹ * M.flip))^[n] (base f))))ᘁ ⊗ Q ⟶ 𝟙_ C)
      (ψ : 𝟙_ C ⟶ listObj (leg M o X) (List.iterate (⇑(M.rot⁻¹ * M.flip)) (base f) n)),
      crossClose (β.β ((a (M.vert (base f)))ᘁ)).hom cl ev
          (thread (A := leg M o X) (P := fun d => (a (M.vert d))ᘁ)
            (S := fun d => a (M.vert ((M.rot⁻¹ * M.flip) d))) (⇑(M.rot⁻¹ * M.flip)) κ n
            (base f)) ψ =
        dressWord (A := leg M o X) (P := fun d => (a (M.vert d))ᘁ)
          (S := fun d => a (M.vert ((M.rot⁻¹ * M.flip) d))) (⇑(M.rot⁻¹ * M.flip)) κ' n
          (base f) cl ev ψ := by
    intro n hn
    subst hn
    intro Q cl ev ψ
    have hth : ∀ κ₀ : ∀ d : D, 𝟙_ C ⟶ a (M.vert ((M.rot⁻¹ * M.flip) d)) ⊗
          (a (M.vert ((M.rot⁻¹ * M.flip) d)))ᘁ,
        thread (A := leg M o X) (P := fun d => (a (M.vert d))ᘁ)
            (S := fun d => a (M.vert ((M.rot⁻¹ * M.flip) d))) (⇑(M.rot⁻¹ * M.flip)) κ₀ 1
            (base f) =
          threadStep (κ₀ (base f)) ((ρ_ _).hom ≫ (λ_ _).inv) := fun _ => rfl
    rw [crossClose_halfBraiding_unit]
    dsimp only [dressWord]
    rw [hth κ, hth κ']
    have h3 : threadStep (P := (a (M.vert (base f)))ᘁ) (A := leg M o X (base f)) (κ (base f))
          ((ρ_ _).hom ≫ (λ_ _).inv) ≫ _ ◁ (unitTwist β _).hom =
        threadStep (κ' (base f)) ((ρ_ _).hom ≫ (λ_ _).inv) :=
      (threadStep_comp_whiskerLeft _ _).trans (by rw [hκ, comp_whiskerLeft_unitTwist_hom])
    exact congrArg (fun m => cl ≫ ((ρ_ _).inv ≫ _ ◁ ψ ≫ m) ▷ Q ≫ _) h3
  exact key _ h1 _ _ ψ

end Dress

section Sphere

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C]

/-- On the sphere with one vertex whose two faces are discs coloured by the unit object with
half-braidings whose twists are inverse to each other, the class of a graph with a loop around
the vertex, joined to a strand by an endomorphism, is the class of the same graph with the
loop on the sphere without marked points: the two twists on the loop meet through the edge
that the loop crosses where it is not joined to the strand. -/
theorem mk_discCornerDress_loopSphere (β : Fin 2 → HalfBraiding (𝟙_ C))
    (hβ : ∀ Z : C, (unitTwist (β 0) Z).hom ≫ (unitTwist (β 1) Z).hom = 𝟙 Z)
    (a : Fin 1 → C) (X : Fin 1 → C)
    (ψ : ∀ f : Fin 2, 𝟙_ C ⟶ boundaryWord loopSphere loopSphereOrientation id X f)
    (d₀ : Fin 2)
    (φ : (a (loopSphere.vert d₀))ᘁ ⊗ leg loopSphere loopSphereOrientation X d₀ ⟶
      (a (loopSphere.vert d₀))ᘁ ⊗ leg loopSphere loopSphereOrientation X d₀) :
    mk k loopSphere loopSphereOrientation id (loopColour loopSphereOrientation a X) (fun f =>
        discCornerDress loopSphereOrientation id a
            (fun d => η_ (a (loopSphere.vert ((loopSphere.rot⁻¹ * loopSphere.flip) d))) _)
            X f (some ⟨𝟙_ C, β f⟩) (ψ f) ≫
          listMap (couponAt loopSphereOrientation a X d₀ φ) (walk loopSphere (id f)) ≫
          listMap (loopConv loopSphereOrientation a X) (walk loopSphere (id f))) =
      couponMk k loopSphereOrientation id a
        (fun d => η_ (a (loopSphere.vert ((loopSphere.rot⁻¹ * loopSphere.flip) d))) _) X ψ
        (couponAt loopSphereOrientation a X d₀ φ) := by
  classical
  have hA : mk k loopSphere loopSphereOrientation id (loopColour loopSphereOrientation a X)
      (fun f =>
        discCornerDress loopSphereOrientation id a
            (fun d => η_ (a (loopSphere.vert ((loopSphere.rot⁻¹ * loopSphere.flip) d))) _)
            X f (some ⟨𝟙_ C, β f⟩) (ψ f) ≫
          listMap (couponAt loopSphereOrientation a X d₀ φ) (walk loopSphere (id f)) ≫
          listMap (loopConv loopSphereOrientation a X) (walk loopSphere (id f))) =
      couponMk k loopSphereOrientation id a
        (fun d => η_ (a (loopSphere.vert ((loopSphere.rot⁻¹ * loopSphere.flip) d))) _ ≫
          (unitTwist (β d) (a (loopSphere.vert ((loopSphere.rot⁻¹ * loopSphere.flip) d)))).inv ▷
            _) X ψ
        (couponAt loopSphereOrientation a X d₀ φ) :=
    congrArg (mk k loopSphere loopSphereOrientation id _) (funext fun f => congrArg (· ≫ _)
      (discCornerDress_some_unit_of_minimalPeriod_one loopSphereOrientation id a _ _ X f (β f)
        (minimalPeriod_loopSphere f) rfl (ψ f)))
  have hΘ : ∀ d : Fin 2, couponAt loopSphereOrientation a X d₀ φ d ≫
        (((if d = d₀ then 𝟙 (a (loopSphere.vert d))
            else (unitTwist (β 1) (a (loopSphere.vert d))).inv)ᘁ ▷
            leg loopSphere loopSphereOrientation X d) ⊗ₘ
          (if loopSphere.flip d = d₀
            then 𝟙 (a (loopSphere.vert ((loopSphere.rot⁻¹ * loopSphere.flip) d)))
            else (unitTwist (β 1)
              (a (loopSphere.vert ((loopSphere.rot⁻¹ * loopSphere.flip) d)))).inv)) =
      (((if d = d₀ then 𝟙 (a (loopSphere.vert d))
            else (unitTwist (β 1) (a (loopSphere.vert d))).inv)ᘁ ▷
            leg loopSphere loopSphereOrientation X d) ⊗ₘ
          (if loopSphere.flip d = d₀
            then 𝟙 (a (loopSphere.vert ((loopSphere.rot⁻¹ * loopSphere.flip) d)))
            else (unitTwist (β 1)
              (a (loopSphere.vert ((loopSphere.rot⁻¹ * loopSphere.flip) d)))).inv)) ≫
        couponAt loopSphereOrientation a X d₀ φ d := by
    intro d
    by_cases h : d = d₀
    · subst h
      rw [if_pos rfl, couponAt_self, rightAdjointMate_id, id_whiskerRight, id_tensorHom]
      exact (whisker_exchange _ _).symm
    · rw [couponAt_of_ne loopSphereOrientation a X h, Category.id_comp, Category.comp_id]
  have hB := couponMk_slide_endo (k := k) loopSphereOrientation id a
    (fun v d => if d = d₀ then 𝟙 (a v) else (unitTwist (β 1) (a v)).inv)
    (fun d => if d = 0 then (unitTwist (β 0) _).inv else 𝟙 _) X ψ
    (couponAt loopSphereOrientation a X d₀ φ) hΘ
  have h10 : ∀ Z : C, (unitTwist (β 1) Z).inv = (unitTwist (β 0) Z).hom := fun Z => by
    rw [← cancel_mono (unitTwist (β 1) Z).hom, Iso.inv_hom_id, hβ]
  have hc : ∀ d : Fin 2, loopSphereOrientation.1 ((loopSphere.rot⁻¹ * loopSphere.flip) d) =
      loopSphereOrientation.1 d := by decide
  have hp : ∀ d d' : Fin 2, (loopSphere.rot⁻¹ * loopSphere.flip) d = d' ↔ d = d' := by decide
  have hf0 : loopSphere.flip 0 = 1 := by decide
  have hf1 : loopSphere.flip 1 = 0 := by decide
  have ho0 : loopSphereOrientation.1 0 = true := rfl
  have ho1 : loopSphereOrientation.1 1 = false := rfl
  have hcornerL : ∀ e d : Fin 2,
      (bif loopSphereOrientation.1 ((loopSphere.rot⁻¹ * loopSphere.flip) d) then
            𝟙 (a (loopSphere.vert ((loopSphere.rot⁻¹ * loopSphere.flip) d)))
          else
            if (loopSphere.rot⁻¹ * loopSphere.flip) d = e then
              𝟙 (a (loopSphere.vert ((loopSphere.rot⁻¹ * loopSphere.flip) d)))
            else (unitTwist (β 1)
              (a (loopSphere.vert ((loopSphere.rot⁻¹ * loopSphere.flip) d)))).inv) ≫
          (if d = 0 then (unitTwist (β 0)
              (a (loopSphere.vert ((loopSphere.rot⁻¹ * loopSphere.flip) d)))).inv
            else 𝟙 (a (loopSphere.vert ((loopSphere.rot⁻¹ * loopSphere.flip) d)))) ≫
            (bif loopSphereOrientation.1 d then
              𝟙 (a (loopSphere.vert ((loopSphere.rot⁻¹ * loopSphere.flip) d)))
            else
              if loopSphere.flip d = e then
                𝟙 (a (loopSphere.vert ((loopSphere.rot⁻¹ * loopSphere.flip) d)))
              else (unitTwist (β 1)
                (a (loopSphere.vert ((loopSphere.rot⁻¹ * loopSphere.flip) d)))).inv) =
        (unitTwist (β d) (a (loopSphere.vert ((loopSphere.rot⁻¹ * loopSphere.flip) d)))).inv := by
    have h01 : ¬ (0 : Fin 2) = 1 := by decide
    have h10' : ¬ (1 : Fin 2) = 0 := by decide
    refine Fin.forall_fin_two.2
        ⟨Fin.forall_fin_two.2 ⟨?_, ?_⟩, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩ <;>
      simp only [hc, hp, hf0, hf1, ho0, ho1, h01, h10', cond_true, cond_false, if_true,
        if_false, Category.id_comp, Category.comp_id]
  have hcornerR : ∀ e d : Fin 2,
      (bif loopSphereOrientation.1 ((loopSphere.rot⁻¹ * loopSphere.flip) d) then
            if (loopSphere.rot⁻¹ * loopSphere.flip) d = e then
              𝟙 (a (loopSphere.vert ((loopSphere.rot⁻¹ * loopSphere.flip) d)))
            else (unitTwist (β 1)
              (a (loopSphere.vert ((loopSphere.rot⁻¹ * loopSphere.flip) d)))).inv
          else 𝟙 (a (loopSphere.vert ((loopSphere.rot⁻¹ * loopSphere.flip) d)))) ≫
          (if d = 0 then (unitTwist (β 0)
              (a (loopSphere.vert ((loopSphere.rot⁻¹ * loopSphere.flip) d)))).inv
            else 𝟙 (a (loopSphere.vert ((loopSphere.rot⁻¹ * loopSphere.flip) d)))) ≫
            (bif loopSphereOrientation.1 d then
              if loopSphere.flip d = e then
                𝟙 (a (loopSphere.vert ((loopSphere.rot⁻¹ * loopSphere.flip) d)))
              else (unitTwist (β 1)
                (a (loopSphere.vert ((loopSphere.rot⁻¹ * loopSphere.flip) d)))).inv
            else 𝟙 (a (loopSphere.vert ((loopSphere.rot⁻¹ * loopSphere.flip) d)))) =
        𝟙 (a (loopSphere.vert ((loopSphere.rot⁻¹ * loopSphere.flip) d))) := by
    have h01 : ¬ (0 : Fin 2) = 1 := by decide
    have h10' : ¬ (1 : Fin 2) = 0 := by decide
    refine Fin.forall_fin_two.2
        ⟨Fin.forall_fin_two.2 ⟨?_, ?_⟩, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩ <;>
      simp only [hc, hp, hf0, hf1, ho0, ho1, h01, h10', cond_true, cond_false, if_true,
        if_false, Category.comp_id, h10, Iso.inv_hom_id, Iso.hom_inv_id]
  simp only [hcornerL, hcornerR, id_whiskerRight, Category.comp_id] at hB
  exact hA.trans hB

/-- On the sphere with one vertex whose two faces are discs coloured by the unit object with
half-braidings `β 0` and `β 1`, the relations that fill the vertex in are those of the sphere
without marked points when the two half-braidings cancel: on every object `Z` the composite
of `β 0` and `β 1` through the unitors is the unitors, so the twists are inverse to each
other. -/
theorem extendedCrossRelations_loopSphere_eq_crossRelations (o : Orientation loopSphere)
    (ho : o.1 0 = true) (base : Fin 2 → Fin 2) (hbase : ∀ f, loopSphere.face (base f) = f)
    (β : Fin 2 → HalfBraiding (𝟙_ C))
    (h : ∀ Z : C, ((β 0).β Z).hom ≫ (ρ_ Z).hom ≫ (λ_ Z).inv ≫ ((β 1).β Z).hom =
      (λ_ Z).hom ≫ (ρ_ Z).inv) :
    extendedCrossRelations k C loopSphere o base (fun f => some ⟨𝟙_ C, β f⟩) =
      crossRelations k C loopSphere o base := by
  have hβ : ∀ Z : C, (unitTwist (β 0) Z).hom ≫ (unitTwist (β 1) Z).hom = 𝟙 Z := fun Z =>
    unitTwist_hom_comp_unitTwist_hom (β 0) (β 1) Z (h Z)
  obtain rfl := orientation_loopSphere_eq o ho
  obtain rfl := base_loopSphere_eq base hbase
  rw [crossRelations_eq_span_contract k loopSphereOrientation id hbase]
  rw [extendedCrossRelations_eq_span]
  congr 1
  ext x
  constructor
  · rintro ⟨A, G, d₀, φ, hd, rfl⟩
    exact ⟨A, G, d₀, φ, hd, congrArg₂ (· - ·)
      (mk_discCornerDress_loopSphere k β hβ (loopAt (loopSphere.vert d₀) A) G.1 G.2 d₀ φ) rfl⟩
  · rintro ⟨A, G, d₀, φ, hd, rfl⟩
    exact ⟨A, G, d₀, φ, hd, congrArg₂ (· - ·)
      (mk_discCornerDress_loopSphere k β hβ (loopAt (loopSphere.vert d₀) A) G.1 G.2 d₀ φ).symm
      rfl⟩

end Sphere

end StringNet
