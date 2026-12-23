/-
The discs of the two surfaces of a cobordism under the cells of the cylinder.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.DisjointUnion.Cells
import Canon.TuraevViro.Extended.RelativeComplex

/-!
# Loops at the discs of the two surfaces of a cobordism

Two faces of combinatorial maps whose sides correspond position by position, with equal signs,
colours and vertex colours, have equal words, and their dressed vertices and the maps of pairs of
morphisms on their sides correspond.  In `W : RelativeComplex S S' L Q` the two discs of one
index are such faces for colours of the vertices and edges of `L`.

## Main definitions

* `ShortProofs.TuraevViroExtended.faceSide`: the sides of a face from a given one on.

## Main results

* `ShortProofs.TuraevViroExtended.discCornerVertex_faceSide`,
  `ShortProofs.TuraevViroExtended.discMap_listMap_faceSide`: corresponding faces correspond.
* `ShortProofs.TuraevViroExtended.sign_disc`, `ShortProofs.TuraevViroExtended.edge_disc`: the two
  discs of one index have the same sides.
-/

universe w v u

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory Autonomous TensorCat StringNet _root_.TuraevViro
open PreAbstractSimplicialComplex

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

section Faces

variable {D₁ V₁ E₁ F₁ D₂ V₂ E₂ F₂ : Type} [Finite D₁] [Finite D₂]
  {M₁ : CombinatorialMapB D₁ V₁ E₁ F₁} {o₁ : Orientation M₁} {base₁ : F₁ → D₁}
  {M₂ : CombinatorialMapB D₂ V₂ E₂ F₂} {o₂ : Orientation M₂} {base₂ : F₂ → D₂}

/-- The side `i` steps after `x` around the face to the left of `x`. -/
def faceSide {D V E F : Type} [Finite D] (M : CombinatorialMapB D V E F) (x : D) (i : ℕ) : D :=
  (⇑(M.rot⁻¹ * M.flip))^[i] x

theorem faceSide_succ (x : D₁) (i : ℕ) :
    faceSide M₁ x (i + 1) = (M₁.rot⁻¹ * M₁.flip) (faceSide M₁ x i) :=
  Function.iterate_succ_apply' _ _ _

/-- The positions of the sides of a face give its walk. -/
theorem map_faceSide (x : D₁) :
    (List.iterate Nat.succ 0 (Function.minimalPeriod (⇑(M₁.rot⁻¹ * M₁.flip)) x)).map
      (faceSide M₁ x) = walk M₁ x :=
  ShortProofs.TuraevViro.map_iterate_eq (φ := faceSide M₁ x) (faceSide_succ x) _ _ _ rfl

variable {f₁ : F₁} {f₂ : F₂}
  (hlen : Function.minimalPeriod (⇑(M₁.rot⁻¹ * M₁.flip)) (base₁ f₁) =
    Function.minimalPeriod (⇑(M₂.rot⁻¹ * M₂.flip)) (base₂ f₂))

include hlen in
omit [RightRigidCategory C] in
/-- Products along two corresponding faces are equal. -/
theorem listObj_faceSide_eq {g₁ : D₁ → C} {g₂ : D₂ → C}
    (h : ∀ i, g₁ (faceSide M₁ (base₁ f₁) i) = g₂ (faceSide M₂ (base₂ f₂) i)) :
    listObj g₁ (walk M₁ (base₁ f₁)) = listObj g₂ (walk M₂ (base₂ f₂)) :=
  ((listObj_eq_of_map (P' := g₁ ∘ faceSide M₁ (base₁ f₁)) (P := g₁) (fun _ => rfl)
    (map_faceSide (base₁ f₁))).symm).trans
      (listObj_eq_of_map (P' := g₁ ∘ faceSide M₁ (base₁ f₁)) (P := g₂)
        (ι := faceSide M₂ (base₂ f₂))
        (W' := List.iterate Nat.succ 0
          (Function.minimalPeriod (⇑(M₁.rot⁻¹ * M₁.flip)) (base₁ f₁))) h
        (by rw [hlen]; exact map_faceSide (base₂ f₂)))

include hlen in
omit [RightRigidCategory C] in
/-- Products of morphisms along two corresponding faces agree. -/
theorem listMap_faceSide {g₁ g₁' : D₁ → C} {g₂ g₂' : D₂ → C}
    (h : ∀ i, g₁ (faceSide M₁ (base₁ f₁) i) = g₂ (faceSide M₂ (base₂ f₂) i))
    (h' : ∀ i, g₁' (faceSide M₁ (base₁ f₁) i) = g₂' (faceSide M₂ (base₂ f₂) i))
    (G₁ : ∀ d, g₁ d ⟶ g₁' d) (G₂ : ∀ d, g₂ d ⟶ g₂' d)
    (hG : ∀ i, G₁ (faceSide M₁ (base₁ f₁) i) ≫ eqToHom (h' i) =
      eqToHom (h i) ≫ G₂ (faceSide M₂ (base₂ f₂) i)) :
    listMap G₁ (walk M₁ (base₁ f₁)) ≫ eqToHom (listObj_faceSide_eq hlen h') =
      eqToHom (listObj_faceSide_eq hlen h) ≫ listMap G₂ (walk M₂ (base₂ f₂)) := by
  have e₁ := listMap_comp_eqToHom (P' := g₁ ∘ faceSide M₁ (base₁ f₁))
    (Q' := g₁' ∘ faceSide M₁ (base₁ f₁)) (P := g₁) (Q := g₁')
    (ι := faceSide M₁ (base₁ f₁)) (fun _ => rfl) (fun _ => rfl)
    (fun i => G₁ (faceSide M₁ (base₁ f₁) i)) G₁
    (fun i => (Category.comp_id _).trans (Category.id_comp _).symm) (map_faceSide (base₁ f₁))
  have hw : (List.iterate Nat.succ 0
      (Function.minimalPeriod (⇑(M₁.rot⁻¹ * M₁.flip)) (base₁ f₁))).map
        (faceSide M₂ (base₂ f₂)) = walk M₂ (base₂ f₂) := by
    rw [hlen]; exact map_faceSide (base₂ f₂)
  have e₂ := listMap_comp_eqToHom (P' := g₁ ∘ faceSide M₁ (base₁ f₁))
    (Q' := g₁' ∘ faceSide M₁ (base₁ f₁)) h h'
    (fun i => G₁ (faceSide M₁ (base₁ f₁) i)) G₂ hG hw
  rw [← cancel_epi (eqToHom (listObj_eq_of_map (P' := g₁ ∘ faceSide M₁ (base₁ f₁))
    (P := g₁) (fun _ => rfl) (map_faceSide (base₁ f₁)))), ← Category.assoc, ← e₁, Category.assoc,
    eqToHom_trans, eqToHom_trans_assoc]
  exact e₂

variable {X₁ : E₁ → C} {X₂ : E₂ → C}
  (hsign : ∀ i, o₁.1 (faceSide M₁ (base₁ f₁) i) = o₂.1 (faceSide M₂ (base₂ f₂) i))
  (hX : ∀ i, X₁ (M₁.edge (faceSide M₁ (base₁ f₁) i)) =
    X₂ (M₂.edge (faceSide M₂ (base₂ f₂) i)))

include hsign hX in
/-- Corresponding sides have legs of one colour. -/
theorem leg_faceSide_eq (i : ℕ) :
    leg M₁ o₁ X₁ (faceSide M₁ (base₁ f₁) i) = leg M₂ o₂ X₂ (faceSide M₂ (base₂ f₂) i) := by
  simp only [leg, hsign i, hX i]

variable {a₁ : V₁ → C} {a₂ : V₂ → C}

omit [Finite D₂] in
/-- The colour with loops of the edge of a side, in terms of the side. -/
theorem loopColour_edge (a : V₁ → C) (X : E₁ → C) (d : D₁) :
    loopColour o₁ a X (M₁.edge d) =
      if o₁.1 d then ((a (M₁.vert d))ᘁ ⊗ X (M₁.edge d)) ⊗ a (M₁.vert ((M₁.rot⁻¹ * M₁.flip) d))
      else ((a (M₁.vert ((M₁.rot⁻¹ * M₁.flip) d)))ᘁ ⊗ X (M₁.edge d)) ⊗ a (M₁.vert d) := by
  unfold loopColour
  cases h : o₁.1 d
  · rw [posDart_edge_of_neg M₁ o₁ h, if_neg Bool.false_ne_true, vert_next_flip,
      vert_flip_eq_vert_next]
  · rw [posDart_edge_of_pos M₁ o₁ h, if_pos rfl]

variable (ha : ∀ i, a₁ (M₁.vert (faceSide M₁ (base₁ f₁) i)) =
  a₂ (M₂.vert (faceSide M₂ (base₂ f₂) i)))

include ha in
omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- Corresponding sides end at vertices of one colour. -/
theorem vertNext_faceSide_eq (i : ℕ) :
    a₁ (M₁.vert ((M₁.rot⁻¹ * M₁.flip) (faceSide M₁ (base₁ f₁) i))) =
      a₂ (M₂.vert ((M₂.rot⁻¹ * M₂.flip) (faceSide M₂ (base₂ f₂) i))) := by
  rw [← faceSide_succ, ← faceSide_succ]
  exact ha (i + 1)

include hsign hX ha in
/-- Corresponding sides have one colour with loops. -/
theorem loopColour_faceSide_eq (i : ℕ) :
    loopColour o₁ a₁ X₁ (M₁.edge (faceSide M₁ (base₁ f₁) i)) =
      loopColour o₂ a₂ X₂ (M₂.edge (faceSide M₂ (base₂ f₂) i)) := by
  rw [loopColour_edge, loopColour_edge, hsign i, hX i, ha i, vertNext_faceSide_eq ha i]

variable [PivotalCategoryB C]

include hsign hX ha in
/-- Corresponding sides have one identification of the leg with loops. -/
theorem loopConv_faceSide (i : ℕ) :
    loopConv o₁ a₁ X₁ (faceSide M₁ (base₁ f₁) i) ≫
        eqToHom (leg_faceSide_eq hsign (loopColour_faceSide_eq hsign hX ha) i) =
      eqToHom (by rw [ha i, leg_faceSide_eq hsign hX i, vertNext_faceSide_eq ha i]) ≫
        loopConv o₂ a₂ X₂ (faceSide M₂ (base₂ f₂) i) := by
  have hT := ha i
  have hH := vertNext_faceSide_eq ha i
  have hZ := hX i
  have hL := loopColour_faceSide_eq hsign hX ha i
  have hb := hsign i
  revert hT hH hZ hL hb
  generalize_proofs q₁ q₂
  revert q₁ q₂
  generalize faceSide M₁ (base₁ f₁) i = d₁
  generalize faceSide M₂ (base₂ f₂) i = d₂
  intro q₁ q₂ hT hH hZ hL hb
  have hneg : ∀ {T₀ T Z₀ Z H₀ H : C} (_ : T₀ = T) (_ : Z₀ = Z) (_ : H₀ = H)
      (h' : ((((H₀ᘁ : C) ⊗ Z₀) ⊗ T₀)ᘁ : C) = (((Hᘁ : C) ⊗ Z) ⊗ T)ᘁ)
      (h : (((T₀ᘁ : C) ⊗ (Z₀ᘁ : C)) ⊗ H₀ : C) = ((Tᘁ : C) ⊗ (Zᘁ : C)) ⊗ H),
      negConv T₀ Z₀ H₀ ≫ eqToHom h' = eqToHom h ≫ negConv T Z H := by
    rintro T₀ T Z₀ Z H₀ H rfl rfl rfl h' h
    simp
  have key : ∀ (b₁ b : Bool), b₁ = b → ∀ (h₁ : o₁.1 d₁ = b₁) (h : o₂.1 d₂ = b)
      (hP : (((a₁ (M₁.vert d₁))ᘁ ⊗ signed b₁ (X₁ (M₁.edge d₁))) ⊗
          a₁ (M₁.vert ((M₁.rot⁻¹ * M₁.flip) d₁)) : C) =
        ((a₂ (M₂.vert d₂))ᘁ ⊗ signed b (X₂ (M₂.edge d₂))) ⊗
          a₂ (M₂.vert ((M₂.rot⁻¹ * M₂.flip) d₂)))
      (hQ : signed b₁ (loopColour o₁ a₁ X₁ (M₁.edge d₁)) =
        signed b (loopColour o₂ a₂ X₂ (M₂.edge d₂))),
      loopConvAux o₁ a₁ X₁ d₁ b₁ h₁ ≫ eqToHom hQ =
        eqToHom hP ≫ loopConvAux o₂ a₂ X₂ d₂ b h := by
    rintro b₁ b rfl h₁ h hP hQ
    cases b₁ with
    | true =>
      simp only [loopConvAux]
      exact (eqToHom_trans _ _).trans (eqToHom_trans _ _).symm
    | false =>
      have hmove : ∀ {P₀ Q₀ P Q R₀ R : C} (f : P₀ ⟶ Q₀) (g : P ⟶ Q) (hPP : P₀ = P)
          (hQQ : Q₀ = Q) (h₁ : Q₀ = R₀) (hR : R₀ = R) (h₂ : Q = R),
          f ≫ eqToHom hQQ = eqToHom hPP ≫ g →
            (f ≫ eqToHom h₁) ≫ eqToHom hR = eqToHom hPP ≫ g ≫ eqToHom h₂ := by
        intro P₀ Q₀ P Q R₀ R f g hPP hQQ h₁ hR h₂ hfg
        subst hPP hQQ h₁ hR
        simpa using hfg
      exact hmove _ _ hP _ _ hQ _ (hneg hT hZ hH (by rw [hT, hZ, hH]) hP)
  exact key _ _ hb rfl rfl _ _

include hlen hsign hX ha in
/-- **Dressed vertices of corresponding faces agree.** -/
theorem discCornerVertex_faceSide (y : Option (Center C))
    (ψ : 𝟙_ C ⟶ discWord y (boundaryWord M₁ o₁ base₁ X₁ f₁)) :
    discCornerVertex o₁ base₁ a₁ X₁ f₁ y ψ ≫
        eqToHom (congrArg (discWord y) (listObj_faceSide_eq hlen
          (leg_faceSide_eq hsign (loopColour_faceSide_eq hsign hX ha)))) =
      discCornerVertex o₂ base₂ a₂ X₂ f₂ y
        (ψ ≫ eqToHom (congrArg (discWord y)
          (listObj_faceSide_eq hlen (leg_faceSide_eq hsign hX)))) := by
  have hP : ∀ i, ((a₁ (M₁.vert (faceSide M₁ (base₁ f₁) i)))ᘁ : C) =
      (a₂ (M₂.vert (faceSide M₂ (base₂ f₂) i)))ᘁ := fun i => by rw [ha i]
  have hη : ∀ {G₀ G : C}, G₀ = G → ∀ h : (G₀ ⊗ (G₀ᘁ : C)) = G ⊗ (Gᘁ : C),
      η_ G₀ (G₀ᘁ : C) ≫ eqToHom h = η_ G (Gᘁ : C) := by
    rintro G₀ G rfl h
    simp
  have hcl : ∀ {G₀ G : C}, G₀ = G → ∀ h : ((G₀ᘁ : C) ⊗ G₀) = (Gᘁ : C) ⊗ G,
      pivotalCoevaluation G₀ ≫ eqToHom h = pivotalCoevaluation G := by
    rintro G₀ G rfl h
    simp
  have hε : ∀ {G₀ G : C}, G₀ = G → ∀ h : ((G₀ᘁ : C) ⊗ G₀) = (Gᘁ : C) ⊗ G,
      ε_ G₀ (G₀ᘁ : C) = eqToHom h ≫ ε_ G (Gᘁ : C) := by
    rintro G₀ G rfl h
    simp
  have hs₁ : ∀ i, faceSide M₁ (base₁ f₁) i.succ =
      (M₁.rot⁻¹ * M₁.flip) (faceSide M₁ (base₁ f₁) i) := faceSide_succ _
  have hs₂ : ∀ i, faceSide M₂ (base₂ f₂) i.succ =
      (M₂.rot⁻¹ * M₂.flip) (faceSide M₂ (base₂ f₂) i) := faceSide_succ _
  have hnext₁ : ∀ i, a₁ (M₁.vert (faceSide M₁ (base₁ f₁) i.succ)) =
      a₁ (M₁.vert ((M₁.rot⁻¹ * M₁.flip) (faceSide M₁ (base₁ f₁) i))) := fun i => by rw [hs₁]
  have hS₂ : ∀ i, a₁ (M₁.vert (faceSide M₁ (base₁ f₁) i.succ)) =
      a₂ (M₂.vert ((M₂.rot⁻¹ * M₂.flip) (faceSide M₂ (base₂ f₂) i))) := fun i => by rw [ha, hs₂]
  have hend : faceSide M₁ (base₁ f₁)
      (Nat.succ^[Function.minimalPeriod (⇑(M₁.rot⁻¹ * M₁.flip)) (base₁ f₁)] 0) = base₁ f₁ := by
    rw [ShortProofs.TuraevViro.iterate_eq (φ := faceSide M₁ (base₁ f₁)) hs₁ _ 0 _ rfl]
    exact Function.iterate_minimalPeriod
  have h₁ := fun ψ₀ => ShortProofs.TuraevViro.discDressWord_map (φ := faceSide M₁ (base₁ f₁))
    (A := leg M₁ o₁ X₁) (P := fun d => ((a₁ (M₁.vert d))ᘁ : C))
    (S := fun d => a₁ (M₁.vert ((M₁.rot⁻¹ * M₁.flip) d)))
    (κ := fun d => η_ (a₁ (M₁.vert ((M₁.rot⁻¹ * M₁.flip) d))) _)
    hs₁ (fun _ => rfl) (fun _ => rfl) hnext₁ (fun i => hη (hnext₁ i) _)
    (Function.minimalPeriod (⇑(M₁.rot⁻¹ * M₁.flip)) (base₁ f₁)) 0 (base₁ f₁) rfl
    (rfl : a₁ (M₁.vert (faceSide M₁ (base₁ f₁) 0)) = a₁ (M₁.vert (base₁ f₁))) _
    (pivotalCoevaluation (a₁ (M₁.vert (base₁ f₁)))) (hcl rfl _)
    (eqToHom (congrArg (fun x => (a₁ (M₁.vert x))ᘁ ⊗ a₁ (M₁.vert (faceSide M₁ (base₁ f₁) 0)))
        hend) ≫
      ε_ (a₁ (M₁.vert (faceSide M₁ (base₁ f₁) 0))) ((a₁ (M₁.vert (faceSide M₁ (base₁ f₁) 0)))ᘁ))
    (eqToHom (congrArg (fun x => (a₁ (M₁.vert x))ᘁ ⊗ a₁ (M₁.vert (base₁ f₁)))
        Function.iterate_minimalPeriod) ≫
      ε_ (a₁ (M₁.vert (base₁ f₁))) ((a₁ (M₁.vert (base₁ f₁)))ᘁ))
    (eqToHom_trans_assoc _ _ _).symm y ψ₀
  have hend₂ : (⇑(M₂.rot⁻¹ * M₂.flip))^[Function.minimalPeriod (⇑(M₁.rot⁻¹ * M₁.flip))
      (base₁ f₁)] (base₂ f₂) = base₂ f₂ := by
    rw [hlen]; exact Function.iterate_minimalPeriod
  have h₂ := fun ψ₀ => ShortProofs.TuraevViro.discDressWord_map (φ := faceSide M₂ (base₂ f₂))
    (A := leg M₂ o₂ X₂) (P := fun d => ((a₂ (M₂.vert d))ᘁ : C))
    (S := fun d => a₂ (M₂.vert ((M₂.rot⁻¹ * M₂.flip) d)))
    (κ := fun d => η_ (a₂ (M₂.vert ((M₂.rot⁻¹ * M₂.flip) d))) _)
    hs₂ (leg_faceSide_eq hsign hX) hP hS₂ (fun i => hη (hS₂ i) _)
    (Function.minimalPeriod (⇑(M₁.rot⁻¹ * M₁.flip)) (base₁ f₁)) 0 (base₂ f₂) rfl
    (ha 0 : a₁ (M₁.vert (faceSide M₁ (base₁ f₁) 0)) = a₂ (M₂.vert (base₂ f₂))) _
    (pivotalCoevaluation (a₂ (M₂.vert (base₂ f₂)))) (hcl (ha 0) _)
    (eqToHom (congrArg (fun x => (a₁ (M₁.vert x))ᘁ ⊗ a₁ (M₁.vert (faceSide M₁ (base₁ f₁) 0)))
        hend) ≫
      ε_ (a₁ (M₁.vert (faceSide M₁ (base₁ f₁) 0))) ((a₁ (M₁.vert (faceSide M₁ (base₁ f₁) 0)))ᘁ))
    (eqToHom (congrArg (fun x => (a₂ (M₂.vert x))ᘁ ⊗ a₂ (M₂.vert (base₂ f₂))) hend₂) ≫
      ε_ (a₂ (M₂.vert (base₂ f₂))) ((a₂ (M₂.vert (base₂ f₂)))ᘁ))
    (by
      rw [hε (G := a₂ (M₂.vert (base₂ f₂))) (ha 0) (by
        rw [show a₁ (M₁.vert (faceSide M₁ (base₁ f₁) 0)) = a₂ (M₂.vert (base₂ f₂)) from ha 0])]
      exact (eqToHom_trans_assoc _ _ _).trans (eqToHom_trans_assoc _ _ _).symm) y ψ₀
  have hw₁ := map_faceSide (M₁ := M₁) (base₁ f₁)
  set ψ₀ : 𝟙_ C ⟶ discWord y (listObj (fun i => leg M₁ o₁ X₁ (faceSide M₁ (base₁ f₁) i))
      (List.iterate Nat.succ 0 (Function.minimalPeriod (⇑(M₁.rot⁻¹ * M₁.flip)) (base₁ f₁)))) :=
    ψ ≫ eqToHom (congrArg (discWord y) (listObj_eq_of_map
      (P' := fun i => leg M₁ o₁ X₁ (faceSide M₁ (base₁ f₁) i)) (fun _ => rfl) hw₁).symm) with hψ₀
  have k₁ := h₁ ψ₀
  rw [hψ₀, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id] at k₁
  have k₂ := h₂ ψ₀
  rw [hψ₀, Category.assoc, eqToHom_trans] at k₂
  -- the last identifications
  have hmain : ∀ (n₂ : ℕ) (_ : (Function.minimalPeriod (⇑(M₁.rot⁻¹ * M₁.flip)) (base₁ f₁)) = n₂)
      (hz : (⇑(M₂.rot⁻¹ * M₂.flip))^[n₂] (base₂ f₂) = base₂ f₂)
      (hout : listObj (fun d => ((a₁ (M₁.vert d))ᘁ ⊗ leg M₁ o₁ X₁ d) ⊗
          a₁ (M₁.vert ((M₁.rot⁻¹ * M₁.flip) d))) (walk M₁ (base₁ f₁)) =
        listObj (fun d => ((a₂ (M₂.vert d))ᘁ ⊗ leg M₂ o₂ X₂ d) ⊗
          a₂ (M₂.vert ((M₂.rot⁻¹ * M₂.flip) d)))
          (List.iterate (⇑(M₂.rot⁻¹ * M₂.flip)) (base₂ f₂) n₂))
      (hin : boundaryWord M₁ o₁ base₁ X₁ f₁ =
        listObj (leg M₂ o₂ X₂) (List.iterate (⇑(M₂.rot⁻¹ * M₂.flip)) (base₂ f₂) n₂)),
      discDressWord (A := leg M₁ o₁ X₁) (P := fun d => (a₁ (M₁.vert d))ᘁ)
          (S := fun d => a₁ (M₁.vert ((M₁.rot⁻¹ * M₁.flip) d))) (⇑(M₁.rot⁻¹ * M₁.flip))
          (fun d => η_ (a₁ (M₁.vert ((M₁.rot⁻¹ * M₁.flip) d))) _)
          (Function.minimalPeriod (⇑(M₁.rot⁻¹ * M₁.flip)) (base₁ f₁)) (base₁ f₁)
          (pivotalCoevaluation (a₁ (M₁.vert (base₁ f₁))))
          (eqToHom (congrArg (fun x => (a₁ (M₁.vert x))ᘁ ⊗ a₁ (M₁.vert (base₁ f₁)))
              Function.iterate_minimalPeriod) ≫
            ε_ (a₁ (M₁.vert (base₁ f₁))) ((a₁ (M₁.vert (base₁ f₁)))ᘁ)) y ψ ≫
        eqToHom (congrArg (discWord y) hout) =
      discDressWord (A := leg M₂ o₂ X₂) (P := fun d => (a₂ (M₂.vert d))ᘁ)
          (S := fun d => a₂ (M₂.vert ((M₂.rot⁻¹ * M₂.flip) d))) (⇑(M₂.rot⁻¹ * M₂.flip))
          (fun d => η_ (a₂ (M₂.vert ((M₂.rot⁻¹ * M₂.flip) d))) _) n₂ (base₂ f₂)
          (pivotalCoevaluation (a₂ (M₂.vert (base₂ f₂))))
          (eqToHom (congrArg (fun x => (a₂ (M₂.vert x))ᘁ ⊗ a₂ (M₂.vert (base₂ f₂))) hz) ≫
            ε_ (a₂ (M₂.vert (base₂ f₂))) ((a₂ (M₂.vert (base₂ f₂)))ᘁ)) y
          (ψ ≫ eqToHom (congrArg (discWord y) hin)) := by
    rintro n₂ rfl hz hout hin
    refine (congrArg (· ≫ eqToHom (congrArg (discWord y) hout)) k₁).symm.trans ?_
    refine (Category.assoc _ _ _).trans ?_
    rw [eqToHom_trans]
    exact k₂
  unfold discCornerVertex
  rw [Category.assoc, ShortProofs.TuraevViro.CellEmbedding.discMap_congr y
    (listObj_faceSide_eq hlen (g₁ := fun d => ((a₁ (M₁.vert d))ᘁ ⊗ leg M₁ o₁ X₁ d) ⊗
        a₁ (M₁.vert ((M₁.rot⁻¹ * M₁.flip) d)))
      (g₂ := fun d => ((a₂ (M₂.vert d))ᘁ ⊗ leg M₂ o₂ X₂ d) ⊗
        a₂ (M₂.vert ((M₂.rot⁻¹ * M₂.flip) d)))
      fun i => by rw [ha i, leg_faceSide_eq hsign hX i, vertNext_faceSide_eq ha i]) _ _ _
    (listMap_faceSide hlen _ _ _ _ (loopConv_faceSide hsign hX ha)), ← Category.assoc]
  exact congrArg (· ≫ _) (hmain _ hlen Function.iterate_minimalPeriod
    (listObj_faceSide_eq hlen
      fun i => by rw [ha i, leg_faceSide_eq hsign hX i, vertNext_faceSide_eq ha i])
    (listObj_faceSide_eq hlen (leg_faceSide_eq hsign hX)))

variable {X₁' : E₁ → C} {X₂' : E₂ → C}
  (hX' : ∀ i, X₁' (M₁.edge (faceSide M₁ (base₁ f₁) i)) =
    X₂' (M₂.edge (faceSide M₂ (base₂ f₂) i)))

include hlen in
omit [PivotalCategoryB C] in
/-- **Pairs of morphisms on the sides of corresponding faces agree.** -/
theorem discMap_listMap_faceSide (y : Option (Center C))
    (β₁ : ∀ e, X₁ e ⟶ X₁' e) (γ₁ : ∀ e, X₁' e ⟶ X₁ e)
    (β₂ : ∀ e, X₂ e ⟶ X₂' e) (γ₂ : ∀ e, X₂' e ⟶ X₂ e)
    (hβ : ∀ i, β₁ (M₁.edge (faceSide M₁ (base₁ f₁) i)) ≫ eqToHom (hX' i) =
      eqToHom (hX i) ≫ β₂ (M₂.edge (faceSide M₂ (base₂ f₂) i)))
    (hγ : ∀ i, γ₁ (M₁.edge (faceSide M₁ (base₁ f₁) i)) ≫ eqToHom (hX i) =
      eqToHom (hX' i) ≫ γ₂ (M₂.edge (faceSide M₂ (base₂ f₂) i))) :
    discMap y (listMap (fun d => signedMap (o₁.1 d) (β₁ (M₁.edge d)) (γ₁ (M₁.edge d)))
          (walk M₁ (base₁ f₁))) ≫
        eqToHom (congrArg (discWord y) (listObj_faceSide_eq hlen (leg_faceSide_eq hsign hX'))) =
      eqToHom (congrArg (discWord y) (listObj_faceSide_eq hlen (leg_faceSide_eq hsign hX))) ≫
        discMap y (listMap (fun d => signedMap (o₂.1 d) (β₂ (M₂.edge d)) (γ₂ (M₂.edge d)))
          (walk M₂ (base₂ f₂))) := by
  refine ShortProofs.TuraevViro.CellEmbedding.discMap_congr y _ _ _ _
    (listMap_faceSide hlen (leg_faceSide_eq hsign hX) (leg_faceSide_eq hsign hX') _ _ fun i => ?_)
  have key : ∀ {b₁ b₂ : Bool} (_ : b₁ = b₂) {A₁ A₂ B₁ B₂ : C} (hA : A₁ = A₂) (hB : B₁ = B₂)
      (β : A₁ ⟶ B₁) (γ : B₁ ⟶ A₁) (β' : A₂ ⟶ B₂) (γ' : B₂ ⟶ A₂),
      β ≫ eqToHom hB = eqToHom hA ≫ β' → γ ≫ eqToHom hA = eqToHom hB ≫ γ' →
      ∀ (hs : signed b₁ A₁ = signed b₂ A₂) (ht : signed b₁ B₁ = signed b₂ B₂),
      signedMap b₁ β γ ≫ eqToHom ht = eqToHom hs ≫ signedMap b₂ β' γ' := by
    rintro b₁ _ rfl A₁ _ B₁ _ rfl rfl β γ β' γ' hb hc hs ht
    simp only [eqToHom_refl, Category.comp_id, Category.id_comp] at hb hc ⊢
    rw [hb, hc]
  exact key (hsign i) (hX i) (hX' i) _ _ _ _ (hβ i) (hγ i) _ _

end Faces

section Cobordism

variable {n n' m : ℕ} {ι : Type} {K : PreAbstractSimplicialComplex (Fin n)}
  {P : Set (Fin 3 → Fin n)} {v : ι → Fin n} {K' : PreAbstractSimplicialComplex (Fin n')}
  {P' : Set (Fin 3 → Fin n')} {v' : ι → Fin n'} {S : DiscClosure K P v}
  {S' : DiscClosure K' P' v'} {L : PreAbstractSimplicialComplex (Fin m)}
  {Q : Set (Fin 4 → Fin m)} (W : RelativeComplex S S' L Q)

include W in
/-- The two discs of one index have as many sides. -/
theorem minimalPeriod_disc (j : ι) :
    Function.minimalPeriod (⇑(S.toMap.rot⁻¹ * S.toMap.flip)) (S.base.1 (Sum.inr j)) =
      Function.minimalPeriod (⇑(S'.toMap.rot⁻¹ * S'.toMap.flip)) (S'.base.1 (Sum.inr j)) := by
  simpa [walk] using congrArg List.length (W.disc_sides j)

include W in
/-- Corresponding sides of the two discs are one side in `L`. -/
theorem faceSide_disc (j : ι) (i : ℕ) :
    W.source (faceSide S.toMap (S.base.1 (Sum.inr j)) i).1.1 =
        W.target (faceSide S'.toMap (S'.base.1 (Sum.inr j)) i).1.1 ∧
      W.source (faceSide S.toMap (S.base.1 (Sum.inr j)) i).1.2 =
        W.target (faceSide S'.toMap (S'.base.1 (Sum.inr j)) i).1.2 := by
  have hlen := minimalPeriod_disc W j
  set N := Function.minimalPeriod (⇑(S.toMap.rot⁻¹ * S.toMap.flip)) (S.base.1 (Sum.inr j))
  have hpos : 0 < N := Function.minimalPeriod_pos_of_mem_periodicPts
    (Function.mk_mem_periodicPts (orderOf_pos (S.toMap.rot⁻¹ * S.toMap.flip)) (by
      rw [Function.IsPeriodicPt, Function.IsFixedPt, Equiv.Perm.iterate_eq_pow,
        pow_orderOf_eq_one]
      rfl))
  have e₁ : faceSide S.toMap (S.base.1 (Sum.inr j)) i =
      faceSide S.toMap (S.base.1 (Sum.inr j)) (i % N) :=
    (Function.iterate_mod_minimalPeriod_eq (n := i)).symm
  have e₂ : faceSide S'.toMap (S'.base.1 (Sum.inr j)) i =
      faceSide S'.toMap (S'.base.1 (Sum.inr j)) (i % N) := by
    rw [hlen]; exact (Function.iterate_mod_minimalPeriod_eq (n := i)).symm
  rw [e₁, e₂]
  have h := congrArg (fun l : List (Fin m × Fin m) => l[i % N]?) (W.disc_sides j)
  have hi₁ : i % N < Function.minimalPeriod (⇑(S.toMap.rot⁻¹ * S.toMap.flip))
      (S.base.1 (Sum.inr j)) := Nat.mod_lt i hpos
  have hi₂ : i % N < Function.minimalPeriod (⇑(S'.toMap.rot⁻¹ * S'.toMap.flip))
      (S'.base.1 (Sum.inr j)) := hlen ▸ Nat.mod_lt i hpos
  simp only [walk, List.getElem?_map] at h
  rw [List.getElem?_iterate _ _ _ _ hi₁, List.getElem?_iterate _ _ _ _ hi₂] at h
  simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
  exact h

include W in
theorem sign_disc (j : ι) (i : ℕ) :
    S.orientation.1 (faceSide S.toMap (S.base.1 (Sum.inr j)) i) =
      S'.orientation.1 (faceSide S'.toMap (S'.base.1 (Sum.inr j)) i) := by
  obtain ⟨h₁, h₂⟩ := faceSide_disc W j i
  simp only [DiscClosure.orientation, decide_eq_decide]
  rw [← W.source_strictMono.lt_iff_lt, ← W.target_strictMono.lt_iff_lt, h₁, h₂]

/-- Corresponding sides of the two discs lie on one edge of `L`. -/
theorem edge_disc (j : ι) (i : ℕ) :
    W.sourceEdge (S.toMap.edge (faceSide S.toMap (S.base.1 (Sum.inr j)) i)) =
      W.targetEdge (S'.toMap.edge (faceSide S'.toMap (S'.base.1 (Sum.inr j)) i)) := by
  obtain ⟨h₁, h₂⟩ := faceSide_disc W j i
  generalize faceSide S.toMap (S.base.1 (Sum.inr j)) i = d at h₁ h₂ ⊢
  generalize faceSide S'.toMap (S'.base.1 (Sum.inr j)) i = d' at h₁ h₂ ⊢
  show W.sourceEdge (Dart.edge d) = W.targetEdge (Dart.edge d')
  have hlt : d.1.1 < d.1.2 ↔ d'.1.1 < d'.1.2 := by
    rw [← W.source_strictMono.lt_iff_lt, ← W.target_strictMono.lt_iff_lt, h₁, h₂]
  by_cases h : d.1.1 < d.1.2
  · exact Subtype.ext (by simp [RelativeComplex.sourceEdge, RelativeComplex.targetEdge,
        RelativeComplex.mapEdge, Dart.edge, h, hlt.1 h, h₁, h₂])
  · exact Subtype.ext (by simp [RelativeComplex.sourceEdge, RelativeComplex.targetEdge,
        RelativeComplex.mapEdge, Dart.edge, Dart.swap, h, mt hlt.2 h, h₁, h₂])

end Cobordism

end ShortProofs.TuraevViroExtended
