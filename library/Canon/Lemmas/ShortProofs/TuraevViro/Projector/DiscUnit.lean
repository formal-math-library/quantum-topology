/-
Loops coloured by the unit object at the discs of an extended surface.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Projector.DiscLoop
import Canon.Lemmas.ShortProofs.TuraevViro.Projector.LoopOff
import Canon.Lemmas.StringNet.ExtendedLoopUnit

/-!
# A disc all of whose corners have unit loops

A strand coloured by the unit object crosses the leg of a disc by the unitors, so the vertex of a
2-cell, ordinary or a disc, whose corners have unit loops is the vertex itself.

## Main results

* `ShortProofs.TuraevViroExtended.discCornerVertex_unitLoop`: all loops coloured by the unit.
* `ShortProofs.TuraevViroExtended.discCornerVertex_offLoop`: the corners of one 2-cell.
-/

universe w v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory Autonomous TensorCat StringNet

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- A strand isomorphic to the unit object crosses the leg of a disc by the unitors. -/
theorem crossing_unitObject (z : Center C) {P : C} (u : P ≅ 𝟙_ C) :
    (z.2.β P).inv = u.hom ▷ z.1 ≫ (λ_ z.1).hom ≫ (ρ_ z.1).inv ≫ z.1 ◁ u.inv := by
  have hb : (z.2.β (𝟙_ C)).hom = (ρ_ z.1).hom ≫ (λ_ z.1).inv := discCross_unit (some z)
  have hn := z.2.naturality u.hom
  rw [hb] at hn
  rw [← cancel_epi (z.2.β P).hom, Iso.hom_inv_id, ← reassoc_of% hn]
  simp

/-- A closed unit strand around the vertex of a disc. -/
theorem loop_unit_crossing (z : Center C) {P W W' : C} (u : P ≅ 𝟙_ C) (cl : 𝟙_ C ⟶ P ⊗ 𝟙_ C)
    (ev : P ⊗ 𝟙_ C ⟶ 𝟙_ C) (hcl : cl ≫ u.hom ▷ 𝟙_ C = (ρ_ (𝟙_ C)).inv)
    (hev : u.hom ▷ 𝟙_ C ≫ (ρ_ (𝟙_ C)).hom = ev) (t : P ⊗ W ⟶ W' ⊗ P) (F : W ⟶ W')
    (ht : t ≫ W' ◁ u.hom = u.hom ▷ W ≫ (λ_ W).hom ≫ F ≫ (ρ_ W').inv)
    (ψ : 𝟙_ C ⟶ z.1 ⊗ W) :
    cl ≫ ((ρ_ P).inv ≫ P ◁ ψ ≫ (α_ P z.1 W).inv ≫ (z.2.β P).inv ▷ W ≫ (α_ z.1 P W).hom ≫
        z.1 ◁ t ≫ (α_ z.1 W' P).inv) ▷ 𝟙_ C ≫ (α_ (z.1 ⊗ W') P (𝟙_ C)).hom ≫
      (z.1 ⊗ W') ◁ ev ≫ (ρ_ (z.1 ⊗ W')).hom = ψ ≫ z.1 ◁ F := by
  obtain rfl : cl = (ρ_ (𝟙_ C)).inv ≫ u.inv ▷ 𝟙_ C := by
    rw [← hcl, Category.assoc, ← comp_whiskerRight, u.hom_inv_id, id_whiskerRight,
      Category.comp_id]
  obtain rfl : t = u.hom ▷ W ≫ (λ_ W).hom ≫ F ≫ (ρ_ W').inv ≫ W' ◁ u.inv := by
    rw [← reassoc_of% ht, ← whiskerLeft_comp, u.hom_inv_id, whiskerLeft_id, Category.comp_id]
  subst hev
  have hm : (ρ_ P).inv ≫ P ◁ ψ ≫ (α_ P z.1 W).inv ≫ (z.2.β P).inv ▷ W ≫ (α_ z.1 P W).hom ≫
      z.1 ◁ (u.hom ▷ W ≫ (λ_ W).hom ≫ F ≫ (ρ_ W').inv ≫ W' ◁ u.inv) ≫ (α_ z.1 W' P).inv =
      u.hom ≫ ψ ≫ z.1 ◁ F ≫ (ρ_ (z.1 ⊗ W')).inv ≫ (z.1 ⊗ W') ◁ u.inv := by
    rw [crossing_unitObject z u]
    calc
      _ = (ρ_ P).inv ≫ (P ◁ ψ ≫ u.hom ▷ (z.1 ⊗ W)) ⊗≫
            z.1 ◁ ((u.inv ≫ u.hom) ▷ W) ⊗≫ z.1 ◁ F ⊗≫ (z.1 ⊗ W') ◁ u.inv := by monoidal
      _ = _ := by
        rw [whisker_exchange, u.inv_hom_id]
        monoidal
  rw [hm]
  calc
    _ = (ρ_ (𝟙_ C)).inv ≫ ((u.inv ≫ u.hom) ≫ ψ ≫ z.1 ◁ F) ▷ 𝟙_ C ⊗≫
          (z.1 ⊗ W') ◁ ((u.inv ≫ u.hom) ▷ 𝟙_ C) ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by
      rw [u.inv_hom_id]
      monoidal

variable [RightRigidCategory C] [PivotalCategoryB C] {D V E F : Type}
  [Finite D] {M : CombinatorialMapB D V E F} (o : StringNet.Orientation M) (base : F → D)

/-- **Unit loops are invisible at every 2-cell**, ordinary or a disc. -/
theorem discCornerVertex_unitLoop (X : E → C) (f : F) :
    ∀ (y : Option (Center C)) (ψ : 𝟙_ C ⟶ discWord y (boundaryWord M o base X f)),
      discCornerVertex o base (fun _ : V => 𝟙_ C) X f y ψ =
        ψ ≫ discMap y (listMap (fun d => signedHom (o.1 d) (unitLegIso C (X (M.edge d))))
          (walk M (base f)))
  | none, ψ => cornerVertex_unit o base X f ψ
  | some z, ψ => by
    have hκ : (fun _ : D => η_ (𝟙_ C) (unitDual C) ≫ (𝟙 (𝟙_ C) ⊗ₘ (unitDualIso C).hom)) =
        fun _ => (λ_ (𝟙_ C)).inv := by
      funext _
      rw [id_tensorHom, coevaluation_comp_unitDualIso_hom, unitors_inv_equal]
    set n := Function.minimalPeriod (⇑(M.rot⁻¹ * M.flip)) (base f)
    have ht := thread_natural_strand (A := leg M o X) (s := ⇑(M.rot⁻¹ * M.flip))
      (P := fun _ => unitDual C) (S := fun _ => 𝟙_ C) (P₂ := fun _ => 𝟙_ C) (S₂ := fun _ => 𝟙_ C)
      (fun _ => η_ (𝟙_ C) (unitDual C)) (fun _ => (unitDualIso C).hom) (fun _ => 𝟙 (𝟙_ C))
      n (base f)
    rw [hκ, thread_unit] at ht
    set W := List.iterate (⇑(M.rot⁻¹ * M.flip)) (base f) n
    have ht' : thread (A := leg M o X) (P := fun _ => unitDual C) (S := fun _ => 𝟙_ C)
          (⇑(M.rot⁻¹ * M.flip)) (fun _ => η_ (𝟙_ C) (unitDual C)) n (base f) ≫
        listObj (fun d => (unitDual C ⊗ leg M o X d) ⊗ 𝟙_ C) W ◁ (unitDualIso C).hom =
        (unitDualIso C).hom ▷ listObj (leg M o X) W ≫ (λ_ _).hom ≫
          listMap (fun d => (unitLegIso C (leg M o X d)).hom) W ≫ (ρ_ _).inv := by
      have hu : listMap (fun d => (unitDualIso C).hom ▷ leg M o X d ⊗ₘ 𝟙 (𝟙_ C)) W ≫
          listMap (fun d => (unitDualIso C).inv ▷ leg M o X d ⊗ₘ 𝟙 (𝟙_ C)) W = 𝟙 _ := by
        rw [← listMap_comp, listMap_congr (g' := fun _ => 𝟙 _) fun d _ => ?_, listMap_id]
        simp
      have hv : listMap (fun d => (λ_ (leg M o X d)).inv ≫ (ρ_ (𝟙_ C ⊗ leg M o X d)).inv) W ≫
          listMap (fun d => (unitDualIso C).inv ▷ leg M o X d ⊗ₘ 𝟙 (𝟙_ C)) W =
          listMap (fun d => (unitLegIso C (leg M o X d)).hom) W := by
        rw [← listMap_comp]
        refine listMap_congr fun d _ => ?_
        dsimp only [unitLegIso]
        rw [tensorHom_id, Category.assoc, ← rightUnitor_inv_naturality]
      refine Eq.trans ?_ ((congrArg (· ≫ (listMap (fun d =>
        (unitDualIso C).inv ▷ leg M o X d ⊗ₘ 𝟙 (𝟙_ C)) W) ▷ 𝟙_ C) ht).trans ?_)
      · rw [Category.assoc, ← tensorHom_id _ (𝟙_ C), tensorHom_comp_tensorHom, hu,
          Category.comp_id, id_tensorHom]
      · simp only [Category.assoc, ← rightUnitor_inv_naturality]
        rw [reassoc_of% hv]
    have hleg : ∀ d : D, (unitLegIso C (leg M o X d)).hom ≫ loopConv o (fun _ : V => 𝟙_ C) X d =
        signedHom (o.1 d) (unitLegIso C (X (M.edge d))) :=
      fun d => unitLegIso_hom_comp_loopConvAux o X d (o.1 d) rfl
    have key := loop_unit_crossing z (unitDualIso C) (pivotalCoevaluation (𝟙_ C))
      (ε_ (𝟙_ C) (unitDual C)) pivotalCoevaluation_unit unitDualIso_hom_whiskerRight_comp _ _ ht' ψ
    dsimp only [discCornerVertex, discDressWord, discMap]
    simp only [eqToHom_refl, Category.id_comp]
    refine (congrArg (· ≫ _) key).trans ((Category.assoc _ _ _).trans ?_)
    refine congrArg (ψ ≫ ·) ((whiskerLeft_comp _ _ _).symm.trans (congrArg (z.1 ◁ ·) ?_))
    exact (listMap_comp _ _ _).symm.trans (listMap_congr fun d _ => hleg d)

variable [Preadditive C] (a : V → C) (X X' : E → C)

/-- **The vertex of a 2-cell whose corners have unit loops** is the vertex itself. -/
theorem discCornerVertex_offLoop (f : F)
    (ha : ∀ i, a (M.vert (faceSide M (base f) i)) = 𝟙_ C)
    (hX : ∀ d ∈ walk M (base f), X (M.edge d) = X' (M.edge d)) (y : Option (Center C))
    (ψ : 𝟙_ C ⟶ discWord y (boundaryWord M o base X f))
    (hw : boundaryWord M o base X f = boundaryWord M o base X' f) :
    discCornerVertex o base a X f y ψ ≫
        discMap y (listMap (fun d => signedMap (o.1 d) (offLoopHom o a X X' (M.edge d))
          (offLoopInv o a X X' (M.edge d))) (walk M (base f))) =
      ψ ≫ eqToHom (congrArg (discWord y) hw) := by
  have hside : ∀ i, faceSide M (base f) i ∈ walk M (base f) := fun i =>
    List.mem_iterate.2 ⟨_, Nat.mod_lt i (Function.minimalPeriod_pos_of_mem_periodicPts
      ((M.rot⁻¹ * M.flip).injective.mem_periodicPts _)), Function.iterate_mod_minimalPeriod_eq.symm⟩
  have hoff : ∀ i, IsOffLoop o a X X' (M.edge (faceSide M (base f) i)) := by
    intro i
    refine ⟨?_, ?_, hX _ (hside i)⟩
    · rcases Bool.eq_false_or_eq_true (o.1 (faceSide M (base f) i)) with hb | hb
      · rw [posDart_edge_of_pos M o hb]; exact ha i
      · rw [posDart_edge_of_neg M o hb]
        exact (congrArg a (vert_flip_eq_vert_next M _)).trans
          ((congrArg a (congrArg M.vert (faceSide_succ (M₁ := M) _ i).symm)).trans (ha (i + 1)))
    · rcases Bool.eq_false_or_eq_true (o.1 (faceSide M (base f) i)) with hb | hb
      · rw [posDart_edge_of_pos M o hb, ← faceSide_succ]; exact ha (i + 1)
      · rw [posDart_edge_of_neg M o hb]
        exact (congrArg a (vert_next_flip M _)).trans (ha i)
  have hsign : ∀ i, o.1 (faceSide M (base f) i) = o.1 (faceSide M (base f) i) := fun _ => rfl
  have hlc : ∀ i, loopColour o a X (M.edge (faceSide M (base f) i)) =
      loopColour o (fun _ : V => 𝟙_ C) X (M.edge (faceSide M (base f) i)) :=
    loopColour_faceSide_eq hsign (fun _ => rfl) ha
  -- the pairs with all loops coloured by the unit
  let β : ∀ e, loopColour o (fun _ : V => 𝟙_ C) X e ⟶ X' e :=
    offLoopHom o (fun _ : V => 𝟙_ C) X X'
  let γ : ∀ e, X' e ⟶ loopColour o (fun _ : V => 𝟙_ C) X e :=
    offLoopInv o (fun _ : V => 𝟙_ C) X X'
  have hmap := discMap_listMap_faceSide (o₁ := o) (o₂ := o) (base₁ := base) (base₂ := base)
    (f₁ := f) (f₂ := f) rfl hsign (X₁ := loopColour o a X)
    (X₂ := loopColour o (fun _ : V => 𝟙_ C) X) hlc (X₁' := X') (X₂' := X') (fun _ => rfl) y
    (offLoopHom o a X X') (offLoopInv o a X X') β γ
    (fun i => by
      have h1 : IsOffLoop o (fun _ : V => 𝟙_ C) X X' (M.edge (faceSide M (base f) i)) :=
        ⟨rfl, rfl, (hoff i).2.2⟩
      simp only [β, offLoopHom, dif_pos (hoff i), dif_pos h1, eqToHom_refl, Category.comp_id,
        eqToHom_trans_assoc])
    (fun i => by
      have h1 : IsOffLoop o (fun _ : V => 𝟙_ C) X X' (M.edge (faceSide M (base f) i)) :=
        ⟨rfl, rfl, (hoff i).2.2⟩
      simp only [γ, offLoopInv, dif_pos (hoff i), dif_pos h1, Category.assoc, eqToHom_trans,
        Category.id_comp, eqToHom_refl])
  have hv := discCornerVertex_faceSide (o₁ := o) (o₂ := o) (base₁ := base) (base₂ := base)
    (f₁ := f) (f₂ := f) rfl hsign (X₁ := X) (X₂ := X) (fun _ => rfl) (a₁ := a)
    (a₂ := fun _ : V => 𝟙_ C) ha y ψ
  simp only [eqToHom_refl, Category.comp_id] at hmap hv
  have hcomp : ∀ (y : Option (Center C)) {W W' W'' : C} (g : W ⟶ W') (g' : W' ⟶ W''),
      discMap y g ≫ discMap y g' = discMap y (g ≫ g') := fun y => by
    cases y with
    | none => intros; rfl
    | some z => intro W W' W'' g g'; exact (whiskerLeft_comp _ _ _).symm
  have hmap_eq : ∀ (y : Option (Center C)) {W W' : C} (h : W = W'),
      discMap y (eqToHom h) = eqToHom (congrArg (discWord y) h) := fun y => by
    rintro W _ rfl
    cases y with
    | none => rfl
    | some z => exact whiskerLeft_id _ _
  refine (congrArg (_ ≫ ·) hmap).trans ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) (hv.trans (discCornerVertex_unitLoop o base X f y ψ))).trans
      ((Category.assoc _ _ _).trans (congrArg (ψ ≫ ·) ((hcomp _ _ _).trans
        (Eq.trans ?_ (hmap_eq y hw)))))))
  refine congrArg (discMap y) ((listMap_comp _ _ _).symm.trans ?_)
  have hlist : ∀ (l : List D) (g : ∀ d, signed (o.1 d) (X (M.edge d)) ⟶
      signed (o.1 d) (X' (M.edge d))), (∀ d ∈ l, ∃ h, g d = eqToHom h) →
      ∀ h : listObj (fun d => signed (o.1 d) (X (M.edge d))) l =
        listObj (fun d => signed (o.1 d) (X' (M.edge d))) l, listMap g l = eqToHom h := by
    intro l g hg
    induction l with
    | nil => intro h; rfl
    | cons x l ih =>
      intro h
      obtain ⟨hx, e⟩ := hg x List.mem_cons_self
      have hl := listObj_congr (P := fun d => signed (o.1 d) (X (M.edge d)))
        (Q := fun d => signed (o.1 d) (X' (M.edge d))) fun d hd =>
          (hg d (List.mem_cons_of_mem _ hd)).1
      rw [listMap_cons, e, ih (fun d hd => hg d (List.mem_cons_of_mem _ hd)) hl]
      exact eqToHom_tensorHom_eqToHom hx hl
  refine hlist _ _ (fun d hd => ⟨congrArg (signed _) (hX d hd), ?_⟩) _
  have h1 : IsOffLoop o (fun _ : V => 𝟙_ C) X X' (M.edge d) := ⟨rfl, rfl, hX d hd⟩
  simp only [β, γ, offLoopHom, offLoopInv, dif_pos h1]
  have hpt : ∀ (b : Bool) {A A' : C} (u : A ≅ (unitDual C ⊗ A) ⊗ 𝟙_ C) (h : A = A')
      (p : ((unitDual C ⊗ A) ⊗ 𝟙_ C) = (unitDual C ⊗ A) ⊗ 𝟙_ C) (q : signed b A = signed b A'),
      signedHom b u ≫ signedMap b (eqToHom p ≫ u.inv ≫ eqToHom h)
        (eqToHom h.symm ≫ u.hom ≫ eqToHom p.symm) = eqToHom q := by
    rintro b A _ u rfl p q
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    cases b
    · exact (comp_rightAdjointMate).symm.trans (by rw [Iso.hom_inv_id, rightAdjointMate_id]; rfl)
    · exact u.hom_inv_id
  exact hpt _ _ _ _ _

end ShortProofs.TuraevViroExtended
