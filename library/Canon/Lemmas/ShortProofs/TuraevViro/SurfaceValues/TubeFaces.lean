/-
The 2-cells of the decomposition with a tube, with loops.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.SurfaceValues.TubeLegs
import Canon.Lemmas.ShortProofs.TuraevViro.SurfaceValues.TubeResolution
import Canon.Lemmas.StringNet.MergeDress

/-!
# The 2-cells of the decomposition with a tube, with loops

The vertex of a 2-cell away from the tube with loops, followed by morphisms on the edges, is the
vertex of that 2-cell in the old decomposition; that of the tube is given by `mergedClose`.

## Main results

* `discCornerVertex_tubeMap_of_ne`: the 2-cells away from the tube.
* `discCornerVertex_tubeVertex`: the tube.
* `discCornerVertex_some`: a disc, as a closed threading.
-/

universe v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory Autonomous StringNet CombinatorialMapB Function

section Generic

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The threading of a strand that crosses the leg of a disc, for equal objects. -/
theorem crossing_eqToHom (y : Center C) {P₁ P W₁ W W₁' W' Q₁ Q : C} (hP : P₁ = P) (hW : W₁ = W)
    (hW' : W' = W₁') (hQ : Q = Q₁) (t₁ : P₁ ⊗ W₁ ⟶ W₁' ⊗ Q₁) (t : P ⊗ W ⟶ W' ⊗ Q)
    (ht : t₁ = eqToHom (by rw [hP, hW]) ≫ t ≫ eqToHom (by rw [hW', hQ])) :
    (α_ P₁ y.1 W₁).inv ≫ (y.2.β P₁).inv ▷ W₁ ≫ (α_ y.1 P₁ W₁).hom ≫ y.1 ◁ t₁ ≫
        (α_ y.1 W₁' Q₁).inv =
      eqToHom (by rw [hP, hW]) ≫ ((α_ P y.1 W).inv ≫ (y.2.β P).inv ▷ W ≫ (α_ y.1 P W).hom ≫
        y.1 ◁ t ≫ (α_ y.1 W' Q).inv) ≫ eqToHom (by rw [hW', hQ]) := by
  subst hP hW hW' hQ ht
  simp

/-- The morphisms on the sides behind the leg of a disc, for equal objects. -/
theorem eqToHom_comp_discMap (y : Option (Center C)) {W₁ W W₁' W' : C} (e₁ : W₁ = W)
    (e' : W' = W₁') (g₁ : W₁ ⟶ W₁') (g : W ⟶ W') (hg : g₁ = eqToHom e₁ ≫ g ≫ eqToHom e')
    {X : C} (x : X ⟶ discWord y W) :
    (x ≫ eqToHom (congrArg (discWord y) e₁.symm)) ≫ discMap y g₁ =
      (x ≫ discMap y g) ≫ eqToHom (congrArg (discWord y) e') := by
  subst e₁ e' hg
  simp

/-- Two morphisms on the sides behind the leg of a disc, one after the other. -/
theorem discMap_comp' : ∀ (y : Option (Center C)) {W W' W'' : C} (g : W ⟶ W') (g' : W' ⟶ W''),
    discMap y g ≫ discMap y g' = discMap y (g ≫ g')
  | none, _, _, _, _, _ => rfl
  | some y, _, _, _, g, g' => (MonoidalCategory.whiskerLeft_comp y.1 g g').symm

omit [MonoidalCategory C] in
/-- A morphism at the image of a point, through morphisms at that point. -/
theorem exists_eq_of_eq_inl {ι κ : Type*} {S₁ T₁ : ι ⊕ κ → C} {S₂ T₂ : ι → C} {x : ι ⊕ κ} {y : ι}
    (hx : x = Sum.inl y) {c₁ : ∀ z, S₁ z ⟶ T₁ z} {c₂ : ∀ d, S₂ d ⟶ T₂ d}
    {e : ∀ d, S₁ (Sum.inl d) = S₂ d} {e' : ∀ d, T₂ d = T₁ (Sum.inl d)}
    (hc : ∀ d, c₁ (Sum.inl d) = eqToHom (e d) ≫ c₂ d ≫ eqToHom (e' d)) :
    ∃ (e : S₁ x = S₂ y) (e' : T₂ y = T₁ x), c₁ x = eqToHom e ≫ c₂ y ≫ eqToHom e' := by
  subst hx
  exact ⟨_, _, hc y⟩

/-- The leaving strand of a threading may be identified with another name. -/
theorem close_eqToHom_comp (y : Center C) {P Q W W' P' P₀ : C} (p : P' = P₀)
    (e : P' ⊗ Q = P₀ ⊗ Q) (cl : 𝟙_ C ⟶ P ⊗ Q) (ev : P₀ ⊗ Q ⟶ 𝟙_ C) (ψ : 𝟙_ C ⟶ y.1 ⊗ W)
    (t : P ⊗ W ⟶ W' ⊗ P') :
    close cl (eqToHom e ≫ ev) ((ρ_ P).inv ≫ P ◁ ψ ≫ (α_ P y.1 W).inv ≫
        (y.2.β P).inv ▷ W ≫ (α_ y.1 P W).hom ≫ y.1 ◁ t ≫ (α_ y.1 W' P').inv) =
      close cl ev ((ρ_ P).inv ≫ P ◁ ψ ≫ (α_ P y.1 W).inv ≫
        (y.2.β P).inv ▷ W ≫ (α_ y.1 P W).hom ≫ y.1 ◁ (t ≫ W' ◁ eqToHom p) ≫
        (α_ y.1 W' P₀).inv) := by
  subst p
  simp

end Generic

section Orbit

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {ι₁ ι₂ : Type t}
  {A₁ P₁ S₁ B₁ : ι₁ → C} {A₂ P₂ S₂ B₂ : ι₂ → C} (s₁ : ι₁ → ι₁) (s₂ : ι₂ → ι₂)
  (κ₁ : ∀ i, 𝟙_ C ⟶ S₁ i ⊗ P₁ (s₁ i)) (κ₂ : ∀ i, 𝟙_ C ⟶ S₂ i ⊗ P₂ (s₂ i))
  (c₁ : ∀ x, (P₁ x ⊗ A₁ x) ⊗ S₁ x ⟶ B₁ x) (c₂ : ∀ x, (P₂ x ⊗ A₂ x) ⊗ S₂ x ⟶ B₂ x)

/-- A dressed vertex of a 2-cell or of a disc, read through morphisms on its legs, only depends
on the objects and the morphisms along the orbit of its sides. -/
theorem discDressWord_comp_discMap_eq_of_orbit {n₁ n : ℕ} (hn : n₁ = n) (i₁ : ι₁) (i₂ : ι₂)
    (hA : ∀ m < n, A₁ (s₁^[m] i₁) = A₂ (s₂^[m] i₂))
    (hP : ∀ m ≤ n, P₁ (s₁^[m] i₁) = P₂ (s₂^[m] i₂))
    (hS : ∀ m < n, S₁ (s₁^[m] i₁) = S₂ (s₂^[m] i₂))
    (hκ : ∀ m < n, ∀ h : S₁ (s₁^[m] i₁) ⊗ P₁ (s₁ (s₁^[m] i₁)) =
        S₂ (s₂^[m] i₂) ⊗ P₂ (s₂ (s₂^[m] i₂)),
      κ₁ (s₁^[m] i₁) ≫ eqToHom h = κ₂ (s₂^[m] i₂))
    (hc : ∀ m < n, ∃ (e : (P₁ (s₁^[m] i₁) ⊗ A₁ (s₁^[m] i₁)) ⊗ S₁ (s₁^[m] i₁) =
          (P₂ (s₂^[m] i₂) ⊗ A₂ (s₂^[m] i₂)) ⊗ S₂ (s₂^[m] i₂))
        (e' : B₂ (s₂^[m] i₂) = B₁ (s₁^[m] i₁)),
        c₁ (s₁^[m] i₁) = eqToHom e ≫ c₂ (s₂^[m] i₂) ≫ eqToHom e')
    {Q₁ Q₂ : C} (hQ : Q₁ = Q₂) (cl₁ : 𝟙_ C ⟶ P₁ i₁ ⊗ Q₁) (cl₂ : 𝟙_ C ⟶ P₂ i₂ ⊗ Q₂)
    (ev₁ : P₁ (s₁^[n₁] i₁) ⊗ Q₁ ⟶ 𝟙_ C) (ev₂ : P₂ (s₂^[n] i₂) ⊗ Q₂ ⟶ 𝟙_ C)
    (hcl : ∀ h, cl₁ ≫ eqToHom h = cl₂) (hev : ∀ h, ev₁ = eqToHom h ≫ ev₂)
    (y : Option (Center C))
    (ψ₁ : 𝟙_ C ⟶ discWord y (listObj A₁ (List.iterate s₁ i₁ n₁)))
    (ψ₂ : 𝟙_ C ⟶ discWord y (listObj A₂ (List.iterate s₂ i₂ n)))
    (hψ : ∀ h, ψ₁ ≫ eqToHom h = ψ₂)
    (e : listObj B₂ (List.iterate s₂ i₂ n) = listObj B₁ (List.iterate s₁ i₁ n₁)) :
    discDressWord s₁ κ₁ n₁ i₁ cl₁ ev₁ y ψ₁ ≫ discMap y (listMap c₁ (List.iterate s₁ i₁ n₁)) =
      (discDressWord s₂ κ₂ n i₂ cl₂ ev₂ y ψ₂ ≫
        discMap y (listMap c₂ (List.iterate s₂ i₂ n))) ≫ eqToHom (congrArg (discWord y) e) := by
  obtain rfl := hn.symm
  cases y with
  | none =>
    exact dressWord_comp_listMap_eq_of_orbit s₁ s₂ κ₁ κ₂ c₁ c₂ n i₁ i₂ hA hP hS hκ hc hQ cl₁ cl₂
      ev₁ ev₂ ψ₁ ψ₂ hcl hev hψ e
  | some y =>
    have hW := listObj_iterate_eq s₁ s₂ n i₁ i₂ hA
    have hW' : listObj (fun j => (P₁ j ⊗ A₁ j) ⊗ S₁ j) (List.iterate s₁ i₁ n) =
        listObj (fun j => (P₂ j ⊗ A₂ j) ⊗ S₂ j) (List.iterate s₂ i₂ n) :=
      listObj_iterate_eq s₁ s₂ n _ _ fun m hm => by rw [hP m hm.le, hA m hm, hS m hm]
    have ht := crossing_eqToHom y (hP 0 (Nat.zero_le n)) hW hW'.symm (hP n le_rfl).symm
      (thread s₁ κ₁ n i₁) (thread s₂ κ₂ n i₂)
      (thread_eq_of_orbit s₁ s₂ κ₁ κ₂ n i₁ i₂ hA hP hS hκ _ _)
    refine (congrArg (· ≫ _) (close_thread_eqToHom (hP 0 (Nat.zero_le n))
      (congrArg (y.1 ⊗ ·) hW) (congrArg (y.1 ⊗ ·) hW') (hP n le_rfl) hQ cl₁ cl₂ ev₁ ev₂ ψ₁ ψ₂
      _ _ (hcl _) (hev _) (hψ _) ht)).trans ?_
    exact eqToHom_comp_discMap (some y) hW' e _ _
      (listMap_iterate_eq_of_orbit c₁ c₂ s₁ s₂ n i₁ i₂ hc _ _) _

end Orbit

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F}
  {base : {b : F → D // ∀ f, M.face (b f) = f}} {f g : F} (o : Orientation M)

/-- A vertex of a 2-cell without a leg, for equal names of its colour. -/
theorem discCornerVertex_of_none (base : F → D) (a : V → C) (X : E → C) (c : F)
    {y : Option (Center C)} (hy : y = none) (ψ : 𝟙_ C ⟶ boundaryWord M o base X c)
    (h₁ : boundaryWord M o base X c = discWord y (boundaryWord M o base X c)) {W : C}
    (h₂ : W = discWord y W) (g : boundaryWord M o base (loopColour o a X) c ⟶ W) :
    discCornerVertex o base a X c y (ψ ≫ eqToHom h₁) ≫ discMap y g =
      (cornerVertex o base a (fun d => η_ (a (M.vert ((M.rot⁻¹ * M.flip) d))) _) X c ψ ≫ g) ≫
        eqToHom h₂ := by
  subst hy
  exact (congrArg (fun x => cornerVertex o base a _ X c x ≫ g) (Category.comp_id ψ)).trans
    (Category.comp_id _).symm

variable (base) in
/-- The vertex of a disc with the loop around it, as a closed threading. -/
theorem discCornerVertex_some (a : V → C) (X : E → C) (c : F) (z : Center C)
    (ψ : 𝟙_ C ⟶ z.1 ⊗ boundaryWord M o base.1 X c) :
    discCornerVertex o base.1 a X c (some z) ψ =
      close (pivotalCoevaluation (a (M.vert (base.1 c))))
          (ε_ (a (M.vert (base.1 c))) ((a (M.vert (base.1 c)))ᘁ : C))
          ((ρ_ ((a (M.vert (base.1 c)))ᘁ : C)).inv ≫ ((a (M.vert (base.1 c)))ᘁ : C) ◁ ψ ≫
            (α_ ((a (M.vert (base.1 c)))ᘁ : C) z.1 (boundaryWord M o base.1 X c)).inv ≫
            (z.2.β ((a (M.vert (base.1 c)))ᘁ : C)).inv ▷ boundaryWord M o base.1 X c ≫
            (α_ z.1 ((a (M.vert (base.1 c)))ᘁ : C) (boundaryWord M o base.1 X c)).hom ≫
            z.1 ◁ discThread base o a X c ≫ (α_ z.1 _ ((a (M.vert (base.1 c)))ᘁ : C)).inv) ≫
        z.1 ◁ listMap (loopConv o a X) (walk M (base.1 c)) :=
  congrArg (· ≫ z.1 ◁ listMap (loopConv o a X) (walk M (base.1 c)))
    (close_eqToHom_comp z _ _ _ _ ψ _)

variable (h : f ≠ g) (Y : F → Option (Center C)) (a : V → C) {X L : E ⊕ PUnit.{t + 1} → C}
  (β : ∀ e, loopColour (tubeOrientation base o h) a X e ⟶ L e)
  (γ : ∀ e, L e ⟶ loopColour (tubeOrientation base o h) a X e)
  (b : ∀ e, loopColour o a (fun e => X (Sum.inl e)) e ⟶ L (Sum.inl e))
  (b' : ∀ e, L (Sum.inl e) ⟶ loopColour o a (fun e => X (Sum.inl e)) e)
  (hβ : ∀ e, β (Sum.inl e) = eqToHom (loopColour_tubeMap_inl o h a X e) ≫ b e)
  (hγ : ∀ e, γ (Sum.inl e) = b' e ≫ eqToHom (loopColour_tubeMap_inl o h a X e).symm)

include hβ hγ in
/-- **A 2-cell away from the tube.** -/
theorem discCornerVertex_tubeMap_of_ne [Preadditive C] (c : {c : F // c ≠ g}) (hc : c.1 ≠ f)
    (ψ : 𝟙_ C ⟶ discWord (Y c.1) (boundaryWord M o base.1 (fun e => X (Sum.inl e)) c.1)) :
    discCornerVertex (tubeOrientation base o h) (tubeBase M base h).1 a X c (tubeColours f g Y c)
          (ψ ≫ oldWord o h Y X c) ≫
        discMap (tubeColours f g Y c)
          (listMap (fun z => signedMap ((tubeOrientation base o h).1 z)
              (β ((tubeMap M base h).edge z)) (γ ((tubeMap M base h).edge z)))
            (walk (tubeMap M base h) ((tubeBase M base h).1 c))) =
      (discCornerVertex o base.1 a (fun e => X (Sum.inl e)) c.1 (Y c.1) ψ ≫
          discMap (Y c.1)
            (listMap (fun d => signedMap (o.1 d) (b (M.edge d)) (b' (M.edge d)))
              (walk M (base.1 c.1)))) ≫
        oldWord o h Y L c := by
  classical
  have hc' : M.face (base.1 c.1) = c.1 := base.2 c.1
  have hit : ∀ m, (⇑((tubeMap M base h).rot⁻¹ * (tubeMap M base h).flip))^[m]
      (Sum.inl (base.1 c.1)) = Sum.inl ((⇑(M.rot⁻¹ * M.flip))^[m] (base.1 c.1)) :=
    iterate_tubeStep_of_ne M base h (by rwa [hc']) (by rw [hc']; exact c.2)
  suffices key : ∀ (y : Option (Center C)) (_ : y = Y c.1)
      (e₁ : discWord (Y c.1) (boundaryWord M o base.1 (fun e => X (Sum.inl e)) c.1) =
        discWord y (boundaryWord (tubeMap M base h) (tubeOrientation base o h)
          (tubeBase M base h).1 X c))
      (e₂ : discWord (Y c.1) (boundaryWord M o base.1 (fun e => L (Sum.inl e)) c.1) =
        discWord y (boundaryWord (tubeMap M base h) (tubeOrientation base o h)
          (tubeBase M base h).1 L c)),
      discCornerVertex (tubeOrientation base o h) (tubeBase M base h).1 a X c y
            (ψ ≫ eqToHom e₁) ≫
          discMap y (listMap (fun z => signedMap ((tubeOrientation base o h).1 z)
              (β ((tubeMap M base h).edge z)) (γ ((tubeMap M base h).edge z)))
            (walk (tubeMap M base h) ((tubeBase M base h).1 c))) =
        (discCornerVertex o base.1 a (fun e => X (Sum.inl e)) c.1 (Y c.1) ψ ≫
          discMap (Y c.1)
            (listMap (fun d => signedMap (o.1 d) (b (M.edge d)) (b' (M.edge d)))
              (walk M (base.1 c.1)))) ≫ eqToHom e₂ by
    simp only [oldWord, dif_neg hc]
    exact key _ (if_neg hc) _ _
  rintro y rfl e₁ e₂
  have hv : ∀ m, (tubeMap M base h).vert
      (((tubeMap M base h).rot⁻¹ * (tubeMap M base h).flip)
        ((⇑((tubeMap M base h).rot⁻¹ * (tubeMap M base h).flip))^[m] (Sum.inl (base.1 c.1)))) =
      M.vert ((M.rot⁻¹ * M.flip) ((⇑(M.rot⁻¹ * M.flip))^[m] (base.1 c.1))) := fun m => by
    rw [hit m, vert_step_inl h]
  have hn := minimalPeriod_tubeMap_of_ne M base h hc c.2
  simp only [discCornerVertex, Category.assoc, discMap_comp', ← listMap_comp]
  refine (discDressWord_comp_discMap_eq_of_orbit
    (A₂ := leg M o (fun e => X (Sum.inl e))) (P₂ := fun d => ((a (M.vert d))ᘁ : C))
    (S₂ := fun d => a (M.vert ((M.rot⁻¹ * M.flip) d)))
    (B₁ := leg (tubeMap M base h) (tubeOrientation base o h) L)
    (B₂ := leg M o (fun e => L (Sum.inl e)))
    _ (⇑(M.rot⁻¹ * M.flip)) _ (fun d => η_ (a (M.vert ((M.rot⁻¹ * M.flip) d))) _) _
    (fun d => loopConv o a (fun e => X (Sum.inl e)) d ≫
      signedMap (o.1 d) (b (M.edge d)) (b' (M.edge d)))
    hn _ (base.1 c.1) (fun m _ => congrArg _ (hit m))
    (fun m _ => congrArg (fun z => ((a ((tubeMap M base h).vert z))ᘁ : C)) (hit m))
    (fun m _ => congrArg a (hv m))
    (fun m _ e => coevaluation_comp_eqToHom_vert a (hv m) e) ?_ rfl _
    (pivotalCoevaluation (a (M.vert (base.1 c.1)))) _
    (eqToHom (congrArg (fun x => ((a (M.vert x))ᘁ : C) ⊗ a (M.vert (base.1 c.1)))
        (Function.iterate_minimalPeriod (f := ⇑(M.rot⁻¹ * M.flip)) (x := base.1 c.1))) ≫
      ε_ (a (M.vert (base.1 c.1))) ((a (M.vert (base.1 c.1)))ᘁ : C))
    (fun _ => Category.comp_id _) (fun h' => (eqToHom_trans_assoc h' _ _).symm) _ _ ψ
    (fun _ => ((Category.assoc _ _ _).trans
      (congrArg (ψ ≫ ·) ((eqToHom_trans _ _).trans (eqToHom_refl _ _)))).trans (Category.comp_id ψ))
    ((listObj_eq_of_map (ι := Sum.inl) (leg_tubeMap_inl o h L) rfl).trans
      (congrArg (listObj _) (walk_tubeMap_of_ne M base h hc c.2).symm))).trans ?_
  · intro m _
    exact exists_eq_of_eq_inl
      (c₁ := fun z => loopConv (tubeOrientation base o h) a X z ≫
        signedMap ((tubeOrientation base o h).1 z)
          (β ((tubeMap M base h).edge z)) (γ ((tubeMap M base h).edge z)))
      (c₂ := fun d => loopConv o a (fun e => X (Sum.inl e)) d ≫
        signedMap (o.1 d) (b (M.edge d)) (b' (M.edge d)))
      (e := fun d => by rw [vert_step_inl h d]; rfl) (e' := fun d => rfl) (hit m)
      fun d => (loopConv_comp_signedMap_inl o h a β γ b b' hβ hγ d).trans
        (congrArg (eqToHom _ ≫ ·) (Category.comp_id _).symm)
  · simp only [Category.assoc]
    rfl

include hβ hγ in
/-- **The tube.** -/
theorem discCornerVertex_tubeVertex {z₁ z₂ : Center C} (hf : Y f = some z₁) (hg : Y g = some z₂)
    (π : z₂ ⊗ z₁ ⟶ 𝟙_ (Center C))
    (θ : (((a (M.vert (base.1 f)))ᘁ : C) ⊗ X (Sum.inr PUnit.unit)) ⊗ a (M.vert (base.1 g)) ⟶
      L (Sum.inr PUnit.unit))
    (γ₀ : L (Sum.inr PUnit.unit) ⟶
      (((a (M.vert (base.1 f)))ᘁ : C) ⊗ X (Sum.inr PUnit.unit)) ⊗ a (M.vert (base.1 g)))
    (hθ : β (Sum.inr PUnit.unit) = eqToHom (loopColour_tubeMap_inr o h a X) ≫ θ)
    (hγ₀ : γ (Sum.inr PUnit.unit) = γ₀ ≫ eqToHom (loopColour_tubeMap_inr o h a X).symm)
    (u : 𝟙_ C ⟶ discWord (Y f) (boundaryWord M o base.1 (fun e => X (Sum.inl e)) f))
    (v : 𝟙_ C ⟶ discWord (Y g) (boundaryWord M o base.1 (fun e => X (Sum.inl e)) g)) :
    discCornerVertex (tubeOrientation base o h) (tubeBase M base h).1 a X ⟨f, h⟩
          (tubeColours f g Y ⟨f, h⟩) (tubeVertex o h Y X hf hg π u v) ≫
        discMap (tubeColours f g Y ⟨f, h⟩)
          (listMap (fun z => signedMap ((tubeOrientation base o h).1 z)
              (β ((tubeMap M base h).edge z)) (γ ((tubeMap M base h).edge z)))
            (walk (tubeMap M base h) (Sum.inl (base.1 f)))) =
      ((mergedClose (pivotalCoevaluation (a (M.vert (base.1 f))))
            (discThread base o a (fun e => X (Sum.inl e)) f)
            (discThread base o a (fun e => X (Sum.inl e)) g) θ
            (negConv (a (M.vert (base.1 g))) (X (Sum.inr PUnit.unit)) (a (M.vert (base.1 f))) ≫
              (γ₀ᘁ : ((((a (M.vert (base.1 f)))ᘁ : C) ⊗ X (Sum.inr PUnit.unit)) ⊗
                a (M.vert (base.1 g)))ᘁ ⟶ ((L (Sum.inr PUnit.unit))ᘁ : C)))
            (circleVertex z₂
              (contractLeg (A := z₁.1) (B := z₂.1) π.f
                (u ≫ eqToHom (congrArg (discWord · _) hf)))
              (v ≫ eqToHom (congrArg (discWord · _) hg)) (X (Sum.inr PUnit.unit))) ≫
          (listMap (fun d => loopConv o a (fun e => X (Sum.inl e)) d ≫
              signedMap (o.1 d) (b (M.edge d)) (b' (M.edge d))) (walk M (base.1 f)) ⊗ₘ
            (L (Sum.inr PUnit.unit) ◁
              (listMap (fun d => loopConv o a (fun e => X (Sum.inl e)) d ≫
                signedMap (o.1 d) (b (M.edge d)) (b' (M.edge d))) (walk M (base.1 g)) ▷
                  ((L (Sum.inr PUnit.unit))ᘁ : C))))) ≫
        (tubeWordIso o h L).hom) ≫ eqToHom (discWord_tubeColours h Y _).symm := by
  rw [tubeVertex, ← Category.assoc]
  refine (discCornerVertex_of_none (tubeOrientation base o h) (tubeBase M base h).1 a X ⟨f, h⟩
    (if_pos rfl) (circleVertex z₂
      (contractLeg (A := z₁.1) (B := z₂.1) π.f (u ≫ eqToHom (congrArg (discWord · _) hf)))
      (v ≫ eqToHom (congrArg (discWord · _) hg)) (X (Sum.inr PUnit.unit)) ≫
      (tubeWordIso o h X).hom) (discWord_tubeColours h Y _).symm
      (discWord_tubeColours h Y _).symm _).trans ?_
  refine congrArg (· ≫ eqToHom _) ?_
  refine ((Category.assoc _ _ _).trans
    (congrArg (_ ≫ ·) (listMap_comp _ _ _).symm)).trans ?_
  exact cornerDress_tubeMap o h a X (B := leg (tubeMap M base h) (tubeOrientation base o h) L)
    (fun z => loopConv (tubeOrientation base o h) a X z ≫
      signedMap ((tubeOrientation base o h).1 z) (β ((tubeMap M base h).edge z))
        (γ ((tubeMap M base h).edge z)))
    (fun d => loopConv o a (fun e => X (Sum.inl e)) d ≫
      signedMap (o.1 d) (b (M.edge d)) (b' (M.edge d))) θ
    (negConv (a (M.vert (base.1 g))) (X (Sum.inr PUnit.unit)) (a (M.vert (base.1 f))) ≫
      (γ₀ᘁ : ((((a (M.vert (base.1 f)))ᘁ : C) ⊗ X (Sum.inr PUnit.unit)) ⊗
        a (M.vert (base.1 g)))ᘁ ⟶ ((L (Sum.inr PUnit.unit))ᘁ : C)))
    (loopConv_comp_signedMap_inl o h a β γ b b' hβ hγ)
    (loopConv_comp_signedMap_false o h a β γ θ hθ)
    (loopConv_comp_signedMap_true o h a β γ γ₀ hγ₀) _

end ShortProofs.TuraevViroExtended
