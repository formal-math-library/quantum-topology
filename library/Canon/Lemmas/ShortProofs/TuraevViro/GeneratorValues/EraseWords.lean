/-
Bundled legs at matching sides of two erasures of vertices, and block maps of concatenations.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.VertexRelabel

/-!
# The words of two erasures of vertices

Two erasures of vertices of valency two bundle the legs at two sides alike when the sides are
merged alike and carry the same signs and colours.  The product of the morphisms at the blocks of
a concatenation is the product of the two products.

## Main results

* `eraseVertexColour_edge_congr`, `legIso_congr`: the colours and the legs at two sides.
* `blockMap_append`, `blockMap_cons_single`: block maps of a concatenation.
* `legIso_single`, `blockMap_cons_legIso`, `exists_blockMap_legIso_eq_eqToHom`: sides away from
  the erased vertex.
-/

universe w v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory Autonomous TensorCat StringNet

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The product over the blocks of a concatenation. -/
theorem blockMap_append {L L' : Type t} {A : L → C} {B : L' → C} (s : L' → List L)
    (g : ∀ x, listObj A (s x) ⟶ B x) :
    ∀ l₁ l₂ : List L',
      (castIso A (List.flatMap_append (f := s) (xs := l₁) (ys := l₂))).hom ≫
          (appIso A (l₁.flatMap s) (l₂.flatMap s)).hom ≫
            (Autonomous.blockMap s g l₁ ⊗ₘ Autonomous.blockMap s g l₂) =
        Autonomous.blockMap s g (l₁ ++ l₂) ≫ (appIso B l₁ l₂).hom
  | [], l₂ => by
    change (castIso A _).hom ≫ (λ_ _).inv ≫ (𝟙 (𝟙_ C) ⊗ₘ Autonomous.blockMap s g l₂) =
      Autonomous.blockMap s g l₂ ≫ (λ_ _).inv
    rw [castIso_refl, id_tensorHom, leftUnitor_inv_naturality]
    exact Category.id_comp _
  | x :: l₁, l₂ => by
    have hc : ∀ {U V : List L} (q : U = V) (h : s x ++ U = s x ++ V),
        (castIso A h).hom ≫ (appIso A (s x) V).hom =
          (appIso A (s x) U).hom ≫ listObj A (s x) ◁ (castIso A q).hom := by
      rintro _ _ rfl h
      simp
    have ha := appIso_assoc A (s x) (l₁.flatMap s) (l₂.flatMap s)
    have hq := List.flatMap_append (f := s) (xs := l₁) (ys := l₂)
    rw [← cancel_mono (α_ (B x) (listObj B l₁) (listObj B l₂)).hom]
    change (((castIso A _).hom ≫ (appIso A (s x ++ l₁.flatMap s) (l₂.flatMap s)).hom ≫
        (((appIso A (s x) (l₁.flatMap s)).hom ≫ (g x ⊗ₘ Autonomous.blockMap s g l₁)) ⊗ₘ
          Autonomous.blockMap s g l₂)) ≫ _) =
      ((((appIso A (s x) ((l₁ ++ l₂).flatMap s)).hom ≫
        (g x ⊗ₘ Autonomous.blockMap s g (l₁ ++ l₂))) ≫
          B x ◁ (appIso B l₁ l₂).hom ≫ (α_ _ _ _).inv) ≫ _)
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [tensorHom_comp_whiskerLeft, ← blockMap_append s g l₁ l₂, ← whiskerLeft_comp_tensorHom,
      ← reassoc_of% hc hq (congrArg (s x ++ ·) hq), ← whiskerLeft_comp_tensorHom]
    have hs : (castIso A (List.flatMap_append (f := s) (xs := x :: l₁) (ys := l₂))).hom =
        (castIso A (congrArg (s x ++ ·) hq)).hom ≫
          (castIso A (List.append_assoc (s x) (l₁.flatMap s) (l₂.flatMap s)).symm).hom :=
      (castIso_hom_trans A _ _).symm
    rw [hs, Category.assoc]
    refine congrArg (_ ≫ ·) ?_
    rw [← whiskerRight_comp_tensorHom, Category.assoc, associator_naturality, reassoc_of% ha,
      castIso_hom_trans_assoc, castIso_refl]
    exact Category.id_comp _

/-- The first factor of a product over blocks, when the first block is one strand. -/
theorem blockMap_cons_single {L L' : Type t} {A : L → C} {B : L' → C} (s : L' → List L)
    (g : ∀ x, listObj A (s x) ⟶ B x) (x : L') (l : List L') {y : L} (hs : s x = [y]) :
    Autonomous.blockMap s g (x :: l) =
      (castIso A (show (x :: l).flatMap s = y :: l.flatMap s by
        rw [List.flatMap_cons, hs]; rfl)).hom ≫
        (((ρ_ (A y)).inv ≫ (castIso A hs.symm).hom ≫ g x) ⊗ₘ Autonomous.blockMap s g l) := by
  rw [blockMap_cons]
  have key : ∀ (S : List L) (hS : S = [y]) (γ : listObj A S ⟶ B x)
      (h : S ++ l.flatMap s = y :: l.flatMap s),
      (appIso A S (l.flatMap s)).hom ≫ (γ ⊗ₘ Autonomous.blockMap s g l) =
        (castIso A h).hom ≫
          (((ρ_ (A y)).inv ≫ (castIso A hS.symm).hom ≫ γ) ⊗ₘ Autonomous.blockMap s g l) := by
    intro S hS γ h
    subst hS
    rw [castIso_refl, castIso_refl, appIso_cons_hom]
    simp only [Iso.refl_hom, Category.id_comp, tensorHom_def, appIso]
    dsimp only [listObj, Iso.symm_hom, List.nil_append, List.cons_append]
    monoidal
  exact key _ hs (g x) _

variable [RightRigidCategory C]
  {D V E F D' V' E' F' P Q G H P' Q' G' H' : Type t} [Finite D] [Finite D'] [Finite P] [Finite P']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'}
  {N : CombinatorialMapB P Q G H} {N' : CombinatorialMapB P' Q' G' H'}
  {ι : D' → D} {d : D} {κ : P' → P} {v : P}
  {o : Orientation M} {o' : Orientation M'} {u : Orientation N} {u' : Orientation N'}
  {X : E → C} {Z : G → C} {x : D'} {y : P'}

omit [RightRigidCategory C] in
/-- The colours of the edges at two sides that are merged alike, with the same signs. -/
theorem eraseVertexColour_edge_congr (h : M.IsVertexErasure M' ι d)
    (h' : N.IsVertexErasure N' κ v) (hm : isMerged M ι d x = isMerged N κ v y)
    (hs : o'.1 x = u'.1 y) (e₁ : X (M.edge (ι x)) = Z (N.edge (κ y)))
    (e₂ : isMerged M ι d x = true → X (M.edge ((M.rot⁻¹ * M.flip) (ι x))) =
      Z (N.edge ((N.rot⁻¹ * N.flip) (κ y)))) :
    eraseVertexColour M ι d o' X (M'.edge x) = eraseVertexColour N κ v u' Z (N'.edge y) := by
  cases hx : isMerged M ι d x with
  | false =>
    rw [eraseVertexColour_edge_of_isMerged_eq_false h X hx,
      eraseVertexColour_edge_of_isMerged_eq_false h' Z (hm.symm.trans hx), e₁]
  | true =>
    cases hb : o'.1 x with
    | true =>
      rw [eraseVertexColour_edge_of_pos X hx hb,
        eraseVertexColour_edge_of_pos Z (hm.symm.trans hx) (hs.symm.trans hb), e₁, e₂ hx]
    | false =>
      rw [eraseVertexColour_edge_of_neg h X hx hb,
        eraseVertexColour_edge_of_neg h' Z (hm.symm.trans hx) (hs.symm.trans hb), e₁, e₂ hx]

/-- The legs at two sides that are merged alike, with the same signs and colours, are bundled
alike. -/
theorem legIso_congr (h : M.IsVertexErasure M' ι d) (h' : N.IsVertexErasure N' κ v)
    (hι : ∀ x, o'.1 x = o.1 (ι x)) (hκ : ∀ y, u'.1 y = u.1 (κ y))
    (hm : isMerged M ι d x = isMerged N κ v y) (hs : o'.1 x = u'.1 y)
    (e₁ : X (M.edge (ι x)) = Z (N.edge (κ y)))
    (e₂ : isMerged M ι d x = true → X (M.edge ((M.rot⁻¹ * M.flip) (ι x))) =
      Z (N.edge ((N.rot⁻¹ * N.flip) (κ y))))
    (a : listObj (leg M o X) (sides M (isMerged M ι d x) (ι x)) =
      listObj (leg N u Z) (sides N (isMerged N κ v y) (κ y)))
    (b : leg M' o' (eraseVertexColour M ι d o' X) x =
      leg N' u' (eraseVertexColour N κ v u' Z) y) :
    (legIso h hι X x).hom ≫ eqToHom b = eqToHom a ≫ (legIso h' hκ Z y).hom := by
  have key : ∀ (m n : Bool) (hmx : isMerged M ι d x = m) (hn : o'.1 x = n)
      (hmy : isMerged N κ v y = m) (hn' : u'.1 y = n)
      (a : listObj (leg M o X) (sides M m (ι x)) = listObj (leg N u Z) (sides N m (κ y)))
      (b : signed n (eraseVertexColour M ι d o' X (M'.edge x)) =
        signed n (eraseVertexColour N κ v u' Z (N'.edge y))),
      (legIsoAux h hι X x m n hmx hn).hom ≫ eqToHom b =
        eqToHom a ≫ (legIsoAux h' hκ Z y m n hmy hn').hom := by
    intro m n hmx hn hmy hn'
    have h₁ : leg M o X (ι x) = leg N u Z (κ y) := by
      rw [leg, leg, ← hι, ← hκ, hs, e₁]
    cases m with
    | false =>
      intro a b
      have k : ∀ (A A' : C) (hA : A = A') (W W' : C) (c : A = W) (c' : A' = W') (b : W = W')
          (a : A ⊗ 𝟙_ C = A' ⊗ 𝟙_ C),
          ((ρ_ A).hom ≫ eqToHom c) ≫ eqToHom b = eqToHom a ≫ (ρ_ A').hom ≫ eqToHom c' := by
        rintro A _ rfl W W' c c' b a
        subst c b
        simp
      have c : leg M o X (ι x) = signed n (eraseVertexColour M ι d o' X (M'.edge x)) := by
        rw [eraseVertexColour_edge_of_isMerged_eq_false h X hmx, ← hn, hι]
      exact k _ _ h₁ _ _ c (h₁.symm.trans (c.trans b)) b a
    | true =>
      have e₂' := e₂ hmx
      have h₂ : leg M o X ((M.rot⁻¹ * M.flip) (ι x)) =
          leg N u Z ((N.rot⁻¹ * N.flip) (κ y)) := by
        rw [leg, leg, apply_faceStep_of_isMerged h hι hmx, apply_faceStep_of_isMerged h' hκ hmy,
          hs, e₂']
      cases n with
      | true =>
        intro a b
        have k : ∀ (A A' : C) (hA : A = A') (B B' : C) (hB : B = B') (W W' : C) (c : A ⊗ B = W)
            (c' : A' ⊗ B' = W') (b : W = W') (a : A ⊗ (B ⊗ 𝟙_ C) = A' ⊗ (B' ⊗ 𝟙_ C)),
            (A ◁ (ρ_ B).hom ≫ eqToHom c) ≫ eqToHom b =
              eqToHom a ≫ A' ◁ (ρ_ B').hom ≫ eqToHom c' := by
          rintro A _ rfl B _ rfl W W' c c' b a
          subst c b
          simp
        have c : leg M o X (ι x) ⊗ leg M o X ((M.rot⁻¹ * M.flip) (ι x)) =
            signed true (eraseVertexColour M ι d o' X (M'.edge x)) := by
          rw [eraseVertexColour_edge_of_pos X hmx hn, leg, leg,
            apply_faceStep_of_isMerged h hι hmx, ← hι, hn]
          rfl
        exact k _ _ h₁ _ _ h₂ _ _ c ((congrArg₂ (fun A B : C => A ⊗ B) h₁ h₂).symm.trans
          (c.trans b)) b a
      | false =>
        intro a b
        have k : ∀ (A A' : C) (hA : A = A') (B B' : C) (hB : B = B') (U U' : C) (hU : U = U')
            (S S' : C) (hS : S = S') (W W' : C)
            (c : A ⊗ B = (Sᘁ : C) ⊗ (Uᘁ : C)) (c' : A' ⊗ B' = (S'ᘁ : C) ⊗ (U'ᘁ : C))
            (f : ((U ⊗ S)ᘁ : C) = W) (f' : ((U' ⊗ S')ᘁ : C) = W') (b : W = W')
            (a : A ⊗ (B ⊗ 𝟙_ C) = A' ⊗ (B' ⊗ 𝟙_ C)),
            (A ◁ (ρ_ B).hom ≫ eqToHom c ≫ (rightDualTensorIso U S).inv ≫ eqToHom f) ≫
                eqToHom b =
              eqToHom a ≫ A' ◁ (ρ_ B').hom ≫ eqToHom c' ≫ (rightDualTensorIso U' S').inv ≫
                eqToHom f' := by
          rintro A _ rfl B _ rfl U _ rfl S _ rfl W W' c c' f f' b a
          subst f b
          simp
        exact k _ _ h₁ _ _ h₂ _ _ e₂' _ _ e₁ _ _
          (by rw [leg, leg, apply_faceStep_of_isMerged h hι hmx, ← hι, hn]; rfl)
          (by rw [leg, leg, apply_faceStep_of_isMerged h' hκ hmy, ← hκ, hn']; rfl)
          (by rw [eraseVertexColour_edge_of_neg h X hmx hn]; rfl)
          (by rw [eraseVertexColour_edge_of_neg h' Z hmy hn']; rfl) b a
  have cast : ∀ (m n : Bool) (hmy : isMerged N κ v y = m) (hn : u'.1 y = n)
      (a₁ : _ = listObj (leg N u Z) (sides N m (κ y))) (b₁ : signed n _ = _),
      eqToHom a₁ ≫ (legIsoAux h' hκ Z y m n hmy hn).hom ≫ eqToHom b₁ =
        (legIso h' hκ Z y).hom := by
    rintro _ _ rfl rfl a₁ b₁
    simp [legIso]
  refine Eq.trans ?_ (congrArg (eqToHom a ≫ ·) (cast _ _ hm.symm hs.symm
    (by rw [hm]) (by rw [hs])))
  have := key _ _ rfl rfl hm.symm hs.symm (a.trans (by rw [hm]))
    (congrArg _ (eraseVertexColour_edge_congr h h' hm hs e₁ e₂))
  rw [← Category.assoc (eqToHom a), eqToHom_trans, ← reassoc_of% this]
  simp [legIso]

/-- The leg of a side away from the erased vertex is the leg of the side of the old map. -/
theorem legIso_single (h : M.IsVertexErasure M' ι d) (hι : ∀ x, o'.1 x = o.1 (ι x))
    (hx : isMerged M ι d x = false) :
    ∃ (hs : sides M (isMerged M ι d x) (ι x) = [ι x])
      (e : leg M o X (ι x) = leg M' o' (eraseVertexColour M ι d o' X) x),
      (ρ_ _).inv ≫ (castIso (leg M o X) hs.symm).hom ≫ (legIso h hι X x).hom = eqToHom e := by
  have key : ∀ (a b : Bool) (ha : isMerged M ι d x = a) (hb : o'.1 x = b), a = false →
      ∃ (hs : sides M a (ι x) = [ι x])
        (e : leg M o X (ι x) = signed b (eraseVertexColour M ι d o' X (M'.edge x))),
        (ρ_ _).inv ≫ (castIso (leg M o X) hs.symm).hom ≫ (legIsoAux h hι X x a b ha hb).hom =
          eqToHom e := by
    rintro a b ha hb rfl
    have e : leg M o X (ι x) = signed b (eraseVertexColour M ι d o' X (M'.edge x)) := by
      rw [eraseVertexColour_edge_of_isMerged_eq_false h X ha, ← hb, hι]
    refine ⟨rfl, e, ?_⟩
    change (ρ_ _).inv ≫ 𝟙 _ ≫ (ρ_ _).hom ≫ eqToHom e = _
    rw [Category.id_comp, Iso.inv_hom_id_assoc]
  exact key _ _ rfl rfl hx

/-- Bundling at a word that starts with a side away from the vertex. -/
theorem blockMap_cons_legIso (h : M.IsVertexErasure M' ι d) (hι : ∀ x, o'.1 x = o.1 (ι x))
    (X : E → C) (x : D') (hx : isMerged M ι d x = false) (l : List D') :
    ∃ (hl : (x :: l).flatMap (fun y => sides M (isMerged M ι d y) (ι y)) =
          ι x :: l.flatMap fun y => sides M (isMerged M ι d y) (ι y))
      (e : leg M o X (ι x) = leg M' o' (eraseVertexColour M ι d o' X) x),
      Autonomous.blockMap _ (fun y => (legIso h hι X y).hom) (x :: l) =
        (castIso (leg M o X) hl).hom ≫
          (eqToHom e ⊗ₘ Autonomous.blockMap _ (fun y => (legIso h hι X y).hom) l) := by
  obtain ⟨hs, e, he⟩ := legIso_single (o := o) (X := X) h hι hx
  exact ⟨_, e, (blockMap_cons_single _ (fun y => (legIso h hι X y).hom) x l hs).trans
    (congrArg (fun m => _ ≫ (m ⊗ₘ _)) he)⟩

/-- Bundling along sides away from the vertex is an equality. -/
theorem exists_blockMap_legIso_eq_eqToHom (h : M.IsVertexErasure M' ι d)
    (hι : ∀ x, o'.1 x = o.1 (ι x)) (X : E → C) :
    ∀ (l : List D'), (∀ x ∈ l, isMerged M ι d x = false) →
      ∃ e, Autonomous.blockMap _ (fun y => (legIso h hι X y).hom) l = eqToHom e
  | [], _ => ⟨rfl, (eqToHom_refl _ _).symm⟩
  | x :: l, hl => by
    obtain ⟨e, he⟩ := exists_blockMap_legIso_eq_eqToHom h hι X l
      fun y hy => hl y (List.mem_cons_of_mem x hy)
    obtain ⟨hw, ex, hx⟩ := blockMap_cons_legIso (o := o) h hι X x (hl x List.mem_cons_self) l
    refine ⟨(congrArg (listObj (leg M o X)) hw).trans (congrArg₂ (fun P Q : C => P ⊗ Q) ex e), ?_⟩
    rw [hx, he, ← eqToHom_tensorObj ex e]
    simp [castIso]

end ShortProofs.TuraevViroExtended
