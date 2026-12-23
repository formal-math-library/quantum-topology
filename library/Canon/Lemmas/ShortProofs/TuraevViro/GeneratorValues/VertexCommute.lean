/-
The erasures of two vertices of valency two with no common edge commute.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.EraseWords

/-!
# Erasing two vertices in either order

When two vertices of valency two have no edge in common, bundling the strands at one and then at
the other gives the same string net in either order.

## Main results

* `eraseVertexColour_swap`: the colours.
* `extendedEraseVertexNet_extendedEraseVertexNet`: the square commutes on string nets.
-/

universe w v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory Autonomous TensorCat StringNet

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {D V E F D₁ V₁ E₁ F₁ D₂ V₂ E₂ F₂ P Q G H : Type t}
  [Finite D] [Finite D₁] [Finite D₂] [Finite P]
  {M : CombinatorialMapB D V E F} {M₁ : CombinatorialMapB D₁ V₁ E₁ F₁}
  {M₂ : CombinatorialMapB D₂ V₂ E₂ F₂} {N : CombinatorialMapB P Q G H}
  {ι₁ : D₁ → D} {d₁ : D} {ι₁₂ : P → D₁} {d₁₂ : D₁}
  {ι₂ : D₂ → D} {d₂ : D} {ι₂₁ : P → D₂} {d₂₁ : D₂}
  {o : Orientation M} {o₁ : Orientation M₁} {o₂ : Orientation M₂} {u : Orientation N}
  (h₁ : M.IsVertexErasure M₁ ι₁ d₁) (h₁₂ : M₁.IsVertexErasure N ι₁₂ d₁₂)
  (h₂ : M.IsVertexErasure M₂ ι₂ d₂) (h₂₁ : M₂.IsVertexErasure N ι₂₁ d₂₁)
  (ho₁ : ∀ x, o₁.1 x = o.1 (ι₁ x)) (ho₁₂ : ∀ x, u.1 x = o₁.1 (ι₁₂ x))
  (ho₂ : ∀ x, o₂.1 x = o.1 (ι₂ x)) (ho₂₁ : ∀ x, u.1 x = o₂.1 (ι₂₁ x))
  (hsq : ∀ x, ι₁ (ι₁₂ x) = ι₂ (ι₂₁ x)) (hd₁ : ι₂ d₂₁ = d₁) (hd₂ : ι₁ d₁₂ = d₂)
  (hm : isMerged M ι₁ d₁ d₁₂ = false) (hm' : isMerged M ι₁ d₁ (M₁.rot d₁₂) = false)

include h₁ hd₂ hm hm' hsq in
omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] [Finite D₂] [Finite P] in
/-- The sides merged at the second vertex are those merged there when it is erased first. -/
theorem isMerged_swap (x : P) : isMerged M₁ ι₁₂ d₁₂ x = isMerged M ι₂ d₂ (ι₂₁ x) := by
  have hf : ∀ y, isMerged M ι₁ d₁ y = false → ι₁ (M₁.flip y) = M.flip (ι₁ y) := fun y hy =>
    h₁.flip_apply y (fun e => by rw [(isMerged_eq_true_iff y).2 (Or.inl e)] at hy; cases hy)
      fun e => by rw [(isMerged_eq_true_iff y).2 (Or.inr e)] at hy; cases hy
  rw [Bool.eq_iff_iff, isMerged_eq_true_iff, isMerged_eq_true_iff, ← hsq, ← hd₂, ← h₁.rot_apply,
    ← hf _ hm, ← hf _ hm', h₁.injective.eq_iff, h₁.injective.eq_iff]

include h₁ hd₂ hm hm' hsq in
omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] [Finite D₂] [Finite P] in
/-- No side is merged at both vertices. -/
theorem isMerged_eq_false_of_isMerged (x : P) (hx : isMerged M₁ ι₁₂ d₁₂ x = true) :
    isMerged M ι₁ d₁ (ι₁₂ x) = false := by
  have hr : d₂ ∈ Set.range ι₁ := ⟨_, hd₂⟩
  have hr' : M.rot d₂ ∈ Set.range ι₁ := ⟨M₁.rot d₁₂, by rw [h₁.rot_apply, hd₂]⟩
  rw [h₁.range_eq] at hr hr'
  simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hr hr'
  have hx' := (isMerged_eq_true_iff (ι₂₁ x)).1
    ((isMerged_swap h₁ hsq hd₂ hm hm' x).symm.trans hx)
  rw [← hsq] at hx'
  rw [Bool.eq_false_iff, Ne, isMerged_eq_true_iff]
  rintro (e | e) <;> rcases hx' with e' | e' <;> rw [e] at e'
  · exact hr.1 (M.flip.injective e').symm
  · exact hr'.1 (M.flip.injective e').symm
  · exact hr.2 (M.flip.injective e').symm
  · exact hr'.2 (M.flip.injective e').symm

include h₁ h₁₂ hsq hd₂ hm hm' in
omit [Finite D₂] [RightRigidCategory C] in
/-- At a side not merged first the strands are those of the second erasure alone. -/
theorem colour_edge_swap (X : E → C) (x : P) (hb : isMerged M ι₁ d₁ (ι₁₂ x) = false) :
    eraseVertexColour M ι₁ d₁ o₁ X (M₁.edge (ι₁₂ x)) = X (M.edge (ι₂ (ι₂₁ x))) ∧
      (isMerged M₁ ι₁₂ d₁₂ x = true →
        eraseVertexColour M ι₁ d₁ o₁ X (M₁.edge ((M₁.rot⁻¹ * M₁.flip) (ι₁₂ x))) =
          X (M.edge ((M.rot⁻¹ * M.flip) (ι₂ (ι₂₁ x))))) := by
  refine ⟨by rw [eraseVertexColour_edge_of_isMerged_eq_false h₁ X hb, hsq], fun ha => ?_⟩
  have hb' : isMerged M ι₁ d₁ (ι₁₂ (N.flip x)) = false :=
    isMerged_eq_false_of_isMerged h₁ hsq hd₂ hm hm' _
      ((isMerged_flip h₁₂ x).trans ha)
  have hn : isMerged M ι₁ d₁ ((M₁.rot⁻¹ * M₁.flip) (ι₁₂ x)) = false := by
    rw [h₁₂.faceStep_eq_flip x ((isMerged_eq_true_iff x).1 ha), isMerged_flip h₁, hb']
  rw [eraseVertexColour_edge_of_isMerged_eq_false h₁ X hn, h₁.faceStep_of_ne (ι₁₂ x)
    (fun e => by rw [(isMerged_eq_true_iff (ι₁₂ x)).2 e] at hb; cases hb), hsq]

include h₁ h₁₂ h₂ h₂₁ ho₂₁ hsq hd₂ hm hm' in
omit [RightRigidCategory C] in
/-- The colours after both erasures at a side not merged first. -/
theorem eraseVertexColour_edge_swap (X : E → C) (x : P)
    (hb : isMerged M ι₁ d₁ (ι₁₂ x) = false) (hb₂ : isMerged M₂ ι₂₁ d₂₁ x = false) :
    eraseVertexColour M₁ ι₁₂ d₁₂ u (eraseVertexColour M ι₁ d₁ o₁ X) (N.edge x) =
      eraseVertexColour M₂ ι₂₁ d₂₁ u (eraseVertexColour M ι₂ d₂ o₂ X) (N.edge x) := by
  obtain ⟨e₁, e₂⟩ := colour_edge_swap h₁ h₁₂ hsq hd₂ hm hm' X x hb
  rw [eraseVertexColour_edge_of_isMerged_eq_false h₂₁ _ hb₂]
  exact eraseVertexColour_edge_congr h₁₂ h₂ (isMerged_swap h₁ hsq hd₂ hm hm' x)
    ((ho₂₁ x).trans rfl) e₁ e₂

include h₁ h₁₂ h₂ h₂₁ ho₁ ho₁₂ ho₂ ho₂₁ hsq hd₂ hm hm' in
/-- At a side not merged first the two ways of bundling agree. -/
theorem blockMap_legIso_swap (X : E → C) (x : P) (hb : isMerged M ι₁ d₁ (ι₁₂ x) = false)
    (hb₂ : isMerged M₂ ι₂₁ d₂₁ x = false)
    (c : listObj (leg M o X) ((sides M₂ (isMerged M₂ ι₂₁ d₂₁ x) (ι₂₁ x)).flatMap
        fun y => sides M (isMerged M ι₂ d₂ y) (ι₂ y)) =
      listObj (leg M o X) ((sides M₁ (isMerged M₁ ι₁₂ d₁₂ x) (ι₁₂ x)).flatMap
        fun y => sides M (isMerged M ι₁ d₁ y) (ι₁ y)))
    (r : leg N u (eraseVertexColour M₂ ι₂₁ d₂₁ u (eraseVertexColour M ι₂ d₂ o₂ X)) x =
      leg N u (eraseVertexColour M₁ ι₁₂ d₁₂ u (eraseVertexColour M ι₁ d₁ o₁ X)) x) :
    eqToHom c ≫ Autonomous.blockMap _ (fun y => (legIso h₁ ho₁ X y).hom)
          (sides M₁ (isMerged M₁ ι₁₂ d₁₂ x) (ι₁₂ x)) ≫
        (legIso h₁₂ ho₁₂ (eraseVertexColour M ι₁ d₁ o₁ X) x).hom =
      (Autonomous.blockMap _ (fun y => (legIso h₂ ho₂ X y).hom)
          (sides M₂ (isMerged M₂ ι₂₁ d₂₁ x) (ι₂₁ x)) ≫
        (legIso h₂₁ ho₂₁ (eraseVertexColour M ι₂ d₂ o₂ X) x).hom) ≫ eqToHom r := by
  obtain ⟨e₁, e₂⟩ := colour_edge_swap h₁ h₁₂ hsq hd₂ hm hm' X x hb
  have ha := isMerged_swap h₁ hsq hd₂ hm hm' (ι₂ := ι₂) (ι₂₁ := ι₂₁) x
  have hs : ∀ y ∈ sides M₁ (isMerged M₁ ι₁₂ d₁₂ x) (ι₁₂ x), isMerged M ι₁ d₁ y = false := by
    intro y hy
    cases hx : isMerged M₁ ι₁₂ d₁₂ x with
    | false =>
      rw [hx] at hy
      obtain rfl : y = ι₁₂ x := by simpa [sides] using hy
      exact hb
    | true =>
      rw [hx] at hy
      rcases (by simpa [sides] using hy : y = ι₁₂ x ∨ y = M₁.rot⁻¹ (M₁.flip (ι₁₂ x))) with
        rfl | rfl
      · exact hb
      · change isMerged M ι₁ d₁ ((M₁.rot⁻¹ * M₁.flip) (ι₁₂ x)) = false
        rw [h₁₂.faceStep_eq_flip x ((isMerged_eq_true_iff x).1 hx), isMerged_flip h₁]
        exact isMerged_eq_false_of_isMerged h₁ hsq hd₂ hm hm' _
          ((isMerged_flip h₁₂ x).trans hx)
  obtain ⟨eB, hB⟩ := exists_blockMap_legIso_eq_eqToHom (o := o) h₁ ho₁ X _ hs
  rw [hB]
  have hsing : ∀ (S : List D₂) (hS : S = [ι₂₁ x]) (Z : C) (g : listObj (leg M₂ o₂
      (eraseVertexColour M ι₂ d₂ o₂ X)) S ⟶ Z) (q : leg M₂ o₂ (eraseVertexColour M ι₂ d₂ o₂ X)
        (ι₂₁ x) = Z) (p : listObj (leg M o X) (S.flatMap fun y => sides M (isMerged M ι₂ d₂ y)
        (ι₂ y)) = listObj (leg M o X) (sides M (isMerged M ι₂ d₂ (ι₂₁ x)) (ι₂ (ι₂₁ x)))),
      (ρ_ _).inv ≫ (castIso _ hS.symm).hom ≫ g = eqToHom q →
      Autonomous.blockMap _ (fun y => (legIso h₂ ho₂ X y).hom) S ≫ g =
        eqToHom p ≫ (legIso h₂ ho₂ X (ι₂₁ x)).hom ≫ eqToHom q := by
    rintro _ rfl Z g q p hg
    have hg' : g = (ρ_ _).hom ≫ eqToHom q := by
      rw [← hg, castIso_refl]
      simp
    have k : ∀ (S : List D) (γ : listObj (leg M o X) S ⟶ leg M₂ o₂
        (eraseVertexColour M ι₂ d₂ o₂ X) (ι₂₁ x)) (p : listObj (leg M o X) (S ++ []) =
          listObj (leg M o X) S),
        ((appIso (leg M o X) S []).hom ≫ (γ ⊗ₘ 𝟙 (𝟙_ C))) ≫ (ρ_ _).hom = eqToHom p ≫ γ := by
      intro S γ p
      have happ : ∀ (S : List D) (p : listObj (leg M o X) (S ++ []) = listObj (leg M o X) S),
          (appIso (leg M o X) S []).hom ≫ (ρ_ _).hom = eqToHom p := by
        intro S
        induction S with
        | nil =>
          intro p
          change (λ_ (𝟙_ C)).inv ≫ (ρ_ (𝟙_ C)).hom = eqToHom p
          rw [← unitors_equal, Iso.inv_hom_id]
          rfl
        | cons y S ih =>
          intro p
          have p' : listObj (leg M o X) (S ++ []) = listObj (leg M o X) S := by rw [List.append_nil]
          have := eqToHom_tensorObj (rfl : leg M o X y = _) p'
          rw [eqToHom_refl, id_tensorHom, ← ih p'] at this
          rw [this, appIso_cons_hom]
          simp [MonoidalCategory.whiskerLeft_comp]
      rw [tensorHom_id, Category.assoc, rightUnitor_naturality, ← Category.assoc, happ _ p]
    subst hg'
    rw [blockMap_cons, blockMap_nil]
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ eqToHom q) (k _ _ p)).trans (Category.assoc _ _ _))
  obtain ⟨hs₂, q, hq⟩ := legIso_single (o := o₂) (X := eraseVertexColour M ι₂ d₂ o₂ X) h₂₁ ho₂₁ hb₂
  have hp : listObj (leg M o X) ((sides M₂ (isMerged M₂ ι₂₁ d₂₁ x) (ι₂₁ x)).flatMap
      fun y => sides M (isMerged M ι₂ d₂ y) (ι₂ y)) =
      listObj (leg M o X) (sides M (isMerged M ι₂ d₂ (ι₂₁ x)) (ι₂ (ι₂₁ x))) := by
    rw [hs₂]
    simp
  rw [hsing _ hs₂ _ _ q hp hq]
  have hleg := legIso_congr (o := o₁) (o' := u) h₁₂ h₂ ho₁₂ ho₂ ha ((ho₂₁ x).trans rfl) e₁ e₂
    (X := eraseVertexColour M ι₁ d₁ o₁ X) (Z := X) (x := x) (y := ι₂₁ x)
  simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
  rw [← cancel_mono (eqToHom (r.symm.trans q.symm))]
  simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  rw [hleg (eB.symm.trans (c.symm.trans hp)), eqToHom_trans_assoc]

include h₁ h₂ hd₁ hd₂ hm hm' in
omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The edges at the first vertex are not merged when the second is erased first. -/
theorem isMerged_swap_first :
    isMerged M ι₂ d₂ d₂₁ = false ∧ isMerged M ι₂ d₂ (M₂.rot d₂₁) = false := by
  rw [Bool.eq_false_iff, Ne, isMerged_eq_true_iff, h₁.rot_apply, hd₂] at hm'
  rw [Bool.eq_false_iff, Ne, isMerged_eq_true_iff, hd₂] at hm
  simp only [not_or] at hm hm'
  constructor <;>
    rw [Bool.eq_false_iff, Ne, isMerged_eq_true_iff] <;>
    simp only [h₂.rot_apply, hd₁, not_or]
  · exact ⟨fun e => hm.1 (by rw [e, M.flip_flip]), fun e => hm'.1 (by rw [e, M.flip_flip])⟩
  · exact ⟨fun e => hm.2 (by rw [e, M.flip_flip]), fun e => hm'.2 (by rw [e, M.flip_flip])⟩

include h₁ h₁₂ h₂ h₂₁ ho₁₂ ho₂₁ hsq hd₁ hd₂ hm hm' in
omit [RightRigidCategory C] in
/-- The colours after both erasures do not depend on their order. -/
theorem eraseVertexColour_swap (X : E → C) (e : G) :
    eraseVertexColour M₁ ι₁₂ d₁₂ u (eraseVertexColour M ι₁ d₁ o₁ X) e =
      eraseVertexColour M₂ ι₂₁ d₂₁ u (eraseVertexColour M ι₂ d₂ o₂ X) e := by
  obtain ⟨x, rfl⟩ := N.edge_surjective e
  obtain ⟨hn, hn'⟩ := isMerged_swap_first h₁ h₂ hd₁ hd₂ hm hm'
  have hswap := isMerged_swap h₂ (fun y => (hsq y).symm) hd₁ hn hn' x
  cases hb : isMerged M ι₁ d₁ (ι₁₂ x) with
  | false =>
    exact eraseVertexColour_edge_swap h₁ h₁₂ h₂ h₂₁ ho₂₁ hsq hd₂ hm hm' X x hb
      (hswap.trans hb)
  | true =>
    have ha : isMerged M₁ ι₁₂ d₁₂ x = false := by
      cases ha : isMerged M₁ ι₁₂ d₁₂ x with
      | false => rfl
      | true => rw [isMerged_eq_false_of_isMerged h₁ hsq hd₂ hm hm' x ha] at hb; cases hb
    exact (eraseVertexColour_edge_swap h₂ h₂₁ h₁ h₁₂ ho₁₂ (fun y => (hsq y).symm) hd₁ hn hn'
      X x ((isMerged_swap h₁ hsq hd₂ hm hm' x).symm.trans ha) ha).symm

include h₁ h₁₂ hsq hd₂ hm hm' in
omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The sides of the old map at a side not merged first. -/
theorem flatMap_sides_swap_of_eq_false (x : P) (hb : isMerged M ι₁ d₁ (ι₁₂ x) = false)
    (hb₂ : isMerged M₂ ι₂₁ d₂₁ x = false) :
    (sides M₂ (isMerged M₂ ι₂₁ d₂₁ x) (ι₂₁ x)).flatMap
        (fun y => sides M (isMerged M ι₂ d₂ y) (ι₂ y)) =
      (sides M₁ (isMerged M₁ ι₁₂ d₁₂ x) (ι₁₂ x)).flatMap
        fun y => sides M (isMerged M ι₁ d₁ y) (ι₁ y) := by
  rw [hb₂, isMerged_swap h₁ hsq hd₂ hm hm' x]
  cases ha : isMerged M ι₂ d₂ (ι₂₁ x) with
  | false => simp [sides, ha, hb, hsq]
  | true =>
    have hx : isMerged M₁ ι₁₂ d₁₂ x = true := (isMerged_swap h₁ hsq hd₂ hm hm' x).trans ha
    have hn : isMerged M ι₁ d₁ ((M₁.rot⁻¹ * M₁.flip) (ι₁₂ x)) = false := by
      rw [h₁₂.faceStep_eq_flip x ((isMerged_eq_true_iff x).1 hx), isMerged_flip h₁]
      exact isMerged_eq_false_of_isMerged h₁ hsq hd₂ hm hm' _ ((isMerged_flip h₁₂ x).trans hx)
    have hstep : ι₁ ((M₁.rot⁻¹ * M₁.flip) (ι₁₂ x)) = (M.rot⁻¹ * M.flip) (ι₂ (ι₂₁ x)) := by
      rw [h₁.faceStep_of_ne (ι₁₂ x)
        (fun e => by rw [(isMerged_eq_true_iff (ι₁₂ x)).2 e] at hb; cases hb), hsq]
    change sides M (isMerged M ι₂ d₂ (ι₂₁ x)) (ι₂ (ι₂₁ x)) ++ [] =
      sides M (isMerged M ι₁ d₁ (ι₁₂ x)) (ι₁ (ι₁₂ x)) ++
        (sides M (isMerged M ι₁ d₁ ((M₁.rot⁻¹ * M₁.flip) (ι₁₂ x)))
          (ι₁ ((M₁.rot⁻¹ * M₁.flip) (ι₁₂ x))) ++ [])
    rw [ha, hb, hn, hstep, hsq]
    rfl

include h₁ h₁₂ h₂ h₂₁ hsq hd₁ hd₂ hm hm' in
omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The sides of the old map do not depend on the order. -/
theorem flatMap_sides_swap (x : P) :
    (sides M₂ (isMerged M₂ ι₂₁ d₂₁ x) (ι₂₁ x)).flatMap
        (fun y => sides M (isMerged M ι₂ d₂ y) (ι₂ y)) =
      (sides M₁ (isMerged M₁ ι₁₂ d₁₂ x) (ι₁₂ x)).flatMap
        fun y => sides M (isMerged M ι₁ d₁ y) (ι₁ y) := by
  obtain ⟨hn, hn'⟩ := isMerged_swap_first h₁ h₂ hd₁ hd₂ hm hm'
  cases hb : isMerged M ι₁ d₁ (ι₁₂ x) with
  | false =>
    exact flatMap_sides_swap_of_eq_false h₁ h₁₂ hsq hd₂ hm hm' x hb
      ((isMerged_swap h₂ (fun y => (hsq y).symm) hd₁ hn hn' x).trans hb)
  | true =>
    have ha : isMerged M₁ ι₁₂ d₁₂ x = false := by
      cases ha : isMerged M₁ ι₁₂ d₁₂ x with
      | false => rfl
      | true => rw [isMerged_eq_false_of_isMerged h₁ hsq hd₂ hm hm' x ha] at hb; cases hb
    exact (flatMap_sides_swap_of_eq_false h₂ h₂₁ (fun y => (hsq y).symm) hd₁ hn hn' x
      ((isMerged_swap h₁ hsq hd₂ hm hm' x).symm.trans ha) ha).symm

include h₁ h₁₂ h₂ h₂₁ ho₁ ho₁₂ ho₂ ho₂₁ hsq hd₁ hd₂ hm hm' in
/-- At every side the two ways of bundling agree. -/
theorem blockMap_legIso_eq_of_swap (X : E → C) (x : P)
    (c : listObj (leg M o X) ((sides M₂ (isMerged M₂ ι₂₁ d₂₁ x) (ι₂₁ x)).flatMap
        fun y => sides M (isMerged M ι₂ d₂ y) (ι₂ y)) =
      listObj (leg M o X) ((sides M₁ (isMerged M₁ ι₁₂ d₁₂ x) (ι₁₂ x)).flatMap
        fun y => sides M (isMerged M ι₁ d₁ y) (ι₁ y)))
    (r : leg N u (eraseVertexColour M₂ ι₂₁ d₂₁ u (eraseVertexColour M ι₂ d₂ o₂ X)) x =
      leg N u (eraseVertexColour M₁ ι₁₂ d₁₂ u (eraseVertexColour M ι₁ d₁ o₁ X)) x) :
    eqToHom c ≫ Autonomous.blockMap _ (fun y => (legIso h₁ ho₁ X y).hom)
          (sides M₁ (isMerged M₁ ι₁₂ d₁₂ x) (ι₁₂ x)) ≫
        (legIso h₁₂ ho₁₂ (eraseVertexColour M ι₁ d₁ o₁ X) x).hom =
      (Autonomous.blockMap _ (fun y => (legIso h₂ ho₂ X y).hom)
          (sides M₂ (isMerged M₂ ι₂₁ d₂₁ x) (ι₂₁ x)) ≫
        (legIso h₂₁ ho₂₁ (eraseVertexColour M ι₂ d₂ o₂ X) x).hom) ≫ eqToHom r := by
  obtain ⟨hn, hn'⟩ := isMerged_swap_first h₁ h₂ hd₁ hd₂ hm hm'
  cases hb : isMerged M ι₁ d₁ (ι₁₂ x) with
  | false =>
    exact blockMap_legIso_swap h₁ h₁₂ h₂ h₂₁ ho₁ ho₁₂ ho₂ ho₂₁ hsq hd₂ hm hm' X x hb
      ((isMerged_swap h₂ (fun y => (hsq y).symm) hd₁ hn hn' x).trans hb) c r
  | true =>
    have ha : isMerged M₁ ι₁₂ d₁₂ x = false := by
      cases ha : isMerged M₁ ι₁₂ d₁₂ x with
      | false => rfl
      | true => rw [isMerged_eq_false_of_isMerged h₁ hsq hd₂ hm hm' x ha] at hb; cases hb
    have key := blockMap_legIso_swap h₂ h₂₁ h₁ h₁₂ ho₂ ho₂₁ ho₁ ho₁₂ (fun y => (hsq y).symm) hd₁
      hn hn' X x ((isMerged_swap h₁ hsq hd₂ hm hm' x).symm.trans ha) ha c.symm r.symm
    rw [← cancel_epi (eqToHom c.symm), ← Category.assoc, ← Category.assoc, eqToHom_trans,
      eqToHom_refl, Category.id_comp, ← Category.assoc (eqToHom c.symm), key]
    simp

include h₁ h₁₂ h₂ h₂₁ ho₁ ho₁₂ ho₂ ho₂₁ hsq hd₁ hd₂ hm hm' in
/-- Along every list of sides the two ways of bundling agree. -/
theorem blockMap_swap (X : E → C) :
    ∀ (l : List P)
      (c : listObj (leg M o X) ((l.flatMap fun y => sides M₂ (isMerged M₂ ι₂₁ d₂₁ y) (ι₂₁ y)).flatMap
          fun y => sides M (isMerged M ι₂ d₂ y) (ι₂ y)) =
        listObj (leg M o X) ((l.flatMap fun y => sides M₁ (isMerged M₁ ι₁₂ d₁₂ y) (ι₁₂ y)).flatMap
          fun y => sides M (isMerged M ι₁ d₁ y) (ι₁ y)))
      (r : listObj (leg N u (eraseVertexColour M₂ ι₂₁ d₂₁ u (eraseVertexColour M ι₂ d₂ o₂ X))) l =
        listObj (leg N u (eraseVertexColour M₁ ι₁₂ d₁₂ u (eraseVertexColour M ι₁ d₁ o₁ X))) l),
      eqToHom c ≫ Autonomous.blockMap _ (fun y => (legIso h₁ ho₁ X y).hom)
            (l.flatMap fun y => sides M₁ (isMerged M₁ ι₁₂ d₁₂ y) (ι₁₂ y)) ≫
          Autonomous.blockMap _
            (fun y => (legIso h₁₂ ho₁₂ (eraseVertexColour M ι₁ d₁ o₁ X) y).hom) l =
        (Autonomous.blockMap _ (fun y => (legIso h₂ ho₂ X y).hom)
            (l.flatMap fun y => sides M₂ (isMerged M₂ ι₂₁ d₂₁ y) (ι₂₁ y)) ≫
          Autonomous.blockMap _
            (fun y => (legIso h₂₁ ho₂₁ (eraseVertexColour M ι₂ d₂ o₂ X) y).hom) l) ≫ eqToHom r
  | [], c, r => by
    change eqToHom c ≫ 𝟙 _ ≫ 𝟙 _ = (𝟙 _ ≫ 𝟙 _) ≫ eqToHom r
    simp
    rfl
  | x :: l, c, r => by
    have hS := flatMap_sides_swap h₁ h₁₂ h₂ h₂₁ hsq hd₁ hd₂ hm hm' x
    have hL : (l.flatMap fun y => sides M₂ (isMerged M₂ ι₂₁ d₂₁ y) (ι₂₁ y)).flatMap
          (fun y => sides M (isMerged M ι₂ d₂ y) (ι₂ y)) =
        (l.flatMap fun y => sides M₁ (isMerged M₁ ι₁₂ d₁₂ y) (ι₁₂ y)).flatMap
          fun y => sides M (isMerged M ι₁ d₁ y) (ι₁ y) := by
      rw [List.flatMap_assoc, List.flatMap_assoc]
      exact List.flatMap_congr fun y _ => flatMap_sides_swap h₁ h₁₂ h₂ h₂₁ hsq hd₁ hd₂ hm hm' y
    have hl := eraseVertexColour_swap h₁ h₁₂ h₂ h₂₁ ho₁₂ ho₂₁ hsq hd₁ hd₂ hm hm' X
    have rx : leg N u (eraseVertexColour M₂ ι₂₁ d₂₁ u (eraseVertexColour M ι₂ d₂ o₂ X)) x =
        leg N u (eraseVertexColour M₁ ι₁₂ d₁₂ u (eraseVertexColour M ι₁ d₁ o₁ X)) x := by
      simp only [leg, hl]
    have rl : listObj (leg N u (eraseVertexColour M₂ ι₂₁ d₂₁ u (eraseVertexColour M ι₂ d₂ o₂ X))) l =
        listObj (leg N u (eraseVertexColour M₁ ι₁₂ d₁₂ u (eraseVertexColour M ι₁ d₁ o₁ X))) l :=
      listObj_congr fun y _ => by simp only [leg, hl]
    have head := blockMap_legIso_eq_of_swap h₁ h₁₂ h₂ h₂₁ ho₁ ho₁₂ ho₂ ho₂₁ hsq hd₁ hd₂ hm hm' X x
      (congrArg (listObj _) hS) rx
    have tail := blockMap_swap X l (congrArg (listObj _) hL) rl
    have split : ∀ {Q₁ : Type t} {A : Q₁ → C} {L' : Type t} {B : L' → C} (s : L' → List Q₁)
        (g : ∀ y, listObj A (s y) ⟶ B y) (S T : List L') {Z : C} (G : listObj B S ⟶ Z) {Z' : C}
        (K : listObj B T ⟶ Z'),
        Autonomous.blockMap s g (S ++ T) ≫ (appIso B S T).hom ≫ (G ⊗ₘ K) =
          (castIso A List.flatMap_append).hom ≫ (appIso A (S.flatMap s) (T.flatMap s)).hom ≫
            ((Autonomous.blockMap s g S ≫ G) ⊗ₘ (Autonomous.blockMap s g T ≫ K)) := by
      intro Q₁ A L' B s g S T Z G Z' K
      rw [← tensorHom_comp_tensorHom, ← Category.assoc, ← blockMap_append]
      simp only [Category.assoc]
    have happ : ∀ (U U' W W' : List D) (hU : U = W) (hU' : U' = W')
        (e : listObj (leg M o X) (U ++ U') = listObj (leg M o X) (W ++ W')),
        eqToHom e ≫ (appIso (leg M o X) W W').hom =
          (appIso (leg M o X) U U').hom ≫ (eqToHom (congrArg (listObj (leg M o X)) hU) ⊗ₘ
            eqToHom (congrArg (listObj (leg M o X)) hU')) := by
      rintro U U' _ _ rfl rfl e
      simp
    rw [blockMap_cons, blockMap_cons]
    refine Eq.trans (congrArg (eqToHom _ ≫ ·) (split _ (fun y => (legIso h₁ ho₁ X y).hom)
        (sides M₁ (isMerged M₁ ι₁₂ d₁₂ x) (ι₁₂ x))
        (l.flatMap fun y => sides M₁ (isMerged M₁ ι₁₂ d₁₂ y) (ι₁₂ y))
        (legIso h₁₂ ho₁₂ (eraseVertexColour M ι₁ d₁ o₁ X) x).hom _)) ?_
    refine Eq.trans ?_ (congrArg (· ≫ eqToHom r) (split _ (fun y => (legIso h₂ ho₂ X y).hom)
        (sides M₂ (isMerged M₂ ι₂₁ d₂₁ x) (ι₂₁ x))
        (l.flatMap fun y => sides M₂ (isMerged M₂ ι₂₁ d₂₁ y) (ι₂₁ y))
        (legIso h₂₁ ho₂₁ (eraseVertexColour M ι₂ d₂ o₂ X) x).hom _)).symm
    rw [show eqToHom r = eqToHom rx ⊗ₘ eqToHom rl from eqToHom_tensorObj rx rl]
    simp only [castIso, eqToIso.hom, eqToHom_trans_assoc, Category.assoc, tensorHom_comp_tensorHom]
    simp only [Category.assoc] at head tail
    rw [← head, ← tail]
    simp only [← tensorHom_comp_tensorHom]
    rw [← reassoc_of% happ _ _ _ _ hS hL
      ((congrArg (listObj _) List.flatMap_append.symm).trans (c.trans
        (congrArg (listObj _) List.flatMap_append))), eqToHom_trans_assoc]

section Net

variable (k : Type w) [Field k] [Preadditive C] [Linear k C]
  {base : F → D} {base₁ : F₁ → D₁} {base₂ : F₂ → D₂} {bn : H → P}
  {Y : F → Option (Center C)} {Y₁ : F₁ → Option (Center C)} {Y₂ : F₂ → Option (Center C)}
  {W : H → Option (Center C)}

include h₁ h₁₂ h₂ h₂₁ ho₁ ho₁₂ ho₂ ho₂₁ hsq hd₁ hd₂ hm hm' in
/-- **Bundling at two vertices without a common edge does not depend on the order.** -/
theorem extendedEraseVertexNet_extendedEraseVertexNet
    (hb₁ : ∀ f, base (M.face (ι₁ (base₁ f))) = ι₁ (base₁ f)) (hf₁ : ∀ f, M₁.face (base₁ f) = f)
    (hb₁₂ : ∀ f, base₁ (M₁.face (ι₁₂ (bn f))) = ι₁₂ (bn f))
    (hb₂ : ∀ f, base (M.face (ι₂ (base₂ f))) = ι₂ (base₂ f)) (hf₂ : ∀ f, M₂.face (base₂ f) = f)
    (hb₂₁ : ∀ f, base₂ (M₂.face (ι₂₁ (bn f))) = ι₂₁ (bn f)) (hfn : ∀ f, N.face (bn f) = f)
    (hY₁ : ∀ f, Y (M.face (ι₁ (base₁ f))) = Y₁ f)
    (hY₁₂ : ∀ f, Y₁ (M₁.face (ι₁₂ (bn f))) = W f)
    (hY₂ : ∀ f, Y (M.face (ι₂ (base₂ f))) = Y₂ f)
    (hY₂₁ : ∀ f, Y₂ (M₂.face (ι₂₁ (bn f))) = W f) (z : extendedSpace k C M o base Y) :
    extendedEraseVertexNet k h₁₂ ho₁₂ hb₁₂ hfn hY₁₂
        (extendedEraseVertexNet k h₁ ho₁ hb₁ hf₁ hY₁ z) =
      extendedEraseVertexNet k h₂₁ ho₂₁ hb₂₁ hfn hY₂₁
        (extendedEraseVertexNet k h₂ ho₂ hb₂ hf₂ hY₂ z) := by
  suffices key : extendedEraseVertexNet k h₁₂ ho₁₂ hb₁₂ hfn hY₁₂ ∘ₗ
      extendedEraseVertexNet k h₁ ho₁ hb₁ hf₁ hY₁ =
      extendedEraseVertexNet k h₂₁ ho₂₁ hb₂₁ hfn hY₂₁ ∘ₗ
        extendedEraseVertexNet k h₂ ho₂ hb₂ hf₂ hY₂ from
    LinearMap.congr_fun key z
  refine extendedHom_ext fun X ψ => ?_
  simp only [LinearMap.comp_apply, extendedEraseVertexNet_mk]
  refine extendedMk_eq_extendedMk_of_eqToHom k _
    (funext (eraseVertexColour_swap h₁ h₁₂ h₂ h₂₁ ho₁₂ ho₂₁ hsq hd₁ hd₂ hm hm' X)) _ _
    fun f e => ?_
  have key : ∀ (g g' : F) (hg : g = g') (W₁ : List D₁) (W₂ : List D₂)
      (hW₁ : W₁ = (walk N (bn f)).flatMap fun y => sides M₁ (isMerged M₁ ι₁₂ d₁₂ y) (ι₁₂ y))
      (hW₂ : W₂ = (walk N (bn f)).flatMap fun y => sides M₂ (isMerged M₂ ι₂₁ d₂₁ y) (ι₂₁ y))
      (p : walk M (base g) = W₁.flatMap fun y => sides M (isMerged M ι₁ d₁ y) (ι₁ y))
      (q : walk M (base g') = W₂.flatMap fun y => sides M (isMerged M ι₂ d₂ y) (ι₂ y))
      (S : C) (s : S = discSource (Y g)) (s' : S = discSource (Y g')),
      eqToHom s ≫ ψ g ≫ (castIso (leg M o X) p).hom ≫
          Autonomous.blockMap _ (fun y => (legIso h₁ ho₁ X y).hom) W₁ ≫
            (castIso _ hW₁).hom ≫ Autonomous.blockMap _
              (fun y => (legIso h₁₂ ho₁₂ (eraseVertexColour M ι₁ d₁ o₁ X) y).hom)
              (walk N (bn f)) ≫ eqToHom e =
        eqToHom s' ≫ ψ g' ≫ (castIso (leg M o X) q).hom ≫
          Autonomous.blockMap _ (fun y => (legIso h₂ ho₂ X y).hom) W₂ ≫
            (castIso _ hW₂).hom ≫ Autonomous.blockMap _
              (fun y => (legIso h₂₁ ho₂₁ (eraseVertexColour M ι₂ d₂ o₂ X) y).hom)
              (walk N (bn f)) := by
    rintro g _ rfl _ _ rfl rfl p q S s s'
    have h := blockMap_swap h₁ h₁₂ h₂ h₂₁ ho₁ ho₁₂ ho₂ ho₂₁ hsq hd₁ hd₂ hm hm' X (walk N (bn f))
      (congrArg (listObj _) (q.symm.trans p)) e.symm
    simp only [castIso_refl, Iso.refl_hom, Category.id_comp]
    rw [show (castIso (leg M o X) p).hom = (castIso (leg M o X) q).hom ≫
        eqToHom (congrArg (listObj (leg M o X)) (q.symm.trans p)) by simp [castIso],
      Category.assoc, reassoc_of% h]
    simp
  simp only [restrictVertices, wordIso, Iso.trans_hom, blockIso_hom, Category.assoc,
    eqToHom_trans_assoc]
  exact key _ _ (by rw [hb₁₂, hb₂₁, hsq]) _ _ ((congrArg (walk M₁) (hb₁₂ f)).trans
      (walk_eq_flatMap_sides h₁₂ (bn f))) ((congrArg (walk M₂) (hb₂₁ f)).trans
      (walk_eq_flatMap_sides h₂₁ (bn f)))
    ((congrArg (walk M) (hb₁ _)).trans (walk_eq_flatMap_sides h₁ _))
    ((congrArg (walk M) (hb₂ _)).trans (walk_eq_flatMap_sides h₂ _)) _ _ _

end Net

end ShortProofs.TuraevViroExtended
