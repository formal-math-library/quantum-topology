/-
The merged vertices of two edges to one branch on either side of its neighbour, as words.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.AssociatorWords
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.BraidCross
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.TwistWords

/-!
# The merged vertices of a braiding

The vertex of a 2-cell `K Lb l La` and the vertex of a 2-cell `k E Lc e L` merge along the edge of
`L` in the word `K Lb k E Lc e La` and along the edge of `K` in the word `E Lc e L Lb l La`, the
words of two plane trees in which the first two branches stand in either order.

## Main results

* `appIso_snoc`, `appIso_cons_snoc`: a word with a letter at its end, taken apart.
* `TreeShape.besideValue_eq`: the value of branches side by side.
* `TreeShape.merged_braid`: the two merged vertices and the half-braiding.
-/

universe v u t

noncomputable section

open CategoryTheory MonoidalCategory Autonomous StringNet

namespace ShortProofs.TuraevViroExtended

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {ι : Type t} (A : ι → C)

/-- The last letter of a word, moved to the front of the word behind it. -/
theorem appIso_snoc (La : List ι) (q : ι) (W : List ι) (h : (La ++ [q]) ++ W = La ++ q :: W) :
    (appIso A (La ++ [q]) W).inv ≫ (castIso A h).hom ≫ (appIso A La (q :: W)).hom =
      ((appIso A La [q]).hom ≫ listObj A La ◁ (ρ_ (A q)).hom) ▷ listObj A W ≫
        (α_ _ _ _).hom := by
  rw [Iso.inv_comp_eq]
  have h' := appIso_assoc A La [q] W
  have hid : (appIso A [q] W).hom ≫ (ρ_ (A q)).hom ▷ listObj A W = 𝟙 (A q ⊗ listObj A W) := by
    simp only [appIso_cons_hom, appIso_nil_hom]
    monoidal
  calc
    _ = ((castIso A h).hom ≫ (appIso A La ([q] ++ W)).hom ≫
          listObj A La ◁ (appIso A [q] W).hom) ≫
            listObj A La ◁ (ρ_ (A q)).hom ▷ listObj A W := by
      simp only [Category.assoc, ← MonoidalCategory.whiskerLeft_comp, hid]
      erw [MonoidalCategory.whiskerLeft_id, Category.comp_id]
      rfl
    _ = _ := by
      rw [show (castIso A h).hom = (castIso A (List.append_assoc La [q] W)).hom from rfl, ← h']
      monoidal

/-- A word that begins and ends with a letter, in front of a further word. -/
theorem appIso_cons_snoc (E : ι) (La : List ι) (q : ι) (W : List ι)
    (h : (E :: (La ++ [q])) ++ W = E :: (La ++ q :: W)) :
    (appIso A (E :: (La ++ [q])) W).inv ≫ (castIso A h).hom ≫
        A E ◁ (appIso A La (q :: W)).hom =
      (A E ◁ ((appIso A La [q]).hom ≫ listObj A La ◁ (ρ_ (A q)).hom)) ▷ listObj A W ≫
        (α_ _ _ _).hom ≫ A E ◁ (α_ _ _ _).hom := by
  rw [show (castIso A h).hom = A E ◁ (castIso A (List.append_assoc La [q] W)).hom from
    castIso_cons A E _, appIso_cons_inv, Category.assoc, ← MonoidalCategory.whiskerLeft_comp,
    ← MonoidalCategory.whiskerLeft_comp, appIso_snoc]
  monoidal

namespace TreeShape

variable (s : ι → ι) (z : ι → Center C) (v : ∀ i, A i ⟶ (z i).1)
  (e : ∀ i j, A i ⊗ A j ⟶ 𝟙_ C)

/-- The value of branches side by side, with every branch closed. -/
theorem besideValue_eq (a r c : TreeShape) (L x l P y p w : ι) :
    besideValue A s z v e a r c L x l P y p w =
      A L ◁ ((a.value s z v e 0 x (G := 𝟙_ C) (𝟙 _) ≫ (ρ_ _).hom) ⊗ₘ A l ◁
          (A P ◁ ((r.value s z v e 0 y (G := 𝟙_ C) (𝟙 _) ≫ (ρ_ _).hom) ⊗ₘ
              A p ◁ (c.value s z v e 0 w (G := 𝟙_ C) (𝟙 _) ≫ (ρ_ _).hom)) ≫
            crossPair (r.block s z y) (e P p) (c.block s z w).1)) ≫
        crossPair (a.block s z x) (e L l) ((r.block s z y).1 ⊗ (c.block s z w).1) := by
  have key : ∀ (Ab Rb Cb : Center C) {Xa Xr Xc : C} (fa : Xa ⟶ Ab.1) (fr : Xr ⟶ Rb.1)
      (fc : Xc ⟶ Cb.1 ⊗ 𝟙_ C),
      A L ◁ (fa ⊗ₘ A l ◁ (A P ◁ (fr ⊗ₘ A p ◁ fc) ≫ crossPair Rb (e P p) (Cb.1 ⊗ 𝟙_ C) ≫
          (α_ Rb.1 Cb.1 (𝟙_ C)).inv)) ≫
        crossPair Ab (e L l) ((Rb.1 ⊗ Cb.1) ⊗ 𝟙_ C) ≫
          (α_ Ab.1 (Rb.1 ⊗ Cb.1) (𝟙_ C)).inv ≫ (ρ_ (Ab.1 ⊗ Rb.1 ⊗ Cb.1)).hom =
      A L ◁ (fa ⊗ₘ A l ◁ (A P ◁ (fr ⊗ₘ A p ◁ (fc ≫ (ρ_ Cb.1).hom)) ≫
          crossPair Rb (e P p) Cb.1)) ≫ crossPair Ab (e L l) (Rb.1 ⊗ Cb.1) := by
    intro Ab Rb Cb Xa Xr Xc fa fr fc
    have hgen : ∀ {P' p' : C} (e' : P' ⊗ p' ⟶ 𝟙_ C) (b : Center C) {X Y W W' : C} (f : X ⟶ b.1)
        (g : Y ⟶ W) (h : W ⟶ W'),
        P' ◁ (f ⊗ₘ p' ◁ g) ≫ crossPair b e' W ≫ b.1 ◁ h =
          P' ◁ (f ⊗ₘ p' ◁ (g ≫ h)) ≫ crossPair b e' W' := by
      intro P' p' e' b X Y W W' f g h
      rw [← crossPair_naturality, ← MonoidalCategory.whiskerLeft_comp_assoc]
      refine congrArg (P' ◁ · ≫ _) ?_
      rw [MonoidalCategory.whiskerLeft_comp, ← id_tensorHom b.1, tensorHom_comp_tensorHom,
        Category.comp_id]
    rw [show (α_ Ab.1 (Rb.1 ⊗ Cb.1) (𝟙_ C)).inv ≫ (ρ_ (Ab.1 ⊗ Rb.1 ⊗ Cb.1)).hom =
        Ab.1 ◁ (ρ_ (Rb.1 ⊗ Cb.1)).hom by simp, hgen]
    refine congrArg (fun m => A L ◁ (fa ⊗ₘ A l ◁ m) ≫ _) ?_
    simp only [Category.assoc]
    rw [show (α_ Rb.1 Cb.1 (𝟙_ C)).inv ≫ (ρ_ (Rb.1 ⊗ Cb.1)).hom = Rb.1 ◁ (ρ_ Cb.1).hom by simp,
      hgen]
  exact key _ _ _ _ _ _

variable [RigidCategory C] [PivotalCategoryB C]

/-- **The two merged vertices, for words and values of three branches.** -/
theorem merged_branches (B₁ B₂ : Center C) {W : C} (K k L l E e' : ι) (Lb Lc La : List ι)
    (fb : listObj A Lb ⟶ B₁.1) (fc : listObj A Lc ⟶ B₂.1) (fa : listObj A La ⟶ W)
    (φ : 𝟙_ C ⟶ listObj A (K :: (Lb ++ l :: La)))
    (δ : 𝟙_ C ⟶ listObj A (k :: (E :: (Lc ++ [e']) ++ [L])))
    (h₁ : (E :: (Lc ++ [e']) ++ [L]) ++ (Lb ++ l :: La) =
      E :: (Lc ++ e' :: L :: (Lb ++ l :: La)))
    (h₂ : (K :: Lb) ++ ((k :: E :: (Lc ++ [e'])) ++ La) =
      K :: (Lb ++ k :: E :: (Lc ++ e' :: La))) :
    (φ ≫ contractLeg (e K k) δ ▷ _ ≫ (appIso A (E :: (Lc ++ [e']) ++ [L]) _).inv) ≫
      (castIso A h₁).hom ≫ A E ◁ ((appIso A _ _).hom ≫
        listObj A Lc ◁ A e' ◁ A L ◁ (appIso A _ _).hom) ≫
      A E ◁ (fc ⊗ₘ A e' ◁ (A L ◁ (fb ⊗ₘ A l ◁ fa) ≫ crossPair B₁ (e L l) W)) ≫
        crossPair B₂ (e E e') (B₁.1 ⊗ W) =
    ((φ ≫ (appIso A (K :: Lb) _).hom ≫ listObj A (K :: Lb) ◁
          (contractLeg (bentPairing (e L l))
              (turnList A (K' := L :: k :: E :: (Lc ++ [e'])) (k :: E :: (Lc ++ [e'])) [L]
                rfl rfl δ) ▷ _ ≫
            (appIso A (k :: E :: (Lc ++ [e'])) _).inv) ≫
        (appIso A (K :: Lb) _).inv) ≫
      (castIso A h₂).hom ≫ A K ◁ ((appIso A _ _).hom ≫
        listObj A Lb ◁ A k ◁ A E ◁ (appIso A _ _).hom) ≫
      A K ◁ (fb ⊗ₘ A k ◁ (A E ◁ (fc ⊗ₘ A e' ◁ fa) ≫ crossPair B₂ (e E e') W)) ≫
        crossPair B₁ (e K k) (B₂.1 ⊗ W)) ≫
      (α_ B₁.1 B₂.1 W).inv ≫ (B₁.2.β B₂.1).hom ▷ W ≫ (α_ _ _ _).hom := by
  revert φ δ h₁ h₂
  set SW := E :: (Lc ++ [e'])
  intro φ δ h₁ h₂
  set δT := turnList A (K' := L :: k :: SW) (k :: SW) [L] rfl rfl δ with hδT
  set n₀ := contractLeg (e K k) δ
  set θ₀ := contractLeg (bentPairing (e L l)) δT
  have hmate : (n₀ ≫ (appIso A SW [L]).hom ≫ listObj A SW ◁ (ρ_ (A L)).hom) ▷ A l ≫
      (α_ _ _ _).hom ≫ listObj A SW ◁ e L l ≫ (ρ_ _).hom =
      A K ◁ θ₀ ≫ (α_ _ _ _).inv ≫ e K k ▷ listObj A SW ≫ (λ_ _).hom := by
    refine Eq.trans (congrArg (fun m => m ▷ A l ≫ _) ?_)
      (contractLeg_triangle (e L l) (e K k) δT)
    have hT := turnList_last_comp A (K := k :: SW) L rfl (𝟙 (listObj A (k :: SW))) δ
    replace hT := ((congrArg (_ ≫ ·) (MonoidalCategory.whiskerLeft_id _ _)).trans
      (Category.comp_id _)).symm.trans hT
    rw [castIso_refl, Iso.refl_hom, Category.id_comp] at hT
    rw [hδT, hT, turnEquiv_turnEquiv, ← contractLeg_comp]
    refine congrArg (contractLeg _) ?_
    simp only [appIso_cons_hom, id_tensorHom, Category.assoc]
    refine congrArg (δ ≫ ·) ?_
    monoidal
  set σ := A E ◁ ((appIso A Lc [e']).hom ≫ listObj A Lc ◁ (ρ_ (A e')).hom)
  have key := branches_braid B₁ B₂ (e K k) (e L l) (e E e')
    ((n₀ ≫ (appIso A SW [L]).hom ≫ listObj A SW ◁ (ρ_ (A L)).hom) ≫ σ ▷ A L)
    (θ₀ ≫ A k ◁ σ) (mates_comp _ _ _ _ hmate σ)
    fb fc fa
  have hc₁ : (appIso A (SW ++ [L]) (Lb ++ l :: La)).inv ≫ (castIso A h₁).hom ≫
      A E ◁ (appIso A Lc (e' :: L :: (Lb ++ l :: La))).hom =
      ((appIso A SW [L]).hom ≫ listObj A SW ◁ (ρ_ (A L)).hom) ▷ listObj A (Lb ++ l :: La) ≫
        (α_ _ _ _).hom ≫ σ ▷ (A L ⊗ listObj A (Lb ++ l :: La)) ≫ (α_ _ _ _).hom ≫
          A E ◁ (α_ _ _ _).hom := by
    have h' : SW ++ L :: (Lb ++ l :: La) = E :: (Lc ++ e' :: L :: (Lb ++ l :: La)) :=
      congrArg (E :: ·) (List.append_assoc Lc [e'] _)
    have hs := appIso_snoc A SW L (Lb ++ l :: La) (List.append_assoc SW [L] _)
    have hcs := appIso_cons_snoc A E Lc e' (L :: (Lb ++ l :: La)) h'
    rw [show (castIso A h₁).hom = (castIso A (List.append_assoc SW [L] (Lb ++ l :: La))).hom ≫
      (castIso A h').hom from (castIso_hom_trans A _ _).symm, Category.assoc]
    calc
      _ = ((appIso A (SW ++ [L]) (Lb ++ l :: La)).inv ≫
            (castIso A (List.append_assoc SW [L] (Lb ++ l :: La))).hom ≫
            (appIso A SW (L :: (Lb ++ l :: La))).hom) ≫
          ((appIso A SW (L :: (Lb ++ l :: La))).inv ≫ (castIso A h').hom ≫
            A E ◁ (appIso A Lc (e' :: L :: (Lb ++ l :: La))).hom) := by
        simp only [Category.assoc, Iso.hom_inv_id_assoc]
      _ = _ := by
        rw [hs, hcs]
        simp only [Category.assoc]
        rfl
  have hc₂ : (appIso A (k :: SW) La).inv ≫
      (castIso A (congrArg (k :: ·) (congrArg (E :: ·) (List.append_assoc Lc [e'] La)) :
        (k :: SW) ++ La = k :: E :: (Lc ++ e' :: La))).hom ≫
        A k ◁ A E ◁ (appIso A Lc (e' :: La)).hom =
      (A k ◁ σ) ▷ listObj A La ≫ (α_ _ _ _).hom ≫
        A k ◁ ((α_ _ _ _).hom ≫ A E ◁ (α_ _ _ _).hom) := by
    rw [castIso_cons A k (congrArg (E :: ·) (List.append_assoc Lc [e'] La)), appIso_cons_inv,
      Category.assoc, ← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.whiskerLeft_comp]
    refine (congrArg (fun m => _ ≫ A k ◁ m) (appIso_cons_snoc A E Lc e' La
      (congrArg (E :: ·) (List.append_assoc Lc [e'] La)))).trans ?_
    monoidal
  have hc₃ : ∀ (M M' : List ι) (hM : M = M') (h : (K :: Lb) ++ M = K :: (Lb ++ M'))
      {Y : C} (g : listObj A M' ⟶ Y),
      (appIso A (K :: Lb) M).inv ≫ (castIso A h).hom ≫
          A K ◁ ((appIso A Lb M').hom ≫ listObj A Lb ◁ g) =
        (α_ _ _ _).hom ≫ A K ◁ listObj A Lb ◁ ((castIso A hM).hom ≫ g) := by
    intro M M' hM h Y g
    subst hM
    simp [castIso_refl, ← MonoidalCategory.whiskerLeft_comp]
  have eL : (φ ≫ n₀ ▷ _ ≫ (appIso A (SW ++ [L]) _).inv) ≫
      (castIso A h₁).hom ≫ A E ◁ ((appIso A Lc _).hom ≫
        listObj A Lc ◁ A e' ◁ A L ◁ (appIso A Lb (l :: La)).hom) =
      φ ≫ A K ◁ (appIso A Lb (l :: La)).hom ≫
        ((n₀ ≫ (appIso A SW [L]).hom ≫ listObj A SW ◁ (ρ_ (A L)).hom) ≫ σ ▷ A L) ▷ _ ≫
          (α_ _ _ _).hom ≫ (α_ _ _ _).hom ≫ A E ◁ (α_ _ _ _).hom := by
    rw [MonoidalCategory.whiskerLeft_comp (A E)]
    simp only [Category.assoc]
    rw [reassoc_of% hc₁]
    refine congrArg (φ ≫ ·) ?_
    rw [whisker_exchange_assoc]
    monoidal
  have eR : (φ ≫ (appIso A (K :: Lb) (l :: La)).hom ≫
        listObj A (K :: Lb) ◁ (θ₀ ▷ listObj A La ≫ (appIso A (k :: SW) La).inv) ≫
        (appIso A (K :: Lb) ((k :: SW) ++ La)).inv) ≫
      (castIso A h₂).hom ≫ A K ◁ ((appIso A Lb _).hom ≫
        listObj A Lb ◁ A k ◁ A E ◁ (appIso A Lc (e' :: La)).hom) =
      φ ≫ A K ◁ (appIso A Lb (l :: La)).hom ≫
        A K ◁ listObj A Lb ◁ ((θ₀ ≫ A k ◁ σ) ▷ listObj A La ≫ (α_ _ _ _).hom ≫
          A k ◁ ((α_ _ _ _).hom ≫ A E ◁ (α_ _ _ _).hom)) := by
    simp only [Category.assoc]
    rw [hc₃ ((k :: SW) ++ La) (k :: E :: (Lc ++ e' :: La))
        (congrArg (k :: ·) (congrArg (E :: ·) (List.append_assoc Lc [e'] La))) h₂,
      comp_whiskerRight, Category.assoc, ← hc₂, appIso_cons_hom]
    refine congrArg (φ ≫ ·) ?_
    monoidal
  rw [← Category.assoc (castIso A h₁).hom, ← Category.assoc (φ ≫ _), eL,
    ← Category.assoc (castIso A h₂).hom,
    ← Category.assoc (φ ≫ (appIso A (K :: Lb) _).hom ≫ _), eR]
  simp only [Category.assoc] at key ⊢
  exact congrArg (φ ≫ ·) (congrArg (_ ≫ ·) key.symm)

/-- **The two merged vertices differ by the half-braiding on the values.** -/
theorem merged_braid (b c a : TreeShape) (K k L l E e' xb xc w : ι)
    (φ : 𝟙_ C ⟶ listObj A (K :: (List.iterate s xb (b.len 0) ++
      l :: List.iterate s w (a.len 0))))
    (δ : 𝟙_ C ⟶ listObj A (k :: (E :: (List.iterate s xc (c.len 0) ++ [e']) ++ [L])))
    (h₁ : (E :: (List.iterate s xc (c.len 0) ++ [e']) ++ [L]) ++
        (List.iterate s xb (b.len 0) ++ l :: List.iterate s w (a.len 0)) =
      E :: (List.iterate s xc (c.len 0) ++ e' :: L ::
        (List.iterate s xb (b.len 0) ++ l :: List.iterate s w (a.len 0))))
    (h₂ : (K :: List.iterate s xb (b.len 0)) ++
        ((k :: E :: (List.iterate s xc (c.len 0) ++ [e'])) ++ List.iterate s w (a.len 0)) =
      K :: (List.iterate s xb (b.len 0) ++ k :: E :: (List.iterate s xc (c.len 0) ++
        e' :: List.iterate s w (a.len 0)))) :
    (φ ≫ contractLeg (e K k) δ ▷ _ ≫
        (appIso A (E :: (List.iterate s xc (c.len 0) ++ [e']) ++ [L]) _).inv) ≫
      (castIso A h₁).hom ≫ A E ◁ ((appIso A _ _).hom ≫
        listObj A (List.iterate s xc (c.len 0)) ◁ A e' ◁ A L ◁ (appIso A _ _).hom) ≫
      besideValue A s z v e c b a E xc e' L xb l w =
    ((φ ≫ (appIso A (K :: List.iterate s xb (b.len 0)) _).hom ≫
        listObj A (K :: List.iterate s xb (b.len 0)) ◁
          (contractLeg (bentPairing (e L l))
              (turnList A (K' := L :: k :: E :: (List.iterate s xc (c.len 0) ++ [e']))
                (k :: E :: (List.iterate s xc (c.len 0) ++ [e'])) [L] rfl rfl δ) ▷ _ ≫
            (appIso A (k :: E :: (List.iterate s xc (c.len 0) ++ [e'])) _).inv) ≫
        (appIso A (K :: List.iterate s xb (b.len 0)) _).inv) ≫
      (castIso A h₂).hom ≫ A K ◁ ((appIso A _ _).hom ≫
        listObj A (List.iterate s xb (b.len 0)) ◁ A k ◁ A E ◁ (appIso A _ _).hom) ≫
      besideValue A s z v e b c a K xb k E xc e' w) ≫
      (α_ (b.block s z xb).1 (c.block s z xc).1 (a.block s z w).1).inv ≫
        ((b.block s z xb).2.β (c.block s z xc).1).hom ▷ (a.block s z w).1 ≫
        (α_ _ _ _).hom := by
  rw [besideValue_eq, besideValue_eq]
  exact merged_branches A e (b.block s z xb) (c.block s z xc) K k L l E e' _ _ _ _ _ _ φ δ h₁ h₂

end TreeShape

end ShortProofs.TuraevViroExtended
