import Canon.Lemmas.StatementNotions.WebsterWilliamson.FunctorFiltrations

/-!
# Uniqueness of filtrations

A filtration of an object of a triangulated category is determined by the object if there are no
maps from its steps to the later quotients.

## Main definitions

* `WebsterWilliamson.SpectralObject.IsOrthogonal`: no maps from the steps of a filtration
  to the later quotients of another one.

## Main results

* `WebsterWilliamson.SpectralObject.IsOrthogonal.exists_hom`: maps of filtered objects.
* `WebsterWilliamson.SpectralObject.nonempty_iso`: uniqueness.
-/

open CategoryTheory Limits Pretriangulated ComposableArrows Triangulated

noncomputable section

namespace WebsterWilliamson.SpectralObject

variable {C : Type*} [Category* C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

section Orthogonal

variable {ι : Type*} [Preorder ι] [BoundedOrder ι]

/-- There are no maps from the steps of the filtration `W` to the later quotients of the filtration
`W'`, and none from the shifted steps. -/
structure IsOrthogonal (W W' : SpectralObject C ι) : Prop where
  eq_zero {i j k : ι} (h : i ≤ j) (h' : j ≤ k)
    (f : W.quotient (bot_le : ⊥ ≤ i) ⟶ W'.quotient h') : f = 0
  shift_eq_zero {i j k : ι} (h : i ≤ j) (h' : j ≤ k)
    (f : (W.quotient (bot_le : ⊥ ≤ i))⟦(1 : ℤ)⟧ ⟶ W'.quotient h') : f = 0

/-- The step `i` is mapped to the object. -/
private abbrev toTop (i : ι) : step i ⟶ step (⊤ : ι) := homMk₁ (𝟙 _) (homOfLE le_top) rfl

variable {W W' : SpectralObject C ι}

omit [BoundedOrder ι] in
private theorem map_eq (W : SpectralObject C ι) {D D' : ComposableArrows ι 1} (x y : D ⟶ D') :
    W.ω₁.map x = W.ω₁.map y := congrArg _ (Subsingleton.elim _ _)

namespace IsOrthogonal

variable (h : IsOrthogonal W W')
include h

/-- Maps from a step to a later step are determined by the object. -/
private theorem step_ext {i j : ι} (hij : i ≤ j) {a b : W.ω₁.obj (step i) ⟶ W'.ω₁.obj (step j)}
    (hab : a ≫ W'.ω₁.map (toTop j) = b ≫ W'.ω₁.map (toTop j)) : a = b := by
  have h1 : (a - b) ≫ W'.ω₁.map (toTop j) = 0 := by rw [Preadditive.sub_comp, hab, sub_self]
  obtain ⟨g, hg⟩ := Triangle.coyoneda_exact₁ _ (W'.triangle_distinguished
    (homOfLE (bot_le : ⊥ ≤ j)) (homOfLE (le_top : j ≤ ⊤))) ((shiftFunctor C (1 : ℤ)).map (a - b))
      ((Functor.map_comp _ _ _).symm.trans ((congrArg _ h1).trans (Functor.map_zero _ _ _)))
  exact sub_eq_zero.1 ((shiftFunctor C (1 : ℤ)).map_injective (hg.trans
    ((congrArg (· ≫ _) (h.shift_eq_zero hij le_top g)).trans
      (zero_comp.trans (Functor.map_zero _ _ _).symm))))

omit h in
/-- The quotients of the zero object are zero. -/
theorem isZero_quotient (h : IsOrthogonal W W)
    (h₀ : IsZero (W.quotient (bot_le : (⊥ : ι) ≤ ⊤))) {i j : ι} (hij : i ≤ j) :
    IsZero (W.quotient hij) := by
  have h1 (i : ι) : IsZero (W.ω₁.obj (step i)) :=
    (IsZero.iff_id_eq_zero _).2 (h.step_ext le_rfl (h₀.eq_of_tgt _ _))
  exact Triangle.isZero₃_of_isZero₁₂ _ (W.triangle_distinguished (homOfLE (bot_le : ⊥ ≤ i))
    (homOfLE hij)) (h1 i) (h1 j)

/-- Maps of filtered objects are determined by the object. -/
theorem hom_ext {α β : W ⟶ W'} (hαβ : α.hom.app (mk₁ (homOfLE (bot_le : (⊥ : ι) ≤ ⊤))) =
    β.hom.app (mk₁ (homOfLE bot_le))) : α = β :=
  (existsUnique_hom (fun _ _ _ ↦ h.shift_eq_zero)
    { app i := β.hom.app (step i), naturality _ _ _ := β.hom.naturality _ }).unique
      (fun i ↦ h.step_ext le_rfl (by rw [← α.hom.naturality, ← β.hom.naturality, hαβ])) fun _ ↦ rfl

/-- **A map of objects** is a map of filtered objects. -/
theorem exists_hom (f : W.ω₁.obj (mk₁ (homOfLE (bot_le : (⊥ : ι) ≤ ⊤))) ⟶
      W'.ω₁.obj (mk₁ (homOfLE bot_le))) :
    ∃ α : W ⟶ W', α.hom.app (mk₁ (homOfLE bot_le)) = f := by
  have hu (i : ι) : ∃ u : W.ω₁.obj (step i) ⟶ W'.ω₁.obj (step i),
      u ≫ W'.ω₁.map (toTop i) = W.ω₁.map (toTop i) ≫ f := by
    obtain ⟨u, hu⟩ := Triangle.coyoneda_exact₂ _ (W'.triangle_distinguished
      (homOfLE (bot_le : ⊥ ≤ i)) (homOfLE (le_top : i ≤ ⊤))) (W.ω₁.map (toTop i) ≫ f)
        (h.eq_zero le_rfl le_top _)
    exact ⟨u, hu.symm⟩
  choose u hu using hu
  have hu' {i j : ι} (x : step i ⟶ step j) : W.ω₁.map x ≫ u j = u i ≫ W'.ω₁.map x :=
    h.step_ext (i := i) (j := j) (leOfHom (x.app 1)) <| by
      rw [Category.assoc, Category.assoc, hu, ← Functor.map_comp, map_eq W' (x ≫ toTop j) (toTop i),
        hu, map_eq W (toTop i) (x ≫ toTop j), Functor.map_comp, Category.assoc]
  obtain ⟨α, hα, -⟩ := existsUnique_hom (fun _ _ _ ↦ h.shift_eq_zero)
    { app := u, naturality _ _ _ := hu' _ }
  have h1 := hu ⊤
  rw [map_eq W (toTop ⊤) (𝟙 _), map_eq W' (toTop ⊤) (𝟙 _), W.ω₁.map_id, W'.ω₁.map_id] at h1
  exact ⟨α, (hα ⊤).trans ((Category.comp_id _).symm.trans (h1.trans (Category.id_comp _)))⟩

end IsOrthogonal

/-- **Uniqueness of filtrations**: isomorphic objects have isomorphic filtrations if there are no
maps from the steps to the later quotients. -/
theorem nonempty_iso (h₁ : IsOrthogonal W W) (h₂ : IsOrthogonal W W') (h₃ : IsOrthogonal W' W)
    (h₄ : IsOrthogonal W' W')
    (e : W.quotient (bot_le : (⊥ : ι) ≤ ⊤) ≅ W'.quotient (bot_le : (⊥ : ι) ≤ ⊤)) :
    Nonempty (W ≅ W') := by
  obtain ⟨α, hα⟩ := h₂.exists_hom e.hom
  obtain ⟨β, hβ⟩ := h₃.exists_hom e.inv
  exact ⟨⟨α, β, h₁.hom_ext ((congrArg₂ (· ≫ ·) hα hβ).trans e.hom_inv_id),
    h₄.hom_ext ((congrArg₂ (· ≫ ·) hβ hα).trans e.inv_hom_id)⟩⟩

end Orthogonal

section Graded

private theorem isZero_quotient {ι : Type*} [Preorder ι] (W : SpectralObject C ι) {i : ι}
    (h : i ≤ i) : IsZero (W.quotient h) :=
  Triangle.isZero₃_of_isIso₁ _ (W.triangle_distinguished (𝟙 i) (𝟙 i))
    (inferInstanceAs (IsIso (W.ω₁.map (twoδ₂Toδ₁ (𝟙 i) (𝟙 i) _ rfl))))

variable (W : SpectralObject C EInt) {a b : ℤ}
  (ha : ∀ i ≤ a, IsZero (W.quotient (bot_le : ⊥ ≤ (i : EInt))))
  (hb : ∀ i ≥ b, IsZero (W.quotient (le_top : (i : EInt) ≤ ⊤))) {P : C → Prop}
  (h₀ : ∀ X, IsZero X → P X) (h₂ : ∀ T ∈ distTriang C, P T.obj₁ → P T.obj₃ → P T.obj₂)

include h₀ h₂ in
private theorem quotient_coe_coe {j k : ℤ} (h : (j : EInt) ≤ k)
    (hP : ∀ l : ℤ, j < l → l ≤ k → P (W.graded l)) : P (W.quotient h) := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, k - j = n := ⟨(k - j).toNat, by
    have := WithBotTop.coe_le_coe.1 h
    lia⟩
  induction n generalizing k with
  | zero =>
    obtain rfl : k = j := by lia
    exact h₀ _ (isZero_quotient W h)
  | succ n ih =>
    exact h₂ _ (W.triangle_distinguished (homOfLE (WithBotTop.coe_le_coe.2 (by lia : j ≤ k - 1)))
      (homOfLE (WithBotTop.coe_le_coe.2 (sub_one_lt k).le)))
      (ih _ (fun l h h' ↦ hP l h (by lia)) (by lia)) (hP k (by lia) le_rfl)

include ha hb h₀ h₂ in
/-- **Dévissage**: the quotients of a finite filtration have a property of the graded pieces if it
holds for extensions. -/
theorem prop_quotient {j k : EInt} (h : j ≤ k)
    (hP : ∀ l : ℤ, j < l → l ≤ k → P (W.graded l)) : P (W.quotient h) := by
  have h1 {j : ℤ} {k : EInt} (h : (j : EInt) ≤ k)
      (hP : ∀ l : ℤ, (j : EInt) < l → l ≤ k → P (W.graded l)) : P (W.quotient h) := by
    induction k using WithBotTop.rec with
    | bot => exact (WithBotTop.coe_ne_bot j (le_bot_iff.1 h)).elim
    | coe k =>
      exact quotient_coe_coe W h₀ h₂ h fun l hl hl' ↦
        hP l (WithBotTop.coe_lt_coe.2 hl) (WithBotTop.coe_le_coe.2 hl')
    | top =>
      exact h₂ _ (W.triangle_distinguished (homOfLE (WithBotTop.coe_le_coe.2 (le_max_left j b)))
        (homOfLE le_top)) (quotient_coe_coe W h₀ h₂ _ fun l hl _ ↦
          hP l (WithBotTop.coe_lt_coe.2 hl) le_top) (h₀ _ (hb _ (le_max_right j b)))
  induction j using WithBotTop.rec with
  | bot =>
    have h2 {i : ℤ} (hi : i ≤ a) (hk : (i : EInt) ≤ k) : P (W.quotient h) :=
      h₂ _ (W.triangle_distinguished (homOfLE (bot_le : ⊥ ≤ (i : EInt))) (homOfLE hk))
        (h₀ _ (ha i hi)) (h1 hk fun l hl hl' ↦ hP l (bot_le.trans_lt hl) hl')
    induction k using WithBotTop.rec with
    | bot => exact h₀ _ (isZero_quotient W h)
    | coe k => exact h2 (min_le_left a k) (WithBotTop.coe_le_coe.2 (min_le_right a k))
    | top => exact h2 le_rfl le_top
  | coe j => exact h1 h hP
  | top =>
    obtain rfl := top_le_iff.1 h
    exact h₀ _ (isZero_quotient W h)

omit W in
/-- Finite filtrations are orthogonal if their graded pieces are. -/
theorem isOrthogonal_of_graded {W W' : SpectralObject C EInt}
    (hW : ∃ a b : ℤ, (∀ i ≤ a, IsZero (W.quotient (bot_le : ⊥ ≤ (i : EInt)))) ∧
      ∀ i ≥ b, IsZero (W.quotient (le_top : (i : EInt) ≤ ⊤)))
    (hW' : ∃ a b : ℤ, (∀ i ≤ a, IsZero (W'.quotient (bot_le : ⊥ ≤ (i : EInt)))) ∧
      ∀ i ≥ b, IsZero (W'.quotient (le_top : (i : EInt) ≤ ⊤)))
    (h : ∀ i j, i < j → ∀ f : W.graded i ⟶ W'.graded j, f = 0)
    (h' : ∀ i j, i < j → ∀ f : (W.graded i)⟦(1 : ℤ)⟧ ⟶ W'.graded j, f = 0) :
    IsOrthogonal W W' := by
  obtain ⟨a, b, ha, hb⟩ := hW
  obtain ⟨a', b', ha', hb'⟩ := hW'
  have key {A : C} {i j k : EInt} (hij : i ≤ j) (hjk : j ≤ k)
      (hA : ∀ l : ℤ, i < l → ∀ f : A ⟶ W'.graded l, f = 0) : ∀ f : A ⟶ W'.quotient hjk, f = 0 :=
    prop_quotient W' ha' hb' (P := fun Y ↦ ∀ f : A ⟶ Y, f = 0) (fun _ hY f ↦ hY.eq_of_tgt f 0)
      (fun T hT h₁ h₃ f ↦ by
        obtain ⟨g, hg⟩ := Triangle.coyoneda_exact₂ T hT f (h₃ _)
        rw [hg, h₁ g, zero_comp]) hjk fun l hl _ ↦ hA l (hij.trans_lt hl)
  refine ⟨fun {i j k} hij hjk ↦ ?_, fun {i j k} hij hjk ↦ ?_⟩
  · refine prop_quotient W ha hb (P := fun X ↦ ∀ f : X ⟶ W'.quotient hjk, f = 0)
      (fun _ hX f ↦ hX.eq_of_src f 0) (fun T hT h₁ h₃ f ↦ ?_) bot_le fun l _ hl ↦
        key hij hjk fun l' hl' ↦ h l l' (WithBotTop.coe_lt_coe.1 (hl.trans_lt hl'))
    obtain ⟨g, hg⟩ := Triangle.yoneda_exact₂ T hT f (h₁ _)
    rw [hg, h₃ g, comp_zero]
  · refine prop_quotient W ha hb (P := fun X ↦ ∀ f : X⟦(1 : ℤ)⟧ ⟶ W'.quotient hjk, f = 0)
      (fun _ hX f ↦ ((shiftFunctor C (1 : ℤ)).map_isZero hX).eq_of_src f 0)
      (fun T hT h₁ h₃ f ↦ ?_) bot_le fun l _ hl ↦
        key hij hjk fun l' hl' ↦ h' l l' (WithBotTop.coe_lt_coe.1 (hl.trans_lt hl'))
    obtain ⟨g, hg⟩ := Triangle.yoneda_exact₂ _ (Triangle.shift_distinguished T hT 1) f (h₁ _)
    exact hg.trans ((congrArg (_ ≫ ·) (h₃ g)).trans comp_zero)

end Graded

end WebsterWilliamson.SpectralObject
