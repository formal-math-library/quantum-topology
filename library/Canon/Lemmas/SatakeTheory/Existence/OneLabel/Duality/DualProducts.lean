import Canon.Lemmas.SatakeTheory.Existence.Duals.TransposedHoms
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Duality.AssociatedSums

/-!
# Transposed products

Let a monoidal category have values on a composable family of spaces, with natural and associative
classes `μ^*(A ⊗ B) ⟶ A ⊠ B`.  On objects with transposed maps whose values are cell objects, the
transposes are classes `A ⊠ B ⟶ μ^*S` that are linear in the map `A ⊗ B ⟶ S`, and associated sums of
composites of maps give associated sums of composites of classes, up to constants that depend on the
spaces alone.

## Main results

* `SatakeTheory.ProductDuality.exists_dualProducts`
-/

noncomputable section

universe t t₁ w v v' u u'

open CategoryTheory Limits Abelian LanglandsSatake MonoidalCategory Filter

variable {V : Type u'} [Category.{v'} V] {M : V → Type u} [∀ P, Category.{v} (M P)]
  [∀ P, Abelian (M P)] [∀ P, HasExt.{w} (M P)] {Φ : PullbackSystem M} {E : ExternalSystem Φ}

namespace SatakeTheory.ProductDuality

open AssociatorSystem

variable {k : Type t} [Field k] [∀ P, Linear k (M P)]
  [∀ {P Q : V} (A : M P), ((E.ext P Q).obj A).Linear k]
  [∀ {P Q : V} (B : M Q), ((E.ext P Q).flip.obj B).Linear k]
  [∀ {P Q : V} (f : P ⟶ Q), (Φ.pull f).Linear k] [∀ P, EnoughInjectives (M P)]
  [∀ {Q P W : V} (g : Q ⟶ P) (f : P ⟶ W) (h : Q ⟶ W) (e : g ≫ f = h) (K : M W),
    IsIso ((Φ.compMap g f h e).app K)]
  [∀ (P : V) (K : M P), IsIso ((Φ.idMap P).app K)]
  [∀ {P U Q W : V} (f : P ⟶ U) (g : Q ⟶ W) (A : M U) (B : M W), IsIso (E.theta f g A B)]
  (N : AssociatorSystem E) [∀ {P Q R : V} (A : M P) (B : M Q) (C : M R), IsIso (N.assocM A B C)]
  (D : ProductDuality.{t, t₁} E k)

variable {𝒞 : Type*} [Category 𝒞] [MonoidalCategory 𝒞] [Preadditive 𝒞] [Linear k 𝒞] {I : Type*}
  {s : I → 𝒞} {Y : ℕ → ℕ → V}
  (μ : ∀ {a b c}, a ≤ b → b ≤ c → ((E.tensor.obj (Y b c)).obj (Y a b) ⟶ Y a c))
  (hμ : ∀ {a b c e} (hab : a ≤ b) (hbc : b ≤ c) (hce : c ≤ e),
    N.assocV (Y c e) (Y b c) (Y a b) ≫ E.tmap (𝟙 _) (μ hab hbc) ≫ μ (hab.trans hbc) hce =
      E.tmap (μ hbc hce) (𝟙 _) ≫ μ hab (hbc.trans hce))
  (L : 𝒞 → ∀ a b, M (Y a b)) (F : ∀ A B a b, (A ⟶ B) →ₗ[k] (L A a b ⟶ L B a b))
  (d : ℕ → ℕ → ℕ → ℕ)
  (Ψ : ∀ A B {a b c} (hab : a ≤ b) (hbc : b ≤ c),
    Ext ((Φ.pull (μ hab hbc)).obj (L (A ⊗ B) a c)) (((E.ext _ _).obj (L A b c)).obj (L B a b))
      (d a b c))

/-- **Transposed products**: natural and associative classes `μ^*(A ⊗ B) ⟶ A ⊠ B` have transposes
`A ⊠ B ⟶ μ^*S` for the maps `A ⊗ B ⟶ S`, and these are associated up to constants. -/
theorem exists_dualProducts (hY : ∀ {a b}, a ≤ b → D.good (Y a b))
    (hF : ∀ {A B C} (f : A ⟶ B) (g : B ⟶ C), ∀ᶠ n in atTop, ∀ a b, a + n ≤ b →
      F _ _ a b (f ≫ g) = F _ _ a b f ≫ F _ _ a b g)
    (hr : ∀ {A A'} (f : A ⟶ A') B, ∀ᶠ n in atTop, ∀ a b c (hab : a + n ≤ b) (hbc : b + n ≤ c),
      (Ext.mk₀ ((Φ.pull _).map (F _ _ a c (f ▷ B)))).comp
          (Ψ A' B (by omega : a ≤ b) (by omega : b ≤ c)) (zero_add _) =
        (Ψ A B _ _).comp (Ext.mk₀ (((E.ext _ _).map (F _ _ b c f)).app _)) (add_zero _))
    (hl : ∀ A {B B'} (f : B ⟶ B'), ∀ᶠ n in atTop, ∀ a b c (hab : a + n ≤ b) (hbc : b + n ≤ c),
      (Ext.mk₀ ((Φ.pull _).map (F _ _ a c (A ◁ f)))).comp
          (Ψ A B' (by omega : a ≤ b) (by omega : b ≤ c)) (zero_add _) =
        (Ψ A B _ _).comp (Ext.mk₀ (((E.ext _ _).obj _).map (F _ _ a b f))) (add_zero _))
    (hα : ∀ A B C, ∀ᶠ n in atTop, ∀ a b c e (hab : a + n ≤ b) (hbc : b + n ≤ c) (hce : c + n ≤ e)
      {l} (h : d a b e + d b c e = l) (h' : d a c e + d a b c = l),
      N.AreAssociated (hμ (by omega : a ≤ b) (by omega : b ≤ c) (by omega : c ≤ e))
        (firstComp h (Ψ A B _ _) (Ψ (A ⊗ B) C _ _)) (lastComp h' (Ψ B C _ _)
          ((Ext.mk₀ ((Φ.pull _).map (F _ _ a e (α_ A B C).hom))).comp (Ψ A (B ⊗ C) _ _)
            (zero_add _))))
    (hs : ∀ i, ∀ᶠ n in atTop, ∀ a b, a + n ≤ b → D.cell (L (s i) a b))
    (hq : ∀ i j l, ∀ᶠ n in atTop, ∀ a b c (hab : a + n ≤ b) (hbc : b + n ≤ c), ∀ q < d a b c,
      Subsingleton (Ext ((Φ.pull (μ (by omega : a ≤ b) (by omega : b ≤ c))).obj (L (s l) a c))
        (((E.ext _ _).obj (L (s i) b c)).obj (L (s j) a b)) q))
    (hi : ∀ i j l, ∀ᶠ n in atTop, ∀ a b c (hab : a + n ≤ b) (hbc : b + n ≤ c),
      Function.Injective fun g : s l ⟶ s i ⊗ s j => (Ext.mk₀ ((Φ.pull _).map (F _ _ a c g))).comp
        (Ψ (s i) (s j) (by omega : a ≤ b) (by omega : b ≤ c)) (zero_add _))
    (hH : HasTransposedHoms k s) :
    ∃ (χ : ∀ (i j l : I) {a b c} (hab : a ≤ b) (hbc : b ≤ c), (s i ⊗ s j ⟶ s l) →ₗ[k]
        Ext (((E.ext _ _).obj (L (s i) b c)).obj (L (s j) a b))
          ((Φ.pull (μ hab hbc)).obj (L (s l) a c)) (d a b c)) (r : ℕ → ℕ → ℕ → ℕ → kˣ),
      (∀ i j l, ∀ᶠ n in atTop, ∀ a b c (hab : a + n ≤ b) (hbc : b + n ≤ c),
        Function.Injective (χ i j l (by omega : a ≤ b) (by omega : b ≤ c))) ∧
      ∀ {i j g l : I} {κ κ' : Type} [Fintype κ] [Fintype κ'] (m : κ → I)
        (p : ∀ x, s i ⊗ s j ⟶ s (m x)) (q : ∀ x, s (m x) ⊗ s g ⟶ s l) (m' : κ' → I)
        (p' : ∀ x, s j ⊗ s g ⟶ s (m' x)) (q' : ∀ x, s i ⊗ s (m' x) ⟶ s l),
        ∑ x, p x ▷ s g ≫ q x = (α_ _ _ _).hom ≫ ∑ x, s i ◁ p' x ≫ q' x →
        ∀ᶠ n in atTop, ∀ a b c e (hab : a + n ≤ b) (hbc : b + n ≤ c) (hce : c + n ≤ e)
          {y} (h : d b c e + d a b e = y) (h' : d a b c + d a c e = y),
          N.AreDualAssociated (hμ (by omega : a ≤ b) (by omega : b ≤ c) (by omega : c ≤ e))
            (r a b c e • ∑ x, dualFirstComp h (χ i j (m x) _ _ (p x)) (χ (m x) g l _ _ (q x)))
            (∑ x, dualLastComp h' (χ j g (m' x) _ _ (p' x)) (χ i (m' x) l _ _ (q' x))) := by
  classical
  obtain ⟨star, hstar⟩ := hH
  let δ (i a b) (h : a ≤ b) (h' : D.cell (L (s i) a b)) := (D.nonempty_dual (hY h) h').some
  let η (i j l : I) {a b c} (hab : a ≤ b) (hbc : b ≤ c) : (s l ⟶ s i ⊗ s j) →ₗ[k]
      Ext ((Φ.pull (μ hab hbc)).obj (L (s l) a c)) (((E.ext _ _).obj (L (s i) b c)).obj
        (L (s j) a b)) (d a b c) :=
    { toFun g := (Ext.mk₀ ((Φ.pull _).map (F _ _ a c g))).comp (Ψ (s i) (s j) hab hbc) (zero_add _)
      map_add' f g := by simp [Functor.map_add, Ext.mk₀_add]
      map_smul' r g := by simp [Functor.map_smul, Ext.mk₀_smul] }
  let χ (i j l : I) {a b c} (hab : a ≤ b) (hbc : b ≤ c) : (s i ⊗ s j ⟶ s l) →ₗ[k]
      Ext (((E.ext _ _).obj (L (s i) b c)).obj (L (s j) a b))
        ((Φ.pull (μ hab hbc)).obj (L (s l) a c)) (d a b c) :=
    if h : D.cell (L (s i) b c) ∧ D.cell (L (s j) a b) ∧ D.cell (L (s l) a c) then
      D.transpose (hY hbc) (hY hab) h.1 h.2.1 (δ i b c hbc h.1) (δ j a b hab h.2.1)
        (δ l a c (hab.trans hbc) h.2.2) (μ hab hbc) ∘ₗ η i j l hab hbc ∘ₗ (star i j l).toLinearMap
    else 0
  have hχ {i j l : I} {a b c} (hab : a ≤ b) (hbc : b ≤ c) (h₁ : D.cell (L (s i) b c))
      (h₂ : D.cell (L (s j) a b)) (h₃ : D.cell (L (s l) a c)) (p : s i ⊗ s j ⟶ s l) :
      χ i j l hab hbc p = D.transpose (hY hbc) (hY hab) h₁ h₂ (δ i b c hbc h₁) (δ j a b hab h₂)
        (δ l a c (hab.trans hbc) h₃) (μ hab hbc) (η i j l hab hbc (star i j l p)) := by
    simp only [χ, dif_pos (And.intro h₁ (And.intro h₂ h₃))]
    rfl
  let r (a b c e : ℕ) : kˣ := if h : a ≤ b ∧ b ≤ c ∧ c ≤ e then
    Units.mk0 _ (exists_areDualAssociated N D (hY h.2.2) (hY h.2.1) (hY h.1)
      (hY (h.2.1.trans h.2.2)) (hY (h.1.trans h.2.1)) (hY (h.1.trans (h.2.1.trans h.2.2)))
        (hμ h.1 h.2.1 h.2.2)).choose_spec.1 else 1
  refine ⟨χ, r, ?_, ?_⟩
  · intro i j l
    filter_upwards [hs i, hs j, hs l, hi i j l] with n h₁ h₂ h₃ h₄ a b c hab hbc p p' e
    have h₅ := h₁ b c hbc
    have h₆ := h₂ a b hab
    have h₇ := h₃ a c (by omega)
    rw [hχ _ _ h₅ h₆ h₇, hχ _ _ h₅ h₆ h₇] at e
    exact (star i j l).injective (h₄ a b c hab hbc (((D.trans _).bijective_map _ _ _).1 e))
  · intro i j g l κ κ' _ _ m p q m' p' q' hpq
    have H := hstar m p q m' p' q' hpq
    filter_upwards [hα (s i) (s j) (s g), hs i, hs j, hs g, hs l,
      eventually_all.2 fun x => hs (m x), eventually_all.2 fun x => hs (m' x),
      eventually_all.2 fun x => hq i j (m x), eventually_all.2 fun x => hq j g (m' x),
      eventually_all.2 fun x => hr (star _ _ _ (p x)) (s g),
      eventually_all.2 fun x => hl (s i) (star _ _ _ (p' x)),
      eventually_all.2 fun x => hF (s i ◁ star _ _ _ (p' x) ≫ (α_ _ _ _).inv) (α_ _ _ _).hom,
      eventually_all.2 fun x => hF (star _ _ _ (q x)) (star _ _ _ (p x) ▷ s g),
      eventually_all.2 fun x => hF (star _ _ _ (q' x)) (s i ◁ star _ _ _ (p' x) ≫ (α_ _ _ _).inv)]
      with n h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂ h₁₃ h₁₄ a b c e hab hbc hce y h h'
    have hab' : a ≤ b := by omega
    have hbc' : b ≤ c := by omega
    have hce' : c ≤ e := by omega
    have K : N.AreAssociated (hμ hab' hbc' hce')
      (∑ x, firstComp ((add_comm _ _).trans h) (η i j (m x) hbc' hce' (star _ _ _ (p x)))
        (η (m x) g l hab' (hbc'.trans hce') (star _ _ _ (q x))))
      (∑ x, lastComp ((add_comm _ _).trans h')
        (η j g (m' x) hab' hbc' (star _ _ _ (p' x)))
        (η i (m' x) l (hab'.trans hbc') hce' (star _ _ _ (q' x)))) :=
      N.areAssociated_sum _ _ _ _ _ _ _ (h₁ a b c e hab hbc hce _ _)
      (fun x => F _ _ b e (star _ _ _ (p x))) (fun x => F _ _ a e (star _ _ _ (p x) ▷ s g))
      (fun x => F _ _ a e (star _ _ _ (q x))) (fun x => Ψ _ _ _ _)
      (fun x => h₁₀ x a b e hab (by omega))
      (fun x => F _ _ a c (star _ _ _ (p' x)))
      (fun x => F _ _ a e (s i ◁ star _ _ _ (p' x) ≫ (α_ _ _ _).inv))
      (fun x => F _ _ a e (star _ _ _ (q' x))) (fun x => Ψ _ _ _ _)
      (fun x => by
        have e₁ := h₁₂ x a e (by omega)
        rw [Category.assoc, Iso.inv_hom_id, Category.comp_id] at e₁
        rw [Ext.mk₀_comp_mk₀_assoc, ← Functor.map_comp, ← e₁]
        exact h₁₁ x a c e (by omega) hce) (by
        rw [← Finset.sum_congr rfl fun x _ => h₁₃ x a e (by omega),
          ← Finset.sum_congr rfl fun x _ => h₁₄ x a e (by omega), ← map_sum, ← map_sum]
        refine congrArg _ ((Iso.eq_comp_inv _).2 H |>.trans ?_)
        rw [Preadditive.sum_comp]
        simp only [Category.assoc])
    have c₁ := h₂ c e hce
    have c₂ := h₃ b c hbc
    have c₃ := h₄ a b hab
    have c₄ := h₅ a e (by omega)
    have c₅ (x) := h₆ x b e (by omega)
    have c₆ (x) := h₇ x a c (by omega)
    have K' := (exists_areDualAssociated N D (hY hce') (hY hbc') (hY hab') (hY (hbc'.trans hce'))
      (hY (hab'.trans hbc')) (hY (hab'.trans (hbc'.trans hce')))
        (hμ hab' hbc' hce')).choose_spec.2 c₁ c₂ c₃ c₄ (δ i c e hce' c₁) (δ j b c hbc' c₂)
          (δ g a b hab' c₃) (δ l a e (hab'.trans (hbc'.trans hce')) c₄) c₅ c₆
          (fun x => δ (m x) b e (hbc'.trans hce') (c₅ x))
          (fun x => δ (m' x) a c (hab'.trans hbc') (c₆ x)) _ h _ h'
          (fun x => η i j (m x) hbc' hce' (star _ _ _ (p x))) (fun x => h₈ x b c e hbc hce)
          (fun x => η (m x) g l hab' (hbc'.trans hce') (star _ _ _ (q x)))
          (fun x => η j g (m' x) hab' hbc' (star _ _ _ (p' x)))
          (fun x => h₉ x a b c hab hbc)
          (fun x => η i (m' x) l (hab'.trans hbc') hce' (star _ _ _ (q' x))) K
    simp only [hχ _ _ c₁ c₂ (c₅ _), hχ _ _ (c₅ _) c₃ c₄, hχ _ _ c₂ c₃ (c₆ _), hχ _ _ c₁ (c₆ _) c₄]
    simp only [r, dif_pos (And.intro hab' (And.intro hbc' hce'))]
    exact K'

end SatakeTheory.ProductDuality
