import Canon.Lemmas.MainEquivalence.Reducible.CouniversalImages
import Canon.Lemmas.MainEquivalence.Reducible.TelescopeValues

/-!
# Telescopes under monoidal functors

A braided functor takes the products of labels with the powers of an object to products of labels
with powers, with the permutations of the factors and the labels that move.  So an exact functor
that comes from a braided functor takes a telescope of products with moving labels to such a
telescope.

## Main definitions and results

* `SatakeTheory.MainEquivalence.IsInvariantSum.of_iso`: sums of invariants of isomorphic objects.
* `SatakeTheory.MainEquivalence.productImage`: products of labels are images of products.
* `SatakeTheory.MainEquivalence.moveLabels_productImage`: this keeps labels that move.
* `SatakeTheory.MainEquivalence.LabelTelescope.exists_hasImage`: images of telescopes.
-/

noncomputable section

universe w v' v u' u

open CategoryTheory Limits MonoidalCategory Pretriangulated BraidRep Functor.LaxMonoidal
  Functor.OplaxMonoidal MainEquivalence SatakeTheory.CoarseFunctor

namespace SatakeTheory.MainEquivalence

section Sums

variable {A I : Type*} [Category* A] {H : I → Type*} {G G' : I → A}
  {m : ∀ i, H i → (G i ⟶ G i)} {m' : ∀ i, H i → (G' i ⟶ G' i)} {b : A} {ω : ∀ i, G i ⟶ b}

/-- Sums of invariants of isomorphic objects with actions. -/
theorem IsInvariantSum.of_iso (h : IsInvariantSum m ω) (e : ∀ i, G' i ≅ G i)
    (he : ∀ i σ, m' i σ ≫ (e i).hom = (e i).hom ≫ m i σ) :
    IsInvariantSum m' fun i => (e i).hom ≫ ω i := by
  refine ⟨fun i σ => by rw [reassoc_of% he, h.1], fun X x hx => ?_⟩
  have key (φ : b ⟶ X) : (∀ i, ω i ≫ φ = (e i).inv ≫ x i) ↔ ∀ i, ((e i).hom ≫ ω i) ≫ φ = x i :=
    forall_congr' fun i => by rw [Iso.eq_inv_comp, Category.assoc]
  obtain ⟨φ, hφ, hu⟩ := h.2 (fun i => (e i).inv ≫ x i) fun i σ => by
    have h' : m i σ ≫ (e i).inv = (e i).inv ≫ m' i σ := by
      rw [Iso.comp_inv_eq, Category.assoc, he, Iso.inv_hom_id_assoc]
    rw [reassoc_of% h', hx]
  exact ⟨φ, (key φ).1 hφ, fun ψ hψ => hu ψ ((key ψ).2 hψ)⟩

end Sums

section Natural

variable {𝒟 𝒞 : Type*} [Category* 𝒟] [MonoidalCategory 𝒟] [Category* 𝒞] [MonoidalCategory 𝒞]
  {Ψ : 𝒟 ⥤ 𝒞} [Ψ.OplaxMonoidal] {J : 𝒟} {C : 𝒞} (ι : Ψ.obj J ⟶ C) (n : ℕ)

/-- A label that moves is natural in the other label. -/
theorem moveLabel_naturality {K K' : 𝒟} (g : K ⟶ K') :
    (labelProducts Ψ C n).map (g ▷ J) ≫ moveLabel ι n K' =
      moveLabel ι n K ≫ (labelProducts Ψ C (n + 1)).map g := by
  change Ψ.map (g ▷ J) ▷ _ ≫ (δ Ψ K' J ≫ Ψ.obj K' ◁ ι) ▷ _ ≫ _ =
    ((δ Ψ K J ≫ Ψ.obj K ◁ ι) ▷ _ ≫ _) ≫ Ψ.map g ▷ (C ⊗ tensorPow C n)
  rw [Category.assoc, ← associator_naturality_left, ← comp_whiskerRight_assoc,
    ← comp_whiskerRight_assoc, Category.assoc, whisker_exchange, δ_natural_left_assoc]

/-- Labels that move are natural in the other label. -/
theorem moveLabels_naturality {K K' : 𝒟} (g : K ⟶ K') (e : ℕ) :
    (labelProducts Ψ C n).map (g ▷ tensorPow J e) ≫ moveLabels ι n e K' =
      moveLabels ι n e K ≫ (labelProducts Ψ C (n + e)).map g := by
  induction e generalizing K K' with
  | zero =>
    exact ((labelProducts Ψ C n).map_comp _ _).symm.trans ((congrArg (labelProducts Ψ C n).map
      (rightUnitor_naturality g)).trans ((labelProducts Ψ C n).map_comp _ _))
  | succ e ih =>
    have h : (labelProducts Ψ C n).map (α_ K J (tensorPow J e)).inv ≫ _ = _ :=
      ((labelProducts Ψ C n).map_comp _ _).symm.trans ((congrArg (labelProducts Ψ C n).map
        (associator_inv_naturality_left g J (tensorPow J e)).symm).trans
          ((labelProducts Ψ C n).map_comp _ _))
    exact ((CommSq.mk h).horiz_comp ((CommSq.mk (ih (g ▷ J)).symm).horiz_comp
      (CommSq.mk (moveLabel_naturality ι (n + e) g).symm))).w.symm

/-- Powers of an isomorphism. -/
theorem isIso_tensorPowMap {X Y : 𝒞} (f : X ⟶ Y) [IsIso f] : ∀ n, IsIso (tensorPowMap f n)
  | 0 => inferInstanceAs (IsIso (𝟙 _))
  | n + 1 => have := isIso_tensorPowMap f n; inferInstanceAs (IsIso (f ⊗ₘ tensorPowMap f n))

end Natural

section Images

variable {𝒟₀ 𝒟 𝒞₀ 𝒞 : Type*} [Category* 𝒟₀] [Category* 𝒟] [Category* 𝒞₀] [MonoidalCategory 𝒞₀]
  [Category* 𝒞] [MonoidalCategory 𝒞] {Ψ₀ : 𝒟₀ ⥤ 𝒞₀} {Ψ : 𝒟 ⥤ 𝒞} {C₀ : 𝒞₀} {C : 𝒞} {B : 𝒞₀ ⥤ 𝒞}
  {Λ : 𝒟₀ ⥤ 𝒟} (θ : Ψ₀ ⋙ B ≅ Λ ⋙ Ψ) (c : B.obj C₀ ≅ C) (n : ℕ)

section Monoidal

variable [B.Monoidal]

/-- **Products of labels are images** of products of labels. -/
def productImage (K : 𝒟₀) :
    (labelProducts Ψ C n).obj (Λ.obj K) ⟶ B.obj ((labelProducts Ψ₀ C₀ n).obj K) :=
  (θ.inv.app K ⊗ₘ (tensorPowMap c.inv n ≫ (tensorPowIso B C₀ n).hom)) ≫ μ B _ _

instance (K : 𝒟₀) : IsIso (productImage θ c n K) :=
  have := isIso_tensorPowMap c.inv n
  inferInstanceAs (IsIso ((θ.inv.app K ⊗ₘ (_ ≫ (tensorPowIso B C₀ n).hom)) ≫ μ B _ _))

theorem productImage_naturality {K K' : 𝒟₀} (f : K ⟶ K') :
    (labelProducts Ψ C n).map (Λ.map f) ≫ productImage θ c n K' =
      productImage θ c n K ≫ B.map ((labelProducts Ψ₀ C₀ n).map f) := by
  have h := θ.inv.naturality f
  dsimp at h
  dsimp [productImage]
  rw [Category.assoc, ← μ_natural_left, ← tensorHom_id, ← tensorHom_id,
    tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc, h, Category.id_comp,
    Category.comp_id]

end Monoidal

/-- Images of products, with the permutations of the factors. -/
theorem permPow_comp_productImage [SymmetricCategory 𝒞₀] [SymmetricCategory 𝒞] [B.Braided] (K : 𝒟₀)
    (σ : Equiv.Perm (Fin n)) : Ψ.obj (Λ.obj K) ◁ (permPow C n σ).hom ≫ productImage θ c n K =
      productImage θ c n K ≫ B.map (Ψ₀.obj K ◁ (permPow C₀ n σ).hom) := by
  have h : (permPow C n σ).hom ≫ tensorPowMap c.inv n ≫ (tensorPowIso B C₀ n).hom =
      (tensorPowMap c.inv n ≫ (tensorPowIso B C₀ n).hom) ≫ B.map (permPow C₀ n σ).hom := by
    rw [reassoc_of% permPow_naturality, permPow_comp_tensorPowIso, Category.assoc]
  dsimp [productImage]
  rw [Category.assoc, ← μ_natural_right, ← id_tensorHom, ← id_tensorHom,
    tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc, h, Category.id_comp]
  exact congrArg (fun p => (p ⊗ₘ _) ≫ _) (Category.comp_id _).symm

end Images

section Moves

/-- Squares for a composition. -/
private theorem comp_eq_of_steps {𝒞 : Type*} [Category* 𝒞]
    {X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ Y₁ Y₂ Y₃ Y₄ : 𝒞} {a₁ : X₁ ⟶ X₂} {b₁ : X₂ ⟶ X₃} {a₂ : X₁ ⟶ X₄}
    {a₃ : X₄ ⟶ X₅} {b₂ : X₅ ⟶ X₃} {m₁ : X₃ ⟶ X₆} {m₂ : X₅ ⟶ X₇} {d : X₇ ⟶ X₆} {l : X₆ ⟶ X₈}
    {p₁ : X₈ ⟶ Y₁} {p₂ : X₇ ⟶ Y₂} {q : Y₂ ⟶ Y₁} {p₃ : X₄ ⟶ Y₃} {r : Y₃ ⟶ Y₂} {p₄ : X₁ ⟶ Y₄}
    {t : Y₄ ⟶ Y₃} (h₁ : a₁ ≫ b₁ = a₂ ≫ a₃ ≫ b₂) (h₂ : b₂ ≫ m₁ = m₂ ≫ d)
    (h₃ : d ≫ l ≫ p₁ = p₂ ≫ q) (h₄ : a₃ ≫ m₂ ≫ p₂ = p₃ ≫ r) (h₅ : a₂ ≫ p₃ = p₄ ≫ t) :
    a₁ ≫ (b₁ ≫ m₁ ≫ l) ≫ p₁ = p₄ ≫ t ≫ r ≫ q := by
  simp only [Category.assoc]
  rw [reassoc_of% h₁, reassoc_of% h₂, h₃, reassoc_of% h₄, reassoc_of% h₅]

private theorem map_comp_eq {𝒞 𝒟 : Type*} [Category* 𝒞] [Category* 𝒟] {F : 𝒞 ⥤ 𝒟}
    {X Y Y' Z Z' : 𝒞} {f : X ⟶ Y} {g : Y ⟶ Z} {a : X ⟶ Y'} {b : Y' ⟶ Z'} {c : Z' ⟶ Z}
    (h : f ≫ g = a ≫ b ≫ c) : F.map f ≫ F.map g = F.map a ≫ F.map b ≫ F.map c := by
  rw [← F.map_comp, h, F.map_comp, F.map_comp]

variable {𝒟₀ 𝒟 : Type*} [Category* 𝒟₀] [MonoidalCategory 𝒟₀] [Category* 𝒟] [MonoidalCategory 𝒟]
  {Λ : 𝒟₀ ⥤ 𝒟} [Λ.Monoidal] {J₀ : 𝒟₀} {J : 𝒟}

/-- The image of a product of labels, for labels that move. -/
def imageVector (j : Λ.obj J₀ ≅ J) (e : ℕ) (K : 𝒟₀) :
    Λ.obj (K ⊗ tensorPow J₀ e) ⟶ Λ.obj K ⊗ tensorPow J e :=
  δ Λ _ _ ≫ Λ.obj K ◁ ((tensorPowIso Λ J₀ e).inv ≫ tensorPowMap j.hom e)

variable {j : Λ.obj J₀ ≅ J}

theorem imageVector_zero (K : 𝒟₀) :
    imageVector j 0 K ≫ (ρ_ (Λ.obj K)).hom = Λ.map (ρ_ K).hom := by
  have h : imageVector j 0 K = δ Λ K (𝟙_ 𝒟₀) ≫ Λ.obj K ◁ η Λ :=
    congrArg (fun g => δ Λ K (𝟙_ 𝒟₀) ≫ Λ.obj K ◁ g) (Category.comp_id _)
  rw [h]
  simp

theorem imageVector_succ (e : ℕ) (K : 𝒟₀) :
    imageVector j (e + 1) K ≫ (α_ (Λ.obj K) J (tensorPow J e)).inv =
      Λ.map (α_ K J₀ (tensorPow J₀ e)).inv ≫ imageVector j e (K ⊗ J₀) ≫
        (δ Λ K J₀ ≫ Λ.obj K ◁ j.hom) ▷ tensorPow J e := by
  have h : (tensorPowIso Λ J₀ (e + 1)).inv ≫ tensorPowMap j.hom (e + 1) =
      δ Λ J₀ (tensorPow J₀ e) ≫ (j.hom ⊗ₘ ((tensorPowIso Λ J₀ e).inv ≫ tensorPowMap j.hom e)) := by
    change (δ Λ J₀ (tensorPow J₀ e) ≫ Λ.obj J₀ ◁ (tensorPowIso Λ J₀ e).inv) ≫ (j.hom ⊗ₘ _) = _
    rw [← id_tensorHom, Category.assoc, tensorHom_comp_tensorHom, Category.id_comp]
  change (δ Λ K (J₀ ⊗ tensorPow J₀ e) ≫ Λ.obj K ◁ _) ≫ (α_ (Λ.obj K) J (tensorPow J e)).inv = _
  rw [h, imageVector]
  generalize (tensorPowIso Λ J₀ e).inv ≫ tensorPowMap j.hom e = p
  have h' := Functor.OplaxMonoidal.associativity_inv Λ K J₀ (tensorPow J₀ e)
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, Category.assoc,
    ← id_tensorHom (Λ.obj K) (_ ⊗ₘ _), associator_inv_naturality, reassoc_of% h', ← tensorHom_id,
    tensorHom_comp_tensorHom, id_tensorHom, Category.id_comp, Category.assoc, ← id_tensorHom _ p,
    ← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id]

variable {𝒞₀ 𝒞 : Type*} [Category* 𝒞₀] [MonoidalCategory 𝒞₀] [Category* 𝒞] [MonoidalCategory 𝒞]
  {Ψ₀ : 𝒟₀ ⥤ 𝒞₀} [Ψ₀.Monoidal] {Ψ : 𝒟 ⥤ 𝒞} [Ψ.Monoidal] {C₀ : 𝒞₀} {ι₀ : Ψ₀.obj J₀ ⟶ C₀} {C : 𝒞}
  {ι : Ψ.obj J ⟶ C} {B : 𝒞₀ ⥤ 𝒞} [B.Monoidal] (θ : Ψ₀ ⋙ B ≅ Λ ⋙ Ψ) [NatTrans.IsMonoidal θ.hom]
  {c : B.obj C₀ ≅ C} (hj : θ.hom.app J₀ ≫ Ψ.map j.hom ≫ ι = B.map ι₀ ≫ c.hom)

include hj

/-- Images of products, with a label that moves. -/
theorem moveLabel_productImage (n : ℕ) (K : 𝒟₀) :
    (labelProducts Ψ C n).map (δ Λ K J₀ ≫ Λ.obj K ◁ j.hom) ≫ moveLabel ι n (Λ.obj K) ≫
      productImage θ c (n + 1) K = productImage θ c n (K ⊗ J₀) ≫ B.map (moveLabel ι₀ n K) := by
  have h₁ : θ.inv.app J₀ ≫ B.map ι₀ = Ψ.map j.hom ≫ ι ≫ c.inv := by
    rw [← cancel_mono c.hom, Category.assoc, ← hj]
    simp
  have h₂ : θ.inv.app (K ⊗ J₀) ≫ B.map (δ Ψ₀ K J₀) =
      Ψ.map (δ Λ K J₀) ≫ δ Ψ _ _ ≫ (θ.inv.app K ⊗ₘ θ.inv.app J₀) ≫ μ B _ _ := by
    have h := NatTrans.IsMonoidal.tensor (τ := θ.hom) K J₀
    rw [← cancel_epi ((θ.hom.app K ⊗ₘ θ.hom.app J₀) ≫ μ Ψ _ _ ≫ Ψ.map (μ Λ _ _))]
    simp at h ⊢
    rw [← reassoc_of% h]
    simp
  have h₃ : θ.inv.app (K ⊗ J₀) ≫ B.map (δ Ψ₀ K J₀ ≫ Ψ₀.obj K ◁ ι₀) = Ψ.map (δ Λ K J₀ ≫
      Λ.obj K ◁ j.hom) ≫ δ Ψ _ _ ≫ (θ.inv.app K ⊗ₘ (ι ≫ c.inv)) ≫ μ B _ _ := by
    rw [B.map_comp, reassoc_of% h₂, ← μ_natural_right, ← id_tensorHom,
      tensorHom_comp_tensorHom_assoc, h₁, Ψ.map_comp, Category.assoc, ← δ_natural_right_assoc,
      ← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.id_comp, Category.comp_id]
  have h₄ : tensorPowMap c.inv (n + 1) ≫ (tensorPowIso B C₀ (n + 1)).hom =
      (c.inv ⊗ₘ (tensorPowMap c.inv n ≫ (tensorPowIso B C₀ n).hom)) ≫ μ B _ _ := by
    change (c.inv ⊗ₘ tensorPowMap c.inv n) ≫ B.obj C₀ ◁ (tensorPowIso B C₀ n).hom ≫ μ B _ _ = _
    rw [← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.comp_id]
  rw [productImage, productImage, h₄]
  generalize tensorPowMap c.inv n ≫ (tensorPowIso B C₀ n).hom = p
  dsimp [moveLabel]
  simp only [B.map_comp, Category.assoc]
  rw [← μ_natural_left_assoc]
  have h₅ : (θ.inv.app (K ⊗ J₀) ⊗ₘ p) ≫ B.map (δ Ψ₀ K J₀ ≫ Ψ₀.obj K ◁ ι₀) ▷ _ =
      (Ψ.map (δ Λ K J₀ ≫ Λ.obj K ◁ j.hom) ≫ δ Ψ _ _) ▷ _ ≫
        ((θ.inv.app K ⊗ₘ (ι ≫ c.inv)) ⊗ₘ p) ≫ μ B _ _ ▷ _ := by
    rw [← tensorHom_id, tensorHom_comp_tensorHom, h₃, Category.comp_id, ← tensorHom_id,
      ← tensorHom_id, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, Category.comp_id,
      Category.id_comp, Category.assoc]
  rw [reassoc_of% h₅, Functor.LaxMonoidal.associativity, associator_naturality_assoc]
  simp only [comp_whiskerRight, Category.assoc]
  congr 2
  rw [← id_tensorHom (Ψ.obj _), ← tensorHom_id, associator_naturality_assoc,
    tensorHom_comp_tensorHom_assoc, ← id_tensorHom (B.obj _), tensorHom_comp_tensorHom_assoc,
    tensorHom_comp_tensorHom_assoc]
  simp

/-- **Images of products, with labels that move.** -/
theorem moveLabels_productImage (n e : ℕ) (K : 𝒟₀) :
    (labelProducts Ψ C n).map (imageVector j e K) ≫ moveLabels ι n e (Λ.obj K) ≫
      productImage θ c (n + e) K =
        productImage θ c n (K ⊗ tensorPow J₀ e) ≫ B.map (moveLabels ι₀ n e K) := by
  induction e generalizing K with
  | zero =>
    exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ productImage θ c n K)
      (((labelProducts Ψ C n).map_comp _ _).symm.trans
        (congrArg (labelProducts Ψ C n).map (imageVector_zero K))))).trans
          (productImage_naturality θ c n (ρ_ K).hom)
  | succ e ih =>
    refine (comp_eq_of_steps (map_comp_eq (imageVector_succ e K)) (moveLabels_naturality ι n _ e)
      (moveLabel_productImage θ hj (n + e) K) (ih (K ⊗ J₀))
        (productImage_naturality θ c n _)).trans ?_
    rw [← B.map_comp, ← B.map_comp]
    rfl

end Moves

variable {𝒟₀ 𝒟 : Type*} [Category* 𝒟₀] [MonoidalCategory 𝒟₀] [Category* 𝒟] [MonoidalCategory 𝒟]
  {𝒞₀ 𝒞 : Type u} [Category.{v} 𝒞₀] [MonoidalCategory 𝒞₀] [SymmetricCategory 𝒞₀] [Category.{v} 𝒞]
  [MonoidalCategory 𝒞] [SymmetricCategory 𝒞] {Ψ₀ : 𝒟₀ ⥤ 𝒞₀} [Ψ₀.Monoidal] {Ψ : 𝒟 ⥤ 𝒞} [Ψ.Monoidal]
  {J₀ : 𝒟₀} {C₀ : 𝒞₀} {ι₀ : Ψ₀.obj J₀ ⟶ C₀} {J : 𝒟} {C : 𝒞} {ι : Ψ.obj J ⟶ C}
  {𝒯₀ 𝒯 : Type u'} [Category.{v'} 𝒯₀] [Preadditive 𝒯₀] [HasZeroObject 𝒯₀] [HasShift 𝒯₀ ℤ]
  [∀ n : ℤ, (shiftFunctor 𝒯₀ n).Additive] [Pretriangulated 𝒯₀] [HasCoproducts.{w} 𝒯₀]
  [Category.{v'} 𝒯] [Preadditive 𝒯] [HasZeroObject 𝒯] [HasShift 𝒯 ℤ]
  [∀ n : ℤ, (shiftFunctor 𝒯 n).Additive] [Pretriangulated 𝒯] [HasCoproducts.{w} 𝒯]
  {Q₀ : 𝒞₀ ⥤ 𝒯₀} {Q : 𝒞 ⥤ 𝒯} {A₀ : 𝒞₀} {A : 𝒞} (T₀ : LabelTelescope.{w} ι₀ Q₀ (Q₀.obj A₀))
  {B : 𝒞₀ ⥤ 𝒞} [B.Braided] {P : 𝒯₀ ⥤ 𝒯} (q : Q₀ ⋙ P ≅ B ⋙ Q) {Λ : 𝒟₀ ⥤ 𝒟} [Λ.Monoidal]
  {θ : Ψ₀ ⋙ B ≅ Λ ⋙ Ψ} [NatTrans.IsMonoidal θ.hom] {j : Λ.obj J₀ ≅ J} {c : B.obj C₀ ≅ C}
  (a : B.obj A₀ ≅ A)

/-- **Telescopes of products with moving labels under monoidal functors.** -/
theorem LabelTelescope.exists_hasImage [IsIdempotentComplete 𝒯₀]
    [HasColimitsOfShape (Discrete ℕ) 𝒯₀] (h𝒯 : ∀ n : ℕ, n ≠ 0 → ∀ X : 𝒯₀, IsIso (n • 𝟙 X))
    [P.CommShift ℤ] [P.IsTriangulated] [PreservesColimitsOfShape (Discrete ℕ) P]
    [PreservesColimitsOfShape (Discrete (ULift.{w} ℕ)) P]
    (hj : θ.hom.app J₀ ≫ Ψ.map j.hom ≫ ι = B.map ι₀ ≫ c.hom) :
    ∃ T : LabelTelescope.{w} ι Q (Q.obj A), T₀.HasImage q θ c a T := by
  have h₀ (m : ℕ) : IsInvariantSum (fun n (σ : (Equiv.Perm (Fin n))ᵐᵒᵖ) =>
      Q₀.map (Ψ₀.obj (T₀.label m) ◁ (permPow C₀ n σ.unop).hom)) (T₀.toPart m) :=
    ⟨fun n σ => (T₀.isInvariantSum m).1 n σ.unop, fun Z x hx =>
      (T₀.isInvariantSum m).2 x fun n σ => hx n (.op σ)⟩
  have hm (m n : ℕ) (σ τ : (Equiv.Perm (Fin n))ᵐᵒᵖ) :
      Q₀.map (Ψ₀.obj (T₀.label m) ◁ (permPow C₀ n (σ * τ).unop).hom) =
        Q₀.map (Ψ₀.obj (T₀.label m) ◁ (permPow C₀ n σ.unop).hom) ≫
          Q₀.map (Ψ₀.obj (T₀.label m) ◁ (permPow C₀ n τ.unop).hom) := by
    rw [MulOpposite.unop_mul, map_mul, ← Q₀.map_comp, ← MonoidalCategory.whiskerLeft_comp]
    rfl
  have (n : ℕ) : Finite (Equiv.Perm (Fin n))ᵐᵒᵖ := .of_equiv _ MulOpposite.opEquiv
  obtain ⟨x, y, hT, hx⟩ := T₀.exists_triangle
  obtain ⟨y', hT'⟩ := exists_telescope_functor hT P (q.app A₀ ≪≫ Q.mapIso a)
  let e (m n : ℕ) : Q.obj ((labelProducts Ψ C n).obj (Λ.obj (T₀.label m))) ≅
      P.obj (Q₀.obj ((labelProducts Ψ₀ C₀ n).obj (T₀.label m))) :=
    Q.mapIso (asIso (productImage θ c n (T₀.label m))) ≪≫ (q.app _).symm
  have he {m m' n n' : ℕ} {f : (labelProducts Ψ C n).obj (Λ.obj (T₀.label m)) ⟶
      (labelProducts Ψ C n').obj (Λ.obj (T₀.label m'))} {g : (labelProducts Ψ₀ C₀ n).obj
        (T₀.label m) ⟶ (labelProducts Ψ₀ C₀ n').obj (T₀.label m')}
      (h : f ≫ productImage θ c n' _ = productImage θ c n _ ≫ B.map g) :
      Q.map f ≫ (e m' n').hom = (e m n).hom ≫ P.map (Q₀.map g) := by
    have h' : Q.map (B.map g) ≫ q.inv.app _ = q.inv.app _ ≫ P.map (Q₀.map g) := q.inv.naturality g
    simp only [e, Iso.trans_hom, Functor.mapIso_hom, asIso_hom, Iso.symm_hom, Iso.app_inv,
      Category.assoc]
    rw [← Q.map_comp_assoc, h, Q.map_comp, Category.assoc, h']
  refine ⟨⟨fun m => Λ.obj (T₀.label m), fun m => P.obj (T₀.part m),
    fun m n => (e m n).hom ≫ P.map (T₀.toPart m n), fun m => ?_, fun m => P.map (T₀.step m),
    T₀.degree, fun m => Λ.map (T₀.vector m) ≫ imageVector j _ _, fun m n => ?_,
    fun m => P.map (T₀.proj m) ≫ q.hom.app A₀ ≫ Q.map a.hom, _, y', hT', fun m => ?_⟩,
    fun m => Iso.refl _, fun m n => ?_⟩
  · have h₂ := ((h₀ m).map (hm m) h𝒯 P).of_iso (m' := fun n (σ : (Equiv.Perm (Fin n))ᵐᵒᵖ) =>
      Q.map (Ψ.obj (Λ.obj (T₀.label m)) ◁ (permPow C n σ.unop).hom)) (e m) fun n σ =>
        he (permPow_comp_productImage θ c n _ _)
    exact ⟨fun n σ => h₂.1 n (.op σ), fun Z x hx => h₂.2 x fun n σ => hx n σ.unop⟩
  · have h₂ : ((labelProducts Ψ C n).map (Λ.map (T₀.vector m) ≫ imageVector j _ _) ≫
        moveLabels ι n T₀.degree _) ≫ productImage θ c (n + T₀.degree) _ = productImage θ c n _ ≫
          B.map ((labelProducts Ψ₀ C₀ n).map (T₀.vector m) ≫ moveLabels ι₀ n T₀.degree _) := by
      rw [Functor.map_comp, Category.assoc, Category.assoc, moveLabels_productImage θ hj,
        B.map_comp, ← Category.assoc, ← Category.assoc, productImage_naturality]
    rw [Category.assoc, ← P.map_comp, T₀.toPart_step, P.map_comp, ← Category.assoc, ← he h₂]
    simp
  · simp [← hx]
  · simp [e, productImage]

end SatakeTheory.MainEquivalence

end
