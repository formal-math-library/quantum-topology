import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.Roofs
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.SchemeProducts

/-!
# Products of values from parts of schemes

Let schemes that compose have parts on which the composition restricts.  If maps of products of
values are seen on the products of the parts, then products of values on the parts extend.

## Main results

* `SatakeTheory.SchemeProducts.nonempty_extend`, `SatakeTheory.SchemeProducts.nonempty_of_parts`:
  products of values on the whole schemes.
-/

noncomputable section

universe u v₂ u₂

open CategoryTheory Limits AlgebraicGeometry DerivedGeometry MonoidalCategory
open DerivedGeometry.Prestack (schemeDeRham)

namespace SatakeTheory

/-- Pairs of maps that restrict to parts. -/
theorem lift_comp_prodMap {𝒜 : Type*} [Category* 𝒜] [HasBinaryProducts 𝒜] {R₀ R P₀ P Q₀ Q : 𝒜}
    {j : R₀ ⟶ R} {i : P₀ ⟶ P} {l : Q₀ ⟶ Q} {x' : R₀ ⟶ P₀} {x : R ⟶ P} {y' : R₀ ⟶ Q₀} {y : R ⟶ Q}
    {d : R ⟶ P ⨯ Q} (h : x' ≫ i = j ≫ x) (h' : y' ≫ l = j ≫ y) (e : d ≫ prod.fst = x)
    (e' : d ≫ prod.snd = y) : prod.lift x' y' ≫ prod.map i l = j ≫ d := by
  subst e e'
  exact prod.hom_ext (by rw [Category.assoc, prod.map_fst, prod.lift_fst_assoc, h, Category.assoc])
    (by rw [Category.assoc, prod.map_snd, prod.lift_snd_assoc, h', Category.assoc])

section Roofs

variable {𝒜 ℬ : Type*} [Category* 𝒜] [Category* ℬ] (D : 𝒜 ⥤ ℬ) {P₀ P Q₀ Q R₀ R : 𝒜}

/-- The roof of a part. -/
@[reducible] def partRoof (i : P₀ ⟶ P) : Roof ℬ := ⟨D.obj P₀, D.obj P, D.obj P₀, D.map i, 𝟙 _⟩

variable {i : P₀ ⟶ P} {j : Q₀ ⟶ Q} {l : R₀ ⟶ R}

/-- A map that restricts to parts. -/
@[reducible] def partRoofMap (q₀ : P₀ ⟶ Q₀) (q : P ⟶ Q) (h : q₀ ≫ j = i ≫ q) :
    partRoof D i ⟶ partRoof D j where
  top := D.map q₀
  left := D.map q
  right := D.map q₀
  fst := by rw [← D.map_comp, ← D.map_comp, h]
  snd := by simp

/-- Composites of maps that restrict to parts. -/
theorem partRoofMap_comp {q₀ : P₀ ⟶ Q₀} {q : P ⟶ Q} (h : q₀ ≫ j = i ≫ q) {r₀ : Q₀ ⟶ R₀} {r : Q ⟶ R}
    (h' : r₀ ≫ l = j ≫ r) {t₀ : P₀ ⟶ R₀} {t : P ⟶ R} (e₀ : q₀ ≫ r₀ = t₀) (e : q ≫ r = t) (h'') :
    partRoofMap D q₀ q h ≫ partRoofMap D r₀ r h' = partRoofMap D t₀ t h'' := by
  subst e₀ e
  exact Roof.Hom.ext (D.map_comp _ _).symm (D.map_comp _ _).symm (D.map_comp _ _).symm

end Roofs

section Extends

variable {𝒜 ℬ : Type*} [Category* 𝒜] [Category* ℬ] {D : 𝒜 ⥤ ℬ} {𝒞 : ℬ → Type*}
  [∀ X, Category* (𝒞 X)] [∀ X, MonoidalCategory (𝒞 X)] {pull : ∀ {X Y : ℬ}, (X ⟶ Y) → 𝒞 Y ⥤ 𝒞 X}
  [∀ {X Y : ℬ} (f : X ⟶ Y), (pull f).Monoidal] (κ : PullbackComp pull)
  {P₀ P P₁' P₁ P₂' P₂ P₃' P₃ : 𝒜} {i : P₀ ⟶ P} {i₁ : P₁' ⟶ P₁} {i₂ : P₂' ⟶ P₂} {i₃ : P₃' ⟶ P₃}
  {A₁ : 𝒞 (D.obj P₁)} {A₂ : 𝒞 (D.obj P₂)} {A₃ : 𝒞 (D.obj P₃)} {B₁ : 𝒞 (D.obj P₁')}
  {B₂ : 𝒞 (D.obj P₂')} {B₃ : 𝒞 (D.obj P₃')} (θ₁ : (pull (D.map i₁)).obj A₁ ≅ (pull (𝟙 _)).obj B₁)
  (θ₂ : (pull (D.map i₂)).obj A₂ ≅ (pull (𝟙 _)).obj B₂)
  (θ₃ : (pull (D.map i₃)).obj A₃ ≅ (pull (𝟙 _)).obj B₃) {q₁' : P₀ ⟶ P₁'} {q₁ : P ⟶ P₁}
  {q₂' : P₀ ⟶ P₂'} {q₂ : P ⟶ P₂} {q₃' : P₀ ⟶ P₃'} {q₃ : P ⟶ P₃} (h₁ : q₁' ≫ i₁ = i ≫ q₁)
  (h₂ : q₂' ≫ i₂ = i ≫ q₂) (h₃ : q₃' ≫ i₃ = i ≫ q₃)

/-- Objects that restrict to parts. -/
@[reducible] def partSheaves : (partRoof D i₁).Objects pull := ⟨A₁, B₁, θ₁⟩

/-- A product restricts to one on parts. -/
def Extends (x : (pull (D.map q₁)).obj A₁ ⊗ (pull (D.map q₂)).obj A₂ ⟶ (pull (D.map q₃)).obj A₃)
    (y : (pull (D.map q₁')).obj B₁ ⊗ (pull (D.map q₂')).obj B₂ ⟶ (pull (D.map q₃')).obj B₃) :
    Prop :=
  Roof.Agree κ (X₁ := partSheaves θ₁) (X₂ := partSheaves θ₂) (X₃ := partSheaves θ₃)
    (partRoofMap D q₁' q₁ h₁) (partRoofMap D q₂' q₂ h₂) (partRoofMap D q₃' q₃ h₃) x y

variable {κ θ₁ θ₂ θ₃ h₁ h₂ h₃}
  {x : (pull (D.map q₁)).obj A₁ ⊗ (pull (D.map q₂)).obj A₂ ⟶ (pull (D.map q₃)).obj A₃}
  {y : (pull (D.map q₁')).obj B₁ ⊗ (pull (D.map q₂')).obj B₂ ⟶ (pull (D.map q₃')).obj B₃}

/-- Products that restrict to parts, followed by maps that do. -/
theorem Extends.comp_map (h : Extends κ θ₁ θ₂ θ₃ h₁ h₂ h₃ x y) {a : A₃ ⟶ A₃} {b : B₃ ⟶ B₃}
    (hab : (pull (D.map i₃)).map a ≫ θ₃.hom = θ₃.hom ≫ (pull (𝟙 _)).map b) :
    Extends κ θ₁ θ₂ θ₃ h₁ h₂ h₃ (x ≫ (pull _).map a) (y ≫ (pull _).map b) := by
  have e := Roof.Agree.comp_map (X₁ := partSheaves θ₁) (X₂ := partSheaves θ₂)
    (X₃ := partSheaves θ₃) h (𝟙 (partSheaves θ₁)) (𝟙 (partSheaves θ₂))
    (⟨a, b, hab⟩ : partSheaves θ₃ ⟶ partSheaves θ₃)
  simp only [CategoricalPullback.id_fst, CategoricalPullback.id_snd, CategoryTheory.Functor.map_id,
    id_tensorHom_id, Category.id_comp] at e
  exact e

/-- The restriction determines the product. -/
theorem Extends.unique (h : Extends κ θ₁ θ₂ θ₃ h₁ h₂ h₃ x y)
    (hi : Function.Bijective ((pull (D.map i)).map : ((pull (D.map q₁)).obj A₁ ⊗
      (pull (D.map q₂)).obj A₂ ⟶ (pull (D.map q₃)).obj A₃) → _)) {x'}
    (h' : Extends κ θ₁ θ₂ θ₃ h₁ h₂ h₃ x' y) : x = x' :=
  (Roof.existsUnique_agree (X₁ := partSheaves θ₁) (X₂ := partSheaves θ₂) (X₃ := partSheaves θ₃)
    (f₁ := partRoofMap D q₁' q₁ h₁) (f₂ := partRoofMap D q₂' q₂ h₂) (f₃ := partRoofMap D q₃' q₃ h₃)
    hi y).unique h h'

/-- The product determines the restriction. -/
theorem Extends.unique_restriction (h : Extends κ θ₁ θ₂ θ₃ h₁ h₂ h₃ x y)
    (hi : Function.Injective ((pull (𝟙 (D.obj P₀))).map : ((pull (D.map q₁')).obj B₁ ⊗
      (pull (D.map q₂')).obj B₂ ⟶ (pull (D.map q₃')).obj B₃) → _)) {y'}
    (h' : Extends κ θ₁ θ₂ θ₃ h₁ h₂ h₃ x y') : y = y' := by
  have e : _ = _ ≫ _ := h
  have e' : _ = _ ≫ _ := h'
  exact κ.injective_pullMul _ _ _ hi ((cancel_epi _).1 (e.symm.trans e'))

section Triple

variable [∀ X, Preadditive (𝒞 X)] [∀ {X Y : ℬ} (f : X ⟶ Y), (pull f).Additive]

variable (κ θ₁ θ₂ θ₃ h₁ h₂ h₃) in
/-- Additive families of products on parts extend. -/
theorem exists_addMonoidHom_extends
    (hi : Function.Bijective ((pull (D.map i)).map : ((pull (D.map q₁)).obj A₁ ⊗
      (pull (D.map q₂)).obj A₂ ⟶ (pull (D.map q₃)).obj A₃) → _)) {V : Type*} [AddCommGroup V]
    (φ : V →+ ((pull (D.map q₁')).obj B₁ ⊗ (pull (D.map q₂')).obj B₂ ⟶
      (pull (D.map q₃')).obj B₃)) :
    ∃ ψ : V →+ ((pull (D.map q₁)).obj A₁ ⊗ (pull (D.map q₂)).obj A₂ ⟶ (pull (D.map q₃)).obj A₃),
      ∀ v, Extends κ θ₁ θ₂ θ₃ h₁ h₂ h₃ (ψ v) (φ v) :=
  Roof.exists_addMonoidHom_agree (κ := κ) (X₁ := partSheaves θ₁) (X₂ := partSheaves θ₂)
    (X₃ := partSheaves θ₃) (f₁ := partRoofMap D q₁' q₁ h₁) (f₂ := partRoofMap D q₂' q₂ h₂)
    (f₃ := partRoofMap D q₃' q₃ h₃) hi φ

end Triple

end Extends

section Faces

variable {𝒜 ℬ : Type*} [Category* 𝒜] [Category* ℬ] {D : 𝒜 ⥤ ℬ} {𝒞 : ℬ → Type*}
  [∀ X, Category* (𝒞 X)] [∀ X, MonoidalCategory (𝒞 X)] {pull : ∀ {X Y : ℬ}, (X ⟶ Y) → 𝒞 Y ⥤ 𝒞 X}
  [∀ {X Y : ℬ} (f : X ⟶ Y), (pull f).Monoidal] {κ : PullbackComp pull}
  {R₀ R P₀ P P₁' P₁ P₂' P₂ P₃' P₃ : 𝒜} {j : R₀ ⟶ R} {i : P₀ ⟶ P} {i₁ : P₁' ⟶ P₁} {i₂ : P₂' ⟶ P₂}
  {i₃ : P₃' ⟶ P₃} {A₁ : 𝒞 (D.obj P₁)} {A₂ : 𝒞 (D.obj P₂)} {A₃ : 𝒞 (D.obj P₃)} {B₁ : 𝒞 (D.obj P₁')}
  {B₂ : 𝒞 (D.obj P₂')} {B₃ : 𝒞 (D.obj P₃')} {θ₁ : (pull (D.map i₁)).obj A₁ ≅ (pull (𝟙 _)).obj B₁}
  {θ₂ : (pull (D.map i₂)).obj A₂ ≅ (pull (𝟙 _)).obj B₂}
  {θ₃ : (pull (D.map i₃)).obj A₃ ≅ (pull (𝟙 _)).obj B₃} {q₁' : P₀ ⟶ P₁'} {q₁ : P ⟶ P₁}
  {q₂' : P₀ ⟶ P₂'} {q₂ : P ⟶ P₂} {q₃' : P₀ ⟶ P₃'} {q₃ : P ⟶ P₃} {h₁ : q₁' ≫ i₁ = i ≫ q₁}
  {h₂ : q₂' ≫ i₂ = i ≫ q₂} {h₃ : q₃' ≫ i₃ = i ≫ q₃}
  {x : (pull (D.map q₁)).obj A₁ ⊗ (pull (D.map q₂)).obj A₂ ⟶ (pull (D.map q₃)).obj A₃}
  {y : (pull (D.map q₁')).obj B₁ ⊗ (pull (D.map q₂')).obj B₂ ⟶ (pull (D.map q₃')).obj B₃}
  {r₁' : R₀ ⟶ P₁'} {r₁ : R ⟶ P₁} {r₂' : R₀ ⟶ P₂'} {r₂ : R ⟶ P₂} {r₃' : R₀ ⟶ P₃'} {r₃ : R ⟶ P₃}

/-- Pullbacks of products that restrict to parts. -/
theorem Extends.pullMul (h : Extends κ θ₁ θ₂ θ₃ h₁ h₂ h₃ x y) {d' : R₀ ⟶ P₀} {d : R ⟶ P}
    (hd : d' ≫ i = j ≫ d) (e₁' : d' ≫ q₁' = r₁') (e₁ : d ≫ q₁ = r₁) (e₂' : d' ≫ q₂' = r₂')
    (e₂ : d ≫ q₂ = r₂) (e₃' : d' ≫ q₃' = r₃') (e₃ : d ≫ q₃ = r₃) (t₁ : r₁' ≫ i₁ = j ≫ r₁)
    (t₂ : r₂' ≫ i₂ = j ≫ r₂) (t₃ : r₃' ≫ i₃ = j ≫ r₃) :
    Extends κ θ₁ θ₂ θ₃ t₁ t₂ t₃
      (κ.pullMul (map_comp_map D e₁) (map_comp_map D e₂) (map_comp_map D e₃) x)
      (κ.pullMul (map_comp_map D e₁') (map_comp_map D e₂') (map_comp_map D e₃') y) :=
  Roof.Agree.pullMul h (g := partRoofMap D d' d hd) (partRoofMap_comp D hd h₁ e₁' e₁ t₁)
    (partRoofMap_comp D hd h₂ e₂' e₂ t₂) (partRoofMap_comp D hd h₃ e₃' e₃ t₃)

end Faces

variable {k : Type u} [Field k] {𝒞 : Prestack k → Type u₂} [∀ X, Category.{v₂} (𝒞 X)]
  [∀ X, MonoidalCategory (𝒞 X)] [∀ X, Preadditive (𝒞 X)]
  {pull : ∀ {X Y : Prestack k}, (X ⟶ Y) → 𝒞 Y ⥤ 𝒞 X}
  [∀ {X Y : Prestack k} (f : X ⟶ Y), (pull f).Monoidal]
  [∀ {X Y : Prestack k} (f : X ⟶ Y), (pull f).Additive] {κ : PullbackComp pull}
  {Y₀ Y : ℕ → ℕ → Over (Spec (.of k))}
  {comp₀ : ∀ {a b c : ℕ}, a ≤ b → b ≤ c → (Y₀ b c ⨯ Y₀ a b ⟶ Y₀ a c)}
  {comp : ∀ {a b c : ℕ}, a ≤ b → b ≤ c → (Y b c ⨯ Y a b ⟶ Y a c)}
  {𝒮 : Type*} [Category* 𝒮] [MonoidalCategory 𝒮] [Preadditive 𝒮] [Linear k 𝒮] {I : Type*}
  {s : I → 𝒮} {n : I → ℕ}
  {K₀ : ∀ (i : I) {a b : ℕ}, a + n i ≤ b → 𝒞 ((schemeDeRham k).obj (Y₀ a b))}
  {K : ∀ (i : I) {a b : ℕ}, a + n i ≤ b → 𝒞 ((schemeDeRham k).obj (Y a b))}
  {z₀ : ∀ (i : I) {a b : ℕ} (h : a + n i ≤ b), k → (K₀ i h ⟶ K₀ i h)}
  {z : ∀ (i : I) {a b : ℕ} (h : a + n i ≤ b), k → (K i h ⟶ K i h)}
  {ι : ∀ a b : ℕ, Y₀ a b ⟶ Y a b} [∀ a b, Mono (ι a b)]
  (hι : ∀ {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c),
    comp₀ hab hbc ≫ ι a c = prod.map (ι b c) (ι a b) ≫ comp hab hbc)
  (θ : ∀ (x : I) {a b : ℕ} (h : a + n x ≤ b),
    (pull ((schemeDeRham k).map (ι a b))).obj (K x h) ≅ (pull (𝟙 _)).obj (K₀ x h))
  (hθ : ∀ x {a b : ℕ} (h : a + n x ≤ b) (r : k),
    (pull _).map (z x h r) ≫ (θ x h).hom = (θ x h).hom ≫ (pull _).map (z₀ x h r))
  (h₁ : ∀ {X : Prestack k} (A B : 𝒞 X), Function.Injective ((pull (𝟙 X)).map : (A ⟶ B) → _))
  (h₂ : ∀ x y {a b c : ℕ} (hx : b + n x ≤ c) (hy : a + n y ≤ b) G, Function.Bijective
    ((pull ((schemeDeRham k).map (prod.map (ι b c) (ι a b)))).map :
      ((pull ((schemeDeRham k).map prod.fst)).obj (K x hx) ⊗
        (pull ((schemeDeRham k).map prod.snd)).obj (K y hy) ⟶ G) → _))
  (h₃ : ∀ x y w {a b c e : ℕ} (hx : c + n x ≤ e) (hy : b + n y ≤ c) (hw : a + n w ≤ b) G,
    Function.Injective
      ((pull ((schemeDeRham k).map (prod.map (prod.map (ι c e) (ι b c)) (ι a b)))).map :
        (((pull ((schemeDeRham k).map (prod.fst ≫ prod.fst))).obj (K x hx) ⊗
          (pull ((schemeDeRham k).map (prod.fst ≫ prod.snd))).obj (K y hy)) ⊗
            (pull ((schemeDeRham k).map prod.snd)).obj (K w hw) ⟶ G) → _))

include hι hθ h₁ h₂ h₃ in
/-- **Products of values on parts extend.** -/
theorem SchemeProducts.nonempty_extend (G : SchemeProducts κ comp₀ s z₀) :
    Nonempty (SchemeProducts κ comp s z) := by
  choose Φ hΦ using fun (x y w : I) {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) (hx : b + n x ≤ c)
      (hy : a + n y ≤ b) (hw : a + n w ≤ c) =>
        exists_addMonoidHom_extends κ (θ x hx) (θ y hy) (θ w hw)
          (prod.map_fst (ι b c) (ι a b)).symm (prod.map_snd (ι b c) (ι a b)).symm (hι hab hbc)
        (h₂ x y hx hy _) (G.toHom x y w hab hbc hx hy hw)
  refine ⟨⟨Φ, fun {x y w a b c} hab hbc hx hy hw r p => (hΦ x y w hab hbc hx hy hw (r • p)).unique
    (h₂ x y hx hy _) ?_, fun x y w => ?_, G.unit,
    fun {x y w v J J'} _ _ m p q m' p' q' e => ?_⟩⟩
  · rw [G.toHom_smul]
    exact (hΦ x y w hab hbc hx hy hw p).comp_map (hθ w hw r)
  · obtain ⟨N, hN⟩ := G.injective x y w
    refine ⟨N, fun {a b c} hab hbc hx hy hw p p' h => hN hab hbc hx hy hw ?_⟩
    have h' := hΦ x y w (by omega : a ≤ b) (by omega : b ≤ c) hx hy hw p
    rw [h] at h'
    exact h'.unique_restriction (h₁ _ _) (hΦ x y w _ _ hx hy hw p')
  · obtain ⟨N, hN⟩ := G.assoc m p q m' p' q' e
    refine ⟨N, fun {a b c e} hab hbc hce hx hy hw hv hm hm' {q₁₂ q₂₃ q₁₃ d₀ d₁ d₂} s₃ t₁ t₂ t₃ u₁
      u₂ u₃ v₁ v₂ v₃ => ?_⟩
    have hc {R₀ R : Over (Spec (.of k))} {j : R₀ ⟶ R} {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c)
        {d' : R₀ ⟶ Y₀ b c ⨯ Y₀ a b} {d : R ⟶ Y b c ⨯ Y a b} {r : R ⟶ Y a c}
        (h : d' ≫ prod.map (ι b c) (ι a b) = j ≫ d) (hr : d ≫ comp hab hbc = r) :
        (d' ≫ comp₀ hab hbc) ≫ ι a c = j ≫ r := by
      rw [Category.assoc, hι, reassoc_of% h, hr]
    let j := prod.map (prod.map (ι c e) (ι b c)) (ι a b)
    have j₁₂ : prod.fst ≫ prod.map (ι c e) (ι b c) = j ≫ prod.fst := (prod.map_fst _ _).symm
    have j₁ : (prod.fst ≫ prod.fst) ≫ ι c e = j ≫ prod.fst ≫ prod.fst := by simp [j]
    have j₂ : (prod.fst ≫ prod.snd) ≫ ι b c = j ≫ prod.fst ≫ prod.snd := by simp [j]
    have j₃ : prod.snd ≫ ι a b = j ≫ prod.snd := (prod.map_snd _ _).symm
    have k₁₂ := hc (by omega) (by omega) j₁₂ s₃
    have l₁ := lift_comp_prodMap k₁₂ j₃ t₁ t₂
    have k₁₃ := hc (by omega) (by omega) l₁ t₃
    have l₀ := lift_comp_prodMap j₂ j₃ u₁ u₂
    have k₂₃ := hc (by omega) (by omega) l₀ u₃
    have l₂ := lift_comp_prodMap j₁ k₂₃ v₁ v₂
    have v₃' := (cancel_mono (ι a e)).1 ((hc (by omega) (by omega) l₂ v₃).trans k₁₃.symm)
    exact Roof.assoc_of_agree (f₁ := partRoofMap (schemeDeRham k) _ _ j₁)
      (f₂ := partRoofMap (schemeDeRham k) _ _ j₂) (f₃ := partRoofMap (schemeDeRham k) _ _ j₃)
      (f₄ := partRoofMap (schemeDeRham k) _ _ k₁₃) (f₁₂ := partRoofMap (schemeDeRham k) _ _ k₁₂)
      (f₂₃ := partRoofMap (schemeDeRham k) _ _ k₂₃) (X₁ := partSheaves (θ x hx))
      (X₂ := partSheaves (θ y hy)) (X₃ := partSheaves (θ w hw)) (X₄ := partSheaves (θ v hv))
      (X₁₂ := fun r => partSheaves (θ (m r) (hm r)))
      (X₂₃ := fun r => partSheaves (θ (m' r) (hm' r)))
      (fun r => (hΦ x y (m r) _ _ hx hy (hm r) (p r)).pullMul j₁₂ rfl rfl rfl rfl rfl s₃ _ _ _)
      (fun r => (hΦ (m r) w v _ _ (hm r) hw hv _).pullMul l₁ (prod.lift_fst _ _) t₁
        (prod.lift_snd _ _) t₂ rfl t₃ _ _ _)
      (fun r => (hΦ y w (m' r) _ _ hy hw (hm' r) (p' r)).pullMul l₀ (prod.lift_fst _ _) u₁
        (prod.lift_snd _ _) u₂ rfl u₃ _ _ _)
      (fun r => (hΦ x (m' r) v _ _ hx (hm' r) hv (q' r)).pullMul l₂ (prod.lift_fst _ _) v₁
        (prod.lift_snd _ _) v₂ v₃' v₃ _ _ _) (h₃ x y w hx hy hw _)
      (hN hab hbc hce hx hy hw hv hm hm' rfl (prod.lift_fst _ _) (prod.lift_snd _ _) rfl
        (prod.lift_fst _ _) (prod.lift_snd _ _) rfl (prod.lift_fst _ _) (prod.lift_snd _ _) v₃')

include hι h₁ h₂ h₃ in
/-- **Products of the restrictions of values to parts extend.** -/
theorem SchemeProducts.nonempty_of_parts (G : SchemeProducts κ comp₀ s
      (K := fun i {a b} h => (pull ((schemeDeRham k).map (ι a b))).obj (K i h))
      fun i {_ _} h r => (pull _).map (z i h r)) :
    Nonempty (SchemeProducts κ comp s z) :=
  SchemeProducts.nonempty_extend hι (fun x {_ _} h => (κ.iso (Category.id_comp _) (K x h)).symm)
    (fun x {_ _} h r => (Iso.eq_inv_comp _).2 (by
      rw [Iso.symm_hom, ← Category.assoc, ← κ.naturality, Category.assoc, Iso.hom_inv_id,
        Category.comp_id])) h₁ h₂ h₃ G

omit [∀ {X Y : Prestack k} (f : X ⟶ Y), (pull f).Additive] in
/-- Products of values from larger gaps between the levels on. -/
def SchemeProducts.weaken (G : SchemeProducts κ comp s z) {n' : I → ℕ} (hn : ∀ i, n i ≤ n' i) :
    SchemeProducts κ comp s (n := n') fun i {a b} (h : a + n' i ≤ b) =>
      z i ((Nat.add_le_add_left (hn i) a).trans h) where
  toHom i j l _ _ _ hab hbc _ _ _ := G.toHom i j l hab hbc _ _ _
  toHom_smul hab hbc _ _ _ := G.toHom_smul hab hbc _ _ _
  injective i j l := (G.injective i j l).imp fun _ h _ _ _ hab hbc _ _ _ => h hab hbc _ _ _
  unit := G.unit
  assoc m p q m' p' q' e := (G.assoc m p q m' p' q' e).imp
    fun _ h _ _ _ _ hab hbc hce _ _ _ _ _ _ => h hab hbc hce _ _ _ _ _ _

end SatakeTheory

end
