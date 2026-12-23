import Canon.Lemmas.MainEquivalence.Kunneth.ScalarFamilies
import Mathlib.CategoryTheory.Shift.CommShift

/-!
# Products of maps to the values of functors

Let `G₁`, `G₂` and `G` be right adjoints with values in complexes of vector spaces, so that the maps
to the shifts of an object `Z` from one object are the classes of the complex `G Z`.  If the complex
of an exterior product is the tensor product of two complexes, maps to the shifts of the factors
have products, and all maps to the shifts of the exterior product are sums of products, in one way.

## Main definitions and results

* `MainEquivalence.ValueProducts`: products that are natural, span all maps and are independent.
* `MainEquivalence.shiftedHom`: maps to shifts along an adjunction.
* `MainEquivalence.valueProduct`: the products.
* `MainEquivalence.mem_span_valueProduct`: all maps are sums of products.
* `MainEquivalence.exists_apply_valueProduct`: the sums are unique.
-/

universe w

noncomputable section

open CategoryTheory Limits MonoidalCategory

namespace MainEquivalence

/-- **Products of maps** from `y₁` to the values of `e₁` and from `y₂` to those of `e₂`, which are
maps from `y` to the values of `e`.  They are natural, all maps are sums of products, and this in
one way: a linear form on the maps to one shift extends to sums of products. -/
structure ValueProducts (k : Type*) [CommRing k] {Q₁ Q₂ Q C₁ C₂ C : Type*} [Category* Q₁]
    [Category* Q₂] [Category* Q] [Category* C₁] [Category* C₂] [Category* C] [Preadditive C₁]
    [Preadditive C₂] [Preadditive C] [Linear k C₁] [Linear k C₂] [Linear k C] [HasShift C₁ ℤ]
    [HasShift C₂ ℤ] [HasShift C ℤ] (y₁ : C₁) (y₂ : C₂) (y : C) (e₁ : Q₁ ⥤ C₁) (e₂ : Q₂ ⥤ C₂)
    (e : Q ⥤ C) (X : Q₁ ⥤ Q₂ ⥤ Q) where
  /-- The products. -/
  mul (N₁ : Q₁) (N₂ : Q₂) (i j m : ℤ) : i + j = m → (y₁ ⟶ (e₁.obj N₁)⟦i⟧) →ₗ[k]
    (y₂ ⟶ (e₂.obj N₂)⟦j⟧) →ₗ[k] (y ⟶ (e.obj ((X.obj N₁).obj N₂))⟦m⟧)
  mul_comp {N₁ N₁' : Q₁} {N₂ N₂' : Q₂} (f : N₁ ⟶ N₁') (g : N₂ ⟶ N₂') (i j m : ℤ) (h : i + j = m)
    (x₁ : y₁ ⟶ (e₁.obj N₁)⟦i⟧) (x₂ : y₂ ⟶ (e₂.obj N₂)⟦j⟧) :
    mul N₁' N₂' i j m h (x₁ ≫ (e₁.map f)⟦i⟧' ) (x₂ ≫ (e₂.map g)⟦j⟧' ) =
      mul N₁ N₂ i j m h x₁ x₂ ≫ (e.map ((X.map f).app N₂ ≫ (X.obj N₁').map g))⟦m⟧'
  mem_span (N₁ : Q₁) (N₂ : Q₂) (m : ℤ) (x : y ⟶ (e.obj ((X.obj N₁).obj N₂))⟦m⟧) :
    x ∈ Submodule.span k {z | ∃ i j h x₁ x₂, z = mul N₁ N₂ i j m h x₁ x₂}
  exists_apply_mul (N₁ : Q₁) (N₂ : Q₂) (i j m : ℤ) (h : i + j = m)
    (φ : Module.Dual k (y₁ ⟶ (e₁.obj N₁)⟦i⟧)) :
    ∃ r : (y ⟶ (e.obj ((X.obj N₁).obj N₂))⟦m⟧) →ₗ[k] (y₂ ⟶ (e₂.obj N₂)⟦j⟧),
      (∀ x₁ x₂, r (mul N₁ N₂ i j m h x₁ x₂) = φ x₁ • x₂) ∧
        ∀ i' j' h', i' ≠ i → ∀ x₁ x₂, r (mul N₁ N₂ i' j' m h' x₁ x₂) = 0

section Shifts

variable {k P C : Type*} [CommRing k] [Category* P] [Category* C] [Preadditive P] [Preadditive C]
  [Linear k P] [Linear k C] [HasShift P ℤ] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor P n).Additive]
  [∀ n : ℤ, (shiftFunctor P n).Linear k] {F : P ⥤ C} {G : C ⥤ P} (adj : F ⊣ G) [G.CommShift ℤ]
  [G.Additive] [G.Linear k] {O : P} {y : C} (w : F.obj O ≅ y)

variable (k) in
/-- Maps to a shift of an object. -/
def shiftedHom (i : ℤ) (Z : C) : (y ⟶ Z⟦i⟧) →ₗ[k] (O⟦-i⟧ ⟶ G.obj Z) :=
  Linear.rightComp k _ ((shiftShiftNeg (G.obj Z) i).hom) ∘ₗ (shiftFunctor P (-i)).mapLinearMap k ∘ₗ
    Linear.rightComp k _ ((G.commShiftIso i).hom.app Z) ∘ₗ
      Linear.leftComp k _ (adj.unit.app O ≫ G.map w.hom) ∘ₗ G.mapLinearMap k

theorem shiftedHom_apply (i : ℤ) (Z : C) (x : y ⟶ Z⟦i⟧) : shiftedHom k adj w i Z x =
    (adj.homEquiv _ _ (w.hom ≫ x) ≫ (G.commShiftIso i).hom.app Z)⟦-i⟧' ≫
      (shiftShiftNeg (G.obj Z) i).hom := by
  rw [adj.homEquiv_unit, G.map_comp, ← Category.assoc (adj.unit.app O)]
  rfl

/-- The identification is natural. -/
theorem shiftedHom_comp (i : ℤ) {Z Z' : C} (x : y ⟶ Z⟦i⟧) (f : Z ⟶ Z') :
    shiftedHom k adj w i Z' (x ≫ f⟦i⟧' ) = shiftedHom k adj w i Z x ≫ G.map f := by
  have h : (shiftShiftNeg (G.obj Z) i).hom ≫ G.map f =
      ((G.map f)⟦i⟧' )⟦-i⟧' ≫ (shiftShiftNeg (G.obj Z') i).hom :=
    ((shiftFunctorCompIsoId P i (-i) (add_neg_cancel i)).hom.naturality (G.map f)).symm
  rw [shiftedHom_apply, shiftedHom_apply, Category.assoc, h, ← Functor.map_comp_assoc,
    Category.assoc, ← G.commShiftIso_hom_naturality, ← Category.assoc w.hom,
    adj.homEquiv_naturality_right]
  simp

theorem bijective_shiftedHom (i : ℤ) (Z : C) : Function.Bijective (shiftedHom k adj w i Z) := by
  have h : shiftedHom k adj w i Z = (shiftShiftNeg (G.obj Z) i).homToEquiv ∘
      (Functor.FullyFaithful.ofFullyFaithful (shiftFunctor P (-i))).homEquiv ∘
        ((G.commShiftIso i).app Z).homToEquiv ∘ adj.homEquiv _ _ ∘ w.homFromEquiv.symm :=
    funext fun x => shiftedHom_apply adj w i Z x
  rw [h]
  exact (Equiv.bijective _).comp ((Equiv.bijective _).comp ((Equiv.bijective _).comp
    ((Equiv.bijective _).comp (Equiv.bijective _))))

end Shifts

section Products

variable {k P : Type*} [Field k] [Category* P] [Preadditive P] [Linear k P] [MonoidalCategory P]
  [MonoidalPreadditive P] [MonoidalLinear k P] [HasShift P ℤ] [∀ n : ℤ, (shiftFunctor P n).Additive]
  [∀ n : ℤ, (shiftFunctor P n).Linear k] {Q₁ Q₂ Q C₁ C₂ C : Type*} [Category* Q₁] [Category* Q₂]
  [Category* Q] [Category* C₁] [Category* C₂] [Category* C] [Preadditive C₁] [Preadditive C₂]
  [Preadditive C] [Linear k C₁] [Linear k C₂] [Linear k C] [HasShift C₁ ℤ] [HasShift C₂ ℤ]
  [HasShift C ℤ] {F₁ : P ⥤ C₁} {G₁ : C₁ ⥤ P} (a₁ : F₁ ⊣ G₁) [G₁.CommShift ℤ] [G₁.Additive]
  [G₁.Linear k] {F₂ : P ⥤ C₂} {G₂ : C₂ ⥤ P} (a₂ : F₂ ⊣ G₂) [G₂.CommShift ℤ] [G₂.Additive]
  [G₂.Linear k] {F : P ⥤ C} {G : C ⥤ P} (a : F ⊣ G) [G.CommShift ℤ] [G.Additive] [G.Linear k]
  {y₁ : C₁} {y₂ : C₂} {y : C} (w₁ : F₁.obj (𝟙_ P) ≅ y₁) (w₂ : F₂.obj (𝟙_ P) ≅ y₂)
  (w : F.obj (𝟙_ P) ≅ y) {e₁ : Q₁ ⥤ C₁} {e₂ : Q₂ ⥤ C₂} {e : Q ⥤ C} {X : Q₁ ⥤ Q₂ ⥤ Q}
  (J : (e₁ ⋙ G₁) ⋙ curriedTensor P ⋙ (Functor.whiskeringLeft _ _ _).obj (e₂ ⋙ G₂) ≅
    X ⋙ (Functor.whiskeringRight _ _ _).obj (e ⋙ G))
  (σ : ∀ i j m : ℤ, i + j = m → ((𝟙_ P)⟦-m⟧ ≅ (𝟙_ P)⟦-i⟧ ⊗ (𝟙_ P)⟦-j⟧))

/-- Products of maps to the values of two functors. -/
def valueProduct (N₁ : Q₁) (N₂ : Q₂) (i j m : ℤ) (h : i + j = m) :
    (y₁ ⟶ (e₁.obj N₁)⟦i⟧) →ₗ[k] (y₂ ⟶ (e₂.obj N₂)⟦j⟧) →ₗ[k]
      (y ⟶ (e.obj ((X.obj N₁).obj N₂))⟦m⟧) :=
  ((tensorMaps k (σ i j m h).hom (G₁.obj (e₁.obj N₁)) (G₂.obj (e₂.obj N₂))).compl₁₂
    (shiftedHom k a₁ w₁ i _) (shiftedHom k a₂ w₂ j _)).compr₂
      ((LinearEquiv.ofBijective _ (bijective_shiftedHom (k := k) a w m _)).symm.toLinearMap ∘ₗ
        Linear.rightComp k _ ((J.hom.app N₁).app N₂))

/-- The products are tensor products. -/
theorem shiftedHom_valueProduct (N₁ : Q₁) (N₂ : Q₂) (i j m : ℤ) (h : i + j = m)
    (x₁ : y₁ ⟶ (e₁.obj N₁)⟦i⟧) (x₂ : y₂ ⟶ (e₂.obj N₂)⟦j⟧) :
    shiftedHom k a w m _ (valueProduct (k := k) a₁ a₂ a w₁ w₂ w J σ N₁ N₂ i j m h x₁ x₂) =
      tensorMaps k (σ i j m h).hom _ _ (shiftedHom k a₁ w₁ i _ x₁) (shiftedHom k a₂ w₂ j _ x₂) ≫
        (J.hom.app N₁).app N₂ :=
  (LinearEquiv.ofBijective _ (bijective_shiftedHom (k := k) a w m _)).apply_symm_apply _

/-- The products are natural. -/
theorem valueProduct_comp {N₁ N₁' : Q₁} {N₂ N₂' : Q₂} (f : N₁ ⟶ N₁') (g : N₂ ⟶ N₂') (i j m : ℤ)
    (h : i + j = m) (x₁ : y₁ ⟶ (e₁.obj N₁)⟦i⟧) (x₂ : y₂ ⟶ (e₂.obj N₂)⟦j⟧) :
    valueProduct (k := k) a₁ a₂ a w₁ w₂ w J σ N₁' N₂' i j m h (x₁ ≫ (e₁.map f)⟦i⟧' )
        (x₂ ≫ (e₂.map g)⟦j⟧' ) =
      valueProduct (k := k) a₁ a₂ a w₁ w₂ w J σ N₁ N₂ i j m h x₁ x₂ ≫
        (e.map ((X.map f).app N₂ ≫ (X.obj N₁').map g))⟦m⟧' := by
  refine (bijective_shiftedHom (k := k) a w m _).injective ?_
  have h₁ : (G₁.map (e₁.map f) ⊗ₘ G₂.map (e₂.map g)) ≫ (J.hom.app N₁').app N₂' =
      (J.hom.app N₁).app N₂ ≫ G.map (e.map ((X.map f).app N₂ ≫ (X.obj N₁').map g)) := by
    have h₂ := congrArg (fun t => t.app N₂) (J.hom.naturality f)
    have h₃ := (J.hom.app N₁').naturality g
    dsimp at h₂ h₃
    rw [tensorHom_def, Category.assoc, h₃, reassoc_of% h₂, e.map_comp, G.map_comp]
  rw [shiftedHom_comp, shiftedHom_valueProduct, shiftedHom_valueProduct, shiftedHom_comp,
    shiftedHom_comp, tensorMaps_comp, Category.assoc, Category.assoc, h₁]

section Bijective

variable (hS : IsScalarFamily.{w} k fun i : ℤ => (𝟙_ P)⟦-i⟧)
  [∀ i : ℤ, (tensorLeft ((𝟙_ P)⟦i⟧)).IsEquivalence]

include hS

/-- **All values are sums of products.** -/
theorem mem_span_valueProduct
    [∀ (J : Type w) (L : P), PreservesColimitsOfShape (Discrete J) (tensorRight L)] (N₁ : Q₁)
    (N₂ : Q₂) (m : ℤ) (x : y ⟶ (e.obj ((X.obj N₁).obj N₂))⟦m⟧) :
    x ∈ Submodule.span k {z | ∃ i j h x₁ x₂,
      z = valueProduct (k := k) a₁ a₂ a w₁ w₂ w J σ N₁ N₂ i j m h x₁ x₂} := by
  let E := LinearEquiv.ofBijective _ (bijective_shiftedHom (k := k) a w m
    (e.obj ((X.obj N₁).obj N₂)))
  let j := (J.app N₁).app N₂
  have h := Submodule.mem_map_of_mem (f := E.symm.toLinearMap ∘ₗ Linear.rightComp k _ j.hom)
    (hS.mem_span_tensorMaps (fun i => σ i (m - i) m (add_sub_cancel i m)) (hS.compact m)
      (E x ≫ j.inv))
  have hx : (E.symm.toLinearMap ∘ₗ Linear.rightComp k _ j.hom) (E x ≫ j.inv) = x :=
    E.symm_apply_eq.2 (by simp)
  rw [hx, Submodule.map_span] at h
  refine Submodule.span_mono ?_ h
  rintro _ ⟨_, ⟨i, b₁, b₂, rfl⟩, rfl⟩
  obtain ⟨x₁, rfl⟩ := (bijective_shiftedHom (k := k) a₁ w₁ i _).surjective b₁
  obtain ⟨x₂, rfl⟩ := (bijective_shiftedHom (k := k) a₂ w₂ (m - i) _).surjective b₂
  exact ⟨i, m - i, _, x₁, x₂, rfl⟩

/-- **The products are independent.** -/
theorem exists_apply_valueProduct (N₁ : Q₁) (N₂ : Q₂) (i j m : ℤ) (h : i + j = m)
    (φ : Module.Dual k (y₁ ⟶ (e₁.obj N₁)⟦i⟧)) :
    ∃ r : (y ⟶ (e.obj ((X.obj N₁).obj N₂))⟦m⟧) →ₗ[k] (y₂ ⟶ (e₂.obj N₂)⟦j⟧),
      (∀ x₁ x₂, r (valueProduct (k := k) a₁ a₂ a w₁ w₂ w J σ N₁ N₂ i j m h x₁ x₂) = φ x₁ • x₂) ∧
        ∀ i' j' h', i' ≠ i → ∀ x₁ x₂,
          r (valueProduct (k := k) a₁ a₂ a w₁ w₂ w J σ N₁ N₂ i' j' m h' x₁ x₂) = 0 := by
  obtain rfl : j = m - i := by omega
  let E₁ := LinearEquiv.ofBijective _ (bijective_shiftedHom (k := k) a₁ w₁ i (e₁.obj N₁))
  let E₂ := LinearEquiv.ofBijective _ (bijective_shiftedHom (k := k) a₂ w₂ (m - i) (e₂.obj N₂))
  let q := (J.app N₁).app N₂
  obtain ⟨r, hr, hr'⟩ := hS.exists_apply_tensorMaps (L := G₂.obj (e₂.obj N₂))
    (fun i => σ i (m - i) m (add_sub_cancel i m)) (φ ∘ₗ E₁.symm.toLinearMap)
  have hq (i' j') (h' : i' + j' = m) (x₁ x₂) : shiftedHom k a w m _
      (valueProduct (k := k) a₁ a₂ a w₁ w₂ w J σ N₁ N₂ i' j' m h' x₁ x₂) ≫ q.inv =
        tensorMaps k (σ i' j' m h').hom _ _ (shiftedHom k a₁ w₁ i' _ x₁)
          (shiftedHom k a₂ w₂ j' _ x₂) := by
    rw [shiftedHom_valueProduct, Category.assoc]
    exact (congrArg _ q.hom_inv_id).trans (Category.comp_id _)
  refine ⟨E₂.symm.toLinearMap ∘ₗ r ∘ₗ Linear.rightComp k _ q.inv ∘ₗ shiftedHom k a w m _,
    fun x₁ x₂ => E₂.symm_apply_eq.2 ?_, fun i' j' h' hi x₁ x₂ => E₂.symm_apply_eq.2 ?_⟩
  · refine (congrArg r (hq i (m - i) h x₁ x₂)).trans ((hr _ _).trans ?_)
    rw [map_smul]
    exact congrArg (φ · • E₂ x₂) (E₁.symm_apply_apply x₁)
  · obtain rfl : j' = m - i' := by omega
    exact (congrArg r (hq i' (m - i') h' x₁ x₂)).trans ((hr' _ hi _ _).trans (map_zero E₂).symm)

end Bijective

end Products

end MainEquivalence

end
