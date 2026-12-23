import Canon.Lemmas.CategoryTheory.Monoidal.TensorTuple
import Canon.Lemmas.MainEquivalence.Kernels.LargestParts
import Canon.Lemmas.MainEquivalence.Kernels.TwistedTensorators

/-!
# Products with a factor on the left

Let maps from values of a functor `K` to those of a functor `K'` have products, and let natural maps
`κ` be compatible with products up to automorphisms of the value at the unit, if the second factor
is in a class `S`.  Then `κ` is compatible with products whose first factor is in `S` and whose
second one is a product of objects of `S`, up to an automorphism of the first factor.

## Main definitions and results

* `CategoryTheory.ValueTensor.scale`: automorphisms of the value at the unit act on all values.
* `CategoryTheory.ValueTensor.CrossTensor.exists_tensor_left`: products with a factor on the left.
-/

noncomputable section

open CategoryTheory MonoidalCategory Functor.LaxMonoidal

namespace CategoryTheory.ValueTensor

variable {C 𝒟 𝒱 : Type*} [Category* C] [MonoidalCategory C] [Category* 𝒟] [Category* 𝒱]
  [MonoidalCategory 𝒱] {K : C ⥤ 𝒟} (m : ValueTensor K)

section Scale

/-- An automorphism of the value at the unit acts on all values. -/
def scale (r : K.obj (𝟙_ C) ≅ K.obj (𝟙_ C)) (A : C) : K.obj A ≅ K.obj A where
  hom := K.map (λ_ A).inv ≫ m.tensor r.hom (𝟙 _) ≫ K.map (λ_ A).hom
  inv := K.map (λ_ A).inv ≫ m.tensor r.inv (𝟙 _) ≫ K.map (λ_ A).hom
  hom_inv_id := by
    refine (unitScale_comp (𝒜 := m.Values) r.hom r.inv (m.toValues.obj A)).symm.trans ?_
    exact (congrArg (unitScale · (m.toValues.obj A)) r.hom_inv_id).trans (unitScale_id _)
  inv_hom_id := by
    refine (unitScale_comp (𝒜 := m.Values) r.inv r.hom (m.toValues.obj A)).symm.trans ?_
    exact (congrArg (unitScale · (m.toValues.obj A)) r.inv_hom_id).trans (unitScale_id _)

variable (r s : K.obj (𝟙_ C) ≅ K.obj (𝟙_ C))

theorem scale_refl (A : C) : (m.scale (Iso.refl _) A).hom = 𝟙 _ :=
  unitScale_id (𝒜 := m.Values) (m.toValues.obj A)

theorem scale_trans (A : C) : (m.scale (r ≪≫ s) A).hom = (m.scale r A).hom ≫ (m.scale s A).hom :=
  unitScale_comp (𝒜 := m.Values) r.hom s.hom (m.toValues.obj A)

@[reassoc]
theorem scale_naturality {A B : C} (f : K.obj A ⟶ K.obj B) :
    (m.scale r A).hom ≫ f = f ≫ (m.scale r B).hom :=
  unitScale_naturality (𝒜 := m.Values) r.hom (X := m.toValues.obj A) (Y := m.toValues.obj B) f

theorem tensor_scale (A B : C) :
    m.tensor (m.scale r A).hom (𝟙 (K.obj B)) = (m.scale r (A ⊗ B)).hom :=
  unitScale_whiskerRight (𝒜 := m.Values) r.hom (m.toValues.obj A) (m.toValues.obj B)

end Scale

namespace CrossTensor

variable {m} {K' : 𝒱 ⥤ 𝒟} (p : m.CrossTensor K')

/-- The product of a tuple of maps. -/
private def tuple (u : K.obj (𝟙_ C) ⟶ K'.obj (𝟙_ 𝒱)) : {n : ℕ} → {A : Fin n → C} → {V : Fin n → 𝒱} →
    (∀ j, K.obj (A j) ⟶ K'.obj (V j)) → (K.obj (tensorTuple A) ⟶ K'.obj (tensorTuple V))
  | 0, _, _, _ => u
  | _ + 1, _, _, x => p.tensor (x 0) (tuple u fun j => x j.succ)

theorem scale_tensor (r : K.obj (𝟙_ C) ≅ K.obj (𝟙_ C)) {A B : C} {V W : 𝒱} (f : K.obj A ⟶ K'.obj V)
    (g : K.obj B ⟶ K'.obj W) :
    p.tensor ((m.scale r A).hom ≫ f) g = (m.scale r (A ⊗ B)).hom ≫ p.tensor f g := by
  rw [← m.tensor_scale, p.comp_tensor, Category.id_comp]

theorem tensor_map_comp {A B E : C} {V W : 𝒱} (f : K.obj A ⟶ K'.obj V) (b : B ⟶ E)
    (g : K.obj E ⟶ K'.obj W) : p.tensor f (K.map b ≫ g) = K.map (A ◁ b) ≫ p.tensor f g := by
  rw [← id_tensorHom, ← m.tensor_map, p.comp_tensor, K.map_id, Category.id_comp]

theorem map_comp_tensor {A B E : C} {V W : 𝒱} (b : B ⟶ E) (f : K.obj E ⟶ K'.obj V)
    (g : K.obj A ⟶ K'.obj W) : p.tensor (K.map b ≫ f) g = K.map (b ▷ A) ≫ p.tensor f g := by
  rw [← tensorHom_id, ← m.tensor_map, p.comp_tensor, K.map_id, Category.id_comp]

/-- **An automorphism of the value at the unit** acts on the second factor as on the first one. -/
theorem exists_tensor_scale (r : K.obj (𝟙_ C) ≅ K.obj (𝟙_ C)) (A : C) : ∃ y : K.obj A ≅ K.obj A,
    ∀ {B : C} {V W : 𝒱} (f : K.obj A ⟶ K'.obj V) (g : K.obj B ⟶ K'.obj W),
      p.tensor f ((m.scale r B).hom ≫ g) = p.tensor (y.hom ≫ f) g := by
  let X : m.Values := m.toValues.obj A
  let r' : 𝟙_ m.Values ≅ 𝟙_ m.Values := ⟨r.hom, r.inv, r.hom_inv_id, r.inv_hom_id⟩
  let y : X ≅ X := (ρ_ X).symm ≪≫ whiskerLeftIso X r' ≪≫ ρ_ X
  refine ⟨⟨y.hom, y.inv, y.hom_inv_id, y.inv_hom_id⟩, fun {B V W} f g => ?_⟩
  have h (Y : m.Values) : X ◁ unitScale r'.hom Y = y.hom ▷ Y := by simp [unitScale, y]
  have h' : m.tensor (𝟙 (K.obj A)) (m.scale r B).hom = m.tensor y.hom (𝟙 (K.obj B)) :=
    h (m.toValues.obj B)
  exact (congrArg (p.tensor · _) (Category.id_comp f)).symm.trans
    ((p.comp_tensor (𝟙 (K.obj A)) (m.scale r B).hom f g).symm.trans
      ((congrArg (· ≫ p.tensor f g) h').trans ((p.comp_tensor _ (𝟙 (K.obj B)) f g).trans
        (congrArg (p.tensor _) (Category.id_comp g)))))

variable {N : 𝒱 ⥤ C} [N.Monoidal] (κ : N ⋙ K ⟶ K') {P S : ObjectProperty 𝒱}
  (h : ∀ V W, P V → S W → P (V ⊗ W) ∧ ∃ r : K.obj (𝟙_ C) ≅ K.obj (𝟙_ C),
    p.tensor (κ.app V) (κ.app W) = K.map (λ_ _).inv ≫ m.tensor r.hom (𝟙 _) ≫ K.map (λ_ _).hom ≫
      K.map (μ N V W) ≫ κ.app (V ⊗ W))

include h in
private theorem exists_scale {V W : 𝒱} (hV : P V) (hW : S W) : ∃ r : K.obj (𝟙_ C) ≅ K.obj (𝟙_ C),
    p.tensor (κ.app V) (κ.app W) =
      (m.scale r (N.obj V ⊗ N.obj W)).hom ≫ K.map (μ N V W) ≫ κ.app (V ⊗ W) := by
  obtain ⟨-, r, hr⟩ := h V W hV hW
  exact ⟨r, hr.trans (by simp [scale])⟩

/-- The product of the values of `κ` at a tuple of objects. -/
private abbrev values {n : ℕ} (X : Fin n → 𝒱) :
    K.obj (tensorTuple fun j => N.obj (X j)) ⟶ K'.obj (tensorTuple X) :=
  p.tuple (A := fun j => N.obj (X j)) (K.map (ε N) ≫ κ.app (𝟙_ 𝒱)) fun j => κ.app (X j)

variable (N) in
/-- The product of the values of `N` at a tuple of objects. -/
private abbrev products {n : ℕ} (X : Fin n → 𝒱) :
    (tensorTuple fun j => N.obj (X j)) ⟶ N.obj (tensorTuple X) :=
  tupleMap N fun j => 𝟙 (N.obj (X j))

include h

/-- Products with a product of objects of `S` on the right. -/
private theorem exists_tensor_values (hS : S (𝟙_ 𝒱)) {n : ℕ} {X : Fin n → 𝒱} (hX : ∀ j, S (X j))
    {W : 𝒱} (hW : P W) : ∃ r : K.obj (𝟙_ C) ≅ K.obj (𝟙_ C), p.tensor (κ.app W) (p.values κ X) =
      (m.scale r _).hom ≫ K.map (N.obj W ◁ products N X ≫ μ N W (tensorTuple X)) ≫
        κ.app (W ⊗ tensorTuple X) := by
  induction n generalizing W with
  | zero =>
    obtain ⟨r, hr⟩ := p.exists_scale κ h hW hS
    refine ⟨r, ?_⟩
    change p.tensor (κ.app W) (K.map (ε N) ≫ κ.app (𝟙_ 𝒱)) =
      (m.scale r _).hom ≫ K.map (N.obj W ◁ ε N ≫ μ N W (𝟙_ 𝒱)) ≫ κ.app (W ⊗ 𝟙_ 𝒱)
    rw [p.tensor_map_comp, hr, ← m.scale_naturality_assoc, Functor.map_comp_assoc]
  | succ n ih =>
    obtain ⟨r, hr⟩ := p.exists_scale κ h hW (hX 0)
    obtain ⟨s, hs⟩ := ih (fun j => hX j.succ) (h W (X 0) hW (hX 0)).1
    refine ⟨r ≪≫ s, ?_⟩
    let t := products N fun j : Fin n => X j.succ
    let T := p.values κ fun j : Fin n => X j.succ
    change p.tensor (κ.app W) (p.tensor (κ.app (X 0)) T) = (m.scale (r ≪≫ s) _).hom ≫
      K.map (N.obj W ◁ ((𝟙 (N.obj (X 0)) ⊗ₘ t) ≫ μ N (X 0) _) ≫ μ N W (X 0 ⊗ _)) ≫
        κ.app (W ⊗ X 0 ⊗ tensorTuple fun j => X j.succ)
    have h₂ := p.assoc (κ.app W) (κ.app (X 0)) T
    have h₃ := κ.naturality (α_ W (X 0) (tensorTuple fun j : Fin n => X j.succ)).hom
    have h₄ : μ N W (X 0) ▷ tensorTuple (fun j : Fin n => N.obj (X j.succ)) ≫
        N.obj (W ⊗ X 0) ◁ t ≫ μ N (W ⊗ X 0) (tensorTuple fun j : Fin n => X j.succ) ≫
          N.map (α_ W (X 0) (tensorTuple fun j : Fin n => X j.succ)).hom =
        (α_ _ _ _).hom ≫ N.obj W ◁ ((𝟙 (N.obj (X 0)) ⊗ₘ t) ≫ μ N (X 0) _) ≫ μ N W (X 0 ⊗ _) := by
      rw [← whisker_exchange_assoc]
      simp
    rw [← cancel_epi (K.map (α_ (N.obj W) (N.obj (X 0)) _).hom)]
    refine h₂.symm.trans ?_
    rw [hr, p.scale_tensor, p.map_comp_tensor, hs]
    simp only [Category.assoc]
    have h₅ := congrArg K.map h₄
    simp only [K.map_comp] at h₅
    rw [← h₃, ← m.scale_naturality_assoc, m.scale_trans, Functor.comp_map]
    simp only [K.map_comp, Category.assoc]
    rw [reassoc_of% h₅, ← m.scale_naturality_assoc r (K.map (α_ _ _ _).hom),
      ← m.scale_naturality_assoc s (K.map (α_ _ _ _).hom)]

/-- The product of the values at a tuple is the value at the product. -/
private theorem exists_values_eq (hP : S ≤ P) (hS : S (𝟙_ 𝒱)) {n : ℕ} {X : Fin n → 𝒱}
    (hX : ∀ j, S (X j)) : ∃ r : K.obj (𝟙_ C) ≅ K.obj (𝟙_ C), p.values κ X =
      (m.scale r _).hom ≫ K.map (products N X) ≫ κ.app (tensorTuple X) := by
  cases n with
  | zero => exact ⟨Iso.refl _, by rw [m.scale_refl, Category.id_comp]; rfl⟩
  | succ n =>
    obtain ⟨r, hr⟩ := p.exists_tensor_values κ h hS (fun j => hX j.succ) (hP _ (hX 0))
    refine ⟨r, hr.trans (congrArg (fun f => (m.scale r _).hom ≫ K.map f ≫ _) ?_)⟩
    exact congrArg (· ≫ _) (id_tensorHom _ _).symm

/-- **Products with a factor on the left**, from those with a factor on the right. -/
theorem exists_tensor_left (hP : S ≤ P) (hS : S (𝟙_ 𝒱)) : ∃ Q : ObjectProperty 𝒱, Q (𝟙_ 𝒱) ∧
    ∀ V W, S V → Q W → Q (V ⊗ W) ∧ ∃ x : K.obj (N.obj V) ≅ K.obj (N.obj V),
      p.tensor (x.hom ≫ κ.app V) (κ.app W) = K.map (μ N V W) ≫ κ.app (V ⊗ W) := by
  refine ⟨fun W => ∃ (n : ℕ) (X : Fin n → 𝒱), (∀ j, S (X j)) ∧ Nonempty (W ≅ tensorTuple X),
    ⟨0, Fin.elim0, fun j => j.elim0, ⟨Iso.refl _⟩⟩, fun V W hV => ?_⟩
  rintro ⟨n, X, hX, ⟨i⟩⟩
  refine ⟨⟨n + 1, Fin.cons V X, Fin.cases hV hX, ⟨whiskerLeftIso V i⟩⟩, ?_⟩
  obtain ⟨r, hr⟩ := p.exists_values_eq κ h hP hS hX
  obtain ⟨s, hs⟩ := p.exists_tensor_values κ h hS hX (hP _ hV)
  obtain ⟨y, hy⟩ := p.exists_tensor_scale (𝒱 := 𝒱) r (N.obj V)
  have := isIso_tupleMap N fun j => 𝟙 (N.obj (X j))
  have h₁ : p.tensor (y.hom ≫ κ.app V) (κ.app (tensorTuple X)) =
      (m.scale s _).hom ≫ K.map (μ N V _) ≫ κ.app (V ⊗ tensorTuple X) := by
    rw [← cancel_epi (K.map (N.obj V ◁ products N X)), ← p.tensor_map_comp, ← hy, ← hr, hs,
      ← m.scale_naturality_assoc, Functor.map_comp_assoc]
  have h₂ : κ.app W = K.map (N.map i.hom) ≫ κ.app (tensorTuple X) ≫ K'.map i.inv := by
    have h := κ.naturality i.hom
    rw [Functor.comp_map] at h
    rw [reassoc_of% h, ← K'.map_comp, i.hom_inv_id, K'.map_id, Category.comp_id]
  refine ⟨m.scale s.symm _ ≪≫ y, ?_⟩
  have h₃ := p.tensor_comp_map (y.hom ≫ κ.app V) (κ.app (tensorTuple X)) (𝟙 V) i.inv
  have h₄ := κ.naturality (V ◁ i.inv)
  rw [K'.map_id, Category.comp_id, id_tensorHom] at h₃
  rw [Iso.trans_hom, Category.assoc, p.scale_tensor, h₂, p.tensor_map_comp, ← h₃, h₁]
  have h₅ : N.obj V ◁ N.map i.hom ≫ μ N V _ ≫ N.map (V ◁ i.inv) = μ N V W := by simp
  have h₆ := congrArg K.map h₅
  rw [K.map_comp, K.map_comp] at h₆
  rw [Category.assoc, Category.assoc, ← h₄, ← m.scale_naturality_assoc, Functor.comp_map,
    reassoc_of% h₆]
  exact (m.scale s _).inv_hom_id_assoc _

end CrossTensor

end CategoryTheory.ValueTensor
