import Canon.Lemmas.MainEquivalence.Kernels.PointValuesExistence
import Canon.Lemmas.MainEquivalence.Kernels.ShiftedValues

/-!
# Automorphisms with given values at points

Let a monoidal functor have values of maps at points.  Natural automorphisms of the identity, one
for each point, are the values of an automorphism of the functor.  It respects products if its
values do, where objects on the left permute the points.

## Main definitions

* `CategoryTheory.PointValues.automorphism`: the automorphism with given values.
* `CategoryTheory.PointValues.restrict`: the values of maps in a full subcategory.

## Main results

* `CategoryTheory.PointValues.automorphism_tensor`: products of automorphisms with given values.
* `CategoryTheory.PointValues.exists_unitScale`: endomorphisms of the unit with given values.
-/

noncomputable section

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

namespace CategoryTheory.PointValues

variable {C 𝒜 : Type*} [Category* C] [Category* 𝒜] [MonoidalCategory C] [MonoidalCategory 𝒜]
  [Preadditive C] [Preadditive 𝒜] {G : C ⥤ 𝒜} [G.Monoidal] {B : Type*} (v : PointValues G B)

/-- Maps with the same values are equal. -/
theorem hom_ext {X Y : C} {f g : G.obj X ⟶ G.obj Y} (h : ∀ b, v.values X Y f b = v.values X Y g b) :
    f = g :=
  (v.values X Y).injective (funext h)

theorem values_id (X : C) (b : B) : v.values X X (𝟙 _) b = 𝟙 X := by
  rw [← G.map_id, v.values_map]

/-- **The natural automorphism with given values** at the points. -/
def automorphism (A : B → (𝟭 C ≅ 𝟭 C)) : G ≅ G :=
  NatIso.ofComponents (fun V =>
    { hom := (v.values V V).symm fun b => (A b).hom.app V
      inv := (v.values V V).symm fun b => (A b).inv.app V
      hom_inv_id := v.hom_ext fun b => by
        rw [v.values_comp, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply,
          Iso.hom_inv_id_app]
        exact (v.values_id _ b).symm
      inv_hom_id := v.hom_ext fun b => by
        rw [v.values_comp, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply,
          Iso.inv_hom_id_app]
        exact (v.values_id _ b).symm }) fun {V W} f => v.hom_ext fun b => by
    simp only [v.values_comp, v.values_map, AddEquiv.apply_symm_apply]
    exact (A b).hom.naturality f

theorem values_automorphism (A : B → (𝟭 C ≅ 𝟭 C)) (V : C) (b : B) :
    v.values V V ((v.automorphism A).hom.app V) b = (A b).hom.app V :=
  congrFun ((v.values V V).apply_symm_apply _) b

variable {v}

/-- The values of products, if the object on the left permutes the points. -/
theorem moves.values_tensor {V V' W W' : C} {γ : Equiv.Perm B} (hV : v.moves γ V)
    (f : G.obj V ⟶ G.obj V') (g : G.obj W ⟶ G.obj W') (b : B) :
    v.values (V ⊗ W) (V' ⊗ W') (δ G V W ≫ (f ⊗ₘ g) ≫ μ G V' W') b =
      V ◁ v.values W W' g (γ b) ≫ v.values V V' f b ▷ W' := by
  rw [← hV, ← v.values_whiskerRight, ← v.values_comp, tensorHom_def']
  simp

/-- **Products of automorphisms with given values.** -/
theorem automorphism_tensor {A : B → (𝟭 C ≅ 𝟭 C)} {V W : C} {γ : Equiv.Perm B} (hV : v.moves γ V)
    {t : G.obj V ⊗ G.obj W ⟶ G.obj (V ⊗ W)} {x : G.obj (V ⊗ W) ⟶ G.obj (V ⊗ W)}
    (h : ∀ b, ((A b).hom.app V ⊗ₘ (A (γ b)).hom.app W) ≫ v.values _ _ (δ G V W ≫ t) b =
      v.values _ _ x b ≫ (A b).hom.app (V ⊗ W)) :
    ((v.automorphism A).hom.app V ⊗ₘ (v.automorphism A).hom.app W) ≫ t =
      μ G V W ≫ x ≫ (v.automorphism A).hom.app (V ⊗ W) := by
  rw [← cancel_epi (δ G V W), Functor.Monoidal.δ_μ_assoc]
  refine v.hom_ext fun b => ?_
  have h₁ : δ G V W ≫ ((v.automorphism A).hom.app V ⊗ₘ (v.automorphism A).hom.app W) ≫ t =
      (δ G V W ≫ ((v.automorphism A).hom.app V ⊗ₘ (v.automorphism A).hom.app W) ≫ μ G V W) ≫
        δ G V W ≫ t := by
    simp
  rw [h₁, v.values_comp, v.values_comp, hV.values_tensor, values_automorphism,
    values_automorphism, values_automorphism, ← h, tensorHom_def']
  rfl

variable (v)

/-- **Endomorphisms of the unit with given values.** -/
theorem exists_unitScale {k : Type*} [Field k] [Linear k C] [MonoidalPreadditive C]
    [MonoidalLinear k C] (ρ : B → kˣ) : ∃ r : 𝟙_ 𝒜 ≅ 𝟙_ 𝒜, ∀ X b,
      v.values X X (unitScale r.hom (G.obj X)) b = (ρ b : k) • 𝟙 X := by
  let e (ρ : B → kˣ) : G.obj (𝟙_ C) ⟶ G.obj (𝟙_ C) :=
    (v.values _ _).symm fun b => (ρ b : k) • 𝟙 (𝟙_ C)
  have he (ρ : B → kˣ) (b : B) : v.values _ _ (e ρ) b = (ρ b : k) • 𝟙 (𝟙_ C) :=
    congrFun ((v.values _ _).apply_symm_apply _) b
  have h (ρ σ : B → kˣ) (h : ρ * σ = 1) : e ρ ≫ e σ = 𝟙 _ := v.hom_ext fun b => by
    rw [v.values_comp, he, he, v.values_id, Linear.smul_comp, Linear.comp_smul, Category.comp_id,
      smul_smul, ← Units.val_mul, ← Pi.mul_apply, h]
    exact one_smul _ _
  refine ⟨⟨ε G ≫ e ρ ≫ η G, ε G ≫ e ρ⁻¹ ≫ η G, ?_, ?_⟩, fun X b => ?_⟩
  · simp [reassoc_of% h _ _ (mul_inv_cancel ρ)]
  · simp [reassoc_of% h _ _ (inv_mul_cancel ρ)]
  · have h₁ : unitScale (ε G ≫ e ρ ≫ η G) (G.obj X) = G.map (λ_ X).inv ≫
        (δ G (𝟙_ C) X ≫ e ρ ▷ G.obj X ≫ μ G (𝟙_ C) X) ≫ G.map (λ_ X).hom := by
      rw [Functor.Monoidal.map_leftUnitor, Functor.Monoidal.map_leftUnitor_inv, unitScale]
      simp only [Category.assoc, comp_whiskerRight, Functor.Monoidal.μ_δ_assoc]
    rw [h₁, v.values_comp, v.values_map, v.values_comp, v.values_whiskerRight, v.values_map, he,
      MonoidalLinear.smul_whiskerRight]
    simp

section Restriction

variable {𝒞 : Type*} [Category* 𝒞] [Preadditive 𝒞] (F : 𝒞 ⥤ C) [F.Additive] [F.Full] [F.Faithful]

omit [MonoidalCategory C] in
variable (X Y : 𝒞) in
/-- The maps of a full subcategory. -/
def homEquiv : (X ⟶ Y) ≃+ (F.obj X ⟶ F.obj Y) :=
  AddEquiv.ofBijective F.mapAddHom ⟨F.map_injective, F.map_surjective⟩

variable {F} in
omit [MonoidalCategory C] in
theorem map_homEquiv_symm {X Y : 𝒞} (f : F.obj X ⟶ F.obj Y) : F.map ((homEquiv F X Y).symm f) = f :=
  (homEquiv F X Y).apply_symm_apply f

variable [MonoidalCategory 𝒞] [F.Monoidal]

/-- **The values of maps in a full subcategory.** -/
def restrict : PointValues (F ⋙ G) B where
  values X Y := (v.values (F.obj X) (F.obj Y)).trans
    (AddEquiv.piCongrRight fun _ => (homEquiv F X Y).symm)
  values_map f b := F.map_injective ((map_homEquiv_symm _).trans (v.values_map (F.map f) b))
  values_comp f g b := F.map_injective ((map_homEquiv_symm _).trans
    ((v.values_comp f g b).trans (((F.map_comp _ _).trans
      (congr($(map_homEquiv_symm (v.values _ _ f b)) ≫ $(map_homEquiv_symm _)))).symm)))
  values_whiskerRight f Z b := F.map_injective ((map_homEquiv_symm _).trans
    (v.map_whiskerRight_eq (map_homEquiv_symm (v.values _ _ f b)) Z).symm)

variable {F}

theorem map_restrict {X Y : 𝒞} (f : (F ⋙ G).obj X ⟶ (F ⋙ G).obj Y) (b : B) :
    F.map ((v.restrict F).values X Y f b) = v.values _ _ f b :=
  map_homEquiv_symm _

variable {v}

theorem moves.restrict {X : 𝒞} {γ : Equiv.Perm B} (h : v.moves γ (F.obj X)) :
    (v.restrict F).moves γ X := fun f b =>
  F.map_injective ((v.map_restrict _ b).trans
    (v.map_whiskerLeft_eq h (v.map_restrict f (γ b))).symm)

end Restriction

end CategoryTheory.PointValues

end
