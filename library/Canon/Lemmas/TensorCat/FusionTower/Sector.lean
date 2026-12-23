import Canon.Lemmas.TensorCat.FusionTower.Frame
import Canon.Lemmas.TensorCat.FusionTower.LevelAlg

/-!
# The sector of a frame of the limit category of a tower

For an object `A` of a unitary fusion category `C` the algebra `N₀ = End_𝔇(𝟙)` of the limit
category `𝔇 = TowerLimit A` acts on every object `c` of `C` by `x ↦ x ⊗ 𝟙_c`.  A frame `f` of `c`
turns this action into a homomorphism of star-algebras `N₀ → Mat_J(N₀)`, which need not respect
the unit: the sector of the frame, `λ(x)_{ab} = f_a† (x ⊗ 𝟙_c) f_b`.

## Main definitions

* `TensorCat.TowerLimit.unitWhisker A c`: the homomorphism of star-algebras `x ↦ x ⊗ 𝟙_c` from
  `N₀` to `End_𝔇(c)`.
* `TensorCat.TowerFrame.sector F`: the sector of the frame `F`.

## Main results

* `TensorCat.TowerFrame.sector_unit`: the sector of the frame of the unit object is the diagonal
  embedding.
* `TensorCat.TowerFrame.sector_tensor`: the sector of a product frame is the composite of the
  sectors.
-/

universe v u

open CategoryTheory MonoidalCategory ComplexConjugate

namespace TensorCat

open DaggerCategory

attribute [local instance] DaggerCategory.starRingEnd DaggerCategory.starModuleEnd

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]

namespace TowerLimit

variable {A : C}

/-- The image of an isomorphism of `C` followed by the image of its inverse is the identity. -/
private theorem ofHom_hom_comp_ofHom_inv {c d : C} (e : c ≅ d) :
    ofHom A e.hom ≫ ofHom A e.inv = 𝟙 _ :=
  (ofIso A e).hom_inv_id

/-- The image of the inverse of an isomorphism of `C` followed by the image of the isomorphism is
the identity. -/
private theorem ofHom_inv_comp_ofHom_hom {c d : C} (e : c ≅ d) :
    ofHom A e.inv ≫ ofHom A e.hom = 𝟙 _ :=
  (ofIso A e).inv_hom_id

/-- `x ⊗ 𝟙_c` for a morphism `x : 𝟙 ⟶ 𝟙` of the limit category, as an endomorphism of `c`: the
morphism `x ⊗ 𝟙_c` of `𝟙 ⊗ c` conjugated by the left unitor. -/
noncomputable def unitWhiskerHom (c : C) (x : (⟨𝟙_ C⟩ : TowerLimit A) ⟶ ⟨𝟙_ C⟩) :
    (⟨c⟩ : TowerLimit A) ⟶ ⟨c⟩ :=
  ofHom A (λ_ c).inv ≫ whiskerRight x c ≫ ofHom A (λ_ c).hom

/-- The definition of `x ⊗ 𝟙_c`. -/
theorem unitWhiskerHom_def (c : C) (x : (⟨𝟙_ C⟩ : TowerLimit A) ⟶ ⟨𝟙_ C⟩) :
    unitWhiskerHom c x = ofHom A (λ_ c).inv ≫ whiskerRight x c ≫ ofHom A (λ_ c).hom :=
  rfl

/-- `𝟙 ⊗ 𝟙_c` is the identity. -/
theorem unitWhiskerHom_id (c : C) : unitWhiskerHom (A := A) c (𝟙 _) = 𝟙 _ := by
  rw [unitWhiskerHom_def, whiskerRight_id]
  exact (congrArg (ofHom A (λ_ c).inv ≫ ·) (Category.id_comp _)).trans
    (ofHom_inv_comp_ofHom_hom _)

/-- `x ↦ x ⊗ 𝟙_c` respects composition. -/
theorem unitWhiskerHom_comp (c : C) (x y : (⟨𝟙_ C⟩ : TowerLimit A) ⟶ ⟨𝟙_ C⟩) :
    unitWhiskerHom c (x ≫ y) = unitWhiskerHom c x ≫ unitWhiskerHom c y := by
  rw [unitWhiskerHom_def, unitWhiskerHom_def, unitWhiskerHom_def, whiskerRight_comp]
  simp only [Category.assoc]
  rw [← Category.assoc (ofHom A (λ_ c).hom), ofHom_hom_comp_ofHom_inv]
  exact congrArg (ofHom A (λ_ c).inv ≫ whiskerRight x c ≫ ·) (Category.id_comp _).symm

/-- `x ↦ x ⊗ 𝟙_c` is additive. -/
theorem unitWhiskerHom_add (c : C) (x y : (⟨𝟙_ C⟩ : TowerLimit A) ⟶ ⟨𝟙_ C⟩) :
    unitWhiskerHom c (x + y) = unitWhiskerHom c x + unitWhiskerHom c y := by
  rw [unitWhiskerHom_def, unitWhiskerHom_def, unitWhiskerHom_def, whiskerRight_add]
  simp only [Preadditive.add_comp, Preadditive.comp_add]

/-- `x ↦ x ⊗ 𝟙_c` is linear. -/
theorem unitWhiskerHom_smul (c : C) (r : ℂ) (x : (⟨𝟙_ C⟩ : TowerLimit A) ⟶ ⟨𝟙_ C⟩) :
    unitWhiskerHom c (r • x) = r • unitWhiskerHom c x := by
  rw [unitWhiskerHom_def, unitWhiskerHom_def, whiskerRight_smul]
  simp only [Linear.smul_comp, Linear.comp_smul]

/-- A morphism of `C` commutes with `x ⊗ 𝟙`. -/
theorem unitWhiskerHom_comp_ofHom {c d : C} (x : (⟨𝟙_ C⟩ : TowerLimit A) ⟶ ⟨𝟙_ C⟩)
    (g : c ⟶ d) : unitWhiskerHom c x ≫ ofHom A g = ofHom A g ≫ unitWhiskerHom d x := by
  rw [unitWhiskerHom_def, unitWhiskerHom_def]
  simp only [Category.assoc]
  rw [← ofHom_comp, ← leftUnitor_naturality, ofHom_comp, ← Category.assoc (ofHom A g),
    ← ofHom_comp g, leftUnitor_inv_naturality, ofHom_comp (λ_ c).inv]
  simp only [Category.assoc]
  exact congrArg (ofHom A (λ_ c).inv ≫ ·)
    ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ ofHom A (λ_ d).hom) (whiskerRight_comp_ofHom_whiskerLeft x g)).trans
        (Category.assoc _ _ _)))

section Dagger

variable [IsFusion ℂ C] [DaggerCategory C] [IsUnitaryFusion C]

/-- `x ↦ x ⊗ 𝟙_c` commutes with the dagger. -/
theorem dagger_unitWhiskerHom (c : C) (x : (⟨𝟙_ C⟩ : TowerLimit A) ⟶ ⟨𝟙_ C⟩) :
    dagger (unitWhiskerHom c x) = unitWhiskerHom c (dagger x) := by
  rw [unitWhiskerHom_def, unitWhiskerHom_def, dagger_comp, dagger_comp, dagger_ofHom,
    dagger_ofHom, TowerLimit.dagger_whiskerRight, IsUnitaryFusion.dagger_leftUnitor_inv,
    IsUnitaryFusion.dagger_leftUnitor, Category.assoc]

/-- `x ↦ x ⊗ 𝟙_c`, from `N₀ = End_𝔇(𝟙)` to `End_𝔇(c)`, as a star-algebra homomorphism. -/
noncomputable def unitWhisker (A : C) (c : C) :
    towerAlg A →⋆ₐ[ℂ] End (⟨c⟩ : TowerLimit A) where
  toFun x := unitWhiskerHom c x
  map_one' := unitWhiskerHom_id c
  map_mul' x y := unitWhiskerHom_comp c y x
  map_zero' := by
    have h := unitWhiskerHom_smul (A := A) c 0 0
    rwa [zero_smul, zero_smul] at h
  map_add' x y := unitWhiskerHom_add c x y
  commutes' r := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
    exact (unitWhiskerHom_smul c r (𝟙 _)).trans (congrArg (r • ·) (unitWhiskerHom_id c))
  map_star' x := (congrArg (unitWhiskerHom c) (DaggerCategory.star_end_eq x)).trans
    ((dagger_unitWhiskerHom c x).symm.trans (DaggerCategory.star_end_eq (unitWhiskerHom c x)).symm)

/-- The value of `unitWhisker A c` at `x` is `x ⊗ 𝟙_c`. -/
theorem unitWhisker_eq_unitWhiskerHom (c : C) (x : towerAlg A) :
    (unitWhisker A c x : (⟨c⟩ : TowerLimit A) ⟶ ⟨c⟩) = unitWhiskerHom c x := by
  simp only [unitWhisker, StarAlgHom.coe_mk]

/-- The value of `unitWhisker A c` at `x`: the morphism `x ⊗ 𝟙_c` of `𝟙 ⊗ c` conjugated by the
left unitor. -/
theorem unitWhisker_apply (c : C) (x : (⟨𝟙_ C⟩ : TowerLimit A) ⟶ ⟨𝟙_ C⟩) :
    unitWhisker A c x =
      (ofHom A (λ_ c).inv ≫ whiskerRight x c ≫ ofHom A (λ_ c).hom :
        (⟨c⟩ : TowerLimit A) ⟶ ⟨c⟩) :=
  (unitWhisker_eq_unitWhiskerHom c x).trans (unitWhiskerHom_def c x)

/-- A morphism of `C` commutes with `x ⊗ 𝟙`. -/
theorem unitWhisker_comp_ofHom {c d : C} (x : towerAlg A) (g : c ⟶ d) :
    (unitWhisker A c x : (⟨c⟩ : TowerLimit A) ⟶ ⟨c⟩) ≫ ofHom A g =
      ofHom A g ≫ (unitWhisker A d x : (⟨d⟩ : TowerLimit A) ⟶ ⟨d⟩) := by
  rw [unitWhisker_eq_unitWhiskerHom, unitWhisker_eq_unitWhiskerHom]
  exact unitWhiskerHom_comp_ofHom x g

end Dagger

/-- On the unit object `x ⊗ 𝟙` is `x`. -/
theorem unitWhiskerHom_unit (x : (⟨𝟙_ C⟩ : TowerLimit A) ⟶ ⟨𝟙_ C⟩) :
    unitWhiskerHom (𝟙_ C) x = x := by
  rw [unitWhiskerHom_def, whiskerRight_unit, unitors_equal, unitors_inv_equal]
  simp only [Category.assoc]
  rw [ofHom_inv_comp_ofHom_hom]
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ x ≫ 𝟙 _) (ofHom_inv_comp_ofHom_hom (ρ_ (𝟙_ C)))).trans
      ((Category.id_comp _).trans (Category.comp_id x)))

/-- `x ⊗ 𝟙_{c ⊗ d}` is `(x ⊗ 𝟙_c) ⊗ 𝟙_d`. -/
theorem unitWhiskerHom_tensor (c d : C) (x : (⟨𝟙_ C⟩ : TowerLimit A) ⟶ ⟨𝟙_ C⟩) :
    unitWhiskerHom (c ⊗ d) x = whiskerRight (unitWhiskerHom c x) d := by
  rw [unitWhiskerHom_def, unitWhiskerHom_def, whiskerRight_comp, whiskerRight_comp,
    whiskerRight_ofHom, whiskerRight_ofHom, whiskerRight_tensor, leftUnitor_inv_whiskerRight,
    leftUnitor_whiskerRight, ofHom_comp, ofHom_comp]
  simp only [Category.assoc]

end TowerLimit

section Sector

variable [IsFusion ℂ C] [DaggerCategory C] [IsUnitaryFusion C] {A : C}

namespace TowerFrame

open TowerLimit

/-- The frame relation between two morphisms: `∑ f_k f_k† = 𝟙_c` inserted in a composite through
`c`. -/
theorem sum_comp_dagger_comp {c : C} (F : TowerFrame A c) {p q : TowerLimit A}
    (g : p ⟶ ⟨c⟩) (h : (⟨c⟩ : TowerLimit A) ⟶ q) :
    ∑ k, (g ≫ dagger (F.f k)) ≫ F.f k ≫ h = g ≫ h := by
  have e : ∀ k, (g ≫ dagger (F.f k)) ≫ F.f k ≫ h = g ≫ (dagger (F.f k) ≫ F.f k) ≫ h := fun k => by
    simp only [Category.assoc]
  simp only [e]
  rw [← Preadditive.comp_sum, ← Preadditive.sum_comp, F.sum_dagger_comp, Category.id_comp]

/-- The entry `f_a† (x ⊗ 𝟙_c) f_b` of the sector of a frame, as a morphism of the limit
category. -/
noncomputable def sectorEntry {c : C} (F : TowerFrame A c)
    (x : (⟨𝟙_ C⟩ : TowerLimit A) ⟶ ⟨𝟙_ C⟩) (a b : F.J) : (⟨𝟙_ C⟩ : TowerLimit A) ⟶ ⟨𝟙_ C⟩ :=
  F.f b ≫ unitWhiskerHom c x ≫ dagger (F.f a)

/-- The definition of the entries of the sector. -/
theorem sectorEntry_def {c : C} (F : TowerFrame A c) (x : (⟨𝟙_ C⟩ : TowerLimit A) ⟶ ⟨𝟙_ C⟩)
    (a b : F.J) : F.sectorEntry x a b = F.f b ≫ unitWhiskerHom c x ≫ dagger (F.f a) :=
  rfl

/-- The entries of the sector are linear in `x`. -/
theorem sectorEntry_smul {c : C} (F : TowerFrame A c) (r : ℂ)
    (x : (⟨𝟙_ C⟩ : TowerLimit A) ⟶ ⟨𝟙_ C⟩) (a b : F.J) :
    F.sectorEntry (r • x) a b = r • F.sectorEntry x a b := by
  rw [sectorEntry_def, sectorEntry_def, unitWhiskerHom_smul, Linear.smul_comp, Linear.comp_smul]

/-- The entries of the sector are additive in `x`. -/
theorem sectorEntry_add {c : C} (F : TowerFrame A c) (x y : (⟨𝟙_ C⟩ : TowerLimit A) ⟶ ⟨𝟙_ C⟩)
    (a b : F.J) : F.sectorEntry (x + y) a b = F.sectorEntry x a b + F.sectorEntry y a b := by
  rw [sectorEntry_def, sectorEntry_def, sectorEntry_def, unitWhiskerHom_add, Preadditive.add_comp,
    Preadditive.comp_add]

/-- The entries of the sector at `0` vanish. -/
theorem sectorEntry_zero {c : C} (F : TowerFrame A c) (a b : F.J) :
    F.sectorEntry 0 a b = 0 := by
  have h := F.sectorEntry_smul 0 0 a b
  rwa [zero_smul, zero_smul] at h

/-- The sector is multiplicative: the matrix product of the sectors at `x` and `y`, entrywise in
the limit category. -/
theorem sum_sectorEntry_comp {c : C} (F : TowerFrame A c)
    (x y : (⟨𝟙_ C⟩ : TowerLimit A) ⟶ ⟨𝟙_ C⟩) (a b : F.J) :
    ∑ k, F.sectorEntry y k b ≫ F.sectorEntry x a k = F.sectorEntry (y ≫ x) a b := by
  have e : ∀ k, F.sectorEntry y k b ≫ F.sectorEntry x a k =
      ((F.f b ≫ unitWhiskerHom c y) ≫ dagger (F.f k)) ≫
        F.f k ≫ unitWhiskerHom c x ≫ dagger (F.f a) := fun k => by
    rw [sectorEntry_def, sectorEntry_def]
    simp only [Category.assoc]
  simp only [e]
  rw [sum_comp_dagger_comp, sectorEntry_def, unitWhiskerHom_comp, Category.assoc, Category.assoc]

/-- The dagger of an entry of the sector is the transposed entry of the sector at the dagger. -/
theorem dagger_sectorEntry {c : C} (F : TowerFrame A c) (x : (⟨𝟙_ C⟩ : TowerLimit A) ⟶ ⟨𝟙_ C⟩)
    (a b : F.J) : dagger (F.sectorEntry x a b) = F.sectorEntry (dagger x) b a := by
  rw [sectorEntry_def, sectorEntry_def, dagger_comp, dagger_comp, dagger_dagger,
    dagger_unitWhiskerHom, Category.assoc]

/-- The sector of a frame: `λ(x)_{ab} = f_a† (x ⊗ 𝟙_c) f_b`, a homomorphism of star-algebras that
does not respect the unit. -/
noncomputable def sector {c : C} (F : TowerFrame A c) :
    towerAlg A →⋆ₙₐ[ℂ] Matrix F.J F.J (towerAlg A) where
  toFun x := Matrix.of fun a b => F.sectorEntry x a b
  map_smul' r x := by
    ext a b
    rw [Matrix.of_apply, MonoidHom.id_apply, Matrix.smul_apply, Matrix.of_apply]
    exact F.sectorEntry_smul r x a b
  map_zero' := by
    ext a b
    rw [Matrix.of_apply, Matrix.zero_apply]
    exact F.sectorEntry_zero a b
  map_add' x y := by
    ext a b
    rw [Matrix.of_apply, Matrix.add_apply, Matrix.of_apply, Matrix.of_apply]
    exact F.sectorEntry_add x y a b
  map_mul' x y := by
    ext a b
    rw [Matrix.of_apply, Matrix.mul_apply]
    simp only [Matrix.of_apply]
    exact (F.sum_sectorEntry_comp x y a b).symm
  map_star' x := by
    ext a b
    rw [Matrix.of_apply, Matrix.star_apply, Matrix.of_apply]
    exact (congrArg (fun t => F.sectorEntry t a b) (DaggerCategory.star_end_eq x)).trans
      ((F.dagger_sectorEntry x b a).symm.trans
        (DaggerCategory.star_end_eq (F.sectorEntry x b a)).symm)

/-- The entries of the sector of a frame. -/
theorem sector_apply_eq_sectorEntry {c : C} (F : TowerFrame A c) (x : towerAlg A) (a b : F.J) :
    F.sector x a b = F.sectorEntry x a b :=
  rfl

/-- The entries of the sector of a frame: `λ(x)_{ab} = f_a† (x ⊗ 𝟙_c) f_b`. -/
theorem sector_apply {c : C} (F : TowerFrame A c) (x : towerAlg A) (a b : F.J) :
    F.sector x a b =
      (F.f b ≫ (unitWhisker A c x : (⟨c⟩ : TowerLimit A) ⟶ ⟨c⟩) ≫ dagger (F.f a) :
        (⟨𝟙_ C⟩ : TowerLimit A) ⟶ ⟨𝟙_ C⟩) := by
  rw [sector_apply_eq_sectorEntry, sectorEntry_def, unitWhisker_eq_unitWhiskerHom]

/-- The sector of the frame of the unit object is the diagonal embedding. -/
theorem sector_unit (x : towerAlg A) : (unit A).sector x = Matrix.of fun _ _ => x := by
  ext a b
  rw [sector_apply_eq_sectorEntry, sectorEntry_def, Matrix.of_apply]
  have h : (unit A).f = fun _ => 𝟙 (⟨𝟙_ C⟩ : TowerLimit A) := rfl
  rw [h, dagger_id, Category.id_comp, Category.comp_id, unitWhiskerHom_unit]

/-- The sector of a product frame is the composite of the sectors: the sector of the second
frame applied to the entries of the sector of the first. -/
theorem sector_tensor {c d : C} (F : TowerFrame A c) (G : TowerFrame A d) (x : towerAlg A)
    (p q : F.J × G.J) :
    (F.tensor G).sector x p q = G.sector (F.sector x p.1 q.1) p.2 q.2 := by
  have hf : ∀ r : F.J × G.J, (F.tensor G).f r =
      G.f r.2 ≫ ofHom A (λ_ d).inv ≫ whiskerRight (F.f r.1) d := fun _ => rfl
  have h1 : (F.tensor G).sector x p q =
      (F.tensor G).f q ≫ unitWhiskerHom (c ⊗ d) x ≫ dagger ((F.tensor G).f p) :=
    (sector_apply_eq_sectorEntry (F.tensor G) x p q).trans (sectorEntry_def (F.tensor G) x p q)
  have h2 : G.sector (F.sector x p.1 q.1) p.2 q.2 =
      G.f q.2 ≫ unitWhiskerHom d (F.f q.1 ≫ unitWhiskerHom c x ≫ dagger (F.f p.1)) ≫
        dagger (G.f p.2) := by
    rw [sector_apply_eq_sectorEntry, sector_apply_eq_sectorEntry, sectorEntry_def, sectorEntry_def]
  rw [h1, h2, hf, hf, unitWhiskerHom_tensor, dagger_comp, dagger_comp, dagger_ofHom,
    TowerLimit.dagger_whiskerRight, IsUnitaryFusion.dagger_leftUnitor_inv,
    unitWhiskerHom_def d, whiskerRight_comp, whiskerRight_comp]
  simp only [Category.assoc]

end TowerFrame

end Sector

end TensorCat
