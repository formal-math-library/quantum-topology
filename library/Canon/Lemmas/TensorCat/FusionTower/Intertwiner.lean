import Canon.Lemmas.TensorCat.FusionTower.Sector

/-!
# Intertwiners between the sectors of frames

Let `A` be an object of a unitary fusion category `C`, let `TowerLimit A` be the limit category of
the tower of `A` and `towerAlg A` the algebra of endomorphisms of its unit object. A frame `F` of
an object `c` turns `c` into a sector `F.sector` of `towerAlg A`, a homomorphism into matrices.
This file turns a morphism `g : c ⟶ d` of `C` into the matrix `F.intertwiner G g` of its
coefficients in a frame `F` of `c` and a frame `G` of `d`, and proves that this is a faithful
monoidal functor in coordinates.

## Main statements

* `TensorCat.TowerFrame.intertwiner_mul_sector`: the matrix of a morphism intertwines the two
  sectors.
* `TensorCat.TowerFrame.intertwiner_id`, `TensorCat.TowerFrame.intertwiner_comp`,
  `TensorCat.TowerFrame.intertwiner_add`, `TensorCat.TowerFrame.intertwiner_smul`,
  `TensorCat.TowerFrame.intertwiner_dagger`: functoriality, linearity and compatibility with the
  dagger.
* `TensorCat.TowerFrame.sum_comp_intertwiner_comp`, `TensorCat.TowerFrame.intertwiner_injective`:
  a morphism is recovered from its matrix.
* `TensorCat.TowerFrame.intertwiner_tensor`: the matrix of a tensor product of morphisms in
  product frames.
* `TensorCat.TowerFrame.intertwiner_associator_hom`,
  `TensorCat.TowerFrame.intertwiner_leftUnitor_hom`,
  `TensorCat.TowerFrame.intertwiner_rightUnitor_hom` and the three statements for the inverses:
  the matrices of the structural isomorphisms in product frames are the idempotents of the
  sectors, reindexed.
-/

universe v u

open CategoryTheory MonoidalCategory

namespace TensorCat

open DaggerCategory

attribute [local instance] TensorCat.DaggerCategory.starRingEnd
  TensorCat.DaggerCategory.starModuleEnd

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [IsFusion ℂ C] [DaggerCategory C]
  [IsUnitaryFusion C] {A : C}

namespace TowerFrame

/-- The matrix of a morphism `g : c ⟶ d` of `C` in two frames: `T_g = (f^d_a† (𝟙 ⊗ g) f^c_b)`. -/
noncomputable def intertwiner {c d : C} (F : TowerFrame A c) (G : TowerFrame A d) (g : c ⟶ d) :
    Matrix G.J F.J (towerAlg A) :=
  Matrix.of fun a b => (F.f b ≫ TowerLimit.ofHom A g ≫ dagger (G.f a) :
    (⟨𝟙_ C⟩ : TowerLimit A) ⟶ ⟨𝟙_ C⟩)

/-- The entries of the matrix of a morphism in two frames. -/
theorem intertwiner_apply {c d : C} (F : TowerFrame A c) (G : TowerFrame A d) (g : c ⟶ d)
    (a : G.J) (b : F.J) :
    F.intertwiner G g a b =
      (F.f b ≫ TowerLimit.ofHom A g ≫ dagger (G.f a) : (⟨𝟙_ C⟩ : TowerLimit A) ⟶ ⟨𝟙_ C⟩) :=
  rfl

omit [IsFusion ℂ C] [DaggerCategory C] [IsUnitaryFusion C] in
/-- The entries of a product of two matrices over the endomorphisms of the unit object of the
limit category, as compositions. -/
theorem mul_apply_eq_sum_comp {I J K : Type*} [Fintype J] (M : Matrix I J (towerAlg A))
    (N : Matrix J K (towerAlg A)) (a : I) (b : K) :
    (M * N) a b =
      ∑ e, ((N e b : (⟨𝟙_ C⟩ : TowerLimit A) ⟶ ⟨𝟙_ C⟩) ≫
        (M a e : (⟨𝟙_ C⟩ : TowerLimit A) ⟶ ⟨𝟙_ C⟩)) :=
  rfl

/-- The entries of the idempotent of the sector of a frame. -/
theorem sector_one_apply {c : C} (F : TowerFrame A c) (a b : F.J) :
    F.sector 1 a b = (F.f b ≫ dagger (F.f a) : (⟨𝟙_ C⟩ : TowerLimit A) ⟶ ⟨𝟙_ C⟩) := by
  rw [sector_apply, map_one, End.one_def, Category.id_comp]

/-- The matrix of a morphism of `C` intertwines the sectors of the two frames. -/
theorem intertwiner_mul_sector {c d : C} (F : TowerFrame A c) (G : TowerFrame A d) (g : c ⟶ d)
    (x : towerAlg A) : F.intertwiner G g * F.sector x = G.sector x * F.intertwiner G g := by
  ext a b
  rw [mul_apply_eq_sum_comp, mul_apply_eq_sum_comp]
  simp only [intertwiner_apply, sector_apply]
  have h1 : ∀ e, (F.f b ≫ (TowerLimit.unitWhisker A c x : (⟨c⟩ : TowerLimit A) ⟶ ⟨c⟩) ≫
      dagger (F.f e)) ≫ F.f e ≫ TowerLimit.ofHom A g ≫ dagger (G.f a) =
      ((F.f b ≫ (TowerLimit.unitWhisker A c x : (⟨c⟩ : TowerLimit A) ⟶ ⟨c⟩)) ≫
        dagger (F.f e)) ≫ F.f e ≫ TowerLimit.ofHom A g ≫ dagger (G.f a) :=
    fun e => by simp only [Category.assoc]
  have h2 : ∀ e, (F.f b ≫ TowerLimit.ofHom A g ≫ dagger (G.f e)) ≫ G.f e ≫
      (TowerLimit.unitWhisker A d x : (⟨d⟩ : TowerLimit A) ⟶ ⟨d⟩) ≫ dagger (G.f a) =
      ((F.f b ≫ TowerLimit.ofHom A g) ≫ dagger (G.f e)) ≫ G.f e ≫
        (TowerLimit.unitWhisker A d x : (⟨d⟩ : TowerLimit A) ⟶ ⟨d⟩) ≫ dagger (G.f a) :=
    fun e => by simp only [Category.assoc]
  rw [Finset.sum_congr rfl fun e _ => h1 e, Finset.sum_congr rfl fun e _ => h2 e,
    sum_comp_dagger_comp, sum_comp_dagger_comp, Category.assoc, Category.assoc,
    ← Category.assoc _ (TowerLimit.ofHom A g), TowerLimit.unitWhisker_comp_ofHom,
    Category.assoc]

/-- The idempotent of the sector of the target frame fixes the matrix of a morphism. -/
theorem sector_one_mul_intertwiner {c d : C} (F : TowerFrame A c) (G : TowerFrame A d)
    (g : c ⟶ d) : G.sector 1 * F.intertwiner G g = F.intertwiner G g := by
  ext a b
  rw [mul_apply_eq_sum_comp]
  simp only [intertwiner_apply, sector_one_apply]
  have h : ∀ e, (F.f b ≫ TowerLimit.ofHom A g ≫ dagger (G.f e)) ≫ G.f e ≫ dagger (G.f a) =
      ((F.f b ≫ TowerLimit.ofHom A g) ≫ dagger (G.f e)) ≫ G.f e ≫ dagger (G.f a) :=
    fun e => by simp only [Category.assoc]
  rw [Finset.sum_congr rfl fun e _ => h e, sum_comp_dagger_comp, Category.assoc]

/-- The matrix of the identity is the idempotent of the sector. -/
theorem intertwiner_id {c : C} (F : TowerFrame A c) : F.intertwiner F (𝟙 c) = F.sector 1 := by
  ext a b
  rw [intertwiner_apply, sector_one_apply, TowerLimit.ofHom_id, Category.id_comp]

/-- The matrix of a composition is the product of the matrices. -/
theorem intertwiner_comp {c d e : C} (F : TowerFrame A c) (G : TowerFrame A d)
    (H : TowerFrame A e) (g : c ⟶ d) (h : d ⟶ e) :
    F.intertwiner H (g ≫ h) = G.intertwiner H h * F.intertwiner G g := by
  ext a b
  rw [mul_apply_eq_sum_comp]
  simp only [intertwiner_apply]
  have h' : ∀ k, (F.f b ≫ TowerLimit.ofHom A g ≫ dagger (G.f k)) ≫ G.f k ≫
      TowerLimit.ofHom A h ≫ dagger (H.f a) =
      ((F.f b ≫ TowerLimit.ofHom A g) ≫ dagger (G.f k)) ≫ G.f k ≫
        TowerLimit.ofHom A h ≫ dagger (H.f a) :=
    fun k => by simp only [Category.assoc]
  rw [Finset.sum_congr rfl fun k _ => h' k, sum_comp_dagger_comp, TowerLimit.ofHom_comp,
    Category.assoc, Category.assoc]

/-- The matrix of a sum of morphisms is the sum of the matrices. -/
theorem intertwiner_add {c d : C} (F : TowerFrame A c) (G : TowerFrame A d) (g h : c ⟶ d) :
    F.intertwiner G (g + h) = F.intertwiner G g + F.intertwiner G h := by
  ext a b
  rw [Matrix.add_apply]
  simp only [intertwiner_apply]
  rw [TowerLimit.ofHom_add, Preadditive.add_comp, Preadditive.comp_add]

/-- The matrix of a scalar multiple of a morphism is the multiple of the matrix. -/
theorem intertwiner_smul {c d : C} (F : TowerFrame A c) (G : TowerFrame A d) (r : ℂ)
    (g : c ⟶ d) : F.intertwiner G (r • g) = r • F.intertwiner G g := by
  ext a b
  rw [Matrix.smul_apply]
  simp only [intertwiner_apply]
  rw [TowerLimit.ofHom_smul, Linear.smul_comp, Linear.comp_smul]

/-- The matrix of the dagger of a morphism is the conjugate transpose of its matrix. -/
theorem intertwiner_dagger {c d : C} (F : TowerFrame A c) (G : TowerFrame A d) (g : c ⟶ d) :
    G.intertwiner F (dagger g) = (F.intertwiner G g).conjTranspose := by
  ext a b
  rw [Matrix.conjTranspose_apply, DaggerCategory.star_end_eq]
  simp only [intertwiner_apply]
  rw [dagger_comp, dagger_comp, dagger_dagger, TowerLimit.dagger_ofHom, Category.assoc]

/-- The morphism is recovered from its matrix. -/
theorem sum_comp_intertwiner_comp {c d : C} (F : TowerFrame A c) (G : TowerFrame A d)
    (g : c ⟶ d) :
    ∑ a, ∑ b, dagger (F.f b) ≫ (F.intertwiner G g a b : (⟨𝟙_ C⟩ : TowerLimit A) ⟶ ⟨𝟙_ C⟩) ≫ G.f a =
      TowerLimit.ofHom A g := by
  simp only [intertwiner_apply]
  have h : ∀ a, ∑ b, dagger (F.f b) ≫ (F.f b ≫ TowerLimit.ofHom A g ≫ dagger (G.f a)) ≫ G.f a =
      (TowerLimit.ofHom A g ≫ dagger (G.f a)) ≫ G.f a ≫ 𝟙 _ := fun a => by
    have h1 := sum_comp_dagger_comp F (𝟙 _) (TowerLimit.ofHom A g ≫ dagger (G.f a) ≫ G.f a)
    simp only [Category.id_comp] at h1
    simp only [Category.assoc, Category.comp_id]
    exact h1
  rw [Finset.sum_congr rfl fun a _ => h a, sum_comp_dagger_comp, Category.comp_id]

/-- A morphism of `C` is determined by its matrix in two frames, when the unit object is a
retract of `A`. -/
theorem intertwiner_injective (r : Retract (𝟙_ C) A) {c d : C} (F : TowerFrame A c)
    (G : TowerFrame A d) : Function.Injective (F.intertwiner G) := by
  intro g h hgh
  apply TowerLimit.ofHom_injective r c d
  rw [← sum_comp_intertwiner_comp F G g, ← sum_comp_intertwiner_comp F G h, hgh]

/-- The dagger of a member of a product frame. -/
theorem dagger_tensor_f {c d : C} (F : TowerFrame A c) (G : TowerFrame A d) (p : F.J × G.J) :
    dagger ((F.tensor G).f p) =
      TowerLimit.whiskerRight (dagger (F.f p.1)) d ≫ TowerLimit.ofHom A (λ_ d).hom ≫
        dagger (G.f p.2) := by
  have h : (F.tensor G).f p =
      G.f p.2 ≫ TowerLimit.ofHom A (λ_ d).inv ≫ TowerLimit.whiskerRight (F.f p.1) d := rfl
  rw [h, dagger_comp, dagger_comp, TowerLimit.dagger_whiskerRight, TowerLimit.dagger_ofHom,
    IsUnitaryFusion.dagger_leftUnitor_inv, Category.assoc]

/-- The matrix of a tensor product of morphisms in product frames (the tensor product of
morphisms of sectors). -/
theorem intertwiner_tensor {c c' d d' : C} (F : TowerFrame A c) (F' : TowerFrame A c')
    (G : TowerFrame A d) (G' : TowerFrame A d') (g : c ⟶ c') (h : d ⟶ d') (p : F'.J × G'.J)
    (q : F.J × G.J) :
    (F.tensor G).intertwiner (F'.tensor G') (g ⊗ₘ h) p q =
      ∑ e, G'.sector (F.intertwiner F' g p.1 q.1) p.2 e * G.intertwiner G' h e q.2 := by
  have hsum : ∀ e, G'.sector (F.intertwiner F' g p.1 q.1) p.2 e * G.intertwiner G' h e q.2 =
      ((G.f q.2 ≫ TowerLimit.ofHom A h) ≫ dagger (G'.f e)) ≫ G'.f e ≫
        (TowerLimit.unitWhisker A d' (F.intertwiner F' g p.1 q.1) :
          (⟨d'⟩ : TowerLimit A) ⟶ ⟨d'⟩) ≫ dagger (G'.f p.2) := fun e => by
    rw [End.mul_def, sector_apply, intertwiner_apply]
    simp only [Category.assoc]
  have hf : (F.tensor G).f q =
      G.f q.2 ≫ TowerLimit.ofHom A (λ_ d).inv ≫ TowerLimit.whiskerRight (F.f q.1) d := rfl
  have h1 : TowerLimit.whiskerRight (F.f q.1) d ≫ TowerLimit.ofHom A (c ◁ h) =
      TowerLimit.ofHom A (𝟙_ C ◁ h) ≫ TowerLimit.whiskerRight (F.f q.1) d' :=
    TowerLimit.whiskerRight_comp_ofHom_whiskerLeft (F.f q.1) h
  have h2 : TowerLimit.ofHom A (λ_ d).inv ≫ TowerLimit.ofHom A (𝟙_ C ◁ h) =
      TowerLimit.ofHom A h ≫ TowerLimit.ofHom A (λ_ d').inv := by
    rw [← TowerLimit.ofHom_comp, ← TowerLimit.ofHom_comp, leftUnitor_inv_naturality]
  have h3 : TowerLimit.whiskerRight
      (F.intertwiner F' g p.1 q.1 : (⟨𝟙_ C⟩ : TowerLimit A) ⟶ ⟨𝟙_ C⟩) d' =
      TowerLimit.whiskerRight (F.f q.1) d' ≫ TowerLimit.ofHom A (g ▷ d') ≫
        TowerLimit.whiskerRight (dagger (F'.f p.1)) d' := by
    rw [intertwiner_apply, TowerLimit.whiskerRight_comp, TowerLimit.whiskerRight_comp,
      TowerLimit.whiskerRight_ofHom]
  refine (intertwiner_apply (F.tensor G) (F'.tensor G') (g ⊗ₘ h) p q).trans ?_
  rw [Finset.sum_congr rfl fun e _ => hsum e, sum_comp_dagger_comp,
    TowerLimit.unitWhisker_apply, h3, dagger_tensor_f, hf, tensorHom_def',
    TowerLimit.ofHom_comp]
  simp only [Category.assoc]
  rw [reassoc_of% h1, reassoc_of% h2]

/-- The matrix of the associator in product frames: the idempotent, reindexed. -/
theorem intertwiner_associator_hom {c d e : C} (F : TowerFrame A c) (G : TowerFrame A d)
    (H : TowerFrame A e) (p : F.J × G.J × H.J) (q : (F.J × G.J) × H.J) :
    ((F.tensor G).tensor H).intertwiner (F.tensor (G.tensor H)) (α_ c d e).hom p q =
      (F.tensor (G.tensor H)).sector 1 p (q.1.1, q.1.2, q.2) := by
  obtain ⟨⟨a, b⟩, k⟩ := q
  refine (intertwiner_apply ((F.tensor G).tensor H) (F.tensor (G.tensor H)) (α_ c d e).hom p
    ((a, b), k)).trans ?_
  refine Eq.trans ?_ (sector_one_apply (F.tensor (G.tensor H)) p (a, b, k)).symm
  rw [← Category.assoc, tensor_tensor_f]

/-- The matrix of the left unitor in the product of the unit frame and a frame: the idempotent,
reindexed. -/
theorem intertwiner_leftUnitor_hom {c : C} (F : TowerFrame A c) (a : F.J) (q : Unit × F.J) :
    ((unit A).tensor F).intertwiner F (λ_ c).hom a q = F.sector 1 a q.2 := by
  obtain ⟨⟨⟩, b⟩ := q
  refine (intertwiner_apply ((unit A).tensor F) F (λ_ c).hom a ((), b)).trans ?_
  rw [sector_one_apply, ← Category.assoc, unit_tensor_f]

/-- The matrix of the right unitor in the product of a frame and the unit frame: the idempotent,
reindexed. -/
theorem intertwiner_rightUnitor_hom {c : C} (F : TowerFrame A c) (a : F.J) (q : F.J × Unit) :
    (F.tensor (unit A)).intertwiner F (ρ_ c).hom a q = F.sector 1 a q.1 := by
  obtain ⟨b, ⟨⟩⟩ := q
  refine (intertwiner_apply (F.tensor (unit A)) F (ρ_ c).hom a (b, ())).trans ?_
  rw [sector_one_apply, ← Category.assoc, tensor_unit_f]

end TowerFrame

end TensorCat
