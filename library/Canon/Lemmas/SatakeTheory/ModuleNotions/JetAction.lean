import Canon.Lemmas.LanglandsSatake.Exact.AmbientBaseChange
import Canon.Lemmas.SatakeTheory.ModuleNotions.JetGroupScheme
import Mathlib.CategoryTheory.Monoidal.Mod

/-!
# The jets act on the ambient of the lattices

The ambient variety of the lattices over the jets of a group is its product with the scheme of
jets. Through this isomorphism the jets, as a group scheme, act on the ambient.

## Main definitions

* `SatakeTheory.JetGroup.jetAmbientIso`: the ambient over the jets is the product.
* `SatakeTheory.JetGroup.jetModObj`: the action of the jets on the ambient.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CartesianMonoidalCategory HopfAlgebra MonObj MonoidalCategory
  LanglandsStatement LanglandsStatement.MatrixRealisation SatakePackage.LanglandsSatake WithConv

namespace SatakeTheory.JetGroup

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] (ρ : MatrixRealisation k H)
  (N : ℕ) (K : Type u) [CommRing K] [Algebra k K]

/-- The ambient over an algebra, over `k`. -/
abbrev ambientOver : Over (Spec (CommRingCat.of k)) :=
  (Over.map (Spec.map (CommRingCat.ofHom (algebraMap k K)))).obj (ρ.latticeAmbient N K)

/-- The map to the spectrum of the algebra. -/
abbrev ambientOverParameter : ambientOver ρ N K ⟶ specOver k K :=
  Over.homMk (ρ.latticeAmbient N K).hom rfl

/-- **The ambient over an algebra is the product** of its spectrum with the ambient. -/
def ambientOverIso : ambientOver ρ N K ≅ specOver k K ⊗ ρ.latticeAmbient N k :=
  Over.isoMk (LanglandsSatake.isPullback_ambientProjection ρ N K).flip.isoPullback
    ((LanglandsSatake.isPullback_ambientProjection ρ N K).flip.isoPullback_hom_fst_assoc _)

theorem ambientOverIso_hom_fst :
    (ambientOverIso ρ N K).hom ≫ fst _ _ = ambientOverParameter ρ N K :=
  Over.OverMorphism.ext
    (LanglandsSatake.isPullback_ambientProjection ρ N K).flip.isoPullback_hom_fst

theorem ambientOverIso_hom_snd :
    (ambientOverIso ρ N K).hom ≫ snd _ _ = ρ.ambientProjection N K :=
  Over.OverMorphism.ext
    (LanglandsSatake.isPullback_ambientProjection ρ N K).flip.isoPullback_hom_snd

/-- The ambient over the jets is their product with the ambient. -/
def jetAmbientIso : ambientOver ρ N (JetAlgebra k H (2 * N)) ≅
    affineJetScheme k H (2 * N) ⊗ ρ.latticeAmbient N k :=
  ambientOverIso ρ N (JetAlgebra k H (2 * N))

theorem jetAmbientIso_hom_snd : (jetAmbientIso ρ N).hom ≫ snd _ _ =
    ρ.ambientProjection N (JetAlgebra k H (2 * N)) :=
  ambientOverIso_hom_snd ρ N _

/-- **The action of the jets on the ambient**. -/
def jetAct : affineJetScheme k H (2 * N) ⊗ ρ.latticeAmbient N k ⟶ ρ.latticeAmbient N k :=
  (jetAmbientIso ρ N).inv ≫ ρ.ambientAction N

variable {K} {K' : Type u} [CommRing K'] [Algebra k K']

/-- The map of ambients given by a map of algebras and a family of invertible matrices. -/
def ambientOverMap (φ : K →ₐ[k] K') (C : ∀ j, Matrix (ρ.Slots j N) (ρ.Slots j N) K')
    (hC : ∀ j, ∃ D, C j * D = 1) : ambientOver ρ N K' ⟶ ambientOver ρ N K :=
  Over.homMk (ρ.ambientMap N φ.toRingHom C hC) (by
    rw [Over.map_obj_hom, Over.map_obj_hom, ← Category.assoc, ambientMap_hom, Category.assoc,
      ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    exact congrArg (fun f => _ ≫ Spec.map (CommRingCat.ofHom f)) φ.comp_algebraMap)

/-- A family of invertible matrices over an algebra moves the ambient. -/
def matrixAct (C : ∀ j, Matrix (ρ.Slots j N) (ρ.Slots j N) K) (hC : ∀ j, ∃ D, C j * D = 1) :
    ambientOver ρ N K ⟶ ρ.latticeAmbient N k :=
  Over.homMk (ρ.ambientMap N (algebraMap k K) C hC) (ρ.ambientMap_hom N _ _ _)

theorem ambientOverMap_parameter (φ : K →ₐ[k] K')
    (C : ∀ j, Matrix (ρ.Slots j N) (ρ.Slots j N) K') (hC : ∀ j, ∃ D, C j * D = 1) :
    ambientOverMap ρ N φ C hC ≫ ambientOverParameter ρ N K =
      ambientOverParameter ρ N K' ≫ specOverMap φ :=
  Over.OverMorphism.ext (ρ.ambientMap_hom N φ.toRingHom C hC)

/-- Families of matrices multiply. -/
theorem ambientOverMap_matrixAct (φ : K →ₐ[k] K')
    {C : ∀ j, Matrix (ρ.Slots j N) (ρ.Slots j N) K'} (hC : ∀ j, ∃ D, C j * D = 1)
    {D : ∀ j, Matrix (ρ.Slots j N) (ρ.Slots j N) K} (hD : ∀ j, ∃ E, D j * E = 1)
    {E : ∀ j, Matrix (ρ.Slots j N) (ρ.Slots j N) K'} (hE : ∀ j, ∃ F, E j * F = 1)
    (h : ∀ j, C j * (D j).map φ = E j) :
    ambientOverMap ρ N φ C hC ≫ matrixAct ρ N D hD = matrixAct ρ N E hE := by
  refine Over.OverMorphism.ext ?_
  change ρ.ambientMap N φ.toRingHom C hC ≫ ρ.ambientMap N (algebraMap k K) D hD =
    ρ.ambientMap N (algebraMap k K') E hE
  rw [ambientMap_comp ρ N _ _ _ _ _ _ fun j =>
    ⟨_, (congrArg (· * _) (h j)).trans (hE j).choose_spec⟩]
  exact ρ.ambientMap_congr N φ.comp_algebraMap (funext h) _ _

theorem ambientProjection_eq_matrixAct :
    ρ.ambientProjection N K = matrixAct ρ N (fun _ => 1) fun _ => ⟨1, _root_.one_mul 1⟩ :=
  Over.OverMorphism.ext rfl

theorem ambientAction_eq_matrixAct : ρ.ambientAction N =
    matrixAct ρ N (fun j => ρ.jetMatrix j N) fun j => ρ.jetMatrix_rightInverse j N :=
  Over.OverMorphism.ext rfl

/-- A family of jets and a family of matrices, as a map to the ambient over the jets. -/
theorem ambientOverMap_jetAmbientIso (φ : JetAlgebra k H (2 * N) →ₐ[k] K)
    {C : ∀ j, Matrix (ρ.Slots j N) (ρ.Slots j N) K} (hC : ∀ j, ∃ D, C j * D = 1) :
    ambientOverMap ρ N φ C hC ≫ (jetAmbientIso ρ N).hom =
      lift (ambientOverParameter ρ N K ≫ jetFamily φ) (matrixAct ρ N C hC) := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · rw [lift_fst, Category.assoc]
    exact (congrArg (ambientOverMap ρ N φ C hC ≫ ·) (ambientOverIso_hom_fst ρ N _)).trans
      (ambientOverMap_parameter ρ N φ C hC)
  · rw [lift_snd, Category.assoc, jetAmbientIso_hom_snd, ambientProjection_eq_matrixAct]
    refine ambientOverMap_matrixAct ρ N φ hC _ hC fun j => ?_
    rw [Matrix.map_one _ (map_zero _) (map_one _), _root_.mul_one]

/-- **The action of a family of jets** on a moved ambient is by the product of the matrices. -/
theorem lift_jetFamily_jetAct (φ : JetAlgebra k H (2 * N) →ₐ[k] K)
    {C E : ∀ j, Matrix (ρ.Slots j N) (ρ.Slots j N) K} (hC : ∀ j, ∃ D, C j * D = 1)
    (hE : ∀ j, ∃ D, E j * D = 1) (h : ∀ j, C j * (ρ.jetMatrix j N).map φ = E j) :
    lift (ambientOverParameter ρ N K ≫ jetFamily φ) (matrixAct ρ N C hC) ≫ jetAct ρ N =
      matrixAct ρ N E hE := by
  rw [← ambientOverMap_jetAmbientIso, jetAct, Category.assoc, Iso.hom_inv_id_assoc,
    ambientAction_eq_matrixAct]
  exact ambientOverMap_matrixAct ρ N φ hC _ hE h

/-- The matrices of a family of jets are invertible. -/
theorem exists_jetMatrix_map_mul (φ : JetAlgebra k H (2 * N) →ₐ[k] K) (j : Fin ρ.count) :
    ∃ E, (ρ.jetMatrix j N).map φ * E = 1 := by
  obtain ⟨E, hE⟩ := ρ.jetMatrix_rightInverse j N
  exact ⟨E.map φ, by rw [← Matrix.map_mul, hE, Matrix.map_one _ (map_zero _) (map_one _)]⟩

/-- The law of the action, over an algebra with two families of jets. -/
theorem lift_mul_jetAct (ι₁ ι₂ : JetAlgebra k H (2 * N) →ₐ[k] K) :
    lift (ambientOverParameter ρ N K ≫ (jetFamily ι₁ * jetFamily ι₂)) (ρ.ambientProjection N K) ≫
        jetAct ρ N =
      lift (ambientOverParameter ρ N K ≫ jetFamily ι₁)
        (lift (ambientOverParameter ρ N K ≫ jetFamily ι₂) (ρ.ambientProjection N K) ≫
          jetAct ρ N) ≫ jetAct ρ N := by
  obtain ⟨φ, hφ⟩ := jetHom_surjective (toConv (jetHom ι₁) * toConv (jetHom ι₂)).ofConv
  have hφ' : toConv (jetHom φ) = toConv (jetHom ι₁) * toConv (jetHom ι₂) := congrArg toConv hφ
  rw [jetFamily_mul hφ', ambientProjection_eq_matrixAct,
    lift_jetFamily_jetAct ρ N ι₂ _ (exists_jetMatrix_map_mul ρ N ι₂) fun j => _root_.one_mul _,
    lift_jetFamily_jetAct ρ N φ _ (exists_jetMatrix_map_mul ρ N φ) fun j => _root_.one_mul _]
  exact (lift_jetFamily_jetAct ρ N ι₁ _ _ fun j => (jetMatrix_map_product ρ N ι₁ ι₂ φ
    ((toConv_jetHom_eq_mul_iff φ ι₁ ι₂).1 hφ') j).symm).symm

/-- The law of the action. -/
theorem mul_jetAct : μ[affineJetScheme k H (2 * N)] ▷ ρ.latticeAmbient N k ≫ jetAct ρ N =
    (α_ _ _ _).hom ≫ affineJetScheme k H (2 * N) ◁ jetAct ρ N ≫ jetAct ρ N := by
  have key {C : Type u} [CommRing C] [Algebra k C] (ι₁ ι₂ : JetAlgebra k H (2 * N) →ₐ[k] C)
      (h : IsIso (lift (jetFamily ι₁) (jetFamily ι₂))) :
      μ[affineJetScheme k H (2 * N)] ▷ ρ.latticeAmbient N k ≫ jetAct ρ N =
        (α_ _ _ _).hom ≫ affineJetScheme k H (2 * N) ◁ jetAct ρ N ≫ jetAct ρ N := by
    have e : (ambientOverIso ρ N C).hom =
        lift (ambientOverParameter ρ N C) (ρ.ambientProjection N C) :=
      CartesianMonoidalCategory.hom_ext _ _
        ((ambientOverIso_hom_fst ρ N C).trans (lift_fst _ _).symm)
        ((ambientOverIso_hom_snd ρ N C).trans (lift_snd _ _).symm)
    rw [← cancel_epi (lift (jetFamily ι₁) (jetFamily ι₂) ▷ ρ.latticeAmbient N k),
      ← cancel_epi (ambientOverIso ρ N C).hom, e, lift_whiskerRight_assoc, lift_whiskerRight_assoc,
      lift_whiskerRight_assoc, comp_lift, lift_lift_associator_hom_assoc, lift_whiskerLeft_assoc]
    refine Eq.trans ?_ (lift_mul_jetAct ρ N ι₁ ι₂)
    exact congrArg (fun g => lift g (ρ.ambientProjection N C) ≫ jetAct ρ N)
      (comp_lift_assoc (ambientOverParameter ρ N C) (jetFamily ι₁) (jetFamily ι₂) μ).symm
  exact key _ _ (isIso_lift_specOverMap (JetAlgebra k H (2 * N)) (JetAlgebra k H (2 * N)))

/-- Trivial families of jets have trivial matrices. -/
theorem jetMatrix_map_eq_one {φ : JetAlgebra k H (2 * N) →ₐ[k] K} (h : toConv (jetHom φ) = 1)
    (j : Fin ρ.count) : (ρ.jetMatrix j N).map φ = 1 := by
  have h' : toConv (jetHom φ) = toConv (jetHom φ) * toConv (jetHom φ) := by
    rw [h]
    exact (_root_.one_mul (1 : WithConv (H →ₐ[k] TruncatedSeries K (2 * N)))).symm
  have e := jetMatrix_map_product ρ N φ φ φ ((toConv_jetHom_eq_mul_iff φ φ φ).1 h') j
  obtain ⟨E, hE⟩ := exists_jetMatrix_map_mul ρ N φ j
  calc (ρ.jetMatrix j N).map φ = (ρ.jetMatrix j N).map φ * ((ρ.jetMatrix j N).map φ * E) := by
        rw [hE, _root_.mul_one]
    _ = 1 := by rw [← _root_.mul_assoc, ← e, hE]

/-- The projection from the ambient over the ground field is an epimorphism. -/
theorem epi_ambientProjection_self : Epi (ρ.ambientProjection N k) := by
  let s : ρ.latticeAmbient N k ⟶ specOver k k := Over.homMk (ρ.latticeAmbient N k).hom
    ((congrArg ((ρ.latticeAmbient N k).hom ≫ ·) (Spec.map_id (CommRingCat.of k))).trans
      (Category.comp_id _))
  have : IsSplitEpi (snd (specOver k k) (ρ.latticeAmbient N k)) :=
    ⟨⟨⟨lift s (𝟙 _), lift_snd _ _⟩⟩⟩
  rw [← ambientOverIso_hom_snd]
  infer_instance

/-- The trivial jet acts as the identity. -/
theorem one_jetAct : η[affineJetScheme k H (2 * N)] ▷ ρ.latticeAmbient N k ≫ jetAct ρ N =
    (λ_ (ρ.latticeAmbient N k)).hom := by
  obtain ⟨ε, hε⟩ := jetHom_surjective (m := 2 * N) (C := k)
    (1 : WithConv (H →ₐ[k] TruncatedSeries k (2 * N))).ofConv
  have hε' : toConv (jetHom ε) = 1 := congrArg toConv hε
  have := epi_ambientProjection_self ρ N
  rw [← Iso.inv_comp_eq_id, ← cancel_epi (ρ.ambientProjection N k), Category.comp_id]
  have h := lift_jetFamily_jetAct ρ N ε (C := fun _ => 1) (E := fun _ => 1)
    (fun _ => ⟨1, _root_.one_mul 1⟩) (fun _ => ⟨1, _root_.one_mul 1⟩) fun j => by
      rw [jetMatrix_map_eq_one ρ N hε', _root_.one_mul]
  rw [← ambientProjection_eq_matrixAct, jetFamily_eq_one hε'] at h
  refine Eq.trans ?_ h
  rw [← Category.assoc, ← Category.assoc]
  refine congrArg (· ≫ jetAct ρ N) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
  · rw [lift_fst, Category.assoc, whiskerRight_fst, ← Category.assoc]
    exact (congrArg (· ≫ η) (toUnit_unique _ _)).trans (Category.assoc _ _ _)
  · simp

/-- **The jets act on the ambient**, as a group. -/
instance jetModObj : ModObj (affineJetScheme k H (2 * N)) (ρ.latticeAmbient N k) where
  smul := jetAct ρ N
  one_smul := one_jetAct ρ N
  mul_smul := mul_jetAct ρ N

end SatakeTheory.JetGroup

end
