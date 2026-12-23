import Canon.Lemmas.MainEquivalence.Deformations.CoefficientSquares
import Canon.Lemmas.MainEquivalence.Deformations.DeformationClass
import Canon.Lemmas.MainEquivalence.Deformations.NaturalDerivation

/-!
# Operators that give the classes of deformations

Let `J` be a monoidal functor to the category of objects over a first-order deformation, as
inverse image along a first-order deformation of a point of a stack.  An operator `θ : M ⟶ M ⊗ t`
and a map from the image of `t` give a map with coefficients; `GivesClass` says that this is the
class of the deformation `J M`.  Such operators obey the Leibniz rule, change base and descend along
universal arrows, and then the connecting map of the deformation factors through `θ`.

## Main definitions and results

* `SatakeTheory.MainEquivalence.GivesClass`: the operator gives the class.
* `SatakeTheory.MainEquivalence.GivesClass.tensor`: the Leibniz rule.
* `SatakeTheory.MainEquivalence.exists_naturalDerivation`: the classes of all objects of a monoidal
  functor.
* `SatakeTheory.MainEquivalence.GivesClass.of_universal`: universal arrows.
* `SatakeTheory.MainEquivalence.GivesClass.exists_comp_boundary`: the connecting map.
-/

noncomputable section

open CategoryTheory Category MonoidalCategory Limits
open Functor.LaxMonoidal Functor.OplaxMonoidal LanglandsSpectral.RankOne

namespace SatakeTheory.MainEquivalence

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

variable {A K : Type*} [Category* A] [Category* K] [MonoidalCategory K]
  {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [Preadditive D] [HasShift D ℤ]
  [HasZeroObject D] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  {I : D ⥤ C} {S : C ⥤ D}

section

variable [I.Monoidal] {adj : I ⊣ S} {T : UnitTriangle adj} {R : A ⥤ D}

/-- Classes of isomorphic deformations. -/
theorem IsDeformationClass.of_iso {M M' : D} {x : I.obj M ⟶ I.obj M ⊗ T.degree}
    (hx : IsDeformationClass T R x) (e : M ≅ M') :
    IsDeformationClass T R (I.map e.inv ≫ x ≫ I.map e.hom ▷ T.degree) := by
  intro a f
  have h := (hx a (I.map e.hom ≫ f)).comp_left e.inv
  rw [← I.map_comp_assoc, Iso.inv_hom_id, I.map_id, id_comp, comp_whiskerRight] at h
  simpa only [assoc] using h

/-- A deformation has one class only. -/
theorem IsDeformationClass.unique [(R ⋙ I).EssSurj]
    [∀ a, IsIso (adj.projectionMap (R.obj a) (𝟙_ C))] {M : D}
    {x y : I.obj M ⟶ I.obj M ⊗ T.degree} (hx : IsDeformationClass T R x)
    (hy : IsDeformationClass T R y) : x = y := by
  simpa using hx.naturality hy (𝟙 M)

variable (T R) (J : K ⥤ D) [J.Monoidal] {t : K} (κ : (J ⋙ I).obj t ⟶ T.degree)

/-- An operator `θ : M ⟶ M ⊗ t` **gives the class** of the deformation `J M`, by means of a map from
the image of `t`. -/
def GivesClass {M : K} (θ : M ⟶ M ⊗ t) : Prop :=
  IsDeformationClass T R (M := J.obj M) (withCoefficients (J ⋙ I) θ κ)

variable {T R J κ}

/-- Constant deformations have class zero. -/
theorem givesClass_zero [Preadditive K] [S.LaxMonoidal] [Preadditive C] [I.Additive]
    [MonoidalPreadditive D] [MonoidalPreadditive C] [adj.IsMonoidal] [(R ⋙ I).Full] [J.Additive]
    {M : K} {a : A} (e : R.obj a ≅ J.obj M) : GivesClass T R J κ (0 : M ⟶ M ⊗ t) := by
  have h := (isDeformationClass_zero (T := T) (R := R) a).of_iso e
  unfold GivesClass
  convert h using 1
  simp [withCoefficients]

/-- **The connecting map after an operator that gives the class** of a deformation. -/
theorem GivesClass.exists_comp_boundary [MonoidalCategory A] [R.Monoidal] {N : K} {θ : N ⟶ N ⊗ t}
    (h : GivesClass T R J κ θ) (f : J.obj N ⟶ S.obj (𝟙_ C)) :
    ∃ ψ : J.obj (N ⊗ t) ⟶ S.obj T.degree, f ≫ T.boundary = J.map θ ≫ ψ := by
  obtain ⟨g, rfl⟩ := (adj.homEquiv _ _).surjective f
  have h₁ := (h (𝟙_ A) (g ≫ ε I ≫ I.map (ε R))).comp_right (η R)
  have h₂ := h₁.homEquiv_comp_boundary
  have h₃ : ((g ≫ ε I ≫ I.map (ε R)) ≫ I.map (η R)) ≫ η I = g := by
    simp [← Functor.map_comp]
  rw [h₃] at h₂
  rw [h₂]
  refine ⟨adj.homEquiv _ _ (δ (J ⋙ I) N t ≫ (J ⋙ I).obj N ◁ κ ≫
    (g ≫ ε I ≫ I.map (ε R)) ▷ T.degree ≫ I.map (η R) ▷ T.degree ≫ η I ▷ T.degree ≫
      (λ_ _).hom), ?_⟩
  rw [← adj.homEquiv_naturality_left]
  congr 1
  simp [withCoefficients]

/-- The direct image of the connecting map after an operator that gives the class. -/
theorem GivesClass.exists_comp_map_boundary [MonoidalCategory A] [R.Monoidal] {G : D ⥤ K}
    (adjJ : J ⊣ G) {N : K} {θ : N ⟶ N ⊗ t} (h : GivesClass T R J κ θ)
    (f : N ⟶ G.obj (S.obj (𝟙_ C))) :
    ∃ ψ : N ⊗ t ⟶ G.obj (S.obj T.degree), f ≫ G.map T.boundary = θ ≫ ψ := by
  obtain ⟨g, rfl⟩ := (adjJ.homEquiv _ _).surjective f
  obtain ⟨ψ, hψ⟩ := h.exists_comp_boundary g
  exact ⟨adjJ.homEquiv _ _ ψ, by
    rw [← adjJ.homEquiv_naturality_right, hψ, adjJ.homEquiv_naturality_left]⟩

/-- The coefficients of an operator may be mapped to other ones. -/
theorem givesClass_comp_whiskerLeft {t' : K} (τ : t ⟶ t') {κ : (J ⋙ I).obj t' ⟶ T.degree} {M : K}
    (θ : M ⟶ M ⊗ t) :
    GivesClass T R J κ (θ ≫ M ◁ τ) ↔ GivesClass T R J ((J ⋙ I).map τ ≫ κ) θ := by
  unfold GivesClass
  congr! 1
  simp only [withCoefficients, Functor.map_comp, assoc, MonoidalCategory.whiskerLeft_comp]
  rw [δ_natural_right_assoc]

/-- Operators with isomorphic coefficients. -/
theorem GivesClass.map_coefficients {t' : K} {τ : t' ⟶ t} {τ' : t ⟶ t'} (hτ : τ' ≫ τ = 𝟙 t)
    {κ' : (J ⋙ I).obj t' ⟶ T.degree} (h : I.map (J.map τ) ≫ κ = κ') {M : K} {θ : M ⟶ M ⊗ t}
    (hθ : GivesClass T R J κ θ) : GivesClass T R J κ' (θ ≫ M ◁ τ') := by
  rw [givesClass_comp_whiskerLeft, ← h]
  have : (J ⋙ I).map τ' ≫ I.map (J.map τ) ≫ κ = κ := by
    rw [Functor.comp_map, ← I.map_comp_assoc, ← J.map_comp, hτ]
    simp
  rwa [this]

section BaseChange

variable {A' K' : Type*} [Category* A'] [Category* K'] [MonoidalCategory K']
  {C' : Type u₃} [Category.{v₃} C'] [MonoidalCategory C'] {D' : Type u₄} [Category.{v₄} D']
  [MonoidalCategory D'] [Preadditive D'] [HasShift D' ℤ] [HasZeroObject D']
  [∀ n : ℤ, (shiftFunctor D' n).Additive] [Pretriangulated D'] {I' : D' ⥤ C'} [I'.Monoidal]
  {S' : C' ⥤ D'} {adj' : I' ⊣ S'} {T' : UnitTriangle adj'} {R' : A' ⥤ D'} {J' : K' ⥤ D'}
  [J'.Monoidal] {U : K ⥤ K'} [U.Monoidal] {F : D ⥤ D'} [F.Monoidal] {G : C ⥤ C'} [G.Monoidal]
  (b : U ⋙ J' ≅ J ⋙ F) [NatTrans.IsMonoidal b.hom] (c : F ⋙ I' ≅ I ⋙ G) [NatTrans.IsMonoidal c.hom]
  {l : G.obj T.degree ⟶ T'.degree} [(R ⋙ I).EssSurj] [(R' ⋙ I').Full] (hT : T.IsBaseChange T' c l)
  (hR : ∀ a, ∃ a', Nonempty (F.obj (R.obj a) ≅ R'.obj a'))

include hT hR

/-- **Operators that give classes change base.** -/
theorem GivesClass.baseChange {M : K} {θ : M ⟶ M ⊗ t} (h : GivesClass T R J κ θ) :
    GivesClass T' R' J' (I'.map (b.hom.app t) ≫ c.hom.app (J.obj t) ≫ G.map κ ≫ l)
      (U.map θ ≫ δ U M t) := by
  have h₁ := (IsDeformationClass.baseChange c hT hR h).of_iso (b.app M).symm
  exact (congrArg (IsDeformationClass T' R' (M := J'.obj (U.obj M)))
    (withCoefficients_square b c θ κ l)).mpr h₁

/-- **Operators that give classes descend along universal arrows.** -/
theorem GivesClass.of_universal [IsIso l] [(R ⋙ I).Full] [(R' ⋙ I').EssSurj]
    [∀ a, IsIso (adj.projectionMap (R.obj a) (𝟙_ C))]
    [∀ a, IsIso (adj'.projectionMap (R'.obj a) (𝟙_ C'))] {M : K'} {N : K} {m : M ⟶ U.obj N}
    (hm : ∀ {Z : C} (f g : I.obj (J.obj N) ⟶ Z),
      I'.map (J'.map m ≫ b.hom.app N) ≫ c.hom.app (J.obj N) ≫ G.map f =
        I'.map (J'.map m ≫ b.hom.app N) ≫ c.hom.app (J.obj N) ≫ G.map g → f = g)
    {θ' : M ⟶ M ⊗ U.obj t} {θ : N ⟶ N ⊗ t}
    (h : GivesClass T' R' J' (I'.map (b.hom.app t) ≫ c.hom.app (J.obj t) ≫ G.map κ ≫ l) θ')
    (hθ : m ≫ U.map θ ≫ δ U N t = θ' ≫ m ▷ U.obj t) : GivesClass T R J κ θ := by
  obtain ⟨x, hx⟩ := exists_isDeformationClass (T := T) (R := R) (J.obj N)
  suffices withCoefficients (J ⋙ I) θ κ = x by
    unfold GivesClass
    rwa [this]
  refine hm _ _ ?_
  have h₁ := IsDeformationClass.naturality h (IsDeformationClass.baseChange c hT hR hx)
    (J'.map m ≫ b.hom.app N)
  have h₂ := withCoefficients_square b c θ κ l
  have h₃ : withCoefficients (J' ⋙ I') θ' (I'.map (b.hom.app t) ≫ c.hom.app (J.obj t) ≫
        G.map κ ≫ l) ≫ I'.map (J'.map m ≫ b.hom.app N) ▷ T'.degree =
      I'.map (J'.map m ≫ b.hom.app N) ≫ c.hom.app (J.obj N) ≫
        G.map (withCoefficients (J ⋙ I) θ κ) ≫ δ G _ _ ≫ (c.inv.app (J.obj N) ⊗ₘ l) := by
    rw [I'.map_comp, comp_whiskerRight]
    have h₄ := withCoefficients_comp_whiskerRight (J' ⋙ I') θ' (I'.map (b.hom.app t) ≫
      c.hom.app (J.obj t) ≫ G.map κ ≫ l) m
    have h₅ := map_comp_withCoefficients (J' ⋙ I') m (U.map θ ≫ δ U N t) (I'.map (b.hom.app t) ≫
      c.hom.app (J.obj t) ≫ G.map κ ≫ l)
    rw [hθ, ← h₄, h₂] at h₅
    rw [Functor.comp_map] at h₄ h₅
    rw [← assoc, ← h₅]
    simp only [assoc, ← comp_whiskerRight, ← I'.map_comp, Iso.inv_hom_id_app]
    simp
  rw [← cancel_mono (δ G _ _ ≫ (c.inv.app (J.obj N) ⊗ₘ l))]
  simp only [assoc]
  exact h₃.symm.trans h₁

end BaseChange

end

variable [MonoidalCategory A] [BraidedCategory C] [BraidedCategory D] [I.Braided] [S.LaxMonoidal]
  {adj : I ⊣ S} [adj.IsMonoidal] {T : UnitTriangle adj} [Preadditive C] [MonoidalPreadditive D]
  [I.Additive] {R : A ⥤ D} [R.Monoidal] [(R ⋙ I).Full] [(R ⋙ I).EssSurj] (hT : T.IsDerivation)
  {k : Type*} [Field k] [IsAlgClosed k]

include hT

/-- **The classes of the deformations in the image of a monoidal functor** form a natural
derivation. -/
theorem exists_naturalDerivation [∀ a, IsIso (adj.projectionMap (R.obj a) (𝟙_ C))] {B : Type*}
    [Category* B] [MonoidalCategory B] [BraidedCategory B] (W : B ⥤ D) [W.Braided] :
    ∃ E : NaturalDerivation (W ⋙ I) T.degree,
      ∀ V, IsDeformationClass T R (M := W.obj V) (E.app V) := by
  choose x hx using fun V => exists_isDeformationClass (T := T) (R := R) (W.obj V)
  refine ⟨⟨x, fun {V M} f => ((hx V).naturality (hx M) (W.map f)).symm, fun V M => ?_⟩, hx⟩
  have h := (hx (V ⊗ M)).unique (((hx V).tensor hT (hx M)).of_iso (Functor.Monoidal.μIso W V M))
  rw [h]
  simp [← Functor.map_comp_assoc]

/-- **The Leibniz rule** for operators that give classes. -/
theorem GivesClass.tensor [BraidedCategory K] [Preadditive K] [MonoidalPreadditive C] {J : K ⥤ D}
    [J.Braided] [J.Additive] {t : K} {κ : (J ⋙ I).obj t ⟶ T.degree} {M N : K} {θ : M ⟶ M ⊗ t}
    {θ' : N ⟶ N ⊗ t} (h : GivesClass T R J κ θ) (h' : GivesClass T R J κ θ') :
    GivesClass T R J κ (leibniz (𝟙 M) θ (𝟙 N) θ') := by
  have h₁ := (IsDeformationClass.tensor hT h h').of_iso (Functor.Monoidal.μIso J M N)
  have h₂ : withCoefficients (J ⋙ I) (leibniz (𝟙 M) θ (𝟙 N) θ') κ =
      withCoefficients (J ⋙ I) (leibnizLeft θ (𝟙 N)) κ +
        withCoefficients (J ⋙ I) (leibnizRight (𝟙 M) θ') κ := by
    rw [withCoefficients, leibniz, Functor.map_add, Preadditive.add_comp]
    rfl
  unfold GivesClass
  rw [h₂, withCoefficients_leibnizLeft, withCoefficients_leibnizRight, ← Preadditive.comp_add,
    ← Preadditive.add_comp, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
  convert h₁ using 1
  simp [leibniz]

include k in
/-- **One map gives the classes of all representations.**  Let the natural derivations of the
identity functor of a semisimple category come from one of them, `w`.  Then the classes of the
deformations `J (W V)` are given by the operators of `w` and one map. -/
theorem exists_givesClass [∀ a, IsIso (adj.projectionMap (R.obj a) (𝟙_ C))]
    [MonoidalPreadditive C] {B : Type*} [Category* B] [Abelian B] [Linear k B]
    [TensorCat.IsSemisimple B] [∀ X Y : B, Module.Finite k (X ⟶ Y)] [MonoidalCategory B]
    [BraidedCategory B] [MonoidalPreadditive B] [BraidedCategory K] [Preadditive K] {W : B ⥤ K}
    [W.Braided] [W.Additive] {J : K ⥤ D} [J.Braided] [J.Additive]
    (hB : ∀ M : B, ∃ M', Nonempty (ExactPairing M M')) {Q V₀ V₀' : B} [ExactPairing V₀ V₀']
    {w : ∀ V, V ⟶ V ⊗ Q} {j : Q ⟶ V₀' ⊗ V₀}
    (h : ∀ (S : B) (θ : NaturalDerivation (𝟭 B) S) (V : B),
      θ.app V = w V ≫ V ◁ (j ≫ (tensorLeftHomEquiv V₀ V₀ V₀' S).symm (θ.app V₀))) :
    ∃ a : (J ⋙ I).obj (W.obj Q) ⟶ T.degree, ∀ {t : K} {τ : W.obj Q ⟶ t}
      {κ : (J ⋙ I).obj t ⟶ T.degree}, (J ⋙ I).map τ ≫ κ = a → ∀ V,
        GivesClass T R J κ (withCoefficients W (w V) τ) := by
  obtain ⟨E, hE⟩ := exists_naturalDerivation hT (R := R) (W ⋙ J)
  obtain ⟨a, ha⟩ := E.exists_eq_withCoefficients (k := k) hB h
  refine ⟨a, fun {t τ κ} hκ V => ?_⟩
  have h₁ : withCoefficients (J ⋙ I) (withCoefficients W (w V) τ) κ = E.app V := by
    rw [withCoefficients_comp, hκ, ha]
    dsimp only [withCoefficients]
    simp
  exact (congrArg (IsDeformationClass T R (M := J.obj (W.obj V))) h₁).mpr (hE V)

end SatakeTheory.MainEquivalence
