import Canon.Lemmas.Comodule.Covectors
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.RepresentationElements
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.PushColours

/-!
# Vectors of representations from complexes of vector spaces

A monoidal functor out of the complexes of vector spaces gives, through the underlying complexes of
complexes of representations, objects for the representations of a group: the vectors of the dual of
a representation are linear forms on the representation.

## Main definitions and results

* `SatakeTheory.CoarseFunctor.valueVector`: the vectors of the value at a vector space.
* `SatakeTheory.CoarseFunctor.bijective_valueVector`: the value is a sum of units.
* `SatakeTheory.CoarseFunctor.RepresentationVectors.ofComplexes`: the objects.
-/

universe u

open CategoryTheory MonoidalCategory Functor.LaxMonoidal DerivedGeometry
  DerivedGeometry.ComoduleTuple InfinityCat.Operators
open scoped TensorProduct

noncomputable section

namespace SatakeTheory.CoarseFunctor

/-- Monoidal functors keep products of vectors. -/
theorem ε_map_vectorMul {C D E : Type*} [Category* C] [MonoidalCategory C] [Category* D]
    [MonoidalCategory D] [Category* E] [MonoidalCategory E] (F : C ⥤ D) [F.LaxMonoidal]
    (G : D ⥤ E) [G.LaxMonoidal] {A B : C} (a : 𝟙_ D ⟶ F.obj A) (b : 𝟙_ D ⟶ F.obj B) :
    ε G ≫ G.map (vectorMul F a b) =
      vectorMul (F ⋙ G) (ε G ≫ G.map a) (ε G ≫ G.map b) := by
  have h : (λ_ (𝟙_ E)).inv ≫ (ε G ⊗ₘ ε G) ≫ μ G (𝟙_ D) (𝟙_ D) = ε G ≫ G.map (λ_ (𝟙_ D)).inv := by
    rw [ε_tensorHom_comp_μ, leftUnitor_naturality_assoc, Iso.inv_hom_id_assoc]
  simp only [vectorMul, comp_μ, Functor.map_comp, ← tensorHom_comp_tensorHom, Category.assoc]
  exact ((reassoc_of% h) _).symm.trans (congrArg (_ ≫ _ ≫ ·) (μ_natural_assoc G a b _).symm)

variable {k : Type u} [Field k]

/-- Linear maps are maps of representations of the trivial group. -/
def groundHom {V W : FDComod.{u, u} k k} (f : V.carrier →ₗ[k] W.carrier) : V ⟶ W :=
  FDComod.ofHom f (LinearMap.ext fun v => (coact_eq_tmul_one W.toComod (f v)).trans
    (congrArg (f.rTensor k) (coact_eq_tmul_one V.toComod v)).symm)

/-- A vector of a representation of the trivial group as a map of representations. -/
abbrev fromGround {V : FDComod.{u, u} k k} (v : V.carrier) : 𝟙_ (FDComod.{u, u} k k) ⟶ V :=
  groundHom (V := 𝟙_ (FDComod.{u, u} k k)) (LinearMap.toSpanSingleton k V.carrier v)

/-- Vectors are maps from the unit. -/
theorem elementColour_fromGround {V : FDComod.{u, u} k k} (v : V.carrier) :
    elementColour (V := 𝟙_ (FDComod.{u, u} k k)) (1 : k) ≫ repColourMap (fromGround v) =
      elementColour v :=
  (elementColour_comp (V := 𝟙_ (FDComod.{u, u} k k)) (1 : k) (fromGround v)).trans
    (congrArg elementColour (one_smul k v))

section Vectors

variable {D : Type*} [Category* D] [MonoidalCategory D] (Ψ : ComplexColours k k ⥤ D)
  [Ψ.Monoidal]

/-- The vector `1` in the value of a monoidal functor. -/
def unitVector : 𝟙_ D ⟶ Ψ.obj (repColour (𝟙_ (FDComod.{u, u} k k))) :=
  ε Ψ ≫ Ψ.map (elementColour (V := 𝟙_ (FDComod.{u, u} k k)) (1 : k))

/-- Vectors as multiples of `1`. -/
theorem unitVector_fromGround {V : FDComod.{u, u} k k} (v : V.carrier) :
    unitVector Ψ ≫ (degreeZeroPoint k k ⋙ Ψ).map (fromGround v) = ε Ψ ≫ Ψ.map (elementColour v) :=
  (Category.assoc _ _ _).trans (congrArg (ε Ψ ≫ ·) ((Ψ.map_comp _ _).symm.trans
    (congrArg Ψ.map (elementColour_fromGround v))))

variable [Preadditive D] [Linear k D] [(degreeZeroPoint k k ⋙ Ψ).Additive]
  (hΨ : ∀ c : k, (degreeZeroPoint k k ⋙ Ψ).map (c • 𝟙 (𝟙_ (FDComod.{u, u} k k))) = c • 𝟙 _)

/-- **The vectors** of the value of a monoidal functor at a vector space. -/
def valueVector (V : FDComod.{u, u} k k) : V.carrier →ₗ[k] (𝟙_ D ⟶ Ψ.obj (repColour V)) where
  toFun v := unitVector Ψ ≫ (degreeZeroPoint k k ⋙ Ψ).map (fromGround v)
  map_add' v w := by
    have h : fromGround (v + w) = fromGround v + fromGround w :=
      FDComod.hom_ext (LinearMap.ext_ring (by simp [groundHom]))
    rw [h, Functor.map_add, Preadditive.comp_add]
  map_smul' c v := by
    have h : fromGround (c • v) = (c • 𝟙 _) ≫ fromGround v :=
      FDComod.hom_ext (LinearMap.ext_ring (by simp [groundHom]))
    rw [h, Functor.map_comp, hΨ, Linear.smul_comp, Category.id_comp, Linear.comp_smul]
    rfl

/-- **The vectors of a basis** make the value a sum of units. -/
theorem bijective_valueVector {V : FDComod.{u, u} k k} {ι : Type*} [Finite ι]
    (b : Module.Basis ι k V.carrier) (N : D) : Function.Bijective
      fun (g : Ψ.obj (repColour V) ⟶ N) i => valueVector Ψ hΨ V (b i) ≫ g := by
  classical
  cases nonempty_fintype ι
  let T := degreeZeroPoint k k ⋙ Ψ
  have : IsIso (unitVector Ψ) := IsIso.comp_isIso
  let q (i : ι) : V ⟶ 𝟙_ (FDComod.{u, u} k k) :=
    groundHom (W := 𝟙_ (FDComod.{u, u} k k)) (b.coord i)
  have h₁ (i j : ι) : fromGround (b i) ≫ q j = if i = j then 𝟙 _ else 0 := by
    refine FDComod.hom_ext (LinearMap.ext_ring ?_)
    refine (congrArg (b.coord j) (one_smul k (b i))).trans ?_
    rw [Module.Basis.coord_apply, b.repr_self, Finsupp.single_apply]
    split_ifs <;> rfl
  have h₂ : ∑ i, q i ≫ fromGround (b i) = 𝟙 V := by
    refine FDComod.hom_ext (LinearMap.ext fun v => ?_)
    rw [FDComod.toLinearMap_sum, LinearMap.sum_apply]
    exact b.sum_repr v
  have H₁ (i j : ι) : T.map (fromGround (b i)) ≫ T.map (q j) = if i = j then 𝟙 _ else 0 := by
    rw [← T.map_comp, h₁]
    split_ifs
    · exact T.map_id _
    · exact T.map_zero _ _
  have H₂ : ∑ i, T.map (q i) ≫ T.map (fromGround (b i)) = 𝟙 (T.obj V) := by
    simp only [← T.map_comp, ← T.map_sum, h₂, T.map_id]
  refine ⟨fun g g' h => ?_, fun a => ⟨∑ i, T.map (q i) ≫ inv (unitVector Ψ) ≫ a i, ?_⟩⟩
  · have h' (i : ι) : T.map (fromGround (b i)) ≫ g = T.map (fromGround (b i)) ≫ g' :=
      (cancel_epi (unitVector Ψ)).1 ((Category.assoc _ _ _).symm.trans
        ((congrFun h i).trans (Category.assoc _ _ _)))
    refine (Category.id_comp g).symm.trans (Eq.trans ?_ (Category.id_comp g'))
    refine (congrArg (· ≫ g) H₂.symm).trans (Eq.trans ?_ (congrArg (· ≫ g') H₂))
    simp only [Preadditive.sum_comp, Category.assoc, h']
  · funext j
    refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (unitVector Ψ ≫ ·) ((Preadditive.comp_sum _ _ _).trans
      (Finset.sum_eq_single j (fun i _ hi => ?_) fun h => absurd (Finset.mem_univ j) h))).trans ?_
    · rw [← Category.assoc, H₁, if_neg hi.symm, Limits.zero_comp]
    · rw [← Category.assoc (T.map _), H₁, if_pos rfl, Category.id_comp, IsIso.hom_inv_id_assoc]

variable {H : Type u} [CommRing H] [HopfAlgebra k H]

/-- Maps of complexes act on the vectors of the value. -/
theorem valueVector_comp {V : FDComod.{u, u} k H} (v : V.carrier) {X : ComplexColours k H}
    (f : repColour V ⟶ X) : valueVector Ψ hΨ (forgetRep V) v ≫ (forgetColours k H ⋙ Ψ).map f =
      ε Ψ ≫ Ψ.map (vectorColour v ≫ (forgetColours k H).map f) :=
  (congrArg (· ≫ _) (unitVector_fromGround Ψ (V := forgetRep V) v)).trans
    ((Category.assoc _ _ _).trans (congrArg (ε Ψ ≫ ·) (Ψ.map_comp _ _).symm))

variable [RightRigidCategory (FDComod.{u, u} k H)]

/-- **Objects for the representations** from a monoidal functor out of complexes. -/
def RepresentationVectors.ofComplexes : RepresentationVectors (forgetColours k H ⋙ Ψ) k H where
  obj V := repColour Vᘁ
  vector V := valueVector Ψ hΨ (forgetRep Vᘁ) ∘ₗ (FDComod.covector V).symm.toLinearMap
  exists_map {V W} f := by
    refine ⟨repColourMap (fᘁ), fun η => (valueVector_comp Ψ hΨ _ _).trans ?_⟩
    refine Eq.trans ?_ (unitVector_fromGround Ψ (V := forgetRep Vᘁ) _).symm
    exact congrArg (fun x => ε Ψ ≫ Ψ.map x) ((vectorColour_comp _ (fᘁ)).trans
      (congrArg vectorColour (FDComod.rightAdjointMate_covector_symm f η)))
  exists_mul V W := by
    obtain ⟨t, ht⟩ := FDComod.exists_tensor_dual V W
    obtain ⟨s, hs⟩ := exists_vectorMul_vectorColour (Vᘁ) (Wᘁ)
    refine ⟨repColourMap t ≫ s, fun ξ η => (valueVector_comp Ψ hΨ _ _).trans ?_⟩
    have h : vectorColour ((FDComod.covector (V ⊗ W)).symm
        (TensorProduct.dualDistrib k V.carrier W.carrier (ξ ⊗ₜ[k] η))) ≫
          (forgetColours k H).map (repColourMap t ≫ s) = vectorMul (forgetColours k H)
            (vectorColour ((FDComod.covector V).symm ξ))
              (vectorColour ((FDComod.covector W).symm η)) := by
      rw [Functor.map_comp, ← Category.assoc, vectorColour_comp, ht, hs]
    refine (congrArg (fun x => ε Ψ ≫ Ψ.map x) h).trans ((ε_map_vectorMul _ _ _ _).trans ?_)
    exact congrArg₂ (vectorMul (forgetColours k H ⋙ Ψ))
      (unitVector_fromGround Ψ (V := forgetRep Vᘁ) _).symm
        (unitVector_fromGround Ψ (V := forgetRep Wᘁ) _).symm

end Vectors

end SatakeTheory.CoarseFunctor

end
