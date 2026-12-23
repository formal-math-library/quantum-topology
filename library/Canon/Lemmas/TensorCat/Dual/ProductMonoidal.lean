/-
The monoidal structure on a Deligne tensor product of two monoidal categories.
-/
import Canon.Lemmas.TensorCat.Dual.DenseMonoidal
import Canon.Lemmas.TensorCat.Dual.RexDense
import Canon.Lemmas.TensorCat.Dual.RexParameter

/-!
# The monoidal structure on a Deligne tensor product

Let `C` and `D` be finite linear abelian monoidal categories over a field `k` whose tensor
products are right exact linear in each variable, and let `T : C ⥤ D ⥤ P` be a Deligne tensor
product of `C` and `D`, written `(c, d) ↦ c ⊠ d`.

* `DenseTensorData U`: a functor of two variables on `P` with natural isomorphisms
  `tens (U x, U y) ≅ U (x ⊗ y)` on the image of a functor `U : X ⥤ P` from a monoidal
  category. The associator and the unitors of `X` give isomorphisms between the iterated
  values of `tens` on the image of `U` (`DenseTensorData.assocIso`,
  `DenseTensorData.leftUnitIso`, `DenseTensorData.rightUnitIso`), natural in all variables.
* `DenseTensorData.denseMonoidalData`: when `U` is dense for right exact functors and
  `tens` is right exact linear in each variable, these isomorphisms extend to all of `P`
  and form the data of a monoidal structure on `P`, for which `U` is monoidal.
* `IsDeligneTensorProduct.exists_denseTensorData`: the functor
  `((c, d), (c', d')) ↦ (c ⊗ c') ⊠ (d ⊗ d')` is right exact linear in each of its four
  variables, so it factors through a functor of two variables on `P`, right exact linear in
  each variable.
* `IsDeligneTensorProduct.exists_monoidalCategory`: hence `P` has a monoidal structure with
  tensor product right exact linear in each variable for which `(c, d) ↦ c ⊠ d` is monoidal.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

universe w v v₁ u₁ u

section Data

variable {X : Type u₁} [Category.{v₁} X] [MonoidalCategory X] {P : Type u} [Category.{v} P]

/-- A tensor product functor on `P` together with comparison isomorphisms
`tens (U x, U y) ≅ U (x ⊗ y)` on the image of a functor `U : X ⥤ P` from a monoidal
category, natural in `x` and `y`. -/
structure DenseTensorData (U : X ⥤ P) where
  /-- The tensor product, as a functor of two variables. -/
  tens : P ⥤ P ⥤ P
  /-- The comparison of the tensor product of two objects `U x`, `U y` with `U (x ⊗ y)`. -/
  μ (x y : X) : (tens.obj (U.obj x)).obj (U.obj y) ≅ U.obj (x ⊗ y)
  /-- The comparison isomorphism is natural in its first variable. -/
  μ_natural_left {x x' : X} (f : x ⟶ x') (y : X) :
    (tens.map (U.map f)).app (U.obj y) ≫ (μ x' y).hom = (μ x y).hom ≫ U.map (f ▷ y)
  /-- The comparison isomorphism is natural in its second variable. -/
  μ_natural_right (x : X) {y y' : X} (g : y ⟶ y') :
    (tens.obj (U.obj x)).map (U.map g) ≫ (μ x y').hom = (μ x y).hom ≫ U.map (x ◁ g)

namespace DenseTensorData

attribute [reassoc] μ_natural_left μ_natural_right

variable {U : X ⥤ P} (t : DenseTensorData U)

/-- The inverse of the comparison isomorphism is natural in its first variable. -/
@[reassoc]
theorem μ_inv_natural_left {x x' : X} (f : x ⟶ x') (y : X) :
    (t.μ x y).inv ≫ (t.tens.map (U.map f)).app (U.obj y) = U.map (f ▷ y) ≫ (t.μ x' y).inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv, t.μ_natural_left]

/-- The inverse of the comparison isomorphism is natural in its second variable. -/
@[reassoc]
theorem μ_inv_natural_right (x : X) {y y' : X} (g : y ⟶ y') :
    (t.μ x y).inv ≫ (t.tens.obj (U.obj x)).map (U.map g) = U.map (x ◁ g) ≫ (t.μ x y').inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv, t.μ_natural_right]

/-- The associativity isomorphism on the objects `U x`, `U y`, `U z`: the image under `U` of
the associator of `X`, conjugated by the comparison isomorphisms. -/
def assocIso (x y z : X) :
    (t.tens.obj ((t.tens.obj (U.obj x)).obj (U.obj y))).obj (U.obj z) ≅
      (t.tens.obj (U.obj x)).obj ((t.tens.obj (U.obj y)).obj (U.obj z)) :=
  (t.tens.mapIso (t.μ x y)).app (U.obj z) ≪≫ t.μ (x ⊗ y) z ≪≫ U.mapIso (α_ x y z) ≪≫
    (t.μ x (y ⊗ z)).symm ≪≫ (t.tens.obj (U.obj x)).mapIso (t.μ y z).symm

/-- The associativity isomorphism on the image of `U` is natural in its first variable. -/
theorem assocIso_natural₁ {x x' : X} (f : x ⟶ x') (y z : X) :
    (t.tens.map ((t.tens.map (U.map f)).app (U.obj y))).app (U.obj z) ≫
        (t.assocIso x' y z).hom =
      (t.assocIso x y z).hom ≫
        (t.tens.map (U.map f)).app ((t.tens.obj (U.obj y)).obj (U.obj z)) := by
  dsimp only [assocIso, Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom, Iso.symm_hom]
  rw [← NatTrans.comp_app_assoc, ← Functor.map_comp, t.μ_natural_left, Functor.map_comp,
    NatTrans.comp_app_assoc, t.μ_natural_left_assoc, ← Functor.map_comp_assoc,
    associator_naturality_left, Functor.map_comp_assoc, ← t.μ_inv_natural_left_assoc]
  simp only [Category.assoc]
  rw [NatTrans.naturality]

/-- The associativity isomorphism on the image of `U` is natural in its second variable. -/
theorem assocIso_natural₂ (x : X) {y y' : X} (g : y ⟶ y') (z : X) :
    (t.tens.map ((t.tens.obj (U.obj x)).map (U.map g))).app (U.obj z) ≫
        (t.assocIso x y' z).hom =
      (t.assocIso x y z).hom ≫
        (t.tens.obj (U.obj x)).map ((t.tens.map (U.map g)).app (U.obj z)) := by
  dsimp only [assocIso, Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom, Iso.symm_hom]
  rw [← NatTrans.comp_app_assoc, ← Functor.map_comp, t.μ_natural_right, Functor.map_comp,
    NatTrans.comp_app_assoc, t.μ_natural_left_assoc, ← Functor.map_comp_assoc,
    associator_naturality_middle, Functor.map_comp_assoc, ← t.μ_inv_natural_right_assoc]
  simp only [Category.assoc]
  rw [← Functor.map_comp, ← Functor.map_comp, t.μ_inv_natural_left]

/-- The associativity isomorphism on the image of `U` is natural in its third variable. -/
theorem assocIso_natural₃ (x y : X) {z z' : X} (h : z ⟶ z') :
    (t.tens.obj ((t.tens.obj (U.obj x)).obj (U.obj y))).map (U.map h) ≫
        (t.assocIso x y z').hom =
      (t.assocIso x y z).hom ≫
        (t.tens.obj (U.obj x)).map ((t.tens.obj (U.obj y)).map (U.map h)) := by
  dsimp only [assocIso, Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom, Iso.symm_hom]
  rw [NatTrans.naturality_assoc, t.μ_natural_right_assoc, ← Functor.map_comp_assoc,
    associator_naturality_right, Functor.map_comp_assoc, ← t.μ_inv_natural_right_assoc]
  simp only [Category.assoc]
  rw [← Functor.map_comp, ← Functor.map_comp, t.μ_inv_natural_right]

/-- The left unit isomorphism on an object `U x`: the image under `U` of the left unitor of
`X`, composed with the comparison isomorphism. -/
def leftUnitIso (x : X) : (t.tens.obj (U.obj (𝟙_ X))).obj (U.obj x) ≅ U.obj x :=
  t.μ (𝟙_ X) x ≪≫ U.mapIso (λ_ x)

/-- The left unit isomorphism on the image of `U` is natural. -/
theorem leftUnitIso_natural {x x' : X} (f : x ⟶ x') :
    (t.tens.obj (U.obj (𝟙_ X))).map (U.map f) ≫ (t.leftUnitIso x').hom =
      (t.leftUnitIso x).hom ≫ U.map f := by
  dsimp only [leftUnitIso, Iso.trans_hom, Functor.mapIso_hom]
  rw [t.μ_natural_right_assoc, ← Functor.map_comp, leftUnitor_naturality, Functor.map_comp,
    Category.assoc]

/-- The right unit isomorphism on an object `U x`: the image under `U` of the right unitor
of `X`, composed with the comparison isomorphism. -/
def rightUnitIso (x : X) : (t.tens.obj (U.obj x)).obj (U.obj (𝟙_ X)) ≅ U.obj x :=
  t.μ x (𝟙_ X) ≪≫ U.mapIso (ρ_ x)

/-- The right unit isomorphism on the image of `U` is natural. -/
theorem rightUnitIso_natural {x x' : X} (f : x ⟶ x') :
    (t.tens.map (U.map f)).app (U.obj (𝟙_ X)) ≫ (t.rightUnitIso x').hom =
      (t.rightUnitIso x).hom ≫ U.map f := by
  dsimp only [rightUnitIso, Iso.trans_hom, Functor.mapIso_hom]
  rw [t.μ_natural_left_assoc, ← Functor.map_comp, rightUnitor_naturality, Functor.map_comp,
    Category.assoc]

section Extension

variable {k : Type w} [Field k] {P' : Type u} [Category.{v} P'] [Preadditive P'] [Linear k P']
  {U' : X ⥤ P'} (t' : DenseTensorData U')

/-- The associativity isomorphisms on the image of a dense functor extend to a natural
isomorphism of functors of three variables on `P`. -/
theorem exists_assoc (hU : IsRexDense k U')
    (hP : ∃ a : Abelian P', a.toPreadditive = ‹Preadditive P'›)
    (ht : IsRightExactBilinear k t'.tens) :
    ∃ γ : bifunctorComp₁₂ t'.tens t'.tens ≅ bifunctorComp₂₃ t'.tens t'.tens, ∀ x y z,
      ((γ.hom.app (U'.obj x)).app (U'.obj y)).app (U'.obj z) = (t'.assocIso x y z).hom :=
  hU.exists_natIso₃ hU hU hP (ht.bifunctorComp₁₂ ht) (ht.bifunctorComp₂₃ ht) t'.assocIso
    (fun f y z => t'.assocIso_natural₁ f y z) (fun x _ _ g z => t'.assocIso_natural₂ x g z)
    (fun x y _ _ h => t'.assocIso_natural₃ x y h)

/-- The left unit isomorphisms on the image of a dense functor extend to a natural
isomorphism on `P`. -/
theorem exists_leftUnitor (hU : IsRexDense k U')
    (hP : ∃ a : Abelian P', a.toPreadditive = ‹Preadditive P'›)
    (ht : IsRightExactBilinear k t'.tens) :
    ∃ γ : t'.tens.obj (U'.obj (𝟙_ X)) ≅ 𝟭 P', ∀ x,
      γ.hom.app (U'.obj x) = (t'.leftUnitIso x).hom :=
  hU.exists_natIso hP (ht.1 _) isRightExactLinear_id t'.leftUnitIso
    (fun f => t'.leftUnitIso_natural f)

/-- The right unit isomorphisms on the image of a dense functor extend to a natural
isomorphism on `P`. -/
theorem exists_rightUnitor (hU : IsRexDense k U')
    (hP : ∃ a : Abelian P', a.toPreadditive = ‹Preadditive P'›)
    (ht : IsRightExactBilinear k t'.tens) :
    ∃ γ : t'.tens.flip.obj (U'.obj (𝟙_ X)) ≅ 𝟭 P', ∀ x,
      γ.hom.app (U'.obj x) = (t'.rightUnitIso x).hom :=
  hU.exists_natIso hP (ht.2 _) isRightExactLinear_id t'.rightUnitIso
    (fun f => t'.rightUnitIso_natural f)

/-- The data of a monoidal structure on `P` extending a tensor product given with its
comparison isomorphisms on the image of a dense functor `U`, when the tensor product is
right exact linear in each variable: the unit object is `U (𝟙_ X)`, and the associativity
and unit isomorphisms are the extensions of the images of those of `X`. -/
noncomputable def denseMonoidalData (hU : IsRexDense k U')
    (hP : ∃ a : Abelian P', a.toPreadditive = ‹Preadditive P'›)
    (ht : IsRightExactBilinear k t'.tens) : DenseMonoidalData U' where
  tens := t'.tens
  unit := U'.obj (𝟙_ X)
  ε := Iso.refl _
  μ := t'.μ
  μ_natural_left := t'.μ_natural_left
  μ_natural_right := t'.μ_natural_right
  assoc := (t'.exists_assoc hU hP ht).choose
  assoc_hom_app := (t'.exists_assoc hU hP ht).choose_spec
  leftUnitor := (t'.exists_leftUnitor hU hP ht).choose
  leftUnitor_hom_app x := by
    rw [(t'.exists_leftUnitor hU hP ht).choose_spec x]
    simp [leftUnitIso]
  rightUnitor := (t'.exists_rightUnitor hU hP ht).choose
  rightUnitor_hom_app x := by
    rw [(t'.exists_rightUnitor hU hP ht).choose_spec x]
    simp [rightUnitIso]
  exists_epi := hU.1
  epi_app f hf q := by
    have := (ht.2 q).preservesEpimorphisms
    exact (t'.tens.flip.obj q).map_epi f
  epi_map p _ _ g hg := by
    have := (ht.1 p).preservesEpimorphisms
    exact (t'.tens.obj p).map_epi g

end Extension

end DenseTensorData

end Data

section Deligne

variable {k : Type w} [Field k]
variable {C : Type (v + 1)} [Category.{v} C] [Preadditive C] [Linear k C] [IsFiniteAbelian k C]
  [MonoidalCategory C]
variable {D : Type (v + 1)} [Category.{v} D] [Preadditive D] [Linear k D] [IsFiniteAbelian k D]
  [MonoidalCategory D]
variable {P : Type (v + 1)} [Category.{v} P] [Preadditive P] [Linear k P]
variable {T : C ⥤ D ⥤ P}

/-- On a Deligne tensor product `P` of two finite linear abelian monoidal categories whose
tensor products are right exact linear in each variable there is a functor of two variables,
right exact linear in each variable, with natural isomorphisms
`(c ⊠ d) ⊗ (c' ⊠ d') ≅ (c ⊗ c') ⊠ (d ⊗ d')`. -/
theorem IsDeligneTensorProduct.exists_denseTensorData (hT : IsDeligneTensorProduct k T)
    (hC : IsRightExactBilinear k (curriedTensor C))
    (hD : IsRightExactBilinear k (curriedTensor D)) :
    ∃ t : DenseTensorData (Functor.uncurry.obj T), IsRightExactBilinear k t.tens := by
  let U := Functor.uncurry.obj T
  let F₀ : C × D ⥤ C × D ⥤ P :=
    curriedTensor (C × D) ⋙ (Functor.whiskeringRight (C × D) (C × D) P).obj U
  have hF : ∀ x : C × D, IsRightExactBilinear k (Functor.curry.obj (F₀.obj x)) := by
    intro x
    refine ⟨fun c => ?_, fun d => ?_⟩
    · refine IsRightExactLinear.of_iso (F := (curriedTensor D).obj x.2 ⋙ T.obj (x.1 ⊗ c))
        (NatIso.ofComponents (fun _ => Iso.refl _) (fun f => ?_)) ((hD.1 x.2).comp (hT.1.1 _))
      simp [F₀, U]
    · refine IsRightExactLinear.of_iso (F := (curriedTensor C).obj x.1 ⋙ T.flip.obj (x.2 ⊗ d))
        (NatIso.ofComponents (fun _ => Iso.refl _) (fun f => ?_)) ((hC.1 x.1).comp (hT.1.2 _))
      simp [F₀, U]
  have hF' : ∀ y : C × D, IsRightExactBilinear k (Functor.curry.obj (F₀.flip.obj y)) := by
    intro y
    refine ⟨fun c => ?_, fun d => ?_⟩
    · refine IsRightExactLinear.of_iso (F := (curriedTensor D).flip.obj y.2 ⋙ T.obj (c ⊗ y.1))
        (NatIso.ofComponents (fun _ => Iso.refl _) (fun f => ?_)) ((hD.2 y.2).comp (hT.1.1 _))
      simp [F₀, U]
    · refine IsRightExactLinear.of_iso
        (F := (curriedTensor C).flip.obj y.1 ⋙ T.flip.obj (d ⊗ y.2))
        (NatIso.ofComponents (fun _ => Iso.refl _) (fun f => ?_)) ((hC.2 y.1).comp (hT.1.2 _))
      simp [F₀, U]
  obtain ⟨G, hG, ⟨e⟩⟩ := hT.exists_bifunctor_iso hT hT.abelian F₀ hF hF'
  exact ⟨{  tens := G
            μ := fun x y => (e.app x).app y
            μ_natural_left := fun f y => congrArg (fun t => t.app y) (e.hom.naturality f)
            μ_natural_right := fun x _ _ g => (e.hom.app x).naturality g }, hG⟩

/-- A Deligne tensor product `P` of two finite linear abelian monoidal categories whose
tensor products are right exact linear in each variable has a monoidal structure, with
tensor product right exact linear in each variable, for which the universal functor
`(c, d) ↦ c ⊠ d` is monoidal. -/
theorem IsDeligneTensorProduct.exists_monoidalCategory (hT : IsDeligneTensorProduct k T)
    (hC : IsRightExactBilinear k (curriedTensor C))
    (hD : IsRightExactBilinear k (curriedTensor D)) :
    ∃ (_ : MonoidalCategory P) (_ : (Functor.uncurry.obj T).Monoidal),
      IsRightExactBilinear k (curriedTensor P) := by
  obtain ⟨t, ht⟩ := hT.exists_denseTensorData hC hD
  exact ⟨(t.denseMonoidalData hT.isRexDense hT.abelian ht).monoidalCategory,
    (t.denseMonoidalData hT.isRexDense hT.abelian ht).monoidal, ht⟩

end Deligne

end TensorCat
