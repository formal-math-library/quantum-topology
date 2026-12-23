import Canon.Lemmas.DerivedGeometry.ClassicalDeRham.CentreAction
import Canon.Lemmas.MainEquivalence.Separated.CentralTranslation
import Canon.Lemmas.SatakeTheory.Tori.Orbit.Modification.Twist

/-!
# Bundles and torsors of a central subgroup

Let `j : F ⟶ G` be a homomorphism with values in the centre of `G`. Then `(g, z) ↦ g j (z)` is a
homomorphism `G × F ⟶ G`. So a torsor of `F` on `X` twists the bundles of `G` on `X`, and the points
of `F` over the base act on them by automorphisms.

## Main definitions

* `SatakeTheory.MainEquivalence.centralMul`: the homomorphism `G × F ⟶ G`.
* `SatakeTheory.MainEquivalence.bunTwist`: the twist of bundles by a torsor on `X`.
* `SatakeTheory.MainEquivalence.bunCentre`: the automorphisms given by points of `F`.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite AlgebraicGeometry
  AlgebraicGeometry.SchemeTorsor ClassicalLanglands DerivedGeometry LanglandsTheory.BunPicard
open scoped MonObj

namespace SatakeTheory.MainEquivalence

section Group

variable {B : Scheme.{u}} {F G : Over B} [GrpObj F] [GrpObj G] {j : F ⟶ G}

variable (j) in
/-- The product of the points of a group with those of a subgroup. -/
def centralMul : G ⊗ F ⟶ G :=
  fst G F * (snd G F ≫ j)

/-- For a central subgroup the product is a homomorphism. -/
theorem isMonHom_centralMul [IsMonHom j] (hj : IsCentralPoint j) : IsMonHom (centralMul j) where
  one_hom := by
    simp only [MonObj.one_eq_one, centralMul, MonObj.comp_mul, MonObj.one_comp, mul_one]
  mul_hom := by
    have h : μ[G ⊗ F] = fst (G ⊗ F) (G ⊗ F) * snd (G ⊗ F) (G ⊗ F) := by
      rw [Hom.mul_def, lift_fst_snd, Category.id_comp]
    have h' : (centralMul j ⊗ₘ centralMul j) ≫ μ[G] =
        (fst _ _ ≫ centralMul j) * (snd _ _ ≫ centralMul j) := by
      rw [Hom.mul_def, lift_fst_comp_snd_comp]
    have c := hj (fst (G ⊗ F) (G ⊗ F) ≫ snd G F) (snd (G ⊗ F) (G ⊗ F) ≫ fst G F)
    rw [Category.assoc] at c
    rw [h', h]
    simp only [centralMul, MonObj.comp_mul, MonObj.mul_comp]
    rw [mul_assoc, mul_assoc, ← mul_assoc (snd _ _ ≫ fst _ _), ← c, mul_assoc]

end Group

section Bundles

variable {k : CommRingCat.{u}} {X F G : Over (Spec k)} [GrpObj F] [GrpObj G]

/-- The map of the inverse images of a torsor on `X` to the products with two test schemes. -/
def pullbackFstMap (ξ : SchemeTorsor F X) {S S' : Over (Spec k)} (g : S' ⟶ S) :
    MapOver (X ◁ g) (ξ.pullback (fst X S')) (ξ.pullback (fst X S)) :=
  (MapOver.ofPullback ξ (fst X S)).lift (.ofPullback ξ (fst X S')) (X ◁ g) (whiskerLeft_fst _ _)

theorem pullbackFstMap_id (ξ : SchemeTorsor F X) {S : Over (Spec k)} {g : S ⟶ S} (hg : X ◁ g = 𝟙 _) :
    pullbackFstMap ξ g = .idMap _ hg :=
  (MapOver.ofPullback ξ (fst X S)).hom_ext_of_comp
    ((MapOver.lift_hom_fst _ _ _ _).trans (Category.id_comp _).symm)

theorem pullbackFstMap_comp (ξ : SchemeTorsor F X) {S S' S'' : Over (Spec k)} {g' : S'' ⟶ S'}
    {g : S' ⟶ S} {h : S'' ⟶ S} (w : X ◁ g' ≫ X ◁ g = X ◁ h) :
    pullbackFstMap ξ h = (pullbackFstMap ξ g').compOver (pullbackFstMap ξ g) w := by
  refine (MapOver.ofPullback ξ (fst X S)).hom_ext_of_comp ((MapOver.lift_hom_fst _ _ _ _).trans ?_)
  refine ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (MapOver.lift_hom_fst _ _ _ _)).trans
    (MapOver.lift_hom_fst _ _ _ _))).symm

variable (ρ : G ⊗ F ⟶ G) [IsMonHom ρ] [IsAffineHom G.hom] [Flat G.hom]
  [LocallyOfFinitePresentation G.hom]

/-- The twist of bundles by a torsor `ξ` on `X`, on points. -/
def twistFunctor (ξ : SchemeTorsor F X) : BunPoint X G ⥤ BunPoint X G where
  obj A := ⟨A.algebra, twist ρ A.torsor (ξ.pullback (fst X _))⟩
  map m := ⟨m.map, twistMap ρ m.torsor (pullbackFstMap ξ _)⟩
  map_id A := BunPoint.Hom.ext rfl (congrArg MapOver.hom (by
    have h : X ◁ (algSpec k).map (𝟙 A.algebra).op = 𝟙 _ := by simp
    exact (congrArg (fun n => twistMap ρ (.idMap A.torsor h) n) (pullbackFstMap_id ξ h)).trans
      ((congrArg (inducedMapOver ρ) (prodMapOver_idMap h)).trans (inducedMapOver_idMap h))))
  map_comp {A B C} m n := BunPoint.Hom.ext rfl (congrArg MapOver.hom (by
    have w : X ◁ (algSpec k).map n.map.op ≫ X ◁ (algSpec k).map m.map.op =
      X ◁ (algSpec k).map (m.map ≫ n.map).op := by simp
    exact (congrArg (fun t => twistMap ρ (n.torsor.compOver m.torsor w) t)
      (pullbackFstMap_comp ξ w)).trans ((congrArg (inducedMapOver ρ)
        (prodMapOver_compOver _ _ _ _ w)).trans (inducedMapOver_compOver _ _ w))))

/-- **The twist of bundles** by a torsor on `X`, along a homomorphism `G × F ⟶ G`. -/
def bunTwist (ξ : SchemeTorsor F X) :
    (bunStack X G).toBasedCategory ⥤ᵇ (bunStack X G).toBasedCategory where
  toFunctor := twistFunctor ρ ξ
  w := rfl

end Bundles

section Centre

variable {k : CommRingCat.{u}} {X F G : Over (Spec k)} [GrpObj F] [GrpObj G] {j : F ⟶ G}
  [IsMonHom j] (hj : IsCentralPoint j)

/-- The automorphism of a bundle given by a point of a central subgroup over the base. -/
def centralHom (z : 𝟙_ (Over (Spec k)) ⟶ F) (A : BunPoint X G) : A ⟶ A where
  map := 𝟙 _
  torsor :=
    { hom := (A.torsor.translateBy (hj.comp (toUnit _ ≫ z))).hom
      isPullback := isPullback_of_equivariant _ (by simp) (Hom.act_hom _)
      act_hom := Hom.act_hom _ }

/-- **The points of a central subgroup over the base act on all bundles** by automorphisms. -/
def bunCentre : (𝟙_ (Over (Spec k)) ⟶ F) →* (bunStack X G).baseCenter where
  toFun z := ⟨{ app := centralHom hj z
                naturality := fun A C m => BunPoint.Hom.ext
                  ((Category.comp_id m.map).trans (Category.id_comp m.map).symm)
                  (comp_translateBy m.torsor.isPullback.w m.torsor.act_hom (hj.comp _) (hj.comp _)
                    (by simp)).symm }, fun _ => rfl⟩
  map_one' := Subtype.ext (NatTrans.ext (funext fun A => BunPoint.Hom.ext rfl
    (congrArg SchemeTorsor.Hom.hom (translateBy_one A.torsor (hj.comp _)
      (by simp [MonObj.one_comp])))))
  map_mul' z w := Subtype.ext (NatTrans.ext (funext fun A => BunPoint.Hom.ext
    (Category.comp_id (𝟙 A.algebra)).symm
    (congrArg SchemeTorsor.Hom.hom (translateBy_mul A.torsor (hj.comp (toUnit _ ≫ z))
      (hj.comp (toUnit _ ≫ w)) (hj.comp (toUnit _ ≫ (z * w)))
      (by simp [MonObj.comp_mul, MonObj.mul_comp])))))

end Centre

end SatakeTheory.MainEquivalence

end
