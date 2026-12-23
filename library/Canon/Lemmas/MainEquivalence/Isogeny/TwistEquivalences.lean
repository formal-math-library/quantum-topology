import Canon.Lemmas.MainEquivalence.Isogeny.TwistedBundles
import Canon.Lemmas.MainEquivalence.Push.Untwist
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Mates.PointEquivalences

/-!
# Twists by torsors of a central subgroup are equivalences

Let `F ⟶ G` be a homomorphism to the centre of `G`, and `ξ` a torsor of `F` on `X`. Bundles of `G`
on `X` are twisted by `ξ`, and the twist along the inverse homomorphism undoes this.

## Main results

* `SatakeTheory.IsPointEquivalence.of_inverse`: morphisms of prestacks with an inverse.
* `SatakeTheory.MainEquivalence.nonempty_bunTwist_comp`: two twists that cancel.
* `SatakeTheory.MainEquivalence.isPointEquivalence_bunTwist`: the twist is an equivalence.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
  AlgebraicGeometry.SchemeTorsor ClassicalLanglands DerivedGeometry LanglandsTheory.BunPicard
  SatakeTheory.Tori
open scoped MonObj

namespace SatakeTheory

/-- Morphisms of prestacks with an inverse are equivalences. -/
theorem IsPointEquivalence.of_inverse {k : Type u} [CommRing k] {P Q : ClassicalPrestack k}
    {F : P.toBasedCategory ⥤ᵇ Q.toBasedCategory} {G : Q.toBasedCategory ⥤ᵇ P.toBasedCategory}
    (α : F.comp G ⟶ BasedFunctor.id _) (β : G.comp F ⟶ BasedFunctor.id _) :
    IsPointEquivalence F := by
  have (a : P.obj) : IsIso (α.toNatTrans.app a) := CoarseFunctor.isIso_transformation_app α a
  have (a : Q.obj) : IsIso (β.toNatTrans.app a) := CoarseFunctor.isIso_transformation_app β a
  let a : F.toFunctor ⋙ G.toFunctor ≅ 𝟭 _ :=
    @asIso _ _ _ _ α.toNatTrans (NatIso.isIso_of_isIso_app α.toNatTrans)
  let b : G.toFunctor ⋙ F.toFunctor ≅ 𝟭 _ :=
    @asIso _ _ _ _ β.toNatTrans (NatIso.isIso_of_isIso_app β.toNatTrans)
  have h : F.toFunctor.IsEquivalence :=
    (CategoryTheory.Equivalence.mk F.toFunctor G.toFunctor a.symm b).isEquivalence_functor
  exact .of_full_faithful fun y => ⟨G.obj y, β.toNatTrans.app y, β.isHomLift' y⟩

namespace MainEquivalence

section Torsor

variable {B : Scheme.{u}} {F G : Over B} [GrpObj F] [GrpObj G] {Y Y' : Over B} {ρ ρ' : G ⊗ F ⟶ G}
  [IsMonHom ρ] [IsMonHom ρ'] [IsAffineHom G.hom] [Flat G.hom] [LocallyOfFinitePresentation G.hom]

variable (ρ ρ') in
/-- The map from the pairs of points of two torsors to the first one, twisted two times by the
second one. -/
def toDoubleTwist (P : SchemeTorsor G Y) (E : SchemeTorsor F Y) :
    (P.prod E).tot ⟶ (twist ρ' (twist ρ P E) E).tot :=
  ((twist ρ P E).isPullback_prodFst E).lift (toInducedAlong ρ (P.prod E)) (P.prodSnd E)
    ((toInducedAlong_proj _ _).trans (P.isPullback_prodFst E).w) ≫ toInducedAlong ρ' _

/-- The map to the torsor twisted two times, over the base. -/
theorem toDoubleTwist_proj (P : SchemeTorsor G Y) (E : SchemeTorsor F Y) :
    toDoubleTwist ρ ρ' P E ≫ (twist ρ' (twist ρ P E) E).proj = (P.prod E).proj := by
  rw [toDoubleTwist, Category.assoc, toInducedAlong_proj, prod_proj, IsPullback.lift_fst_assoc,
    toInducedAlong_proj]

/-- If the twists cancel, the map to the torsor twisted two times forgets the second group. -/
theorem act_toDoubleTwist (hρ : lift ρ (snd G F) ≫ ρ' = fst G F) (P : SchemeTorsor G Y)
    (E : SchemeTorsor F Y) : (P.prod E).act ≫ toDoubleTwist ρ ρ' P E =
      lift (fst _ _ ≫ toDoubleTwist ρ ρ' P E) (snd _ _ ≫ fst G F) ≫
        (twist ρ' (twist ρ P E) E).act := by
  let φ : (P.prod E).tot ⟶ ((twist ρ P E).prod E).tot :=
    ((twist ρ P E).isPullback_prodFst E).lift (toInducedAlong ρ (P.prod E)) (P.prodSnd E)
      ((toInducedAlong_proj _ _).trans (P.isPullback_prodFst E).w)
  have h₁ : φ ≫ (twist ρ P E).prodFst E = toInducedAlong ρ (P.prod E) := IsPullback.lift_fst _ _ _ _
  have h₂ : φ ≫ (twist ρ P E).prodSnd E = P.prodSnd E := IsPullback.lift_snd _ _ _ _
  have h : (P.prod E).act ≫ φ = lift (fst _ _ ≫ φ) (snd _ _ ≫ lift ρ (snd G F)) ≫
      ((twist ρ P E).prod E).act := by
    refine ((twist ρ P E).isPullback_prodFst E).hom_ext ?_ ?_
    · simp [h₁, act_toInducedAlong, act_prodFst]
    · simp [h₂, act_prodSnd]
  change _ ≫ φ ≫ _ = lift (_ ≫ φ ≫ _) _ ≫ _
  rw [reassoc_of% h, act_toInducedAlong, comp_lift_assoc, lift_fst_assoc, lift_snd_assoc,
    Category.assoc, Category.assoc, hρ]

/-- The map to the torsor twisted two times is natural. -/
theorem toDoubleTwist_map {P : SchemeTorsor G Y} {P' : SchemeTorsor G Y'} {E : SchemeTorsor F Y}
    {E' : SchemeTorsor F Y'} {f : Y' ⟶ Y} (m : MapOver f P' P) (n : MapOver f E' E) :
    toDoubleTwist ρ ρ' P' E' ≫ (twistMap ρ' (twistMap ρ m n) n).hom =
      (prodMapOver m n).hom ≫ toDoubleTwist ρ ρ' P E := by
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
    (toInducedAlong_inducedMapOver (π := ρ') (prodMapOver (twistMap ρ m n) n))).trans ?_)
  refine (Category.assoc _ _ _).symm.trans (Eq.trans (congrArg (· ≫ toInducedAlong ρ' _) ?_)
    (Category.assoc _ _ _))
  refine ((twist ρ P E).isPullback_prodFst E).hom_ext ?_ ?_
  · rw [Category.assoc, prodMapOver_hom_fst, IsPullback.lift_fst_assoc, Category.assoc,
      IsPullback.lift_fst]
    exact toInducedAlong_inducedMapOver _
  · rw [Category.assoc, prodMapOver_hom_snd, IsPullback.lift_snd_assoc, Category.assoc,
      IsPullback.lift_snd, prodMapOver_hom_snd]

end Torsor

variable {k : CommRingCat.{u}} {X F G : Over (Spec k)} [GrpObj F] [GrpObj G]
  [IsAffineHom G.hom] [Flat G.hom] [LocallyOfFinitePresentation G.hom]

/-- **Twists that cancel** give back all bundles. -/
theorem nonempty_bunTwist_comp {ρ ρ' : G ⊗ F ⟶ G} [IsMonHom ρ] [IsMonHom ρ']
    (hρ : lift ρ (snd G F) ≫ ρ' = fst G F) (ξ : SchemeTorsor F X) :
    Nonempty ((bunTwist ρ ξ).comp (bunTwist ρ' ξ) ⟶ BasedFunctor.id _) := by
  have hid (A : BunPoint X G) : X ◁ (algSpec k).map (𝟙 A.algebra).op = 𝟙 _ := by simp
  let E (A : BunPoint X G) : SchemeTorsor F (X ⊗ (algSpec k).obj (.op A.algebra)) :=
    ξ.pullback (fst X _)
  have key (A : BunPoint X G) : ∃ θ : MapOver (X ◁ (algSpec k).map (𝟙 A.algebra).op)
      (twist ρ' (twist ρ A.torsor (E A)) (E A)) A.torsor,
      toDoubleTwist ρ ρ' A.torsor (E A) ≫ θ.hom = A.torsor.prodFst (E A) := by
    obtain ⟨θ, ⟨h₁, h₂, h₃⟩, -⟩ := existsUnique_induced_desc (fst G F)
      (toDoubleTwist ρ ρ' A.torsor (E A)) (toDoubleTwist_proj _ _)
      (act_toDoubleTwist hρ A.torsor (E A)) (q := X ◁ (algSpec k).map (𝟙 A.algebra).op)
      (F := A.torsor) (A.torsor.prodFst (E A)) (by simp [prod_proj]) (by rw [act_prodFst])
    exact ⟨⟨θ, isPullback_of_equivariant θ h₂ h₃, h₃⟩, h₁⟩
  choose θ hθ using key
  let app (A : BunPoint X G) : A ⟶ (twistFunctor ρ' ξ).obj ((twistFunctor ρ ξ).obj A) :=
    ⟨𝟙 A.algebra, θ A⟩
  have hnat {A C : BunPoint X G} (m : A ⟶ C) : m ≫ app C =
      app A ≫ (twistFunctor ρ' ξ).map ((twistFunctor ρ ξ).map m) := by
    let n := twistMap ρ' (twistMap ρ m.torsor (pullbackFstMap ξ _)) (pullbackFstMap ξ _)
    have h : (θ C).compOver m.torsor (f' := X ◁ (algSpec k).map m.map.op)
          (by rw [hid, Category.id_comp]) =
        n.compOver (θ A) (by rw [hid, Category.comp_id]) := by
      refine mapOver_ext_of_equivariant (fst G F) (toDoubleTwist_proj _ _)
        (act_toDoubleTwist hρ C.torsor (E C)) ?_
      change _ ≫ (θ C).hom ≫ _ = _ ≫ n.hom ≫ (θ A).hom
      rw [reassoc_of% hθ C, reassoc_of% toDoubleTwist_map, hθ A, prodMapOver_hom_fst]
    exact BunPoint.Hom.ext ((Category.comp_id _).trans (Category.id_comp _).symm)
      (congrArg MapOver.hom h)
  exact ⟨CoarseFunctor.invTransformation (F := BasedFunctor.id _)
    ⟨{ app := app, naturality := fun A C m => hnat m },
      fun A => isHomLift_id_of_map_eq (bunStack X G) (app A) rfl rfl rfl⟩⟩

/-- **The twist by a torsor of a central subgroup is an equivalence** on bundles. -/
theorem isPointEquivalence_bunTwist {j : F ⟶ G} [IsMonHom j] (hj : IsCentralPoint j)
    (ξ : SchemeTorsor F X) :
    haveI := isMonHom_centralMul hj
    IsPointEquivalence (bunTwist (centralMul j) ξ) := by
  have := isMonHom_centralMul hj
  have := hj.isMonHom_inv
  have hj' : IsCentralPoint j⁻¹ := fun V t g => by
    rw [GrpObj.comp_inv, inv_mul_eq_iff_eq_mul, ← mul_assoc, hj, mul_inv_cancel_right]
  have := isMonHom_centralMul hj'
  obtain ⟨α⟩ := nonempty_bunTwist_comp (ρ := centralMul j) (ρ' := centralMul j⁻¹) (by
    rw [lift_centralMul, centralMul, GrpObj.comp_inv, mul_inv_cancel_right]) ξ
  obtain ⟨β⟩ := nonempty_bunTwist_comp (ρ := centralMul j⁻¹) (ρ' := centralMul j) (by
    rw [lift_centralMul, centralMul, GrpObj.comp_inv, inv_mul_cancel_right]) ξ
  exact .of_inverse α β

end MainEquivalence

end SatakeTheory

end
