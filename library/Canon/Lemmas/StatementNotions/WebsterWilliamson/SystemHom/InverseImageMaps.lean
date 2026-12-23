import Canon.Lemmas.StatementNotions.WebsterWilliamson.SystemHom.InverseImage

/-!
# Maps between inverse images of sheaves

Let `u : C ⥤ D` and `c : C ⥤ C` be functors between sites. A map from `u` to `c ⋙ u` gives a map
from the inverse image under `c` of the inverse image of a sheaf under `u` to the latter, for
instance a Frobenius map. The map from the inverse image of `Hom(K, L)` to `Hom` of the inverse
images commutes with such maps.

## Main definitions and results

* `WebsterWilliamson.sheafInverseImageMap J T R θ`: the map that belongs to a map `θ` from `u` to
  `c ⋙ u`.
* `WebsterWilliamson.inverseImageHom_comp_map`: it commutes with the map for `Hom(K, L)`.
-/

open CategoryTheory Opposite CochainComplex.HomComplex

noncomputable section

namespace WebsterWilliamson

theorem shrinkMap_comp {R : Type} [CommRing R] {M N P : Type 1} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P] [Small.{0} M] [Small.{0} N]
    [Small.{0} P] (a : M →ₗ[R] N) (b : N →ₗ[R] P) :
    shrinkMap a ≫ shrinkMap b = shrinkMap (b ∘ₗ a) := by
  ext z
  simp [shrinkMap]

variable {C D : Type 1} [Category.{0} C] [Category.{0} D] (J : GrothendieckTopology C)
  (T : GrothendieckTopology D) (R : Type) [CommRing R] {u : C ⥤ D} {c : C ⥤ C} [u.IsContinuous J T]
  [c.IsContinuous J J] (θ : u ⟶ c ⋙ u)

/-- The map from the inverse image under `c` of an inverse image under `u` that a map from `u` to
`c ⋙ u` gives. -/
def sheafInverseImageMap : u.sheafPushforwardContinuous (ModuleCat.{0} R) J T ⋙
    c.sheafPushforwardContinuous _ J J ⟶ u.sheafPushforwardContinuous _ J T where
  app M := ⟨{
    app X := M.obj.map (θ.app X.unop).op
    naturality _ _ f := (M.obj.map_comp _ _).symm.trans
      ((congrArg (fun a ↦ M.obj.map a.op) (θ.naturality f.unop).symm).trans (M.obj.map_comp _ _)) }⟩
  naturality _ _ f := Sheaf.hom_ext (NatTrans.ext (funext fun X ↦
    (f.hom.naturality (θ.app X.unop).op).symm))

/-- The same map for complexes. -/
def inverseImageComplexMap :
    inverseImageComplex J T R u ⋙ inverseImageComplex J J R c ⟶ inverseImageComplex J T R u where
  app K :=
    { f n := (sheafInverseImageMap J T R θ).app (K.X n)
      comm' n m _ := ((sheafInverseImageMap J T R θ).naturality (K.d n m)).symm }
  naturality _ _ f := by
    ext n : 1
    exact (sheafInverseImageMap J T R θ).naturality (f.f n)

variable {J T R} (K L : CochainComplex (Sheaf T (ModuleCat.{0} R)) ℤ)

variable {K L} in
theorem cochainMap_sheafInverseImageMap {n : ℤ} (X : C)
    (z : Cochain (restrictedComplex K (u.obj (c.obj X)))
      (restrictedComplex L (u.obj (c.obj X))) n) :
    cochainMap R (𝟙 _) (restrictedMap ((inverseImageComplexMap J T R θ).app L) X) n
        (pullCochain c X (pullCochain u (c.obj X) z)) =
      cochainMap R (restrictedMap ((inverseImageComplexMap J T R θ).app K) X) (𝟙 _) n
        (pullCochain u X (restrictCochain (θ.app X) z)) := by
  ext p q h : 1
  rw [cochainMap_v, cochainMap_v]
  refine (Category.id_comp _).trans (Eq.trans ?_ (congrArg _ (Category.comp_id _)).symm)
  refine NatTrans.ext (funext fun W ↦ ?_)
  let a : Over.mk (u.map W.unop.hom ≫ θ.app X) ⟶ Over.mk (u.map (c.map W.unop.hom)) :=
    Over.homMk (θ.app W.unop.left) (θ.naturality _).symm
  exact ((z.v p q h).naturality a.op).symm

variable [EssentiallySmall.{0} C] [EssentiallySmall.{0} D]

/-- The map from the inverse image of `Hom(K, L)` to `Hom` of the inverse images commutes with the
maps that belong to a map from `u` to `c ⋙ u`. -/
theorem inverseImageHom_comp_map :
    (inverseImageComplex J J R c).map ((inverseImageHom J T R u).app (op K, L)) ≫
        (inverseImageHom J J R c).app
          (op ((inverseImageComplex J T R u).obj K), (inverseImageComplex J T R u).obj L) ≫
        (homFunctor J R).map (Prod.mkHom (𝟙 _) ((inverseImageComplexMap J T R θ).app L)) =
      (inverseImageComplexMap J T R θ).app ((homFunctor T R).obj (op K, L)) ≫
        (inverseImageHom J T R u).app (op K, L) ≫
          (homFunctor J R).map (Prod.mkHom ((inverseImageComplexMap J T R θ).app K).op (𝟙 _)) := by
  ext n : 1
  refine Sheaf.hom_ext (NatTrans.ext (funext fun X ↦ ?_))
  let a := (((inverseImageComplexMap J T R θ).app ((homFunctor T R).obj (op K, L))).f n).hom.app X
  let b := (((inverseImageComplex J J R c).map
    ((inverseImageHom J T R u).app (op K, L))).f n).hom.app X
  refine (congrArg (b ≫ ·) (shrinkMap_comp _ _)).trans (Eq.trans ?_
    (congrArg (a ≫ ·) (shrinkMap_comp _ _)).symm)
  exact shrinkMap_comp_eq fun z ↦ cochainMap_sheafInverseImageMap θ X.unop z

end WebsterWilliamson
