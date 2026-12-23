/-
The comparison with free modules and the embedded representations.
-/
import Canon.Lemmas.TensorCat.Gauging.DeEquivImage
import Canon.Lemmas.TensorCat.Gauging.Recovery.DeEquivariantization
import Canon.Lemmas.TensorCat.Gauging.Recovery.InducedFreeMonoidal
import Canon.Lemmas.TensorCat.Gauging.Recovery.InvariantPoint

/-!
# Induced modules of the embedded representations

Let the functor under a central functor be `V ↦ V ⊗ 𝟙` through maps `e` and let the points of
its regular algebra be the `e (δ_g)`.  The vector `e x` of `V ⊗ 𝟙` gives a point of the induced
module of `V ⊗ 𝟙`; in the free module on `V ⊗ 𝟙` it is the image of the invariant vector
`∑_g δ_g ⊗ g x`.  For a braided `G`-crossed category and an embedding of the representations
into its equivariantization all these data exist together.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped TensorProduct

universe v u w

namespace TensorCat.Gauging

variable {k : Type w} [Field k] {G : Type w} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C]

omit [Preadditive C] [Linear k C] [MonoidalPreadditive C] in
/-- A vector followed by a point on the left is their product. -/
theorem vec_comp_point {S S' X A Z : C} {f : 𝟙_ C ⟶ S} {b : S ⟶ S'} {c : S' ⟶ X} {v : 𝟙_ C ⟶ X}
    (h : f ≫ b ≫ c = v) (p : 𝟙_ C ⟶ A) (m : A ⊗ X ⟶ Z) :
    f ≫ b ≫ c ≫ ((λ_ X).inv ≫ p ▷ X) ≫ m = (λ_ (𝟙_ C)).inv ≫ (p ⊗ₘ v) ≫ m := by
  rw [reassoc_of% h, Category.assoc, leftUnitor_inv_naturality_assoc, whisker_exchange_assoc,
    ← MonoidalCategory.tensorHom_def_assoc]

namespace RegularPoints

open Equivariant (indFamily indMap)

variable [Fintype G] [DecidableEq G] {a : GroupAction G C}
  {T : CentralFunctor (Rep.FinDim k G) (Equivariant a)} {P : RegularPoints T}
  [HasFiniteBiproducts C] [∀ g, (a.F g).Additive]
  {e : ∀ V : Rep.FinDim k G, V.obj.V →ₗ[k]
    (𝟙_ C ⟶ ((T.toFunctor ⋙ Center.forget (Equivariant a)).obj V).obj)}
  (he : Equivariant.IsRepEmbeddingVia (T.toFunctor ⋙ Center.forget (Equivariant a)) e)
  (hPe : ∀ x, P.point x = e (Rep.FinDim.regularAlgebraMon k G).X (Pi.single x (1 : k) : G → k))

include he hPe in
omit [MonoidalPreadditive C] [HasFiniteBiproducts C] [∀ g, (a.F g).Additive] in
/-- The translate of a vector, tensored with the point of the same element. -/
theorem vec_freePoint_μ (V : Rep.FinDim k G) (x : V.obj.V) (g : G) :
    ε (a.F g) ≫ (a.F g).map (e V x) ≫
        (((T.toFunctor ⋙ Center.forget (Equivariant a)).obj V).u g).hom ≫
        P.freePoint ((T.toFunctor ⋙ Center.forget (Equivariant a)).obj V) g ≫
        (μ (T.toFunctor ⋙ Center.forget (Equivariant a))
          (Rep.FinDim.regularAlgebraMon k G).X V).1 =
      e ((Rep.FinDim.regularAlgebraMon k G).X ⊗ V)
        ((Pi.single g (1 : k) : G → k) ⊗ₜ[k] V.obj.ρ g x) := by
  obtain ⟨-, -, hequiv, -, hmul⟩ := he
  exact (vec_comp_point (hequiv V g x) (P.point g)
    (μ (T.toFunctor ⋙ Center.forget (Equivariant a))
      (Rep.FinDim.regularAlgebraMon k G).X V).1).trans
      ((congrArg (fun p : 𝟙_ C ⟶ ((T.toFunctor ⋙ Center.forget (Equivariant a)).obj
          (Rep.FinDim.regularAlgebraMon k G).X).obj =>
        (λ_ (𝟙_ C)).inv ≫ (p ⊗ₘ e V (V.obj.ρ g x)) ≫
          (μ (T.toFunctor ⋙ Center.forget (Equivariant a)) _ V).1) (hPe g)).trans
        (hmul _ V _ _).symm)

include he hPe in
omit [MonoidalPreadditive C] in
/-- The vector `e x` of an induced object in the free module, in `C`. -/
theorem indUnitHom_indMap_indFreeMap (V : Rep.FinDim k G) (x : V.obj.V) :
    Equivariant.indUnitHom a ≫ (indMap a (e V x)).1 ≫
        P.indFreeMap ((T.toFunctor ⋙ Center.forget (Equivariant a)).obj V) ≫
        (μ (T.toFunctor ⋙ Center.forget (Equivariant a))
          (Rep.FinDim.regularAlgebraMon k G).X V).1 =
      (ε (T.toFunctor ⋙ Center.forget (Equivariant a))).1 ≫
        ((T.toFunctor ⋙ Center.forget (Equivariant a)).map (invariantPoint V x)).1 := by
  have h1 : Equivariant.indUnitHom a ≫ (indMap a (e V x)).1 ≫
      P.indFreeMap ((T.toFunctor ⋙ Center.forget (Equivariant a)).obj V) ≫
      (μ (T.toFunctor ⋙ Center.forget (Equivariant a))
        (Rep.FinDim.regularAlgebraMon k G).X V).1 =
        ∑ g, e ((Rep.FinDim.regularAlgebraMon k G).X ⊗ V)
          ((Pi.single g (1 : k) : G → k) ⊗ₜ[k] V.obj.ρ g x) := by
    rw [← Category.comp_id (Equivariant.indUnitHom a),
      ← IsBilimit.total (biproduct.isBilimit (indFamily a (𝟙_ C)))]
    simp only [Preadditive.comp_sum, Preadditive.sum_comp, Category.assoc]
    refine Finset.sum_congr rfl fun g _ => ?_
    refine Eq.trans ?_ (vec_freePoint_μ he hPe V x g)
    rw [← Equivariant.indUnitHom_π a g]
    simp only [Category.assoc]
    refine congrArg (fun t => Equivariant.indUnitHom a ≫ biproduct.π (indFamily a (𝟙_ C)) g ≫ t) ?_
    change biproduct.ι (indFamily a (𝟙_ C)) g ≫ (biproduct.map fun z => (a.F z).map (e V x)) ≫
      P.indFreeMap _ ≫ _ = _
    rw [biproduct.ι_map_assoc]
    exact congrArg ((a.F g).map (e V x) ≫ ·) (P.ι_indFreeMap_assoc _ g _)
  obtain ⟨hnat, -, -, hunit, -⟩ := he
  rw [h1, ← hunit, ← hnat (𝟙_ _) ((Rep.FinDim.regularAlgebraMon k G).X ⊗ V)
    (invariantPoint V x) (1 : k), invariantPoint_one]
  exact (map_sum (e ((Rep.FinDim.regularAlgebraMon k G).X ⊗ V)) _ _).symm

variable [MonoidalCategory (Mod (Equivariant a) T.regularAlgebra.X)]
  [(Mod.forget (D := Equivariant a) T.regularAlgebra.X).LaxMonoidal]
  [P.indModuleFunctor.Monoidal]
  (hε : ε (Mod.forget (D := Equivariant a) T.regularAlgebra.X) ≫
    (ε P.indModuleFunctor).hom = ε (Equivariant.indFunctor a))

include he hPe hε in
/-- The vector `e x` gives in the free module on `V ⊗ 𝟙` the image of the invariant vector
`∑_g δ_g ⊗ g x`. -/
theorem unit_vec_indFreeIso (V : Rep.FinDim k G) (x : V.obj.V) :
    ε (Mod.forget (D := Equivariant a) T.regularAlgebra.X) ≫
        (ε P.indModuleFunctor ≫ P.indModuleFunctor.map (e V x) ≫
          (P.indFreeIso ((T.toFunctor ⋙ Center.forget (Equivariant a)).obj V)).hom).hom =
      ε (T.toFunctor ⋙ Center.forget (Equivariant a)) ≫
        (T.toFunctor ⋙ Center.forget (Equivariant a)).map (invariantPoint V x) ≫
        δ (T.toFunctor ⋙ Center.forget (Equivariant a))
          (Rep.FinDim.regularAlgebraMon k G).X V := by
  have h1 : (ε (Mod.forget (D := Equivariant a) T.regularAlgebra.X) ≫
      (ε P.indModuleFunctor ≫ P.indModuleFunctor.map (e V x) ≫
        (P.indFreeIso ((T.toFunctor ⋙ Center.forget (Equivariant a)).obj V)).hom).hom) ≫
        μ (T.toFunctor ⋙ Center.forget (Equivariant a))
          (Rep.FinDim.regularAlgebraMon k G).X V =
      ε (T.toFunctor ⋙ Center.forget (Equivariant a)) ≫
        (T.toFunctor ⋙ Center.forget (Equivariant a)).map (invariantPoint V x) := by
    refine Equivariant.hom_ext ?_
    refine Eq.trans ?_ (indUnitHom_indMap_indFreeMap he hPe V x)
    have e1 : (ε (Mod.forget (D := Equivariant a) T.regularAlgebra.X)).1 ≫
        (ε P.indModuleFunctor).hom.1 = Equivariant.indUnitHom a := congrArg Subtype.val hε
    rw [← e1]
    exact ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) (Category.assoc _ _ _))))).trans (Category.assoc _ _ _).symm
  exact (Category.comp_id _).symm.trans ((congrArg (_ ≫ ·)
    (Functor.Monoidal.μ_δ (T.toFunctor ⋙ Center.forget (Equivariant a)) _ V).symm).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h1).trans (Category.assoc _ _ _))))

end RegularPoints

section Embedded

attribute [local instance] CentralFunctor.tensorCategory CentralFunctor.tensorProjection

variable [HasFiniteBiproducts C]
  {S : BraidedGCrossed k G C} [BraidedCategory (Equivariant S.action)]
  [IsIdempotentComplete (Equivariant S.action)]
  {ι : Rep.FinDim k G ⥤ Equivariant S.action} [ι.Braided]

/-- For an embedding of the representations into the equivariantization of a braided `G`-crossed
category, through maps `vec`, there are points of the regular algebra and a monoidal structure on
the induced-module functor for which that functor is the free module functor on equivariant
objects, monoidally, and sends the vectors to the images of the invariant vectors. -/
theorem exists_indFreeEquivariantIso [Fintype G] [DecidableEq G]
    [IsCommMonObj (centralFunctorOfBraided ι).regularAlgebra.X]
    (hb : S.IsEquivariantBraiding ‹_›)
    {vec : ∀ V : Rep.FinDim k G, V.obj.V →ₗ[k] (𝟙_ C ⟶ (ι.obj V).obj)}
    (hvec : Equivariant.IsRepEmbeddingVia ι vec) :
    ∃ (P : RegularPoints (centralFunctorOfBraided ι)) (_ : P.IsPointFlip)
      (M : P.indModuleFunctor.CoreMonoidal),
      letI := M.toMonoidal
      (∀ X Y, proj (centralFunctorOfBraided ι) (P.indModule X) (P.indModule Y) ≫
          (μ P.indModuleFunctor X Y).hom = P.indMul X Y) ∧
        ε (Mod.forget (D := Equivariant S.action) (centralFunctorOfBraided ι).regularAlgebra.X) ≫
            (ε P.indModuleFunctor).hom = ε (Equivariant.indFunctor S.action) ∧
        ∃ hm, letI := P.indMapMonoidal hm
          letI := freeEquivariantMonoidal (centralFunctorOfBraided ι)
            (centralFunctorOfBraided_regularBraiding ι)
          NatTrans.IsMonoidal P.indFreeEquivariantIso.hom ∧
            ∀ (V : Rep.FinDim k G) (x : V.obj.V),
              ε (Mod.forget (D := Equivariant S.action)
                  (centralFunctorOfBraided ι).regularAlgebra.X) ≫
                (ε P.indModuleFunctor ≫ P.indModuleFunctor.map (vec V x) ≫
                  (P.indFreeEquivariantIso.hom.app (ι.obj V)).1).hom =
              ε ι ≫ ι.map (invariantPoint V x) ≫
                δ ι (Rep.FinDim.regularAlgebraMon k G).X V := by
  let T := centralFunctorOfBraided ι
  let := T.translationMonoidal
  obtain ⟨h, hs, -⟩ := T.tensorCategory_spec
  have he := isRepEmbeddingVia_centralFunctor hvec
  obtain ⟨P, hPe⟩ := exists_regularPoints T he
  have hβ := centralFunctorOfBraided_regularBraiding ι
  have hP := RegularPoints.isPointFlip (P := P) hb hβ
  obtain ⟨M, hμ, hε⟩ := RegularPoints.exists_coreMonoidal hP h
  let := M.toMonoidal
  have hm := P.isMonoidal_indTranslationIso h hμ hε hs
  refine ⟨P, hP, M, hμ, hε, hm, P.isMonoidal_indFreeEquivariantIso hP hβ hμ hε hm, fun V x => ?_⟩
  have hε' : ε ι = ε (T.toFunctor ⋙ Center.forget (Equivariant S.action)) := by
    change ε ι = 𝟙 _ ≫ 𝟙 _ ≫ ε ι
    rw [Category.id_comp, Category.id_comp]
  have hμ' : μ (T.toFunctor ⋙ Center.forget (Equivariant S.action))
      (Rep.FinDim.regularAlgebraMon k G).X V = μ ι (Rep.FinDim.regularAlgebraMon k G).X V := by
    change 𝟙 _ ≫ 𝟙 _ ≫ μ ι (Rep.FinDim.regularAlgebraMon k G).X V = _
    rw [Category.id_comp, Category.id_comp]
  have hδ : δ (T.toFunctor ⋙ Center.forget (Equivariant S.action))
      (Rep.FinDim.regularAlgebraMon k G).X V = δ ι (Rep.FinDim.regularAlgebraMon k G).X V := by
    refine (cancel_mono (μ ι (Rep.FinDim.regularAlgebraMon k G).X V)).1 ?_
    exact ((congrArg (_ ≫ ·) hμ'.symm).trans (Functor.Monoidal.δ_μ _ _ _)).trans
      (Functor.Monoidal.δ_μ ι _ _).symm
  refine (RegularPoints.unit_vec_indFreeIso he hPe hε V x).trans ?_
  rw [hδ, hε']
  rfl

end Embedded

end TensorCat.Gauging
