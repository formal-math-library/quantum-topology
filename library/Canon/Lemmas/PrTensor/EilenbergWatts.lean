/-
Linear functors on vector spaces that preserve coproducts are determined by their value at
the ground field; consequences for functors of two variables and the tensor product.
-/
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import Mathlib.CategoryTheory.Linear.FunctorCategory
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.FreeModule.Basic

/-!
# Linear functors on vector spaces and their value at the ground field

Let `k` be a field and `D` a `k`-linear category. For linear functors `G`, `G'` from vector
spaces over `k` to `D`, with `G` preserving small coproducts, evaluation at `k` is a
bijection from natural transformations `G ⟶ G'` to morphisms `G(k) ⟶ G'(k)`: every vector
space is a coproduct of copies of `k`. This is the part of the Eilenberg–Watts theorem that
needs no construction of functors.

* `PrTensorLemmas.natTrans_ext_of_app_unit`, `PrTensorLemmas.exists_natTrans_app_unit`:
  injectivity and surjectivity of evaluation at `k`.
* `PrTensorLemmas.nonempty_iso_of_iso_app_unit`: an isomorphism `G(k) ≅ G'(k)` extends.
* `PrTensorLemmas.natTrans_ext_of_app_obj_unit`, `PrTensorLemmas.exists_natTrans_app_obj`,
  `PrTensorLemmas.nonempty_comp_iso_of_unit`: for a functor of two variables `T`, from vector
  spaces and `X` to `X`, linear and cocontinuous in the first variable and with
  `T(k, -) ≅ 𝟭`, composition with `T` is faithful, full and essentially surjective from
  cocontinuous linear functors on `X` to functors of two variables that are cocontinuous and
  linear in each. For the tensor product of vector spaces this is the case `X` = vector
  spaces, with the left unitor.
-/

namespace PrTensorLemmas

open CategoryTheory CategoryTheory.Limits

universe u v w v' w'

variable (k : Type u) [Field k]

/-- The linear map `k → V` with value `v` at `1`, as a morphism of vector spaces. -/
noncomputable def vec (V : ModuleCat.{u} k) (v : V) : ModuleCat.of k k ⟶ V :=
  ModuleCat.ofHom (LinearMap.toSpanSingleton k V v)

variable {k}

theorem vec_comp {V W : ModuleCat.{u} k} (v : V) (φ : V ⟶ W) :
    vec k V v ≫ φ = vec k W (φ.hom v) := by
  ext
  simp [vec]

theorem vec_one : vec k (ModuleCat.of k k) (1 : k) = 𝟙 _ := by
  ext
  simp [vec]

/-- A basis of a vector space exhibits it as the coproduct of copies of `k`. -/
noncomputable def basisCofanIsColimit {ι : Type u} {V : ModuleCat.{u} k}
    (b : Module.Basis ι k V) : IsColimit (Cofan.mk V fun i => vec k V (b i)) :=
  Cofan.IsColimit.mk _ (fun s => ModuleCat.ofHom (b.constr k fun i => (s.inj i).hom (1 : k)))
    (fun s i => by
      ext
      simp [vec])
    (fun s m hm => by
      ext : 1
      apply b.ext
      intro i
      simp [← hm, vec])

theorem vec_eq_sum {ι : Type u} {V : ModuleCat.{u} k} (b : Module.Basis ι k V) (v : V) :
    vec k V v = ∑ i ∈ (b.repr v).support, b.repr v i • vec k V (b i) := by
  conv_lhs => rw [← b.linearCombination_repr v, Finsupp.linearCombination_apply, Finsupp.sum]
  ext
  simp [vec]

section EilenbergWatts

variable {D : Type w} [Category.{v} D]

/-- The image under a coproduct preserving functor of the decomposition of a vector space
along a basis. -/
noncomputable def mapBasisCofanIsColimit (G : ModuleCat.{u} k ⥤ D)
    [∀ ι : Type u, PreservesColimitsOfShape (Discrete ι) G] {ι : Type u} {V : ModuleCat.{u} k}
    (b : Module.Basis ι k V) : IsColimit (Cofan.mk (G.obj V) fun i => G.map (vec k V (b i))) :=
  isColimitCofanMkObjOfIsColimit G _ _ (basisCofanIsColimit b)

/-- A natural transformation out of a functor on vector spaces that preserves coproducts is
determined by its component at `k`. -/
theorem natTrans_ext_of_app_unit {G G' : ModuleCat.{u} k ⥤ D}
    [∀ ι : Type u, PreservesColimitsOfShape (Discrete ι) G] {α β : G ⟶ G'}
    (h : α.app (ModuleCat.of k k) = β.app (ModuleCat.of k k)) : α = β := by
  ext V
  refine Cofan.IsColimit.hom_ext
    (mapBasisCofanIsColimit G (Module.Free.chooseBasis k V)) _ _ fun i => ?_
  change G.map _ ≫ α.app V = G.map _ ≫ β.app V
  rw [α.naturality, β.naturality, h]

variable [Preadditive D] [Linear k D]
variable (G G' : ModuleCat.{u} k ⥤ D) [G.Additive] [G.Linear k] [G'.Additive] [G'.Linear k]
  [∀ ι : Type u, PreservesColimitsOfShape (Discrete ι) G]

/-- The component at `V` of the natural transformation with a given component at `k`. -/
noncomputable def extendApp (f : G.obj (ModuleCat.of k k) ⟶ G'.obj (ModuleCat.of k k))
    (V : ModuleCat.{u} k) : G.obj V ⟶ G'.obj V :=
  Cofan.IsColimit.desc (mapBasisCofanIsColimit G (Module.Free.chooseBasis k V))
    fun i => f ≫ G'.map (vec k V (Module.Free.chooseBasis k V i))

theorem map_vec_extendApp (f : G.obj (ModuleCat.of k k) ⟶ G'.obj (ModuleCat.of k k))
    (V : ModuleCat.{u} k) (v : V) :
    G.map (vec k V v) ≫ extendApp G G' f V = f ≫ G'.map (vec k V v) := by
  have hb : ∀ i, G.map (vec k V (Module.Free.chooseBasis k V i)) ≫ extendApp G G' f V =
      f ≫ G'.map (vec k V (Module.Free.chooseBasis k V i)) := fun i =>
    Cofan.IsColimit.fac (mapBasisCofanIsColimit G (Module.Free.chooseBasis k V)) _ i
  rw [vec_eq_sum (Module.Free.chooseBasis k V) v]
  simp only [Functor.map_sum, Functor.map_smul, Preadditive.sum_comp, Preadditive.comp_sum,
    Linear.smul_comp, Linear.comp_smul, hb]

/-- A morphism `G(k) ⟶ G'(k)` extends to a natural transformation `G ⟶ G'`, when `G` and
`G'` are linear functors on vector spaces and `G` preserves coproducts. -/
theorem exists_natTrans_app_unit (f : G.obj (ModuleCat.of k k) ⟶ G'.obj (ModuleCat.of k k)) :
    ∃ α : G ⟶ G', α.app (ModuleCat.of k k) = f := by
  refine ⟨{ app := extendApp G G' f, naturality := fun V W φ => ?_ }, ?_⟩
  · refine Cofan.IsColimit.hom_ext
      (mapBasisCofanIsColimit G (Module.Free.chooseBasis k V)) _ _ fun i => ?_
    change G.map _ ≫ G.map φ ≫ extendApp G G' f W = G.map _ ≫ extendApp G G' f V ≫ G'.map φ
    rw [← G.map_comp_assoc, vec_comp, map_vec_extendApp,
      reassoc_of% (map_vec_extendApp G G' f V), ← G'.map_comp, vec_comp]
  · have := map_vec_extendApp G G' f (ModuleCat.of k k) (1 : k)
    rwa [vec_one, G.map_id, G'.map_id, Category.id_comp, Category.comp_id] at this

/-- Two linear functors on vector spaces that preserve coproducts are isomorphic as soon as
their values at `k` are. -/
theorem nonempty_iso_of_iso_app_unit [∀ ι : Type u, PreservesColimitsOfShape (Discrete ι) G']
    (e : G.obj (ModuleCat.of k k) ≅ G'.obj (ModuleCat.of k k)) : Nonempty (G ≅ G') := by
  obtain ⟨α, hα⟩ := exists_natTrans_app_unit G G' e.hom
  obtain ⟨β, hβ⟩ := exists_natTrans_app_unit G' G e.inv
  exact ⟨⟨α, β, natTrans_ext_of_app_unit (by simp [hα, hβ]),
    natTrans_ext_of_app_unit (by simp [hα, hβ])⟩⟩

end EilenbergWatts

section Unit

variable {X : Type w} [Category.{v} X] {L : Type w'} [Category.{v'} L]
variable (T : ModuleCat.{u} k ⥤ X ⥤ X) (e : T.obj (ModuleCat.of k k) ≅ 𝟭 X)

include e in
/-- Let `T` be a functor of two variables, from vector spaces and `X` to `X`, whose
restriction to the first variable equal to `k` is isomorphic to the identity. A natural
transformation of functors on `X` is determined by its components at the values of `T`. -/
theorem natTrans_ext_of_app_obj_unit {G G' : X ⥤ L} {α β : G ⟶ G'}
    (h : ∀ x : X, α.app ((T.obj (ModuleCat.of k k)).obj x) =
      β.app ((T.obj (ModuleCat.of k k)).obj x)) : α = β := by
  ext x
  have hα := α.naturality (e.inv.app x)
  have hβ := β.naturality (e.inv.app x)
  rw [← cancel_mono (G'.map (e.inv.app x))]
  exact (hα.symm.trans (by rw [h x])).trans hβ

variable [∀ x : X, PreservesColimitsOfSize.{u, u} (T.flip.obj x)]

include e in
/-- Let `T` be a functor of two variables, from vector spaces and `X` to `X`, cocontinuous
in the first variable, whose restriction to the first variable equal to `k` is isomorphic to
the identity. Every natural transformation between the composites of `T` with two functors
on `X`, the first of them cocontinuous, comes from a natural transformation of the
functors. -/
theorem exists_natTrans_app_obj (G G' : X ⥤ L) [PreservesColimitsOfSize.{u, u} G]
    (θ : T ⋙ (Functor.whiskeringRight X X L).obj G ⟶
      T ⋙ (Functor.whiskeringRight X X L).obj G') :
    ∃ α : G ⟶ G', ∀ (V : ModuleCat.{u} k) (x : X), α.app ((T.obj V).obj x) = (θ.app V).app x := by
  let α : G ⟶ G' := (Functor.leftUnitor G).inv ≫ Functor.whiskerRight e.inv G ≫
    θ.app (ModuleCat.of k k) ≫ Functor.whiskerRight e.hom G' ≫ (Functor.leftUnitor G').hom
  have hα : ∀ x : X, α.app x =
      G.map (e.inv.app x) ≫ (θ.app (ModuleCat.of k k)).app x ≫ G'.map (e.hom.app x) :=
    fun x => by simp [α]
  have he : ∀ x : X, (T.obj (ModuleCat.of k k)).map (e.hom.app x) =
      e.hom.app ((T.obj (ModuleCat.of k k)).obj x) := fun x => by
    have := e.hom.naturality (e.hom.app x)
    rw [← cancel_mono (e.hom.app x)]
    exact this
  have h₁ : ∀ x : X, α.app ((T.obj (ModuleCat.of k k)).obj x) =
      (θ.app (ModuleCat.of k k)).app x := fun x => by
    have hθ := (θ.app (ModuleCat.of k k)).naturality (e.hom.app x)
    change G.map ((T.obj (ModuleCat.of k k)).map (e.hom.app x)) ≫
        (θ.app (ModuleCat.of k k)).app x =
      _ ≫ G'.map ((T.obj (ModuleCat.of k k)).map (e.hom.app x)) at hθ
    rw [hα, ← he, ← hθ, ← G.map_comp_assoc, he, Iso.inv_hom_id_app, G.map_id,
      Category.id_comp]
  have hH : ∀ ι : Type u,
      PreservesColimitsOfShape (Discrete ι) (T ⋙ (Functor.whiskeringRight X X L).obj G) :=
    fun ι => preservesColimitsOfShape_of_evaluation _ _ fun x =>
      (inferInstance : PreservesColimitsOfShape (Discrete ι) (T.flip.obj x ⋙ G))
  have : Functor.whiskerLeft T ((Functor.whiskeringRight X X L).map α) = θ :=
    natTrans_ext_of_app_unit (by
      ext x
      exact h₁ x)
  exact ⟨α, fun V x => congrArg (fun τ => (NatTrans.app (NatTrans.app τ V) x)) this⟩

variable [Preadditive X] [Linear k X] [Preadditive L] [Linear k L]
  [∀ x : X, (T.flip.obj x).Additive] [∀ x : X, (T.flip.obj x).Linear k]

include e in
/-- Let `T` be a functor of two variables, from vector spaces and `X` to `X`, linear and
cocontinuous in the first variable, whose restriction to the first variable equal to `k` is
isomorphic to the identity. Every functor of two variables `F`, from vector spaces and `X` to
`L`, that is linear and cocontinuous in each variable is isomorphic to the composite of `T`
with a functor of one variable, namely the restriction of `F` to the first variable equal
to `k`. -/
theorem nonempty_comp_iso_of_unit (F : ModuleCat.{u} k ⥤ X ⥤ L)
    [(F.obj (ModuleCat.of k k)).Additive] [(F.obj (ModuleCat.of k k)).Linear k]
    [PreservesColimitsOfSize.{u, u} (F.obj (ModuleCat.of k k))]
    [∀ x : X, (F.flip.obj x).Additive] [∀ x : X, (F.flip.obj x).Linear k]
    [∀ x : X, PreservesColimitsOfSize.{u, u} (F.flip.obj x)] :
    Nonempty (T ⋙ (Functor.whiskeringRight X X L).obj (F.obj (ModuleCat.of k k)) ≅ F) := by
  let H : ModuleCat.{u} k ⥤ X ⥤ L :=
    T ⋙ (Functor.whiskeringRight X X L).obj (F.obj (ModuleCat.of k k))
  have hH₁ : H.Additive := ⟨fun {V V' f g} => by
    ext x
    change (F.obj (ModuleCat.of k k)).map ((T.flip.obj x).map (f + g)) =
      (F.obj (ModuleCat.of k k)).map ((T.flip.obj x).map f) +
        (F.obj (ModuleCat.of k k)).map ((T.flip.obj x).map g)
    rw [Functor.map_add, Functor.map_add]⟩
  have hH₂ : H.Linear k := ⟨fun {V V'} f r => by
    ext x
    change (F.obj (ModuleCat.of k k)).map ((T.flip.obj x).map (r • f)) =
      r • (F.obj (ModuleCat.of k k)).map ((T.flip.obj x).map f)
    rw [Functor.map_smul, Functor.map_smul]⟩
  have hF₁ : F.Additive := ⟨fun {V V' f g} => by
    ext x
    exact (F.flip.obj x).map_add⟩
  have hF₂ : F.Linear k := ⟨fun {V V'} f r => by
    ext x
    exact (F.flip.obj x).map_smul r f⟩
  have hH₃ : ∀ ι : Type u, PreservesColimitsOfShape (Discrete ι) H := fun ι =>
    preservesColimitsOfShape_of_evaluation H _ fun x =>
      (inferInstance : PreservesColimitsOfShape (Discrete ι)
        (T.flip.obj x ⋙ F.obj (ModuleCat.of k k)))
  have hF₃ : ∀ ι : Type u, PreservesColimitsOfShape (Discrete ι) F := fun ι =>
    preservesColimitsOfShape_of_evaluation F _ fun x =>
      (inferInstance : PreservesColimitsOfShape (Discrete ι) (F.flip.obj x))
  exact nonempty_iso_of_iso_app_unit H F
    (Functor.isoWhiskerRight e (F.obj (ModuleCat.of k k)) ≪≫ Functor.leftUnitor _)

end Unit

end PrTensorLemmas
