import Canon.Lemmas.SatakeTheory.Tori.Scalars.Automorphic.PointChange
import Canon.Lemmas.SatakeTheory.Tori.Scalars.PointPaths
import Canon.Lemmas.SatakeTheory.Tori.Scalars.SpanComposite

/-!
# Points carried by maps of spaces

Maps of the spaces over families of operations carry points along with their paths.  This holds for
the points over operations whose output is kept, and for those over two families of which a third
one is a part.

## Main definitions and results

* `SatakeTheory.KeptOutputs`: a family of operations whose outputs are kept.
* `SatakeTheory.PointsCarried.kept`: points over such operations.
* `SatakeTheory.PointChange.exists_pointsCarried`: points over two families of operations.
-/

universe u

open CategoryTheory Limits SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  InfinityCat LanglandsTheory

noncomputable section

namespace SatakeTheory

variable {O O' J J' : Type u} [Category.{0} O] [Category.{0} O'] [Category.{0} J] [Category.{0} J']
  {Φ : O ⥤ O'} {π : O ⥤ FinPtd.{u}} {π' : O' ⥤ FinPtd.{u}} {ι : PositionEmbedding Φ π π'}
  {B W W' C : SSet.{u}} {ω : W ⟶ nerve (Operation π)} {β : W ⟶ B}

variable (ι) in
/-- The outputs of a family of operations are kept. -/
structure KeptOutputs (F : J ⥤ Operation π) : Type u where
  /-- The output among those that are kept. -/
  root : ∀ i, Fin (π'.obj (Φ.obj (F.obj i).tgt)).card
  toFun_root : ∀ i, ι.toFun _ (root i) = (F.obj i).root

namespace KeptOutputs

variable {F G : J ⥤ Operation π} (r : KeptOutputs ι F) (s : KeptOutputs ι G)

/-- The operations with these outputs. -/
def operations : J ⥤ KeptOperation ι where
  obj i := ⟨(F.obj i).src, (F.obj i).tgt, (F.obj i).hom, r.root i⟩
  map f := ⟨(F.map f).pre, (F.map f).post, (F.map f).fac, by
    have h := (F.map f).map_root
    rwa [← r.toFun_root, ← r.toFun_root] at h⟩
  map_id i := Operation.Hom.ext (congrArg Operation.Hom.pre (F.map_id i) :)
    (congrArg Operation.Hom.post (F.map_id i) :)
  map_comp f g := Operation.Hom.ext (congrArg Operation.Hom.pre (F.map_comp f g) :)
    (congrArg Operation.Hom.post (F.map_comp f g) :)

/-- A transformation of such operations. -/
def map (τ : F ⟶ G) : r.operations ⟶ s.operations where
  app i := ⟨(τ.app i).pre, (τ.app i).post, (τ.app i).fac, by
    have h := (τ.app i).map_root
    rwa [← r.toFun_root, ← s.toFun_root] at h⟩
  naturality _ _ f := Operation.Hom.ext (congrArg Operation.Hom.pre (τ.naturality f) :)
    (congrArg Operation.Hom.post (τ.naturality f) :)

lemma operations_toWhole : r.operations ⋙ KeptOperation.toWhole ι = F :=
  CategoryTheory.Functor.hext
    (fun i => congrArg (Operation.mk (F.obj i).src (F.obj i).tgt (F.obj i).hom) (r.toFun_root i))
    fun i j _ => heq_operationHom (r.toFun_root i) (r.toFun_root j) rfl rfl

lemma nerveHomotopy_map (τ : F ⟶ G) : nerveHomotopy (Functor.whiskerRight (r.map s τ)
    (KeptOperation.toWhole ι)) = nerveHomotopy τ :=
  nerveHomotopy_congr r.operations_toWhole s.operations_toWhole fun i =>
    heq_operationHom (r.toFun_root i) (s.toFun_root i) rfl rfl

end KeptOutputs

/-- **A map of the spaces over operations with kept output** carries points along. -/
theorem PointsCarried.kept {ω' : W' ⟶ nerve (Operation π')} {β' : W' ⟶ B}
    (α : pullback (nerveMap (KeptOperation.toKept ι)) ω' ⟶ W)
    (hω : α ≫ ω = pullback.fst _ _ ≫ nerveMap (KeptOperation.toWhole ι))
    (hβ : α ≫ β = pullback.snd _ _ ≫ β') (hW' : leftFibrations (lift ω' β'))
    {F G : J ⥤ Operation π} {r : KeptOutputs ι F} {s : KeptOutputs ι G} {τ : F ⟶ G}
    {j : C ⟶ nerve J} {b : C ⟶ B} {x y : C ⟶ pullback (nerveMap (KeptOperation.toKept ι)) ω'}
    (hx : x ≫ pullback.fst _ _ = j ≫ nerveMap r.operations)
    (hy : y ≫ pullback.fst _ _ = j ≫ nerveMap s.operations)
    (h : PointsCarried ω' β' j b (Functor.whiskerRight (r.map s τ) (KeptOperation.toKept ι))
      (x ≫ pullback.snd _ _) (y ≫ pullback.snd _ _)) :
    PointsCarried ω β j b τ (x ≫ α) (y ≫ α) := by
  obtain ⟨l, l₀, l₁, lω, lβ⟩ := h.exists_path hW'
  let L : C ⊗ Δ[1] ⟶ pullback (nerveMap (KeptOperation.toKept ι)) ω' :=
    pullback.lift (j ▷ Δ[1] ≫ nerveHomotopy (r.map s τ)) l (by
      rw [lω, Category.assoc, nerveHomotopy_comp_nerveMap_eq_whiskerRight])
  have h₁ : L ≫ pullback.fst _ _ = j ▷ Δ[1] ≫ nerveHomotopy (r.map s τ) := pullback.lift_fst _ _ _
  have h₂ : L ≫ pullback.snd _ _ = l := pullback.lift_snd _ _ _
  have e₀ : ι₀ ≫ L = x := by
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, h₁, ι₀_comp_assoc, ι₀_nerveHomotopy, hx]
    · rw [Category.assoc, h₂, l₀]
  have e₁ : ι₁ ≫ L = y := by
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, h₁, ι₁_comp_assoc, ι₁_nerveHomotopy, hy]
    · rw [Category.assoc, h₂, l₁]
  have := PointsCarried.of_path (ω := ω) (β := β) (j := j) (b := b) (τ := τ) (L ≫ α)
    (by rw [Category.assoc, hω, reassoc_of% h₁, nerveHomotopy_comp_nerveMap_eq_whiskerRight,
      r.nerveHomotopy_map])
    (by rw [Category.assoc, hβ, reassoc_of% h₂, lβ])
  rwa [reassoc_of% e₀, reassoc_of% e₁] at this

/-- **Points over two families of operations** of which a third one is a part: points over the third
are carried to given ones and to their values. -/
theorem PointChange.exists_pointsCarried {T K L : J ⥤ Operation π} {N : ObjectProperty J}
    {τ : T ⟶ K} {τ' : N.ι ⋙ T ⟶ N.ι ⋙ L} (c : PointChange ω β τ τ') (A : J' ⥤ J)
    (hA : ∀ i, N (A.obj i)) {j : C ⟶ nerve J'} {x : C ⟶ pullback (nerveMap K) ω}
    (hx : x ≫ pullback.fst _ _ = j ≫ nerveMap A) :
    ∃ m : C ⟶ W, PointsCarried ω β j (x ≫ pullback.snd _ _ ≫ β) (Functor.whiskerLeft A τ) m
        (x ≫ pullback.snd _ _) ∧
      PointsCarried ω β j (x ≫ pullback.snd _ _ ≫ β) (Functor.whiskerLeft (N.lift A hA) τ') m
        (x ≫ c.map) := by
  let x₀ : C ⟶ pointsOf ω K N := Subcomplex.lift x (range_le_fullSubcomplex x fun z => by
    change N (nerveEquiv ((x ≫ pullback.fst _ _).app _ z))
    rw [hx]
    exact hA _)
  have hx₀ : x₀ ≫ pointsOfι ω K N = x := Subcomplex.lift_ι _ _
  have hj : x₀ ≫ pointsOf.operation ω K N = j ≫ nerveMap (N.lift A hA) := by
    refine hom_ext_nerveMap_ι N ?_
    rw [Category.assoc, pointsOf.operation_ι, reassoc_of% hx₀, hx]
    rfl
  refine ⟨x ≫ ι₀ ≫ c.back, ?_, ?_⟩
  · have := PointsCarried.of_path (ω := ω) (β := β) (j := j) (b := x ≫ pullback.snd _ _ ≫ β)
      (τ := Functor.whiskerLeft A τ) (x ▷ Δ[1] ≫ c.back)
      (by rw [Category.assoc, c.back_operation, ← Category.assoc, ← comp_whiskerRight, hx,
        comp_whiskerRight, Category.assoc, nerveMap_whiskerRight_nerveHomotopy])
      (by rw [Category.assoc, c.back_base, whiskerRight_fst_assoc])
    rwa [ι₀_comp_assoc, ι₁_comp_assoc, c.ι₁_back] at this
  · have := PointsCarried.of_path (ω := ω) (β := β) (j := j) (b := x ≫ pullback.snd _ _ ≫ β)
      (τ := Functor.whiskerLeft (N.lift A hA) τ') (x₀ ▷ Δ[1] ≫ c.forth)
      (by rw [Category.assoc, c.forth_operation, ← Category.assoc, ← comp_whiskerRight, hj,
        comp_whiskerRight, Category.assoc, nerveMap_whiskerRight_nerveHomotopy])
      (by rw [Category.assoc, c.forth_base, whiskerRight_fst_assoc, reassoc_of% hx₀])
    rwa [ι₀_comp_assoc, ι₁_comp_assoc, c.ι₀_forth, c.ι₁_forth, reassoc_of% hx₀,
      reassoc_of% hx₀] at this

end SatakeTheory

end
