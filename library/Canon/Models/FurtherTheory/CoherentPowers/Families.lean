import Canon.Models.FurtherTheory.CoherentPowers.FramedSimplex

/-!
# Families of maps out of frames

A family of maps out of the nerves of frames, natural in the simplices of `A`, gives a map out of
the nerve of the category of simplices of `A` with frames.  A map out of `A` is such a family by
the projections of frames to simplices, and a family of homotopies with invertible edges makes two
families naturally equivalent.

## Main definitions and results

* `FurtherTheory.FrameFamily`, with `FrameFamily.desc`, `FrameFamily.comap`, `FrameFamily.ofMap`
* `FurtherTheory.FrameFamily.natEquiv_desc`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat
  InfinityCat.LocalizationExistence CobordismGeneral.Localisation

noncomputable section

namespace FurtherTheory

/-- A family of maps out of frames indexed by the simplices of `A`. -/
structure FrameFamily (A V : SSet.{u}) where
  /-- The maps. -/
  map : ∀ n : SimplexCategory, A.obj (op n) → (nerve (Frame.{u} n.len) ⟶ V)
  naturality : ∀ {m n : SimplexCategory} (θ : m ⟶ n) (a : A.obj (op n)),
    nerveMap (Frame.map θ.toOrderHom) ≫ map n a = map m (A.map θ.op a)

namespace FrameFamily

variable {A B V : SSet.{u}}

/-- The map out of the simplices with frames given by a family. -/
def desc (φ : FrameFamily A V) : nerve (FramedSimplex A) ⟶ V :=
  FramedSimplex.ofFrames φ.map φ.naturality

/-- The value at a chain is the map of the last simplex at the frames of the chain. -/
theorem desc_app (φ : FrameFamily A V) {l : SimplexCategoryᵒᵖ}
    (c : ComposableArrows (FramedSimplex A) l.unop.len) :
    φ.desc.app l c =
      (φ.map _ (c.obj (Fin.last _)).simplex).app l (FramedSimplex.frames (l := l.unop) c) :=
  rfl

/-- A family pulled back along a map. -/
def comap (φ : FrameFamily B V) (h : A ⟶ B) : FrameFamily A V where
  map n a := φ.map n (h.app _ a)
  naturality θ a := by rw [NatTrans.naturality_apply h θ.op a, φ.naturality]

/-- The family of a map, through the projections. -/
def ofMap (g : A ⟶ V) : FrameFamily A V where
  map n a := Frame.toSimplex n.len ≫
    (SSet.yonedaEquiv.symm (g.app _ a) : SSet.stdSimplex.obj n ⟶ V)
  naturality {m n} θ a := by
    rw [← Category.assoc, Frame.nerveMap_map_toSimplex]
    refine (Category.assoc _ _ _).trans ?_
    refine congrArg (Frame.toSimplex m.len ≫ ·) ?_
    rw [NatTrans.naturality_apply g θ.op a]
    exact SSet.yonedaEquiv.injective
      ((by rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_map]; rfl : _ = V.map θ.op _).trans
        (Equiv.apply_symm_apply _ _).symm)

/-- The family of a map gives the map after the projection. -/
theorem desc_ofMap (g : A ⟶ V) : (ofMap g).desc = FramedSimplex.toSimplicialSet A ≫ g :=
  SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun (c : ComposableArrows _ _) =>
    (NatTrans.naturality_apply g _ (c.obj (Fin.last _)).simplex).symm

/-- A family of transformations between two families, invertible at every frame. -/
structure Homotopy (φ φ' : FrameFamily A V) where
  /-- The transformations. -/
  map : ∀ n : SimplexCategory, A.obj (op n) → (nerve (Frame.{u} n.len) ⊗ Δ[1] ⟶ V)
  naturality : ∀ {m n : SimplexCategory} (θ : m ⟶ n) (a : A.obj (op n)),
    nerveMap (Frame.map θ.toOrderHom) ▷ Δ[1] ≫ map n a = map m (A.map θ.op a)
  ι₀_map : ∀ n a, ι₀ ≫ map n a = φ.map n a
  ι₁_map : ∀ n a, ι₁ ≫ map n a = φ'.map n a
  invertible : ∀ n a (x : Frame.{u} n.len), V.IsInvertibleEdge
    (yonedaEquiv (lift (SSet.const (nerveEquiv.symm x)) (𝟙 Δ[1]) ≫ map n a))

/-- Homotopic families give naturally equivalent maps. -/
theorem natEquiv_desc [Quasicategory V] {φ φ' : FrameFamily A V} (H : Homotopy φ φ') :
    NatEquiv φ.desc φ'.desc := by
  refine natEquiv_of_areNaturallyEquivalent ⟨FramedSimplex.ofFamily H.map H.naturality,
    SSet.hom_ext fun l => ConcreteCategory.hom_ext _ _ fun (c : ComposableArrows _ _) => ?_,
    SSet.hom_ext fun l => ConcreteCategory.hom_ext _ _ fun (c : ComposableArrows _ _) => ?_,
    fun k => ?_⟩
  · exact congrArg (fun ψ : nerve _ ⟶ V => ψ.app l (FramedSimplex.frames (l := l.unop) c))
      (H.ι₀_map _ (c.obj (Fin.last _)).simplex)
  · exact congrArg (fun ψ : nerve _ ⟶ V => ψ.app l (FramedSimplex.frames (l := l.unop) c))
      (H.ι₁_map _ (c.obj (Fin.last _)).simplex)
  · obtain ⟨x, rfl⟩ := nerveEquiv.symm.surjective k
    refine isInvertibleEdge_mk' (cast (congrArg V.IsInvertibleEdge ?_)
      (H.invertible _ x.simplex x.frame))
    refine congrArg (fun c => (H.map _ x.simplex).app (op ⦋1⦌) (c, yonedaEquiv (𝟙 Δ[1]))) ?_
    exact CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ _ =>
      heq_of_eq (Frame.hom_ext rfl fun _ => (Set.image_id _).symm)

/-- A family that inverts the edges fixing the vertex gives a map that inverts them. -/
theorem invertsEdges_desc (φ : FrameFamily A V)
    (h : ∀ n a, InvertsEdges (Frame.fixedEdges n.len) (φ.map n a)) :
    InvertsEdges (nerveEdges (FramedSimplex.fixesIndex A)) φ.desc := by
  intro e he
  obtain ⟨x, y, f, rfl⟩ := ComposableArrows.mk₁_surjective e
  exact h _ _ _ he

/-- A map of simplicial sets gives a functor on simplices with frames. -/
def functorAlong (h : A ⟶ B) : FramedSimplex A ⥤ FramedSimplex B where
  obj x := ⟨⟨x.len, h.app _ x.simplex⟩, x.frame⟩
  map f := ⟨⟨f.operator, (NatTrans.naturality_apply h f.operator.op _).symm.trans
    (congrArg (h.app _) f.map_simplex)⟩, f.frame⟩

/-- The map of a family, restricted along a map, is the map of the family pulled back. -/
theorem nerveMap_functorAlong_desc (h : A ⟶ B) (φ : FrameFamily B V) :
    nerveMap (functorAlong h) ≫ φ.desc = (φ.comap h).desc :=
  rfl

/-- The projection to the simplicial set is natural. -/
theorem nerveMap_functorAlong_toSimplicialSet (h : A ⟶ B) :
    nerveMap (functorAlong h) ≫ FramedSimplex.toSimplicialSet B =
      FramedSimplex.toSimplicialSet A ≫ h :=
  SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun (c : ComposableArrows _ _) =>
    (NatTrans.naturality_apply h _ (c.obj (Fin.last _)).simplex).symm

end FrameFamily

end FurtherTheory
