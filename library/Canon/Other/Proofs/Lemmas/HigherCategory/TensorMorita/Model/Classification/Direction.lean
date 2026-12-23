import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Classification.Family
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Classification.RelativeVertices
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Classification.SegalOne

/-!
# Classification in the other directions

A classification is a Segal space in another direction when gluing in that direction is a trivial
fibration on the vertices along the classified one, also over the indices vanishing above it, and
it is essentially constant above a vanishing index in its own direction.
-/

open CategoryTheory Simplicial Opposite Limits HomotopicalAlgebra
open SSet.modelCategoryQuillen

universe u

namespace Canon

/-- Maps restricted to images along monomorphisms have a lifting property if the restrictions
have it. -/
theorem rlp_restrictMap_map_image (W : MorphismProperty SSet.{u}) {R R' S S' : SSet.{u}}
    {r : R ⟶ R'} {f : S ⟶ S'} {d : R ⟶ S} {d' : R' ⟶ S'} [Mono d] [Mono d'] (c : d ≫ f = r ≫ d')
    {U : R.Subcomplex} {U' : R'.Subcomplex} (u : U ≤ U'.preimage r)
    (h : U.image d ≤ (U'.image d').preimage f) (hr : W.rlp (SSet.restrictMap r u)) :
    W.rlp (SSet.restrictMap f h) := by
  let hd := isIso_restrictMap_image d U fun m x hx ↦ ⟨x, hx, rfl⟩
  let hd' := isIso_restrictMap_image d' U' fun m x hx ↦ ⟨x, hx, rfl⟩
  refine (W.rlp.arrow_mk_iso_iff (Arrow.isoMk (@asIso _ _ _ _ _ hd) (@asIso _ _ _ _ _ hd')
    ((cancel_mono (U'.image d').ι).1 ?_))).1 hr
  show (U.ι ≫ d) ≫ f = (U.ι ≫ r) ≫ d'
  rw [Category.assoc, Category.assoc, c]

/-- Isomorphic simplicial spaces have isomorphic maps onto composable pairs. -/
theorem SimplicialSpace.rlp_spineMap_of_iso {W : MorphismProperty SSet.{u}}
    {X Y : SimplicialSpace.{u}}
    (e : X ≅ Y) {m l : ℕ} (h : W.rlp (SimplicialSpace.spineMap X m l)) :
    W.rlp (SimplicialSpace.spineMap Y m l) := by
  refine (W.rlp.arrow_mk_iso_iff (Arrow.isoMk (e.app _) (asIso (pullback.map _ _ _ _
    (e.hom.app (op ⦋m⦌)) (e.hom.app (op ⦋l⦌)) (e.hom.app (op ⦋0⦌))
    (e.hom.naturality _) (e.hom.naturality _))) ?_)).1 h
  apply pullback.hom_ext <;>
    simp [SimplicialSpace.spineMap, SimplicialSpace.pairMap, pullback.map, pullback.lift_fst,
      pullback.lift_snd, pullback.lift_fst_assoc, pullback.lift_snd_assoc]

namespace MultiSimplicialSpace

variable {n : ℕ}

variable (i j : Fin n) (X : MultiSimplicialSpace.{u} n) (k : MultiSimplex n)

/-- The vertices along `i` as the index in `j` varies. -/
abbrev vertexFamily : SimplicialSpace.{u} :=
  (directionFunctor j k).op ⋙ directionVertices i X

/-- The vertices along `i` over the indices vanishing above it, as the index in `j` varies. -/
abbrev zeroVertexFamily : SimplicialSpace.{u} :=
  (directionFunctor j k ⋙ zeroAboveFunctor i).op ⋙ directionVertices i X

/-- The values at one degree of the classifications along `i` as the index in `j` varies. -/
noncomputable abbrev classifiedFamily : SimplicialSpace.{u} :=
  (directionFunctor j k).op ⋙ classifyFamily i X ⋙ (evaluation _ _).obj (op (k i))

variable {i j X k}

/-- Gluing in `j` is a trivial fibration on classifications if it is one on vertices along `i`,
also over the indices vanishing above `i`, where the first vertex of edges is a Kan fibration of
cores. -/
theorem rlp_spineMap_classifiedFamily (hX : IsSegalAlong i X) {m : ℕ}
    (hV : (MorphismProperty.monomorphisms SSet.{u}).rlp
      (SimplicialSpace.spineMap (vertexFamily i j X k) m 1))
    (hV₀ : (MorphismProperty.monomorphisms SSet.{u}).rlp
      (SimplicialSpace.spineMap (zeroVertexFamily i j X k) m 1))
    (hg : Fibration (SSet.coreMap
      ((zeroVertexFamily i j X k).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op))) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp
      (SimplicialSpace.spineMap (classifiedFamily i j X k) m 1) := by
  let W := zeroVertexFamily i j X k
  let V := vertexFamily i j X k
  let d : ∀ a : SimplexCategoryᵒᵖ, W.obj a ⟶ V.obj a := fun a ↦
    (directionVertices i X).map (toZeroAbove i ((directionFunctor j k).obj a.unop)).op
  have hd : ∀ a, Mono (d a) := fun a ↦ mono_degeneracy (i := i) (X := X) (op _)
  have c : ∀ {a b : SimplexCategoryᵒᵖ} (f : a ⟶ b), d a ≫ V.map f = W.map f ≫ d b := fun f ↦ by
    refine ((directionVertices i X).map_comp _ _).symm.trans
      (Eq.trans ?_ ((directionVertices i X).map_comp _ _))
    exact congrArg (fun g ↦ (directionVertices i X).map (Quiver.Hom.op g))
      (comp_toZeroAbove i ((directionFunctor j k).map f.unop))
  have : SSet.Quasicategory (W.obj (op ⦋m⦌)) := quasicategory_directionVertices hX
    (op (zeroAbove i ((directionFunctor j k).obj ⦋m⦌)))
  have : SSet.KanComplex ((W.obj (op ⦋m⦌)).core : SSet.{u}) :=
    SSet.kanComplex_core (hasEquivalenceHornFillers_directionVertices hX _)
  let pre := fun {a b : SimplexCategory} (f : a ⟶ b) ↦
    directionObjects_le_preimage i X ((directionFunctor j k).map f).op
  refine rlp_lift_pinnedDiagramMap_app (V.map_frontIncl_last m 1)
    (pre (SimplicialSpace.frontIncl m 1)) (pre (SimplicialSpace.backIncl m 1))
    (pre (SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m))) (pre (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0))
    hV ?_ _
  exact rlp_restrictMap_image (V.map_frontIncl_last m 1) (W.map_frontIncl_last m 1) (c _) (c _)
    (c _) (c _) (pre (SimplicialSpace.frontIncl m 1)) (pre (SimplicialSpace.backIncl m 1))
    (SSet.core_le_preimage _) (SSet.core_le_preimage _)
    (SSet.rlp_restrictMap_core _ hV₀ _)

/-- A map of indices along which restriction is a discrete fibration and a Kan fibration of cores
gives Kan fibrations of classifications. -/
theorem fibration_pinned_of_discreteFibration (hX : IsSegalAlong i X) {k₁ k₀ : MultiSimplex n}
    (q : k₀ ⟶ k₁) (hq : SimplicialSpace.IsDiscreteFibration (X := X.direction i k₁)
      (Y := X.direction i k₀) (Functor.whiskerRight (NatTrans.op ((directionFunctors i).map q)) X))
    (hg : Fibration (SSet.coreMap ((directionVertices i X).map (zeroAboveMap i q).op)))
    (b : SimplexCategoryᵒᵖ) : Fibration (((classifyFamily i X).map q.op).app b) := by
  have := quasicategory_directionVertices hX (op k₁)
  have := quasicategory_directionVertices hX (op k₀)
  have : SSet.InnerFibration ((directionVertices i X).map q.op) :=
    hq.innerFibration_levelVerticesMap (hX.isDiscretelyFibrant _) (hX.isDiscretelyFibrant _)
      (hX.isSegalSpace _) (hX.isSegalSpace _)
  refine fibration_pinnedDiagramMap_app (hasEquivalenceHornFillers_directionVertices hX (op k₀))
    (F := (directionVertices i X).map q.op)
    (hq.hasEquivalenceHornLifts_levelVerticesMap (hX.isDiscretelyFibrant _)
      (hX.isDiscretelyFibrant _) (hX.isSegalSpace _) (hX.isSegalSpace _))
    (directionObjects_le_core (op k₁)) (directionObjects_le_preimage i X q.op) ?_ b
  let D := directionVertices i X
  have c : D.map (toZeroAbove i k₁).op ≫ D.map q.op =
      D.map (zeroAboveMap i q).op ≫ D.map (toZeroAbove i k₀).op := by
    rw [← D.map_comp, ← D.map_comp, ← op_comp, ← op_comp, comp_toZeroAbove]
  have h₁ : Mono (D.map (toZeroAbove i k₁).op) := mono_degeneracy (i := i) (X := X) (op k₁)
  have h₀ : Mono (D.map (toZeroAbove i k₀).op) := mono_degeneracy (i := i) (X := X) (op k₀)
  refine (fibration_iff _).2 (rlp_restrictMap_map_image J c (U := SSet.core _) (U' := SSet.core _)
    (SSet.core_le_preimage (D.map (zeroAboveMap i q).op))
    (directionObjects_le_preimage i X q.op) ((fibration_iff _).1 hg))

/-- The classified family is a Segal space if moreover the last vertex of edges is a discrete
fibration and a Kan fibration of cores. -/
theorem isSegalSpace_classifiedFamily (hX : IsSegalAlong i X)
    (hq : SimplicialSpace.IsDiscreteFibration (X := X.direction i ((directionFunctor j k).obj ⦋1⦌))
      (Y := X.direction i ((directionFunctor j k).obj ⦋0⦌))
      (Functor.whiskerRight (NatTrans.op ((directionFunctors i).map
        ((directionFunctor j k).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ (Fin.last 1))))) X))
    (hV : ∀ m, (MorphismProperty.monomorphisms SSet.{u}).rlp
      (SimplicialSpace.spineMap (vertexFamily i j X k) m 1))
    (hV₀ : ∀ m, (MorphismProperty.monomorphisms SSet.{u}).rlp
      (SimplicialSpace.spineMap (zeroVertexFamily i j X k) m 1))
    (hg : ∀ e : Fin 2, Fibration (SSet.coreMap
      ((zeroVertexFamily i j X k).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ e).op))) :
    (classifiedFamily i j X k).IsSegalSpace := by
  refine SimplicialSpace.isSegalSpace_of_rlp_spineMap_one
    (fun a ↦ kanComplex_classifyFamily hX (op ((directionFunctor j k).obj a.unop)) (op (k i))) ?_
    fun m ↦ rlp_spineMap_classifiedFamily hX (hV m) (hV₀ m) (hg 0)
  exact fibration_pinned_of_discreteFibration hX
    ((directionFunctor j k).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ (Fin.last 1))) hq (hg (Fin.last 1)) _

/-- Squares of the values of a family of diagrams at varying degrees. -/
theorem family_transport {C J : Type} [Category C] [Category J] (F : C ⥤ J ⥤ SSet.{u}) {p q : C}
    (D : p ⟶ q) {r a a' : J} (e : r ⟶ a) (e' : r ⟶ a') (g : a ⟶ a') (h : e' = e ≫ g) :
    (F.map D).app r ≫ (F.obj q).map e' = (F.obj p).map e ≫ (F.map D).app a ≫ (F.obj q).map g := by
  rw [h, Functor.map_comp, NatTrans.naturality_assoc]

variable (X k) in
/-- The classified family compared with the classification in the other direction. -/
noncomputable def toOtherDirection (hij : i ≠ j) :
    classifiedFamily i j X k ⟶ (classify i X).direction j k where
  app b := ((classifyFamily i X).obj (op ((directionFunctor j k).obj b.unop))).map
    (eqToHom (directionFunctor_obj_of_ne hij b.unop)).op
  naturality b c f :=
    family_transport (classifyFamily i X) ((directionFunctor j k).map f.unop).op
      (eqToHom (directionFunctor_obj_of_ne hij b.unop)).op
      (eqToHom (directionFunctor_obj_of_ne hij c.unop)).op
      ((directionFunctor j k).map f.unop i).op (Quiver.Hom.unop_inj (by
        change eqToHom (directionFunctor_obj_of_ne hij c.unop) =
          (directionFunctor j k).map f.unop i ≫ eqToHom (directionFunctor_obj_of_ne hij b.unop)
        rw [directionFunctor_map_of_ne hij]
        simp))

/-- The classification is a Segal space in another direction as soon as its family is. -/
theorem isSegalSpace_direction_classify (hX : IsSegalAlong i X) (hij : i ≠ j)
    (h : (classifiedFamily i j X k).IsSegalSpace) :
    ((classify i X).direction j k).IsSegalSpace :=
  h.of_levelwise (F := toOtherDirection X k hij)
    (fun b ↦ show IsWeakEquivalence
      (((classifyFamily i X).obj (op ((directionFunctor j k).obj b.unop))).map
        (eqToHom (directionFunctor_obj_of_ne hij b.unop)).op) from .of_isIso _)
    fun _ ↦ kanComplex_classify hX _

/-- A classification is essentially constant above a vanishing index in its direction. -/
theorem isWeakEquivalence_classify_toZeroAbove (hk : k i = ⦋0⦌) :
    IsWeakEquivalence ((classify i X).map (toZeroAbove i k).op) := by
  let F := classifyFamily i X
  have e : (classify i X).map (toZeroAbove i k).op =
      (F.map (toZeroAbove i k).op).app (op (zeroAbove i k i)) ≫
        (F.obj (op k)).map (toZeroAbove i k i).op := rfl
  rw [e]
  have : IsIso (toZeroAbove i k i) := by
    rw [toZeroAbove, dif_neg (lt_irrefl i)]
    exact ⟨eqToHom (if_neg (lt_irrefl i)), eqToHom_trans _ _, eqToHom_trans _ _⟩
  have : IsIso (toZeroAbove i k i).op := isIso_op _
  refine IsWeakEquivalence.comp ?_ (@IsWeakEquivalence.of_isIso _ _ _
    (Functor.map_isIso (F.obj (op k)) (toZeroAbove i k i).op))
  have hz : zeroAbove i k i = ⦋0⦌ := (if_neg (lt_irrefl i)).trans hk
  let d := (directionVertices i X).map (toZeroAbove i k).op
  have h₀ := directionObjects_eq_core (X := X) (zeroAbove i k) fun l hl ↦ if_pos hl
  have hle := directionObjects_le_preimage i X (toZeroAbove i k).op
  suffices IsWeakEquivalence ((pinnedDiagramMap d hle).app (op ⦋0⦌)) by
    change IsWeakEquivalence ((pinnedDiagramMap d hle).app (op (zeroAbove i k i)))
    rw [hz]
    exact this
  let p : (SSet.stdSimplex.{u}.obj ⦋0⦌) _⦋0⦌ := SSet.stdSimplex.obj₀Equiv.symm 0
  have he : (pinnedDiagramMap d hle).app (op ⦋0⦌) ≫ evalPinned (directionObjects i X (op k)) p =
      evalPinned (directionObjects i X (op (zeroAbove i k))) p ≫ SSet.restrictMap d hle := by
    refine (cancel_mono (directionObjects i X (op k)).ι).1 ?_
    show ((pinnedMaps _ _).ι ≫ (ihom _).map d) ≫ evalVertex p _ =
      ((pinnedMaps _ _).ι ≫ evalVertex p _) ≫ d
    rw [Category.assoc, Category.assoc, ihom_map_evalVertex]
  refine (IsWeakEquivalence.comp_iff_left
    (IsWeakEquivalence.of_isIso (evalPinned (directionObjects i X (op k)) p))).1 ?_
  refine (congrArg IsWeakEquivalence he).mpr ?_
  refine (@IsWeakEquivalence.of_isIso _ _ _ (isIso_evalPinned_point p)).comp ?_
  have hr : ∀ {T : ((directionVertices i X).obj (op (zeroAbove i k))).Subcomplex}
      (h : T ≤ (directionObjects i X (op k)).preimage d),
      T = ((directionVertices i X).obj (op (zeroAbove i k))).core →
        IsIso (SSet.restrictMap d h) := by
    rintro _ h rfl
    have : Mono d := mono_degeneracy (i := i) (X := X) (op k)
    exact isIso_restrictMap_image d _ h
  exact @IsWeakEquivalence.of_isIso _ _ _ (hr hle h₀)

end MultiSimplicialSpace

end Canon
