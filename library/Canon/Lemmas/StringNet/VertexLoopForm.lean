/-
Loops on a graph dual to a map with a vertex of valency two, in terms of the graph with the
vertex erased.
-/
import Canon.Lemmas.StringNet.LoopUnit
import Canon.Lemmas.StringNet.UnitLabel
import Canon.Lemmas.StringNet.VertexLoops
import Canon.Lemmas.StringNet.VertexUnbundle

/-!
# Loops on a graph in terms of the graph with a vertex erased

Let `M'` be the map `M` with a vertex of valency two erased. This file writes the class of a
coloured graph dual to `M` with loops added around the vertices in terms of the graph dual to
`M'` with the vertex erased: its vertices are the vertices of the erased graph, with a pair of
morphisms on every strand and the legs across the merged edge made two legs again. When the
loops are coloured by the unit object away from the erased vertex, the erased graph itself
appears, and the same holds for the unbundled graph of a graph dual to `M'`.

## Main results

* `StringNet.loops_mk_eq_mk_eraseVertex`: the graph with loops, for any colours of the loops.
* `StringNet.loops_mk_eq_mk_eraseVertex_of_unit`: the same for loops coloured by the unit
  object away from the erased vertex.
* `StringNet.loops_mk_unbundle`: the unbundled graph with such loops.
-/

universe w v u t

namespace StringNet

open CategoryTheory MonoidalCategory Autonomous

section Sign

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The morphism that an isomorphism induces on a signed strand is the action of the pair of
the isomorphism and its inverse. -/
theorem signedHom_eq_signedMap : ∀ (b : Bool) {X Y : C} (g : X ≅ Y),
    signedHom b g = signedMap b g.hom g.inv
  | true, _, _, _ => rfl
  | false, _, _, _ => rfl

end Sign

section Loops

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C]
  {D V E F D' V' E' F' : Type t} [Finite D] [Finite D']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D} {d : D}
  {o : Orientation M} {o' : Orientation M'} {base : F → D} {base' : F' → D'}

/-- **Loops on a graph, in terms of the graph with a vertex erased.** The class of a coloured
graph dual to `M` with loops coloured `a v` around the vertices is the class of the graph whose
vertices are those of the graph with the vertex erased and with the loops coloured `a' v` of
the new map, followed on every strand by the pair of morphisms that puts the loop around the
erased vertex between the two strands across the merged edge, and with the legs across the
merged edge made two legs again. -/
theorem loops_mk_eq_mk_eraseVertex (h : M.IsVertexErasure M' ι d)
    (ho : ∀ x, o'.1 x = o.1 (ι x)) (hbase : ∀ f, base (M.face (ι (base' f))) = ι (base' f))
    (hbase' : ∀ f, M'.face (base' f) = f) (a : V → C) (a' : V' → C)
    (ha : ∀ x, a' (M'.vert x) = a (M.vert (ι x))) (X : E → C)
    (ψ : ∀ f : F, 𝟙_ C ⟶ boundaryWord M o base X f) :
    loops k M o base a (mk k M o base X ψ) =
      mk k M o base (loopColour o a X)
        (Equiv.piCongrLeft (fun f : F => (𝟙_ C ⟶ boundaryWord M o base (loopColour o a X) f))
          (firstSideFace h hbase') fun f =>
            cornerVertex o' base' a' (fun y => η_ (a' (M'.vert ((M'.rot⁻¹ * M'.flip) y))) _)
                (eraseVertexColour M ι d o' X) f
                (ψ (M.face (ι (base' f))) ≫ (wordIso h ho hbase X f).hom) ≫
              listMap (fun x => signedMap (o'.1 x)
                  (eraseVertexLoopSplit h ho a a' ha X (M'.edge x))
                  (eraseVertexLoopJoin h ho a a' ha X (M'.edge x))) (walk M' (base' f)) ≫
              (wordIso h ho hbase (loopColour o a X) f).inv) := by
  rw [loops, cornerLoops_mk]
  congr 1
  funext f
  obtain ⟨f', rfl⟩ := (firstSideFace h hbase').surjective f
  rw [Equiv.piCongrLeft_apply_apply]
  exact ((Iso.eq_comp_inv _).2
    (cornerVertex_comp_wordIso h ho hbase a a' ha X f' (ψ (M.face (ι (base' f')))))).trans
    (Category.assoc _ _ _)

/-- The identification of the colour of a strand with its colour after loops coloured by the
unit object have been added around the vertices. -/
noncomputable def unitLoopIso (o : Orientation M) (X : E → C) (e : E) :
    X e ≅ loopColour o (fun _ : V => 𝟙_ C) X e :=
  unitLegIso C (X e)

omit [Preadditive C] in
/-- The vertex of a graph after loops coloured by the unit object have been added, in terms of
`StringNet.unitLoopIso`. -/
theorem cornerVertex_unit_eq (o : Orientation M) (base : F → D) (X : E → C) (f : F)
    (ψ : 𝟙_ C ⟶ boundaryWord M o base X f) :
    cornerVertex o base (fun _ : V => 𝟙_ C)
        (fun y => η_ ((fun _ : V => 𝟙_ C) (M.vert ((M.rot⁻¹ * M.flip) y))) _) X f ψ =
      ψ ≫ listMap (fun x => signedMap (o.1 x) (unitLoopIso o X (M.edge x)).hom
        (unitLoopIso o X (M.edge x)).inv) (walk M (base f)) := by
  refine (cornerVertex_unit o base X f ψ).trans ?_
  congr 2
  funext x
  exact signedHom_eq_signedMap _ _

/-- **Loops coloured by the unit object away from the erased vertex.** If the loops around
the vertices other than the erased one are coloured by the unit object, the class of a coloured
graph dual to `M` with the loops is the class of the graph whose vertices are those of the
graph with the vertex erased, followed on every strand by the pair of morphisms that puts the
strands of the loops next to the strand, and with the legs across the merged edge made two legs
again. -/
theorem loops_mk_eq_mk_eraseVertex_of_unit (h : M.IsVertexErasure M' ι d)
    (ho : ∀ x, o'.1 x = o.1 (ι x)) (hbase : ∀ f, base (M.face (ι (base' f))) = ι (base' f))
    (hbase' : ∀ f, M'.face (base' f) = f) (a : V → C)
    (ha : ∀ x : D', 𝟙_ C = a (M.vert (ι x))) (X : E → C)
    (ψ : ∀ f : F, 𝟙_ C ⟶ boundaryWord M o base X f) :
    loops k M o base a (mk k M o base X ψ) =
      mk k M o base (loopColour o a X)
        (Equiv.piCongrLeft (fun f : F => (𝟙_ C ⟶ boundaryWord M o base (loopColour o a X) f))
          (firstSideFace h hbase') fun f =>
            (ψ (M.face (ι (base' f))) ≫ (wordIso h ho hbase X f).hom) ≫
              listMap (fun x => signedMap (o'.1 x)
                  ((unitLoopIso o' (eraseVertexColour M ι d o' X) (M'.edge x)).hom ≫
                    eraseVertexLoopSplit h ho a (fun _ => 𝟙_ C) ha X (M'.edge x))
                  (eraseVertexLoopJoin h ho a (fun _ => 𝟙_ C) ha X (M'.edge x) ≫
                    (unitLoopIso o' (eraseVertexColour M ι d o' X) (M'.edge x)).inv))
                (walk M' (base' f)) ≫
              (wordIso h ho hbase (loopColour o a X) f).inv) := by
  rw [loops_mk_eq_mk_eraseVertex k h ho hbase hbase' a (fun _ => 𝟙_ C) ha X ψ]
  refine congrArg (fun v => mk k M o base (loopColour o a X)
    (Equiv.piCongrLeft (fun f : F => (𝟙_ C ⟶ boundaryWord M o base (loopColour o a X) f))
      (firstSideFace h hbase') v)) (funext fun f => ?_)
  have h1 := cornerVertex_unit_eq o' base' (eraseVertexColour M ι d o' X) f
    (ψ (M.face (ι (base' f))) ≫ (wordIso h ho hbase X f).hom)
  have h2 : (fun x => signedMap (o'.1 x)
        (unitLoopIso o' (eraseVertexColour M ι d o' X) (M'.edge x)).hom
        (unitLoopIso o' (eraseVertexColour M ι d o' X) (M'.edge x)).inv ≫
      signedMap (o'.1 x) (eraseVertexLoopSplit h ho a (fun _ => 𝟙_ C) ha X (M'.edge x))
        (eraseVertexLoopJoin h ho a (fun _ => 𝟙_ C) ha X (M'.edge x))) =
      fun x => signedMap (o'.1 x)
        ((unitLoopIso o' (eraseVertexColour M ι d o' X) (M'.edge x)).hom ≫
          eraseVertexLoopSplit h ho a (fun _ => 𝟙_ C) ha X (M'.edge x))
        (eraseVertexLoopJoin h ho a (fun _ => 𝟙_ C) ha X (M'.edge x) ≫
          (unitLoopIso o' (eraseVertexColour M ι d o' X) (M'.edge x)).inv) :=
    funext fun x => signedMap_comp _ _ _ _ _
  rw [h1, Category.assoc]
  refine congrArg (fun m => (ψ (M.face (ι (base' f))) ≫ (wordIso h ho hbase X f).hom) ≫ m) ?_
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
    ((listMap_comp _ _ _).symm.trans (congrArg (fun g => listMap g _) h2)))

/-- **The unbundled graph with loops coloured by the unit object away from the erased
vertex.** For a coloured graph dual to `M'`, the class of its unbundled graph with the loops is
the class of the graph whose vertices are those of the given graph, followed on every strand by
the pair of morphisms that unbundles the strand and puts the strands of the loops next to it,
and with the legs across the merged edge made two legs again. -/
theorem loops_mk_unbundle (h : M.IsVertexErasure M' ι d)
    (ho : ∀ x, o'.1 x = o.1 (ι x)) (hbase : ∀ f, base (M.face (ι (base' f))) = ι (base' f))
    (hbase' : ∀ f, M'.face (base' f) = f) (a : V → C)
    (ha : ∀ x : D', 𝟙_ C = a (M.vert (ι x))) (X : E' → C)
    (ψ : ∀ f : F', 𝟙_ C ⟶ boundaryWord M' o' base' X f) :
    loops k M o base a (mk k M o base (unbundleColour h o' X)
        (unbundleVertex h ho hbase hbase' X ψ)) =
      mk k M o base (loopColour o a (unbundleColour h o' X))
        (Equiv.piCongrLeft
          (fun f : F => (𝟙_ C ⟶ boundaryWord M o base (loopColour o a (unbundleColour h o' X)) f))
          (firstSideFace h hbase') fun f =>
            ψ f ≫
              listMap (fun x => signedMap (o'.1 x)
                  ((unbundleIso h o' X (M'.edge x)).inv ≫
                    (unitLoopIso o' (eraseVertexColour M ι d o' (unbundleColour h o' X))
                      (M'.edge x)).hom ≫
                    eraseVertexLoopSplit h ho a (fun _ => 𝟙_ C) ha (unbundleColour h o' X)
                      (M'.edge x))
                  ((eraseVertexLoopJoin h ho a (fun _ => 𝟙_ C) ha (unbundleColour h o' X)
                      (M'.edge x) ≫
                    (unitLoopIso o' (eraseVertexColour M ι d o' (unbundleColour h o' X))
                      (M'.edge x)).inv) ≫
                    (unbundleIso h o' X (M'.edge x)).hom))
                (walk M' (base' f)) ≫
              (wordIso h ho hbase (loopColour o a (unbundleColour h o' X)) f).inv) := by
  rw [loops_mk_eq_mk_eraseVertex_of_unit k h ho hbase hbase' a ha]
  refine congrArg (fun v => mk k M o base (loopColour o a (unbundleColour h o' X))
    (Equiv.piCongrLeft
      (fun f : F => (𝟙_ C ⟶ boundaryWord M o base (loopColour o a (unbundleColour h o' X)) f))
      (firstSideFace h hbase') v)) (funext fun f => ?_)
  have h1 : unbundleVertex h ho hbase hbase' X ψ (M.face (ι (base' f))) ≫
        (wordIso h ho hbase (unbundleColour h o' X) f).hom =
      ψ f ≫ listMap (fun x => signedMap (o'.1 x) (unbundleIso h o' X (M'.edge x)).inv
        (unbundleIso h o' X (M'.edge x)).hom) (walk M' (base' f)) := by
    rw [unbundleVertex_apply, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have h2 : (fun x => signedMap (o'.1 x) (unbundleIso h o' X (M'.edge x)).inv
        (unbundleIso h o' X (M'.edge x)).hom ≫
      signedMap (o'.1 x)
        ((unitLoopIso o' (eraseVertexColour M ι d o' (unbundleColour h o' X)) (M'.edge x)).hom ≫
          eraseVertexLoopSplit h ho a (fun _ => 𝟙_ C) ha (unbundleColour h o' X) (M'.edge x))
        (eraseVertexLoopJoin h ho a (fun _ => 𝟙_ C) ha (unbundleColour h o' X) (M'.edge x) ≫
          (unitLoopIso o' (eraseVertexColour M ι d o' (unbundleColour h o' X)) (M'.edge x)).inv)) =
      fun x => signedMap (o'.1 x)
        ((unbundleIso h o' X (M'.edge x)).inv ≫
          (unitLoopIso o' (eraseVertexColour M ι d o' (unbundleColour h o' X)) (M'.edge x)).hom ≫
          eraseVertexLoopSplit h ho a (fun _ => 𝟙_ C) ha (unbundleColour h o' X) (M'.edge x))
        ((eraseVertexLoopJoin h ho a (fun _ => 𝟙_ C) ha (unbundleColour h o' X) (M'.edge x) ≫
          (unitLoopIso o' (eraseVertexColour M ι d o' (unbundleColour h o' X)) (M'.edge x)).inv) ≫
          (unbundleIso h o' X (M'.edge x)).hom) :=
    funext fun x => signedMap_comp _ _ _ _ _
  rw [h1, Category.assoc]
  refine congrArg (fun m => ψ f ≫ m) ?_
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
    ((listMap_comp _ _ _).symm.trans (congrArg (fun g => listMap g _) h2)))

end Loops

end StringNet
