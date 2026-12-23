/-
A decomposition with one new 2-cell on some of the darts of another one.
-/
import Canon.Lemmas.StringNet.ExtendedEdgeErase

/-!
# One new 2-cell

A decomposition on some of the darts of another has one 2-cell `g` with a given word and has the
other 2-cells of that one, with their first sides.  A vertex on the word and the vertices of a
coloured graph on the first decomposition give the vertices of one on the second.  The erasure
of an edge, the removal of an edge with a free end and the merging of two 2-cells along a loop
all have this form.

## Main definitions

* `HasMergedCell`: the relation.
* `HasMergedCell.vertices`: the vertices below.

## Main results

* `HasMergedCell.colour_face`: the colours below.
* `HasMergedCell.hollowVertex_vertices`, `HasMergedCell.vertices_of_ne`: their values.
-/

universe v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory Autonomous StringNet CombinatorialMapB

variable {D V E F D' V' E' F' : Type t} [Finite D] [Finite D']

/-- `M'` lives on some of the darts of `M`, keeps their edges, signs and flips, has the 2-cell
`g` with the word `L`, and has the 2-cells of `M` otherwise. -/
structure HasMergedCell (M : CombinatorialMapB D V E F) (M' : CombinatorialMapB D' V' E' F')
    (ι : D' → D) (o : Orientation M) (o' : Orientation M') (base : F → D) (base' : F' → D')
    (em : E' → E) (g : F') (L : List D) : Prop where
  injective : Function.Injective ι
  flip_apply : ∀ x, ι (M'.flip x) = M.flip (ι x)
  orientation_eq : ∀ x, o'.1 x = o.1 (ι x)
  edge_eq : ∀ x, em (M'.edge x) = M.edge (ι x)
  face_base : ∀ f, M'.face (base' f) = f
  walk_new : (walk M' (base' g)).map ι = L
  base_old : ∀ f, f ≠ g → base (M.face (ι (base' f))) = ι (base' f)
  walk_old : ∀ f, f ≠ g → (walk M' (base' f)).map ι = walk M (base (M.face (ι (base' f))))
  face_old : ∀ x, M'.face x ≠ g → M.face (ι (base' (M'.face x))) = M.face (ι x)

namespace HasMergedCell

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C] [RightRigidCategory C]
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D}
  {o : Orientation M} {o' : Orientation M'} {base : F → D} {base' : F' → D'} {em : E' → E}
  {g : F'} {L : List D} (h : HasMergedCell M M' ι o o' base base' em g L)

include h

omit [Preadditive C] in

/-- The legs below are legs above. -/
theorem leg_eq (X : E → C) (x : D') :
    leg M' o' (fun e => X (em e)) x = leg M o X (ι x) := by
  simp only [leg, h.orientation_eq, h.edge_eq]

omit [Preadditive C] in
/-- The word of the new 2-cell. -/
theorem boundaryWord_new (X : E → C) :
    boundaryWord M' o' base' (fun e => X (em e)) g = listObj (leg M o X) L :=
  listObj_eq_of_map (h.leg_eq X) h.walk_new

omit [Preadditive C] in
/-- The word of another 2-cell. -/
theorem boundaryWord_old (X : E → C) {f : F'} (hf : f ≠ g) :
    boundaryWord M' o' base' (fun e => X (em e)) f =
      boundaryWord M o base X (M.face (ι (base' f))) :=
  listObj_eq_of_map (h.leg_eq X) (h.walk_old f hf)

variable {Y : F → Option (Center C)} {Y' : F' → Option (Center C)} (hg : Y' g = none)
  (hY : ∀ f, f ≠ g → Y (M.face (ι (base' f))) = Y' f)

include hg hY in
omit [Preadditive C] [RightRigidCategory C] in
/-- The colours below, when the darts of the new word lie in 2-cells without colour. -/
theorem colour_face (hK : ∀ y ∈ L, Y (M.face y) = none) (x : D') :
    Y' (M'.face x) = Y (M.face (ι x)) := by
  by_cases hx : M'.face x = g
  · rw [hx, hg]
    refine (hK _ ?_).symm
    rw [← h.walk_new]
    exact List.mem_map.2 ⟨x, (mem_walk_iff M' _ x).2 (hx.trans (h.face_base g).symm), rfl⟩
  · rw [← hY _ hx, h.face_old x hx]

open Classical in
/-- **The vertices below**: the given one on the new word, those above otherwise. -/
def vertices (X : E → C) (χ : 𝟙_ C ⟶ listObj (leg M o X) L)
    (ψ : ∀ f, discSource (Y f) ⟶ boundaryWord M o base X f) (f : F') :
    discSource (Y' f) ⟶ boundaryWord M' o' base' (fun e => X (em e)) f :=
  if hf : f = g then
    eqToHom (discSource_eq_unit (hf ▸ hg)) ≫ χ ≫
      eqToHom ((h.boundaryWord_new X).symm.trans
        (congrArg (boundaryWord M' o' base' fun e => X (em e)) hf.symm))
  else
    eqToHom (congrArg discSource (hY f hf)).symm ≫ ψ (M.face (ι (base' f))) ≫
      eqToHom (h.boundaryWord_old X hf).symm

/-- The vertex of the new 2-cell. -/
theorem hollowVertex_vertices (X : E → C) (χ : 𝟙_ C ⟶ listObj (leg M o X) L)
    (ψ : ∀ f, discSource (Y f) ⟶ boundaryWord M o base X f) :
    hollowVertex Y' (h.vertices hg hY X χ ψ) g ≫ eqToHom (h.boundaryWord_new X) = χ := by
  rw [hollowVertex_of_eq _ hg, vertices, dif_pos rfl]
  simp

omit [Preadditive C] in
/-- The vertices of the other 2-cells are kept. -/
theorem vertices_of_ne (X : E → C) (χ : 𝟙_ C ⟶ listObj (leg M o X) L)
    (ψ : ∀ f, discSource (Y f) ⟶ boundaryWord M o base X f) {f : F'} (hf : f ≠ g) :
    h.vertices hg hY X χ ψ f = eqToHom (congrArg discSource (hY f hf)).symm ≫
      ψ (M.face (ι (base' f))) ≫ eqToHom (h.boundaryWord_old X hf).symm :=
  dif_neg hf

end HasMergedCell

end ShortProofs.TuraevViroExtended
