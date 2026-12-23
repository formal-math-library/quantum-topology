import Canon.Lemmas.StatementNotions.Supercohomology.EvenCells.Lift

/-!
# Names for the values of central functors

Morphisms of linear Gray categories over `E` preserve the values of the central functors up to
isomorphism.  Names for these values at a vertex are preserved on the nose.

## Main definitions

* `StatementNotions.VertexNames.along`: the names of isomorphic objects.
* `StatementNotions.VertexNames.square`: the names of squares.
-/

universe w u v₁ u₁

open CategoryTheory Bicategory HigherFusion

namespace StatementNotions.VertexNames

open FurtherProofs Cells GrayWords
open FurtherProofs.MultifusionClassification (PathObj pathCat pathGray pathGrayFst pathGraySnd
  pathGrayMap pathCatFst pathCatSnd pathCatMap pathCatMap_fst endMap_fst snd_castEnd
  cell_compatIso_fst cell_compatIso_snd)
open UniversalMonoid (word word_comp word_eqToHom word_injective)
open CoherentSections (isUnit_cell)

variable {k : Type w} [Field k] {ι : Type} {E : Type u₁} [Category.{v₁} E] [Preadditive E]
  [Linear k E] [MonoidalCategory E] [BraidedCategory E] {X Y Z : CentralCat.{w, u} k ι E} {i t : ι}
  {A : Type*} {ε : A → E}

/-- Names are equal if the endomorphisms of the unit and the isomorphisms are. -/
theorem ext_cell {N M : VertexNames X t ε} (h : ∀ a, N.name a = M.name a)
    (h' : ∀ a, cell (N.iso a).hom = cell (M.iso a).hom) : N = M := by
  obtain ⟨n, e⟩ := N
  obtain ⟨m, e'⟩ := M
  obtain rfl : n = m := funext h
  obtain rfl : e = e' := funext fun a => Iso.ext (cell_injective (h' a))
  rfl

/-- The image of names under an identity. -/
theorem map_id (N : VertexNames X t ε) : N.map (𝟙 X) = N :=
  ext_cell (fun _ => rfl) fun a => by
    have h := N.cell_map_iso (𝟙 X) a
    rw [cell_compatIso_id, one_mul] at h
    exact h

/-- The image of names under a composite. -/
theorem map_comp (Φ : X ⟶ Y) (Ψ : Y ⟶ Z) (N : VertexNames X t ε) :
    N.map (Φ ≫ Ψ) = (N.map Φ).map Ψ :=
  ext_cell (fun a => Functor.congr_obj (Φ.functor.endMap_comp_eq Ψ.functor t) (N.name a))
    fun a => by
      refine (isUnit_cell (compatIso (Φ ≫ Ψ) t (ε a))).mul_left_cancel ?_
      rw [cell_map_iso, cell_compatIso_comp, mul_assoc, cell_map_iso, ← map_mul, cell_map_iso]
      rfl

/-- Names at a vertex are names of the restrictions. -/
def reindex {κ : Type} (f : κ → ι) (i : κ) (N : VertexNames X (f i) ε) :
    VertexNames (X.reindex f) i ε := ⟨N.name, N.iso⟩

/-- The names of isomorphic objects. -/
def along {B : Type*} {ε' : B → E} (f : B → A) (e : ∀ b, ε' b ≅ ε (f b)) (N : VertexNames X t ε) :
    VertexNames X t ε' where
  name b := N.name (f b)
  iso b := (X.central.fn t).mapIso (e b) ≪≫ N.iso (f b)

/-- The images of the names of isomorphic objects. -/
theorem map_along {B : Type*} {ε' : B → E} (f : B → A) (e : ∀ b, ε' b ≅ ε (f b))
    (N : VertexNames X t ε) (Φ : X ⟶ Y) : (N.along f e).map Φ = (N.map Φ).along f e :=
  ext_cell (fun _ => rfl) fun b => by
    refine (isUnit_cell (compatIso Φ t (ε' b))).mul_left_cancel ?_
    rw [cell_map_iso]
    simp only [along, Iso.trans_hom, cell_comp, map_mul, Functor.mapIso_hom]
    rw [← mul_assoc, ← compatIso_natural, mul_assoc, cell_map_iso]

section Square

variable (N : VertexNames X i ε) (M : VertexNames X t ε) (p : ∀ i, X.toGrayCat.hom i t)

/-- The square of two names of an object. -/
def squareName (a : A) :
    PathObj.Hom (PathObj.unit X.toGrayCat p i) (PathObj.unit X.toGrayCat p i) where
  fst := N.name a
  snd := M.name a
  iso := whiskerRightIso (((X.toGrayCat.right (p i)).map _ _).mapIso (N.iso a).symm) _ ≪≫
    (PathObj.central p i X.central (ε a)).iso ≪≫
      whiskerLeftIso _ (((X.toGrayCat.left (p i)).map _ _).mapIso (M.iso a))

/-- The isomorphisms with names agree on the squares. -/
theorem matches_squareName (a : A) : PathObj.Hom.Matches (PathObj.central p i X.central (ε a))
    (N.squareName M p a) (N.iso a).hom (M.iso a).hom :=
  Iso.hom_inv_id_assoc (whiskerRightIso (((X.toGrayCat.right (p i)).map _ _).mapIso (N.iso a))
    (PathObj.unit X.toGrayCat p i).arrow) _

/-- The isomorphisms in the squares of names are half-braidings. -/
theorem cell_squareName (a : A) : tensorRight X.toGrayCat (p i) (cell (N.iso a).hom) *
    cell (N.squareName M p a).iso.hom = cell (X.central.halfBraiding (ε a) (p i)).hom *
      tensorLeft X.toGrayCat (p i) (cell (M.iso a).hom) :=
  (PathObj.Hom.matches_unit_iff.1 (N.matches_squareName M p a)).trans
    (congrArg (· * _) (PathObj.central_iso _ _))

/-- The names of squares. -/
def square : VertexNames (pathCat X p) i ε where
  name a := N.squareName M p a
  iso a := PathObj.homIso (N.iso a)

theorem square_fst : (N.square M p).map (pathCatFst X p) = N :=
  ext_cell (fun _ => rfl) fun a => by
    have h := (N.square M p).cell_map_iso (pathCatFst X p) a
    rw [cell_compatIso_fst, one_mul] at h
    exact h

theorem square_snd (hp) : (N.square M p).map (pathCatSnd X p hp) = M.reindex (fun _ => t) i :=
  ext_cell (fun _ => rfl) fun a => by
    have h := (N.square M p).cell_map_iso (pathCatSnd X p hp) a
    rw [cell_compatIso_snd, one_mul] at h
    exact h.trans (congrArg cell (PathObj.Hom.second_eq hp (N.matches_squareName M p a)))

/-- Names of squares are equal if the squares and the names of their first sides are. -/
theorem ext_square {p : ∀ i, X.toGrayCat.hom i t} {N M : VertexNames (pathCat X p) i ε}
    (h : ∀ a, N.name a = M.name a) (h' : N.map (pathCatFst X p) = M.map (pathCatFst X p)) :
    N = M := by
  have e (N : VertexNames (pathCat X p) i ε) (a : A) :
      cell ((N.map (pathCatFst X p)).iso a).hom =
        mapFun (pathGrayFst.fn i i) (cell (N.iso a).hom) := by
    have h := N.cell_map_iso (pathCatFst X p) a
    rw [cell_compatIso_fst, one_mul] at h
    exact h
  have h' (a : A) := (e N a).symm.trans ((congrArg (fun N => cell (N.iso a).hom) h').trans (e M a))
  obtain ⟨n, e⟩ := N
  obtain ⟨m, e'⟩ := M
  obtain rfl : n = m := funext h
  obtain rfl : e = e' := funext fun a => Iso.ext (PathObj.fst_injective (h' a))
  rfl

/-- The names of squares are natural. -/
theorem square_map (Φ : X ⟶ Y) {p' : ∀ i, Y.toGrayCat.hom i t}
    (h : ∀ i, Φ.functor.obj i t (p i) = p' i) :
    (N.square M p).map (pathCatMap Φ h) = (N.map Φ).square (M.map Φ) p' := by
  refine ext_square (fun a => PathObj.Hom.ext_cell ?_ ?_ ?_) ?_
  · exact endMap_fst Φ h (N.squareName M p a)
  · exact snd_castEnd _ _
  · refine (PathObj.Hom.cell_iso_castEnd _ _).trans ((PathObj.Hom.cell_iso_map _ _ _).trans ?_)
    refine ((isUnit_cell (compatIso Φ i (ε a) ≪≫ (N.map Φ).iso a)).map
      (tensorRight Y.toGrayCat (p' i))).mul_left_cancel ?_
    have h₁ := compatIso_half Φ (ε a) (p i)
    have h₂ := congrArg (mapFun (Φ.functor.fn i t)) (N.cell_squareName M p a)
    have h₃ := (N.map Φ).cell_squareName (M.map Φ) p' a
    rw [h] at h₁
    rw [map_mul, map_mul, mapFun_tensorRight, mapFun_tensorLeft, h, ← M.cell_map_iso Φ,
      map_mul, ← mul_assoc, h₁, mul_assoc, ← h₃] at h₂
    rw [Iso.trans_hom, cell_comp, N.cell_map_iso Φ]
    refine h₂.trans ?_
    rw [← mul_assoc, ← map_mul, N.cell_map_iso Φ]
    rfl
  · rw [← map_comp, pathCatMap_fst, map_comp, square_fst, square_fst]

end Square

end StatementNotions.VertexNames
