/-
The simplicial category of little discs in two presentations.
-/
import Canon.Lemmas.Published5.LittleDiscs.Simplices
import Canon.Other.Proofs.HigherCategory.FactorizationHomology.LittleDiscs

/-!
# The simplicial category of little discs in two presentations

A simplex of the space of maps in `Canon.LittleDiscs n` is a map of pointed sets with continuous
families of centres and radii.  In `Published5.LittleDiscs n` it is a singular simplex of the space
of morphisms, a morphism being a little disc or the base point for every disc of the source.  The
morphisms at the points of a simplex of the first kind form a simplex of the second kind.

## Main definitions

* `Links5.LittleDiscs.functor n`: the simplicial functor from the one category to the other.
-/

open CategoryTheory MonoidalCategory Opposite Simplicial Operad SimplicialCategory

noncomputable section

namespace Links5.LittleDiscs

open Canon (SegalGamma RectilinearFamily TopologicalSimplex)
open Published5 (LittleDiscs)
open Published5.LittleDiscs (Slot Disc IsApart)

variable {n : ℕ}

/-- As many discs as a finite pointed set has points besides the base point. -/
abbrev obj (n : ℕ) (X : SegalGamma) : LittleDiscs n := X.card

/-- The little disc at a point of the simplex of a family of embeddings. -/
def discAt {X Y : SegalGamma} {l : ℕ} (f : RectilinearFamily n X Y l) (t : TopologicalSimplex l)
    (i : Fin X.card) : Disc n where
  radius := f.radius i t
  centre := f.centre i t
  radius_pos := f.radius_pos i t
  radius_add_norm_le := by
    by_cases h : f.map.toFun i = none
    · rw [f.centre_of_none i h, f.radius_of_none i h]
      simp
    · rw [add_comm]
      exact f.inside i t h
  radius_eq_one h := by
    rcases n with - | n
    · rw [f.radius_of_dim_zero rfl i]
      rfl
    · exact absurd h (not_subsingleton_iff_nontrivial.2 inferInstance)

/-- The little disc depends continuously on the point of the simplex. -/
theorem continuous_discAt {X Y : SegalGamma} {l : ℕ} (f : RectilinearFamily n X Y l)
    (i : Fin X.card) : Continuous fun t => discAt f t i :=
  LittleDisk.continuous_iff.2 ⟨(f.radius i).continuous, (f.centre i).continuous⟩

/-- What a family of embeddings does with one disc at a point of the simplex. -/
def slotAt {X Y : SegalGamma} {l : ℕ} (f : RectilinearFamily n X Y l) (t : TopologicalSimplex l)
    (i : Fin X.card) : Slot (obj n Y) :=
  (f.map.toFun i).elim (Sum.inl PUnit.unit) fun j => Sum.inr ⟨j, discAt f t i⟩

/-- A disc that goes to the base point. -/
theorem slotAt_of_none {X Y : SegalGamma} {l : ℕ} {f : RectilinearFamily n X Y l}
    {i : Fin X.card} (h : f.map.toFun i = none) (t : TopologicalSimplex l) :
    slotAt f t i = Sum.inl PUnit.unit := by
  rw [slotAt, h]
  rfl

/-- A disc that goes into the disc with the index `j`. -/
theorem slotAt_of_some {X Y : SegalGamma} {l : ℕ} {f : RectilinearFamily n X Y l}
    {i : Fin X.card} {j : Fin Y.card} (h : f.map.toFun i = some j) (t : TopologicalSimplex l) :
    slotAt f t i = Sum.inr ⟨j, discAt f t i⟩ := by
  rw [slotAt, h]
  rfl

/-- A disc that is embedded in the disc with the index `j` goes there as a little disc. -/
theorem slotAt_eq_inr {X Y : SegalGamma} {l : ℕ} {f : RectilinearFamily n X Y l}
    {t : TopologicalSimplex l} {i : Fin X.card} {j : Fin Y.card} {d : Disc n}
    (h : slotAt f t i = Sum.inr ⟨j, d⟩) : f.map.toFun i = some j ∧ discAt f t i = d := by
  rcases hi : f.map.toFun i with - | j'
  · exact absurd ((slotAt_of_none hi t).symm.trans h) Sum.inl_ne_inr
  · obtain ⟨rfl, hd⟩ := Sigma.mk.inj (Sum.inr.inj ((slotAt_of_some hi t).symm.trans h))
    exact ⟨rfl, eq_of_heq hd⟩

/-- The discs that go into one disc do not overlap. -/
theorem isApart_slotAt {X Y : SegalGamma} {l : ℕ} (f : RectilinearFamily n X Y l)
    (t : TopologicalSimplex l) : IsApart (p := (obj n X)) (slotAt f t) := by
  intro i i' j d d' hne h h'
  obtain ⟨hi, rfl⟩ := slotAt_eq_inr h
  obtain ⟨hi', rfl⟩ := slotAt_eq_inr h'
  rw [LittleDisk.apart_iff, ← dist_eq_norm]
  exact f.separated i i' t hne (hi ▸ Option.some_ne_none j) (hi.trans hi'.symm)

/-- The morphism at a point of the simplex of a family of embeddings. -/
def homAt {X Y : SegalGamma} {l : ℕ} (f : RectilinearFamily n X Y l) (t : TopologicalSimplex l) :
    obj n X ⟶ obj n Y :=
  ⟨slotAt f t, isApart_slotAt f t⟩

/-- The morphism depends continuously on the point of the simplex. -/
theorem continuous_homAt {X Y : SegalGamma} {l : ℕ} (f : RectilinearFamily n X Y l) :
    Continuous (homAt f) := by
  refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
  rcases h : f.map.toFun i with - | j
  · exact continuous_const.congr fun t => (slotAt_of_none h t).symm
  · have hc : Continuous fun t => (Sum.inr ⟨j, discAt f t i⟩ : Slot (obj n Y)) :=
      continuous_inr.comp (continuous_sigmaMk.comp (continuous_discAt f i))
    exact hc.congr fun t => (slotAt_of_some h t).symm

/-- The identity of pointed sets with its discs is the identity. -/
theorem homAt_id (X : SegalGamma) {l : ℕ} (t : TopologicalSimplex l) :
    homAt (RectilinearFamily.id n X l) t = 𝟙 (obj n X) :=
  Subtype.ext (funext fun _ => rfl)

/-- The morphism of a composite is the composite of the morphisms. -/
theorem homAt_comp {X Y Z : SegalGamma} {l : ℕ} (f : RectilinearFamily n X Y l)
    (g : RectilinearFamily n Y Z l) (t : TopologicalSimplex l) :
    homAt (f.comp g) t = homAt f t ≫ homAt g t := by
  refine Subtype.ext (funext fun i => ?_)
  change slotAt (f.comp g) t i = (slotAt f t i).comp (slotAt g t)
  have hc : (f.comp g).map.toFun i = (f.map.toFun i).bind g.map.toFun := rfl
  rcases hi : f.map.toFun i with - | j
  · rw [slotAt_of_none (hc.trans (by rw [hi]; rfl)), slotAt_of_none hi]
    rfl
  · rw [slotAt_of_some hi]
    have hc' : (f.comp g).map.toFun i = g.map.toFun j := hc.trans (by rw [hi]; rfl)
    change _ = (Sum.map id (Sigma.map id fun _ d => d.comp (discAt f t i)) (slotAt g t j) :
      Slot (obj n Z))
    rcases hj : g.map.toFun j with - | k
    · rw [slotAt_of_none (hc'.trans hj), slotAt_of_none hj]
      rfl
    · rw [slotAt_of_some (hc'.trans hj), slotAt_of_some hj]
      refine congrArg (fun d => (Sum.inr ⟨k, d⟩ : Slot (obj n Z))) (LittleDisk.ext ?_ ?_)
      · simp [discAt, LittleDisk.comp, RectilinearFamily.comp, RectilinearFamily.compRadius,
          hi, hj]
      · simp [discAt, LittleDisk.comp, RectilinearFamily.comp, RectilinearFamily.compCentre,
          hi, hj, add_comm]

/-- A simplex of the mapping space of the one category as a singular simplex of the space of
morphisms of the other. -/
def toSing {X Y : SegalGamma} {d : SimplexCategoryᵒᵖ} (f : RectilinearFamily n X Y d.unop.len) :
    (sHom (obj n X) (obj n Y)).obj d :=
  (TopCat.toSSetObjEquiv (TopCat.of (obj n X ⟶ obj n Y)) d).symm
    ⟨homAt f, continuous_homAt f⟩

/-- The family of the singular simplex of a family of embeddings. -/
theorem familyOf_toSing {X Y : SegalGamma} {d : SimplexCategoryᵒᵖ}
    (f : RectilinearFamily n X Y d.unop.len) (t : stdSimplex ℝ (Fin (d.unop.len + 1))) :
    familyOf (toSing f) t = homAt f t :=
  DFunLike.congr_fun
    ((TopCat.toSSetObjEquiv (TopCat.of (obj n X ⟶ obj n Y)) d).apply_symm_apply
      ⟨homAt f, continuous_homAt f⟩) t

/-- The simplicial functor between the two categories of little discs: the identity on numbers of
discs, and on simplices the morphisms at the points of the simplex. -/
def functor (n : ℕ) :
    EnrichedFunctor SSet.{0} (ForgetEnrichment SSet.{0} (Canon.LittleDiscs n)) (LittleDiscs n) where
  obj X := obj n (ForgetEnrichment.to SSet.{0} X).index
  map X Y :=
    { app := fun d => ↾(toSing (X := (ForgetEnrichment.to SSet.{0} X).index)
        (Y := (ForgetEnrichment.to SSet.{0} Y).index))
      naturality := fun d d' f => by
        ext φ
        rfl }
  map_id X := by
    ext d u
    refine familyOf_ext fun t => ?_
    exact homAt_id _ t
  map_comp X Y Z := by
    ext d φ
    refine familyOf_ext fun t => ?_
    exact (homAt_comp φ.1 φ.2 t).trans (familyOf_sComp (toSing φ.1) (toSing φ.2) t).symm

end Links5.LittleDiscs
