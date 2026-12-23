/-
Labelled points in manifolds of any dimension as a system of fields.
-/
import Canon.Lemmas.QuantisationTheory.BlobPoints.GeneralPosition
import Canon.Lemmas.BlobComplex.PointModel

/-!
# Labelled points as fields in every dimension

For a set `L` and `n ≥ 0` a field on an `(n + 1)`-manifold is a finite set of points of its
interior labelled by `L`; the lower manifolds carry one field each.  These are the string diagrams
of an `(n + 1)`-category with one morphism in each dimension below the top, in which only cells of
dimension `0` are drawn.  For `n = 1` they are pictures in surfaces.

## Main definitions and results

* `QuantisationTheory.BlobPoints.pointsIn n L`: the `(n + 1)`-dimensional system of fields.
* `QuantisationTheory.BlobPoints.exists_glue_eq_some_iff`: a field splits along a cut exactly if no
  point lies on it.
* `QuantisationTheory.BlobPoints.exists_isotopic_split`: every field splits after an isotopy.
-/

open Set Filter Topology

noncomputable section

namespace QuantisationTheory.BlobPoints

open BlobComplex PointModel

variable {n : ℕ} {L : Type} {k : ℕ}

variable (n L) in
/-- Labelled points in the interior of a manifold of dimension `n + 1`; none in lower dimension. -/
abbrev Points {k : ℕ} (X : Manifold k) : Type :=
  {f : X → Option L // k ≤ n + 1 ∧ {x | f x ≠ none}.Finite ∧
    ∀ x, f x ≠ none → k = n + 1 ∧ x ∈ inner X}

/-- There is one field in each dimension below the top. -/
theorem eq_of_lt {X : Manifold k} (hk : k ≤ n) (f g : Points n L X) : f = g :=
  Subtype.ext (funext fun x => (by_contra fun h => absurd (f.2.2.2 x h).1 (by omega)).trans
    (by_contra fun h : ¬g.1 x = none => absurd (g.2.2.2 x h).1 (by omega)).symm)

/-- There are no points on the boundary. -/
theorem eq_none_of_boundary {X : Manifold (k + 1)} (f : Points n L X) (p : X.boundary) :
    f.1 p.1 = none :=
  by_contra fun h => (f.2.2.2 _ h).2 p.2

/-- The field without points. -/
def blankField (X : Manifold k) (hk : k ≤ n + 1) : Points n L X :=
  ⟨fun _ => none, hk, by simp, fun _ h => absurd rfl h⟩

/-- Transport of the points along a homeomorphism. -/
def mapField {X Y : Manifold k} (e : X ≃ₜ Y) : Points n L X ≃ Points n L Y where
  toFun f := ⟨fun y => f.1 (e.symm y), f.2.1, f.2.2.1.preimage e.symm.injective.injOn,
    fun y h => ⟨(f.2.2.2 _ h).1, (apply_mem_inner e.symm y).1 (f.2.2.2 _ h).2⟩⟩
  invFun f := ⟨fun x => f.1 (e x), f.2.1, f.2.2.1.preimage e.injective.injOn,
    fun x h => ⟨(f.2.2.2 _ h).1, (apply_mem_inner e x).1 (f.2.2.2 _ h).2⟩⟩
  left_inv f := Subtype.ext (funext fun x => congrArg f.1 (e.symm_apply_apply x))
  right_inv f := Subtype.ext (funext fun y => congrArg f.1 (e.apply_symm_apply y))

/-- The points of a disjoint union. -/
def sumField (X Y : Manifold k) : Points n L X × Points n L Y ≃ Points n L (X.sum Y) where
  toFun f := ⟨Sum.elim f.1.1 f.2.1, f.1.2.1,
    ((f.1.2.2.1.image Sum.inl).union (f.2.2.2.1.image Sum.inr)).subset (by
      rintro (x | y) h
      exacts [Or.inl ⟨x, h, rfl⟩, Or.inr ⟨y, h, rfl⟩]), by
    rintro (x | y) h
    exacts [⟨(f.1.2.2.2 x h).1, (inl_mem_inner x).2 (f.1.2.2.2 x h).2⟩,
      ⟨(f.2.2.2.2 y h).1, (inr_mem_inner y).2 (f.2.2.2.2 y h).2⟩]⟩
  invFun f := (⟨fun x => f.1 (Sum.inl x), f.2.1, f.2.2.1.preimage Sum.inl_injective.injOn,
      fun x h => ⟨(f.2.2.2 _ h).1, (inl_mem_inner x).1 (f.2.2.2 _ h).2⟩⟩,
    ⟨fun y => f.1 (Sum.inr y), f.2.1, f.2.2.1.preimage Sum.inr_injective.injOn,
      fun y h => ⟨(f.2.2.2 _ h).1, (inr_mem_inner y).1 (f.2.2.2 _ h).2⟩⟩)
  left_inv _ := rfl
  right_inv f := Subtype.ext (funext fun p => by rcases p with p | p <;> rfl)

/-- Points that a gluing identifies carry the same datum. -/
theorem apply_eq_of_proj_eq {X W : Manifold (k + 1)} (g : Gluing X W) (f : Points n L X)
    {x y : X} (h : g.proj x = g.proj y) : f.1 x = f.1 y := by
  rcases (g.proj_eq_iff x y).1 h with rfl | ⟨p, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · rfl
  all_goals rw [eq_none_of_boundary, eq_none_of_boundary]

/-- The image of the points under a gluing. -/
def gluedField {X W : Manifold (k + 1)} (g : Gluing X W) (f : Points n L X) : Points n L W :=
  ⟨fun y => f.1 (Function.surjInv g.proj_surjective y), f.2.1,
    (f.2.2.1.image g.proj).subset fun y h => ⟨_, h, Function.surjInv_eq g.proj_surjective y⟩,
    fun y h => ⟨(f.2.2.2 _ h).1,
      Function.surjInv_eq g.proj_surjective y ▸ g.proj_notMem_boundary (f.2.2.2 _ h).2⟩⟩

/-- Gluing of points, which is always defined. -/
def glueField {X W : Manifold (k + 1)} (g : Gluing X W) (f : Points n L X) :
    Option (Points n L W) :=
  some (gluedField g f)

theorem gluedField_proj {X W : Manifold (k + 1)} (g : Gluing X W) (f : Points n L X) (x : X) :
    (gluedField g f).1 (g.proj x) = f.1 x :=
  apply_eq_of_proj_eq g f (Function.surjInv_eq g.proj_surjective _)

theorem glueField_eq_some {X W : Manifold (k + 1)} {g : Gluing X W} {f : Points n L X}
    {w : Points n L W} : glueField g f = some w ↔ ∀ x, w.1 (g.proj x) = f.1 x := by
  refine ⟨fun h x => by rw [← Option.some.inj h]; exact gluedField_proj g f x,
    fun h => congrArg some (Subtype.ext (funext fun y => ?_))⟩
  obtain ⟨x, rfl⟩ := g.proj_surjective y
  exact (gluedField_proj g f x).trans (h x).symm

theorem glueAlong_eq_some : ∀ {k : ℕ} {X W : Manifold k} (h : GluingSequence X W)
    (f : Points n L X) (w : Points n L W),
    FieldOps.glueAlong mapField glueField h f = some w ↔ ∀ x, w.1 (h.proj x) = f.1 x
  | _, _, _, .homeo e, f, w => by
    constructor
    · intro h x
      obtain rfl := Option.some.inj h
      exact congrArg f.1 (e.symm_apply_apply x)
    · intro h
      refine congrArg some (Subtype.ext (funext fun y => ?_))
      obtain ⟨x, rfl⟩ := e.surjective y
      exact (congrArg f.1 (e.symm_apply_apply x)).trans (h x).symm
  | _, _, _, .glue g h, f, w => by
    show (glueField g f).bind _ = some w ↔ _
    rw [glueField, Option.bind_some, glueAlong_eq_some h]
    refine ⟨fun hw x => (hw (g.proj x)).trans (gluedField_proj g f x), fun hw y => ?_⟩
    obtain ⟨x, rfl⟩ := g.proj_surjective y
    exact (hw x).trans (gluedField_proj g f x).symm

/-- Gluing along a decomposition below the top dimension. -/
theorem glueAlong_eq_lower {X W : Manifold k} (hk : k ≤ n) (h : GluingSequence X W)
    (f : Points n L X) (w : Points n L W) :
    FieldOps.glueAlong mapField glueField h f = some w :=
  (glueAlong_eq_some h f w).2 fun x =>
    (by_contra fun hn => absurd (w.2.2.2 _ hn).1 (by omega)).trans
      (by_contra fun hn : ¬f.1 x = none => absurd (f.2.2.2 x hn).1 (by omega)).symm

/-- A field is glued from one on the cut manifold exactly if no point lies on the cut. -/
theorem exists_glueField_iff {X W : Manifold (k + 1)} (g : Gluing X W) (w : Points n L W) :
    (∃ x, glueField g x = some w) ↔ ∀ p, w.1 (g.proj (g.fst p).1) = none := by
  constructor
  · rintro ⟨x, hx⟩ p
    rw [glueField_eq_some.1 hx]
    exact eq_none_of_boundary x _
  · intro h
    have h' : ∀ p, w.1 (g.proj (g.snd p).1) = none := fun p => by
      rw [← (g.proj_eq_iff _ _).2 (Or.inr ⟨p, Or.inl ⟨rfl, rfl⟩⟩)]
      exact h p
    have hoff : ∀ x, w.1 (g.proj x) ≠ none → (∀ p, x ≠ (g.fst p).1) ∧ ∀ p, x ≠ (g.snd p).1 :=
      fun x hx => ⟨fun p e => hx (e ▸ h p), fun p e => hx (e ▸ h' p)⟩
    refine ⟨⟨fun x => w.1 (g.proj x), w.2.1, ?_, fun x hx => ⟨(w.2.2.2 _ hx).1, fun hb => ?_⟩⟩,
      glueField_eq_some.2 fun _ => rfl⟩
    · refine w.2.2.1.preimage fun x hx y _ e => ?_
      rcases (g.proj_eq_iff x y).1 e with e | ⟨p, ⟨e, -⟩ | ⟨e, -⟩⟩
      exacts [e, absurd e ((hoff x hx).1 p), absurd e ((hoff x hx).2 p)]
    · exact (w.2.2.2 _ hx).2 ((g.mem_boundary_proj_iff (hoff x hx).1 (hoff x hx).2).2 hb)

/-- Near any homeomorphism there is one along which finitely many given fields split. -/
theorem exists_dense_split {X W : Manifold (k + 1)} (g : Gluing X W) {m : ℕ}
    (w : Fin m → Points n L W) (f₀ : W ≃ₜ W) {O : Set C(W, W)}
    (hO : O ∈ 𝓝 (⟨f₀, f₀.continuous⟩ : C(W, W))) :
    ∃ e : W ≃ₜ W, IsIsotopicRelBoundary e ∧
      (⟨f₀.trans e, (f₀.trans e).continuous⟩ : C(W, W)) ∈ O ∧
      ∀ i, ∃ x, FieldOps.glueAlong mapField glueField (.glue g (.homeo (f₀.trans e))) x =
        some (w i) := by
  obtain ⟨e, he, heO, hav⟩ :=
    exists_isotopic_seam_avoid g (finite_iUnion fun i => (w i).2.2.1) f₀ hO
  refine ⟨e, he, heO, fun i => ?_⟩
  obtain ⟨x, hx⟩ := (exists_glueField_iff g ((mapField (f₀.trans e)).symm (w i))).2 fun p => by
    show (w i).1 (e (f₀ (g.proj (g.fst p).1))) = none
    by_contra h
    exact hav _ (mem_iUnion.2 ⟨i, h⟩) ((w i).2.2.2 _ h).2 p rfl
  refine ⟨x, ?_⟩
  show (glueField g x).bind _ = _
  rw [hx]
  exact congrArg some (Equiv.apply_symm_apply _ _)

/-- After an isotopy every field is glued from one on the cut manifold. -/
theorem exists_isotopic_glueField {X W : Manifold (k + 1)} (g : Gluing X W) (w : Points n L W) :
    ∃ e : W ≃ₜ W, IsIsotopicRelBoundary e ∧ ∃ x, glueField g x = some (mapField e w) := by
  obtain ⟨e, he, -, hav⟩ := exists_isotopic_seam_avoid g w.2.2.1 (Homeomorph.refl W)
    (O := univ) univ_mem
  refine ⟨e.symm, isIsotopicRelBoundary_symm he, (exists_glueField_iff g _).2 fun p => ?_⟩
  show w.1 (e (g.proj (g.fst p).1)) = none
  by_contra h
  exact hav _ h (w.2.2.2 _ h).2 p rfl

variable (n L)

/-- Labelled points in manifolds of dimension `n + 1` form an `(n + 1)`-dimensional system of
fields. -/
def pointsIn : SystemOfFields (n + 1) where
  Field := Points n L
  isEmpty_field _ hk := ⟨fun f => absurd f.2.1 (not_le.2 hk)⟩
  nonempty_unique_field X hk hX :=
    ⟨{ default := blankField X hk, uniq := fun f => Subtype.ext (funext isEmptyElim) }⟩
  map := mapField
  map_refl _ _ := rfl
  map_trans _ _ _ := rfl
  bd {k X} f := blankField X.boundary ((Nat.le_succ k).trans f.2.1)
  bd_map _ _ := rfl
  sumEquiv := sumField
  map_sumEquiv e e' x y := Subtype.ext (funext fun p => by rcases p with p | p <;> rfl)
  map_sumComm X Y x y := Subtype.ext (funext fun p => by rcases p with p | p <;> rfl)
  map_sumAssoc X Y Z x y z := Subtype.ext (funext fun p => by rcases p with p | p | p <;> rfl)
  bd_sumEquiv {k} X Y x y := eq_of_lt (by have := x.2.1; omega) _ _
  glue := glueField
  isSome_glue _ _ _ _ _ _ _ _ := rfl
  exists_split_of_isSome_glue {k} _ _ _ R h _ _ x _ :=
    ⟨blankField _ ((Nat.le_succ k).trans x.2.1), blankField R ((Nat.le_succ k).trans x.2.1),
      glueAlong_eq_lower (by have := x.2.1; omega) h _ _⟩
  glue_injective g x y _ hxy := Subtype.ext (funext fun p =>
    (gluedField_proj g x p).symm.trans ((congrArg (fun f => f.1 (g.proj p))
      (Option.some.inj hxy)).trans (gluedField_proj g y p)))
  glue_map g g' e e' he x := glueField_eq_some.2 fun p => by
    obtain ⟨q, rfl⟩ := e.surjective p
    show (gluedField g x).1 (e'.symm (g'.proj (e q))) = x.1 (e.symm (e q))
    rw [he, e'.symm_apply_apply, gluedField_proj, e.symm_apply_apply]
  glue_sumEquiv g₁ g₂ g' hl hr x z := glueField_eq_some.2 fun p => by
    rcases p with p | p
    · exact (congrArg (sumField _ _ (gluedField g₁ x, gluedField g₂ z)).1 (hl p)).trans
        (gluedField_proj g₁ x p)
    · exact (congrArg (sumField _ _ (gluedField g₁ x, gluedField g₂ z)).1 (hr p)).trans
        (gluedField_proj g₂ z p)
  bd_glue _ _ _ h' _ _ x _ _ _ _ _ := glueAlong_eq_lower (by have := x.2.1; omega) h' _ _
  bd_glue_congr g x y w _ _ := ⟨gluedField g y, rfl, rfl⟩
  glue_assoc h h' hp x w w' hw hw' := Subtype.ext (funext fun y => by
    obtain ⟨p, rfl⟩ := h.proj_surjective y
    exact ((glueAlong_eq_some h x w).1 hw p).trans ((congrArg w'.1 (DFunLike.congr_fun hp p)).trans
      ((glueAlong_eq_some h' x w').1 hw' p)).symm)
  prod Y hk _ := blankField Y.prodInterval (Nat.succ_le_iff.2 hk)
  map_prod _ _ _ _ _ := rfl
  prod_sumEquiv X Y hk x y := Subtype.ext (funext fun p => by rcases p with p | p <;> rfl)
  bd_prod_end {k} Y hk c i t _ _ R h _ _ :=
    ⟨blankField R hk.le, glueAlong_eq_lower (by omega) h _ _⟩
  bd_prod_side Y hk hk' c i _ R h _ _ :=
    ⟨blankField R hk.le, glueAlong_eq_lower (by omega) h _ _⟩
  glue_prod hk g g' _ x w _ := glueField_eq_some.2 fun p => rfl
  glue_prod_interval _ _ g _ _ := glueField_eq_some.2 fun p => by rcases p with p | p <;> rfl
  exists_extendedIsotopic_glue {k X W} g R h h' _ _ w r _ := by
    obtain ⟨e, he, x, hx⟩ := exists_isotopic_glueField g w
    exact ⟨_, x, Relation.EqvGen.rel _ _ ⟨eq_of_lt (by have := w.2.1; omega) _ _,
      Or.inl ⟨e, he, rfl⟩⟩, hx⟩
  exists_dense_splittable {k X W} g R h h' _ _ m w := fun f => by
    refine closure_subtype.2 (mem_closure_iff_nhds.2 fun O hO => ?_)
    obtain ⟨e, -, heO, hx⟩ := exists_dense_split g w f.2.homeomorph hO
    exact ⟨_, heO, ⟨⟨_, (f.2.homeomorph.trans e).isHomeomorph⟩, fun i => by
      obtain ⟨x, hx⟩ := hx i
      refine ⟨x, Eq.trans ?_ hx⟩
      congr 4; exact Homeomorph.ext fun _ => rfl, rfl⟩⟩
  exists_dense_splittable_rel {k X W} g R h h' _ _ m w r _ := fun f => by
    refine closure_subtype.2 (mem_closure_iff_nhds.2 fun O hO => ?_)
    obtain ⟨e, he, heO, hx⟩ := exists_dense_split g w f.2.1.homeomorph hO
    refine ⟨_, heO, ⟨⟨_, (f.2.1.homeomorph.trans e).isHomeomorph, fun p => ?_⟩, fun i => by
      obtain ⟨x, hx⟩ := hx i
      refine ⟨x, Eq.trans ?_ hx⟩
      congr 4; exact Homeomorph.ext fun _ => rfl, rfl⟩⟩
    show e (f.1 p.1) = p.1
    rw [f.2.2]
    exact he.apply_boundary p

variable {n L}

/-- A field of labelled points splits along a cut exactly if no point lies on it. -/
theorem exists_glue_eq_some_iff {X W : Manifold (k + 1)} (g : Gluing X W)
    (w : (pointsIn n L).Field W) :
    (∃ x, (pointsIn n L).glue g x = some w) ↔ ∀ p, w.1 (g.proj (g.fst p).1) = none :=
  exists_glueField_iff g w

/-- Every field of labelled points splits along a given cut after an isotopy. -/
theorem exists_isotopic_split {X W : Manifold (k + 1)} (g : Gluing X W)
    (w : (pointsIn n L).Field W) :
    ∃ e : W ≃ₜ W, IsIsotopicRelBoundary e ∧
      ∃ x, (pointsIn n L).glue g x = some ((pointsIn n L).map e w) :=
  exists_isotopic_glueField g w

/-- On curves these are the labelled points in curves. -/
theorem nonempty_equiv_points (X : Manifold k) :
    Nonempty ((pointsIn 0 L).Field X ≃ (points L).Field X) := by
  refine ⟨Equiv.subtypeEquivRight fun f => ?_⟩
  refine ⟨fun h => ⟨h.1, h.2.1, fun x hx => (h.2.2 x hx).2⟩, fun h => ⟨h.1, h.2.1, fun x hx => ?_⟩⟩
  refine ⟨?_, h.2.2 x hx⟩
  rcases k with _ | k
  · exact (h.2.2 x hx).elim
  · omega

end QuantisationTheory.BlobPoints

end
