/-
Morphisms of families of locally presentable linear categories given by their components.
-/
import Canon.Lemmas.PrOperad.CellMap.Equivalence
import Canon.Lemmas.PrOperad.Inert

/-!
# Tuples of morphisms of families

Morphisms from a family `X` to the members of a family `Y` that depend on different variables are
the components of one morphism from `X` to `Y`, and isomorphisms of morphisms to `Y` are families
of isomorphisms of their components.

* `PrTensor.PrOp.Fam.Hom.tuple f`: the morphism with the components `f j`, with
  `Hom.tuple_comp_proj`.
* `PrTensor.PrOp.Fam.cellOfProj c`: the isomorphism with the components `c j`.
-/

universe w

open CategoryTheory CategoryTheory.Limits

noncomputable section

namespace PrTensor.PrOp.Fam

variable {k : Type w} [CommRing k] {X Y : PrOp.Fam.{w} k}

/-- The member of the target that depends on a variable. -/
def tupleIndex (f : ∀ j, X ⟶ single (Y.2 j)) (i : Fin X.1) : Option (Fin Y.1) :=
  open Classical in if h : ∃ j, Hom.index (f j) i = some 0 then some h.choose else none

theorem tupleIndex_eq_some_iff {f : ∀ j, X ⟶ single (Y.2 j)}
    (hf : ∀ i j j', Hom.index (f j) i = some 0 → Hom.index (f j') i = some 0 → j = j')
    {i : Fin X.1} {j : Fin Y.1} : tupleIndex f i = some j ↔ Hom.index (f j) i = some 0 := by
  unfold tupleIndex
  split_ifs with h
  · exact ⟨fun e => Option.some.inj e ▸ h.choose_spec,
      fun e => congrArg some (hf i _ _ h.choose_spec e)⟩
  · exact ⟨fun e => e.elim, fun e => absurd ⟨j, e⟩ h⟩

/-- The morphism of families with given components that depend on different variables. -/
def Hom.tuple (f : ∀ j, X ⟶ single (Y.2 j))
    (hf : ∀ i j j', Hom.index (f j) i = some 0 → Hom.index (f j') i = some 0 → j = j') :
    X ⟶ Y :=
  ⟨(fun o => o.bind (tupleIndex f), Functor.pi' fun j => Hom.multi (f j)), rfl, fun j => by
    have key : ∀ p q : Fin X.1 → Prop, p = q → (∃ G : (∀ i : {i : Fin X.1 // p i}, X.cat i.1) ⥤
        Y.cat j, IsCocontinuousMultilinear k G ∧ Hom.multi (f j) =
          Pi.comap (fun i => X.cat i) Subtype.val ⋙ G) →
        ∃ G : (∀ i : {i : Fin X.1 // q i}, X.cat i.1) ⥤ Y.cat j,
          IsCocontinuousMultilinear k G ∧ Hom.multi (f j) =
            Pi.comap (fun i => X.cat i) Subtype.val ⋙ G := by
      rintro _ _ rfl h
      exact h
    exact key _ _ (funext fun i => propext (tupleIndex_eq_some_iff hf).symm) ((f j).2.2 0)⟩

theorem Hom.index_tuple {f : ∀ j, X ⟶ single (Y.2 j)} (hf) (i : Fin X.1) :
    Hom.index (Hom.tuple f hf) i = tupleIndex f i :=
  rfl

theorem Hom.tuple_comp_proj {f : ∀ j, X ⟶ single (Y.2 j)}
    (hf : ∀ i j j', Hom.index (f j) i = some 0 → Hom.index (f j') i = some 0 → j = j')
    (j : Fin Y.1) : Hom.tuple f hf ≫ Hom.proj Y j = f j := by
  refine Hom.ext' (funext fun i => ?_) (Functor.pi_ext _ _ fun j' => ?_)
  · rw [Hom.index_comp, Hom.index_tuple]
    by_cases hj : tupleIndex f i = some j
    · rw [hj, (tupleIndex_eq_some_iff hf).1 hj]
      exact Hom.index_proj_self Y j
    · have h0 : Hom.index (f j) i = none := by
        cases h : Hom.index (f j) i with
        | none => rfl
        | some l =>
          obtain rfl : l = 0 := Subsingleton.elim _ _
          exact absurd ((tupleIndex_eq_some_iff hf).2 h) hj
      rw [h0]
      cases hi : tupleIndex f i with
      | none => rfl
      | some l => exact Hom.index_proj_of_ne Y fun h => hj (hi.trans (congrArg some h))
  · obtain rfl : j' = 0 := Subsingleton.elim _ _
    rfl

theorem Hom.index_eq_some_iff (f : X ⟶ Y) (i : Fin X.1) (j : Fin Y.1) :
    Hom.index f i = some j ↔ Hom.index (f ≫ Hom.proj Y j) i = some 0 := by
  rw [Hom.index_comp]
  cases hi : Hom.index f i with
  | none => exact ⟨fun h => (Option.some_ne_none _ h.symm).elim,
      fun h => (Option.some_ne_none _ h.symm).elim⟩
  | some l =>
    rcases eq_or_ne l j with rfl | hl
    · exact ⟨fun _ => Hom.index_proj_self Y l, fun _ => rfl⟩
    · refine ⟨fun h => absurd (Option.some.inj h) hl, fun h => ?_⟩
      exact (Option.some_ne_none _ (h.symm.trans (Hom.index_proj_of_ne Y hl))).elim

/-- Morphisms with isomorphic components have the same index map. -/
theorem index_eq_of_proj {f g : X ⟶ Y} (c : ∀ j, f ≫ Hom.proj Y j ⟶ g ≫ Hom.proj Y j) :
    f.1.1 = g.1.1 := by
  funext o
  cases o with
  | none => exact f.2.1.trans g.2.1.symm
  | some i =>
    refine Option.ext fun j => (Hom.index_eq_some_iff f i j).trans
      (Iff.trans ?_ (Hom.index_eq_some_iff g i j).symm)
    exact Eq.congr_left (congrFun (c j).2 (some i))

/-- The isomorphism of morphisms of families with given components. -/
def cellOfProj {f g : X ⟶ Y} (c : ∀ j, f ≫ Hom.proj Y j ⟶ g ≫ Hom.proj Y j) : f ⟶ g :=
  Hom.homMk (index_eq_of_proj c) (NatIso.pi' fun j =>
    Functor.isoWhiskerRight (c j).1 (Pi.eval (fun _ : Fin 1 => Y.cat j) 0))

/-- The isomorphism of the component of a tuple with the given morphism. -/
def tupleProj {f : ∀ j, X ⟶ single (Y.2 j)} (hf) (j : Fin Y.1) :
    Hom.tuple f hf ≫ Hom.proj Y j ⟶ f j :=
  Hom.homMk (congrArg (fun g : X ⟶ single (Y.2 j) => g.1.1) (Hom.tuple_comp_proj hf j))
    (NatIso.pi' (Fin.cases (Iso.refl (Hom.multi (f j))) fun i => i.elim0))

/-- The isomorphism of composites with tuples that has given components. -/
def tupleCell {W W' : PrOp.Fam.{w} k} {L : X ⟶ W} {M : X ⟶ W'} {f : ∀ j, W ⟶ single (Y.2 j)}
    {g : ∀ j, W' ⟶ single (Y.2 j)} (hf) (hg) (c : ∀ j, L ≫ f j ⟶ M ≫ g j) :
    L ≫ Hom.tuple f hf ⟶ M ≫ Hom.tuple g hg :=
  Hom.homMk (index_eq_of_proj fun j =>
    eqToHom (congrArg (L ≫ ·) (Hom.tuple_comp_proj hf j)) ≫ c j ≫
      eqToHom (congrArg (M ≫ ·) (Hom.tuple_comp_proj hg j)).symm)
    (NatIso.pi' fun j => Functor.isoWhiskerRight (c j).1 (Pi.eval (fun _ : Fin 1 => Y.cat j) 0))

end PrTensor.PrOp.Fam

end
