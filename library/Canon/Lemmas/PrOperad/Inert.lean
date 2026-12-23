/-
Morphisms of families of locally presentable linear categories and the projections of a family
to its members.
-/
import Canon.Lemmas.PrOperad.Morphisms

/-!
# Projections of a family to its members

* `PrOp.Fam.Hom.additive_linear_preservesColimits_single_comp`: a coordinate of the functor of
  a morphism of families is additive, linear and cocontinuous in each variable that is sent to
  it.
* `PrOp.Fam.Hom.existsUnique_proj_comp_eq`: the morphisms from a family `X` to a one-member
  family whose index map sends `i` to the index of the target and the other indices to the
  base point are the composites of the projection of `X` to its `i`-th member with the
  morphisms from the `i`-th member.
* `PrOp.Fam.Hom.ext_proj`: a morphism of families is determined by its composites with the
  projections of its target.
-/

universe w

open CategoryTheory CategoryTheory.Limits

namespace PrTensor

variable {k : Type w} [CommRing k]

namespace PrOp.Fam

/-- The `j`-th coordinate of the functor of a morphism of families is additive, linear and
cocontinuous in each variable whose index is sent to `j`. -/
theorem Hom.additive_linear_preservesColimits_single_comp {X Y : PrOp.Fam.{w} k} (f : X ⟶ Y)
    {i : Fin X.1} {j : Fin Y.1} (hi : Hom.index f i = some j) (x : X.total) :
    (PrTensor.single x i ⋙ Hom.functor f ⋙ Pi.eval (fun j => Y.cat j) j).Additive ∧
      (PrTensor.single x i ⋙ Hom.functor f ⋙ Pi.eval (fun j => Y.cat j) j).Linear k ∧
        PreservesColimitsOfSize.{w, w}
          (PrTensor.single x i ⋙ Hom.functor f ⋙ Pi.eval (fun j => Y.cat j) j) := by
  obtain ⟨G, hG, hGeq⟩ := f.2.2 j
  have h : Hom.functor f ⋙ Pi.eval (fun j => Y.cat j) j =
      Pi.comap (fun i => X.cat i) Subtype.val ⋙ G := hGeq
  rw [h]
  have key := hG ⟨i, hi⟩ (fun i' => x i'.1)
  rw [← single_comp_comap x (ι := fun i' : {i : Fin X.1 // f.1.1 (some i) = some j} => i'.1)
    Subtype.val_injective ⟨i, hi⟩] at key
  exact key

/-- The functor of all the variables of a morphism to a one-member family whose index map
sends only `i` to the index of the target is the projection to the `i`-th variable followed by
the functor obtained by fixing the other variables. -/
theorem Hom.eval_comp_single_comp_multi {X : PrOp.Fam.{w} k} {D : Pr.{w, w, w+1} k}
    (g : X ⟶ single D) (i : Fin X.1) (hg : ∀ j, Hom.index g j = some 0 → j = i) (x : X.total) :
    Pi.eval (fun j => X.cat j) i ⋙ PrTensor.single x i ⋙ Hom.multi g = Hom.multi g := by
  obtain ⟨G, -, hGeq⟩ := g.2.2 0
  have h : Hom.multi g = Pi.comap (fun i => X.cat i) Subtype.val ⋙ G := hGeq
  rw [h, ← Functor.assoc, ← Functor.assoc]
  congr 1
  refine Functor.pi_ext _ _ fun i' => ?_
  obtain ⟨i', hi'⟩ := i'
  obtain rfl : i' = i := hg i' hi'
  change Pi.eval (fun j => X.cat j) i' ⋙ PrTensor.single x i' ⋙ Pi.eval (fun j => X.cat j) i' =
    Pi.eval (fun j => X.cat j) i'
  rw [single_comp_eval_self]
  rfl

/-- Every morphism `g` from a family `X` to a one-member family whose index map sends `i` to
the index of the target and the other indices to the base point is the composite of the
projection of `X` to its `i`-th member and exactly one morphism from the `i`-th member that
sends the index to the index. -/
theorem Hom.existsUnique_proj_comp_eq (X : PrOp.Fam.{w} k) (i : Fin X.1) {D : Pr.{w, w, w+1} k}
    (g : X ⟶ single D) (hg : ∀ j, Hom.index g j = if j = i then some 0 else none) :
    ∃! h : single (X.2 i) ⟶ single D, Hom.index h 0 = some 0 ∧ Hom.proj X i ≫ h = g := by
  have hne : ∀ j, Nonempty (X.cat j) := fun j => nonempty_carrier (X.2 j)
  let x₀ : X.total := fun j => (hne j).some
  have hi : Hom.index g i = some 0 := by rw [hg i, if_pos rfl]
  have hg' : ∀ j, Hom.index g j = some 0 → j = i := fun j hj => by
    by_contra h
    rw [hg j, if_neg h] at hj
    cases hj
  have hF := Hom.additive_linear_preservesColimits_single_comp g hi x₀
  refine ⟨Hom.ofFunctor (PrTensor.single x₀ i ⋙ Hom.multi g) hF, ⟨rfl, ?_⟩, ?_⟩
  · refine Hom.ext' (funext fun j => ?_) (Functor.pi_ext _ _ fun j' => ?_)
    · rw [Hom.index_comp, hg j, Hom.index_proj]
      by_cases h : j = i
      · rw [if_pos h]
        rfl
      · rw [if_neg h]
        rfl
    · obtain rfl : j' = 0 := Subsingleton.elim _ _
      exact Hom.eval_comp_single_comp_multi g i hg' x₀
  · rintro h' ⟨hh', rfl⟩
    refine (Hom.ofFunctor_toFunctor h' hh').symm.trans ?_
    congr 1
    change Hom.toFunctor h' = PrTensor.single x₀ i ⋙
      Pi.eval (fun j => X.cat j) i ⋙ Hom.toFunctor h'
    rw [← Functor.assoc, single_comp_eval_self]
    rfl

/-- A morphism of families is determined by its composites with the projections of its target
to its members. -/
theorem Hom.ext_proj {X Y : PrOp.Fam.{w} k} {f g : X ⟶ Y}
    (h : ∀ j, f ≫ Hom.proj Y j = g ≫ Hom.proj Y j) : f = g := by
  refine Hom.ext' (funext fun i => ?_) (Functor.pi_ext _ _ fun j => ?_)
  · have key : ∀ j, (Hom.index f i).bind (Hom.index (Hom.proj Y j)) =
        (Hom.index g i).bind (Hom.index (Hom.proj Y j)) := fun j => by
      rw [← Hom.index_comp, ← Hom.index_comp, h j]
    cases hf : Hom.index f i with
    | none =>
      cases hgi : Hom.index g i with
      | none => rfl
      | some j =>
        have := key j
        rw [hf, hgi] at this
        change none = Hom.index (Hom.proj Y j) j at this
        rw [Hom.index_proj_self] at this
        cases this
    | some j =>
      have := key j
      rw [hf] at this
      change Hom.index (Hom.proj Y j) j = _ at this
      rw [Hom.index_proj_self] at this
      cases hgi : Hom.index g i with
      | none =>
        rw [hgi] at this
        cases this
      | some j' =>
        rw [hgi] at this
        change some 0 = Hom.index (Hom.proj Y j) j' at this
        rw [Hom.index_proj] at this
        by_cases hj : j' = j
        · rw [hj]
        · rw [if_neg hj] at this
          cases this
  · exact congrArg (fun e : X ⟶ single (Y.2 j) => Hom.multi e) (h j)

end PrOp.Fam

end PrTensor
