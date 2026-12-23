import Canon.Other.Proofs.Lemmas.LinkHomology.Spectrum.Facet
import Canon.Other.Proofs.Lemmas.LinkHomology.Spectrum.FunctorIso
import Canon.Other.Proofs.Lemmas.LinkHomology.Spectrum.RefinementIndependence
import Canon.Other.Proofs.Lemmas.LinkHomology.Spectrum.Subfunctor

/-!
# Cube functors supported on the upper facet

If the functor on the `(n + 1)`-cube is empty where the first coordinate is `0`, its realisations
are the suspensions of those of its restriction to the facet where that coordinate is `1`: it is
the quotient of the prism on that restriction, whose realisation is contractible, by the lower
copy of the restriction.
-/

noncomputable section

namespace Canon.LinkHomology

open scoped unitInterval
open Set

namespace BurnsideCubeFunctor

/-- Along a morphism that is not an identity the labels of the extended functor are the span
elements. -/
def DiagramHom.stepEquiv {n : ℕ} {F : BurnsideCubeFunctor n} {u w : CubeVertex n} (h : w < u) :
    DiagramHom F u w ≃ F.hom u w h where
  toFun
    | .id h' _ => absurd h' h.ne
    | .step _ a => a
  invFun a := .step h a
  left_inv p := by
    cases p with
    | id h' _ => exact absurd h' h.ne
    | step _ a => rfl
  right_inv _ := rfl

variable {n : ℕ} (F : BurnsideCubeFunctor (n + 1))

/-- The lower copy in the prism on the upper facet. -/
def lowerCopy (w : CubeVertex (n + 1)) : Set ((F.facet true).prism.obj w) := {_x | w 0 = false}

/-- Spans of the prism do not lead out of the lower copy. -/
theorem isStable_lowerCopy : (F.facet true).prism.IsStable F.lowerCopy :=
  fun {_ v h} _ hu => le_bot_iff.1 ((h.le 0).trans_eq hu : v 0 ≤ false)

/-- The order of two copies in one facet is that of the vertices. -/
theorem lt_of_cons_lt_cons {b : Bool} {u v : CubeVertex n}
    (h : (Fin.cons b v : CubeVertex (n + 1)) < Fin.cons b u) : v < u :=
  lt_of_le_of_ne (Fin.cons_le_cons.1 h.le).2 fun e => h.ne (congrArg _ e)

/-- The lower copy is the upper facet. -/
def lowerCopyIso : Iso ((sub F.isStable_lowerCopy).facet false) (F.facet true) where
  obj _ := Equiv.subtypeUnivEquiv fun _ => rfl
  hom h := (Equiv.subtypeUnivEquiv fun _ => rfl).trans (DiagramHom.stepEquiv h)
  src_hom h a := by
    obtain ⟨a, ha⟩ := a
    cases a with
    | id h' x => exact absurd h' h.ne
    | step _ a => rfl
  tgt_hom h a := by
    obtain ⟨a, ha⟩ := a
    cases a with
    | id h' x => exact absurd h' h.ne
    | step _ a => rfl
  comp_hom huv hvw a b hab := by
    obtain ⟨a, ha⟩ := a
    obtain ⟨b, hb⟩ := b
    cases a with
    | id h' x => exact absurd h' huv.ne
    | step _ a =>
      cases b with
      | id h' x => exact absurd h' hvw.ne
      | step _ b => rfl

variable {F} (hF : ∀ v, IsEmpty (F.obj (Fin.cons false v)))

/-- The upper copy has nothing at the lower vertices. -/
theorem isEmpty_lower : ∀ {v : CubeVertex n},
    IsEmpty ((quot F.isStable_lowerCopy).obj (Fin.cons false v)) :=
  ⟨fun x => x.2 rfl⟩

/-- The bijection of generators from the upper copy to the functor. -/
def upperCopyObj : ∀ w, (quot F.isStable_lowerCopy).obj w ≃ F.obj w :=
  Fin.consCases (α := fun _ => Bool)
      (motive := fun w => (quot F.isStable_lowerCopy).obj w ≃ F.obj w) fun b v =>
    match b with
    | true => Equiv.subtypeUnivEquiv fun _ h => Bool.noConfusion (h : true = false)
    | false => @Equiv.equivOfIsEmpty _ _ isEmpty_lower (hF v)

include hF in
/-- The bijection of span elements from the upper copy to the functor. -/
def upperCopyHom : ∀ (u v : CubeVertex (n + 1)) (h : v < u),
    (quot F.isStable_lowerCopy).hom u v h ≃ F.hom u v h :=
  Fin.consCases (α := fun _ => Bool) (motive := fun u => ∀ v (h : v < u),
      (quot F.isStable_lowerCopy).hom u v h ≃ F.hom u v h) fun b u =>
    Fin.consCases (α := fun _ => Bool) (motive := fun v => ∀ h : v < Fin.cons b u,
      (quot F.isStable_lowerCopy).hom (Fin.cons b u) v h ≃ F.hom (Fin.cons b u) v h) fun b' v =>
      match b', b with
      | false, _ => fun _ =>
        have : IsEmpty (F.obj (Fin.cons false v)) := hF v
        @Equiv.equivOfIsEmpty _ _
          ⟨fun a => isEmpty_lower.false ((quot F.isStable_lowerCopy).tgt a)⟩
          ⟨fun a => this.false (F.tgt a)⟩
      | true, true => fun h => (Equiv.subtypeUnivEquiv fun _ h' => Bool.noConfusion
          (h' : true = false)).trans (DiagramHom.stepEquiv (lt_of_cons_lt_cons h))
      | true, false => fun h => absurd (h.le 0) (Bool.false_lt_true.not_ge)

/-- The upper copy is the functor. -/
def upperCopyIso : Iso (quot F.isStable_lowerCopy) F where
  obj := upperCopyObj hF
  hom h := upperCopyHom hF _ _ h
  src_hom {u v} h a := by
    obtain ⟨b, u, rfl⟩ : ∃ b x, Fin.cons b x = u := ⟨u 0, Fin.tail u, Fin.cons_self_tail u⟩
    obtain ⟨b', v, rfl⟩ : ∃ b x, Fin.cons b x = v := ⟨v 0, Fin.tail v, Fin.cons_self_tail v⟩
    cases b'
    · exact (isEmpty_lower.false ((quot F.isStable_lowerCopy).tgt a)).elim
    cases b
    · exact absurd (h.le 0) (Bool.false_lt_true.not_ge)
    obtain ⟨a, ha⟩ := a
    cases a with
    | id h' x => exact absurd h' (lt_of_cons_lt_cons h).ne
    | step _ a => rfl
  tgt_hom {u v} h a := by
    obtain ⟨b, u, rfl⟩ : ∃ b x, Fin.cons b x = u := ⟨u 0, Fin.tail u, Fin.cons_self_tail u⟩
    obtain ⟨b', v, rfl⟩ : ∃ b x, Fin.cons b x = v := ⟨v 0, Fin.tail v, Fin.cons_self_tail v⟩
    cases b'
    · exact (isEmpty_lower.false ((quot F.isStable_lowerCopy).tgt a)).elim
    cases b
    · exact absurd (h.le 0) (Bool.false_lt_true.not_ge)
    obtain ⟨a, ha⟩ := a
    cases a with
    | id h' x => exact absurd h' (lt_of_cons_lt_cons h).ne
    | step _ a => rfl
  comp_hom {u v w} huv hvw a b hab := by
    obtain ⟨cu, u, rfl⟩ : ∃ b x, Fin.cons b x = u := ⟨u 0, Fin.tail u, Fin.cons_self_tail u⟩
    obtain ⟨cv, v, rfl⟩ : ∃ b x, Fin.cons b x = v := ⟨v 0, Fin.tail v, Fin.cons_self_tail v⟩
    obtain ⟨cw, w, rfl⟩ : ∃ b x, Fin.cons b x = w := ⟨w 0, Fin.tail w, Fin.cons_self_tail w⟩
    cases cw
    · exact (isEmpty_lower.false ((quot F.isStable_lowerCopy).tgt b)).elim
    cases cv
    · exact absurd (hvw.le 0) (Bool.false_lt_true.not_ge)
    cases cu
    · exact absurd (huv.le 0) (Bool.false_lt_true.not_ge)
    obtain ⟨a, ha⟩ := a
    obtain ⟨b, hb⟩ := b
    cases a with
    | id h' x => exact absurd h' (lt_of_cons_lt_cons huv).ne
    | step _ a =>
      cases b with
      | id h' x => exact absurd h' (lt_of_cons_lt_cons hvw).ne
      | step _ b => rfl

end BurnsideCubeFunctor

namespace SpatialRefinement

open BurnsideCubeFunctor

variable {n k : ℕ} {F : BurnsideCubeFunctor (n + 1)}

/-- A functor with nothing where the first coordinate is `0` has the suspended realisation of
its other facet. -/
theorem areBasedHomotopyEquivalent_facet_true (hk : n + 1 < k) (r : SpatialRefinement F k)
    (hF : ∀ v, IsEmpty (F.obj (Fin.cons false v))) :
    AreBasedHomotopyEquivalent (Realization.basePoint r)
      (IteratedSuspension.base 1 (r.facet true).Realization
        (Realization.basePoint (r.facet true))) := by
  let p := (r.facet true).prism
  obtain ⟨e, he⟩ := exists_realization_homeomorph (upperCopyIso hF)
    (p.quot F.isStable_lowerCopy)
  obtain ⟨e', he'⟩ := exists_realization_homeomorph (lowerCopyIso F)
    ((p.sub F.isStable_lowerCopy).facet false)
  refine ((areBasedHomotopyEquivalent_hocolim hk r _).trans
    (AreBasedHomotopyEquivalent.of_homeomorph e he).symm).trans
    (((p.isCofibreSequence F.isStable_lowerCopy).areBasedHomotopyEquivalent_boundary
      (r.facet true).isBasedContractible_prism_realization).trans
    (AreBasedHomotopyEquivalent.suspension 1 ?_))
  refine ((areBasedHomotopyEquivalent_facet_false _ fun v => ⟨fun x => ?_⟩).trans
    (AreBasedHomotopyEquivalent.of_homeomorph e' he')).trans
    (areBasedHomotopyEquivalent_hocolim (by omega) _ _)
  exact Bool.noConfusion (x.2 : true = false)

end SpatialRefinement

end Canon.LinkHomology

end
