import Canon.Bridge.Proofs.TensorCat.TC.Cells
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.TupleCell

/-!
# Multilinear functors of tuples of cells

A functor of tuples of cells at two or more points is multilinear, as in
`Canon.TupleCell.IsMultilinear`, exactly when it is a right exact bilinear functor of the entries at
any two of the points, as in `TensorCat.IsRightExactBilinear`.
-/

noncomputable section

open CategoryTheory Limits ZeroObject

namespace Published3.Links.Multilinear

universe w

variable {k : Type w} [Field k] {m : ℕ} {I : Type} [Preorder I] {B : Fin m → Canon.Collage k I}
  {S : Fin m → Bool} {i j : I} {h : i ≤ j}

/-- The tuple `x` with its entries at the points `s` and `t` replaced by two given cells, as a
functor of these cells. -/
def putTwo (x : Canon.TupleCell B S i j h) (s t : { s : Fin m // S s = true }) :
    (B s.1).Cell i j h × (B t.1).Cell i j h ⥤ Canon.TupleCell B S i j h :=
  Functor.pi' fun r ↦
    if e : r = s then e ▸ CategoryTheory.Prod.fst _ _
    else if e : r = t then e ▸ CategoryTheory.Prod.snd _ _
    else (Functor.const _).obj (x r)

variable (x : Canon.TupleCell B S i j h) {s t : { s : Fin m // S s = true }}

/-- The entry at `s` is the first cell. -/
def putTwoLeft : putTwo x s t ⋙ Pi.eval _ s ≅ CategoryTheory.Prod.fst _ _ :=
  eqToIso (by rw [putTwo, Functor.pi'_eval, dif_pos rfl])

/-- The entry at `t` is the second cell, if `t` is not `s`. -/
def putTwoRight (hst : t ≠ s) : putTwo x s t ⋙ Pi.eval _ t ≅ CategoryTheory.Prod.snd _ _ :=
  eqToIso (by rw [putTwo, Functor.pi'_eval, dif_neg hst, dif_pos rfl])

/-- The other entries are those of `x`. -/
def putTwoOther {r : { s : Fin m // S s = true }} (hs : r ≠ s) (ht : r ≠ t) :
    putTwo x s t ⋙ Pi.eval _ r ≅ (Functor.const _).obj (x r) :=
  eqToIso (by rw [putTwo, Functor.pi'_eval, dif_neg hs, dif_neg ht])

variable {A : Type w} [Category.{w} A] [Abelian A] [Linear k A] {F : Canon.TupleCell B S i j h ⥤ A}

/-- A functor of tuples with two or more entries is multilinear exactly when it is right exact
bilinear in every two of them. -/
theorem isMultilinear_iff (hS : ∃ s t : { s : Fin m // S s = true }, s ≠ t) :
    Canon.TupleCell.IsMultilinear F ↔
      ∀ (x : Canon.TupleCell B S i j h) (s t : { s : Fin m // S s = true }), s ≠ t →
        TensorCat.IsRightExactBilinear k (Functor.curry.obj (putTwo x s t ⋙ F)) := by
  refine ⟨fun hF x s t hst ↦ ⟨fun X ↦ ?_, fun Y ↦ ?_⟩, fun hF s ι h₁ h₂ ↦ ?_⟩
  · refine TensorCat.isRightExactLinear_iff_other.2 (hF t (Prod.sectR X _ ⋙ putTwo x s t)
      ⟨Functor.isoWhiskerLeft (Prod.sectR X _) (putTwoRight x hst.symm)⟩ fun r hr ↦ ?_)
    by_cases hs : r = s
    · subst hs
      exact ⟨X, ⟨Functor.isoWhiskerLeft (Prod.sectR X _) (putTwoLeft x)⟩⟩
    · exact ⟨x r, ⟨Functor.isoWhiskerLeft (Prod.sectR X _) (putTwoOther x hs hr)⟩⟩
  · refine TensorCat.isRightExactLinear_iff_other.2 (hF s (Prod.sectL _ Y ⋙ putTwo x s t)
      ⟨Functor.isoWhiskerLeft (Prod.sectL _ Y) (putTwoLeft x)⟩ fun r hr ↦ ?_)
    by_cases ht : r = t
    · subst ht
      exact ⟨Y, ⟨Functor.isoWhiskerLeft (Prod.sectL _ Y) (putTwoRight x hr)⟩⟩
    · exact ⟨x r, ⟨Functor.isoWhiskerLeft (Prod.sectL _ Y) (putTwoOther x hr ht)⟩⟩
  · obtain ⟨t, hst⟩ : ∃ t, t ≠ s := by
      obtain ⟨a, b, hab⟩ := hS
      by_cases ha : a = s
      · exact ⟨b, fun hb ↦ hab (ha.trans hb.symm)⟩
      · exact ⟨a, ha⟩
    let x : Canon.TupleCell B S i j h := ι.obj 0
    have e (r : { s : Fin m // S s = true }) :
        Nonempty ((Prod.sectL _ (x t) ⋙ putTwo x s t) ⋙ Pi.eval _ r ≅ ι ⋙ Pi.eval _ r) := by
      by_cases hs : r = s
      · subst hs
        exact ⟨Functor.isoWhiskerLeft (Prod.sectL _ (x t)) (putTwoLeft x) ≪≫ h₁.some.symm⟩
      · obtain ⟨c, ⟨a⟩⟩ := h₂ r hs
        refine ⟨?_ ≪≫ (Functor.const _).mapIso (a.app 0) ≪≫ a.symm⟩
        by_cases ht : r = t
        · subst ht
          exact Functor.isoWhiskerLeft (Prod.sectL _ (x r)) (putTwoRight x hs)
        · exact Functor.isoWhiskerLeft (Prod.sectL _ (x t)) (putTwoOther x hs ht)
    have hx : Canon.IsRightExactLinear k ((Prod.sectL _ (x t) ⋙ putTwo x s t) ⋙ F) :=
      TensorCat.isRightExactLinear_iff_other.1 ((hF x s t hst.symm).2 (x t))
    exact hx.of_iso (Functor.isoWhiskerRight (NatIso.ofComponents
      (fun X ↦ Pi.isoMk fun r ↦ (e r).some.app X)
      fun f ↦ funext fun r ↦ (e r).some.hom.naturality f) F)

end Published3.Links.Multilinear

end
