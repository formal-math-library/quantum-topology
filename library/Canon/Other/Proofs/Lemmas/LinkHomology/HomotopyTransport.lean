import Canon.Other.Proofs.Lemmas.LinkHomology.ComplexDecomposition
import Mathlib.Algebra.Homology.Homotopy
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# Transport of homotopy equivalences between decomposed complexes

Let `J` be a fully faithful and `K` any additive functor out of one category. If complexes are
decomposed into states from the image of `J` and others into the same states pushed along `K`,
with matched entries of the differentials, then a homotopy equivalence of the first gives one of
the second.
-/

noncomputable section

open CategoryTheory

namespace Canon.Lemmas.LinkHomology

universe v₁ v₂ v₃ w₁ w₂ w₃

variable {R : Type w₁} [Category.{v₁} R] [Preadditive R] {C : Type w₂} [Category.{v₂} C]
  [Preadditive C] {D : Type w₃} [Category.{v₃} D] [Preadditive D] (J : R ⥤ C) [J.Additive]
  [J.Full] [J.Faithful] (K : R ⥤ D) [K.Additive]

/-- Two decompositions by the same states of `R`, pushed along `J` and along `K`, with entries
that correspond. -/
structure MatchedDecomposition {S : Type} [Fintype S] (height : S → ℤ) (obj : S → R)
    (X : CochainComplex C ℤ) (X' : CochainComplex D ℤ) where
  /-- The decomposition in the image of `J`. -/
  source : StateDecomposition X height fun s ↦ J.obj (obj s)
  /-- The decomposition in the image of `K`. -/
  target : StateDecomposition X' height fun s ↦ K.obj (obj s)
  entry_eq : ∀ (s t : S) (l : ℤ) (h : height s = l) (h' : height t = l + 1),
    target.entry s t l h h' = K.map (J.preimage (source.entry s t l h h'))

namespace MatchedDecomposition

variable {J K} {S T U : Type} [Fintype S] [Fintype T] [Fintype U] {hS : S → ℤ} {hT : T → ℤ}
  {hU : U → ℤ} {oS : S → R} {oT : T → R} {oU : U → R} {X Y Z : CochainComplex C ℤ}
  {X' Y' Z' : CochainComplex D ℤ} (P : MatchedDecomposition J K hS oS X X')
  (Q : MatchedDecomposition J K hT oT Y Y') (W : MatchedDecomposition J K hU oU Z Z')

omit [K.Additive] [J.Additive] in
/-- The map between terms on the `K` side with the matrix of one on the `J` side. -/
def push {a b : ℤ} (f : X.X a ⟶ Y.X b) : X'.X a ⟶ Y'.X b :=
  ∑ s : {s : S // hS s = a}, ∑ t : {t : T // hT t = b},
    P.target.proj s.1 a s.2 ≫
      K.map (J.preimage (P.source.incl s.1 a s.2 ≫ f ≫ Q.source.proj t.1 b t.2)) ≫
        Q.target.incl t.1 b t.2

omit [K.Additive] [J.Additive] in
/-- The matrix of a pushed map. -/
theorem incl_push_proj {a b : ℤ} (f : X.X a ⟶ Y.X b) (s : S) (t : T) (hs : hS s = a)
    (ht : hT t = b) :
    P.target.incl s a hs ≫ P.push Q f ≫ Q.target.proj t b ht =
      K.map (J.preimage (P.source.incl s a hs ≫ f ≫ Q.source.proj t b ht)) := by
  simp only [push, Preadditive.comp_sum, Preadditive.sum_comp, Category.assoc]
  rw [Finset.sum_eq_single ⟨s, hs⟩, Finset.sum_eq_single ⟨t, ht⟩]
  · rw [Q.target.incl_proj_self, Category.comp_id, ← Category.assoc, P.target.incl_proj_self,
      Category.id_comp]
  · intro t' _ h'
    rw [Q.target.incl_proj_ne t'.1 t b t'.2 ht fun e ↦ h' (Subtype.ext e), Limits.comp_zero,
      Limits.comp_zero, Limits.comp_zero]
  · simp
  · intro s' _ h'
    refine Finset.sum_eq_zero fun t' _ ↦ ?_
    rw [← Category.assoc (P.target.incl s a hs),
      P.target.incl_proj_ne s s'.1 a hs s'.2 fun e ↦ h' (Subtype.ext e.symm), Limits.zero_comp]
  · simp

omit [K.Additive] [J.Additive] in
/-- A map on the `K` side is a pushed map if their matrices agree. -/
theorem eq_push {a b : ℤ} (f : X.X a ⟶ Y.X b) (g : X'.X a ⟶ Y'.X b)
    (h : ∀ (s : S) (t : T) (hs : hS s = a) (ht : hT t = b),
      P.target.incl s a hs ≫ g ≫ Q.target.proj t b ht =
        K.map (J.preimage (P.source.incl s a hs ≫ f ≫ Q.source.proj t b ht))) :
    g = P.push Q f :=
  P.target.hom_ext' fun s hs ↦ Q.target.hom_ext fun t ht ↦ by
    rw [Category.assoc, Category.assoc, h s t hs ht, P.incl_push_proj]

/-- Pushing respects sums. -/
theorem push_add {a b : ℤ} (f g : X.X a ⟶ Y.X b) :
    P.push Q (f + g) = P.push Q f + P.push Q g := by
  refine (P.eq_push Q _ _ fun s t hs ht ↦ ?_).symm
  rw [Preadditive.add_comp, Preadditive.comp_add, P.incl_push_proj, P.incl_push_proj,
    ← Functor.map_add]
  congr 1
  apply J.map_injective
  simp [Preadditive.comp_add, Preadditive.add_comp]

/-- Pushing respects zero. -/
theorem push_zero {a b : ℤ} : P.push Q (0 : X.X a ⟶ Y.X b) = 0 := by
  have h := P.push_add Q (0 : X.X a ⟶ Y.X b) 0
  rwa [add_zero, left_eq_add] at h

omit [K.Additive] in
/-- A composite through a decomposed term is a sum over its states. -/
theorem comp_eq_sum {A B : C} {l : ℤ} (f : A ⟶ Y.X l) (g : Y.X l ⟶ B) :
    f ≫ g = ∑ t : {t : T // hT t = l},
      (f ≫ Q.source.proj t.1 l t.2) ≫ (Q.source.incl t.1 l t.2 ≫ g) := by
  conv_lhs => rw [← Category.id_comp g, ← Q.source.total l]
  simp [Preadditive.sum_comp, Preadditive.comp_sum]

/-- Pushing respects composites. -/
theorem push_comp {a b c : ℤ} (f : X.X a ⟶ Y.X b) (g : Y.X b ⟶ Z.X c) :
    P.push W (f ≫ g) = P.push Q f ≫ Q.push W g := by
  refine (P.eq_push W _ _ fun s u hs hu ↦ ?_).symm
  calc P.target.incl s a hs ≫ (P.push Q f ≫ Q.push W g) ≫ W.target.proj u c hu
      = (P.target.incl s a hs ≫ P.push Q f) ≫ 𝟙 (Y'.X b) ≫
          (Q.push W g ≫ W.target.proj u c hu) := by simp
    _ = ∑ t : {t : T // hT t = b}, (P.target.incl s a hs ≫ P.push Q f ≫ Q.target.proj t.1 b t.2) ≫
          (Q.target.incl t.1 b t.2 ≫ Q.push W g ≫ W.target.proj u c hu) := by
      rw [← Q.target.total b]
      simp [Preadditive.sum_comp, Preadditive.comp_sum]
    _ = _ := by
      simp only [P.incl_push_proj, Q.incl_push_proj, ← Functor.map_comp, ← Functor.map_sum]
      congr 1
      apply J.map_injective
      rw [Functor.map_sum]
      simp only [Functor.map_comp, Functor.map_preimage]
      conv_rhs => rw [Category.assoc f g, Q.comp_eq_sum f (g ≫ W.source.proj u c hu)]
      simp [Preadditive.comp_sum]

/-- Pushing respects identities. -/
theorem push_id (a : ℤ) : P.push P (𝟙 (X.X a)) = 𝟙 (X'.X a) := by
  refine (P.eq_push P _ _ fun s t hs ht ↦ ?_).symm
  rw [Category.id_comp, Category.id_comp]
  by_cases hst : s = t
  · subst hst
    rw [P.target.incl_proj_self, P.source.incl_proj_self]
    rw [show J.preimage (𝟙 (J.obj (oS s))) = 𝟙 (oS s) from J.map_injective (by simp),
      K.map_id]
  · rw [P.target.incl_proj_ne s t a hs ht hst, P.source.incl_proj_ne s t a hs ht hst,
      show J.preimage (0 : J.obj (oS s) ⟶ J.obj (oS t)) = 0 from J.map_injective (by simp),
      K.map_zero]

/-- Pushing carries the differential to the differential. -/
theorem push_d (a b : ℤ) : P.push P (X.d a b) = X'.d a b := by
  by_cases hab : a + 1 = b
  · subst hab
    exact (P.eq_push P _ _ fun s t hs ht ↦ P.entry_eq s t a hs ht).symm
  · rw [X.shape a b hab, X'.shape a b hab, P.push_zero]

/-- The pushed map of complexes. -/
def pushHom (φ : X ⟶ Y) : X' ⟶ Y' where
  f l := P.push Q (φ.f l)
  comm' a b _ := by
    rw [← P.push_d, ← Q.push_d, ← push_comp, ← push_comp, φ.comm]

/-- The pushed homotopy. -/
def pushHomotopy {φ ψ : X ⟶ Y} (h : Homotopy φ ψ) : Homotopy (P.pushHom Q φ) (P.pushHom Q ψ) where
  hom a b := P.push Q (h.hom a b)
  zero a b hab := by rw [h.zero a b hab, P.push_zero]
  comm l := by
    have e := h.comm l
    rw [dNext_eq _ (show (ComplexShape.up ℤ).Rel l (l + 1) from rfl),
      prevD_eq _ (show (ComplexShape.up ℤ).Rel (l - 1) l from sub_add_cancel l 1)] at e ⊢
    show P.push Q (φ.f l) = _
    rw [e, push_add, push_add, push_comp (Q := P), push_comp (Q := Q), P.push_d, Q.push_d]
    rfl

/-- Homotopy equivalent complexes on the `J` side have homotopy equivalent partners on the `K`
side. -/
def pushEquiv (e : HomotopyEquiv X Y) : HomotopyEquiv X' Y' where
  hom := P.pushHom Q e.hom
  inv := Q.pushHom P e.inv
  homotopyHomInvId :=
    (Homotopy.ofEq (by
      ext l
      exact (P.push_comp Q P (e.hom.f l) (e.inv.f l)).symm)).trans
      ((P.pushHomotopy P e.homotopyHomInvId).trans (Homotopy.ofEq (by
        ext l
        exact P.push_id l)))
  homotopyInvHomId :=
    (Homotopy.ofEq (by
      ext l
      exact (Q.push_comp P Q (e.inv.f l) (e.hom.f l)).symm)).trans
      ((Q.pushHomotopy Q e.homotopyInvHomId).trans (Homotopy.ofEq (by
        ext l
        exact Q.push_id l)))

end MatchedDecomposition

end Canon.Lemmas.LinkHomology
