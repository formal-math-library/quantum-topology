import Canon.Other.Proofs.Lemmas.HigherCategory.Nerve.Fibred
import Canon.Other.Proofs.Lemmas.HigherCategory.WeakEquivalence.Exhaustion

/-!
# Contractible nerves of exhausted preorders

A preorder exhausted by an increasing sequence of subsets, each included in the next by a map
joined to a constant by a zigzag of pointwise comparable monotone maps, has a weakly contractible
nerve.

## Main statements

* `Canon.isContractible_nerve_of_exhaustion`
-/

open CategoryTheory Simplicial Opposite

namespace Canon

variable {P : Type} [Preorder P]

/-- A preorder exhausted by null-homotopic inclusions of subsets has a contractible nerve. -/
theorem isContractible_nerve_of_exhaustion {S : ℕ → Set P} (hS : Monotone S)
    (hcover : ∀ p, ∃ k, p ∈ S k) {p₀ : P} (h₀ : p₀ ∈ S 0)
    (hzig : ∀ k, Relation.EqvGen (HasNatTrans (C := S k) (D := S (k + 1)))
      (Monotone.functor (f := fun x : S k ↦ (⟨x.1, hS k.le_succ x.2⟩ : S (k + 1))) fun _ _ h ↦ h)
      ((Functor.const _).obj ⟨p₀, hS (Nat.zero_le _) h₀⟩)) :
    IsContractibleSSet (nerve P) := by
  let val : ∀ k, nerve (S k) ⟶ nerve P :=
    fun k ↦ nerveMap (Monotone.functor (f := Subtype.val) fun (_ _ : S k) h ↦ h)
  have : ∀ k, Mono (val k) := fun k ↦ by
    have : ∀ L, Mono ((val k).app L) := fun L ↦ (mono_iff_injective _).2 fun x y e ↦
      CategoryTheory.Functor.ext (fun i ↦ Subtype.ext (congrArg (fun F ↦ F.obj i) e))
        fun _ _ _ ↦ Subsingleton.elim _ _
    exact NatTrans.mono_of_mono_app _
  let A : ℕ → (nerve P).Subcomplex := fun k ↦ SSet.Subcomplex.range (val k)
  have hA : Monotone A := fun k l hkl ↦ by
    rintro L - ⟨x, rfl⟩
    exact ⟨x ⋙ Monotone.functor (f := fun a : S k ↦ (⟨a.1, hS hkl a.2⟩ : S l)) fun _ _ h ↦ h,
      rfl⟩
  let e : ∀ k, nerve (S k) ⟶ (A k : SSet.{0}) := fun k ↦ Subfunctor.toRange (val k)
  refine IsContractibleSSet.of_exhaustion hA
    (SSet.yonedaEquiv.symm ((e 0).app _ (ComposableArrows.mk₀ ⟨p₀, h₀⟩))) (fun {L} x ↦ ?_)
    fun k Z _ u ↦ ?_
  · choose k hk using fun i ↦ hcover (x.obj i)
    have h : ∀ i, x.obj i ∈ S (Finset.univ.sup k) := fun i ↦
      hS (Finset.le_sup (Finset.mem_univ i)) (hk i)
    exact ⟨Finset.univ.sup k,
      { obj := fun i ↦ ⟨x.obj i, h i⟩, map := fun f ↦ homOfLE (x.map f).le }, rfl⟩
  · have he : IsIso (e k) := inferInstanceAs (IsIso (Subfunctor.toRange (val k)))
    have h := (show IsHomotopic _ _ from
      π₀_ihomVertex_nerveMap_eq (hzig k) (e (k + 1) ≫ u)).precomp (inv (e k))
    rw [← Category.assoc (nerveMap _), ← Category.assoc (nerveMap _)] at h
    have h₁ : nerveMap (Monotone.functor
        (f := fun x : S k ↦ (⟨x.1, hS k.le_succ x.2⟩ : S (k + 1))) fun _ _ h ↦ h) ≫ e (k + 1) =
        e k ≫ SSet.Subcomplex.homOfLE (hA k.le_succ) := rfl
    have h₂ : nerveMap ((Functor.const (S k)).obj ⟨p₀, hS (Nat.zero_le _) h₀⟩) ≫ e (k + 1) =
        e k ≫ SSet.stdSimplex.isTerminalObj₀.from _ ≫ IsContractibleSSet.exhaustionVertex hA
          (SSet.yonedaEquiv.symm ((e 0).app _ (ComposableArrows.mk₀ ⟨p₀, h₀⟩))) (k + 1) :=
      SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun x ↦ Subtype.ext
        (CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ _ ↦ Subsingleton.elim _ _)
    rw [h₁, h₂] at h
    simpa only [Category.assoc, IsIso.inv_hom_id_assoc] using h

end Canon
