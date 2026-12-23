/-
Open books that are changed near the binding, and their contact classes.
-/
import Canon.Lemmas.RefinedNotions.ClosedTwist.Proofs.TwistStep
import Canon.Lemmas.RefinedNotions.OpenBookClass.Proofs.Descent
import Canon.Lemmas.FurtherProofs.ContactClass.HalfTwist.Proofs.ConnectedBinding

/-!
# Stabilised open books and contact classes

An open book with one binding can be changed near its binding, for example by stabilisations, so
that it supports the same contact structure and its pages have any large genus.  If surgery on the
binding carries the fundamental class of the fibred manifold to the contact class for all open books
with pages of large genus in manifolds with finite first homology, it does so in every
three-manifold for all these changes of an open book, from some genus on: the twists of the
monodromy are taken away one by one.

## Main definition

* `RefinedNotions.IsChangedBook`: open books that agree with a given one outside a set.

## Main results

* `RefinedNotions.exists_isChangedBook`: changes of an open book near its binding.
* `RefinedNotions.ContactClasses.IsCompatible.exists_genus_forall_hasValue`: their classes.
-/

open Set FloerAnalysis HeegaardFloer Manifold3 FurtherProofs.ContactClass
open RefinedNotions.OpenBookClass
open SingularHomology (integralH1)
open scoped Manifold

namespace RefinedNotions

/-- The open book `(K, ρ)` *arises by a change in `B`* from an open book with the angle `ρ₀`: it
supports the contact structure of `α`, has one binding, which lies in `B`, pages of genus `g`, and
the angle `ρ₀` outside `B`. -/
structure IsChangedBook (X : BasedThreeManifold)
    (α : (x : X.carrier) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ) (ρ₀ : X.carrier → ℂ)
    (B : Set X.carrier) (g : ℕ) (K : Knot.Link (𝓡 3) X.carrier 1) (ρ : X.carrier → ℂ) :
    Prop where
  isSupportingOpenBook : IsSupportingOpenBook X.orientation α K ρ
  range_subset : range (K 0) ⊆ B
  angle_eq : ∀ x ∉ B, ρ x = ρ₀ x
  isOfType : Surface.IsOfType ↥({q | ρ q = 1} \ range (K 0)) g 0 1

variable {X : BasedThreeManifold} {K : Knot.Link (𝓡 3) X.carrier 1} {ρ : X.carrier → ℂ}

/-- **Changes near the binding.** A supporting open book with one binding can be changed in a
compact part of any neighbourhood of its binding so that its pages have any given large genus, and
the new binding has surgeries. -/
theorem exists_isChangedBook {α : (x : X.carrier) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
    (hK : IsSupportingOpenBook X.orientation α K ρ) (hw : X.basepoint ∉ range (K 0))
    {O : Set X.carrier} (hO : IsOpen O) (hKO : range (K 0) ⊆ O) :
    ∃ (B : Set X.carrier) (g₀ : ℕ), IsCompact B ∧ B ⊆ O ∧
      ∀ g, g₀ ≤ g → ∃ K' ρ', IsChangedBook X α ρ B g K' ρ' ∧ Nonempty (BindingSurgery X K' ρ') := by
  obtain ⟨B, g₀, hB, hBO, h⟩ := HalfTwist.exists_isCompact_forall_genus hK
    (hO.sdiff isClosed_singleton) ((iUnion_range_knot K).trans_subset fun x hx =>
      ⟨hKO hx, ne_of_mem_of_not_mem hx hw⟩)
  refine ⟨B, g₀, hB, hBO.trans sdiff_subset, fun g hg => ?_⟩
  obtain ⟨K', ρ', h₁, h₂, h₃, h₄⟩ := h g hg
  have h₂' : range (K' 0) ⊆ B := (iUnion_range_knot K').symm.trans_subset h₂
  exact ⟨K', ρ', ⟨h₁, h₂', h₃, h₄⟩,
    nonempty_bindingSurgery h₁.2.1 fun hx => (hBO (h₂' hx)).2 rfl⟩

/-- **Contact classes by stabilised open books.** For all changes of an open book in a compact part
of a tube of its binding the surgery on the binding carries the fundamental class to the contact
class, from some genus of the pages on. -/
theorem ContactClasses.IsCompatible.exists_genus_forall_hasValue {C : ContactClasses}
    (hC : C.IsCompatible)
    (hbase : ∀ X : BasedThreeManifold, Finite (integralH1 X.carrier) → ∃ g₀ : ℕ,
      ∀ {K : Knot.Link (𝓡 3) X.carrier 1} {ρ : X.carrier → ℂ}
        {α : (x : X.carrier) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ},
        IsSupportingOpenBook X.orientation α K ρ → ∀ {g : ℕ}, g₀ ≤ g →
          Surface.IsOfType ↥({q | ρ q = 1} \ range (K 0)) g 0 1 →
            ∀ S : BindingSurgery X K ρ, C.HasValue S α)
    (hK : IsSupportingOpenBook.IsOpenBook X.orientation K ρ) {T : Knot.Tube K}
    (hT : T.PreservesOrientation X.orientation) (hρ : IsPageFramed K ρ T) {B : Set X.carrier}
    (hB : IsCompact B) (hBT : B ⊆ T.openTube) :
    ∃ g₀ : ℕ, ∀ {g : ℕ} {α : (x : X.carrier) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
      {K' : Knot.Link (𝓡 3) X.carrier 1} {ρ' : X.carrier → ℂ}, g₀ ≤ g →
        IsChangedBook X α ρ B g K' ρ' → ∀ S : BindingSurgery X K' ρ', C.HasValue S α := by
  have hcar : ∀ {X : BasedThreeManifold} (K : Knot.Link (𝓡 3) X.carrier 1),
      K.carrier = range (K 0) := iUnion_range_knot
  obtain ⟨H, hH, hadd, hturn, htube⟩ := FarFloer.Contact.exists_pageTurn hK.1 hρ
  obtain ⟨g₀, hg₀⟩ := exists_genus_of_step
    (P := fun X K ρ => ∀ α, IsSupportingOpenBook X.orientation α K ρ →
      ∀ S : BindingSurgery X K ρ, C.HasValue S α)
    (fun X hX => (hbase X hX).imp fun g₀ h K ρ g _ hg hP α hα => h hα hg (hcar K ▸ hP))
    (fun X X' K T ρ H K' T' ρ' H' A ι c g h hA h' hU hι hw hc hcf hg hρ hP α' hα' S' =>
      ClosedTwist.hasValue_of_isUntwisted hC h hA h' hU hι hw hc hcf hg hρ hP hα' S')
    ⟨fun x hx => (hK.1 x hx).1, fun x hx => (hK.1 x hx).2.1, hT, hρ, hH, hadd, hturn, htube⟩
    hB hBT
  exact ⟨g₀, fun {g α K' ρ'} hg h => hg₀ K' ρ' g h.isSupportingOpenBook.2.1
    (hcar K' ▸ h.range_subset) h.angle_eq hg (hcar K' ▸ h.isOfType) α h.isSupportingOpenBook⟩

end RefinedNotions

