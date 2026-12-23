import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.CompactSide
import Canon.Other.Proofs.Manifold.Isotopy
import Mathlib.Topology.Homotopy.Path
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Homeomorphisms isotopic to the identity relative to a set

A homeomorphism is isotopic to the identity relative to a set when an isotopy from the identity to
it keeps the points of the set in place. A map fixes the path classes of a set when it fixes the
set pointwise and carries each path between its points to one homotopic to it. A side is
isotopically rigid when its homeomorphisms that fix the path classes of the edge are isotopic to
the identity relative to the edge.

## Main definitions

* `Canon.IsIsotopicToIdRel`
* `Canon.FixesPathClasses`
* `Canon.Chartwise.IsIsotopicallyRigid`
-/

noncomputable section

open Set
open scoped unitInterval

namespace Canon

variable {X : Type*} [TopologicalSpace X]

/-- The homeomorphism `f` is the end of an isotopy of the identity that keeps the points of `A`
in place. -/
def IsIsotopicToIdRel (A : Set X) (f : X ≃ₜ X) : Prop :=
  ∃ F : I × X ≃ₜ I × X, (∀ p, (F p).1 = p.1) ∧ (∀ x, F (0, x) = (0, x)) ∧
    (∀ x, F (1, x) = (1, f x)) ∧ ∀ s, ∀ x ∈ A, F (s, x) = (s, x)

/-- The map `f` fixes the points of `A` and the homotopy class of every path between them. -/
def FixesPathClasses (A : Set X) (f : C(X, X)) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, ∀ p : Path x y, ∃ (hx : f x = x) (hy : f y = y),
    ((p.map f.continuous).cast hx.symm hy.symm).Homotopic p

/-- Fixing path classes fixes points. -/
theorem FixesPathClasses.apply_eq {A : Set X} {f : C(X, X)} (hf : FixesPathClasses A f) {x : X}
    (hx : x ∈ A) : f x = x :=
  (hf x hx x hx (Path.refl x)).1

/-- The identity is isotopic to itself relative to every set. -/
theorem isIsotopicToIdRel_refl (A : Set X) : IsIsotopicToIdRel A (Homeomorph.refl X) :=
  ⟨Homeomorph.refl _, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ _ _ => rfl⟩

/-- Isotopies relative to a set compose. -/
theorem IsIsotopicToIdRel.trans {A : Set X} {f g : X ≃ₜ X} (hf : IsIsotopicToIdRel A f)
    (hg : IsIsotopicToIdRel A g) : IsIsotopicToIdRel A (f.trans g) := by
  obtain ⟨F, hF, hF0, hF1, hFA⟩ := hf
  obtain ⟨G, hG, hG0, hG1, hGA⟩ := hg
  refine ⟨F.trans G, fun p => (hG _).trans (hF p), fun x => ?_, fun x => ?_, fun s x hx => ?_⟩
  · simp [hF0, hG0]
  · simp [hF1, hG1]
  · simp [hFA s x hx, hGA s x hx]

/-- An isotopy relative to a set can be run backwards. -/
theorem IsIsotopicToIdRel.symm {A : Set X} {f : X ≃ₜ X} (hf : IsIsotopicToIdRel A f) :
    IsIsotopicToIdRel A f.symm := by
  obtain ⟨F, hF, hF0, hF1, hFA⟩ := hf
  refine ⟨F.symm, fun p => ?_, fun x => F.symm_apply_eq.2 (hF0 x).symm,
    fun x => F.symm_apply_eq.2 ((hF1 _).trans (by rw [f.apply_symm_apply])).symm,
    fun s x hx => F.symm_apply_eq.2 (hFA s x hx).symm⟩
  conv_rhs => rw [← F.apply_symm_apply p, hF]

/-- An isotopy relative to a set keeps fewer points in place. -/
theorem IsIsotopicToIdRel.mono {A B : Set X} (h : B ⊆ A) {f : X ≃ₜ X}
    (hf : IsIsotopicToIdRel A f) : IsIsotopicToIdRel B f := by
  obtain ⟨F, hF, hF0, hF1, hFA⟩ := hf
  exact ⟨F, hF, hF0, hF1, fun s x hx => hFA s x (h hx)⟩

/-- An isotopy from the identity fixing a set is a homotopy through bijections that fixes it. -/
theorem IsIsotopicToIdRel.exists_homotopy {A : Set X} {f : X ≃ₜ X} (hf : IsIsotopicToIdRel A f) :
    ∃ K : (ContinuousMap.id X).Homotopy (f : C(X, X)),
      (∀ t, Function.Bijective fun x => K (t, x)) ∧ ∀ t, ∀ x ∈ A, K (t, x) = x := by
  obtain ⟨F, hF, hF0, hF1, hFA⟩ := hf
  refine ⟨⟨⟨fun p => (F p).2, by fun_prop⟩, fun x => congrArg Prod.snd (hF0 x),
    fun x => congrArg Prod.snd (hF1 x)⟩, fun t => ⟨fun a b h => ?_, fun y => ?_⟩,
    fun t x hx => congrArg Prod.snd (hFA t x hx)⟩
  · exact congrArg Prod.snd (F.injective (Prod.ext ((hF (t, a)).trans (hF (t, b)).symm) h))
  · obtain ⟨⟨s, w⟩, hw⟩ := F.surjective (t, y)
    obtain rfl : s = t := (hF (s, w)).symm.trans (congrArg Prod.fst hw)
    exact ⟨w, congrArg Prod.snd hw⟩

/-- An isotopy relative to a set is an isotopy. -/
theorem IsIsotopicToIdRel.areIsotopic {A : Set X} {f : X ≃ₜ X} (hf : IsIsotopicToIdRel A f) :
    AreIsotopic (Homeomorph.refl X) f :=
  let ⟨F, h, h0, h1, _⟩ := hf
  ⟨F, h, h0, h1⟩

namespace Chartwise

/-- Homeomorphisms of the side of `h` that fix the path classes of the edge are isotopic to the
identity relative to the edge. -/
def IsIsotopicallyRigid {N : Type*} [TopologicalSpace N] (h : N → ℝ) : Prop :=
  ∀ f : {x // 0 ≤ h x} ≃ₜ {x // 0 ≤ h x},
    FixesPathClasses {x : {x // 0 ≤ h x} | h x = 0} (f : C(_, _)) →
      IsIsotopicToIdRel {x : {x // 0 ≤ h x} | h x = 0} f

end Chartwise

end Canon

end
