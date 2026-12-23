/-
Homomorphisms of a quandle on which a group acts transitively with an augmentation.
-/
import Canon.Lemmas.Quandle.Automorphism
import Mathlib.Algebra.Quandle
import Mathlib.Tactic.Group

/-!
# Homomorphisms of an augmented quandle

Let a group `G` act transitively on a quandle `Q` with an augmentation `c`, as the knot group does
on a knot quandle.  A homomorphism of `Q` to a quandle `R` is then given by an action of `G` on `R`
by automorphisms and an element `r` for a base element `q`, such that `c q` acts as `r` and the
stabiliser of `q` fixes `r`.

## Main definitions

* `Quandle.actAut`: the action of an element of a quandle as an automorphism.

## Main results

* `Quandle.exists_hom_of_augmentation`: such an action and such an element give a homomorphism.
* `Quandle.hom_ext_of_augmentation`: a homomorphism is determined by its values at elements whose
  augmentations generate the group.
-/

open Subgroup
open scoped Quandles

namespace Quandle

variable {G Q R : Type*} [Group G] [Quandle Q] [MulAction G Q] [Quandle R] {c : Q → G}

/-- The action of an element of a quandle, as an automorphism of the quandle. -/
def actAut (x : R) : automorphisms R := ⟨Rack.act' x, fun _ _ => Shelf.self_distrib⟩

/-- The action of an element. -/
theorem actAut_smul (x y : R) : actAut x • y = x ◃ y := rfl

/-- The element `x ◃ y` acts as the conjugate of `y` by `x`. -/
theorem actAut_act (x y : R) : actAut (x ◃ y) = actAut x * actAut y * (actAut x)⁻¹ :=
  Subtype.ext (Rack.ad_conj x y)

/-- The element `x ◃⁻¹ y` acts as the conjugate of `y` by the inverse of `x`. -/
theorem actAut_invAct (x y : R) : actAut (x ◃⁻¹ y) = (actAut x)⁻¹ * actAut y * actAut x := by
  have h := actAut_act x (x ◃⁻¹ y)
  rw [Rack.act_invAct_eq] at h
  rw [h]
  group

/-- **Homomorphisms of a transitive augmented quandle.**  An action of the group on a quandle `R`
by automorphisms and an element `r` of `R`, such that the augmentation of the base element `q` acts
as `r` and the stabiliser of `q` fixes `r`, give an equivariant homomorphism that sends `q`
to `r`. -/
theorem exists_hom_of_augmentation (hact : ∀ a b : Q, a ◃ b = c a • b)
    (heq : ∀ (g : G) a, c (g • a) = g * c a * g⁻¹) [MulAction.IsPretransitive G Q] {q : Q}
    (f : G →* automorphisms R) {r : R} (hr : ∀ x, f (c q) • x = r ◃ x)
    (hfix : ∀ g : G, g • q = q → f g • r = r) :
    ∃ F : Q →◃ R, ∀ g : G, F (g • q) = f g • r := by
  choose s hs using fun b : Q => MulAction.exists_smul_eq G q b
  have hF : ∀ (g : G) b, g • q = b → f (s b) • r = f g • r := fun g b h => by
    have h1 := hfix (g⁻¹ * s b) (by rw [mul_smul, hs, ← h, inv_smul_smul])
    rwa [map_mul, map_inv, mul_smul, inv_smul_eq_iff] at h1
  refine ⟨⟨fun b => f (s b) • r, fun {a b} => ?_⟩, fun g => hF g _ rfl⟩
  rw [hF (c a * s b) _ (by rw [mul_smul, hs, hact]), map_mul, mul_smul]
  conv_lhs => rw [← hs a, heq, map_mul, map_mul, map_inv, mul_smul, mul_smul, hr,
    automorphisms.smul_act, smul_inv_smul]

/-- A homomorphism of a transitive augmented quandle is determined by its values at elements whose
augmentations generate the group. -/
theorem hom_ext_of_augmentation (hact : ∀ a b : Q, a ◃ b = c a • b)
    [MulAction.IsPretransitive G Q] {S : Set Q} (hS : closure (c '' S) = ⊤) {q : Q} (hq : q ∈ S)
    {F F' : Q →◃ R} (h : ∀ a ∈ S, F a = F' a) : F = F' := by
  have key : ∀ g ∈ closure (c '' S), ∀ b, F b = F' b ↔ F (g • b) = F' (g • b) := fun g hg => by
    induction hg using closure_induction with
    | mem g hg =>
      obtain ⟨a, ha, rfl⟩ := hg
      intro b
      rw [← hact, F.map_act, F'.map_act, h a ha]
      exact (Rack.act' (F' a)).injective.eq_iff.symm
    | one => simp
    | mul g g' _ _ hg hg' =>
      intro b
      rw [mul_smul, ← hg, ← hg']
    | inv g _ hg =>
      intro b
      rw [hg (g⁻¹ • b), smul_inv_smul]
  refine DFunLike.ext _ _ fun b => ?_
  obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq G q b
  exact (key g (hS ▸ mem_top g) q).1 (h q hq)

end Quandle
