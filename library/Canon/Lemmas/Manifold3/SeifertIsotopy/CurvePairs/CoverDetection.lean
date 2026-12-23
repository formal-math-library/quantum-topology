/-
Homomorphisms of a covering space seen downstairs.
-/
import Canon.Lemmas.FundamentalGroup.FreeLoop
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Topology.Homotopy.Lifting

/-!
# A homomorphism of a covering space seen downstairs

A homomorphism `ρ` of the group of a covering space gives the quotient of the group of the base by
the largest normal subgroup inside the image of the kernel.  A loop downstairs all of whose lifts
close up goes there to an element whose order divides `k` when `ρ` takes values of order dividing
`k` on the lifts, and conjugate powers of two such loops come from equal powers of values on
lifts.

## Main definitions

* `Manifold3.SeifertIsotopy.coverCore`: the normal subgroup.

## Main results

* `Manifold3.SeifertIsotopy.exists_lift_class`: a class of a loop comes from a lift.
* `Manifold3.SeifertIsotopy.mk_pow_eq_one_of_lifts`
* `Manifold3.SeifertIsotopy.exists_eq_zpow_of_isConj`
-/

open Set Function Topology FundamentalGroup

noncomputable section

namespace Manifold3.SeifertIsotopy

variable {E Y : Type*} [TopologicalSpace E] [TopologicalSpace Y] {p : C(E, Y)}

/-- A covering is injective on groups. -/
theorem injective_map_of_isCoveringMap (hp : IsCoveringMap p) (x : E) :
    Injective (FundamentalGroup.map p x) := fun _ _ h => hp.injective_path_homotopic_map x x h

variable {x₀ : E}

/-- **A class of a loop all of whose lifts close up comes from one of them.** -/
theorem exists_lift_class (hp : IsCoveringMap p) {δ : C(Circle, Y)} {L : Set C(Circle, E)}
    (hL : ∀ l ∈ L, p.comp l = δ) (hfib : ∀ e, p e = δ 1 → ∃ l ∈ L, l 1 = e)
    {g : FundamentalGroup Y (p x₀)} (hg : RepresentsLoop g δ) :
    ∃ x l, l ∈ L ∧ FundamentalGroup.map p x₀ x = g ∧ RepresentsLoop x l := by
  obtain ⟨c, hc⟩ := hg
  let Γ := hp.liftPath c x₀ c.source
  have hΓ : ∀ t, p (Γ t) = c t := congrFun (hp.liftPath_lifts c x₀ c.source)
  obtain ⟨l, hl, hl1⟩ := hfib (Γ 1) ((hΓ 1).trans c.target)
  obtain rfl := hL l hl
  let c' : Path x₀ (l 1) := ⟨Γ, hp.liftPath_zero c x₀ c.source, hl1.symm⟩
  have hc' : c'.map p.continuous = c := Path.ext (funext fun t => hΓ t)
  refine ⟨(fundamentalGroupMulEquivOfPath c').symm (circleClass l), l, hl,
    (fundamentalGroupMulEquivOfPath c).injective ?_, c', MulEquiv.apply_symm_apply _ _⟩
  rw [hc, ← hc', ← map_fundamentalGroupMulEquivOfPath, MulEquiv.apply_symm_apply]
  rfl

variable {H : Type*} [Group H]

/-- The largest normal subgroup inside the image of the kernel. -/
abbrev coverCore (p : C(E, Y)) (ρ : FundamentalGroup E x₀ →* H) :
    Subgroup (FundamentalGroup Y (p x₀)) :=
  (ρ.ker.map (FundamentalGroup.map p x₀)).normalCore

variable {ρ : FundamentalGroup E x₀ →* H}

/-- **Orders downstairs.** -/
theorem mk_pow_eq_one_of_lifts (hp : IsCoveringMap p) {δ : C(Circle, Y)} {L : Set C(Circle, E)}
    (hL : ∀ l ∈ L, p.comp l = δ) (hfib : ∀ e, p e = δ 1 → ∃ l ∈ L, l 1 = e) {k : ℕ}
    (hk : ∀ l ∈ L, ∀ x, RepresentsLoop x l → ρ x ^ k = 1)
    {g : FundamentalGroup Y (p x₀)} (hg : RepresentsLoop g δ) :
    QuotientGroup.mk' (coverCore p ρ) g ^ k = 1 := by
  rw [← map_pow]
  refine (QuotientGroup.eq_one_iff _).2 fun a => ?_
  obtain ⟨x, l, hl, hx, hxl⟩ := exists_lift_class hp hL hfib (hg.conj a)
  rw [← conj_pow, ← hx, ← map_pow]
  exact Subgroup.mem_map_of_mem _ (by rw [MonoidHom.mem_ker, map_pow, hk l hl x hxl])

/-- **Conjugate powers downstairs.** -/
theorem exists_eq_zpow_of_isConj (hp : IsCoveringMap p) {δ₁ δ₂ : C(Circle, Y)}
    {L₁ L₂ : Set C(Circle, E)} (hL₁ : ∀ l ∈ L₁, p.comp l = δ₁)
    (hfib₁ : ∀ e, p e = δ₁ 1 → ∃ l ∈ L₁, l 1 = e) (hL₂ : ∀ l ∈ L₂, p.comp l = δ₂)
    (hfib₂ : ∀ e, p e = δ₂ 1 → ∃ l ∈ L₂, l 1 = e) {g₁ g₂ : FundamentalGroup Y (p x₀)}
    (hg₁ : RepresentsLoop g₁ δ₁) (hg₂ : RepresentsLoop g₂ δ₂) {n m : ℤ}
    (h : IsConj (QuotientGroup.mk' (coverCore p ρ) g₁ ^ n)
      (QuotientGroup.mk' (coverCore p ρ) g₂ ^ m)) :
    ∃ x₁ x₂ l₁ l₂, l₁ ∈ L₁ ∧ l₂ ∈ L₂ ∧ RepresentsLoop x₁ l₁ ∧ RepresentsLoop x₂ l₂ ∧
      ρ x₁ ^ n = ρ x₂ ^ m := by
  obtain ⟨a, ha⟩ := isConj_iff.1 h
  obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective _ a
  rw [← map_zpow, ← map_zpow, ← map_inv, ← map_mul, ← map_mul, ← conj_zpow] at ha
  obtain ⟨x₁, l₁, hl₁, hx₁, hxl₁⟩ := exists_lift_class hp hL₁ hfib₁ (hg₁.conj a)
  obtain ⟨x₂, l₂, hl₂, hx₂, hxl₂⟩ := exists_lift_class hp hL₂ hfib₂ hg₂
  refine ⟨x₁, x₂, l₁, l₂, hl₁, hl₂, hxl₁, hxl₂, ?_⟩
  have hmem := Subgroup.normalCore_le _ ((QuotientGroup.eq (s := coverCore p ρ)).1 ha)
  rw [← hx₁, ← hx₂, ← map_zpow, ← map_zpow, ← map_inv, ← map_mul] at hmem
  obtain ⟨z, hz, hzeq⟩ := hmem
  rw [injective_map_of_isCoveringMap hp x₀ hzeq, SetLike.mem_coe, MonoidHom.mem_ker, map_mul,
    map_inv, map_zpow, map_zpow, inv_mul_eq_one] at hz
  exact hz

end Manifold3.SeifertIsotopy

end
