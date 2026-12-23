/-
Character sums over the image of a tower of cyclic coverings.
-/
import Canon.Lemmas.TopologicalTheories.CG.Piece.ClassesSignature
import Canon.Lemmas.TopologicalTheories.CG.Piece.TowerAction

/-!
# Values in a tower

With the spans of the homology of a tower of cyclic coverings, real cochains that kill the
translates of some cycles have vanishing character sums on the cycles over its image.

## Main results

* `FarTopology.CG.sum_character_eq_zero_of_tower`: the character sums.
-/

open AlgebraicTopology Set Topology Polynomial CassonGordon CyclicCovering Pointwise
open scoped Polynomial
open Finsupp (linearCombination)

noncomputable section

namespace FarTopology.CG

variable {X : Type} [TopologicalSpace X] [AddAction ℤ X] [ContinuousConstVAdd ℤ X] {Y' : Type}
  [TopologicalSpace Y'] {r' : X → Y'} (hr' : IsAddQuotientCoveringMap r' ℤ) {Y : Type}
  [TopologicalSpace Y] {H : Type} [CommGroup H] [Fintype H] [MulAction H Y]
  [ContinuousConstSMul H Y]

/-- **The character sums over the image of a tower.**  A real cochain that is closed on the image
and kills the translates of cycles spanning up to a polynomial `F` has vanishing character sums
there at every character not a zero of `F`. -/
theorem sum_character_eq_zero_of_tower (ψ : C(X, Y)) (hopen : IsOpenMap ψ) (G : X ≃ₜ X)
    {s t : H}
    (hgen : ∀ g : H, ∃ (i : ℕ) (j : ℤ), g = s ^ i * t ^ j)
    (hψs : ∀ x, ψ (G x) = s • ψ x) (hψt : ∀ x, ψ ((1 : ℤ) +ᵥ x) = t • ψ x)
    (hψf : ∀ x x', ψ x = ψ x' ↔ ∃ j : ℤ, t ^ j = 1 ∧ j +ᵥ x = x') {κ : Type*}
    (z : κ → (chainD X 1).ker) {F : ℤ[X]} (hF₁ : ∀ x, aeval (shiftHom (deck hr' 1) 1) F x = 0)
    (hF₂ : ∀ x, aeval (shiftHom (deck hr' 1) 2) F x ∈ AddSubgroup.closure
      (Set.range fun v : κ × ℕ × ℤ => classHom X 1
        ⟨_, chainPush_mem_ker (((G ^ v.2.1 : X ≃ₜ X) : C(X, X)).comp (deck hr' v.2.2))
          (z v.1).2⟩))
    (χ : H →* Circle) (hχ : aeval (χ t : ℂ) F ≠ 0) (a : singularCochain Y ℝ 2)
    (ha : IsVanishingOn (singularCoboundary ℝ Y ℝ 2 a) (range ψ))
    (hvan : ∀ l g, linearCombination ℤ a
      (translate (G := H) g 2 (singularChainPush 2 ψ (finiteChain X 2 (z l).1))) = 0)
    (c : singularChain Y 2) (hcA : c ∈ singularChainsIn Y (range ψ) 2)
    (hc : singularChainBoundary Y 2 c = 0) :
    ∑ g, (χ g : ℂ).re * linearCombination ℤ a (translate g 2 c) = 0 := by
  have hψsi : ∀ (i : ℕ) x, ψ ((G ^ i) x) = s ^ i • ψ x := fun i => by
    induction i with
    | zero => intro x; rw [pow_zero, pow_zero, one_smul]; rfl
    | succ i ih =>
      intro x
      rw [pow_succ, pow_succ, mul_smul, ← hψs]
      exact ih (G x)
  have hψtj : ∀ (j : ℤ) x, ψ (j +ᵥ x) = t ^ j • ψ x := fun j => by
    induction j with
    | zero => intro x; rw [zero_vadd, zpow_zero, one_smul]
    | succ j ih => intro x; rw [add_vadd, ih, hψt, zpow_add, zpow_one, mul_smul]
    | pred j ih =>
      intro x
      have h := hψt ((-1 : ℤ) +ᵥ x)
      rw [← add_vadd, add_neg_cancel, zero_vadd] at h
      rw [sub_eq_add_neg, add_vadd, ih, zpow_add, mul_smul, h, zpow_neg_one, inv_smul_smul]
  have hinv : ∀ g : H, ∀ y ∈ range ψ, g • y ∈ range ψ := fun g => by
    obtain ⟨i, j, rfl⟩ := hgen g
    rintro _ ⟨x, rfl⟩
    exact ⟨(G ^ i) (j +ᵥ x), by rw [hψsi, hψtj, mul_smul]⟩
  set L : ℤ := (orderOf t : ℤ)
  have hL : L ≠ 0 := Int.natCast_ne_zero.2 (orderOf_pos t).ne'
  let σ : X → ↥(range ψ) := fun x => ⟨ψ x, mem_range_self x⟩
  let f : C(X, X) := deck hr' 1
  let m : κ × ℕ × ℤ → C(X, X) := fun v =>
    ((G ^ v.2.1 : X ≃ₜ X) : C(X, X)).comp (deck hr' v.2.2)
  have hm : ∀ v x, ψ (m v x) = (s ^ v.2.1 * t ^ v.2.2) • ψ x := fun v x => by
    show ψ ((G ^ v.2.1) (v.2.2 +ᵥ x)) = _
    rw [hψsi, hψtj, mul_smul]
  have hsq : IsQuotientMap σ :=
    (hopen.subtype_mk mem_range_self).isQuotientMap (ψ.continuous.subtype_mk _)
      fun ⟨_, x, hx⟩ => ⟨x, Subtype.ext hx⟩
  have hfib : ∀ x x', ψ x = ψ x' ↔ ∃ j : ℤ, (L * j) +ᵥ x' = x := fun x x' => by
    rw [hψf]
    constructor
    · rintro ⟨j, hj, rfl⟩
      obtain ⟨i, rfl⟩ := orderOf_dvd_iff_zpow_eq_one.2 hj
      exact ⟨-i, by rw [← add_vadd, mul_neg, neg_add_cancel, zero_vadd]⟩
    · rintro ⟨j, rfl⟩
      exact ⟨L * -j, orderOf_dvd_iff_zpow_eq_one.1 ⟨-j, rfl⟩,
        by rw [← add_vadd, mul_neg, neg_add_cancel, zero_vadd]⟩
  have hdisj : ∀ e : X, ∃ U ∈ 𝓝 e, ∀ j : ℤ, ((fun x => (L * j) +ᵥ x) '' U ∩ U).Nonempty → j = 0 :=
    fun e => by
    obtain ⟨U, hU, hd⟩ := hr'.disjoint e
    exact ⟨U, hU, fun j hj => (mul_eq_zero.1 (hd _ hj)).resolve_left hL⟩
  have hcont : ∀ j : ℤ, Continuous fun x : X => (L * j) +ᵥ x := fun j => continuous_const_vadd _
  have hfd : ∀ x : X, (1 : ℤ) +ᵥ ((L * 1) +ᵥ x) = (L * 1) +ᵥ ((1 : ℤ) +ᵥ x) := fun x => by
    rw [← add_vadd, ← add_vadd, add_comm]
  let inst : AddAction ℤ X := AddAction.compHom X (AddMonoidHom.mulLeft L)
  have hσ : @IsAddQuotientCoveringMap X ↥(range ψ) _ _ σ ℤ _ inst :=
    { toIsQuotientMap := hsq
      continuous_const_vadd := hcont
      apply_eq_iff_mem_orbit := fun {e₁ e₂} => Subtype.ext_iff.trans (hfib e₁ e₂)
      disjoint := hdisj }
  refine @sum_character_eq_zero_of_span X _ inst Y _ H _ _ _ _ (range ψ) σ hσ hinv f
    hfd t (fun x => hψt x) κ (κ × ℕ × ℤ) z m (fun v => v.1)
    (fun v => s ^ v.2.1 * t ^ v.2.2) (fun v x => hm v x) F hF₁ hF₂ χ hχ a ha (fun l g => ?_) c hcA
    hc
  exact hvan l g

end FarTopology.CG
