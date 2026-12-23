import Canon.Lemmas.Jacobi.Wheeling.Pairing
import Canon.Lemmas.Jacobi.Wheeling.WheelsCabling
import Canon.Lemmas.Jacobi.Parallel.StrandTheta

/-!
# The pairing of powers of the strut with the kernel

A surgery colour `x` that meets a strand `z` once, as a small ring round it, carries the kernel
`Ω(x) · exp X`, where `X` is the strut from `z` to `x`. Gluing `n` struts to its legs at `x`
reads off the term with `2 n` legs at `x` and, by the Wheeling theorem, gives the `n`-th power
of the chord on `z`: the pairing of `exp (a ⊸)` with the kernel is `exp (a θ)`.

## Main definitions

* `SkeinStructure.LoopExpansion.strutPairing κ x hx n`: the gluing of `n` struts to the legs at
  the colour `x`, keeping the diagrams without further legs at `x`.

## Main statements

* `SkeinStructure.LoopExpansion.strutPairing_component_kernel`: the pairing with the kernel.
-/

noncomputable section

namespace SkeinStructure.LoopExpansion

open Jacobi Jacobi.TangleSpace Jacobi.TangleDiagram GradedCompletion

variable {k : Type*} [Field k] [CharZero k] {S : Type} [DecidableEq S] {κ : S → SiteKind}
  {x : S}

omit [DecidableEq S] in
/-- An open diagram with more legs than a combination of diagrams has at the colour `x` glues
to zero. -/
theorem diffOp_eq_zero_of_mem_legSpan (hx : κ x = SiteKind.asterisk) {m : ℕ} {c : OpenSpace k}
    (hc : c ∈ legSpan (k := k) (fun _ : Unit => SiteKind.asterisk) fun n => n () = m)
    {P : (S → ℕ) → Prop} {f : TangleSpace k κ} (hf : f ∈ legSpan κ P)
    (h : ∀ n, P n → n x < m) : Jacobi.diffOp k x (Or.inl hx) c f = 0 := by
  refine (Submodule.mem_bot k).mp
    (map_mem_of_mem_legSpan ((Jacobi.diffOp k x (Or.inl hx)).flip f) ⊥ (fun C hC => ?_) hc)
  refine map_mem_of_mem_legSpan (Jacobi.diffOp k x (Or.inl hx) (of k _ C)) ⊥ (fun D hD => ?_) hf
  rw [Submodule.mem_bot, diffOp_of_of]
  refine TangleDiagram.diffOp_eq_zero_of_numLegs_lt C D k κ x ?_
  rw [← C.numLegs_unit, show C.numLegs () = m from hC]
  exact h _ hD

/-- The gluing of `n` struts to the legs at the colour `x`, keeping the diagrams without further
legs at `x`. -/
def strutPairing (κ : S → SiteKind) (x : S)
    (hx : κ x = SiteKind.asterisk ∨ κ x = SiteKind.circledAsterisk) (n : ℕ) :
    TangleSpace k κ →ₗ[k] TangleSpace k κ :=
  legFree κ x hx ∘ₗ Jacobi.diffOp k x hx ((of k _ SmallDiagram.strut : OpenSpace k) ^ n)

omit [DecidableEq S] in
/-- The value of the pairing with struts. -/
theorem strutPairing_apply (hx : κ x = SiteKind.asterisk ∨ κ x = SiteKind.circledAsterisk)
    (n : ℕ) (f : TangleSpace k κ) :
    strutPairing κ x hx n f = legFree κ x hx
      (Jacobi.diffOp k x hx ((of k _ SmallDiagram.strut : OpenSpace k) ^ n) f) :=
  rfl

/-- The power `n` of the strut is a combination of diagrams with `2 n` legs. -/
theorem strut_pow_mem_legSpan (n : ℕ) :
    (of k _ SmallDiagram.strut : OpenSpace k) ^ n
      ∈ legSpan (k := k) (fun _ : Unit => SiteKind.asterisk) fun m => m () = 2 * n :=
  legSpan_mono (fun _ hm => hm.trans (Nat.mul_comm n 2))
    (Jacobi.OpenSpace.pow_mem_legSpan_eq of_strut_mem_legSpan n)

variable [hκ : Fact (∀ s, κ s = SiteKind.interval ∨ κ s = SiteKind.asterisk)]

/-- Open diagrams with `m` legs, placed at the colour `x`, have `m` legs at `x`. -/
theorem colourHom_mem_legSpan (hx : κ x = SiteKind.asterisk) {m : ℕ} {c : OpenSpace k}
    (hc : c ∈ legSpan (k := k) (fun _ : Unit => SiteKind.asterisk) fun n => n () = m) :
    colourHom k κ x hx c ∈ legSpan κ fun n => n x = m := by
  refine map_mem_of_mem_legSpan (colourHom k κ x hx).toLinearMap _ (fun C hC => ?_) hc
  rw [AlgHom.toLinearMap_apply, colourHom_apply, stack_one_def, union_of_of]
  refine of_mem_legSpan _ ?_
  change (TangleDiagram.unionAt x C (TangleDiagram.empty S)).numLegs x = m
  rw [numLegs_unionAt_self, ← C.numLegs_unit, show C.numLegs () = m from hC]
  rfl

/-- The term of degree `d` of the kernel has `d` legs at its colour. -/
theorem component_kernel_mem_legSpan {z : S} (hzx : z ≠ x) (hx : κ x = SiteKind.asterisk)
    (d : ℕ) :
    component (degreePart k κ) d (kernel k κ z x hzx hx) ∈ legSpan κ fun n => n x = d := by
  rw [component_kernel]
  refine Submodule.sum_mem _ fun p hp => ?_
  rw [mul_smul_comm]
  refine Submodule.smul_mem _ _ (mul_mem_legSpan
    (colourHom_mem_legSpan hx (component_wheelsElement_mem_legSpan p.1))
    (of_struts_mem_legSpan hzx p.2 (P := fun n => n x = p.2) ?_) ?_)
  · exact if_pos (Or.inr rfl)
  · intro m n hm hn
    rw [Pi.add_apply, hm, hn]
    exact Finset.mem_antidiagonal.mp hp

/-- **The pairing of struts with the kernel.** Gluing `n` struts at `x` to the term of degree
`d` of the kernel `Ω(x) · exp X` gives, for `d = 2 n`, the `n`-th power of the chord, placed on
the strand `z`, and zero otherwise. -/
theorem strutPairing_component_kernel {z : S} (hzx : z ≠ x) (hz : κ z = SiteKind.interval)
    (hx : κ x = SiteKind.asterisk) (n d : ℕ) :
    strutPairing κ x (Or.inl hx) n (component (degreePart k κ) d (kernel k κ z x hzx hx)) =
      if d = 2 * n then
        TangleSpace.placeAt k κ z hz (lineSymmetrization k (of k _ SmallDiagram.strut) ^ n)
      else 0 := by
  have hlt : ∀ e < 2 * n,
      strutPairing κ x (Or.inl hx) n (component (degreePart k κ) e (kernel k κ z x hzx hx))
          = 0 := by
    intro e he
    rw [strutPairing_apply, diffOp_eq_zero_of_mem_legSpan hx (strut_pow_mem_legSpan n)
      (component_kernel_mem_legSpan hzx hx e) (fun m hm => hm ▸ he), map_zero]
  have hle : (of k _ SmallDiagram.strut : OpenSpace k) ^ n
      ∈ legsLE k (fun _ : Unit => SiteKind.asterisk) () (2 * n) := by
    refine map_mem_of_mem_legSpan LinearMap.id _ (fun D hD => ?_) (strut_pow_mem_legSpan n)
    exact of_mem_legsLE k _ () D (le_of_eq hD)
  split_ifs with hd
  · subst hd
    rw [← lineSymmetrization_wheelingMap_strut_pow, strutPairing_apply]
    refine Eq.trans ?_ (sum_legFree_diffOp_component_kernel k κ hzx hz hx hle)
    refine (Finset.sum_eq_single _ (fun e he hne => hlt e ?_) ?_).symm
    · have := Finset.mem_range.mp he
      omega
    · exact fun h => absurd (Finset.self_mem_range_succ _) h
  · rcases lt_or_gt_of_ne hd with h | h
    · exact hlt d h
    · exact legFree_diffOp_component_kernel_eq_zero k κ hzx hx hle h

end SkeinStructure.LoopExpansion

end
