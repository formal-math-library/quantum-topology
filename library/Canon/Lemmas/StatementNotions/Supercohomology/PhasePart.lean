import Canon.Lemmas.FurtherProofs.EmergentFermions.Cocycle.Classes

/-!
# Supercohomology classes that consist of phases

A class of `SH⁴(BG)` is zero exactly when its cocycle is a coboundary: that of a cochain of degree
one for the Majorana layer, of one of degree two for the fermion layer and of one of degree three
for the phases.  For a class of phases alone the second of these is a cocycle `k`, and it changes
the phases by the signs `(-1) ^ ((t + k) ∪ k)`, where `t` is the twist.  So the twisted differential
from degree two is `k ↦ (-1) ^ (t ∪ k + k ∪ k)`.

## Main results

* `StatementNotions.cls_eq_zero_iff`: when a class is zero.
* `StatementNotions.cls_eq_zero_iff_of_phase`: when a class of phases alone is zero.
-/

open CategoryTheory Opposite HigherFusion FurtherProofs.EmergentFermions

namespace StatementNotions

open Supercocycle Supersimplex

/-- The zero cocycle is neutral on the left. -/
theorem stack_zeroWith_left {ι : Type} {γ : ι → ι → ZMod 2} (x : Supersimplex ι)
    (h : x.parity = (zeroWith γ).parity) : stack (zeroWith γ) x h = x := by
  refine Supersimplex.ext h.symm ?_ ?_ ?_
  · funext a b c
    simp [stack, zeroWith, zero]
  · funext a b c d
    simp [stack, zeroWith, zero, cupOne]
  · funext a b c d e
    simp [stack, zeroWith, zero, stackRoot, stackExponent, stackSign, cross, cupOne,
      fermionCoboundary, lift_zero, root_zero]

variable {S : FiniteSupergroup.{0}} {γ : S.carrier → S.carrier → ZMod 2}

/-- The coboundary of a cochain of degree one has the class zero. -/
theorem cls_boundary {s : S.carrier → S.carrier → ZMod 2}
    (hγ : ∀ p q g a b, γ (move S p g a) (move S q g b) = γ a b + (p + q))
    (hs : ∀ p q g a b, s (move S p g a) (move S q g b) = s a b) :
    (IsInvariant.boundary hγ hs).cls = 0 := by
  have h0 : IsInvariant (move S) (boundary γ 0) := .boundary hγ fun _ _ _ _ _ => rfl
  have h := (h0.cls_stack (.boundary hγ hs) rfl).symm.trans (h0.cls_stack_boundary hs)
  exact add_left_cancel (h.trans (add_zero _).symm)

/-- **The zero class of `SH⁴(BG)`** is the class of the coboundaries. -/
theorem cls_eq_zero_iff (hS : S.IsFermionic) (x : GroupCocycle S γ) :
    (x.cls : supercohomologyFour.obj (op (classifyingSuperspace S))) = 0 ↔
      ∃ (s : S.carrier → S.carrier → ZMod 2) (k : S.carrier → S.carrier → S.carrier → ZMod 2)
        (F : S.carrier → S.carrier → S.carrier → S.carrier → ℂˣ),
        (IsBasic fun v : Fin 2 → S.carrier => s (v 0) (v 1)) ∧
        (IsBasic fun v : Fin 3 → S.carrier => k (v 0) (v 1) (v 2)) ∧
        (IsBasic fun v : Fin 4 → S.carrier => F (v 0) (v 1) (v 2) (v 3)) ∧
        x.val = rephase F (gauge k 0 (boundary γ s)) := by
  constructor
  · intro h
    let o : GroupCocycle S γ :=
      { val := boundary γ 0
        parity_eq := rfl
        pullback_shift := (IsInvariant.boundary x.parity_move fun _ _ _ _ _ => rfl).pullback_act
        isNormalised := .boundary x.parity_self fun _ => rfl }
    obtain ⟨X, hX⟩ := GroupCocycle.exists_isHomotopy_of_cls_eq (y := o) hS
      (h.trans (cls_boundary x.parity_move fun _ _ _ _ _ => rfl).symm)
    obtain ⟨s, k, F, y₂, y₃, ⟨hs, -, h2⟩, ⟨hk, -, h3⟩, hF, -, h4⟩ := exists_steps_of_isHomotopy hX
    refine ⟨s, k, F, hs, hk, hF, ?_⟩
    rw [h4, h3, h2]
    congr 2
    change stack (boundary γ 0) (boundary γ s) _ = _
    simp only [boundary_zero]
    exact stack_zeroWith_left _ _
  · rintro ⟨s, k, F, hs, hk, hF, h⟩
    have key {u : Supersimplex S.carrier} (hu : IsInvariant (move S) u) (e : x.val = u) :
        x.cls = hu.cls := by
      subst e
      rfl
    have hs' (p q g a b) : s (move S p g a) (move S q g b) = s a b := hs ![p, q] g ![a, b]
    have hb := IsInvariant.boundary x.parity_move hs'
    have hk' (p q r g a b c) : k (move S p g a) (move S q g b) (move S r g c) = k a b c :=
      hk ![p, q, r] g ![a, b, c]
    have hF' (p q r s g a b c d) :
        F (move S p g a) (move S q g b) (move S r g c) (move S s g d) = F a b c d :=
      hF ![p, q, r, s] g ![a, b, c, d]
    exact (key ((hb.gauge hk').rephase hF') h).trans (((hb.gauge hk').cls_rephase hF').trans
      ((hb.cls_gauge hk').trans (cls_boundary x.parity_move hs')))

/-- **A class of phases alone.**  If `G` has no homomorphism to `ℤ/2` that is trivial on `ε`, apart
from the trivial one, such a class is zero exactly when up to a coboundary its phases are the signs
`(-1) ^ ((t + k) ∪ k)` of a cocycle `k` of degree two. -/
theorem cls_eq_zero_iff_of_phase (hS : S.IsFermionic) {x : GroupCocycle S γ}
    (hx : x.val.majorana = 0) (hx' : x.val.fermion = 0)
    (h1 : ∀ s : S.carrier → S.carrier → ZMod 2,
      (IsBasic fun v : Fin 2 → S.carrier => s (v 0) (v 1)) → twist s = 0 → s = 0) :
    (x.cls : supercohomologyFour.obj (op (classifyingSuperspace S))) = 0 ↔
      ∃ (k : S.carrier → S.carrier → S.carrier → ZMod 2)
        (F : S.carrier → S.carrier → S.carrier → S.carrier → ℂˣ),
        (IsBasic fun v : Fin 3 → S.carrier => k (v 0) (v 1) (v 2)) ∧ coboundaryTwo k = 0 ∧
        (IsBasic fun v : Fin 4 → S.carrier => F (v 0) (v 1) (v 2) (v 3)) ∧
        ∀ a b c d e, x.val.phase a b c d e =
          (-1) ^ ((twist γ a b c + k a b c) * k c d e).val *
            (F b c d e / F a c d e * F a b d e / F a b c e * F a b c d) := by
  have hval {k : S.carrier → S.carrier → S.carrier → ZMod 2} (hk : coboundaryTwo k = 0)
      (F : S.carrier → S.carrier → S.carrier → S.carrier → ℂˣ) (a b c d e : S.carrier) :
      (rephase F (gauge k 0 (boundary γ 0))).phase a b c d e =
        (-1) ^ ((twist γ a b c + k a b c) * k c d e).val *
          (F b c d e / F a c d e * F a b d e / F a b c e * F a b c d) := by
    rw [neg_one_pow_val, boundary_zero]
    simp [rephase, Supersimplex.gauge, change, zeroWith, zero, gaugeSign, hk, cross,
      fermionCoboundary]
  rw [cls_eq_zero_iff hS]
  constructor
  · rintro ⟨s, k, F, hs, hk, hF, h⟩
    have h2 : twist s = 0 := by
      rw [← hx, h]
      rfl
    obtain rfl := h1 s hs h2
    have h3 : coboundaryTwo k = 0 := by
      funext a b c d
      have h3 := congrArg (fun u => u.fermion a b c d) h
      change x.val.fermion a b c d = (boundary γ 0).fermion a b c d + coboundaryTwo k a b c d at h3
      rw [hx', boundary_zero] at h3
      exact (zero_add _).symm.trans h3.symm
    exact ⟨k, F, hk, h3, hF, fun a b c d e => (congrArg (fun u => u.phase a b c d e) h).trans
      (hval h3 F a b c d e)⟩
  · rintro ⟨k, F, hk, hk', hF, h⟩
    refine ⟨0, k, F, fun _ _ _ => rfl, hk, hF, Supersimplex.ext x.parity_eq ?_ ?_ ?_⟩
    · rw [hx]
      rfl
    · rw [hx', boundary_zero]
      exact hk'.symm.trans (zero_add _).symm
    · funext a b c d e
      exact (h a b c d e).trans (hval hk' F a b c d e).symm

end StatementNotions
