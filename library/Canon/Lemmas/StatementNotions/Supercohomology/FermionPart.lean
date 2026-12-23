import Canon.Lemmas.FurtherProofs.EmergentFermions.Cocycle.Classes

/-!
# The fermion layer of a supercohomology class

The classes of `SH⁴(BG)` without a Majorana layer, modulo those that consist of phases alone, are
given by their fermion layer, and this is determined exactly up to coboundaries and up to products
`t ∪ s` of the twist `t` with cocycles `s` of degree one.  So the twisted differential from degree
one is `s ↦ t ∪ s`.

## Main results

* `StatementNotions.exists_cls_eq_add_iff`: when two classes have the same fermion layer.
-/

open CategoryTheory Opposite HigherFusion FurtherProofs.EmergentFermions

namespace StatementNotions

open Supercocycle Supersimplex

/-- Cocycles with the same fermion layer and no Majorana layer differ by phases. -/
theorem exists_stack_eq {ι : Type} {x y : Supersimplex ι} (hp : y.parity = x.parity)
    (hx : x.majorana = 0) (hy : y.majorana = 0) (h : y.fermion = x.fermion) :
    ∃ (z : Supersimplex ι) (hz : z.parity = x.parity), z.majorana = 0 ∧ z.fermion = 0 ∧
      (∀ a b c d e, z.phase a b c d e = y.phase a b c d e / x.phase a b c d e) ∧
        stack x z hz = y := by
  refine ⟨{
    parity := x.parity
    twistCocycle := _
    twist_coboundary := twist_closed _
    twistCocycle_eq := rfl
    majorana := 0
    fermion := 0
    phase := fun a b c d e => y.phase a b c d e / x.phase a b c d e
    majorana_coboundary := fun _ _ _ _ => rfl
    fermion_coboundary := fun a b c d e => by simp [fermionCoboundary]
    phase_coboundary := fun a b c d e f => ?_ }, rfl, rfl, rfl, fun _ _ _ _ _ => rfl, ?_⟩
  · have h1 := x.coboundary_phase a b c d e f
    have h2 := y.coboundary_phase a b c d e f
    rw [hx] at h1
    rw [hy, hp, h, ← h1] at h2
    have h3 : phaseCoboundary (twist x.parity) 0 (fermionCoboundary (twist x.parity) 0)
        a b c d e f = 1 := by
      simp [phaseCoboundary, fermionCoboundary, cupOneSelf, cupTwo]
    rw [h3, ← div_eq_one.2 h2]
    refine Additive.ofMul.injective ?_
    simp only [ofMul_mul, ofMul_div]
    abel
  · refine Supersimplex.ext hp.symm ?_ ?_ ?_
    · funext a b c
      simp [stack, hx, hy]
    · funext a b c d
      simp [stack, hx, h, cupOne]
    · funext a b c d e
      simp [stack, hx, stackRoot, stackExponent, stackSign, cross, cupOne, lift_zero, root_zero]

variable {S : FiniteSupergroup.{0}} {γ : S.carrier → S.carrier → ZMod 2}

/-- **The fermion layer of a class of `SH⁴(BG)`.**  Two classes without a Majorana layer differ by
a class of phases alone exactly when their fermion layers differ by a coboundary and a product of
the twist with a cocycle of degree one. -/
theorem exists_cls_eq_add_iff (hS : S.IsFermionic) {x y : GroupCocycle S γ}
    (hx : x.val.majorana = 0) (hy : y.val.majorana = 0) :
    (∃ z : GroupCocycle S γ, z.val.majorana = 0 ∧ z.val.fermion = 0 ∧
      (y.cls : supercohomologyFour.obj (op (classifyingSuperspace S))) = x.cls + z.cls) ↔
      ∃ (s : S.carrier → S.carrier → ZMod 2) (k : S.carrier → S.carrier → S.carrier → ZMod 2),
        (IsBasic fun v : Fin 2 → S.carrier => s (v 0) (v 1)) ∧ twist s = 0 ∧
        (IsBasic fun v : Fin 3 → S.carrier => k (v 0) (v 1) (v 2)) ∧
        (∀ a b, k a a b = 0 ∧ k a b b = 0) ∧ ∀ a b c d, y.val.fermion a b c d =
          x.val.fermion a b c d + twist γ a b c * s c d + coboundaryTwo k a b c d := by
  have hp : y.val.parity = x.val.parity := y.parity_eq.trans x.parity_eq.symm
  constructor
  · rintro ⟨z, hz, hz', h⟩
    have hzx : z.val.parity = x.val.parity := z.parity_eq.trans x.parity_eq.symm
    let w : GroupCocycle S γ :=
      { val := stack x.val z.val hzx
        parity_eq := x.parity_eq
        pullback_shift := (x.isInvariant.stack z.isInvariant hzx).pullback_act
        isNormalised := x.isNormalised.stack z.isNormalised hzx }
    have hw : w.cls = y.cls := (x.isInvariant.cls_stack z.isInvariant hzx).trans h.symm
    obtain ⟨X, hX⟩ := GroupCocycle.exists_isHomotopy_of_cls_eq hS hw
    obtain ⟨s, k, F, y₂, y₃, ⟨hs, hs', h2⟩, ⟨hk, hk', h3⟩, -, -, h4⟩ :=
      exists_steps_of_isHomotopy hX
    have h5 : w.val = rephase F (gauge k 0 (stack y.val (boundary y.val.parity s) rfl)) := by
      rw [h4, h3, h2]
    have h6 : twist s = 0 := by
      funext a b c
      have h6 := congrArg (fun u => u.majorana a b c) h5
      change x.val.majorana a b c + z.val.majorana a b c =
        y.val.majorana a b c + twist s a b c at h6
      simpa [hx, hy, hz] using h6.symm
    refine ⟨s, k, hs, h6, hk, hk', fun a b c d => ?_⟩
    have h7 := congrArg (fun u => u.fermion a b c d) h5
    change x.val.fermion a b c d + z.val.fermion a b c d +
        cupOne z.val.majorana x.val.majorana a b c d =
      y.val.fermion a b c d + (twist y.val.parity a b c + twist s a b c) * s c d +
        cupOne (twist s) y.val.majorana a b c d + coboundaryTwo k a b c d at h7
    have h8 : (2 : ZMod 2) = 0 := rfl
    simp only [hx, hy, hz, hz', h6, y.parity_eq, cupOne, Pi.zero_apply, mul_zero, add_zero] at h7
    linear_combination -h7 - (twist γ a b c * s c d + coboundaryTwo k a b c d) * h8
  · rintro ⟨s, k, hs, hs', hk, hk', h⟩
    have hs0 (a : S.carrier) : s a a = 0 := by
      have h1 : s a a + s a a + s a a = 0 := congrFun (congrFun (congrFun hs' a) a) a
      simpa [CharTwo.add_self_eq_zero] using h1
    have hs1 (p q g a b) : s (move S p g a) (move S q g b) = s a b := hs ![p, q] g ![a, b]
    have hi := x.isInvariant.stack (.boundary x.isInvariant.parity hs1) rfl
    have hk1 (p q r g a b c) : k (move S p g a) (move S q g b) (move S r g c) = k a b c :=
      hk ![p, q, r] g ![a, b, c]
    let w : GroupCocycle S γ :=
      { val := gauge k 0 (stack x.val (boundary x.val.parity s) rfl)
        parity_eq := x.parity_eq
        pullback_shift := (hi.gauge hk1).pullback_act
        isNormalised := (x.isNormalised.stack (.boundary x.isNormalised.parity hs0) rfl).gauge hk' }
    have hw : w.cls = x.cls := (hi.cls_gauge hk1).trans (x.isInvariant.cls_stack_boundary hs1)
    have hpw : y.val.parity = w.val.parity := hp
    obtain ⟨z, hz, h1, h2, h3, h4⟩ := exists_stack_eq hpw (x := w.val) (by
      funext a b c
      change x.val.majorana a b c + twist s a b c = 0
      simp [hx, hs']) hy (by
      funext a b c d
      rw [h]
      change _ = x.val.fermion a b c d + (twist x.val.parity a b c + twist s a b c) * s c d +
        cupOne (twist s) x.val.majorana a b c d + coboundaryTwo k a b c d
      simp [hx, hs', x.parity_eq, cupOne])
    have h5 {κ : Type} (v : κ → S.carrier) (p : κ → ZMod 2) (g : S.carrier) :
        pullback (shift S p g v) z = translate p (pullback v z) := by
      have e1 := w.pullback_shift v p g
      have e2 := y.pullback_shift v p g
      refine Supersimplex.ext (funext fun a => funext fun b => ?_)
        (funext fun a => funext fun b => funext fun c => ?_)
        (funext fun a => funext fun b => funext fun c => funext fun d => ?_)
        (funext fun a => funext fun b => funext fun c => funext fun d => funext fun e => ?_)
      · change z.parity _ _ = z.parity _ _ + _
        rw [hz]
        exact congrArg (fun u => u.parity a b) e1
      · change z.majorana _ _ _ = z.majorana _ _ _
        rw [h1]
        rfl
      · change z.fermion _ _ _ _ = z.fermion _ _ _ _
        rw [h2]
        rfl
      · change z.phase _ _ _ _ _ = z.phase _ _ _ _ _
        rw [h3, h3]
        exact congrArg₂ (· / ·) (congrArg (fun u => u.phase a b c d e) e2)
          (congrArg (fun u => u.phase a b c d e) e1)
    let z' : GroupCocycle S γ :=
      { val := z
        parity_eq := hz.trans w.parity_eq
        pullback_shift := h5
        isNormalised :=
          { parity := hz ▸ w.isNormalised.parity
            majorana := fun a b => by simp [h1]
            fermion := fun a b c => by simp [h2]
            phase := fun a b c d => by simp [h3, y.isNormalised.phase, w.isNormalised.phase] } }
    have key {u : Supersimplex S.carrier} (hu : IsInvariant (move S) u) (e : y.val = u) :
        y.cls = hu.cls := by
      subst e
      rfl
    exact ⟨z', h1, h2, (key (w.isInvariant.stack z'.isInvariant hz) h4.symm).trans
      ((w.isInvariant.cls_stack z'.isInvariant hz).trans (congrArg (· + z'.cls) hw))⟩

end StatementNotions
