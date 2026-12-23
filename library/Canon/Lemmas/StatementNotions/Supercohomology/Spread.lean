import Canon.Lemmas.StatementNotions.Supercohomology.Operation
import Canon.Lemmas.StatementNotions.Supercohomology.Reduced

/-!
# Cocycles on pairs of vertices

A cocycle is taken at the first vertices of pairs of vertices, with the trivialisation of the twist
at the second ones.

## Main definitions

* `StatementNotions.Supersimplex.spread`: the cocycle on pairs of vertices.
-/

namespace StatementNotions

open Supercocycle Supersimplex

variable {ι κ : Type}

namespace Supersimplex

theorem isReduced_pullback {x : Supersimplex ι} (hx : x.IsReduced) (φ : κ → ι) :
    (pullback φ x).IsReduced := fun v => hx (φ ∘ v)

theorem pullback_withParity (φ : κ → ι) (γ : ι → ι → ZMod 2) (x : Supersimplex ι) :
    pullback φ (withParity γ x) = withParity (fun i j => γ (φ i) (φ j)) (pullback φ x) := rfl

theorem isReduced_withParity {x : Supersimplex ι} (hx : x.IsReduced) (γ : ι → ι → ZMod 2) :
    (withParity γ x).IsReduced := fun v => by
  rw [pullback_withParity, hx v, withParity_zeroWith, parity_withParity]

/-- A reduced cocycle is trivial on all tuples of vertices in which at most two vertices occur. -/
theorem IsReduced.pullback_eq {x : Supersimplex ι} (hx : x.IsReduced) {v : κ → ι}
    (hv : ∃ a b, ∀ i, v i = a ∨ v i = b) :
    pullback v x = zeroWith fun i j => x.parity (v i) (v j) := by
  classical
  obtain ⟨a, b, h⟩ := hv
  let s (i : κ) : Fin 2 := if v i = a then 0 else 1
  have hs : v = ![a, b] ∘ s := by
    funext i
    change v i = ![a, b] (if v i = a then 0 else 1)
    split_ifs with h'
    exacts [h', (h i).resolve_left h']
  refine (congrArg (pullback · x) hs).trans ((congrArg (pullback s) (hx ![a, b])).trans ?_)
  refine Supersimplex.ext (funext fun i => funext fun j => ?_) rfl rfl rfl
  exact congrArg₂ x.parity (congrFun hs i).symm (congrFun hs j).symm

theorem translate_zeroWith (p : ι → ZMod 2) (γ : ι → ι → ZMod 2) :
    translate p (zeroWith γ) = zeroWith fun a b => γ a b + (p a + p b) :=
  Supersimplex.ext rfl rfl rfl rfl

/-- A retwisted zero cocycle is a zero cocycle. -/
theorem retwist_zeroWith (r γ : ι → ι → ZMod 2) :
    retwist r (zeroWith γ) = zeroWith fun a b => γ a b + r a b := by
  ext a b c : 4
  · rfl
  · rfl
  · exact funext fun d => by simp [retwist, change, zeroWith, zero]
  · simp [retwist, change, retwistRoot, cross, zeroWith, zero, fermionCoboundary, lift, root]

/-- The translation of the trivialisation of a twist from the first vertices of pairs to the second
ones. -/
def spreadShift (γ : ι → ι → ZMod 2) (w : ι × ι) : ZMod 2 := γ w.1 w.2 + γ w.1 w.1

/-- The cocycle on pairs of vertices given by a cocycle at the first vertices, with the
trivialisation of its twist at the second ones. -/
noncomputable def spread (x : Supersimplex ι) : Supersimplex (ι × ι) :=
  translate (spreadShift x.parity)
    (retwist (fun w w' => x.parity w.1 w'.1 + x.parity w.2 w'.2 +
      (spreadShift x.parity w + spreadShift x.parity w')) (pullback Prod.fst x))

theorem parity_spread (x : Supersimplex ι) (w w' : ι × ι) :
    (spread x).parity w w' = x.parity w.2 w'.2 := by
  have h (a b c : ZMod 2) : a + (a + b + c) + c = b := by
    revert a b c
    decide
  exact h _ _ _

theorem spread_translate (p : ι → ZMod 2) (x : Supersimplex ι) :
    spread (translate p x) = translate (fun w => p w.2) (spread x) := by
  have h1 : spreadShift (translate p x).parity =
      fun w => spreadShift x.parity w + (p w.1 + p w.2) := by
    have h (a b c d : ZMod 2) : a + (c + d) + (b + (c + c)) = a + b + (c + d) := by
      revert a b c d
      decide
    exact funext fun w => h _ _ _ _
  have h2 : (fun w w' : ι × ι => (translate p x).parity w.1 w'.1 + (translate p x).parity w.2 w'.2 +
      (spreadShift (translate p x).parity w + spreadShift (translate p x).parity w')) =
      fun w w' => x.parity w.1 w'.1 + x.parity w.2 w'.2 +
        (spreadShift x.parity w + spreadShift x.parity w') := by
    have h (a b c d s t u v : ZMod 2) :
        a + (s + t) + (b + (u + v)) + (c + (s + u) + (d + (t + v))) = a + b + (c + d) := by
      revert a b c d s t u v
      decide
    rw [h1]
    exact funext fun w => funext fun w' => h _ _ _ _ _ _ _ _
  unfold spread
  rw [h2, h1]
  refine (congrArg _ (retwist_translate _ (fun w : ι × ι => p w.1) (pullback Prod.fst x))).trans ?_
  rw [← translate_add, ← translate_add]
  refine congrArg (translate · _) (funext fun w => ?_)
  have h (a b c : ZMod 2) : a + (b + c) + b = c + a := by
    revert a b c
    decide
  exact h _ _ _

theorem spread_diagonal (x : Supersimplex ι) : pullback (fun a => (a, a)) (spread x) = x := by
  have h (a b c : ZMod 2) : a + a + (b + b + (c + c)) = 0 := by
    revert a b c
    decide
  have h1 : pullback (fun a => (a, a)) (spread x) = translate (fun _ => 0) (retwist 0 x) :=
    congrArg₂ (fun p r => translate p (retwist r x))
      (funext fun a => CharTwo.add_self_eq_zero _) (funext fun a => funext fun b => h _ _ _)
  rw [h1, retwist_zero, translate_zero]

/-- The change of the layers of the first cocycle along a tuple of pairs of vertices. -/
noncomputable def spreadAlong (γ : ι → ι → ZMod 2) (w : κ → ι × ι) (z : Supersimplex κ) :
    Supersimplex κ :=
  translate (fun i => spreadShift γ (w i)) (retwist (fun i j => γ (w i).1 (w j).1 +
    γ (w i).2 (w j).2 + (spreadShift γ (w i) + spreadShift γ (w j))) z)

theorem pullback_spread (w : κ → ι × ι) (x : Supersimplex ι) :
    pullback w (spread x) = spreadAlong x.parity w (pullback (fun i => (w i).1) x) := rfl

/-- Where a cocycle is zero, so is the cocycle on pairs of vertices. -/
theorem pullback_spread_eq_zeroWith {x : Supersimplex ι} {w : κ → ι × ι} {γ : κ → κ → ZMod 2}
    (h : pullback (fun i => (w i).1) x = zeroWith γ) :
    pullback w (spread x) = zeroWith fun i j => x.parity (w i).2 (w j).2 := by
  have h1 := pullback_spread w x
  have h2 := congrArg parity h1
  rw [h, spreadAlong, retwist_zeroWith, translate_zeroWith] at h1 h2
  refine h1.trans (congrArg zeroWith (h2.symm.trans ?_))
  exact funext fun i => funext fun j => parity_spread x _ _

theorem isReduced_spread {x : Supersimplex ι} (hx : x.IsReduced) : (spread x).IsReduced := fun v =>
  (pullback_spread_eq_zeroWith (hx (Prod.fst ∘ v))).trans (congrArg zeroWith
    (funext fun _ => funext fun _ => (parity_spread x _ _).symm))

end Supersimplex

end StatementNotions
