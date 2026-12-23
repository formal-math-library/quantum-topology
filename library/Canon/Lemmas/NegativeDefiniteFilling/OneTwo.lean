/-
Cobordisms of one- and two-handles from single knots and cancelling knots.
-/
import Canon.Lemmas.Bordism.UpsideDown
import Canon.Lemmas.NegativeDefiniteFilling.Assembly
import Canon.Lemmas.NegativeDefiniteFilling.SpinC.ConjugateSquare

/-!
# One- and two-handles from single knots

The inequality of correction terms passes to composites.  It passes back to the first factor when
the second *attains* it: over every `Spin^c` structure of its incoming end some structure gives
`4 d' ≤ 4 d + c₁² + b₂`, as surgery on a knot with a very negative framing does at an extreme
structure.  Attaching such knots along the cores of the one-handles of a negative definite
cobordism cancels them, and the two-handles are attached one at a time.

A single knot changes the order of the first homology.  When it raises it, this is the
inequality read from the surgery triangle; when it lowers it, the dual knot upside down raises it.
When it keeps it, a meridian with a very negative framing attains, and in the other order both
knots change it.  So no map of one-handles and no composition law of maps is used.

## Main definitions

* `FloerAnalysis.HasTwoHandles W k`: an adapted Morse function has `k` critical points, of
  index two.
* `FloerAnalysis.AttainsCorrectionTerm W`: over every structure of the incoming end the opposite
  inequality holds for some structure.
* `FloerAnalysis.HasSpinCuts W₁ W₂ W`, `FloerAnalysis.HasSpinGluings W₁ W₂ W`: structures of `W`
  cut to, and are glued from, structures of `W₁` and `W₂`, with `c₁²` and `b₂` additive.

## Main results

* `FloerAnalysis.RaisesCorrectionTerm.trans`, `FloerAnalysis.RaisesCorrectionTerm.of_trans`,
  `FloerAnalysis.AttainsCorrectionTerm.trans`.
* `FloerAnalysis.raisesCorrectionTerm_of_upsideDown`: turning upside down.
* `FloerAnalysis.raisesCorrectionTerm_single`: one knot, by the change of the order.
* `FloerAnalysis.raisesCorrectionTerm_oneTwo_of_single`: the input `honeTwo` of
  `FloerAnalysis.chernSquare_add_le_of_inputs` from single knots.
-/

open scoped Manifold ContDiff
open AlgebraicTopology

noncomputable section

namespace FloerAnalysis

variable {A B C : BordismB.ClosedOrientedManifold 3}

/-- The bordism has an adapted Morse function with exactly `k` critical points, all of index two:
it is made of `k` two-handles. -/
def HasTwoHandles (W : BordismB A B) (k : ℕ) : Prop :=
  ∃ F : BordismB.AdaptedMorseFunction W,
    (∀ x, Manifold.IsCriticalPoint (𝓡∂ 4) F.toFun x →
      Manifold.morseIndexB (𝓡∂ 4) F.toFun x = 2) ∧
    {x | Manifold.IsCriticalPoint (𝓡∂ 4) F.toFun x}.ncard = k

/-- Over every `Spin^c` structure of the incoming end some structure of the bordism has the
correction term of the outgoing end at most that of the incoming one plus `(c₁² + b₂) / 4`. -/
def AttainsCorrectionTerm (W : BordismB A B) : Prop :=
  ∀ t : Manifold.VectorFieldClass (𝓡 3) A.carrier,
    ∃ (s : SpinCStructure W.orientation) (t' : Manifold.VectorFieldClass (𝓡 3) B.carrier) (q : ℚ),
      RestrictsTo A.orientation (fun x => W.inCollar (0, x)) s t ∧
      RestrictsTo B.orientation (fun x => W.outCollar (0, x)) s t' ∧
      IsChernSquare W.orientation s q ∧
      ∀ d d', IsCorrectionTermModTwo A.orientation t d →
        IsCorrectionTermModTwo B.orientation t' d' →
          4 * d' ≤ 4 * d + q + Module.finrank ℤ (singularCohomologyB ℤ W.carrier ℤ 2)

/-- Structures of `W₁` and `W₂` with one restriction to the middle give a structure of `W` whose
square is the sum, and the second Betti numbers add. -/
def HasSpinGluings (W₁ : BordismB A B) (W₂ : BordismB B C) (W : BordismB A C) : Prop :=
  Module.finrank ℤ (singularCohomologyB ℤ W.carrier ℤ 2) =
      Module.finrank ℤ (singularCohomologyB ℤ W₁.carrier ℤ 2) +
        Module.finrank ℤ (singularCohomologyB ℤ W₂.carrier ℤ 2) ∧
    ∀ (s₁ : SpinCStructure W₁.orientation) (s₂ : SpinCStructure W₂.orientation) t t' t'' q₁ q₂,
      RestrictsTo A.orientation (fun x => W₁.inCollar (0, x)) s₁ t →
      RestrictsTo B.orientation (fun x => W₁.outCollar (0, x)) s₁ t' →
      RestrictsTo B.orientation (fun x => W₂.inCollar (0, x)) s₂ t' →
      RestrictsTo C.orientation (fun x => W₂.outCollar (0, x)) s₂ t'' →
      IsChernSquare W₁.orientation s₁ q₁ → IsChernSquare W₂.orientation s₂ q₂ →
        ∃ s : SpinCStructure W.orientation,
          RestrictsTo A.orientation (fun x => W.inCollar (0, x)) s t ∧
          RestrictsTo C.orientation (fun x => W.outCollar (0, x)) s t'' ∧
          IsChernSquare W.orientation s (q₁ + q₂)

/-- Every structure of `W` comes from structures of `W₁` and `W₂` with one restriction to the
middle and with the sum of squares, and the second Betti numbers add. -/
def HasSpinCuts (W₁ : BordismB A B) (W₂ : BordismB B C) (W : BordismB A C) : Prop :=
  Module.finrank ℤ (singularCohomologyB ℤ W.carrier ℤ 2) =
      Module.finrank ℤ (singularCohomologyB ℤ W₁.carrier ℤ 2) +
        Module.finrank ℤ (singularCohomologyB ℤ W₂.carrier ℤ 2) ∧
    ∀ (s : SpinCStructure W.orientation) t t'' q,
      RestrictsTo A.orientation (fun x => W.inCollar (0, x)) s t →
      RestrictsTo C.orientation (fun x => W.outCollar (0, x)) s t'' →
      IsChernSquare W.orientation s q →
        ∃ (s₁ : SpinCStructure W₁.orientation) (s₂ : SpinCStructure W₂.orientation)
          (t' : Manifold.VectorFieldClass (𝓡 3) B.carrier) (q₁ q₂ : ℚ),
          RestrictsTo A.orientation (fun x => W₁.inCollar (0, x)) s₁ t ∧
          RestrictsTo B.orientation (fun x => W₁.outCollar (0, x)) s₁ t' ∧
          RestrictsTo B.orientation (fun x => W₂.inCollar (0, x)) s₂ t' ∧
          RestrictsTo C.orientation (fun x => W₂.outCollar (0, x)) s₂ t'' ∧
          IsChernSquare W₁.orientation s₁ q₁ ∧ IsChernSquare W₂.orientation s₂ q₂ ∧ q = q₁ + q₂

/-- The inequality passes to composites. -/
theorem RaisesCorrectionTerm.trans {W₁ : BordismB A B} {W₂ : BordismB B C} {W : BordismB A C}
    (h₁ : RaisesCorrectionTerm W₁) (h₂ : RaisesCorrectionTerm W₂) (hcut : HasSpinCuts W₁ W₂ W)
    (hB : ∀ t, ∃ d, IsCorrectionTermModTwo B.orientation t d) : RaisesCorrectionTerm W := by
  intro s t t'' hin hout d d'' q hd hd'' hq
  obtain ⟨s₁, s₂, t', q₁, q₂, ha, hb₁, hb₂, hc, hq₁, hq₂, rfl⟩ := hcut.2 s t t'' q hin hout hq
  obtain ⟨d', hd'⟩ := hB t'
  have e₁ := h₁ s₁ t t' ha hb₁ d d' q₁ hd hd' hq₁
  have e₂ := h₂ s₂ t' t'' hb₂ hc d' d'' q₂ hd' hd'' hq₂
  rw [hcut.1]
  push_cast
  linarith

/-- The inequality passes back to the first factor when the second attains it. -/
theorem RaisesCorrectionTerm.of_trans {W₁ : BordismB A B} {W₂ : BordismB B C}
    {W : BordismB A C} (h : RaisesCorrectionTerm W) (h₂ : AttainsCorrectionTerm W₂)
    (hglue : HasSpinGluings W₁ W₂ W)
    (hC : ∀ t, ∃ d, IsCorrectionTermModTwo C.orientation t d) : RaisesCorrectionTerm W₁ := by
  intro s₁ t t' hin hout d d' q₁ hd hd' hq₁
  obtain ⟨s₂, t'', q₂, hb₂, hc, hq₂, hle⟩ := h₂ t'
  obtain ⟨d'', hd''⟩ := hC t''
  obtain ⟨s, hs, hs', hq⟩ := hglue.2 s₁ s₂ t t' t'' q₁ q₂ hin hout hb₂ hc hq₁ hq₂
  have e := h s t t'' hs hs' d d'' (q₁ + q₂) hd hd'' hq
  have e₂ := hle d' d'' hd' hd''
  rw [hglue.1] at e
  push_cast at e
  linarith

/-- Composites of cobordisms that attain attain, so several cancelling knots are attached one at a
time. -/
theorem AttainsCorrectionTerm.trans {W₁ : BordismB A B} {W₂ : BordismB B C} {W : BordismB A C}
    (h₁ : AttainsCorrectionTerm W₁) (h₂ : AttainsCorrectionTerm W₂)
    (hglue : HasSpinGluings W₁ W₂ W)
    (hB : ∀ t, ∃ d, IsCorrectionTermModTwo B.orientation t d) : AttainsCorrectionTerm W := by
  intro t
  obtain ⟨s₁, t', q₁, ha, hb₁, hq₁, hle₁⟩ := h₁ t
  obtain ⟨s₂, t'', q₂, hb₂, hc, hq₂, hle₂⟩ := h₂ t'
  obtain ⟨s, hs, hs', hq⟩ := hglue.2 s₁ s₂ t t' t'' q₁ q₂ ha hb₁ hb₂ hc hq₁ hq₂
  refine ⟨s, t'', q₁ + q₂, hs, hs', hq, fun d d'' hd hd'' => ?_⟩
  obtain ⟨d', hd'⟩ := hB t'
  have e₁ := hle₁ d d' hd hd'
  have e₂ := hle₂ d' d'' hd' hd''
  rw [hglue.1]
  push_cast
  linarith

/-- Two-handles are two-handles upside down. -/
theorem hasTwoHandles_upsideDown {W : BordismB A B} {k : ℕ} (h : HasTwoHandles W k) :
    HasTwoHandles W.upsideDown k := by
  obtain ⟨F, hF, hk⟩ := h
  have e : ∀ x, Manifold.IsCriticalPoint (𝓡∂ 4) F.upsideDown.toFun x ↔
      Manifold.IsCriticalPoint (𝓡∂ 4) F.toFun x := fun x => Manifold.isCriticalPoint_const_sub_iff 1
  refine ⟨F.upsideDown, fun x hx => ?_, ?_⟩
  · have hadd : Manifold.morseIndexB (𝓡∂ 4) F.upsideDown.toFun x +
        Manifold.morseIndexB (𝓡∂ 4) F.toFun x = 4 := F.morseIndexB_upsideDown_add ((e x).1 hx)
    have := hF x ((e x).1 hx)
    omega
  · rw [← hk]
    exact congrArg Set.ncard (Set.ext e)

/-- If `d(-Y) = -d(Y)`, a bordism raises correction terms when it does so upside down. -/
theorem raisesCorrectionTerm_of_upsideDown {W : BordismB A B}
    (hA : Manifold3.IsRationalHomologySphere (𝓡 3) A.carrier)
    (hB : Manifold3.IsRationalHomologySphere (𝓡 3) B.carrier)
    (hneg : ∀ (M : BordismB.ClosedOrientedManifold 3)
      (t : Manifold.VectorFieldClass (𝓡 3) M.carrier) (d : ℚ),
      Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier →
      IsCorrectionTermModTwo M.orientation t d → IsCorrectionTermModTwo (-M.orientation) t (-d))
    (h : RaisesCorrectionTerm W.upsideDown) : RaisesCorrectionTerm W := by
  intro s t t' hin hout d d' q hd hd' hq
  have e := h s.conjugate t' t hout.conjugate hin.conjugate
    (-d') (-d) q (hneg B t' d' hB hd') (hneg A t d hA hd) hq.conjugate
  change 4 * -d' + q + (Module.finrank ℤ (singularCohomologyB ℤ W.carrier ℤ 2) : ℚ) ≤ 4 * -d at e
  linarith

variable (ord : BordismB.ClosedOrientedManifold 3 → ℕ) (hrev : ∀ M, ord M.reverse = ord M)
  (hdef : ∀ (M : BordismB.ClosedOrientedManifold 3) (t : Manifold.VectorFieldClass (𝓡 3) M.carrier),
    Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier →
      ∃ d, IsCorrectionTermModTwo M.orientation t d)
  (hneg : ∀ (M : BordismB.ClosedOrientedManifold 3)
    (t : Manifold.VectorFieldClass (𝓡 3) M.carrier) (d : ℚ),
    Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier →
    IsCorrectionTermModTwo M.orientation t d → IsCorrectionTermModTwo (-M.orientation) t (-d))
  (hrise : ∀ (M N : BordismB.ClosedOrientedManifold 3) (W : BordismB M N),
    Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier →
    Manifold3.IsRationalHomologySphere (𝓡 3) N.carrier →
    IsNegativeDefinite W.orientation → HasTwoHandles W 1 → ord M < ord N → RaisesCorrectionTerm W)
  (hkeep : ∀ (M N : BordismB.ClosedOrientedManifold 3) (W : BordismB M N),
    Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier →
    Manifold3.IsRationalHomologySphere (𝓡 3) N.carrier →
    IsNegativeDefinite W.orientation → HasTwoHandles W 1 → ord N = ord M →
    ∃ (M' N' : BordismB.ClosedOrientedManifold 3) (V : BordismB N N') (U : BordismB M N')
      (U₁ : BordismB M M') (U₂ : BordismB M' N'),
      Manifold3.IsRationalHomologySphere (𝓡 3) M'.carrier ∧
      Manifold3.IsRationalHomologySphere (𝓡 3) N'.carrier ∧
      AttainsCorrectionTerm V ∧ HasSpinGluings W V U ∧ HasSpinCuts U₁ U₂ U ∧
      IsNegativeDefinite U₁.orientation ∧ HasTwoHandles U₁ 1 ∧ ord M' ≠ ord M ∧
      IsNegativeDefinite U₂.orientation ∧ HasTwoHandles U₂ 1 ∧ ord N' ≠ ord M')

include hrev hdef hneg hrise hkeep

/-- **A single knot.**  With knots that raise the order, and with meridians that attain where it
is kept, every negative definite two-handle between rational homology spheres raises correction
terms. -/
theorem raisesCorrectionTerm_single {M N : BordismB.ClosedOrientedManifold 3} (W : BordismB M N)
    (hM : Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier)
    (hN : Manifold3.IsRationalHomologySphere (𝓡 3) N.carrier)
    (hW : IsNegativeDefinite W.orientation) (h1 : HasTwoHandles W 1) :
    RaisesCorrectionTerm W := by
  have strict : ∀ {M N : BordismB.ClosedOrientedManifold 3} (W : BordismB M N),
      Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier →
      Manifold3.IsRationalHomologySphere (𝓡 3) N.carrier →
      IsNegativeDefinite W.orientation → HasTwoHandles W 1 → ord M ≠ ord N →
        RaisesCorrectionTerm W := by
    intro M N W hM hN hW h1 hne
    rcases hne.lt_or_gt with h | h
    · exact hrise M N W hM hN hW h1 h
    · exact raisesCorrectionTerm_of_upsideDown hM hN hneg
        (hrise N.reverse M.reverse W.upsideDown hN hM hW (hasTwoHandles_upsideDown h1)
          (by rwa [hrev, hrev]))
  by_cases he : ord N = ord M
  · obtain ⟨M', N', V, U, U₁, U₂, hM', hN', hV, hglue, hcut, hn₁, ht₁, ho₁, hn₂, ht₂, ho₂⟩ :=
      hkeep M N W hM hN hW h1 he
    exact ((strict U₁ hM hM' hn₁ ht₁ ho₁.symm).trans (strict U₂ hM' hN' hn₂ ht₂ ho₂.symm) hcut
      fun t => hdef M' t hM').of_trans hV hglue fun t => hdef N' t hN'
  · exact strict W hM hN hW h1 (Ne.symm he)

variable
  (hfirst : ∀ (k : ℕ) (M N : BordismB.ClosedOrientedManifold 3) (W : BordismB M N),
    Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier →
    Manifold3.IsRationalHomologySphere (𝓡 3) N.carrier →
    IsNegativeDefinite W.orientation → HasTwoHandles W (k + 2) →
    ∃ (L : BordismB.ClosedOrientedManifold 3) (W₁ : BordismB M L) (W₂ : BordismB L N),
      Manifold3.IsRationalHomologySphere (𝓡 3) L.carrier ∧
      IsNegativeDefinite W₁.orientation ∧ HasTwoHandles W₁ 1 ∧
      IsNegativeDefinite W₂.orientation ∧ HasTwoHandles W₂ (k + 1) ∧ HasSpinCuts W₁ W₂ W)

include hfirst

/-- Negative definite cobordisms of two-handles raise correction terms. -/
theorem raisesCorrectionTerm_twoHandles (k : ℕ) {M N : BordismB.ClosedOrientedManifold 3}
    (W : BordismB M N) (hM : Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier)
    (hN : Manifold3.IsRationalHomologySphere (𝓡 3) N.carrier)
    (hW : IsNegativeDefinite W.orientation) (hk : HasTwoHandles W (k + 1)) :
    RaisesCorrectionTerm W := by
  induction k generalizing M N with
  | zero => exact raisesCorrectionTerm_single ord hrev hdef hneg hrise hkeep W hM hN hW hk
  | succ k ih =>
    obtain ⟨L, W₁, W₂, hL, hn₁, h₁, hn₂, h₂, hcut⟩ := hfirst k M N W hM hN hW hk
    exact (raisesCorrectionTerm_single ord hrev hdef hneg hrise hkeep W₁ hM hL hn₁ h₁).trans
      (ih W₂ hL hN hn₂ h₂) hcut fun t => hdef L t hL

/-- **One- and two-handles from single knots.**  Suppose further that every negative definite
cobordism of one- and two-handles is followed by a cobordism that attains, the composite being a
negative definite cobordism of two-handles alone.  Then all these cobordisms raise correction
terms. -/
theorem raisesCorrectionTerm_oneTwo_of_single
    (hcancel : ∀ (M N : BordismB.ClosedOrientedManifold 3) (W : BordismB M N),
      Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier →
      Manifold3.IsRationalHomologySphere (𝓡 3) N.carrier →
      IsNegativeDefinite W.orientation → HasHandlesIn W {1, 2} →
      ∃ (N' : BordismB.ClosedOrientedManifold 3) (V : BordismB N N') (U : BordismB M N') (k : ℕ),
        Manifold3.IsRationalHomologySphere (𝓡 3) N'.carrier ∧ AttainsCorrectionTerm V ∧
        IsNegativeDefinite U.orientation ∧ HasTwoHandles U (k + 1) ∧ HasSpinGluings W V U)
    (M N : BordismB.ClosedOrientedManifold 3) (W : BordismB M N)
    (hM : Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier)
    (hN : Manifold3.IsRationalHomologySphere (𝓡 3) N.carrier)
    (hW : IsNegativeDefinite W.orientation) (h : HasHandlesIn W {1, 2}) :
    RaisesCorrectionTerm W := by
  obtain ⟨N', V, U, k, hN', hV, hU, hk, hglue⟩ := hcancel M N W hM hN hW h
  exact (raisesCorrectionTerm_twoHandles ord hrev hdef hneg hrise hkeep hfirst k U hM hN' hU
    hk).of_trans hV hglue fun t => hdef N' t hN'

end FloerAnalysis

end
