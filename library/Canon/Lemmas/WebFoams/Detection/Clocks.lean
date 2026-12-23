/-
Functions on the connections over a closed three-orbifold with slight singular set which detect
one-forms and tell the generators of the instanton complex apart.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Count.SliceClock
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.CalmEnd
import Canon.Lemmas.FurtherProofs.Orbifold.Generic.DetectingTerms
import Canon.Lemmas.FurtherProofs.Orbifold.Generic.Detects
import Canon.Lemmas.FurtherProofs.Orbifold.Twin.Exists
import Canon.Lemmas.FurtherProofs.Orbifold.Twin.Terms
import Canon.Lemmas.WebFoams.Detection.Forms

/-!
# Countably many terms which detect one-forms, and clocks

Let the singular points of a closed three-orbifold have codimension two, as for webs.  Then each
bundle is trivial over a full part, and cylinder functions over this part are functions of smooth
slice terms.  So countably many slice terms detect the coclosed one-forms at the connections without
parallel sections, and for each generator of the instanton complex there is a function which is zero
near it and one near all others.

## Main results

* `FurtherProofs.Orbifold.SliceTerm.exists_isSmoothTerm_detects`: the countably many slice terms.
* `FurtherProofs.Orbifold.SliceDatum.exists_isClock`: the functions of the generators.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory TopologicalSpace

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace RegularPart
open InstantonFloer.Closed (OrientedFrame)

variable {X : Type} [TopologicalSpace X] [OrbifoldSpace (𝓡 3) X] [CompactSpace X] [T2Space X]
  [ConnectedSpace X] [MeasurableSpace X] [BorelSpace X] {T : MetricFrame (𝓡 3) X 3}
  {F : QuaternionBundle T}

/-- **Slice terms detect one-forms** which are orthogonal to the gauge orbit of a connection without
parallel sections. -/
private theorem exists_integral_inner_ne_zero {U : Opens (RegularPart (𝓡 3) X)}
    {o : Manifold.Orientation (𝓡 3) U} {e : OrientedFrame o} (V : F.Trivialization e)
    (hU : IsFull U) {a b : X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (ha : F.IsConnection a)
    (h0 : ∀ f, F.IsSmooth f → (∀ x, (f x).re = 0) → F.covForm a f = 0 → f = 0)
    (hb : F.IsConnection b) (hd : F.covDivergence a b = 0) (hb0 : b ≠ 0) :
    ∃ P : SliceTerm F, P.IsSmoothTerm ∧ ∫ y, ⟪P.toFun a y, b y⟫ ∂T.volume ≠ 0 := by
  obtain ⟨D, hD⟩ := V.exists_deriv_eval_ne_zero hU ha h0 hb hd hb0
  obtain ⟨P, ⟨hP, -⟩, hPD⟩ := V.exists_sliceTerm D
  refine ⟨P, hP, fun h2 => hD ?_⟩
  have h3 := P.hasDerivAt_function 0 (ha.line hb)
  have h4 (s : ℝ) : P.function (a + s • b) = D.eval e (V.connection a + s • V.form b) := by
    rw [hPD _ ((ha.line hb).isConnection s), V.connection_add_smul]
  have h5 (x : X) : _root_.deriv (fun s : ℝ => (a + s • b) x) 0 = b x :=
    (((hasDerivAt_id (0 : ℝ)).smul_const (b x)).const_add (a x)).deriv.trans (one_smul ℝ _)
  simp only [h4, h5, zero_smul, add_zero, h2] at h3
  exact h3.deriv

variable (F) in
/-- **Countably many smooth slice terms** detect the coclosed one-forms at the connections without
parallel sections. -/
theorem SliceTerm.exists_isSmoothTerm_detects
    (hX : IsSlight (𝓡 3) (regular : Set (Cover (𝓡 3) X))ᶜ) :
    ∃ 𝓣 : Set (SliceTerm F), 𝓣.Countable ∧ (∀ S ∈ 𝓣, S.IsSmoothTerm) ∧ SliceTerm.Detects 𝓣 := by
  obtain ⟨U, o, e, hU, hV⟩ := exists_trivialization hX fun _ : Unit => F
  obtain ⟨V⟩ := hV ()
  obtain ⟨𝓣, hs, h𝓣, h1⟩ := SliceTerm.exists_countable (F := F) (𝓢 := {S | S.IsSmoothTerm})
    (C := {z | F.IsConnection z.1 ∧ F.IsConnection z.2 ∧
      (∀ ψ, F.IsTest ψ → F.covForm z.1 ψ = 0 → ψ = 0) ∧
      (∀ y, F.divergence z.2 y + ∑ i, ⁅z.1 y i, z.2 y i⁆ = 0) ∧ z.2 ≠ 0})
    fun ⟨a, b⟩ ⟨ha, hb, hirr, hco, h0⟩ => ⟨ha, hb, exists_integral_inner_ne_zero V hU ha
      (fun f hf hr h1 => hirr f ⟨hf, .of_compactSpace _, hr⟩ h1) hb (funext hco) h0⟩
  refine ⟨𝓣, h𝓣, hs, fun a ha hirr b hb hco hT => by_contra fun h0 => ?_⟩
  obtain ⟨S, hS, hS0⟩ := h1 (a, b) ⟨ha, hb, hirr, hco, h0⟩
  exact hS0 (hT S hS)

/-- **Clocks exist**: for each class of critical connections of a regular perturbation there is a
smooth slice term whose function is zero near it and one near all other classes. -/
theorem SliceDatum.exists_isClock {N : SliceDatum (𝓡 3)} [ConnectedSpace N.Slice]
    (hX : IsSlight (𝓡 3) (regular : Set (Cover (𝓡 3) N.Slice))ᶜ) (hN : N.term.IsRegular)
    (s : N.CriticalClass) : ∃ S : SliceTerm N.bundle, S.IsSmoothTerm ∧ N.IsClock S s := by
  obtain ⟨U, o, e, hU, hV⟩ := exists_trivialization hX fun _ : Unit => N.bundle
  obtain ⟨V⟩ := hV ()
  have := N.term.finite_criticalClass hN
  obtain ⟨D, ε, hε, hD⟩ := V.exists_eval_separating hU s.out.2.1
    (fun f hf hr h1 => hN.eq_zero_of_covForm s.out.2 ⟨hf, .of_compactSpace _, hr⟩ h1)
    (Γ := (fun t : N.CriticalClass => t.out.1) '' {s}ᶜ) (toFinite _) (by
      rintro _ ⟨t, ht, rfl⟩
      refine ⟨t.out.2.1, fun h1 => ht ?_⟩
      rw [mem_singleton_iff, ← Quotient.out_eq s, ← Quotient.out_eq t]
      exact (Quotient.sound h1).symm)
  obtain ⟨S, ⟨hS, -⟩, hSD⟩ := V.exists_sliceTerm D
  refine ⟨S, hS, ε, hε, fun A hA => ⟨fun h1 => ?_, fun t ht h1 => ?_⟩⟩ <;>
    obtain ⟨u, hu, h2⟩ := h1.exists_gaugeTransform (Quotient.out_eq _) <;>
    rw [← S.function_gaugeTransform hA hu, hSD _ (hA.gaugeTransform hu)]
  · exact (hD _ (hA.gaugeTransform hu)).1 h2
  · exact (hD _ (hA.gaugeTransform hu)).2 _ ⟨t, ht, rfl⟩ h2

end FurtherProofs.Orbifold
