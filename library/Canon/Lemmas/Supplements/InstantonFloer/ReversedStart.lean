/-
The two orientations of a generator and the signs of the trajectories that start there.
-/
import Canon.Lemmas.InstantonFloer.Admissible.ReversedOrientation

/-!
# The other orientation of the start

The sign of a trajectory compares the orientations of its two ends.  With the other orientation of
the start, and the old one of the end, the signs of all bases of the tangent space are opposite.

## Main result

* `Supplements.InstantonFloer.isFrameSign_neg_of_ne`: the signs with the other orientation.
-/

open scoped Manifold ContDiff
open InstantonWeb InstantonFloer.Admissible FurtherProofs.InstantonKnot.Official
open FloerAnalysis.Orientation
open InstantonFloer.Admissible.DetOrientation
open SingularInstanton (Border relSign_comm)

noncomputable section

namespace Supplements.InstantonFloer

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M]

/-- Two further unknowns and equations in the second part of the first border do not change the sign
of the transport. -/
private theorem isTransportSign_append_stabilise {A : BifoldAtlas 3 I M (∅ : Set M)}
    {P : BifoldBundle A} {D : ℝ → ℝ → FramePairPath A → FramePairPath A}
    {b e c : ℝ → Border (FramePairPath A) (FramePairPath A)} {s : ℤ} (hs : s ≠ 0)
    (h : IsTransportSign P D (fun T => (b T).append (e T)) c s) :
    IsTransportSign P D (fun T => (b T).append (stabilise (e T) 2)) c s := by
  refine h.mono fun ε h => h.mono fun T h => ?_
  obtain ⟨⟨U0, hU, hl⟩, T0, hT⟩ := h.1 0 ⟨le_rfl, zero_le_one⟩
  rw [classBorder_append, ← hU, ← hT] at h ⊢
  rw [classBorder_stabilise]
  have hb := (h.isFraming hs).1
  obtain ⟨h1, h2⟩ := relSign_append_stabilise hl zero_mem_classForms hb
  have h3 := transportSign_change_left hl h1 hb h
  rwa [relSign_comm hl, h2, one_mul] at h3

variable [IsManifold I ∞ M] [I.Boundaryless] {o : Manifold.Orientation I M} {w : Set M}
  {a : FloerData o w} {d : OrientationData a} {x y : a.CriticalClass}
  {B : ℝ → FrameOneForm a.atlas} {σ : ℤ}

/-- **The other orientation of the start** of a trajectory reverses the signs of the bases of the
tangent space. -/
theorem isFrameSign_neg_of_ne {s : ∀ x, DetOrientation (d.representative x).1.1.bundle
      (endOperator d.field a.perturbation (d.representative x).1.1.spin
        (d.representative x).1.1.form)}
    (hx : s x ≠ d.orientation x) (hy : s y = d.orientation y) {k : ℕ}
    {v : Fin k → FramePairPath a.atlas} (h : d.IsFrameSign x y B v σ) :
    (⟨d.field, d.representative, s⟩ : OrientationData a).IsFrameSign x y B v (-σ) := by
  have := a.t2Space
  have := a.compactSpace
  have := a.connectedSpace
  obtain ⟨p, hp, hσ, τ, β, hτ, hB, b, f, g, c, hb, hm, hf, hg, hc, ht⟩ := h
  obtain ⟨K, hK⟩ := exists_isSlidingFamily (I := I) a.isOriented (fun i => (a.isPositive i).1)
    d.field a.perturbation (d.rep x).spin (d.rep x).isConnection
  have e := switchedOperator_zero_zero d.field a.perturbation (d.rep x).spin (α := (d.rep x).form)
  have hl := e ▸ hK.eventually_isLinearOn 0 0
  obtain ⟨f', hf'⟩ := exists_isGivenBy (s x)
  obtain ⟨-, hn⟩ := stabilise_level f 2
  have hi : f.n < (stabilise f 2).n := by omega
  have h1 := (hf.1.stabilise hl 2).negRow ⟨f.n, hi⟩
  have h2 : HasRelSign (d.rep x).bundle (endOperator d.field a.perturbation (d.rep x).spin
      (d.rep x).form) ((stabilise f 2).negRow ⟨f.n, hi⟩) f' 1 := by
    obtain ⟨r, hr, h2⟩ := hK.exists_hasRelSign 0 0 (e ▸ hf.1) (e ▸ hf'.1)
    rw [e] at h2
    obtain rfl | rfl := Int.isUnit_iff.1 hr
    · exact absurd (hf'.eq ((isGivenBy_iff hl hf).2 ⟨hf'.1, h2⟩)) hx
    · exact ((hf.1.hasRelSign_stabilise hl 2).negRow hl ⟨f.n, hi⟩).mul hl h1 hf.1 hf'.1 h2
  have hs (T : ℝ) : stabilise (f.transport (shift (-T)) (shift T) : Border (FramePairPath a.atlas)
      (FramePairPath a.atlas)) 2 = (stabilise f 2).transport (shift (-T)) (shift T) :=
    (transport_stabilise rfl _ f 2).symm
  have h3 := isTransportSign_append_stabilise hσ.ne_zero ht
  simp only [hs] at h3
  choose k hk using fun T : ℝ => exists_append_transport_negRow (b.transport (shift T) (shift (-T)))
    (stabilise f 2) ⟨f.n, hi⟩ id (shift (-T)) id (shift T)
  exact ⟨p, hp, hσ.neg, τ, β, hτ, hB, b, (stabilise f 2).negRow ⟨f.n, hi⟩, g, c, hb, hm,
    (isGivenBy_iff hl hf').2 ⟨h1, h2.symm hl⟩, (congrArg (IsGivenBy · g) hy).mpr hg, hc,
    (congrArg (IsTransportSign _ _ · _ (-σ)) (funext hk)).mpr (h3.negRow_left k)⟩

end Supplements.InstantonFloer
