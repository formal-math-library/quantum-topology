/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Wall.SideDet
import Canon.Lemmas.Skein.Wall.FramingSide
import Canon.Lemmas.Skein.Wall.ThinIsotopic
import Canon.Lemmas.Skein.Fibred.Charts

/-!
# Framings on one side of a band

Let `(c, a)` be a germ of a tangle of a thickened oriented surface and `(cN, a)` a germ with the
same cores whose transversals along the closed cores point strictly to one side of the bands of
`c` (the side determinants `Skein.KRel.sideDet` in the fibre charts have the sign `ε i` along
the `i`-th core).  A germ `(c', a')` with the same cores whose transversals never point to the
other side is a framing in the class of `(cN, a)`: its transversal derivative is never a
combination of the velocity of the core and of the transversal derivative of `cN` with a
nonpositive coefficient of the latter.

## Main results

* `Skein.KRel.mfderiv_apply_one_zero_eq_of_core`: two maps of the plane with the same core have
  the same derivative along the core.
* `Skein.KRel.framingHomotopic_sideGerm`: a germ of a tangle and a germ with the same cores whose
  transversals are nowhere tangent to its bands are framings in the same class.
* `Skein.KRel.framingHomotopic_of_sideGerm`: a germ on the side of `cN` is a framing in the
  class of `cN`.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Skein.KRel

open Fibred

section Core

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H' M]

/-- Two maps of the plane with the same core have the same derivative along the core. -/
theorem mfderiv_apply_one_zero_eq_of_core {f g : ℝ × ℝ → M} {s : ℝ}
    (hf : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) J f (s, 0))
    (hg : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) J g (s, 0)) (hcore : ∀ t, g (t, 0) = f (t, 0)) :
    (mfderiv 𝓘(ℝ, ℝ × ℝ) J g (s, 0) : ℝ × ℝ →L[ℝ] E') (1, 0) =
      (mfderiv 𝓘(ℝ, ℝ × ℝ) J f (s, 0) : ℝ × ℝ →L[ℝ] E') (1, 0) := by
  have h := mfderivWithin_apply_one_zero_eq_of_core (J := J) (K := univ) uniqueDiffOn_univ
    (f := f) (g := g) (mem_univ s) hf.mdifferentiableWithinAt hg.mdifferentiableWithinAt
    fun t _ => hcore t
  rw [univ_prod_univ, mfderivWithin_univ, mfderivWithin_univ] at h
  exact h

end Core

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
  [ChartedSpace H S] [IsManifold I ∞ S] {X : Set S} {n m : ℕ}
  {c c' cN : Fin n → ℝ × ℝ → S × ℝ} {a a' : Fin m → ℝ × ℝ → S × ℝ}

/-- **A germ and a side germ are framings in the same class.**  Let `(c, a)` and `(cN, a)` be
germs of tangles of the thickened surface with the same cores and the same arcs.  If along the
closed cores the transversals of `cN` are nowhere tangent to the bands of `c` (the side
determinant does not vanish in some fibre chart), then `(c, a)` and `(cN, a)` are framings in
the same class: the transversal derivative of `cN` is never a combination of the velocity of
the core and of the transversal derivative of `c`. -/
theorem framingHomotopic_sideGerm (o : Manifold.Orientation I S)
    (hg : IsTangleGerm I X c a) (hgN : IsTangleGerm I X cN a) (hcoreN : SameCores c cN a a)
    (hN : ∀ i s, ∃ e ψ, IsFibreChart (thickenedOrientation o) (Prod.fst : S × ℝ → S) e ψ ∧
      c i (s, 0) ∈ range ψ ∧ sideDet ψ (c i) (cN i) s ≠ 0) :
    FramingHomotopic I X c cN a a := by
  refine framingHomotopic_of_not_opposite hg hgN hcoreN (fun i s α β heq => ?_)
    fun j t ht α β heq => ?_
  · obtain ⟨e, ψ, hψ, hx, hne⟩ := hN i s
    have key : sideDet ψ (c i) (cN i) s = β * sideDet ψ (c i) (c i) s :=
      hψ.sideDet_eq_mul (hg.closed.1 i).contMDiffAt (hg.closed.1 i).contMDiffAt
        (hgN.closed.1 i).contMDiffAt hx (fun _ => rfl)
        (hcoreN (Sum.inl i) s (mem_univ s)).symm heq
    rw [sideDet_self, mul_zero] at key
    exact absurd key hne
  · set D : ℝ × ℝ →L[ℝ] E × ℝ :=
      mfderivWithin 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) (a j) (Icc (0 : ℝ) 1 ×ˢ univ) (t, 0) with hD
    have hDinj : Injective D := hg.injective_mfderivWithin j t ht
    have h1 : D (0, 1) = D (α • ((1, 0) : ℝ × ℝ) + β • ((0, 1) : ℝ × ℝ)) := by
      rw [D.map_add, D.map_smul, D.map_smul]
      exact heq
    have h2 := congrArg Prod.snd (hDinj h1)
    simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, mul_zero, mul_one, zero_add] at h2
    rw [← h2]
    exact one_pos

/-- **A germ on the side of a side germ is a framing in its class.**  Let `(c, a)`, `(cN, a)`
and `(c', a')` be germs of tangles of the thickened surface with the same cores.  If, along
every closed core, the transversals of `cN` point strictly to the side `ε i` of the bands of
`c` and those of `c'` do not point to the other side, and if along the arcs the transversals of
`a'` and `a` are not opposite, then `(cN, a)` and `(c', a')` are framings in the same class. -/
theorem framingHomotopic_of_sideGerm (hE : Module.finrank ℝ E = 2) (o : Manifold.Orientation I S)
    (hg : IsTangleGerm I X c a) (hgN : IsTangleGerm I X cN a) (hg' : IsTangleGerm I X c' a')
    (hcoreN : SameCores c cN a a) (hcore : SameCores c c' a a') (ε : Fin n → ℝ)
    (hN : ∀ i s e ψ, IsFibreChart (thickenedOrientation o) (Prod.fst : S × ℝ → S) e ψ →
      c i (s, 0) ∈ range ψ → 0 < ε i * sideDet ψ (c i) (cN i) s)
    (hc : ∀ i s e ψ, IsFibreChart (thickenedOrientation o) (Prod.fst : S × ℝ → S) e ψ →
      c i (s, 0) ∈ range ψ → 0 ≤ ε i * sideDet ψ (c i) (c' i) s)
    (ha : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, ∀ α β : ℝ,
      mfderivWithin 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) (a' j) (Icc (0 : ℝ) 1 ×ˢ univ) (t, 0) (0, 1) =
        α • mfderivWithin 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) (a j) (Icc (0 : ℝ) 1 ×ˢ univ) (t, 0)
            (1, 0) +
          β • mfderivWithin 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) (a j) (Icc (0 : ℝ) 1 ×ˢ univ) (t, 0)
            (0, 1) → 0 < β) :
    FramingHomotopic I X cN c' a a' := by
  have hcoreN' : ∀ i s, cN i (s, 0) = c i (s, 0) := fun i s =>
    (hcoreN (Sum.inl i) s (mem_univ s)).symm
  have hcore' : ∀ i s, c' i (s, 0) = c i (s, 0) := fun i s =>
    (hcore (Sum.inl i) s (mem_univ s)).symm
  have hint : ∀ i s, (I.prod 𝓘(ℝ, ℝ)).IsInteriorPoint (c i (s, 0)) := hg.closed.2.2.2.2
  refine framingHomotopic_of_not_opposite hgN hg'
    (fun k s hs => (hcoreN k s hs).symm.trans (hcore k s hs)) (fun i s α β heq => ?_) ha
  obtain ⟨e, ψ, hψ, hsrc⟩ := isFibred_fst hE o (c i (s, 0)) (hint i s)
  have hx : c i (s, 0) ∈ range ψ := hψ.mem_range _ (hint i s) hsrc
  have hsmN : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞ (cN i) (s, 0) :=
    (hgN.closed.1 i).contMDiffAt
  have hsm' : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞ (c' i) (s, 0) :=
    (hg'.closed.1 i).contMDiffAt
  have key : sideDet ψ (c i) (c' i) s = β * sideDet ψ (c i) (cN i) s :=
    hψ.sideDet_eq_mul (hg.closed.1 i).contMDiffAt hsmN hsm' hx (hcoreN' i) (hcore' i s) heq
  have h1 := hN i s e ψ hψ hx
  have h2 := hc i s e ψ hψ hx
  rw [key, mul_left_comm] at h2
  have hβ : 0 ≤ β := nonneg_of_mul_nonneg_left h2 h1
  refine lt_of_le_of_ne hβ fun h0 => ?_
  -- a vanishing coefficient contradicts the injectivity of the differential of `c'`
  have hvel : (mfderiv 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) (cN i) (s, 0) : ℝ × ℝ →L[ℝ] E × ℝ) (1, 0) =
      (mfderiv 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) (c' i) (s, 0) : ℝ × ℝ →L[ℝ] E × ℝ) (1, 0) :=
    mfderiv_apply_one_zero_eq_of_core (hsm'.mdifferentiableAt (by simp))
      (hsmN.mdifferentiableAt (by simp)) fun t => (hcoreN' i t).trans (hcore' i t).symm
  set D : ℝ × ℝ →L[ℝ] E × ℝ := mfderiv 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) (c' i) (s, 0) with hD
  have hDinj : Injective D := hg'.closed.2.2.1 i s
  have heq' : D (0, 1) = α • D (1, 0) := by
    have h3 : D (0, 1) = α • (mfderiv 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) (cN i) (s, 0) :
        ℝ × ℝ →L[ℝ] E × ℝ) (1, 0) + β • (mfderiv 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) (cN i) (s, 0) :
        ℝ × ℝ →L[ℝ] E × ℝ) (0, 1) := heq
    rw [← h0, zero_smul, add_zero, hvel] at h3
    exact h3
  have h4 : D (0, 1) = D (α • ((1, 0) : ℝ × ℝ)) := by
    rw [D.map_smul]
    exact heq'
  have h5 := congrArg Prod.snd (hDinj h4)
  simp at h5

end Skein.KRel
