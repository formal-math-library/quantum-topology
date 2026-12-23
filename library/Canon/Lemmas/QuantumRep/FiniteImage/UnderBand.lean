/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.ThreadFramedCurve
import Canon.Lemmas.Skein.Kauffman.Code
import Canon.Lemmas.Diagram.PlaneUnique
import Canon.Lemmas.Knot.FramedTwist
import Canon.Lemmas.Knot.Isotopy

/-!
# A band that passes under all the others can be moved below a plane

Let `D` be a plane diagram of the cores of a family of bands of `ℝ³` in which the component `i₀`
is the lower branch at each of its crossings with another component.  Then the bands can be
replaced, without changing any threading along them, by bands of which the one numbered `i₀` lies
below a horizontal plane and all the others lie above it.

A link over `D` stays a link over `D` when its component `i₀` is translated downwards, so the
two links are isotopic; a normal field follows the isotopy, and thin bands along the translated
link stay on their sides of a plane between the component `i₀` and the other components.

## Main results

* `Function.Periodic.exists_forall_abs_le`: finitely many continuous periodic real functions
  have a common bound.
* `Diagram.PlaneDiagram.IsProjectionOf.exists_translate_down`: translating down a component
  which is under all the others gives a link with the same diagram.
* `Skein.KauffmanSphere.exists_thread_eq_of_under`: a band which is under all the others in a
  diagram can be moved below a plane and the others above it, with the same threadings.
-/

open scoped Manifold ContDiff

open Diagram Polynomial

/-- Finitely many continuous periodic real functions, with a common period, have a common
bound. -/
theorem Function.Periodic.exists_forall_abs_le {ι : Type*} [Finite ι] {f : ι → ℝ → ℝ} {c : ℝ}
    (hper : ∀ i, Function.Periodic (f i) c) (hc : c ≠ 0) (hf : ∀ i, Continuous (f i)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i θ, |f i θ| ≤ C := by
  cases nonempty_fintype ι
  have h : ∀ i, ∃ C : ℝ, ∀ θ, |f i θ| ≤ C := fun i => by
    obtain ⟨C, hC⟩ := ((hper i).isBounded_of_continuous hc (hf i)).exists_norm_le
    exact ⟨C, fun θ => hC _ (Set.mem_range_self θ)⟩
  choose C hC using h
  exact ⟨∑ i, |C i|, Finset.sum_nonneg fun i _ => abs_nonneg _, fun i θ => (hC i θ).trans
    ((le_abs_self _).trans
      (Finset.single_le_sum (fun j _ => abs_nonneg (C j)) (Finset.mem_univ i)))⟩

namespace Diagram

namespace PlaneDiagram

variable {n : ℕ}

/-- **A component under all the others can be translated down.**  Let the plane diagram `D` be
the vertical projection of the link `L` of `ℝ³`, and let the component `i₀` be the lower branch
at each of its crossings with another component.  Then for `T ≥ 0` the curves of `L`, with the
component `i₀` translated by `T` in the direction of decreasing height, form a link with the
vertical projection `D`. -/
theorem IsProjectionOf.exists_translate_down {D : PlaneDiagram n}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (h : D.IsProjectionOf L) (i₀ : Fin n)
    (hun : ∀ (j : Fin n) (θ θ' : ℝ), j ≠ i₀ → D i₀ θ = D j θ' → ¬ D.IsOver i₀ θ) {T : ℝ}
    (hT : 0 ≤ T) :
    ∃ L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n,
      D.IsProjectionOf L' ∧
      ∀ i t, L' i t = L i t - (if i = i₀ then T else 0) • EuclideanSpace.single (2 : Fin 3) 1 := by
  classical
  set a : Fin n → ℝ := fun i => if i = i₀ then T else 0 with ha
  set γ : Fin n → ℝ → EuclideanSpace ℝ (Fin 3) :=
    fun i t => L i t - a i • EuclideanSpace.single (2 : Fin 3) 1 with hγ
  have h0 : ∀ i t, γ i t 0 = L i t 0 := fun i t => by simp [hγ]
  have h1 : ∀ i t, γ i t 1 = L i t 1 := fun i t => by simp [hγ]
  have h2 : ∀ i t, γ i t 2 = L i t 2 - a i := fun i t => by simp [hγ]
  have hproj : ∀ i t, D i t = vertProj (γ i t) := fun i t => by
    rw [h.1 i t, vertProj, vertProj, h0, h1]
  -- the heights of the two branches at a crossing, after the translation
  have hcross : ∀ i j s t, D i s = D j t → ¬ SameParam i j s t →
      (D.IsOver i s ↔ γ j t 2 < γ i s 2) := by
    intro i j s t hD hne
    have hne' : ¬ SameParam j i t s := by
      rintro ⟨rfl, k, hk⟩
      exact hne ⟨rfl, -k, by push_cast; linarith⟩
    rw [h2, h2]
    by_cases hi : i = i₀
    · by_cases hj : j = i₀
      · rw [h.2 i j s t hD hne, ha]
        simp [hi, hj]
      · subst hi
        have hno : ¬ D.IsOver i s := hun j s t hj hD
        have hlt : L i s 2 < L j t 2 := by
          rcases h.height_lt_or hD hne with ⟨ho, _⟩ | ⟨_, hz⟩
          · exact absurd ho hno
          · exact hz
        have e1 : a i = T := by simp [ha]
        have e2 : a j = 0 := by simp [ha, hj]
        rw [e1, e2]
        exact ⟨fun ho => absurd ho hno, fun hz => by linarith⟩
    · by_cases hj : j = i₀
      · subst hj
        have hno : ¬ D.IsOver j t := hun i t s hi hD.symm
        have ho : D.IsOver i s := (D.isOver_xor hD hne).2 hno
        have hlt : L j t 2 < L i s 2 := (h.2 i j s t hD hne).1 ho
        have e1 : a i = 0 := by simp [ha, hi]
        have e2 : a j = T := by simp [ha]
        rw [e1, e2]
        exact ⟨fun _ => by linarith, fun _ => ho⟩
      · rw [h.2 i j s t hD hne, ha]
        simp [hi, hj]
  have hinj : ∀ i j s t, γ i s = γ j t → i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
    intro i j s t heq
    have hD : D i s = D j t := by rw [hproj, hproj, heq]
    by_contra hne
    have hne' : ¬ SameParam j i t s := by
      rintro ⟨rfl, k, hk⟩
      exact hne ⟨rfl, -k, by push_cast; linarith⟩
    have e2 : γ i s 2 = γ j t 2 := by rw [heq]
    by_cases ho : D.IsOver i s
    · exact absurd ((hcross i j s t hD hne).1 ho) (by rw [e2]; exact lt_irrefl _)
    · have ho' : D.IsOver j t := by
        by_contra hc
        exact ho ((D.isOver_xor hD hne).2 hc)
      exact absurd ((hcross j i t s hD.symm hne').1 ho') (by rw [e2]; exact lt_irrefl _)
  refine ⟨Knot.Link.ofContDiff γ (fun i => (L.contDiff i).sub contDiff_const)
    (fun i t => by simp only [hγ, L.periodic i t]) (fun i t => ?_) hinj, ⟨hproj, hcross⟩,
    fun i t => rfl⟩
  have : deriv (γ i) t = deriv (L i) t := by
    simp only [hγ]
    exact deriv_sub_const _
  rw [this]
  exact L.deriv_ne_zero i t

end PlaneDiagram

end Diagram

namespace Skein

namespace KauffmanSphere

variable {R : Type*} [CommRing R]

/-- **A band under all the others can be moved below a plane.**  Let `D` be a plane diagram of
the cores of the bands `b` of `ℝ³` in which the component `i₀` is the lower branch at each of
its crossings with another component.  Then there are bands `b'` and a height `c` such that the
band `b' i₀` lies below the horizontal plane of height `c`, the other bands of `b'` lie above
it, and threading polynomials along `b'` gives the same elements of the skein module as
threading them along `b`, band by band. -/
theorem exists_thread_eq_of_under {n : ℕ} {b : Fin n → ℝ × ℝ → E3}
    (hb : IsBandFamily 𝓘(ℝ, E3) b) {D : PlaneDiagram n} (hD : D.IsDiagramOf (coreLink b hb))
    (i₀ : Fin n)
    (hun : ∀ (j : Fin n) (θ θ' : ℝ), j ≠ i₀ → D i₀ θ = D j θ' → ¬ D.IsOver i₀ θ) :
    ∃ (b' : Fin n → ℝ × ℝ → E3) (c : ℝ), IsBandFamily 𝓘(ℝ, E3) b' ∧
      (∀ s t, |t| ≤ 1 → b' i₀ (s, t) 2 < c) ∧
      (∀ j, j ≠ i₀ → ∀ s t, |t| ≤ 1 → c < b' j (s, t) 2) ∧
      ∀ (A : Rˣ) (P : Fin n → R[X]), threadFamily (Manifold.Orientation.euclidean 3) A P b =
        threadFamily (Manifold.Orientation.euclidean 3) A P b' := by
  obtain ⟨L, hiso, hproj⟩ := hD
  -- a bound for the heights of the link over the diagram
  obtain ⟨C, hC0, hC⟩ := Function.Periodic.exists_forall_abs_le (f := fun i θ => L i θ 2)
    (fun i θ => by simp only [L.periodic i θ]) Real.two_pi_pos.ne'
    (fun i => (EuclideanSpace.proj (2 : Fin 3)).continuous.comp (L.contDiff i).continuous)
  -- translate the component `i₀` below all the others
  obtain ⟨L₁, hproj₁, hL₁⟩ := hproj.exists_translate_down i₀ hun
    (T := 2 * C + 2) (by linarith)
  have hlow : ∀ θ, L₁ i₀ θ 2 ≤ -C - 2 := fun θ => by
    have := (abs_le.1 (hC i₀ θ)).2
    rw [hL₁]
    simp only [if_true, PiLp.sub_apply, PiLp.smul_apply, PiLp.single_apply, smul_eq_mul, mul_one]
    linarith
  have hhigh : ∀ j, j ≠ i₀ → ∀ θ, -C ≤ L₁ j θ 2 := fun j hj θ => by
    have := (abs_le.1 (hC j θ)).1
    rw [hL₁]
    simp only [if_neg hj, zero_smul, sub_zero]
    linarith
  -- the field follows the isotopy
  obtain ⟨K, hK, hKiso⟩ := (Knot.FramedLink.ofBands b hb).exists_isotopic_of_link_isotopic
    (hiso.trans (hproj.isotopic hproj₁))
  have hKfun : ∀ i θ, K.toFun i θ = L₁ i θ := fun i θ => by rw [← hK]
  obtain ⟨B, hB0, hB⟩ := Function.Periodic.exists_forall_abs_le
    (f := fun i θ => K.framing i θ 2) (fun i θ => by simp only [K.periodic_framing i θ])
    Real.two_pi_pos.ne'
    (fun i => (EuclideanSpace.proj (2 : Fin 3)).continuous.comp (K.contDiff_framing i).continuous)
  obtain ⟨ε, hε, hfam⟩ := K.exists_pos_isBandFamily
  obtain ⟨ε₀, hε₀, hfam₀⟩ := (Knot.FramedLink.ofBands b hb).exists_pos_isBandFamily
  have hB1 : 0 < 2 * (B + 1) := by linarith
  set w : ℝ := min ε (1 / (2 * (B + 1))) with hw
  have hw0 : 0 < w := lt_min hε (one_div_pos.2 hB1)
  have hwB : w * B < 1 / 2 := by
    have h1 : w ≤ 1 / (2 * (B + 1)) := min_le_right _ _
    have h2 : w * B ≤ 1 / (2 * (B + 1)) * B := mul_le_mul_of_nonneg_right h1 hB0
    have h3 : 1 / (2 * (B + 1)) * B < 1 / 2 := by
      rw [div_mul_eq_mul_div, one_mul, div_lt_div_iff₀ hB1 two_pos]
      linarith
    linarith
  -- the thin bands stay close to their cores
  have hthin : ∀ i s t, |t| ≤ 1 →
      |K.bandOfWidth w i (s, t) 2 - L₁ i (2 * Real.pi * s) 2| < 1 / 2 := by
    intro i s t ht
    have e : K.bandOfWidth w i (s, t) 2 - L₁ i (2 * Real.pi * s) 2 =
        w * t * K.framing i (2 * Real.pi * s) 2 := by
      simp [Knot.FramedLink.bandOfWidth, hKfun]
    rw [e, abs_mul, abs_mul, abs_of_pos hw0]
    have h1 : w * |t| ≤ w := by nlinarith [abs_nonneg t]
    have h2 : w * |t| * |K.framing i (2 * Real.pi * s) 2| ≤ w * B :=
      mul_le_mul h1 (hB i _) (abs_nonneg _) hw0.le
    linarith
  refine ⟨K.bandOfWidth w, -C - 1, hfam w hw0 (min_le_left _ _), fun s t ht => ?_,
    fun j hj s t ht => ?_, fun A P => ?_⟩
  · have := (abs_lt.1 (hthin i₀ s t ht)).2
    have := hlow (2 * Real.pi * s)
    linarith
  · have := (abs_lt.1 (hthin j s t ht)).1
    have := hhigh j hj (2 * Real.pi * s)
    linarith
  · rw [← Knot.FramedLink.thread_bandOfWidth_ofBands (Manifold.Orientation.euclidean 3) A b hb
      hε₀ (hfam₀ ε₀ hε₀ le_rfl) P]
    exact hKiso.thread_bandOfWidth_eq (Manifold.Orientation.euclidean 3) A hε₀ hw0
      (hfam₀ ε₀ hε₀ le_rfl) (hfam w hw0 (min_le_left _ _)) P

end KauffmanSphere

end Skein
