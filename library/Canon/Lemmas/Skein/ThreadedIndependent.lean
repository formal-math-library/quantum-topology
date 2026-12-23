/-
Consequences of the basis of threaded primitive diagrams: skeins and isotopy, linear independence,
and the classes of curves.
-/
import Canon.Lemmas.Skein.ThreadedComb

/-!
# Consequences of the basis of threaded diagrams

The threaded diagrams with positive integers, one for each isotopy class, form a basis of the
skein algebra of an oriented surface (`Skein.ThreadedDiagram.exists_basis_skein`).  This file
draws the consequences that do not mention the basis.

## Main results

* `Skein.ThreadedDiagram.skein_eq_iff_isotopic`: diagrams with positive integers have the same
  skein exactly when they are isotopic.
* `Skein.ThreadedDiagram.linearIndependent_skein`: the skeins of pairwise non-isotopic diagrams
  with positive integers are linearly independent.
* `Skein.ThreadedDiagram.aeval_curveClass_injective`: the class of a curve that bounds no disc
  is transcendental.
* `Skein.ThreadedDiagram.curveClass_eq_iff_smoothIsotopic`: two such curves have the same class
  exactly when they are isotopic.
-/

open scoped Manifold ContDiff

namespace Skein

namespace ThreadedDiagram

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F] [T2Space F]
  [IsManifold (𝓡∂ 2) ∞ F]

variable (o : Manifold.Orientation (𝓡∂ 2) F) (R : Type*) [CommRing R] (A : Rˣ)

/-- Over a nontrivial ring, two diagrams with positive integers that have the same skein are
isotopic. -/
theorem isotopic_of_skein_eq [Nontrivial R] {w w' : ThreadedDiagram F}
    (hw : ∀ i, 1 ≤ w.colour i) (hw' : ∀ i, 1 ≤ w'.colour i)
    (h : w.skein o R A = w'.skein o R A) : w.IsotopicB w' := by
  obtain ⟨b, hb⟩ := exists_basis_skein o R A
  have hq := b.injective ((hb ⟨w, hw⟩).trans (h.trans (hb ⟨w', hw'⟩).symm))
  exact quot_mk_subtype_eq_iff.1 hq

/-- Over a nontrivial ring, two diagrams with positive integers have the same skein exactly when
they are isotopic. -/
theorem skein_eq_iff_isotopic [Nontrivial R] {w w' : ThreadedDiagram F}
    (hw : ∀ i, 1 ≤ w.colour i) (hw' : ∀ i, 1 ≤ w'.colour i) :
    w.skein o R A = w'.skein o R A ↔ w.IsotopicB w' :=
  ⟨isotopic_of_skein_eq o R A hw hw', fun h => h.skein_eq o R A⟩

/-- Over a nontrivial ring, the skeins of pairwise non-isotopic diagrams with positive integers
are linearly independent. -/
theorem linearIndependent_skein [Nontrivial R] {ι : Type*} (w : ι → ThreadedDiagram F)
    (hw : ∀ a i, 1 ≤ (w a).colour i) (hne : ∀ a a', a ≠ a' → ¬ (w a).IsotopicB (w a')) :
    LinearIndependent R fun a => (w a).skein o R A := by
  obtain ⟨b, hb⟩ := exists_basis_skein o R A
  have hinj : Function.Injective fun a =>
      Quot.mk (fun w w' : {w : ThreadedDiagram F // ∀ i, 1 ≤ w.colour i} => w.1.IsotopicB w'.1)
        ⟨w a, hw a⟩ := by
    intro a a' h
    by_contra haa
    exact hne a a' haa (quot_mk_subtype_eq_iff.1 h)
  have hli := b.linearIndependent.comp _ hinj
  have hfun : (fun a => (w a).skein o R A) = ⇑b ∘ fun a =>
      Quot.mk (fun w w' : {w : ThreadedDiagram F // ∀ i, 1 ≤ w.colour i} => w.1.IsotopicB w'.1)
        ⟨w a, hw a⟩ :=
    funext fun a => (hb ⟨w a, hw a⟩).symm
  rw [hfun]
  exact hli

/-- Over a nontrivial ring, the unit and the skeins `T_k (S_k)`, `k ≥ 1`, of diagrams with one
curve `S_k` and the integer `k` are linearly independent. -/
theorem linearIndependent_skein_nat [Nontrivial R] (w : ℕ → ThreadedDiagram F)
    (h0 : (w 0).n = 0) (hn : ∀ k, 1 ≤ k → (w k).n = 1)
    (hk : ∀ k, 1 ≤ k → ∀ i, (w k).colour i = k) :
    LinearIndependent R fun k => (w k).skein o R A := by
  refine linearIndependent_skein o R A w (fun k i => ?_) fun k k' hkk h => ?_
  · rcases Nat.eq_zero_or_pos k with rfl | hpos
    · exact (Fin.cast h0 i).elim0
    · rw [hk k hpos i]
      exact hpos
  · rcases Nat.eq_zero_or_pos k with rfl | hpos
    · have hk' : 1 ≤ k' := Nat.pos_of_ne_zero (Ne.symm hkk)
      have := h.n_eq
      rw [h0, hn k' hk'] at this
      exact absurd this (by norm_num)
    · rcases Nat.eq_zero_or_pos k' with rfl | hpos'
      · have := h.n_eq
        rw [h0, hn k hpos] at this
        exact absurd this (by norm_num)
      · have i : Fin (w k).n := Fin.cast (hn k hpos).symm 0
        have j : Fin (w k').n := Fin.cast (hn k' hpos').symm 0
        have hc := h.colour_eq (hn k hpos) i j
        rw [hk k hpos, hk k' hpos'] at hc
        exact hkk hc.symm

/-- Over a nontrivial ring, the class of a smooth simple closed curve that bounds no smooth disc
is transcendental in the skein algebra: the evaluation of polynomials at the class is
injective. -/
theorem aeval_curveClass_injective [Nontrivial R] {S : Set F}
    (hS : Surface.IsSmoothSimpleClosedCurve S) (hd : ¬ Surface.BoundsSmoothDisk S) :
    Function.Injective (Polynomial.aeval (R := R) (curveClass o R A S)) := by
  classical
  obtain ⟨w₀, h₀⟩ := exists_n_eq_zero F
  have hex : ∀ k : ℕ, ∃ w : ThreadedDiagram F, w.n = 1 ∧ w.curves.carrier = S ∧
      ∀ i, w.colour i = k := fun k => exists_of_curve hS hd k
  choose d hd1 hdc hdk using hex
  obtain ⟨b, hb0, hb⟩ := Polynomial.Chebyshev.exists_basis_one_C R
  have hli := linearIndependent_skein_nat o R A (fun k => Nat.casesOn k w₀ fun j => d (j + 1)) h₀
    (fun k hk => by
      cases k with
      | zero => exact absurd hk (by norm_num)
      | succ j => exact hd1 (j + 1))
    (fun k hk i => by
      cases k with
      | zero => exact absurd hk (by norm_num)
      | succ j => exact hdk (j + 1) i)
  have hfun : (⇑(Polynomial.aeval (R := R) (curveClass o R A S)).toLinearMap ∘ ⇑b) =
      fun k => (Nat.casesOn k w₀ fun j => d (j + 1) : ThreadedDiagram F).skein o R A := by
    funext k
    cases k with
    | zero =>
      rw [Function.comp_apply, hb0, AlgHom.toLinearMap_apply, map_one]
      exact (skein_of_n_eq_zero o R A w₀ h₀).symm
    | succ j =>
      rw [Function.comp_apply, hb (j + 1) (Nat.succ_le_succ (Nat.zero_le j)),
        AlgHom.toLinearMap_apply]
      change _ = (d (j + 1)).skein o R A
      rw [skein_of_n_eq_one o R A (d (j + 1)) (hd1 (j + 1)) (Fin.cast (hd1 (j + 1)).symm 0), hdc,
        hdk]
  refine LinearMap.injective_of_linearIndependent (f := (Polynomial.aeval (R := R)
    (curveClass o R A S)).toLinearMap) (v := b) b.span_eq ?_
  rw [hfun]
  exact hli

/-- Over a nontrivial ring, two smooth simple closed curves that bound no smooth disc have the
same class in the skein algebra exactly when they are smoothly isotopic. -/
theorem curveClass_eq_iff_smoothIsotopic [Nontrivial R] {S S' : Set F}
    (hS : Surface.IsSmoothSimpleClosedCurve S) (hd : ¬ Surface.BoundsSmoothDisk S)
    (hS' : Surface.IsSmoothSimpleClosedCurve S') (hd' : ¬ Surface.BoundsSmoothDisk S') :
    curveClass o R A S = curveClass o R A S' ↔ Surface.SmoothIsotopic S S' := by
  obtain ⟨w, hn, hc, hk⟩ := exists_of_curve hS hd 1
  obtain ⟨w', hn', hc', hk'⟩ := exists_of_curve hS' hd' 1
  rw [← hc, ← hc', ← skein_of_colour_eq_one o R A w hn hk,
    ← skein_of_colour_eq_one o R A w' hn' hk',
    skein_eq_iff_isotopic o R A (fun i => (hk i).ge) fun i => (hk' i).ge]
  exact ⟨fun h => h.smoothIsotopic,
    fun h => isotopic_of_smoothIsotopic hn hn' h fun i j => (hk' j).trans (hk i).symm⟩

end ThreadedDiagram

end Skein
