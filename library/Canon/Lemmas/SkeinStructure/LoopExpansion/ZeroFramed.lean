/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.SkeinStructure.LoopExpansion.Framing
import Canon.Lemmas.SkeinStructure.LoopExpansion.Ring.Value
import Canon.Lemmas.SkeinStructure.LoopExpansion.RingIteration
import Canon.Lemmas.StrandChord.GluePull
import Canon.Lemmas.StrandChord.RationalPart

/-!
# The value at framing zero with rational coefficients

The normalised integral of a diagram with half the self-writhe removed on every circle depends,
with rational coefficients, only on the link up to isotopy, since the change of coefficients from
the rational to the complex numbers is injective.  On circles it is the value on edges of the chords
of the levels times beads on edges that run downwards.

## Main definitions

* `SkeinStructure.LoopExpansion.zeroFramedValue D Φ`: the value at framing zero of a diagram.

## Main results

* `SkeinStructure.LoopExpansion.mapCoeff_injective_rat`: injectivity of the change of coefficients.
* `SkeinStructure.LoopExpansion.zeroFramedValue_eq_of_isotopicB`: invariance.
* `SkeinStructure.LoopExpansion.exists_beads_circleClass_zeroFramedValue`: the value on edges.
-/

open scoped Manifold
open Kontsevich StrandChord GradedCompletion
open ChordDiagram (Space)

noncomputable section

namespace SkeinStructure.LoopExpansion

section Injective

/-- The change of coefficients of chord diagrams on circles from the rational numbers is
injective when the coefficients have a linear form with the value one at one. -/
theorem mapCoeff_space_injective {R : Type*} [CommRing R] [Algebra ℚ R] (ρ : R →ₗ[ℚ] ℚ)
    (hρ : ρ 1 = 1) {k : ℕ} : Function.Injective (Space.mapCoeff (k := k) (algebraMap ℚ R)) := by
  intro x y h
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective (ChordDiagram.fourTerm ℚ k) x
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective (ChordDiagram.fourTerm ℚ k) y
  rw [Space.mapCoeff_mk, Space.mapCoeff_mk] at h
  refine (Submodule.Quotient.eq _).mpr ?_
  have h' := ChordDiagram.mapRange_linearForm_mem_fourTerm ρ ((Submodule.Quotient.eq _).mp h)
  rwa [← map_sub, ChordDiagram.mapRange_linearForm_mapRange_algebraMap ρ hρ] at h'

/-- **Rational series of chord diagrams are determined by their complex images.** -/
theorem mapCoeff_injective_rat {k : ℕ} :
    Function.Injective (Space.Completed.mapCoeff (k := k) (algebraMap ℚ ℂ)) := by
  obtain ⟨ρ, hρ⟩ := exists_rat_linear_form_complex
  exact fun x y h => funext fun d => Subtype.ext (mapCoeff_space_injective ρ hρ
    (congrArg Subtype.val (congrFun h d)))

end Injective

variable {R : Type*} [CommRing R] [Algebra ℚ R] {k : ℕ}

/-- The value at framing zero of a diagram: its normalised integral with `exp (-w c Θ / 2)` joined
to every circle `c`, for the self-writhe `w c`. -/
def zeroFramedValue (D : ParenthesizedDiagram k) (Φ : CompletedChordAlgebra R (Fin 3)) :
    Space.Completed R k :=
  (List.finRange k).foldr (fun c y => Space.Completed.connectedSum c
      (framingSeries R (algebraMap ℚ R (-(D.selfWrithe c : ℚ) / 2))) y)
    (D.normalizedCombinatorialIntegral Φ)

section Invariance

variable {D : ParenthesizedDiagram k} {Φ : CompletedChordAlgebra ℚ (Fin 3)}
  {L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k}

/-- Over the complex numbers the value at framing zero is the framed integral of the link with
framings zero. -/
theorem mapCoeff_zeroFramedValue (hD : D.Presents L) (hΦ : IsAssociator ℚ Φ)
    (h1 : component (ChordAlgebra.degreePart ℚ (Fin 3)) 1 Φ = 0)
    (hc : CompletedChordAlgebra.IsComulSquare ℂ
      (CompletedChordAlgebra.baseChange (algebraMap ℚ ℂ) Φ)) :
    Space.Completed.mapCoeff (algebraMap ℚ ℂ) (zeroFramedValue D Φ) =
      framedLinkIntegral ⟨L.toLink, 0⟩ := by
  simpa only [zeroFramedValue, Algebra.algebraMap_self, RingHom.id_apply] using
    mapCoeff_zeroFramed_eq_framedLinkIntegral hD hΦ h1 hc

/-- **The value at framing zero is invariant**: diagrams of isotopic links, with any framings,
have the same value with rational coefficients. -/
theorem zeroFramedValue_eq_of_isotopicB {D' : ParenthesizedDiagram k}
    {L' : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k} (hD : D.Presents L)
    (hD' : D'.Presents L') (hL : L.toLink.IsotopicB L'.toLink) (hΦ : IsAssociator ℚ Φ)
    (h1 : component (ChordAlgebra.degreePart ℚ (Fin 3)) 1 Φ = 0)
    (hc : CompletedChordAlgebra.IsComulSquare ℂ
      (CompletedChordAlgebra.baseChange (algebraMap ℚ ℂ) Φ)) :
    zeroFramedValue D Φ = zeroFramedValue D' Φ := by
  refine mapCoeff_injective_rat ?_
  rw [mapCoeff_zeroFramedValue hD hΦ h1 hc, mapCoeff_zeroFramedValue hD' hΦ h1 hc]
  exact finalFramedIntegral_eq_of_isotopic_of_isMorse
    (framedLinkIntegral.morsePosition _).2.2 (framedLinkIntegral.morsePosition _).2.2
    (((framedLinkIntegral.morsePosition ⟨L.toLink, 0⟩).2.1.symm.trans hL).trans
      (framedLinkIntegral.morsePosition ⟨L'.toLink, 0⟩).2.1) 0

end Invariance

section Edges

variable {R : Type*} [CommRing R] {ι : Type*} [DecidableEq ι] [Fintype ι]

/-- A bead on a strand that is not turned is kept by turning strands. -/
theorem glue_turn_pull_beadOn {u : ι → Bool} {a : ι} (ha : u a = false)
    (b : CompletedChordAlgebra R (Fin 1)) :
    CompletedChordAlgebra.glue R (fun x => (x, 0)) u
        (CompletedChordAlgebra.pull R (beadOn a) b) =
      CompletedChordAlgebra.pull R (beadOn a) b := by
  have hf : ∀ x (i : Fin 1), beadOn a x = some i ↔ (fun _ : Fin 1 => a) i = x := fun x i => by
    rw [Subsingleton.elim i 0]
    by_cases hx : x = a
    · simp [beadOn, hx]
    · simp [beadOn, hx, Ne.symm hx]
  apply GradedCompletion.ext
  intro d
  rw [CompletedChordAlgebra.component_glue, CompletedChordAlgebra.component_pull,
    ChordAlgebra.glue_pull_of_injective hf (fun _ _ h => (Prod.mk.inj h).1),
    ChordAlgebra.pull_eq_glue_of_injective hf]
  simp only [ha]

/-- Factors on strands that are not turned come out of turning strands. -/
theorem glue_turn_mul_beads {u : ι → Bool} {s : Fin k → ι} (hs : ∀ c, u (s c) = false)
    (X : CompletedChordAlgebra R ι) (b : Fin k → CompletedChordAlgebra R (Fin 1)) :
    CompletedChordAlgebra.glue R (fun x => (x, 0)) u (X * beads s b) =
      CompletedChordAlgebra.glue R (fun x => (x, 0)) u X * beads s b := by
  unfold beads
  induction List.finRange k generalizing X with
  | nil => rw [List.map_nil, List.prod_nil, mul_one, mul_one]
  | cons c l ih =>
    rw [List.map_cons, List.prod_cons, ← mul_assoc, ih, ← mul_assoc]
    refine congrArg (· * _) ?_
    rw [CompletedChordAlgebra.glue_mul_of_supportedOn (S := Set.univ) (S' := {s c})
      (fun _ _ h => (Prod.mk.inj h).1) (fun a _ e he h => ?_)
      (fun d => ChordAlgebra.mem_supportedOn_univ _)
      (CompletedChordAlgebra.supportedOn_pull_beadOn (s c) (b c)), glue_turn_pull_beadOn (hs c)]
    obtain rfl : e = s c := he
    obtain rfl : a = s c := h
    exact Or.inr ⟨rfl, hs c⟩

end Edges

variable {K : Type*} [Field K] [CharZero K] {ι : Type} [DecidableEq ι] [Fintype ι]
  {m : ℕ}

omit [CharZero K] in
/-- **Beads on the edges**: beads on edges that are not turned give connected sums with their
closures. -/
theorem edgesValue_mul_beads {u : ι → Bool} {comp : ι → Fin m} {o : Fin m → List ι}
    (ho : ∀ t i, t ∈ o i ↔ comp t = i) (hnd : ∀ i, (o i).Nodup) {s : Fin m → ι}
    (hs : ∀ c, comp (s c) = c) (hu : ∀ c, u (s c) = false)
    (b : Fin m → CompletedChordAlgebra K (Fin 1)) (X : CompletedChordAlgebra K ι)
    (G : Space.Completed K m)
    (hG : ∀ d, (G d : Space K m) = ChordAlgebra.closures K comp o
      (component (ChordAlgebra.degreePart K ι) d
        (CompletedChordAlgebra.glue K (fun x => (x, 0)) u X))) (d : ℕ) :
    edgesValue u comp o d (X * beads s b) = circleClass K m
      ((List.finRange m).foldr
        (fun c y => Space.Completed.connectedSum c (circleClosure K (b c)) y) G d :
          Space K m) := by
  rw [← closures_component_mul_beads ho hnd hs b _ G hG d, ← glue_turn_mul_beads hu]
  rfl

/-- **The value at framing zero on edges.** On any choice of one downward edge of each closed curve
there are beads, beginning with one, such that the class on circles of the value at framing zero is
the value on edges of the chords of the levels times the beads. -/
theorem exists_beads_circleClass_zeroFramedValue (D : ParenthesizedDiagram k)
    {Φ : CompletedChordAlgebra K (Fin 3)} (h : IsAssociator K Φ) (p : Fin k → D.Strand)
    (hp : ∀ c, D.componentOf (p c) = c) {s : Fin k → Fin (2 * D.maxima)}
    (hs : ∀ c, (D.isBase_pairBelow p hp).comp (s c) = c)
    (hu : ∀ c, StrandChord.Plat.isUp (s c) = false) :
    ∃ b : Fin k → CompletedChordAlgebra K (Fin 1),
      (∀ c, component (ChordAlgebra.degreePart K (Fin 1)) 0 (b c) = 1) ∧
      (∀ c, circleClosure K (b c) = framingSeries K (algebraMap ℚ K (-(D.selfWrithe c : ℚ) / 2)) *
        Ring.inverse (ParenthesizedDiagram.humpValue Φ) ^ D.numMaxima c) ∧
      ∀ d, circleClass K k (zeroFramedValue D Φ d : Space K k) =
        edgesValue StrandChord.Plat.isUp (D.isBase_pairBelow p hp).comp
          (StrandChord.Plat.order D.platPerm fun c => D.pairBelow (p c)) d
          ((Level.Shape.steps h (2 * D.maxima) D.levels D.dirs 0).left.val * beads s b) := by
  choose b hb using fun c => exists_circleClosure_eq
    (framingSeries K (algebraMap ℚ K (-(D.selfWrithe c : ℚ) / 2)) *
      Ring.inverse (ParenthesizedDiagram.humpValue Φ) ^ D.numMaxima c)
  refine ⟨b, fun c => component_zero_of_circleClosure ?_, hb, fun d => ?_⟩
  · rw [hb c, Space.Completed.mul_apply_zero, framingSeries_apply_zero,
      Space.Completed.pow_apply_zero (Space.Completed.ringInverse_apply_zero
        (ParenthesizedDiagram.humpValue_apply_zero h.component_zero)), one_mul]
  rw [edgesValue_mul_beads (D.isBase_pairBelow p hp).mem_order_iff
    (D.isBase_pairBelow p hp).nodup_order hs hu b _ (D.combinatorialIntegral Φ)
    (combinatorialIntegral_eq_closures_steps D h p hp) d]
  simp only [hb]
  rw [Space.Completed.foldr_connectedSum_mul]
  rfl

/-- Every closed curve of the plat of a diagram has a downward edge. -/
theorem exists_downward_edge (D : ParenthesizedDiagram k) (p : Fin k → D.Strand)
    (hp : ∀ c, D.componentOf (p c) = c) :
    ∃ s : Fin k → Fin (2 * D.maxima),
      (∀ c, (D.isBase_pairBelow p hp).comp (s c) = c) ∧
        ∀ c, StrandChord.Plat.isUp (s c) = false :=
  ⟨fun c => D.platPerm (StrandChord.Plat.odd (D.pairBelow (p c))),
    fun c => by
      rw [(D.isBase_pairBelow p hp).comp_apply]
      exact (D.isBase_pairBelow p hp).edgeComp_eq ⟨0, by rw [StrandChord.Plat.slot_odd]; rfl⟩,
    fun c => by rw [StrandChord.Plat.isUp_apply D.platPerm_mod_two, StrandChord.Plat.isUp_odd]⟩

end SkeinStructure.LoopExpansion

end
