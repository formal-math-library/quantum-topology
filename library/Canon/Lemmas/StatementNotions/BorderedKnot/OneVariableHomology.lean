/-
The homology in one variable inside that of an extension of scalars.
-/
import Canon.Lemmas.BorderedKnot.OneVariable
import Mathlib.Tactic.Linarith

/-!
# The homology in one variable

The homology over a polynomial ring in one variable is a bigraded retract of the homology of
the extension of scalars to `F[U, V] / (U V)`.

## Main results

* `BorderedKnot.BigradedVComplex.exists_retract_homology`: the retract, with the bidegrees.
-/

namespace BorderedKnot

open Polynomial

set_option maxSynthPendingDepth 3

namespace BigradedVComplex

variable (C : BigradedVComplex 1)

/-- A homogeneous element in one variable is homogeneous over `F[U, V] / (U V)`. -/
theorem mapRange_ofV_mem_piece {d : ℤ} {s : ℚ} {z : C.Gen →₀ (ZMod 2)[X]}
    (hz : ∀ g n, (z g).coeff n ≠ 0 → C.maslov g = d ∧ C.alexander g + n = s) :
    z.mapRange UVRing.ofV (map_zero _) ∈ C.extendScalars.piece d s := by
  rw [← Finsupp.univ_sum_single z, Finsupp.mapRange_finsetSum]
  refine Submodule.sum_mem _ fun g _ => ?_
  rw [Finsupp.mapRange_single, (z g).as_sum_support, map_sum, Finsupp.single_finsetSum]
  refine Submodule.sum_mem _ fun n hn => ?_
  obtain ⟨h1, h2⟩ := hz g n (mem_support_iff.1 hn)
  refine Submodule.subset_span ⟨g, 0, n, by simpa using h1, by simpa using h2, ?_⟩
  have h1' : (z g).coeff n = 1 :=
    (show ∀ r : ZMod 2, r ≠ 0 → r = 1 by decide) _ (mem_support_iff.1 hn)
  simp [h1', UVRing.ofV]

/-- Setting `U` to zero keeps homogeneity. -/
theorem coeff_onV_of_mem_piece {d : ℤ} {s : ℚ} {v : C.Gen →₀ UVRing}
    (hv : v ∈ C.extendScalars.piece d s) :
    ∀ g n, (UVRing.onV (v g)).coeff n ≠ 0 → C.maslov g = d ∧ C.alexander g + n = s := by
  induction hv using Submodule.span_induction with
  | zero => simp
  | add u w _ _ hu hw =>
    intro g n h
    rw [Finsupp.add_apply, map_add, coeff_add] at h
    by_cases h0 : (UVRing.onV (u g)).coeff n = 0
    · exact hw g n (by simpa [h0] using h)
    · exact hu g n h0
  | smul c u _ hu =>
    intro g n h
    rcases (show ∀ c : ZMod 2, c = 0 ∨ c = 1 by decide) c with rfl | rfl
    · simp at h
    · exact hu g n (by simpa using h)
  | mem u hu =>
    obtain ⟨g', a, b, hM, hA, rfl⟩ := hu
    intro g n h
    classical
    rw [Finsupp.single_apply] at h
    split_ifs at h with hg
    · subst hg
      have hU : UVRing.onV UVRing.U = 0 := by simp [UVRing.onV, UVRing.U]
      have hV : UVRing.onV UVRing.V = X := by simp [UVRing.onV, UVRing.V]
      rw [map_mul, map_pow, map_pow, hU, hV] at h
      rcases a with _ | a
      · rw [pow_zero, one_mul, coeff_X_pow] at h
        obtain rfl : n = b := by
          by_contra hne
          exact h (if_neg hne)
        exact ⟨by simpa using hM, by simpa using hA⟩
      · simp at h
    · simp at h

/-- The homology in one variable is a retract of that of the extension of scalars, by putting a
cycle into the larger ring and by setting `U` to zero; bidegrees correspond. -/
theorem exists_retract_homology :
    let T := C.extendScalars.onVDifferential
    let H := LinearMap.ker T ⧸ (LinearMap.range T).comap (LinearMap.ker T).subtype
    ∃ (ι : H →ₛₗ[UVRing.ofV] C.extendScalars.homology)
      (π : C.extendScalars.homology →ₛₗ[UVRing.onV] H),
      (∀ x, π (ι x) = x) ∧
      (∀ (z : LinearMap.ker T) (w : LinearMap.ker C.extendScalars.differential),
        (w : C.Gen →₀ UVRing) = (z : C.Gen →₀ (ZMod 2)[X]).mapRange UVRing.ofV (map_zero _) →
          ι (Submodule.Quotient.mk z) = Submodule.Quotient.mk w) ∧
      ∀ d s x, ι x ∈ C.extendScalars.homologyPiece d s ↔
        ∃ z : LinearMap.ker T,
          (∀ g n, ((z : C.Gen →₀ (ZMod 2)[X]) g).coeff n ≠ 0 →
            C.maslov g = d ∧ C.alexander g + n = s) ∧ Submodule.Quotient.mk z = x := by
  intro T H
  let D := C.extendScalars.differential
  have hV := C.extendScalars_mem_closure
  have hsec : ∀ z : C.Gen →₀ (ZMod 2)[X],
      (z.mapRange UVRing.ofV (map_zero _)).mapRange UVRing.onV (map_zero _) = z := fun z =>
    Finsupp.ext fun g => by simp [UVRing.onV_ofV]
  let f : LinearMap.ker T →ₛₗ[UVRing.ofV] LinearMap.ker D :=
    { toFun := fun z => ⟨(z : C.Gen →₀ (ZMod 2)[X]).mapRange UVRing.ofV (map_zero _),
        LinearMap.mem_ker.2 ((BigradedUVComplex.cycle_ofV_iff (C := C.extendScalars) hV _).2
          (LinearMap.mem_ker.1 z.2))⟩
      map_add' := fun z z' => Subtype.ext (Finsupp.mapRange_add (hf := map_zero _) (map_add _) _ _)
      map_smul' := fun p z => Subtype.ext (Finsupp.ext fun g => by simp) }
  let g : LinearMap.ker D →ₛₗ[UVRing.onV] LinearMap.ker T :=
    { toFun := fun w => ⟨(w : C.Gen →₀ UVRing).mapRange UVRing.onV (map_zero _),
        LinearMap.mem_ker.2 (by
          rw [← BigradedUVComplex.mapRange_onV_differential, LinearMap.mem_ker.1 w.2]
          simp)⟩
      map_add' := fun z z' => Subtype.ext (Finsupp.mapRange_add (hf := map_zero _) (map_add _) _ _)
      map_smul' := fun p z => Subtype.ext (Finsupp.ext fun g => by simp) }
  let ι : H →ₛₗ[UVRing.ofV] C.extendScalars.homology := Submodule.mapQ _ _ f fun z hz =>
    (BigradedUVComplex.boundary_ofV_iff (C := C.extendScalars) hV _).2 hz
  let π : C.extendScalars.homology →ₛₗ[UVRing.onV] H := Submodule.mapQ _ _ g fun w hw => by
    obtain ⟨u, hu⟩ := hw
    refine ⟨u.mapRange UVRing.onV (map_zero _), ?_⟩
    rw [← BigradedUVComplex.mapRange_onV_differential, hu]
    rfl
  have hπι : ∀ x, π (ι x) = x := fun x => by
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    exact congrArg Submodule.Quotient.mk (Subtype.ext (hsec z))
  refine ⟨ι, π, hπι, fun z w h => congrArg Submodule.Quotient.mk
    (Subtype.ext h.symm : f z = w), fun d s x => ⟨?_, ?_⟩⟩
  · rintro ⟨w, hw, he⟩
    refine ⟨g w, fun i n h => C.coeff_onV_of_mem_piece hw i n h, ?_⟩
    rw [← hπι x, ← he]
    rfl
  · rintro ⟨z, hz, rfl⟩
    exact ⟨f z, C.mapRange_ofV_mem_piece hz, rfl⟩

end BigradedVComplex

end BorderedKnot
