/-
The copy of an intermediate factor of a finite-index inclusion in its Jones tower.
-/
import Canon.Lemmas.Subfactor.Intermediate.Next
import Canon.Lemmas.Subfactor.BasicConstructionIndexOnSpace
import Canon.Lemmas.Subfactor.JonesTowerStructure

/-!
# The first intermediate algebra of a Jones tower

Let `N ⊆ P ⊆ M` be factors of finite index and let `ι` identify `M` with the level `T 1` of an
algebraic Jones tower, `N` with `T 0` and the trace with `tr`. The copy of `P` is an intermediate
algebra (`Subfactor.Intermediate.IsIntermediate`): Pimsner–Popa bases of `P` over `N` and of `M`
over `P` are carried to bases in the tower, and the constant is `[P : N]` times `tr (e 1)`.

## Main results

* `Subfactor.Intermediate.cexp_image`, `expect_image`: `ι` carries the trace-preserving
  expectations onto `N` and `P` to those of the tower.
* `Subfactor.Intermediate.isIntermediate_image`: the copy of `P` is intermediate.
* `Subfactor.Intermediate.exists_image`: the copy of `P` is a star-subalgebra of `T 1`.
-/

namespace Subfactor

namespace Intermediate

open Tower VonNeumannAlgebra

universe u v

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {B : Type v} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
  {N P M : VonNeumannAlgebra H} {T : ℕ → StarSubalgebra ℂ B} {e : ℕ → B} {tr : B →ₗ[ℂ] ℂ}
  {τ : (H →L[ℂ] H) → ℂ} {Q : StarSubalgebra ℂ B}

/-- `ι` carries the expectation onto `N` to the expectation of `T 1` onto `T 0`. -/
theorem cexp_image (h : IsAlgebraicJonesTower T e tr) (hNM : N ≤ M) (hτ : M.IsTrace τ)
    (ι : M.toStarSubalgebra ≃⋆ₐ[ℂ] T 1)
    (hι0 : ∀ x : M.toStarSubalgebra, (ι x : B) ∈ T 0 ↔ (x : H →L[ℂ] H) ∈ N)
    (hιtr : ∀ x : M.toStarSubalgebra, tr (ι x) = τ x) (x : M.toStarSubalgebra) :
    cexp T tr 0 (ι x) =
      ι ⟨traceExpectation N τ x, hNM (hτ.traceExpectation_mem hNM x.2)⟩ := by
  refine cexp_eq h (ι x).2 ((hι0 _).2 (hτ.traceExpectation_mem hNM x.2)) fun z hz => ?_
  obtain ⟨w, hw⟩ := ι.surjective ⟨z, h.mono 0 hz⟩
  have hw' : (ι w : B) = z := congrArg Subtype.val hw
  have hwN : (w : H →L[ℂ] H) ∈ N := (hι0 w).1 (hw'.symm ▸ hz)
  rw [← hw', ← MulMemClass.coe_mul, ← MulMemClass.coe_mul, ← map_mul, ← map_mul, hιtr, hιtr]
  exact hτ.traceExpectation_mul hNM x.2 hwN

variable (h : IsAlgebraicJonesTower T e tr) (hNP : N ≤ P) (hPM : P ≤ M)
  (hτ : M.IsTrace τ) (ι : M.toStarSubalgebra ≃⋆ₐ[ℂ] T 1)
  (hι0 : ∀ x : M.toStarSubalgebra, (ι x : B) ∈ T 0 ↔ (x : H →L[ℂ] H) ∈ N)
  (hιP : ∀ x : M.toStarSubalgebra, (ι x : B) ∈ Q ↔ (x : H →L[ℂ] H) ∈ P)
  (hιtr : ∀ x : M.toStarSubalgebra, tr (ι x) = τ x)
include h hNP hPM hτ hι0 hιP hιtr

/-- A Pimsner–Popa basis of `P` over `N` is carried to a basis of the copy of `P` over `T 0`. -/
theorem isBasis_image (hQ : Q ≤ T 1) {n : ℕ} {c : Fin n → H →L[ℂ] H}
    (hc : IsQuasiBasis P (traceExpectation N τ) c) :
    IsBasis T tr 0 Q (fun i => (ι ⟨c i, hPM (hc.mem i)⟩ : B))
      (fun i => (ι ⟨star (c i), star_mem (hPM (hc.mem i))⟩ : B)) := by
  refine ⟨fun z hz => ?_, hQ, fun i => (hιP _).2 (hc.mem i),
    fun i => (hιP _).2 (star_mem (hc.mem i)), fun z hz => ?_⟩
  · obtain ⟨w, hw⟩ := ι.surjective ⟨z, h.mono 0 hz⟩
    have hw' : (ι w : B) = z := congrArg Subtype.val hw
    rw [← hw'] at hz ⊢
    exact (hιP w).2 (hNP ((hι0 w).1 hz))
  · obtain ⟨w, hw⟩ := ι.surjective ⟨z, hQ hz⟩
    have hw' : (ι w : B) = z := congrArg Subtype.val hw
    have hwP : (w : H →L[ℂ] H) ∈ P := (hιP w).1 (hw'.symm ▸ hz)
    have hNM : N ≤ M := hNP.trans hPM
    subst hw'
    simp only [← MulMemClass.coe_mul, ← map_mul, cexp_image h hNM hτ ι hι0 hιtr,
      ← AddSubmonoidClass.coe_finsetSum, ← map_sum]
    refine congrArg (fun y => (ι y : B)) (Subtype.ext ?_)
    rw [AddSubmonoidClass.coe_finsetSum]
    exact hc.expansion hwP

/-- `ι` carries the expectation onto `P` to the expectation onto the copy of `P`. -/
theorem expect_image (hQ : Q ≤ T 1) {n : ℕ} {c : Fin n → H →L[ℂ] H}
    (hc : IsQuasiBasis P (traceExpectation N τ) c) (x : M.toStarSubalgebra) :
    expect tr Q (ι x) =
      ι ⟨traceExpectation P τ x, hPM (hτ.traceExpectation_mem hPM x.2)⟩ := by
  refine (isBasis_image h hNP hPM hτ ι hι0 hιP hιtr hQ hc).expect_eq h (ι x).2
    ((hιP _).2 (hτ.traceExpectation_mem hPM x.2)) fun z hz => ?_
  obtain ⟨w, hw⟩ := ι.surjective ⟨z, hQ hz⟩
  have hw' : (ι w : B) = z := congrArg Subtype.val hw
  have hwP : (w : H →L[ℂ] H) ∈ P := (hιP w).1 (hw'.symm ▸ hz)
  rw [← hw', ← MulMemClass.coe_mul, ← MulMemClass.coe_mul, ← map_mul, ← map_mul, hιtr, hιtr]
  exact hτ.traceExpectation_mul hPM x.2 hwP

/-- **The copy of `P` is intermediate**, with the constant `[P : N]` times `tr (e 1)`. -/
theorem isIntermediate_image (hQ : Q ≤ T 1) (hN : N.IsFactorB) (hP : P.IsFactorB)
    (hM : M.IsFactorB) {p : ℝ} (hp : 0 < p) (hPN : jonesIndex N P = ENNReal.ofReal p)
    (hMP : jonesIndex P M ≠ ⊤) :
    IsIntermediate T e tr 0 Q (tr (e 1) * p) := by
  obtain ⟨n, c, r, hr, hc, hsum, hindex⟩ :=
    exists_isQuasiBasis_sum_mul_star_eq hN hP hNP (hτ.of_le hPM) (by simp [hPN])
  obtain ⟨m, d, -, -, hd, -, -⟩ := exists_isQuasiBasis_sum_mul_star_eq hP hM hPM hτ hMP
  have hrp : r = p := by
    rw [hPN] at hindex
    exact ((ENNReal.ofReal_eq_ofReal_iff hp.le hr.le).1 hindex).symm
  refine ⟨⟨n, _, _, isBasis_image h hNP hPM hτ ι hι0 hιP hιtr hQ hc, ?_⟩,
    ⟨m, fun l => ι ⟨d l, hd.mem l⟩, fun l => ι ⟨star (d l), star_mem (hd.mem l)⟩,
      fun l => (ι _).2, fun l => (ι _).2, fun z hz => ?_⟩⟩
  · have h1 : ∑ i, (⟨c i, hPM (hc.mem i)⟩ : M.toStarSubalgebra) *
        ⟨star (c i), star_mem (hPM (hc.mem i))⟩ = (p : ℂ) • 1 := Subtype.ext <| by
      rw [AddSubmonoidClass.coe_finsetSum, ← hrp]
      exact hsum
    simp only [← MulMemClass.coe_mul, ← map_mul, ← AddSubmonoidClass.coe_finsetSum, ← map_sum]
    rw [h1, map_smul, map_one, mul_smul]
    rfl
  · obtain ⟨w, hw⟩ := ι.surjective ⟨z, hz⟩
    have hw' : (ι w : B) = z := congrArg Subtype.val hw
    subst hw'
    simp only [← MulMemClass.coe_mul, ← map_mul,
      expect_image h hNP hPM hτ ι hι0 hιP hιtr hQ hc, ← AddSubmonoidClass.coe_finsetSum,
      ← map_sum]
    refine congrArg (fun y => (ι y : B)) (Subtype.ext ?_)
    rw [AddSubmonoidClass.coe_finsetSum]
    exact hd.expansion w.2

omit h hNP hPM hτ hι0 hιP hιtr in
/-- A subalgebra of `M` has a copy in `T 1`. -/
theorem exists_image :
    ∃ Q₀ : StarSubalgebra ℂ B, Q₀ ≤ T 1 ∧
      ∀ x : M.toStarSubalgebra, (ι x : B) ∈ Q₀ ↔ (x : H →L[ℂ] H) ∈ P := by
  refine ⟨(P.toStarSubalgebra.comap M.toStarSubalgebra.subtype).map
    ((T 1).subtype.comp ι.toStarAlgHom), ?_, fun x => ?_⟩
  · rintro _ ⟨y, -, rfl⟩
    exact (ι y).2
  · refine ⟨fun hx => ?_, fun hx => ⟨x, hx, rfl⟩⟩
    obtain ⟨y, hy, hyx⟩ := hx
    rwa [← ι.injective (Subtype.ext hyx)]

end Intermediate

end Subfactor
