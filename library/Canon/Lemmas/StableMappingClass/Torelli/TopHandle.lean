/-
The top handle: the stabiliser of genus `n` inside that of genus `n + 1`.
-/
import Canon.Lemmas.StableMappingClass.Torelli.FirstHandles
import Canon.Lemmas.StableMappingClass.Torelli.Unimodular.StandardStabiliser

/-!
# The stabiliser of genus `n` below the top handle

The automorphisms of the first `n` of `n + 1` handles form a copy of the stabiliser of the word
of genus `n`.  It fixes the classes `topA`, `topB` of the last handle, acts on the classes of the
lower ones as given, and its Torelli part is the part trivial on exponents.

## Main results

* `StableMappingClass.Torelli.wordExt`: the homomorphism.
* `StableMappingClass.Torelli.homAction_wordExt`: its action.
* `StableMappingClass.Torelli.exists_isometry_of_fixes_top`: an isometry fixing the two classes
  comes from genus `n`.
-/

noncomputable section

namespace StableMappingClass.Torelli

open Surface.Johnson (wordStabilizer Homology form)
open StableMappingClass.Handles (ext firstHandles)
open StableMappingClass.Johnson (homAction wordTorelli)
open StableMappingClass.Unimodular (isometries IsPrimitive topA topB lower inclVec)

variable {n : ℕ}

variable (n) in
/-- The stabiliser of genus `n` inside that of genus `n + 1`, on the first handles. -/
def wordExt : wordStabilizer n →* wordStabilizer (n + 1) :=
  Handles.stabExt (firstHandles (Nat.le_succ n))

/-- The extension as an automorphism. -/
theorem coe_wordExt (γ : wordStabilizer n) :
    (wordExt n γ : MulAut (HandleFree (n + 1))) =
      ext (firstHandles (Nat.le_succ n)) (γ : MulAut (HandleFree n)) := rfl

/-- The extension has trivial Heisenberg part and acts below as the given element. -/
theorem homAction_wordExt (γ : wordStabilizer n) :
    Unimodular.HasNormalForm (homAction (n + 1) (wordExt n γ : MulAut (HandleFree (n + 1)))) 0 0
      (homAction n (γ : MulAut (HandleFree n))) :=
  Unimodular.normalForm_ext _

/-- The extension fixes the two top classes. -/
theorem homAction_wordExt_top (γ : wordStabilizer n) :
    homAction (n + 1) (wordExt n γ : MulAut (HandleFree (n + 1))) (topA n) = topA n ∧
      homAction (n + 1) (wordExt n γ : MulAut (HandleFree (n + 1))) (topB n) = topB n :=
  ⟨(homAction_wordExt γ).apply_topA, by simpa using (homAction_wordExt γ).apply_topB⟩

/-- The extension acts on the lower classes as the given element. -/
theorem homAction_wordExt_lower (γ : wordStabilizer n) (x : Homology n) :
    homAction (n + 1) (wordExt n γ : MulAut (HandleFree (n + 1))) (inclVec (lower n) x) =
      inclVec (lower n) (homAction n (γ : MulAut (HandleFree n)) x) := by
  simpa using (homAction_wordExt γ).apply_lower x

/-- The extension is trivial on exponents only for elements of the Torelli group. -/
theorem mem_wordTorelli_of_wordExt {γ : wordStabilizer n}
    (h : homAction (n + 1) (wordExt n γ : MulAut (HandleFree (n + 1))) = 1) :
    (γ : MulAut (HandleFree n)) ∈ wordTorelli n :=
  ⟨γ.2, LinearEquiv.ext fun x => Unimodular.inclVec_injective (lower n) (by
    rw [← homAction_wordExt_lower, h]; rfl)⟩

/-- An isometry fixing the two top classes comes from genus `n`. -/
theorem exists_isometry_of_fixes_top {F : Homology (n + 1) ≃ₗ[ℤ] Homology (n + 1)}
    (hF : F ∈ isometries (form (g := n + 1))) (ha : F (topA n) = topA n)
    (hb : F (topB n) = topB n) :
    ∃ C ∈ isometries (form (g := n)), Unimodular.HasNormalForm F 0 0 C := by
  obtain ⟨r, m, C, hC, h⟩ := Unimodular.exists_normalForm hF ha
  obtain ⟨rfl, rfl⟩ : r = 0 ∧ m = 0 := by
    have e := h.apply_topB
    rw [hb, eq_comm, add_assoc, add_eq_left] at e
    have hm : m = 0 := by
      have := congrArg (fun v => form v (topB n)) e
      simp only [map_add, map_zsmul, map_zero, LinearMap.add_apply, LinearMap.smul_apply,
        LinearMap.zero_apply, smul_eq_mul, Unimodular.form_topA_topB,
        (Unimodular.isLattice_form (n + 1)).swap (topB n) (inclVec (lower n) r),
        (Unimodular.form_top_inclVec r).2] at this
      omega
    rw [hm, zero_smul, zero_add] at e
    exact ⟨Unimodular.inclVec_injective (lower n) (e.trans (map_zero _).symm), hm⟩
  exact ⟨C, hC, h⟩

/-- A vector below is primitive among all exactly when it is primitive below. -/
theorem isPrimitive_inclVec_iff {x : Homology n} :
    IsPrimitive form (inclVec (lower n) x) ↔ IsPrimitive form x := by
  constructor
  · rintro ⟨w, hw⟩
    have h := Unimodular.isLattice_form (n + 1)
    obtain ⟨e₁, e₂⟩ := Unimodular.form_top_inclVec x
    obtain ⟨y, hy⟩ := Unimodular.exists_inclVec_eq
      (v := w + form w (topB n) • topA n + form (topA n) w • topB n)
      (by simp only [map_add, map_zsmul, smul_eq_mul, h.alt, Unimodular.form_topA_topB]; ring)
      (by
        simp only [map_add, map_zsmul, smul_eq_mul, h.alt, h.swap (topA n) (topB n),
          Unimodular.form_topA_topB, h.swap (topB n) w]
        ring)
    refine ⟨y, ?_⟩
    rw [← Unimodular.form_inclVec (lower n), hy]
    simp only [map_add, map_zsmul, smul_eq_mul, hw, h.swap (topA n) (inclVec (lower n) x),
      h.swap (topB n) (inclVec (lower n) x), e₁, e₂]
    ring
  · rintro ⟨w, hw⟩
    exact ⟨inclVec (lower n) w, by rw [Unimodular.form_inclVec, hw]⟩

end StableMappingClass.Torelli
