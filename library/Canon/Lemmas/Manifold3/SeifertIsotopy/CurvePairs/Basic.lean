/-
Pairs of annuli in the space of fibres whose circles have no freely homotopic powers.
-/
import Canon.Lemmas.Manifold3.SeifertFibred.Base
import Canon.Lemmas.Topology.CircleDegree

/-!
# Unmatched pairs of annuli

Two open annuli in the space of fibres are unmatched when loops of the manifold that lie over
powers of their circles are freely homotopic only for the powers zero. Over such annuli stand
vertical tori without commensurable groups.

## Main definitions

* `Manifold3.SeifertIsotopy.annulusLoop`: a power of a circle of an annulus.
* `Manifold3.SeifertIsotopy.IsUnmatchedPair`: unmatched annuli.

## Main results

* `Manifold3.SeifertIsotopy.isUnmatchedPair_of_base`: a pair unmatched in the base.
-/

open Set Function Topology

noncomputable section

namespace Manifold3.SeifertIsotopy

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The loop that runs `n` times round the circle at the height `v` of an annulus. -/
def annulusLoop (e : C(Circle × ℝ, X)) (v : ℝ) (n : ℤ) : C(Circle, X) :=
  e.comp ⟨fun z => (z ^ n, v), (continuous_zpow n).prodMk continuous_const⟩

@[simp]
theorem annulusLoop_apply (e : C(Circle × ℝ, X)) (v : ℝ) (n : ℤ) (z : Circle) :
    annulusLoop e v n z = e (z ^ n, v) :=
  rfl

/-- A map to the circle has the same degree on freely homotopic powers of circles of annuli. -/
theorem degree_mul_eq_of_homotopic {e₁ e₂ : C(Circle × ℝ, X)} (f : C(X, Circle)) {v w : ℝ}
    {n m : ℤ} (h : (annulusLoop e₁ v n).Homotopic (annulusLoop e₂ w m)) :
    Circle.degree (f.comp (annulusLoop e₁ v 1)) * n =
      Circle.degree (f.comp (annulusLoop e₂ w 1)) * m := by
  have key : ∀ (e : C(Circle × ℝ, X)) (v : ℝ) (n : ℤ),
      Circle.degree (f.comp (annulusLoop e v n)) =
        Circle.degree (f.comp (annulusLoop e v 1)) * n := fun e v n => by
    rw [show f.comp (annulusLoop e v n) =
        (f.comp (annulusLoop e v 1)).comp ⟨fun z => z ^ n, continuous_zpow n⟩ from
        ContinuousMap.ext fun z => by simp, Circle.degree_comp, Circle.degree_zpow]
  rw [← key, ← key]
  exact Circle.degree_eq_of_homotopic ((ContinuousMap.Homotopic.refl f).comp h)

variable {M : Type*} [TopologicalSpace M] {S : SeifertFibration M}

/-- Two open annuli in the space of fibres over powers of whose circles no loops are freely
homotopic, the powers zero apart. -/
structure IsUnmatchedPair (S : SeifertFibration M) (e₁ e₂ : C(Circle × ℝ, Quotient S.fibres)) :
    Prop where
  /-- The first is an open embedding. -/
  isOpenEmbedding_fst : IsOpenEmbedding e₁
  /-- The second is an open embedding. -/
  isOpenEmbedding_snd : IsOpenEmbedding e₂
  /-- The powers of their circles are told apart. -/
  eq_zero : ∀ (v w : ℝ) (n m : ℤ) (a b : C(Circle, M)), a.Homotopic b →
    (∀ z, S.fibreMk (a z) = annulusLoop e₁ v n z) →
    (∀ z, S.fibreMk (b z) = annulusLoop e₂ w m z) → n = 0 ∧ m = 0

/-- Annuli whose powers of circles are not homotopic in the space of fibres are unmatched. -/
theorem isUnmatchedPair_of_base {e₁ e₂ : C(Circle × ℝ, Quotient S.fibres)}
    (h₁ : IsOpenEmbedding e₁) (h₂ : IsOpenEmbedding e₂)
    (h : ∀ (v w : ℝ) (n m : ℤ), (annulusLoop e₁ v n).Homotopic (annulusLoop e₂ w m) →
      n = 0 ∧ m = 0) : IsUnmatchedPair S e₁ e₂ := by
  refine ⟨h₁, h₂, fun v w n m a b hab ha hb => h v w n m ?_⟩
  have key : ∀ (c : C(Circle, M)) (γ : C(Circle, Quotient S.fibres)),
      (∀ z, S.fibreMk (c z) = γ z) →
        (⟨S.fibreMk, S.continuous_fibreMk⟩ : C(M, Quotient S.fibres)).comp c = γ :=
    fun c γ hc => ContinuousMap.ext hc
  rw [← key a _ ha, ← key b _ hb]
  exact (ContinuousMap.Homotopic.refl _).comp hab

/-- A space homeomorphic to one with two annuli that have no homotopic powers has such annuli. -/
theorem exists_annuli_of_homeomorph (Φ : X ≃ₜ Y)
    (hX : ∃ e₁ e₂ : C(Circle × ℝ, X), IsOpenEmbedding e₁ ∧ IsOpenEmbedding e₂ ∧
      ∀ (v w : ℝ) (n m : ℤ), (annulusLoop e₁ v n).Homotopic (annulusLoop e₂ w m) →
        n = 0 ∧ m = 0) :
    ∃ e₁ e₂ : C(Circle × ℝ, Y), IsOpenEmbedding e₁ ∧ IsOpenEmbedding e₂ ∧
      ∀ (v w : ℝ) (n m : ℤ), (annulusLoop e₁ v n).Homotopic (annulusLoop e₂ w m) →
        n = 0 ∧ m = 0 := by
  obtain ⟨e₁, e₂, h₁, h₂, h⟩ := hX
  refine ⟨(Φ : C(X, Y)).comp e₁, (Φ : C(X, Y)).comp e₂, Φ.isOpenEmbedding.comp h₁,
    Φ.isOpenEmbedding.comp h₂, fun v w n m hh => h v w n m ?_⟩
  have := (ContinuousMap.Homotopic.refl (Φ.symm : C(Y, X))).comp hh
  have key : ∀ (e : C(Circle × ℝ, X)) (v : ℝ) (n : ℤ),
      (Φ.symm : C(Y, X)).comp (annulusLoop ((Φ : C(X, Y)).comp e) v n) = annulusLoop e v n :=
    fun e v n => ContinuousMap.ext fun z => Φ.symm_apply_apply _
  rwa [key, key] at this

end Manifold3.SeifertIsotopy

end
