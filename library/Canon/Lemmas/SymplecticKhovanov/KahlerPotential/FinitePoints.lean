/-
Finitely many points with a Kähler potential.
-/
import Canon.Lemmas.SymplecticKhovanov.InvariantModels
import Canon.Lemmas.SymplecticKhovanov.KahlerPotential.Basic
import Canon.SymplecticKhovanov.Invariant.KahlerPotential.Transport

/-!
# Finitely many points with a Kähler potential

Finite sets have zero tangent spaces, so that their maps, flows and transport do not depend on the
Kähler potential of the vector space.

## Main results

* `KahlerPotential.isExactSymplectomorphism_iff_of_finite`.
* `KahlerPotential.isHamiltonianFlow_iff_of_finite`.
* `KahlerPotential.isRescaledTransport_iff_of_finite`.
-/

open EmbeddedKahler Set SymplecticKhovanov.Models
open scoped ContDiff

namespace KahlerPotential

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {Φ : E → ℝ} {Y : Set E}

theorem liouvilleForm_zero (Φ : E → ℝ) (y : E) : liouvilleForm Φ y 0 = 0 := by
  simp [liouvilleForm]

theorem kahlerForm_zero_left (Φ : E → ℝ) (y w : E) : kahlerForm Φ y 0 w = 0 := by
  simp [kahlerForm, liouvilleForm_zero]

theorem kahlerForm_zero_right (Φ : E → ℝ) (y v : E) : kahlerForm Φ y v 0 = 0 := by
  rw [kahlerForm_swap, kahlerForm_zero_left, neg_zero]

/-- A finite set is a symplectic submanifold for the form of every smooth function. -/
theorem isSymplecticSubmanifold_iff_of_finite (hY : Y.Finite) (hΦ : ContDiff ℝ ∞ Φ) :
    IsSymplecticSubmanifold Φ Y ↔ FiniteDimensional ℂ E := by
  refine ⟨fun h => h.finiteDimensional, fun _ => ⟨inferInstance, hΦ,
    (SymplecticKhovanov.Models.isSymplecticSubmanifold_finite hY).exists_isSubmanifold,
    fun y _ v hv _ => ?_⟩⟩
  rwa [tangent_finite hY, Submodule.mem_bot] at hv

/-- The exact symplectomorphisms of a finite set do not depend on the potential. -/
theorem isExactSymplectomorphism_iff_of_finite (hY : Y.Finite) (hΦ : ContDiff ℝ ∞ Φ) {f : E → E} :
    IsExactSymplectomorphism Φ Y f ↔ EmbeddedKahler.IsExactSymplectomorphism Y f := by
  constructor <;> intro h
  all_goals have := h.isSymplecticSubmanifold.finiteDimensional
  · refine ⟨SymplecticKhovanov.Models.isSymplecticSubmanifold_finite hY, h.contDiffOn,
      h.exists_inverse, fun y _ v hv w _ => ?_, ⟨0, contDiffOn_const, fun y _ v hv => ?_⟩, h.bijOn⟩
    all_goals
      rw [tangent_finite hY, Submodule.mem_bot] at hv
      simp [hv, symplecticForm, EmbeddedKahler.liouvilleForm]
  · refine ⟨(isSymplecticSubmanifold_iff_of_finite hY hΦ).2 this, h.contDiffOn, h.exists_inverse,
      fun y _ v hv w _ => ?_, ⟨0, contDiffOn_const, fun y _ v hv => ?_⟩, h.bijOn⟩
    all_goals
      rw [tangent_finite hY, Submodule.mem_bot] at hv
      simp [hv, kahlerForm_zero_left, liouvilleForm_zero]

/-- The Hamiltonian flows of a finite set do not depend on the potential. -/
theorem isHamiltonianFlow_iff_of_finite (hY : Y.Finite) (hΦ : ContDiff ℝ ∞ Φ) {H : ℝ → E → ℝ}
    {Θ : ℝ → E → E} : IsHamiltonianFlow Φ Y H Θ ↔ EmbeddedKahler.IsHamiltonianFlow Y H Θ := by
  constructor <;> intro h
  · have := h.1.isSymplecticSubmanifold.finiteDimensional
    refine ⟨⟨SymplecticKhovanov.Models.isSymplecticSubmanifold_finite hY, h.1.contDiffOn,
      h.1.map_zero, h.1.bijOn, fun y hy s hs => ?_⟩, h.2⟩
    obtain ⟨V, hV, hd, -⟩ := h.1.exists_velocity y hy s hs
    refine ⟨V, hV, hd, fun w hw => ?_⟩
    rw [tangent_finite hY, Submodule.mem_bot] at hw
    simp [hw, symplecticForm]
  · have := h.isSymplecticSubmanifold.finiteDimensional
    refine ⟨⟨(isSymplecticSubmanifold_iff_of_finite hY hΦ).2 this, h.contDiffOn, h.map_zero,
      h.bijOn, fun y hy s hs => ?_⟩, h.hasCompactlySupportedPath⟩
    obtain ⟨V, hV, hd, -⟩ := h.exists_velocity y hy s hs
    refine ⟨V, hV, hd, fun w hw => ?_⟩
    rw [tangent_finite hY, Submodule.mem_bot] at hV hw
    simp [hV, hw, kahlerForm_zero_left]

/-- The rescaled transport of finitely many points does not depend on the potential, at levels above
all of them. -/
theorem isRescaledTransport_iff_of_finite {F : ℝ → Set E} (hF : ∀ s ∈ Icc (0 : ℝ) 1, (F s).Finite)
    (hΦ : IsKahlerPotential Φ) {c c' σ : ℝ} {U : E → ℝ → E} (hc : 0 < c) (hc' : 0 < c')
    (h : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ F s, Φ y < c ∧ ‖y‖ ^ 2 / 4 < c') :
    IsRescaledTransport Φ F c σ U ↔ EmbeddedKahler.IsRescaledTransport F c' σ U := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hcpt (a : ℝ) {f g : E → ℝ} (hf : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ F s, f y ≤ a)
      (hfc : IsCompact {p : ℝ × E | p.1 ∈ Icc (0 : ℝ) 1 ∧ p.2 ∈ F p.1 ∧ f p.2 ≤ a})
      (hg : Continuous g) (b : ℝ) :
      IsCompact {p : ℝ × E | p.1 ∈ Icc (0 : ℝ) 1 ∧ p.2 ∈ F p.1 ∧ g p.2 ≤ b} := by
    convert hfc.inter_right (isClosed_le (hg.comp continuous_snd) (continuous_const (y := b)))
      using 1
    ext p
    exact ⟨fun hp => ⟨⟨hp.1, hp.2.1, hf _ hp.1 _ hp.2.1⟩, hp.2.2⟩,
      fun hp => ⟨hp.1.1, hp.1.2.1, hp.2⟩⟩
  constructor <;> intro hU
  · refine ⟨hU.isSmoothFamilyAt, hcpt c (fun s hs y hy => (h s hs y hy).1.le)
      (hU.isCompact_sublevel c) (g := fun y => ‖y‖ ^ 2 / 4) (by fun_prop), hc',
      fun s hs y hy _ => (h s hs y hy).2, hU.rescaling_pos,
      fun u hu s hs he => absurd he (h s hs _ (hu s hs)).2.ne,
      fun y hy _ => hU.start y hy (h 0 h0 y hy).1.le, fun y hy _ s hs => ?_, fun y hy _ s hs => ?_⟩
    · obtain ⟨hus, V, hV, -⟩ := hU.isTransportLine y hy (h 0 h0 y hy).1.le s hs
      refine ⟨hus, V, hV, fun w hw => ?_⟩
      rw [tangent_finite (hF s hs), Submodule.mem_bot] at hw
      simp [hw]
    · obtain ⟨hus, V, hVt, hV, -⟩ := hU.isLiouvilleLine y hy (h 0 h0 y hy).1.le s hs
      refine ⟨hus, V, hVt, hV, fun w hw => ?_⟩
      rw [tangent_finite (hF 1 h1), Submodule.mem_bot] at hw
      simp [hw]
  · refine ⟨hΦ, hU.isSmoothFamilyAt, hcpt c' (fun s hs y hy => (h s hs y hy).2.le)
      (hU.isCompact_sublevel c') hΦ.contDiff.continuous, hc, fun s hs y hy _ => (h s hs y hy).1,
      hU.rescaling_pos, fun u hu s hs he => absurd he (h s hs _ (hu s hs)).1.ne,
      fun y hy _ => hU.start y hy (h 0 h0 y hy).2.le, fun y hy _ s hs => ?_, fun y hy _ s hs => ?_⟩
    · obtain ⟨hus, V, hV, -⟩ := hU.isTransportLine y hy (h 0 h0 y hy).2.le s hs
      refine ⟨hus, V, hV, fun w hw => ?_⟩
      rw [tangent_finite (hF s hs), Submodule.mem_bot] at hw
      rw [hw, kahlerForm_zero_right, liouvilleForm_zero, mul_zero, add_zero]
    · obtain ⟨hus, V, hVt, hV, -⟩ := hU.isLiouvilleLine y hy (h 0 h0 y hy).2.le s hs
      refine ⟨hus, V, hVt, hV, fun w hw => ?_⟩
      rw [tangent_finite (hF 1 h1), Submodule.mem_bot] at hw
      rw [hw, kahlerForm_zero_right, liouvilleForm_zero]

end KahlerPotential
