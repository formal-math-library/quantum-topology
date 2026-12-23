import Canon.Lemmas.SatakeTheory.Existence.Spinor.SelfAdjointDet
import Canon.Lemmas.SatakeTheory.Existence.Spinor.CliffordMaps
import Canon.Lemmas.SatakeTheory.Existence.Spinor.SpinorDeterminant

/-!
# Changes of the quadratic form and determinants of spinors

Let two quadratic forms on a module correspond under a self-adjoint map that keeps two lattices.
The determinant of a spinor is the one of its image for the other form.

## Main definitions

* `SatakeTheory.KeepsStages`: maps that keep arbitrarily small stages.

## Main results

* `SatakeTheory.IsSpinorDet.eq_of_selfAdjoint`
-/

noncomputable section

universe u

open scoped ExteriorAlgebra
open CliffordAlgebra QuadraticMap exteriorPower LanglandsStatement LanglandsStatement.RankedDet
  LanglandsSpectral

namespace SatakeTheory

variable {R A : Type u} [CommRing R] [CommRing A] [Algebra R A] {N₀ N₁ V : Type u}
  [AddCommGroup N₀] [Module A N₀] [Module R N₀] [IsScalarTower R A N₀] [AddCommGroup N₁]
  [Module A N₁] [Module R N₁] [IsScalarTower R A N₁] [AddCommGroup V] [Module R V]
  {Q Q' : QuadraticForm R V} {j₀ : N₀ →ₗ[R] V} {j₁ : N₁ →ₗ[R] V} {J : Ideal A}
  {Γ : Submodule A (N₀ × N₁)}

variable (Q j₀ J Γ) in
/-- Arbitrarily small stages with dual systems are kept by the map. -/
def KeepsStages (v : V →ₗ[R] V) : Prop :=
  ∀ s : Stage R J Γ, ∃ t : Stage R J Γ, t.1.1 ≤ s.1.1 ∧
    (∀ p ∈ t.1.1, ∃ q ∈ t.1.1, j₀ q.1 = v (j₀ p.1)) ∧ ∃ (e : Fin t.1.2 → N₀) (f : Fin t.1.2 → V),
      IsDualSystem Q (LinearMap.range j₀) (fun i => j₀ (e i)) f ∧
        ∀ x, x ∈ t.1.1.map (LinearMap.fst A N₀ N₁) ↔ ∀ i, polar Q (j₀ x) (f i) = 0

/-- Multiplications keep all stages. -/
theorem IsPolarised.keepsStages_of_smul (H : IsPolarised Q j₀ j₁ J Γ) {a : A} {v : V →ₗ[R] V}
    (h : ∀ x, j₀ (a • x) = v (j₀ x)) : KeepsStages Q j₀ J Γ v := fun s =>
  (H.exists_system s ∅).imp fun t ht => ⟨ht.1, fun p hp => ⟨a • p, t.1.1.smul_mem a hp, h _⟩,
    ht.2.imp fun _ => Exists.imp fun _ hf => ⟨hf.1, hf.2.2⟩⟩

omit [Algebra R A] [IsScalarTower R A N₀] in
/-- Multiplications by units keep the lattice. -/
theorem map_range_eq_of_smul {a : Aˣ} {v : V →ₗ[R] V} (h : ∀ x, j₀ ((a : A) • x) = v (j₀ x)) :
    (LinearMap.range j₀).map v = LinearMap.range j₀ := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨_, h x⟩
  · rintro _ ⟨x, rfl⟩
    exact ⟨_, ⟨(↑a⁻¹ : A) • x, rfl⟩, by rw [← h, smul_smul, Units.mul_inv, one_smul]⟩

/-- The top powers of the maps of a spinor and of its image at a small stage. -/
theorem exists_ιMulti_eq_of_selfAdjoint [Invertible (2 : R)] (H : IsPolarised Q j₀ j₁ J Γ)
    (H' : IsPolarised Q' j₀ j₁ J Γ) {v : V →ₗ[R] V}
    (hself : ∀ x y, polar Q (v x) y = polar Q x (v y))
    (h₀ : (LinearMap.range j₀).map v = LinearMap.range j₀) (hst : KeepsStages Q j₀ J Γ v)
    {ρ ρ' : V ≃ₗ[R] V} {ν ν' ε ε' : Rˣ} {c : (CliffordAlgebra Q)ˣ} {c' : (CliffordAlgebra Q')ˣ}
    (hc : IsSpinor Q ρ ν ε c) (hc' : IsSpinor Q' ρ' ν' ε' c')
    (hρ : (LinearMap.range j₀).map (ρ : V →ₗ[R] V) = LinearMap.range j₁) {r r' : N₀ →ₗ[R] N₁}
    (hr : ∀ x, j₁ (r x) = ρ (j₀ x)) (hr' : ∀ x, j₁ (r' x) = ρ' (j₀ x))
    (hρρ : ∀ x, ρ' (v x) = v (ρ x)) :
    ∃ t : Stage R J Γ, FixesStage r t.1.1 ∧ FixesStage r' t.1.1 ∧ ∃ e : Fin t.1.2 → N₀,
      (∀ x, ∃ b : Fin t.1.2 → R, x - ∑ i, b i • e i ∈ t.1.1.map (LinearMap.fst A N₀ N₁)) ∧
      ιMulti R t.1.2
          (fun i => (t.1.1.map (LinearMap.snd A N₀ N₁)).mkQ.restrictScalars R (r' (e i))) =
        ιMulti R t.1.2
          (fun i => (t.1.1.map (LinearMap.snd A N₀ N₁)).mkQ.restrictScalars R (r (e i))) := by
  obtain ⟨s⟩ := H.nonempty
  obtain ⟨t₁, -, f₁⟩ := H.exists_fixesStage hc hr s
  obtain ⟨t₂, h₂₁, f₂⟩ := H'.exists_fixesStage hc' hr' t₁
  obtain ⟨t, hts, hvt, e, f, hef, ht⟩ := hst t₂
  have f₁ := f₁.mono (hts.trans h₂₁)
  have f₂ := f₂.mono hts
  -- the map on the first lattice
  choose a ha using fun x : N₀ => h₀.le ⟨j₀ x, ⟨x, rfl⟩, rfl⟩
  refine ⟨t, f₁, f₂, fun i => a (e i), fun x => ?_, ?_⟩
  · obtain ⟨_, ⟨y, rfl⟩, hy⟩ := h₀.ge ⟨x, rfl⟩
    obtain ⟨p, hp, hpy⟩ := mk_eq_sum_smul hef ht y
    obtain ⟨q, hq, hqp⟩ := hvt p hp
    refine ⟨fun i => polar Q (j₀ y) (f i), q, hq, H.injective₀ (hqp.trans ?_)⟩
    rw [show p.1 = _ from hpy]
    simp only [map_sub, map_sum, map_smul, hy, ha]
  have hy (i : Fin t.1.2) : ∃ y, r y = r' (a (e i)) := by
    obtain ⟨_, ⟨y, rfl⟩, hy⟩ := hρ.ge ⟨r' (a (e i)), rfl⟩
    exact ⟨y, H.injective₁ ((hr y).trans hy)⟩
  choose y hy using hy
  let π₁ := (t.1.1.map (LinearMap.snd A N₀ N₁)).mkQ.restrictScalars R
  have e₁ := alternatingMap_sum_smul (ιMulti R t.1.2) (fun j => π₁ (r (e j)))
    (Matrix.of fun i j => polar Q (j₀ (y i)) (f j))
  have e₂ := alternatingMap_sum_smul (ιMulti R t.1.2) (fun j => π₁ (r (e j)))
    (Matrix.of fun i j => polar Q (j₀ (a (e i))) (f j))
  simp only [Matrix.of_apply, ← f₁.mk_apply_eq_sum hef ht, π₁] at e₁ e₂
  have hdet : (Matrix.of fun i j => polar Q (v (j₀ (e i))) (f j)).det =
      (Matrix.of fun i j => polar Q (v (ρ (j₀ (e i)))) (ρ (f j))).det := by
    refine det_polar_eq_of_isometry H.isLagrangian hef hself ?_ ?_ hc.map_form ?_ ?_
    · rintro _ ⟨x, rfl⟩
      exact ⟨_, ha x⟩
    · rintro _ ⟨⟨x, rfl⟩, hx⟩
      obtain ⟨p, hp, rfl⟩ := (ht x).2 hx
      obtain ⟨q, hq, hqp⟩ := hvt p hp
      exact hqp ▸ ⟨⟨_, rfl⟩, (ht _).1 ⟨q, hq, rfl⟩⟩
    · rintro _ ⟨⟨x, rfl⟩, hx⟩
      obtain ⟨p, hp, rfl⟩ := (ht x).2 hx
      exact (hr p.1).symm.trans ((congrArg j₁ (f₁ p hp)).trans ((H.mem_iff p).1 (t.2.1 hp)).symm)
    · rintro _ ⟨x, rfl⟩
      obtain ⟨_, ⟨z, rfl⟩, hz⟩ := hρ.ge ⟨r' (a x), rfl⟩
      exact ⟨_, ⟨z, rfl⟩, by rw [← hρρ, ← ha, ← hr']; exact hz.symm⟩
  simp only [← hy]
  rw [e₁, e₂]
  simp only [ha]
  rw [hdet]
  congr 2
  ext i j
  simp only [Matrix.of_apply]
  rw [← hc.polar_eq, ← hr, hy, hr', ha, hρρ]

/-- **The determinant of a spinor is the one of its image for the other form.** -/
theorem IsSpinorDet.eq_of_selfAdjoint [Invertible (2 : R)] (H : IsPolarised Q j₀ j₁ J Γ)
    (H' : IsPolarised Q' j₀ j₁ J Γ) {v : V →ₗ[R] V} (hv : ∀ x, Q' (v x) = Q x)
    (hself : ∀ x y, polar Q (v x) y = polar Q x (v y))
    (h₀ : (LinearMap.range j₀).map v = LinearMap.range j₀) (hst : KeepsStages Q j₀ J Γ v)
    {c : (CliffordAlgebra Q)ˣ} {c' : (CliffordAlgebra Q')ˣ}
    (hc : (c' : CliffordAlgebra Q') = cliffordMap v hv c) {ω ω' : rankedDetLine R J Γ}
    (hω : IsSpinorDet Q j₀ j₁ c ω.1) (hω' : IsSpinorDet Q' j₀ j₁ c' ω'.1) : ω' = ω :=
  hω.elim fun _ h => h.elim fun ν h => h.elim fun _ h => h.elim fun _ h => hω'.elim fun _ h' =>
    h'.elim fun _ h' => h'.elim fun _ h' => h'.elim fun _ h' =>
      (exists_ιMulti_eq_of_selfAdjoint H H' hself h₀ hst h.1 h'.1 h.2.1 h.2.2.1 h'.2.2.1
        (h.1.of_cliffordMap v hv h'.1 hc).1).elim fun t ht => ht.2.2.elim fun _ he =>
          (bijective_atStage H.eq_zero_fst H.eq_zero_snd H.directed t).1
            ((h.2.2.2.eq_smul_of_ιMulti h'.2.2.2 ht.1 ht.2.1 he.1 (by
              rw [he.2, one_mul, (h.1.of_cliffordMap v hv h'.1 hc).2]
              rfl)).trans (one_smul R _))

end SatakeTheory
