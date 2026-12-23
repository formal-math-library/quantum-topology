/-
The class of a graph on a vertical slice.
-/
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.Graph

/-!
# The class of a graph on a vertical slice

Where integration over a product takes on cross products the product of the integrals, the class
of the graph of a map `g : P → Y` restricts to each slice `Y × {p}` as a class of integral one:
expand it in cross products with the cohomology of `Y` and integrate against the classes of `P`.

## Main results

* `StableMappingClass.Recon.integral_pullback_slice_eq_one`.
-/

open AlgebraicTopology Set Topology DirectSum ModuliIntersectionData
open StableMappingClass.Moduli

universe u

noncomputable section

namespace StableMappingClass.Recon

variable {Y P : Type u} [TopologicalSpace Y] [TopologicalSpace P] [T2Space Y] [CompactSpace Y]
  [T2Space P] [CompactSpace P] [ConnectedSpace P] {dY dP : ℕ} {wY : Y → ℕ}
  {cY : Y → OrbifoldChart dY Y} {wP : P → ℕ} {cP : P → OrbifoldChart dP P}

omit [T2Space Y] [CompactSpace Y] [T2Space P] [CompactSpace P] [ConnectedSpace P] in
/-- Classes of the second factor of positive degree vanish on a slice. -/
theorem pullback_slice_pullSnd_eq_zero (p₀ : P) {k : ℕ} (hk : k ≠ 0)
    (b : singularCohomologyB ℂ P ℂ k) :
    ComplexCohomology.pullback (slice (Y := Y) p₀)
      (pullSnd (X := Y) (ComplexCohomology.of k b)) = 0 := by
  have := subsingleton_singularCohomology_of_subsingleton (R := ℂ) (A := ℂ) (X := PUnit.{u + 1}) hk
  let c₁ : C(Y, PUnit.{u + 1}) := ContinuousMap.const Y PUnit.unit
  let c₂ : C(PUnit.{u + 1}, P) := ContinuousMap.const PUnit.{u + 1} p₀
  have h : ComplexCohomology.pullback c₂ (ComplexCohomology.of k b) = 0 :=
    (singularCohomologyRingMap_of ℂ c₂ k b).trans
      ((congrArg _ (Subsingleton.elim _ 0)).trans (map_zero _))
  have h' : ComplexCohomology.pullback (slice (Y := Y) p₀)
      (pullSnd (X := Y) (ComplexCohomology.of k b)) =
      ComplexCohomology.pullback c₁ (ComplexCohomology.pullback c₂ (ComplexCohomology.of k b)) :=
    (singularCohomologyRingMap_map ℂ _ _ _).trans (singularCohomologyRingMap_map ℂ c₂ c₁ _).symm
  rw [h', h, map_zero]

/-- A cross product of degree the dimension of `Y` against a class of `P`. -/
theorem integral_slice_cross (hY : IsOrbifoldAtlas wY cY) (hP : IsOrbifoldAtlas wP cP) (p₀ : P)
    {p : ℕ} (hp : p ≤ 2 * dY) (a : singularCohomologyB ℂ Y ℂ p)
    (b : singularCohomologyB ℂ P ℂ (2 * dY - p)) (θ : ComplexCohomology P) :
    hY.integral (ComplexCohomology.of p a) *
        hP.integral (ComplexCohomology.of (2 * dY - p) b * θ) =
      hY.integral (ComplexCohomology.pullback (slice p₀)
        (pullFst (Y := P) (ComplexCohomology.of p a) *
          pullSnd (X := Y) (ComplexCohomology.of (2 * dY - p) b))) * hP.integral θ := by
  have h1 : ComplexCohomology.pullback (slice p₀) (pullFst (Y := P) (ComplexCohomology.of p a)) =
      ComplexCohomology.of p a :=
    (singularCohomologyRingMap_map ℂ _ _ _).trans
      (AlgHom.congr_fun (singularCohomologyRingMap_id (X := Y) ℂ) _)
  rw [map_mul (ComplexCohomology.pullback (slice p₀)), h1]
  rcases hp.eq_or_lt with rfl | hlt
  · have hb : ∀ (k : ℕ) (b : singularCohomologyB ℂ P ℂ k), k = 0 →
        ∃ r : ℂ, ComplexCohomology.of k b = r • (1 : ComplexCohomology P) := by
      rintro k b rfl
      exact hP.exists_eq_smul_one b
    obtain ⟨r, hr⟩ := hb _ b (Nat.sub_self _)
    rw [hr]
    simp only [map_smul, map_one, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_eq_mul]
    ring
  · rw [pullback_slice_pullSnd_eq_zero p₀ (Nat.sub_ne_zero_of_lt hlt), mul_zero, map_zero,
      zero_mul, hY.integral_of_ne (Nat.ne_of_lt hlt), zero_mul]

/-- Two functionals agreeing on terms agree on their sums. -/
private theorem sum_transfer {ι : Type*} [Fintype ι] {κ : ι → Type*} [∀ p, Fintype (κ p)]
    {A C : Type*} [Semiring A] [Semiring C] [Algebra ℂ A] [Algebra ℂ C] (Φ : C →ₐ[ℂ] A)
    (J : A →ₗ[ℂ] ℂ) (K : C →ₗ[ℂ] ℂ) (s : ∀ p, κ p → C) (γ : C) (r : ℂ)
    (h : ∀ p i, K (s p i * γ) = J (Φ (s p i)) * r) :
    K ((∑ p, ∑ i, s p i) * γ) = J (Φ (∑ p, ∑ i, s p i)) * r := by
  simp only [Finset.sum_mul, map_sum, h]

/-- **The class of a graph has integral one on a vertical slice.** -/
theorem integral_pullback_slice_eq_one (hY : IsOrbifoldAtlas wY cY) (hP : IsOrbifoldAtlas wP cP)
    (hdY : dY ≠ 0) (hP0 : hP.integral ≠ 0)
    (hcross : ∀ a b, (hY.prod hP).integral (pullFst (Y := P) a * pullSnd (X := Y) b) =
      hY.integral a * hP.integral b)
    (g : C(P, Y)) {c : singularCohomologyB ℂ (Y × P) ℂ (2 * dY)}
    (hc : IsPushforward (⟨fun z => (g z, z), by fun_prop⟩ : C(P, Y × P)) hP.integral
      (hY.prod hP).integral 1 (ComplexCohomology.of (2 * dY) c)) (p₀ : P) :
    hY.integral (ComplexCohomology.pullback (slice p₀) (ComplexCohomology.of (2 * dY) c)) = 1 := by
  classical
  obtain ⟨θ, hθ⟩ : ∃ θ, hP.integral θ ≠ 0 := by
    by_contra! h
    exact hP0 (LinearMap.ext fun x => h x)
  have := fun p : Fin (2 * dY + 1) => hY.finiteDimensional_cohomology hdY p
  obtain ⟨bs, -⟩ : ∃ _ : ∀ p : Fin (2 * dY + 1), Module.Basis
      (Fin (Module.finrank ℂ (singularCohomologyB ℂ Y ℂ p))) ℂ (singularCohomologyB ℂ Y ℂ p),
      True :=
    ⟨fun _ => Module.finBasis ℂ _, trivial⟩
  obtain ⟨v, hv⟩ := exists_coordinates bs c
  have hθ' : ComplexCohomology.pullback (⟨fun z => (g z, z), by fun_prop⟩ : C(P, Y × P))
      (pullSnd (X := Y) θ) = θ :=
    (singularCohomologyRingMap_map ℂ (⟨Prod.snd, continuous_snd⟩ : C(Y × P, P))
      (⟨fun z => (g z, z), by fun_prop⟩ : C(P, Y × P)) θ).trans
      (AlgHom.congr_fun (singularCohomologyRingMap_id (X := P) ℂ) θ)
  have hdef := hc (pullSnd (X := Y) θ)
  rw [hθ'] at hdef
  have key := sum_transfer (ComplexCohomology.pullback (slice (Y := Y) p₀)) hY.integral
    (hY.prod hP).integral (fun (p : Fin (2 * dY + 1)) i =>
      pullFst (Y := P) (ComplexCohomology.of (p : ℕ) (bs p i)) *
      pullSnd (X := Y) (ComplexCohomology.of (2 * dY - p) (v p i)))
    (pullSnd (X := Y) θ) (hP.integral θ) fun p i => by
      rw [mul_assoc (pullFst _), ← map_mul (pullSnd (X := Y)), hcross,
        integral_slice_cross hY hP p₀ (Nat.lt_succ_iff.1 p.isLt)]
  rw [← hv] at key
  rw [one_mul] at hdef
  exact mul_right_cancel₀ hθ ((key.symm.trans hdef).trans (one_mul _).symm)

end StableMappingClass.Recon
