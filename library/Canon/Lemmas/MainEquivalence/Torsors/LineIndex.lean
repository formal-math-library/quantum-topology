import Canon.Lemmas.ClassicalLanglands.BunUnipotent.Chart
import Canon.Lemmas.MainEquivalence.Reduced.Poles
import Canon.Lemmas.FurtherProofs.BundleQuotient.ChartCohomology
import Canon.Lemmas.FurtherProofs.BundleQuotient.SectionCount
import Canon.Lemmas.FurtherProofs.SemistableCriterion.ExtendedCurve

/-!
# The theorem of Riemann and Roch for a line on two charts of a curve

A unit on the overlap of two charts of a curve glues a line bundle from the trivial bundles. Its
degree is minus the sum of the orders of the unit at the places off the first chart. We compute the
difference of the dimensions of its cohomology in terms of these orders.

## Main results

* `ClassicalLanglands.Picard.TwoChartCurve.IsFunctionField.exists_divisor`: the divisor of the line.
* `ClassicalLanglands.Picard.TwoChartCurve.IsFunctionField.finrank_quotient_sub_finrank_ker`: the
  theorem of Riemann and Roch.
-/

noncomputable section

universe u

open AlgebraicSet CurveField Module TensorProduct

namespace ClassicalLanglands.Picard.TwoChartCurve.IsFunctionField

variable {k F : Type u} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [IsCurveField k F]
  {C : TwoChartCurve k} {ψ : k ⊗[k] C.A →ₐ[k] F}

/-- **The divisor of the line of a unit**: a function glued from functions on the two charts by the
unit is a function with bounded poles. -/
theorem exists_divisor (hψ : IsFunctionField ψ) {u : C.A} (hu : IsUnit u) :
    ∃ D : Place k F →₀ ℤ,
      degree D = -∑ᶠ (x : Place k F) (_ : ψ (C.coord k) ∉ x.ring), ord x (ψ (1 ⊗ₜ u)) ∧
      (∀ v, (∃ a, ψ (1 ⊗ₜ a) = v) ↔ ∀ x : Place k F, ψ (C.coord k) ∈ x.ring →
        (ψ (C.coord k))⁻¹ ∈ x.ring → v ∈ divisorLattice D x) ∧
      (∀ v, (∃ a, ψ (1 ⊗ₜ C.i₀ a) = v) ↔
        ∀ x : Place k F, ψ (C.coord k) ∈ x.ring → v ∈ divisorLattice D x) ∧
      ∀ v, (∃ a, ψ (1 ⊗ₜ (u * C.i₁ a)) = v) ↔
        ∀ x : Place k F, (ψ (C.coord k))⁻¹ ∈ x.ring → v ∈ divisorLattice D x := by
  classical
  have := isDedekindDomain_self_tensor k C.A₀
  have := isDedekindDomain_self_tensor k C.A₁
  set t := ψ (C.coord k)
  let i : C.A →ₐ[k] F := ψ.comp Algebra.TensorProduct.includeRight
  have hu₀ : i u ≠ 0 := (hu.map i).ne_zero
  let D : Place k F →₀ ℤ := Finsupp.onFinset (finite_setOf_notMem t).toFinset
    (fun x ↦ if t ∈ x.ring then 0 else -ord x (i u)) fun x hx ↦ by
      simp only [Set.Finite.mem_toFinset]
      exact fun h ↦ hx (if_pos h)
  have hψ' {x : Place k F} (h : t ∈ x.ring) (h' : t⁻¹ ∈ x.ring) (z) : ψ z ∈ x.ring :=
    (hψ.mem_range_iff _).1 ⟨z, rfl⟩ x h h'
  have h₀ {x : Place k F} (h : t ∈ x.ring) (f : F) : f ∈ divisorLattice D x ↔ f ∈ x.ring := by
    rw [divisorLattice, show D x = 0 from if_pos h, neg_zero, ordGE_zero, mem_regular]
  have h₁ {x : Place k F} (h : t⁻¹ ∈ x.ring) (f : F) :
      f ∈ divisorLattice D x ↔ (i u)⁻¹ * f ∈ x.ring := by
    have hD : D x = -ord x (i u) := by
      refine ite_eq_right_iff.2 fun h' ↦ ?_
      obtain ⟨u, rfl⟩ := hu
      have h₂ : i ↑u⁻¹ ∈ x.ring := hψ' h' h (1 ⊗ₜ ↑u⁻¹)
      rw [map_units_inv, mem_ring_iff x (inv_ne_zero hu₀), ord_inv] at h₂
      have h₃ := (mem_ring_iff x hu₀).1 (hψ' h' h (1 ⊗ₜ ↑u))
      omega
    rw [divisorLattice, hD, neg_neg, mem_ordGE]
    rcases eq_or_ne f 0 with rfl | hf
    · simp
    rw [mem_ring_iff x (mul_ne_zero (inv_ne_zero hu₀) hf), ord_mul x (inv_ne_zero hu₀) hf, ord_inv,
      or_iff_right hf]
    omega
  refine ⟨D, ?_, fun v ↦ ?_, fun v ↦ ?_, fun v ↦ ?_⟩
  · rw [degree_eq_finsum, ← finsum_neg_distrib]
    refine finsum_congr fun x ↦ ?_
    rw [finsum_eq_if]
    change (if t ∈ x.ring then 0 else -ord x (i u)) = -(if t ∉ x.ring then ord x (i u) else 0)
    split_ifs <;> simp_all
  · refine ((Algebra.TensorProduct.lid k C.A).symm.surjective.exists.symm.trans
      (hψ.mem_range_iff v)).trans (forall₂_congr fun x h ↦ forall_congr' fun _ ↦ (h₀ h v).symm)
  · refine ((Algebra.TensorProduct.lid k C.A₀).symm.surjective.exists.symm.trans
      (hψ.mem_range_iff₀ v)).trans (forall₂_congr fun x h ↦ (h₀ h v).symm)
  · refine Iff.trans (exists_congr fun a ↦ ?_)
      (((Algebra.TensorProduct.lid k C.A₁).symm.surjective.exists.symm.trans
        (hψ.mem_range_iff₁ ((i u)⁻¹ * v))).trans (forall₂_congr fun x h ↦ (h₁ h v).symm))
    rw [eq_inv_mul_iff_mul_eq₀ hu₀]
    exact (congrArg (· = v) (map_mul i u (C.i₁ a))).to_iff

/-- **Riemann–Roch for the line of a unit** on two charts. -/
theorem finrank_quotient_sub_finrank_ker (hψ : IsFunctionField ψ) {u : C.A} (hu : IsUnit u) :
    (finrank k (C.A ⧸ (LinearMap.range C.i₀.toLinearMap ⊔
        LinearMap.range (LinearMap.mulLeft k u ∘ₗ C.i₁.toLinearMap))) : ℤ) -
      finrank k (LinearMap.ker (BunUnipotent.lineDifference (CommAlgCat.ofHom C.i₀)
        (CommAlgCat.ofHom C.i₁) u)) = genus k F - 1 +
          ∑ᶠ (x : Place k F) (_ : ψ (C.coord k) ∉ x.ring), ord x (ψ (1 ⊗ₜ u)) ∧
    (0 < ∑ᶠ (x : Place k F) (_ : ψ (C.coord k) ∉ x.ring), ord x (ψ (1 ⊗ₜ u)) →
      finrank k (LinearMap.ker (BunUnipotent.lineDifference (CommAlgCat.ofHom C.i₀)
        (CommAlgCat.ofHom C.i₁) u)) = 0) := by
  have := isDedekindDomain_self_tensor k C.A₀
  have := isDedekindDomain_self_tensor k C.A₁
  obtain ⟨D, hD, hE, hE₀, hE₁⟩ := hψ.exists_divisor hu
  let l : C.A →ₗ[k] F := (ψ.comp Algebra.TensorProduct.includeRight).toLinearMap
  have hl : Function.Injective l := hψ.injective.comp
    (Algebra.TensorProduct.lid k C.A).symm.injective
  obtain ⟨e⟩ := CurveField.nonempty_quotient_equiv_H1 (isLatticeFamily_divisorLattice D)
    hψ.transcendental (E := LinearMap.range l) (E₀ := LinearMap.range (l ∘ₗ C.i₀.toLinearMap))
    (E₁ := LinearMap.range (l ∘ₗ LinearMap.mulLeft k u ∘ₗ C.i₁.toLinearMap)) hE hE₀ hE₁
  let e' := (Submodule.Quotient.equiv (LinearMap.range C.i₀.toLinearMap ⊔
    LinearMap.range (LinearMap.mulLeft k u ∘ₗ C.i₁.toLinearMap)) _ (LinearEquiv.ofInjective l hl)
      (by
        ext ⟨_, x, rfl⟩
        rw [LinearMap.range_comp _ l, LinearMap.range_comp _ l, ← Submodule.map_sup,
          Submodule.mem_comap]
        exact ⟨fun ⟨y, hy, h⟩ ↦ ⟨y, hy, congrArg Subtype.val h⟩,
          fun ⟨y, hy, h⟩ ↦ ⟨y, hy, Subtype.ext h⟩⟩)).trans e
  let d := BunUnipotent.lineDifference (CommAlgCat.ofHom C.i₀) (CommAlgCat.ofHom C.i₁) u
  let f : LinearMap.ker d →ₗ[k] F :=
    l ∘ₗ C.i₀.toLinearMap ∘ₗ LinearMap.fst k C.A₀ C.A₁ ∘ₗ Submodule.subtype _
  have hd (p : C.A₀ × C.A₁) : p ∈ LinearMap.ker d ↔ C.i₀ p.1 = u * C.i₁ p.2 :=
    (congrArg (· = 0) (sub_eq_add_neg (C.i₀ p.1) (u * C.i₁ p.2)).symm).to_iff.trans sub_eq_zero
  have hf : Function.Injective f := fun p q hpq ↦ by
    have h : p.1.1 = q.1.1 := C.injective₀ (hl hpq)
    refine Subtype.ext (Prod.ext h (C.injective₁ (hu.mul_right_injective ?_)))
    exact ((hd p).1 p.2).symm.trans ((congrArg C.i₀ h).trans ((hd q).1 q.2))
  have hr : LinearMap.range f = H0 (divisorLattice D) := by
    ext z
    rw [mem_H0]
    constructor
    · rintro ⟨p, rfl⟩ x
      rcases x.ring.mem_or_inv_mem (ψ (C.coord k)) with hx | hx
      · exact (hE₀ _).1 ⟨p.1.1, rfl⟩ x hx
      · exact (hE₁ _).1 ⟨p.1.2, congrArg l ((hd p).1 p.2).symm⟩ x hx
    · intro hz
      obtain ⟨a, ha⟩ := (hE₀ z).2 fun x _ ↦ hz x
      obtain ⟨b, hb⟩ := (hE₁ z).2 fun x _ ↦ hz x
      exact ⟨⟨(a, b), (hd _).2 (hl (ha.trans hb.symm))⟩, ha⟩
  have hk : finrank k (LinearMap.ker d) = finrank k (H0 (divisorLattice D)) :=
    ((LinearEquiv.ofInjective f hf).trans (LinearEquiv.ofEq _ _ hr)).finrank_eq
  have h := chi_divisorLattice D
  rw [chi, hD] at h
  rw [e'.finrank_eq, hk]
  refine ⟨by linarith, fun h0 ↦ ?_⟩
  rw [H0_divisorLattice_eq_bot (by rw [hD]; omega), finrank_bot]

end ClassicalLanglands.Picard.TwoChartCurve.IsFunctionField
