import Canon.Lemmas.MainEquivalence.Higgs.Forms
import Canon.MainEquivalence.SplitPair

/-!
# Split pairs of torus bundles on two charts of a curve

A linear form on the first cohomology of a line bundle on a curve is given by a differential, by
Serre duality. So a bundle under a torus, glued from trivial ones on two charts, with linear forms
on the first cohomology of the lines of some characters is a split pair.

## Main results

* `ClassicalLanglands.Picard.TwoChartCurve.IsFunctionField.exists_eq_finsum_placeResidue`
* `ClassicalLanglands.Picard.TwoChartCurve.IsFunctionField.finsum_placeResidue_eq_zero`
* `ClassicalLanglands.Picard.TwoChartCurve.IsFunctionField.exists_splitPair`
-/

noncomputable section

universe u

open AlgebraicSet CurveField KaehlerDifferential Module TensorProduct

namespace ClassicalLanglands.Picard.TwoChartCurve.IsFunctionField

variable {k F : Type u} [Field k] [IsAlgClosed k] [CharZero k] [Field F] [Algebra k F]
  [IsCurveField k F] {C : TwoChartCurve k} [IsDedekindDomain (k ⊗[k] C.A₀)]
  [IsDedekindDomain (k ⊗[k] C.A₁)] {ψ : k ⊗[k] C.A →ₐ[k] F}

/-- **Serre duality for a line on two charts**: a linear form on the functions on the overlap that
kills the trivial cocycles of the line is a sum of residues. -/
theorem exists_eq_finsum_placeResidue (hψ : IsFunctionField ψ) {u : C.A} (hu : IsUnit u)
    {l : Dual k C.A} (h₀ : ∀ a, l (C.i₀ a) = 0) (h₁ : ∀ a, l (u * C.i₁ a) = 0) :
    ∃ η : Ω[F⁄k], (∀ x : Place k F, ψ (C.coord k) ∈ x.ring → η ∈ regularForms x) ∧
      (∀ x : Place k F, ψ (C.coord k) ∉ x.ring → ψ (1 ⊗ₜ u) • η ∈ regularForms x) ∧
      ∀ a, l a = ∑ᶠ (x : Place k F) (_ : ψ (C.coord k) ∉ x.ring),
        placeResidue x (ψ (1 ⊗ₜ a) • η) := by
  classical
  let t := ψ (C.coord k)
  let i : C.A →ₐ[k] F := ψ.comp Algebra.TensorProduct.includeRight
  have hi : Function.Injective i := hψ.injective.comp
    (Algebra.TensorProduct.lid k C.A).symm.injective
  have hi' (z : k ⊗[k] C.A) : ψ z = i (Algebra.TensorProduct.lid k C.A z) :=
    congrArg ψ ((Algebra.TensorProduct.lid k C.A).symm_apply_apply z).symm
  have hu₀ : i u ≠ 0 := (hu.map i).ne_zero
  let D : Place k F →₀ ℤ := Finsupp.onFinset (finite_setOf_notMem t).toFinset
    (fun x ↦ if t ∈ x.ring then 0 else -ord x (i u)) fun x hx ↦ by
      simp only [Set.Finite.mem_toFinset]
      exact fun h ↦ hx (if_pos h)
  have hD {x : Place k F} (h : t ∈ x.ring) (f : F) : f ∈ divisorLattice D x ↔ f ∈ x.ring := by
    rw [divisorLattice, show D x = 0 from if_pos h, neg_zero, ordGE_zero, mem_regular]
  have hD' {x : Place k F} (h : t ∉ x.ring) (f : F) :
      f ∈ divisorLattice D x ↔ (i u)⁻¹ * f ∈ x.ring := by
    rw [divisorLattice, show D x = -ord x (i u) from if_neg h, neg_neg, mem_ordGE]
    rcases eq_or_ne f 0 with rfl | hf
    · simp
    rw [mem_ring_iff x (mul_ne_zero (inv_ne_zero hu₀) hf), ord_mul x (inv_ne_zero hu₀) hf, ord_inv,
      or_iff_right hf]
    omega
  have hL := isLatticeFamily_divisorLattice D
  let S : Submodule k F := LinearMap.range i.toLinearMap
  let e : C.A ≃ₗ[k] S := LinearEquiv.ofInjective i.toLinearMap hi
  have hS (v : F) : v ∈ S ↔
      ∀ x : Place k F, t ∈ x.ring → t⁻¹ ∈ x.ring → v ∈ divisorLattice D x := by
    refine Iff.trans ?_ ((hψ.mem_range_iff v).trans (forall_congr' fun x ↦ forall_congr' fun h ↦
      forall_congr' fun _ ↦ (hD h v).symm))
    refine ⟨fun ⟨a, ha⟩ ↦ ⟨1 ⊗ₜ a, ha⟩, fun ⟨z, hz⟩ ↦ ⟨_, (hi' z).symm.trans hz⟩⟩
  have he (a : C.A) (v : S) (h : i a = v) : e.symm v = a :=
    (e.symm_apply_eq).2 (Subtype.ext h.symm)
  have hu₁ {x : Place k F} (h : t ∈ x.ring) (h' : t⁻¹ ∈ x.ring) : (i u)⁻¹ ∈ x.ring := by
    obtain ⟨u, rfl⟩ := hu
    rw [inv_eq_of_mul_eq_one_right (b := i ↑u⁻¹) (by rw [← map_mul, Units.mul_inv, map_one])]
    exact (hψ.mem_range_iff _).1 ⟨1 ⊗ₜ ↑u⁻¹, rfl⟩ x h h'
  have g₀ (v : S) (hv : ∀ x : Place k F, t ∈ x.ring → (v : F) ∈ divisorLattice D x) :
      (l ∘ₗ e.symm.toLinearMap) v = 0 := by
    obtain ⟨z, hz⟩ := (hψ.mem_range_iff₀ (v : F)).2 fun x h ↦ (hD h v).1 (hv x h)
    obtain ⟨a, rfl⟩ := (Algebra.TensorProduct.lid k C.A₀).symm.surjective z
    exact (congrArg l (he (C.i₀ a) v hz)).trans (h₀ a)
  have g₁ (v : S) (hv : ∀ x : Place k F, t⁻¹ ∈ x.ring → (v : F) ∈ divisorLattice D x) :
      (l ∘ₗ e.symm.toLinearMap) v = 0 := by
    obtain ⟨z, hz⟩ := (hψ.mem_range_iff₁ ((i u)⁻¹ * v)).2 fun x h ↦ by
      by_cases h' : t ∈ x.ring
      · exact mul_mem (hu₁ h' h) ((hD h' v).1 (hv x h))
      · exact (hD' h' v).1 (hv x h)
    obtain ⟨a, rfl⟩ := (Algebra.TensorProduct.lid k C.A₁).symm.surjective z
    refine (congrArg l (he (u * C.i₁ a) v ?_)).trans (h₁ a)
    rw [map_mul, ← eq_inv_mul_iff_mul_eq₀ hu₀]
    exact hz
  obtain ⟨φ, hφ, h⟩ := hL.exists_dualForms_eq (t := t) hS (l ∘ₗ e.symm.toLinearMap) g₀ g₁
  refine ⟨φ 1, fun x hx ↦ hφ x 1 ((hD hx 1).2 (one_mem _)), fun x hx ↦ ?_, fun a ↦ ?_⟩
  · rw [← map_smul]
    refine hφ x _ ((hD' hx _).2 ?_)
    rw [smul_eq_mul, mul_one, show ψ (1 ⊗ₜ u) = i u from rfl, inv_mul_cancel₀ hu₀]
    exact one_mem _
  · refine (congrArg l (he a (e a) rfl)).symm.trans ((h (e a)).trans ?_)
    rw [formPairing_apply]
    refine finsum_congr fun x ↦ ?_
    rw [← map_smul, smul_eq_mul, mul_one]
    refine Eq.trans ?_ finsum_eq_if.symm
    by_cases hx : t ∈ x.ring
    · rw [poleAdele_of_mem _ _ _ hx, map_zero, map_zero, if_neg (not_not.2 hx)]
    · rw [poleAdele_of_notMem _ _ _ hx, if_pos hx]
      rfl

/-- **Trivial cocycles of a line** have sum of residues zero against a regular differential with
values in the dual line. -/
theorem finsum_placeResidue_eq_zero (hψ : IsFunctionField ψ) {η : Ω[F⁄k]}
    (h₀ : ∀ y : Place k F, ψ (C.coord k) ∈ y.ring → η ∈ regularForms y) {u : C.A}
    (h₁ : ∀ y : Place k F, ψ (C.coord k) ∉ y.ring → ψ (1 ⊗ₜ u) • η ∈ regularForms y) {a : C.A}
    (ha : a ∈ LinearMap.range C.i₀.toLinearMap ⊔
      LinearMap.range (LinearMap.mulLeft k u ∘ₗ C.i₁.toLinearMap)) :
    ∑ᶠ (y : Place k F) (_ : ψ (C.coord k) ∉ y.ring), placeResidue y (ψ (1 ⊗ₜ a) • η) = 0 := by
  let R : Ω[F⁄k] →ₗ[k] k := ∑ y ∈ (finite_setOf_notMem (k := k) (ψ (C.coord k))).toFinset,
    placeResidue y
  have hR (ω : Ω[F⁄k]) :
      ∑ᶠ (y : Place k F) (_ : ψ (C.coord k) ∉ y.ring), placeResidue y ω = R ω := by
    rw [LinearMap.sum_apply]
    exact finsum_mem_eq_finite_toFinset_sum _ (finite_setOf_notMem _)
  let l : Module.Dual k C.A := R ∘ₗ ((LinearMap.toSpanSingleton F _ η).restrictScalars k) ∘ₗ
    (ψ.comp Algebra.TensorProduct.includeRight).toLinearMap
  rw [hR]
  refine (sup_le ?_ ?_ : _ ≤ LinearMap.ker l) ha
  · rintro _ ⟨a, rfl⟩
    refine (hR _).symm.trans (Eq.trans (finsum_congr fun y ↦ ?_)
      (CurveField.finsum_placeResidue_eq_zero (ψ (1 ⊗ₜ C.i₀ a) • η)))
    classical
    refine finsum_eq_if.trans (ite_eq_left_iff.2 fun hy ↦ ?_)
    exact (h₀ y (not_not.1 hy) _ ((hψ.mem_range_iff₀ _).1 ⟨1 ⊗ₜ a, rfl⟩ y (not_not.1 hy))).symm
  · rintro _ ⟨a, rfl⟩
    refine (hR _).symm.trans (finsum_mem_eq_zero_of_forall_eq_zero fun y hy ↦ ?_)
    have h := h₁ y hy _ ((hψ.mem_range_iff₁ _).1 ⟨1 ⊗ₜ a, rfl⟩ y
      ((y.ring.mem_or_inv_mem _).resolve_left hy))
    have e : 1 ⊗ₜ u * C.res₁ k (1 ⊗ₜ a) = (1 : k) ⊗ₜ[k] (u * C.i₁ a) := by
      simp [TwoChartCurve.res₁]
    rw [smul_smul, ← map_mul, mul_comm, e] at h
    exact h

/-- **The split pair of a torus bundle on two charts with a character**: the bundle is glued by `γ`,
and the `l i` are linear forms on the first cohomology of its lines. -/
theorem exists_splitPair (hψ : IsFunctionField ψ) {M ι : Type*} [AddCommGroup M] {α : ι → M}
    (γ : Multiplicative M →* C.A) {l : ι → Dual k C.A} (hl : ∀ i, l i ≠ 0)
    (h₀ : ∀ i a, l i (C.i₀ a) = 0) (h₁ : ∀ i a, l i (γ (.ofAdd (-α i)) * C.i₁ a) = 0) :
    ∃ p : SplitPair k F α, (∀ x, ψ (C.coord k) ∈ x.ring → p.divisor x = 0) ∧
      (∀ x m, ψ (C.coord k) ∉ x.ring → p.divisor x m = -ord x (ψ (1 ⊗ₜ γ (.ofAdd m)))) ∧
      ∀ i a, l i a = ∑ᶠ (x : Place k F) (_ : ψ (C.coord k) ∉ x.ring),
        placeResidue x (ψ (1 ⊗ₜ a) • p.form i) := by
  classical
  let g : Multiplicative M →* F :=
    (ψ.comp Algebra.TensorProduct.includeRight : C.A →ₐ[k] F).toMonoidHom.comp γ
  have hg (m) : g m ≠ 0 := ((Group.isUnit m).map g).ne_zero
  choose η hη hη' h using fun i ↦
    hψ.exists_eq_finsum_placeResidue ((Group.isUnit _).map γ) (h₀ i) (h₁ i)
  have h0 (i) : η i ≠ 0 := fun h' ↦ hl i (LinearMap.ext fun a ↦ by simp [h i a, h'])
  let d (x : Place k F) : M →+ ℤ := .mk' (fun m ↦ -ord x (g (.ofAdd m))) fun m n ↦ by
    rw [ofAdd_add, map_mul, ord_mul x (hg _) (hg _), neg_add]
  refine ⟨{
    divisor := .onFinset (finite_setOf_notMem (ψ (C.coord k))).toFinset
      (fun x ↦ if ψ (C.coord k) ∈ x.ring then 0 else d x) fun x hx ↦ by
        simp only [Set.Finite.mem_toFinset]
        exact fun h ↦ hx (if_pos h)
    form := η
    form_ne_zero := h0
    nonneg := fun i x ↦ ?_ }, fun x hx ↦ if_pos hx, fun x m hx ↦
      DFunLike.congr_fun (show ite _ _ (d x) = d x from if_neg hx) m, h⟩
  rw [formDivisor_apply, Finsupp.onFinset_apply]
  split_ifs with hx
  · have h' := hη i x hx
    rw [← one_smul F (η i), smul_mem_regularForms_iff x (h0 i), mem_ordGE, ord_one] at h'
    simpa using h'
  · have h' := hη' i x hx
    rw [smul_mem_regularForms_iff x (h0 i), mem_ordGE] at h'
    have h'' := h'.resolve_left (hg (.ofAdd (-α i)))
    change -formOrder x (η i) ≤ ord x (g (.ofAdd (-α i))) at h''
    have h₂ : -ord x (g (.ofAdd (-α i))) = -d x (α i) := map_neg (d x) (α i)
    omega

end ClassicalLanglands.Picard.TwoChartCurve.IsFunctionField
