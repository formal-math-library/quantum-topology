import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Deform.Linearization
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Vanishing of small defects

A small cochain whose defect has no exact component has none at all. The Bianchi identity makes
the defect closed to first order in itself, the commutator of the matrices of a meridian and a
longitude makes its classes on the commutator loops vanish to first order in itself, and the
cohomology of the core then bounds the defect by a negligible multiple of itself.

## Main results

* `Canon.CoreCover.frameEntry_loop_isLittleO`
* `Canon.CoreCover.eventually_defect_eq_zero`
-/

noncomputable section

open Set Filter Asymptotics
open scoped MatrixGroups Matrix.Norms.Operator Topology

namespace Canon

open UpperHalfSpace3 CoreCover

variable {ι V : Type*} {Γ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)}
  {g : ι → SL(2, ℂ)} {h : ι → ℝ} {c : V → UpperHalfSpace3} {r : ℝ} {m l : ι → Γ} {τ : ι → ℂ}

namespace IsCuspData

variable (hD : IsCuspData Γ g h m l τ)

include hD

/-- The meridian is the Poincaré extension of the translation by one in the frame of its cusp. -/
theorem meridian_eq_toIsometryEquiv (i : ι) :
    (m i).1 = toIsometryEquiv (g i * translationMatrix 1 * (g i)⁻¹) := by
  ext1 p
  have hp := hD.meridian_smul i ((g i)⁻¹ • p)
  rw [smul_inv_smul] at hp
  rw [toIsometryEquiv_apply, mul_smul, mul_smul]
  exact hp

/-- The longitude is the Poincaré extension of the translation by `τ` in the frame of its
cusp. -/
theorem longitude_eq_toIsometryEquiv (i : ι) :
    (l i).1 = toIsometryEquiv (g i * translationMatrix (τ i) * (g i)⁻¹) := by
  ext1 p
  have hp := hD.longitude_smul i ((g i)⁻¹ • p)
  rw [smul_inv_smul] at hp
  rw [toIsometryEquiv_apply, mul_smul, mul_smul]
  exact hp

end IsCuspData

namespace CoreCover

/-- Translations commute. -/
theorem translationMatrix_mul_comm (v w : ℂ) :
    translationMatrix v * translationMatrix w = translationMatrix w * translationMatrix v := by
  refine Subtype.ext ?_
  show !![1, v; 0, 1] * !![1, w; 0, 1] = (!![1, w; 0, 1] * !![1, v; 0, 1] :
    Matrix (Fin 2) (Fin 2) ℂ)
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, add_comm]

/-- For commuting `M` and `L`, the commutator `C` of `X M` and `Y L` leaves the trace of `X M`
unchanged when its inverse is multiplied with it. -/
theorem trace_commutator_inv_mul {X Y M L : SL(2, ℂ)} (hML : M * L = L * M) :
    ((X * (M * Y * M⁻¹) * (L * X * L⁻¹)⁻¹ * Y⁻¹)⁻¹ * (X * M)).1.trace = (X * M).1.trace := by
  have h1 : (X * (M * Y * M⁻¹) * (L * X * L⁻¹)⁻¹ * Y⁻¹)⁻¹ * (X * M) =
      (Y * L) * (X * (L⁻¹ * M)) * Y⁻¹ := by group
  have h2 : L⁻¹ * M = M * L⁻¹ := by
    rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, ← hML, mul_inv_cancel_right]
  have hc : ∀ A B : SL(2, ℂ), (A * B * A⁻¹).1.trace = B.1.trace := fun A B => by
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.trace_mul_comm,
      ← Matrix.SpecialLinearGroup.coe_mul, ← mul_assoc, inv_mul_cancel, one_mul]
  rw [h1, h2, show Y * L * (X * (M * L⁻¹)) * Y⁻¹ = Y * (L * (X * M) * L⁻¹) * Y⁻¹ by group, hc, hc]

variable [Fintype (baseTuples Γ g h c r 1)] [Fintype (baseTuples Γ g h c r 2)]

/-- The first-order class of the defect on a commutator loop is negligible. -/
theorem frameEntry_loop_isLittleO (hD : IsCuspData Γ g h m l τ) (i : ι) {P Q : List (Γ × V)}
    {X : (baseTuples Γ g h c r 2 → Sl2) →L[ℝ] Sl2}
    (hX : Sl2.IsFirstOrder (𝓝 0) (defect : (baseTuples Γ g h c r 1 → Sl2) → _)
      (fun u => edgeHom u (loopWord (m i) (l i) P Q)) fun u => X (defect u)) :
    (fun u => frameEntry (g i) (X (defect u)))
      =o[𝓝 (0 : baseTuples Γ g h c r 1 → Sl2)] defect := by
  set M := g i * translationMatrix 1 * (g i)⁻¹
  set L := g i * translationMatrix (τ i) * (g i)⁻¹
  have hML : M * L = L * M := by
    simp only [M, L]
    rw [show g i * translationMatrix 1 * (g i)⁻¹ * (g i * translationMatrix (τ i) * (g i)⁻¹) =
      g i * (translationMatrix 1 * translationMatrix (τ i)) * (g i)⁻¹ by group,
      translationMatrix_mul_comm]
    group
  have hU : Tendsto (fun u : baseTuples Γ g h c r 1 → Sl2 => (edgeHom u (pathWord P) * M).1)
      (𝓝 0) (𝓝 M.1) := by
    simp only [Matrix.SpecialLinearGroup.coe_mul]
    simpa using (tendsto_edgeHom (pathWord P)).mul_const M.1
  refine (hX.inv.trace_mul hU).congr' ?_ .rfl
  filter_upwards [eventually_isSmall] with u hu
  have htr : ((edgeHom u (loopWord (m i) (l i) P Q))⁻¹ * (edgeHom u (pathWord P) * M)).1.trace =
      (edgeHom u (pathWord P) * M).1.trace := by
    simp only [loopWord, map_mul, map_inv, edgeHom_translateWord hu]
    rw [hD.meridian_eq_toIsometryEquiv i, hD.longitude_eq_toIsometryEquiv i,
      twist_toIsometryEquiv, twist_toIsometryEquiv]
    simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    exact trace_commutator_inv_mul hML
  rw [Matrix.SpecialLinearGroup.coe_mul] at htr
  rw [htr, sub_self, zero_sub, Matrix.trace_mul_comm (Sl2.toMatrix _),
    trace_translation_conj_mul_toMatrix, one_mul, map_neg, neg_neg]

variable [Fintype ι] [Fintype (baseTuples Γ g h c r 3)]

/-- A small cochain whose defect has no exact component has no defect. -/
theorem eventually_defect_eq_zero (hD : IsCuspData Γ g h m l τ) {P Q : ι → List (Γ × V)}
    {S : ι → Set (Fin 3 → Γ × V)} (hH : HasCuspCohomology g h c r m l P Q S)
    (hS : ∀ i, ∀ s ∈ S i, Meets g h c r s)
    (hloop : ∀ i, loopWord (m i) (l i) (P i) (Q i) ∈
      Subgroup.normalClosure (triangleWord '' S i))
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (π : (baseTuples Γ g h c r 2 → Sl2) →L[ℝ] W)
    (hπ : ∀ e, π (coboundaryL g h c r 1 actsLinearly_real e) = 0 →
      coboundaryL g h c r 1 actsLinearly_real e = 0) :
    ∀ᶠ u : baseTuples Γ g h c r 1 → Sl2 in 𝓝 0, π (defect u) = 0 → defect u = 0 := by
  choose X hX hXe using fun i =>
    exists_isFirstOrder_of_mem_normalClosure (g := g) (h := h) (c := c) (r := r) (hS i) (hloop i)
  set ψ : (baseTuples Γ g h c r 2 → Sl2) →L[ℝ] (ι → ℂ) :=
    ContinuousLinearMap.pi fun i => ((frameEntry (g i)).restrictScalars ℝ).comp (X i)
  set δ := coboundaryL g h c r 2 (actsLinearly_real (Γ := Γ))
  set T := δ.prod (ψ.prod π)
  have hT : Function.Injective T := by
    refine (injective_iff_map_eq_zero T).2 fun f hf => ?_
    obtain ⟨h1, h2, h3⟩ : δ f = 0 ∧ ψ f = 0 ∧ π f = 0 :=
      ⟨congrArg Prod.fst hf, congrArg (fun x => x.2.1) hf, congrArg (fun x => x.2.2) hf⟩
    obtain ⟨x, hx, hxf⟩ := hH.exists_coboundary_eq_of_loop (spread f) (spread_mem_cochains f)
      (by
        rw [← spread_coboundaryL actsLinearly_real, h1]
        funext s
        by_cases hs : Meets g h c r s <;> simp [spread, hs])
      (fun i e he => by
        rw [← frameEntry_edgeSum, hXe i f e he]
        exact congrFun h2 i)
    have he : coboundaryL g h c r 1 actsLinearly_real (fun s => x s.1) = f := by
      funext s
      rw [coboundaryL_apply, spread_restrict hx, hxf, spread_coe]
    rw [← he] at h3 ⊢
    exact hπ _ h3
  obtain ⟨K, -, hK⟩ := (LinearMap.injective_iff_antilipschitz T.toLinearMap).1 hT
  set l' : Filter (baseTuples Γ g h c r 1 → Sl2) := 𝓝 0 ⊓ 𝓟 {u | π (defect u) = 0}
  have ho : (fun u => T (defect u)) =o[l'] (defect : _ → baseTuples Γ g h c r 2 → Sl2) := by
    refine IsLittleO.prod_left (IsLittleO.mono ?_ inf_le_left) (IsLittleO.prod_left
      (IsLittleO.mono ?_ inf_le_left) ?_)
    · refine isLittleO_pi.2 fun s => ?_
      refine (coboundary_defect_isLittleO (g := g) (h := h) (c := c) (r := r) s.1).congr_left
        fun u => ?_
      exact (coboundaryL_apply _ _ _).symm
    · exact isLittleO_pi.2 fun i => frameEntry_loop_isLittleO hD i (hX i)
    · exact (isLittleO_zero _ _).congr' (eventually_inf_principal.2
        (.of_forall fun u hu => (show (0 : W) = π (defect u) from hu.symm))) .rfl
  have hb : (defect : _ → baseTuples Γ g h c r 2 → Sl2) =o[l'] defect :=
    (IsBigO.of_bound (K : ℝ) (.of_forall fun u =>
      hK.le_mul_norm (map_zero T) (defect u))).trans_isLittleO ho
  refine eventually_inf_principal.1 ?_
  filter_upwards [hb.def (show (0 : ℝ) < 1 / 2 by norm_num)] with u hu
  have h0 := norm_nonneg (defect (g := g) (h := h) (c := c) (r := r) u)
  exact norm_eq_zero.1 (le_antisymm (by linarith) h0)

end CoreCover

end Canon

end
