/-
The family dual to the pairs with a level flag, and its changes of coordinates.
-/
import Canon.Lemmas.SkeinStructure.PlaneCurve.Constructible.ConeFamily
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Endpoint.LevelPairs

/-!
# The dual family

A pair `ξ` has the family of the flags with a pair that has this level flag and product `1` with
`ξ`, such that `ξ` is orthogonal to the translations.  Only nilpotent `ξ` have one, and changes of
coordinates carry these families into one another.  Those of the pairs with product `1` with
`ξ₀` together count the level flags at `ξ₀`.

## Main definitions

* `SkeinStructure.PlaneCurve.flagAct`, `SkeinStructure.PlaneCurve.dualAct`.
* `SkeinStructure.PlaneCurve.dualFibre`, `SkeinStructure.PlaneCurve.dualFamily`.

## Main results

* `SkeinStructure.PlaneCurve.chi_dualFamily`.
* `SkeinStructure.PlaneCurve.chi_dualFibre_conj`.
-/

open Set Module Matrix
open SkeinStructure.Constructible

noncomputable section

namespace SkeinStructure.PlaneCurve

variable {β ι : Type} [Fintype ι] [DecidableEq ι] {μ : YoungDiagram}

/-- The vector of the images of the members of a flag under a matrix. -/
def flagAct (k : Matrix ι ι ℂ) (p : β × ι × ι → ℂ) : β × ι × ι → ℂ :=
  fun t => imageProjector k (memberMatrix p t.1) t.2.1 t.2.2

/-- The action on a flag and a pair that is dual to the change of coordinates by `h`. -/
def dualAct (h : Matrix ι ι ℂ) (u : (μ.cells × ι × ι) ⊕ ((ι × ι) ⊕ ι) → ℂ) :
    (μ.cells × ι × ι) ⊕ ((ι × ι) ⊕ ι) → ℂ :=
  Sum.elim (flagAct h⁻¹ᵀ (u ∘ Sum.inl)) (pairAct h⁻¹ᵀ (u ∘ Sum.inr))

/-- The flags with a pair of product `1` with `ξ`, such that `ξ` kills the translations. -/
def dualFibre (μ : YoungDiagram) (ξ : (ι × ι) ⊕ ι → ℂ) :
    Set ((μ.cells × ι × ι) ⊕ ((ι × ι) ⊕ ι) → ℂ) :=
  {u ∈ levelPairs μ ι | ξ ⬝ᵥ (u ∘ Sum.inr) = 1 ∧
    ∀ l, translationMatrix (u ∘ Sum.inl) *ᵥ l = 0 → ξ ⬝ᵥ l = 0}

/-- The fibres at the pairs of product `1` with `ξ₀`. -/
def dualFamily (μ : YoungDiagram) (ξ₀ : (ι × ι) ⊕ ι → ℂ) :
    Set (((μ.cells × ι × ι) ⊕ ((ι × ι) ⊕ ι)) ⊕ ((ι × ι) ⊕ ι) → ℂ) :=
  {y | y ∘ Sum.inl ∈ dualFibre μ (y ∘ Sum.inr) ∧ (y ∘ Sum.inr) ⬝ᵥ ξ₀ = 1}

/-- The action on the coordinates of a flag is that on its members. -/
theorem flagAct_flagVec {k : Matrix ι ι ℂ} (hk : IsUnit k.det)
    (F : β → Submodule ℂ (ι → ℂ)) :
    flagAct k (flagVec F) = flagVec fun a => (F a).map k.toLin' := by
  funext t
  rw [flagAct, flagVec, memberMatrix_flagVec, subspaceCoord_map (F t.1) k fun v _ hv =>
    Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det k).2 hk)
      (hv.trans (Matrix.mulVec_zero k).symm), toMatrix_matrixCoord]

/-- The inverse transpose of an invertible matrix is invertible. -/
theorem isUnit_det_inv_transpose {h : Matrix ι ι ℂ} (hh : IsUnit h.det) : IsUnit h⁻¹ᵀ.det := by
  rw [det_transpose]
  exact isUnit_nonsing_inv_det h hh

/-- The images of flags are rational in the matrix and the flag. -/
theorem isRationalOn_flagAct {σ : Type} {X : Set (σ → ℝ)} {k : (σ → ℝ) → Matrix ι ι ℂ}
    {p : (σ → ℝ) → β × ι × ι → ℂ} (hk : ∀ i j, IsRationalOn (fun x => k x i j) X)
    (hdet : ∀ x ∈ X, IsUnit (k x).det) (hp : ∀ q, IsRationalOn (fun x => p x q) X)
    (hflag : ∀ x ∈ X, ∃ F : β → Submodule ℂ (ι → ℂ), p x = flagVec F) (q : β × ι × ι) :
    IsRationalOn (fun x => flagAct (k x) (p x) q) X := by
  refine isRationalOn_imageProjector (A := k) (s := fun x => memberMatrix (p x) q.1) hk
    (fun i j => hp (q.1, i, j)) (fun x hx => ?_) q.2.1 q.2.2
  obtain ⟨F, hF⟩ := hflag x hx
  rw [hF, memberMatrix_flagVec]
  exact det_imageProjector_ne_zero (toMatrix_subspaceCoord_mul_self _)
    (conjTranspose_toMatrix_subspaceCoord _) fun v hv =>
      Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).2 (hdet x hx))
        (((Matrix.mulVec_mulVec v _ _).trans hv).trans (Matrix.mulVec_zero _).symm)

/-- The dual action is rational. -/
theorem isRationalOn_dualAct {σ : Type} {X : Set (σ → ℝ)} {h : (σ → ℝ) → Matrix ι ι ℂ}
    {u : (σ → ℝ) → (μ.cells × ι × ι) ⊕ ((ι × ι) ⊕ ι) → ℂ}
    (hh : ∀ i j, IsRationalOn (fun x => h x i j) X) (hdet : ∀ x ∈ X, IsUnit (h x).det)
    (hu : ∀ q, IsRationalOn (fun x => u x q) X) (hmem : ∀ x ∈ X, u x ∈ levelPairs μ ι)
    (q : (μ.cells × ι × ι) ⊕ ((ι × ι) ⊕ ι)) :
    IsRationalOn (fun x => dualAct (h x) (u x) q) X := by
  have hk : ∀ i j, IsRationalOn (fun x => (h x)⁻¹ᵀ i j) X := fun i j =>
    IsRationalOn.nonsingInv hh (fun x hx => (hdet x hx).ne_zero) j i
  have hk' : ∀ i j, IsRationalOn (fun x => (h x)⁻¹ᵀ⁻¹ i j) X := fun i j =>
    (hh j i).congr fun x hx => by
      simp only
      rw [← transpose_nonsing_inv, nonsing_inv_nonsing_inv _ (hdet x hx), transpose_apply]
  rcases q with q | ⟨i, j⟩ | j
  · exact isRationalOn_flagAct hk (fun x hx => isUnit_det_inv_transpose (hdet x hx))
      (fun q => hu (Sum.inl q)) (fun x hx => ⟨_, (hmem x hx).choose_spec.1⟩) q
  · exact IsRationalOn.matrix_mul (IsRationalOn.matrix_mul hk
      fun a b => hu (Sum.inr (Sum.inl (a, b)))) hk' i j
  · exact IsRationalOn.sum _ fun a _ => (hu (Sum.inr (Sum.inr a))).mul (hk' a j)

/-- The actions invert one another. -/
theorem dualAct_inv_dualAct {h : Matrix ι ι ℂ} (hh : IsUnit h.det)
    {u : (μ.cells × ι × ι) ⊕ ((ι × ι) ⊕ ι) → ℂ} (hu : u ∈ levelPairs μ ι) :
    dualAct h⁻¹ (dualAct h u) = u := by
  obtain ⟨F, hF, -⟩ := hu
  have hmul : h⁻¹⁻¹ᵀ * h⁻¹ᵀ = 1 := by
    rw [← transpose_mul, nonsing_inv_nonsing_inv h hh, nonsing_inv_mul h hh, transpose_one]
  rw [dualAct, dualAct, Sum.elim_comp_inl, Sum.elim_comp_inr, ← pairAct_mul, hmul, pairAct_one, hF,
    flagAct_flagVec (isUnit_det_inv_transpose hh),
    flagAct_flagVec (isUnit_det_inv_transpose (isUnit_nonsing_inv_det h hh))]
  conv_rhs => rw [← Sum.elim_comp_inl_inr u, hF]
  congr 2
  funext a
  rw [← Submodule.map_comp, ← Matrix.toLin'_mul, hmul, Matrix.toLin'_one, Submodule.map_id]

/-- A change of coordinates keeps the pairs with a level flag. -/
theorem map_mem_levelPairs (hμ : μ.cells.card = Fintype.card ι) {k : Matrix ι ι ℂ}
    (hk : IsUnit k.det) {z : (μ.cells × ι × ι) ⊕ ((ι × ι) ⊕ ι) → ℂ} (hz : z ∈ levelPairs μ ι) :
    Sum.elim (flagAct k (z ∘ Sum.inl)) (pairAct k (z ∘ Sum.inr)) ∈ levelPairs μ ι := by
  obtain ⟨F, hF, hdim, b, hli, hb, hrel, hη⟩ := (mem_levelPairs_iff hμ z).1 hz
  have hinj : Function.Injective k.toLin' :=
    Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det k).2 hk)
  refine (mem_levelPairs_iff hμ _).2 ⟨fun a => (F a).map k.toLin',
    by rw [Sum.elim_comp_inl, hF, flagAct_flagVec hk], fun q => ?_, fun p => k.toLin' (b p),
    hli.map' _ (LinearMap.ker_eq_bot.2 hinj),
    fun p q h => Submodule.mem_map_of_mem (hb p q h), fun p => ?_, fun p hp => ?_⟩
  · rw [← hdim q]
    exact (Submodule.equivMapOfInjective _ hinj _).finrank_eq.symm
  · beta_reduce
    rw [Sum.elim_comp_inr, vecMatrix_pairAct, show goodNext μ (fun q => k.toLin' (b q)) p =
      k.toLin' (goodNext μ b p) by unfold goodNext; split <;> simp, Matrix.toLin'_apply,
      Matrix.mulVec_mulVec, mul_assoc, nonsing_inv_mul k hk, mul_one, ← Matrix.mulVec_mulVec,
      Matrix.toLin'_apply, ← Matrix.mulVec_sub]
    exact Submodule.mem_map.2 ⟨_, hrel p, Matrix.toLin'_apply k _⟩
  · beta_reduce
    rw [Sum.elim_comp_inr, pairAct_inr, Matrix.toLin'_apply, ← dotProduct_mulVec,
      Matrix.mulVec_mulVec, nonsing_inv_mul k hk, Matrix.one_mulVec, hη p hp]

/-- The dual action carries the fibre at a pair to that at the moved pair. -/
theorem dualAct_mem_dualFibre (hμ : μ.cells.card = Fintype.card ι) {h : Matrix ι ι ℂ}
    (hh : IsUnit h.det) {ξ : (ι × ι) ⊕ ι → ℂ}
    {u : (μ.cells × ι × ι) ⊕ ((ι × ι) ⊕ ι) → ℂ} (hu : u ∈ dualFibre μ ξ) :
    dualAct h u ∈ dualFibre μ (pairAct h ξ) := by
  obtain ⟨hX, h1, horth⟩ := hu
  obtain ⟨F, hF, -⟩ := id hX
  have hk := isUnit_det_inv_transpose hh
  refine ⟨map_mem_levelPairs hμ hk hX, ?_, fun l hl => ?_⟩
  · rw [dualAct, Sum.elim_comp_inr, pairAct_dotProduct_pairAct hh, h1]
  · rw [dualAct, Sum.elim_comp_inl, hF, flagAct_flagVec hk,
      translationMatrix_mulVec_eq_zero_iff] at hl
    rw [hF] at horth
    have hkt : h⁻¹ᵀ⁻¹ = hᵀ := by
      rw [← transpose_nonsing_inv, nonsing_inv_nonsing_inv h hh]
    have hl' : pairAct h⁻¹ᵀ (pairAct hᵀ l) = l := by
      rw [← pairAct_mul, ← hkt, mul_nonsing_inv _ hk, pairAct_one]
    rw [← hl', pairAct_dotProduct_pairAct hh]
    refine horth _ ((translationMatrix_mulVec_eq_zero_iff _ _).2 ⟨fun q v hv => ?_,
      fun q hq v hv => ?_⟩)
    · obtain ⟨w, hw, hwv⟩ := hl.1 q _ ⟨v, hv, rfl⟩
      rw [vecMatrix_pairAct, ← hkt, nonsing_inv_nonsing_inv _ hk, ← Matrix.mulVec_mulVec,
        ← Matrix.mulVec_mulVec]
      rw [Matrix.toLin'_apply, Matrix.toLin'_apply] at hwv
      rw [← hwv, Matrix.mulVec_mulVec, nonsing_inv_mul _ hk, Matrix.one_mulVec]
      exact hw
    · have := hl.2 q hq _ ⟨v, hv, rfl⟩
      rw [pairAct_inr, ← hkt, nonsing_inv_nonsing_inv _ hk, ← dotProduct_mulVec]
      exact this

/-- A nilpotent matrix is forced in the family. -/
theorem isNilpotent_of_mem_dualFamily {ξ₀ : (ι × ι) ⊕ ι → ℂ}
    {y : ((μ.cells × ι × ι) ⊕ ((ι × ι) ⊕ ι)) ⊕ ((ι × ι) ⊕ ι) → ℂ} (hy : y ∈ dualFamily μ ξ₀) :
    IsNilpotent (vecMatrix (y ∘ Sum.inr)) :=
  isNilpotent_of_orthogonal hy.1.1 hy.1.2.2

/-- **The dual family.**  It is constructible and counts the level flags at `ξ₀`. -/
theorem chi_dualFamily [Nonempty ι] (hμ : μ.cells.card = Fintype.card ι)
    (a : End ℂ (ι → ℂ)) (η : Dual ℂ (ι → ℂ)) :
    IsConstructible (complexCoord ⁻¹' dualFamily μ (pairVec a η)) ∧
      chi (complexCoord ⁻¹' dualFamily μ (pairVec a η)) =
        subspaceChi (levelFlags μ 1 (fun _ => ⊤) a η) := by
  have h := chi_coneFamily (isConstructible_levelPairs hμ)
    (fun z hz t ht => smul_mem_levelPairs hμ hz ht)
    (fun z hz => inr_ne_zero_of_mem_levelPairs hμ hz)
    translationMatrix isRationalOn_translationMatrix (fun z hz l hl => add_mem_levelPairs hμ hz hl)
    (pairVec a η)
  have he : dualFamily μ (pairVec a η) = {y | y ∘ Sum.inl ∈ levelPairs μ ι ∧
      (y ∘ Sum.inr) ⬝ᵥ ((y ∘ Sum.inl) ∘ Sum.inr) = 1 ∧ (y ∘ Sum.inr) ⬝ᵥ pairVec a η = 1 ∧
      ∀ l, translationMatrix ((y ∘ Sum.inl) ∘ Sum.inl) *ᵥ l = 0 → (y ∘ Sum.inr) ⬝ᵥ l = 0} :=
    Set.ext fun y => ⟨fun hy => ⟨hy.1.1, hy.1.2.1, hy.2, hy.1.2.2⟩,
      fun hy => ⟨⟨hy.1, hy.2.1, hy.2.2.2⟩, hy.2.2.1⟩⟩
  rw [he, ← chi_levelPairs_fibre hμ a η]
  exact h

/-- Every fibre is constructible. -/
theorem isConstructible_dualFibre [Nonempty ι] (hμ : μ.cells.card = Fintype.card ι)
    (ξ : (ι × ι) ⊕ ι → ℂ) : IsConstructible (complexCoord ⁻¹' dualFibre μ ξ) := by
  by_cases hξ : ξ = 0
  · convert isConstructible_empty (σ := ((μ.cells × ι × ι) ⊕ ((ι × ι) ⊕ ι)) × Bool) using 1
    exact eq_empty_of_forall_notMem fun z hz => by simpa [hξ] using hz.2.1
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hξ
  set ξ₀ : (ι × ι) ⊕ ι → ℂ := Pi.single j (ξ j)⁻¹
  have h1 : ξ ⬝ᵥ ξ₀ = 1 := by
    rw [dotProduct_single, mul_inv_cancel₀ hj]
  have hc : IsConstructible (complexCoord ⁻¹' dualFamily μ ξ₀) := by
    rw [← pairVec_vecMatrix ξ₀]
    exact (chi_dualFamily hμ _ _).1
  have hreg : IsRegularOn (fun x : ((μ.cells × ι × ι) ⊕ ((ι × ι) ⊕ ι)) × Bool → ℝ =>
      realCoord (Sum.elim (complexCoord x) ξ)) univ := isRegularOn_realCoord fun q => by
    rcases q with q | q
    · exact isRationalOn_complexCoord _ q
    · exact IsRationalOn.const _ _
  convert hreg.isConstructible_preimage isConstructible_univ hc using 1
  ext x
  simp only [mem_preimage, univ_inter, complexCoord_realCoord, dualFamily, mem_ofPred_eq,
    Sum.elim_comp_inl, Sum.elim_comp_inr, h1, and_true]

/-- The vector of a pair in new coordinates. -/
theorem pairVec_conj (e : (ι → ℂ) ≃ₗ[ℂ] ι → ℂ) (a : End ℂ (ι → ℂ)) (η : Dual ℂ (ι → ℂ)) :
    IsUnit (LinearMap.toMatrix' e.toLinearMap).det ∧
      pairVec (e.toLinearMap ∘ₗ a ∘ₗ e.symm.toLinearMap) (η ∘ₗ e.symm.toLinearMap) =
        pairAct (LinearMap.toMatrix' e.toLinearMap) (pairVec a η) := by
  have h : LinearMap.toMatrix' e.toLinearMap * LinearMap.toMatrix' e.symm.toLinearMap = 1 := by
    rw [← LinearMap.toMatrix'_comp, e.comp_symm, LinearMap.toMatrix'_id]
  refine ⟨Matrix.isUnit_det_of_right_inverse h, ?_⟩
  have hinv : (LinearMap.toMatrix' e.toLinearMap)⁻¹ = LinearMap.toMatrix' e.symm.toLinearMap :=
    Matrix.inv_eq_right_inv h
  funext t
  rcases t with ⟨i, j⟩ | j
  · simp only [pairVec, Sum.elim_inl, pairAct, hinv, LinearMap.toMatrix'_comp, mul_assoc]
    rfl
  · show η (e.symm (Pi.single j 1)) =
      ((pairVec a η ∘ Sum.inr) ᵥ* (LinearMap.toMatrix' e.toLinearMap)⁻¹) j
    rw [← pairVec_inr_dotProduct a η, hinv]
    simp [vecMul, dotProduct, LinearMap.toMatrix'_apply]

/-- **Invariance.**  Conjugate pairs have fibres of one Euler characteristic. -/
theorem chi_dualFibre_conj [Nonempty ι] (hμ : μ.cells.card = Fintype.card ι)
    (e : (ι → ℂ) ≃ₗ[ℂ] ι → ℂ) (a : End ℂ (ι → ℂ)) (η : Dual ℂ (ι → ℂ)) :
    chi (complexCoord ⁻¹' dualFibre μ
        (pairVec (e.toLinearMap ∘ₗ a ∘ₗ e.symm.toLinearMap) (η ∘ₗ e.symm.toLinearMap))) =
      chi (complexCoord ⁻¹' dualFibre μ (pairVec a η)) := by
  obtain ⟨hdet, hvec⟩ := pairVec_conj e a η
  set g := LinearMap.toMatrix' e.toLinearMap
  rw [hvec]
  have hdet' := isUnit_nonsing_inv_det g hdet
  have hback : pairAct g⁻¹ (pairAct g (pairVec a η)) = pairVec a η := by
    rw [← pairAct_mul, nonsing_inv_mul g hdet, pairAct_one]
  refine (chi_eq_of_rational_bijOn (isConstructible_dualFibre hμ _)
    (isConstructible_dualFibre hμ _) (f := dualAct g) (g := dualAct g⁻¹) (fun k => ?_) (fun k => ?_)
    (fun x hx => ?_) (fun y hy => ?_) (fun x hx => ?_) fun y hy => ?_).symm
  · exact isRationalOn_dualAct (h := fun _ => g) (u := complexCoord)
      (fun i j => IsRationalOn.const _ _) (fun _ _ => hdet)
      (fun q => isRationalOn_complexCoord _ q) (fun x hx => hx.1) k
  · exact isRationalOn_dualAct (h := fun _ => g⁻¹) (u := complexCoord)
      (fun i j => IsRationalOn.const _ _) (fun _ _ => hdet')
      (fun q => isRationalOn_complexCoord _ q) (fun x hx => hx.1) k
  · rw [mem_preimage, complexCoord_realCoord]
    exact dualAct_mem_dualFibre hμ hdet hx
  · rw [mem_preimage, complexCoord_realCoord, ← hback]
    exact dualAct_mem_dualFibre hμ hdet' hy
  · exact dualAct_inv_dualAct hdet hx.1
  · have := dualAct_inv_dualAct hdet' hy.1
    rwa [nonsing_inv_nonsing_inv g hdet] at this

end SkeinStructure.PlaneCurve

end
