/-
Hedgehog fibrations of residual fields over a space that is isomorphic to a smaller one.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.CriticalSection
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.HedgehogReduction

/-!
# Hedgehog fibrations over an isomorphic base

Let `W''` be a smaller space of residual fields inside `W`, and let its residual fields be
isomorphic to those of a third space `W'` by maps that keep the odd symplectic form and the action.
Then `W` is fibred over `W'`, and the fibre integral of the free state of `W` is that of `W'`.  The
isomorphism need not keep the classes of closed fields or the kinds of fields.

## Main results

* `QuantisationTheory.BVBFV.exists_isHedgehog_of_equiv`

This file contains lemmas and an auxiliary definition only.
-/

open scoped Manifold ContDiff Classical Matrix
open Module BVBFV FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

/-- The Gaussian average of a function of the parameters alone is that function. -/
theorem isSeriesExpectation_comap_forgetLines {m : ℕ} {de : Fin m → ℤ}
    {q : Matrix (Fin m) (Fin m) ℝ} {G : GradedSpace.{0}} (F : List G.Point → StateRing) :
    IsSeriesExpectation de q G (comap (forgetLines de G) F) F := by
  have h0 : ∀ (l : List G.Point) (K j : ℕ), j ≠ 0 → PowerSeries.coeff K
      ((seriesContraction de q G)^[j] (comap (forgetLines de G) F)
        (l.map fun x => ⟨Sum.inl x.1, x.2⟩)) = 0 := fun l K j hj =>
    coeff_iterate_seriesContraction_eq_zero de q _ _ K j fun rs hrs => by
      obtain ⟨r, rs, rfl⟩ := List.exists_cons_of_length_pos (by omega : 0 < rs.length)
      exact (congrArg _ (comap_forgetLines_eq_zero de G F _
        ⟨_, List.mem_cons_self, rfl⟩)).trans (map_zero _)
  refine fun l K => ⟨(Set.finite_singleton 0).subset fun j hj => by_contra fun h =>
    hj (h0 l K j h), ?_⟩
  rw [finsum_eq_single _ 0 fun j hj => by rw [h0 l K j hj, mul_zero]]
  simpa [hbarMonomial] using
    congrArg (PowerSeries.coeff K) (comap_forgetLines_map_parameter de G F l).symm

variable {n : ℕ} {P : PolarisedManifold n} {ι : Type} [Fintype ι] {W W' W'' : ResidualSpace P}

section Rows

variable {M₀ : Bool × ι × W'.Res → Bool × ι × W.Res → ℝ} {m : ℕ} {de : Fin m → ℤ}
  {e f : Fin m → Bool × ι × W.Res → ℝ}
  (hM₀ : ∀ x y, coordinateDegree W.deg y ≠ coordinateDegree W'.deg x → M₀ x y = 0)
  (hS : ∀ x x', actionValue W (M₀ x) (M₀ x') = W'.actionCoefficient x x')
  (hcrit : ∀ x r, actionValue W (M₀ x) (e r) = 0)

include hM₀ hS hcrit

/-- The restriction of the residual action to rows on which it is the action of another space and
to lines that it does not couple to them. -/
theorem comap_residualAction_of_rows (he : ∀ r y, coordinateDegree W.deg y ≠ de r → e r y = 0) :
    comap (FieldTheoryResults.BVBFV.fibreMap n P.aPart W.deg W'.deg de e M₀) W.residualAction =
      seriesQuadratic de (Matrix.of fun r s => actionValue W (e r) (e s)) _ +
        comap (forgetLines de _) (W'.residualAction :
          List (W'.gaugeData.variables ι).Point → StateRing) := by
  funext l
  rw [Pi.add_apply]
  by_cases hl : ∃ x ∈ l, Sum.isRight x.1 = true
  · have h := difference_eq_zero_of_critical hM₀ he (fun _ _ => rfl) hcrit l hl
    rw [Pi.add_apply, Pi.neg_apply, neg_add_eq_zero] at h
    rw [comap_forgetLines_eq_zero _ _ _ _ hl, add_zero]
    exact h.symm
  by_cases h2 : l.length = 2
  swap
  · rw [comap_eq_zero_of_length _ (residualAction_eq_zero W) l h2,
      seriesQuadratic_eq_zero de _ _ l h2,
      comap_eq_zero_of_length _ (residualAction_eq_zero W') l h2, add_zero]
  obtain ⟨⟨i, v⟩, ⟨j, v'⟩, rfl⟩ := List.length_eq_two.1 h2
  rw [comap_pair, comap_pair]
  rcases i with (a | c) | r <;> rcases j with (a' | c') | s <;>
    simp only [GradedMap.apply, FieldTheoryResults.BVBFV.fibreMap, forgetLines, List.map_map,
      Function.comp_def, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      zero_add, Finset.sum_map_toList, seriesQuadratic, (residualAction_inr W _ _ _).1,
      (residualAction_inr W _ _ _).2, (residualAction_inr W' _ _ _).1,
      (residualAction_inr W' _ _ _).2, Finset.sum_const_zero]
  · refine (sum_residualAction _ _ (hM₀ a) (hM₀ a') v v').trans ?_
    rw [hS]
    exact (residualAction_pair W' a a' v v').symm
  all_goals exact absurd (by simp) hl

end Rows

section Equiv

variable (φ : ∀ g, residualPart W'' ι g ≃ₗ[ℝ] residualPart W' ι g)

/-- The vectors that an isomorphism of residual fields sends to the unit vectors. -/
def inverseRow (x : Bool × ι × W'.Res) : Bool × ι × W''.Res → ℝ :=
  ((φ _).symm ⟨_, single_mem_residualPart W' ι x 1⟩).1

/-- The inverse of an isomorphism of residual fields in coordinates. -/
theorem vecMul_inverseRow {g : ℤ} (x : residualPart W' ι g) :
    x.1 ᵥ* Matrix.of (inverseRow φ) = ((φ g).symm x).1 := by
  have hx : x = ∑ y, if h : coordinateDegree W'.deg y = g then
      x.1 y • (⟨_, h ▸ single_mem_residualPart W' ι y 1⟩ : residualPart W' ι g) else 0 := by
    refine Subtype.ext ?_
    rw [AddSubmonoidClass.coe_finsetSum]
    conv_lhs => rw [pi_eq_sum_univ' x.1]
    refine Finset.sum_congr rfl fun y _ => ?_
    split_ifs with h
    · rfl
    · rw [x.2 y h, zero_smul]
      rfl
  conv_rhs => rw [hx]
  rw [map_sum, AddSubmonoidClass.coe_finsetSum, Matrix.vecMul_eq_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  split_ifs with h
  · subst h
    rw [map_smul]
    rfl
  · rw [x.2 y h, zero_smul, map_zero]
    rfl

/-- Isomorphic spaces of residual fields have as many coordinates in each degree. -/
theorem exists_equiv_coordinateDegree
    (φ : ∀ g, residualPart W'' ι g ≃ₗ[ℝ] residualPart W' ι g) :
    ∃ τ : Bool × ι × W'.Res ≃ Bool × ι × W''.Res,
      ∀ x, coordinateDegree W''.deg (τ x) = coordinateDegree W'.deg x := by
  have hc : ∀ (V : ResidualSpace P) (g : ℤ), finrank ℝ (residualPart V ι g) =
      Fintype.card {y : Bool × ι × V.Res // coordinateDegree V.deg y = g} := fun V g => by
    have h : residualPart V ι g = ⨅ y ∈ {y | coordinateDegree V.deg y = g}ᶜ, LinearMap.ker
        (LinearMap.proj y : (Bool × ι × V.Res → ℝ) →ₗ[ℝ] ℝ) := by
      ext v
      simp [residualPart]
    rw [h, (LinearMap.iInfKerProjEquiv ℝ (fun _ : Bool × ι × V.Res => ℝ)
      disjoint_compl_right (Set.union_compl_self _).ge).finrank_eq, finrank_fintype_fun_eq_card]
    rfl
  exact ⟨Equiv.ofFiberEquiv fun g => Fintype.equivOfCardEq (by
    rw [← hc, ← hc, (φ g).finrank_eq]), fun x => Equiv.ofFiberEquiv_map _ x⟩

end Equiv

/-- **A space of residual fields that is isomorphic to a smaller one is the base of a hedgehog
fibration** over which the free state goes to the free state. -/
theorem exists_isHedgehog_of_equiv {M : Bool → W''.Res → W.Res → ℝ}
    (hM : IsResidualReduction W W'' M) (φ : ∀ g, residualPart W'' ι g ≃ₗ[ℝ] residualPart W' ι g)
    (hφ : ∀ g h x y, residualForm W' ι g h (φ g x) (φ h y) = residualForm W'' ι g h x y)
    (hS : ∀ g h (x : residualPart W'' ι g) (y : residualPart W'' ι h),
      actionValue W' (φ g x).1 (φ h y).1 = actionValue W'' x.1 y.1) :
    ∃ (π : ∀ g, residualPart W ι g →ₗ[ℝ] residualPart W' ι g)
      (M₀ : Bool × ι × W'.Res → Bool × ι × W.Res → ℝ) (L : Submodule ℝ (Bool × ι × W.Res → ℝ))
      (κ : LaurentSeries ℂ), IsHedgehog (residualForm W ι) (residualForm W' ι) π ∧
      (∀ g x, ∃ v, v.1 = x.1 ᵥ* Matrix.of M₀ ∧ π g v = x ∧
        ∀ h u, π h u = 0 → residualForm W ι g h v u = 0) ∧
      IsFibreIntegral n P.aPart W.deg W'.deg M₀ L
        (exp (W.residualAction : List (W.gaugeData.variables ι).Point → StateRing))
        (exp (W'.residualAction : List (W'.gaugeData.variables ι).Point → StateRing)) κ := by
  let Φ : ∀ g, residualPart W' ι g →ₗ[ℝ] residualPart W ι g := fun g =>
    zeroSection hM.1 g ∘ₗ (φ g).symm.toLinearMap
  let M₀ : Bool × ι × W'.Res → Bool × ι × W.Res → ℝ := fun x =>
    inverseRow φ x ᵥ* reductionMatrix W W'' ι M
  have hΦ : ∀ g (x : residualPart W' ι g), (Φ g x).1 = x.1 ᵥ* Matrix.of M₀ := fun g x => by
    rw [show Matrix.of M₀ = Matrix.of (inverseRow φ) * reductionMatrix W W'' ι M from
      funext fun x => (Matrix.mul_apply_eq_vecMul _ _ _).symm, ← Matrix.vecMul_vecMul,
      vecMul_inverseRow]
    rfl
  have hsec : ∀ g x, fibration (ι := ι) hM.1 g (zeroSection hM.1 g x) = x :=
    apply_adjoint isOddSymplectic_residualForm (b := residualForm W ι) (Φ := zeroSection hM.1)
      (fun _ _ x y => (coordinatePairing_vecMul hM x.1 y.1).1)
      (fun _ _ => residualForm_zeroSection hM.1)
  have hadj : ∀ g h x v, residualForm W ι g h (Φ g x) v =
      residualForm W' ι g h x (φ h (fibration hM.1 h v)) := fun g h x v =>
    (residualForm_zeroSection hM.1 _ v).trans ((hφ g h _ _).symm.trans
      (congrArg (residualForm W' ι g h · _) ((φ g).apply_symm_apply x)))
  have hπΦ : ∀ g x, φ g (fibration hM.1 g (Φ g x)) = x := fun g x =>
    (congrArg (φ g) (hsec g _)).trans ((φ g).apply_symm_apply x)
  obtain ⟨m, de, e, f, σ, hdeg, horth, hdual, hspan, hpar, heven, hdet, hrad⟩ :=
    exists_frame (ι := ι) hM
  obtain ⟨τ, hτ⟩ := exists_equiv_coordinateDegree φ
  have he := fun r y => (hdeg r y).1
  let q : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun r s => actionValue W (e r) (e s)
  have hq : ∀ r s, de r + de s ≠ 0 → q r s = 0 := fun r s =>
    actionValue_eq_zero W _ _ (he r) (he s)
  have hact : ∀ x x', actionValue W (M₀ x) (M₀ x') = W'.actionCoefficient x x' := fun x x' => by
    refine (coordinatePairing_vecMul hM _ _).2.trans ((hS _ _ _ _).symm.trans ?_)
    rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
    simp [actionValue, Pi.single_apply]
  have hcrit : ∀ x r, actionValue W (M₀ x) (e r) = 0 := fun x r =>
    (bilin_vecMul (actionForm W) _ _).2.trans (Finset.sum_eq_zero fun y _ =>
      mul_eq_zero_of_right _ (hrad r y).1)
  refine ⟨fun g => (φ g).toLinearMap ∘ₗ fibration hM.1 g, M₀, Submodule.span ℝ (Set.range e), _,
    (isHedgehog_iff_exists_adjoint isOddSymplectic_residualForm isOddSymplectic_residualForm).2
      ⟨Φ, fun g h x y => (hadj g h x _).trans (congrArg _ (hπΦ h y)), hadj⟩,
    fun g x => ⟨Φ g x, hΦ g x, hπΦ g x, fun h u hu =>
      (hadj g h x u).trans ((congrArg _ hu).trans (map_zero _))⟩,
    m, de, e, f, (τ.sumCongr (Equiv.refl _)).trans σ, q,
    comap (forgetLines de _) (exp (W'.residualAction :
      List (W'.gaugeData.variables ι).Point → StateRing)), rfl, hdeg, fun r x => ⟨?_, ?_⟩, hdual,
    ?_, ?_, heven, fun r s => ⟨actionValue_symm W _ _ (he r) (he s), hq r s⟩, hdet,
    comap_mem _ (exp_mem (residualAction_mem W')), fun r s => (congrArg _
      (comap_forgetLines_eq_zero _ _ _ _ ⟨_, List.mem_cons_self, rfl⟩)).trans (map_zero _), ?_,
    isSeriesExpectation_comap_forgetLines _, rfl⟩
  · exact (bilin_vecMul (pairingForm W.deg n) _ _).1.trans (Finset.sum_eq_zero fun y _ =>
      mul_eq_zero_of_right _ (horth r y).1)
  · exact (bilin_vecMul (pairingForm W.deg n) _ _).1.trans (Finset.sum_eq_zero fun y _ =>
      mul_eq_zero_of_right _ (horth r y).2)
  · refine top_unique (hspan.ge.trans (Submodule.span_le.2 ?_))
    rintro v ((⟨y, rfl⟩ | hv) | hv)
    · have h1 : componentMatrix ι M y =
          (φ _ ⟨_, single_mem_residualPart W'' ι y 1⟩).1 ᵥ* Matrix.of M₀ := by
        rw [← hΦ]
        show _ = ((φ _).symm (φ _ _)).1 ᵥ* reductionMatrix W W'' ι M
        rw [LinearEquiv.symm_apply_apply]
        exact (Matrix.single_one_vecMul y (reductionMatrix W W'' ι M)).symm
      rw [h1, Matrix.vecMul_eq_sum]
      exact Submodule.sum_mem _ fun x _ => Submodule.smul_mem _ _
        (Submodule.subset_span (Or.inl (Or.inl ⟨x, rfl⟩)))
    · exact Submodule.subset_span (Or.inl (Or.inr hv))
    · exact Submodule.subset_span (Or.inr hv)
  · rintro (x | x)
    · refine (hpar (Sum.inl (τ x))).trans (iff_of_eq (congrArg Even ?_))
      exact hτ x
    · exact hpar (Sum.inr x)
  · rw [comap_exp _ (twist_residualAction W),
      comap_residualAction_of_rows (M₀ := M₀)
        (fun x => (Φ _ ⟨_, single_mem_residualPart W' ι x 1⟩).2) hact hcrit he,
      exp_add (twist_seriesQuadratic de _ q hq)
        (fun b => by rw [← comap_twist, twist_residualAction]),
      ← comap_exp _ (twist_residualAction W')]

end QuantisationTheory.BVBFV
