import Canon.Other.Proofs.Lemmas.QuantumGroup.E8.Weights
import Canon.Other.Proofs.Lemmas.QuantumGroup.RMatrixEveryParameter.Monodromy
import Canon.Other.Proofs.Lemmas.QuantumGroup.Tilting.Criterion
import Canon.Other.Proofs.Lemmas.QuantumGroup.Tilting.Negligible

/-!
# The long branch of `E₈` at level 30

Let `ω` and `ω'` be the fundamental weights of two consecutive nodes of the long branch of `E₈`,
counted from the node of the adjoint representation. The root `ω' - ω` gives a layer `ω'` of
`T(ω) ⊗ T(α̃)`, and no other regular dominant weight between `ω'` and `ω + α̃` is linked to it. So
`T(ω')` is a direct summand, negligible if `T(ω)` is.

## Main statements

* `Canon.LusztigSpecialisation.isNegligibleModule_of_weylMultiplicity_tensor`
* `Canon.LusztigSpecialisation.weylMultiplicity_tensor_branch_ne_zero`
* `Canon.LusztigSpecialisation.isNegligibleModule_branch`
-/

noncomputable section

open Finsupp Module CategoryTheory MonoidalCategory

namespace Canon.LusztigSpecialisation

universe u

variable {I : Type} [Fintype I] {D : CartanDatum I} {k : Type u} [Field k] [CharZero k]
  {ζ s : kˣ} {word : List I}

/-- If `c` is a regular layer of a product of a negligible tilting module with a tilting module and
no other regular dominant weight lies between `c` and the greatest weight of the product, the
indecomposable tilting modules of highest weight `c` are negligible. -/
theorem isNegligibleModule_of_weylMultiplicity_tensor (hD : D.IsFiniteType)
    (hgcd : D.symmetriserGcd = 1) (hs : s ^ D.weightDenominator = ζ)
    (hmono : ∀ V : FinDimModule k (LusztigSpecialisation D ζ), IsTypeOne D ζ V →
      HasCommutingMonodromy D ζ s V word)
    {X Y : FinDimModule k (LusztigSpecialisation D ζ)} (hX : tiltingModules D ζ X)
    (hY : tiltingModules D ζ Y)
    (hXneg : IsNegligibleModule (isPivotalElement_pivotalElement (k := k) (ζ := ζ) hD) X)
    {a b : I → ℤ} (ha : IsGreatestWeight D ζ X a) (hb : IsGreatestWeight D ζ Y b) {c : I → ℕ}
    (hc : weylMultiplicity D ζ (X ⊗ Y : FinDimModule k (LusztigSpecialisation D ζ))
      (fun i => (c i : ℤ)) ≠ 0)
    (hreg : D.weylProduct ζ ((fun i => (c i : ℤ)) + D.weylVector) ≠ 0)
    (hbetween : ∀ (κ : I → ℤ) (x y : I →₀ ℤ), D.weightLattice.IsDominant κ → 0 ≤ x → 0 ≤ y →
      κ + D.weightLattice.rootHom x = a + b →
      κ = (fun i => (c i : ℤ)) + D.weightLattice.rootHom y →
      D.weylProduct ζ (κ + D.weylVector) ≠ 0 → κ = fun i => (c i : ℤ))
    {T : Type u} [AddCommGroup T] [Module k T] [Module (LusztigSpecialisation D ζ) T]
    [IsScalarTower k (LusztigSpecialisation D ζ) T] [FiniteDimensional k T]
    (hT : IsTypeOne D ζ T) (hTc : IsHighestWeightTilting D ζ T c) :
    IsNegligibleModule (isPivotalElement_pivotalElement (k := k) (ζ := ζ) hD) T := by
  let Z : FinDimModule k (LusztigSpecialisation D ζ) := X ⊗ Y
  have := tiltingModules_isMonoidal (ζ := ζ) (k := k) hD
  have hZT : tiltingModules D ζ Z := ObjectProperty.prop_tensor hX hY
  obtain ⟨p, q, hpq, hind, hp⟩ := exists_isCompl_weylMultiplicity_ne_zero hZT.1 hc
  have : FiniteDimensional k p :=
    Module.Finite.of_injective (p.subtype.restrictScalars k) p.injective_subtype
  let P := FinDimModule.of k (LusztigSpecialisation D ζ) p
  have hP1 : IsTypeOne D ζ P := hZT.1.submodule p
  have hPT : IsTilting D ζ P := hZT.2.of_isCompl hD hZT.1 hpq
  obtain ⟨n, hn⟩ := hPT.exists_isHighestWeightTilting hD hP1 hind
  have hnlayer := hn.2.2.isMaximalWeight.weylMultiplicity_ne_zero hD hP1 hPT.1
  -- the highest weight of the summand is linked to `c` and lies between `c` and `a + b`
  obtain ⟨g, hg, hgc⟩ := exists_affineWeyl_of_weylMultiplicity_ne_zero hD hs hP1 hPT.1 hind
    (hmono P hP1) hp hnlayer
  rw [hgcd, pow_one] at hg
  have hnreg : D.weylProduct ζ ((fun i => (n i : ℤ)) + D.weylVector) ≠ 0 := by
    rw [← hgc, hD.weylProduct_affineWeylGroup hg]
    exact mul_ne_zero (Int.cast_ne_zero.2 (Units.ne_zero _)) hreg
  obtain ⟨y, hy, ey⟩ := hn.2.2.2.2 _
    (weightSpace_ne_bot_of_weylMultiplicity_ne_zero hD hP1 hPT.1 hp)
  obtain ⟨x, hx, ex⟩ := (isGreatestWeight_tensor hD hX.1 hY.1 ha hb).2.2 (fun i => (n i : ℤ)) (by
    obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).1 hn.2.2.2.1
    exact (Submodule.ne_bot_iff _).2 ⟨(show p from v).1, (mem_weightSpace_submodule p).1 hv,
      fun h => hv0 (Subtype.ext h)⟩)
  obtain rfl : n = c := funext fun i => Int.natCast_inj.1
    (congrFun (hbetween _ x y (fun i => Int.natCast_nonneg _) hx hy ex.symm ey hnreg) i)
  obtain ⟨f⟩ := hTc.nonempty_linearEquiv hD hT hP1 hn
  have hPneg : IsNegligibleModule (isPivotalElement_pivotalElement (k := k) (ζ := ζ) hD) P :=
    IsNegligibleModule.of_retract_tensor (W := Y) hXneg (i := p.subtype)
      (r := p.projectionOnto q hpq)
      (LinearMap.ext fun v => Submodule.projectionOnto_apply_left hpq v)
  exact IsNegligibleModule.of_retract hPneg (i := f.toLinearMap) (r := f.symm.toLinearMap)
    (LinearMap.ext fun v => f.symm_apply_apply v)

variable [DecidableEq I] {e : I ≃ Fin 8}

/-- For `ω` and `ω'` consecutive fundamental weights of the long branch of `E₈`, `ω'` is a layer of
`T(ω) ⊗ T(α̃)`. -/
theorem weylMultiplicity_tensor_branch_ne_zero (hD : D.IsNormalisedSimple)
    (he : D.IsE8Labelling e) (r : Fin 4) {X Y : FinDimModule k (LusztigSpecialisation D ζ)}
    {n c : I → ℕ} (hn : n = Pi.single (e.symm (![7, 6, 5, 4] r)) 1)
    (hc : c = Pi.single (e.symm (![6, 5, 4, 3] r)) 1)
    (hX : IsTypeOne D ζ X) (hXT : IsHighestWeightTilting D ζ X n) (hY : IsTypeOne D ζ Y)
    (hYθ : IsGreatestWeight D ζ Y (D.weightLattice.rootHom (CartanDatum.e8BranchRoot e 0)))
    (hroot : D.weightLattice.rootHom (CartanDatum.e8BranchRoot e r.succ) =
      (fun i => (c i : ℤ)) - fun i => (n i : ℤ)) :
    weylMultiplicity D ζ (X ⊗ Y : FinDimModule k (LusztigSpecialisation D ζ))
      (fun i => (c i : ℤ)) ≠ 0 := by
  have hD' := hD.1.1
  have hgcd := hD.symmetriserGcd_eq_one
  set b₀ := CartanDatum.e8BranchRoot e 0
  set b := CartanDatum.e8BranchRoot e r.succ
  have hθ := he.isHighestRoot hD
  -- pairings with fundamental weights and with `ρ`
  have hfund : ∀ (j : Fin 8) (y : I →₀ ℤ),
      D.weightPairing (fun i => ((Pi.single (e.symm j) 1 : I → ℕ) i : ℤ)) y = y (e.symm j) :=
    fun j y => by
      rw [he.weightPairing_eq hD, Finset.sum_eq_single j]
      · simp
      · intro k _ hk
        simp [Pi.single_eq_of_ne (fun h => hk (e.symm.injective h))]
      · simp
  have hrho : ∀ y : I →₀ ℤ, D.weightPairing D.weylVector y = ∑ i, y i := fun y => by
    rw [he.weightPairing_eq hD, ← e.symm.sum_comp fun i => y i]
    simp [CartanDatum.weylVector]
  have hpair : ∀ (μ : I → ℤ) (y : I →₀ ℤ),
      D.weightForm (μ + D.weightLattice.rootHom y) (μ + D.weightLattice.rootHom y) =
        D.weightForm μ μ + ((2 * D.weightPairing μ y + D.form y y : ℤ) : ℚ) := fun μ y => by
    rw [hD'.weightForm_self_add_rootHom, CartanDatum.weightPairing_rootHom, hgcd, Nat.cast_one,
      div_one]
    push_cast
    ring
  have heven : ∀ y : I →₀ ℤ, 2 ∣ D.form y y := fun y => by
    simpa using D.two_mul_dvd_form_self 1 y fun k => one_dvd _
  have hroot2 : ∀ β ∈ D.positiveRoots, D.form β β = 2 := fun β hβ => by
    obtain ⟨⟨g, hg, i, rfl⟩, -⟩ := hβ
    rw [D.form_of_mem_weylGroup hg, CartanDatum.form_single, CartanDatum.dot_self, he.d_eq_one hD]
    norm_num
  have hb : b ∈ D.positiveRoots := he.mem_positiveRoots_branchRoot hD r.succ
  -- `ω' - ω` is a weight of `Y`
  have hYb : weightSpace D ζ Y (D.weightLattice.rootHom b) ≠ ⊥ := by
    obtain ⟨g, hg, hdom⟩ := hD'.exists_apply_dominant (D.weightLattice.rootHom b)
    obtain ⟨h, hh, hgh⟩ := RootDatum.exists_mem_weylGroup_rootHom (R := D.weightLattice) hg
    have hle : h b ≤ b₀ := by
      rcases hD'.mem_positiveRoots_or_neg hh hb with h' | h'
      · exact hθ.2 _ h'
      · exact (neg_nonneg.1 h'.2).trans hθ.1.2
    rcases he.eq_zero_or_eq_of_dominant_le hle (fun i => by
      rw [← RootDatum.coroot_rootHom (R := D.weightLattice), ← hgh]
      exact hdom i) with h0 | h0
    · exact absurd ((map_eq_zero_iff h h.injective).1 h0)
        (CartanDatum.ne_zero_of_mem_positiveRoots hb)
    · have := weightSpace_weylGroup_ne_bot (inv_mem hg) hYθ.2.1
      rwa [show b₀ = h b from h0.symm, ← hgh, ← LinearEquiv.mul_apply, inv_mul_cancel] at this
  have hYnorm : ∀ {μ : I → ℤ}, weightSpace D ζ Y μ ≠ ⊥ →
      D.weightForm μ μ ≤ D.weightForm (D.weightLattice.rootHom b₀)
        (D.weightLattice.rootHom b₀) := fun hμ =>
    hD'.weightForm_self_le_of_below
      (fun i => by rw [RootDatum.coroot_rootHom]; exact hθ.coroot_nonneg hD' i)
      (P := fun μ => weightSpace D ζ Y μ ≠ ⊥)
      (fun μ i h => weightSpace_weylGroup_ne_bot (Subgroup.subset_closure ⟨i, rfl⟩) h)
      (fun μ h => hYθ.2.2 μ h) hμ
  have hb₀norm : D.weightForm (D.weightLattice.rootHom b₀) (D.weightLattice.rootHom b₀) = 2 := by
    rw [hD'.weightForm_rootHom, CartanDatum.weightPairing_rootHom, hroot2 _ hθ.1, hgcd]
    norm_num
  refine weylMultiplicity_tensor_ne_zero hD' hX hXT.1.1 hY (σ := fun i => (n i : ℤ))
    (fun i => Int.natCast_nonneg _)
    (hXT.2.2.isMaximalWeight.weylMultiplicity_ne_zero hD' hX hXT.1.1) (hroot ▸ hYb)
    fun σ' hσ' w hw hv => ?_
  obtain ⟨m, rfl⟩ := exists_natCast_of_weylMultiplicity_ne_zero hσ'
  obtain ⟨z, hz, ez⟩ := hXT.2.2.2.2 _
    (weightSpace_ne_bot_of_weylMultiplicity_ne_zero hD' hX hXT.1.1 hσ')
  -- the conjugate is lower
  obtain ⟨t, ht, et⟩ : ∃ t : I →₀ ℤ, 0 ≤ t ∧ (fun i => (m i : ℤ)) + D.weylVector =
      w ((fun i => (m i : ℤ)) + D.weylVector) + D.weightLattice.rootHom t := by
    have hm : (fun i => (m i : ℤ)) + D.weylVector = fun i => ((m i + 1 : ℕ) : ℤ) := by
      funext i; simp [CartanDatum.weylVector]
    have := finiteDimensional_weylModule (ζ := ζ) (n := fun i => m i + 1) hD'
    rw [hm]
    exact (isGreatestWeight_weylModule (ζ := ζ) (n := fun i => m i + 1) hD').2.2 _
      (weightSpace_weylGroup_ne_bot hw
        ((isGreatestWeight_weylModule (ζ := ζ) (n := fun i => m i + 1) hD').2.1))
  obtain ⟨v, hv0, ev⟩ := hYθ.2.2 _ hv
  set u := w ((fun i => (m i : ℤ)) + D.weylVector) with hu
  have hsum : b₀ = b + (z + t) + v := hD'.rootHom_injective (by
    rw [map_add, map_add, map_add, hroot, ev]
    linear_combination (norm := module) ez + et)
  have hC : ∀ k, (z + t) (e.symm k) ≤
      CartanDatum.e8BranchCoefficient 0 k - CartanDatum.e8BranchCoefficient r.succ k := fun k => by
    have h1 := congrArg (fun f : I →₀ ℤ => f (e.symm k)) hsum
    have := hv0 (e.symm k)
    simp [b₀, b] at h1 this ⊢
    linarith
  have hCn : (z + t) (e.symm (![7, 6, 5, 4] r)) ≤ 1 := (hC _).trans
    ((by decide +kernel : ∀ r : Fin 4, CartanDatum.e8BranchCoefficient 0 (![7, 6, 5, 4] r) -
      CartanDatum.e8BranchCoefficient r.succ (![7, 6, 5, 4] r) ≤ 1) r)
  have hCc : (z + t) (e.symm (![6, 5, 4, 3] r)) = 0 := le_antisymm ((hC _).trans
    ((by decide +kernel : ∀ r : Fin 4, CartanDatum.e8BranchCoefficient 0 (![6, 5, 4, 3] r) -
      CartanDatum.e8BranchCoefficient r.succ (![6, 5, 4, 3] r) ≤ 0) r)) ((add_nonneg hz ht) _)
  -- the norms
  have hby : D.form (z + t) (z + t) ≤ 2 * (z + t) (e.symm (![7, 6, 5, 4] r)) := by
    have h1 := hYnorm hv
    rw [show (fun i => (c i : ℤ)) + D.weylVector - u = 0 + D.weightLattice.rootHom (b + (z + t))
      by rw [map_add, map_add, hroot]; linear_combination (norm := module) ez + et, hpair,
      hb₀norm] at h1
    have hcross : D.form b (z + t) = (z + t) (e.symm (![6, 5, 4, 3] r)) -
        (z + t) (e.symm (![7, 6, 5, 4] r)) := by
      rw [D.form_comm b, ← D.weightPairing_rootHom b (z + t), hroot, ← hfund, ← hfund, ← hn, ← hc,
        eq_sub_iff_add_eq, ← CartanDatum.weightPairing_add_left, sub_add_cancel]
    have h00 : D.weightForm (0 : I → ℤ) 0 = 0 := by
      have := hD'.weightForm_rootHom (0 : I → ℤ) 0
      simpa using this
    have h0 : D.weightPairing (0 : I → ℤ) (b + (z + t)) = 0 := by
      rw [he.weightPairing_eq hD]; simp
    rw [h00, h0, mul_zero, zero_add, zero_add] at h1
    have h2 : D.form (b + (z + t)) (b + (z + t)) ≤ 2 := by exact_mod_cast h1
    simp only [map_add, LinearMap.add_apply, D.form_comm z b, D.form_comm t b] at h2 hcross ⊢
    rw [hroot2 b hb] at h2
    simp only [Finsupp.add_apply] at hCc
    simp only [map_add, LinearMap.add_apply, Finsupp.add_apply] at *
    linarith
  have hnorm : 2 * D.weightPairing ((fun i => (n i : ℤ)) + D.weylVector) (z + t) -
      D.form (z + t) (z + t) =
      2 * D.weightPairing ((fun i => (n i : ℤ)) + D.weylVector) z - D.form z z := by
    have h1 := hD'.weightForm_self_weylGroup hw ((fun i => (m i : ℤ)) + D.weylVector)
    rw [← hu, show u = ((fun i => (n i : ℤ)) + D.weylVector) + D.weightLattice.rootHom (-(z + t))
      by rw [map_neg, map_add]; linear_combination (norm := module) -ez - et,
      show (fun i => (m i : ℤ)) + D.weylVector = ((fun i => (n i : ℤ)) + D.weylVector) +
        D.weightLattice.rootHom (-z) by rw [map_neg]; linear_combination (norm := module) -ez,
      hpair, hpair, add_right_inj] at h1
    have h2 : _ = _ := Int.cast_injective h1
    simp only [map_neg, LinearMap.neg_apply, neg_neg] at h2
    linarith
  have hzform : D.form z z ≤ z (e.symm (![7, 6, 5, 4] r)) := by
    rw [← hfund, ← hn, ← D.weightPairing_rootHom z z, ez, CartanDatum.weightPairing_add_left]
    have := CartanDatum.weightPairing_mono (D := D) (x := fun i => (m i : ℤ))
      (fun i => Int.natCast_nonneg _) hz
    rw [map_zero] at this
    linarith
  have htn := ht (e.symm (![7, 6, 5, 4] r))
  have hz0 : z = 0 := by
    by_contra hne
    have := hD'.2 z hne
    obtain ⟨q, hq⟩ := heven z
    simp only [Finsupp.add_apply, Finsupp.coe_zero, Pi.zero_apply] at hCn htn
    omega
  subst hz0
  simp only [zero_add, map_zero, mul_zero, sub_zero,
    Finsupp.coe_zero, Pi.zero_apply] at hby hnorm hzform ez
  rw [hn, CartanDatum.weightPairing_add_left, hfund, hrho] at hnorm
  have ht0 : t = 0 := Finsupp.ext fun i => by
    have := Finset.single_le_sum (f := fun i => t i) (fun i _ => ht i) (Finset.mem_univ i)
    have hi := ht i
    simp only [Finsupp.coe_zero, Pi.zero_apply] at this hi ⊢
    linarith
  subst ht0
  rw [map_zero, add_zero] at et
  rw [add_zero] at ez
  rw [← et, ez]

/-- At level 30 the tilting modules of the fundamental weights of the long branch of `E₈` are
negligible if that of the highest root is. -/
theorem isNegligibleModule_branch [IsAlgClosed k] (hD : D.IsNormalisedSimple)
    (he : D.IsE8Labelling e) (hζ : orderOf (ζ ^ 2) = 30)
    (hth : ∀ T : FinDimModule k (LusztigSpecialisation D ζ), IsTypeOne D ζ T →
      IsHighestWeightTilting D ζ T (Pi.single (e.symm 7) 1) →
      IsNegligibleModule (isPivotalElement_pivotalElement (k := k) (ζ := ζ) hD.1.1) T)
    (j : Fin 5) {T : Type u} [AddCommGroup T] [Module k T] [Module (LusztigSpecialisation D ζ) T]
    [IsScalarTower k (LusztigSpecialisation D ζ) T] [FiniteDimensional k T] (hT : IsTypeOne D ζ T)
    (hTn : IsHighestWeightTilting D ζ T (Pi.single (e.symm (![7, 6, 5, 4, 3] j)) 1)) :
    IsNegligibleModule (isPivotalElement_pivotalElement (k := k) (ζ := ζ) hD.1.1) T := by
  induction j using Fin.induction generalizing T with
  | zero => exact hth (FinDimModule.of k _ T) hT hTn
  | succ r ih =>
    have hcast : ∀ l : Fin 8, (fun i => ((Pi.single (e.symm l) 1 : I → ℕ) i : ℤ)) =
        CartanDatum.e8Weight e l := fun l => by
      funext i
      obtain ⟨m, rfl⟩ := e.symm.surjective i
      simp [Pi.single_apply]
    obtain ⟨word, hword⟩ := hD.1.1.exists_isLongestWord
    obtain ⟨s, hs⟩ : ∃ s : kˣ, s ^ D.weightDenominator = ζ := by
      obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (ζ : k) D.weightDenominator_pos
      exact ⟨Units.mk0 z fun h => ζ.ne_zero (by
        rw [← hz, h, zero_pow D.weightDenominator_pos.ne']), Units.ext (by simpa using hz)⟩
    obtain ⟨X, hX, hXT⟩ := exists_isHighestWeightTilting hD.1.1 (ζ := ζ)
      (Pi.single (e.symm (![7, 6, 5, 4, 3] r.castSucc)) 1)
    obtain ⟨Y, hY, hYT⟩ := exists_isHighestWeightTilting hD.1.1 (ζ := ζ)
      (Pi.single (e.symm 7) 1)
    have hXneg := ih hX hXT
    rw [show (![7, 6, 5, 4, 3] : Fin 5 → Fin 8) r.castSucc = ![7, 6, 5, 4] r by
      fin_cases r <;> rfl] at hXT
    rw [show (![7, 6, 5, 4, 3] : Fin 5 → Fin 8) r.succ = ![6, 5, 4, 3] r by
      fin_cases r <;> rfl] at hTn
    have hYθ : IsGreatestWeight D ζ Y
        (D.weightLattice.rootHom (CartanDatum.e8BranchRoot e 0)) := by
      rw [he.rootHom_branchRoot_zero, ← hcast]
      exact hYT.2.2
    refine isNegligibleModule_of_weylMultiplicity_tensor hD.1.1 hD.symmetriserGcd_eq_one hs
      (fun V hV ν =>
        have := finiteDimensional_weylModule (k := k) (ζ := ζ) (n := ν) hD.1.1
        exists_isRMatrixAction_commute_monodromy hD.1.1 hword hs hV (isTypeOne_weylModule D ζ ν))
      ⟨hX, hXT.1⟩ ⟨hY, hYT.1⟩ hXneg hXT.2.2 hYT.2.2
      (weylMultiplicity_tensor_branch_ne_zero hD he r rfl rfl hX hXT hY hYθ ?_) ?_ ?_ hT hTn
    · rw [he.rootHom_branchRoot_succ, hcast, hcast]
    · rw [hcast]
      exact he.weylProduct_e8Weight_ne_zero hD hζ (by fin_cases r <;> decide)
    · intro κ x y hκ hx hy hxe hye hreg
      rw [hcast] at hye ⊢
      rw [hcast, hcast] at hxe
      refine (he.eq_or_eq_of_between hD r (κ := κ) (fun i => hκ i) hx hy hxe hye).resolve_right
        fun h => hreg ?_
      rw [h]
      exact he.weylProduct_branch_add_eq_zero hD hζ r

end Canon.LusztigSpecialisation
