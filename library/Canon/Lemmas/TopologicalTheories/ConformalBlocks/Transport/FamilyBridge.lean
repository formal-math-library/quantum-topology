/-
The inputs of the transport of vacua from families of functions and of motions.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Motions.Family
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Transport.FamilyCombination
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Transport.FamilyExpansions
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Transport.Vacua

/-!
# The moving spaces of functions of a smooth family

Near every parameter of a smooth family of pointed curves the expansions of the functions regular
off the points move in families, every monomial is one of them up to finitely many fixed polar
parts, and the fields of motions carry the families of expansions to expansions.

## Main results

* `FarTopology.ConformalBlocks.PointedCurve.IsSmoothFamily.exists_hasFunctionFamilies`.
* `FarTopology.ConformalBlocks.PointedCurve.IsSmoothFamily.exists_familyBridge`.
-/

noncomputable section

open Set Filter Metric BordismB HahnSeries CFT
open scoped Topology Manifold ContDiff

namespace FarTopology.ConformalBlocks

/-- Families of series restrict to smaller sets of parameters. -/
theorem IsSeriesFamily.mono {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {n : WithTop ℕ∞}
    {J J' : Set P} {c : P → LaurentSeries ℂ} (h : IsSeriesFamily n J c) (hJ : J' ⊆ J) :
    IsSeriesFamily n J' c :=
  ⟨fun k => (h.1 k).mono hJ, h.2⟩

namespace PointedCurve

variable {S : MarkedSurface} {m : ℕ} {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {c : P → PointedCurve S m}

/-- The coefficients of a polar monomial. -/
theorem coeff_polarMonomial [DecidableEq (PointIndex S m)] (l : PointIndex S m × ℕ)
    (i : PointIndex S m) (k : ℕ) :
    (InsertionData.polarMonomial l i).coeff (-(k + 1 : ℤ)) = if l = (i, k) then 1 else 0 := by
  rcases eq_or_ne l.1 i with h | h
  · subst h
    rw [InsertionData.polarMonomial, Pi.single_eq_same]
    rcases eq_or_ne l.2 k with h' | h'
    · subst h'
      rw [coeff_single_same, if_pos rfl]
    · rw [coeff_single_of_ne (by omega), if_neg fun e => h' (congrArg Prod.snd e)]
  · rw [InsertionData.polarMonomial, Pi.single_eq_of_ne h.symm, coeff_zero,
      if_neg fun e => h (congrArg Prod.fst e)]

/-- **The components of the surface are told apart by the points** of one curve. -/
theorem exists_componentIndex (c : PointedCurve S m) :
    ∃ idx : S.surface.carrier → PointIndex S m, IsLocallyConstant idx ∧
      ∀ y, c.point (idx y) ∈ connectedComponent y := by
  set X := c.complexStructure.Curve
  have : LocallyConnectedSpace X := ChartedSpace.locallyConnectedSpace ℂ X
  have hb : ∀ y : X, ((y : ConnectedComponents X).out : X) ∈ connectedComponent y := fun y =>
    ConnectedComponents.coe_eq_coe'.1 (Quotient.out_eq (y : ConnectedComponents X))
  choose i hi using fun y : ConnectedComponents X => c.exists_point_mem (y.out : X)
  let f : X → PointIndex S m := fun y => i (y : ConnectedComponents X)
  have hf : IsLocallyConstant f := (IsLocallyConstant.iff_exists_open _).2 fun y =>
    ⟨connectedComponent y, isOpen_connectedComponent, mem_connectedComponent,
      fun y' hy' => congrArg i (ConnectedComponents.coe_eq_coe'.2 hy')⟩
  refine ⟨f, hf, fun y => ?_⟩
  let x : X := y
  show c.insertion.point (f x) ∈ connectedComponent x
  rw [connectedComponent_eq (hb x)]
  exact hi _

variable [FiniteDimensional ℝ P] [DecidableEq (PointIndex S m)]

/-- **The expansions of a smooth family move in families**, and the fields of motions carry
families of them to expansions, near every parameter. -/
theorem IsSmoothFamily.exists_hasFunctionFamilies (hc : IsSmoothFamily c) (p₀ : P) :
    ∃ J : Set P, IsOpen J ∧ p₀ ∈ J ∧ ∀ W ⊆ J, IsOpen W →
      HasFunctionFamilies ∞ W (fun p => (c p).insertion.expansions) ∧
      ∀ (e : P) (ℓ : P → PointIndex S m → LaurentSeries ℂ),
        (∀ i, IsSeriesFamily ∞ W fun p => ℓ p i) →
        (∀ p ∈ W, ∃ V, IsMotion (fun τ : ℝ => c (p + τ • e)) 0 V (ℓ p)) →
        IsMotionSeries ∞ W e (fun p => (c p).insertion.expansions) ℓ := by
  obtain ⟨T⟩ := nonempty_polarSystem hc p₀
  obtain ⟨d, U, hU, hp₀, hUT, hcancel⟩ := T.exists_cancel
  obtain ⟨idx, hidx, hidxc⟩ := (c p₀).exists_componentIndex
  -- the parameters at which the points lie in the same components
  have hJ : IsOpen {p | ∀ i, idx ((c p).point i) = idx ((c p₀).point i)} := by
    rw [show {p | ∀ i, idx ((c p).point i) = idx ((c p₀).point i)} =
      ⋂ i, (fun p => (c p).point i) ⁻¹' (idx ⁻¹' {idx ((c p₀).point i)}) from by ext p; simp]
    exact isOpen_iInter_of_finite fun i =>
      (hidx.isOpen_fiber _).preimage (hc.contMDiff_point i).continuous
  refine ⟨U ∩ {p | ∀ i, idx ((c p).point i) = idx ((c p₀).point i)}, hU.inter hJ,
    ⟨hp₀, fun i => rfl⟩, fun W hW hWo => ?_⟩
  have hWU : W ⊆ U := fun p hp => (hW hp).1
  have hWT : W ⊆ T.base := fun p hp => hUT (hWU hp)
  have hpt : ∀ p ∈ W, ∀ y, (c p).point (idx y) ∈ connectedComponent y := fun p hp y => by
    have h1 := hidxc ((c p).point (idx y))
    rw [(hW hp).2 (idx y)] at h1
    have h2 := hidxc ((c p₀).point (idx y))
    have h3 := hidxc y
    rw [connectedComponent_eq h3, connectedComponent_eq h2, ← connectedComponent_eq h1]
    exact mem_connectedComponent
  -- the expansions of a combination
  have hfam : ∀ (N : PointIndex S m → ℕ) (f : P → S.surface.carrier → ℂ),
      IsFunctionFamily c W N f → ∃ φ ∈ functionFamilies ∞ W fun p => (c p).insertion.expansions,
        ∀ p ∈ W, ∀ i, (φ p i).IsExpansionAtZero fun s => f p ((c p).coordInv i s) :=
      fun N f hf => by
    obtain ⟨φ, hφ, hφe, hφX⟩ := hf.exists_seriesFamily hWo
    exact ⟨φ, ⟨hφ, hφX⟩, hφe⟩
  have hoff : ∀ p ∈ W, ∀ i, ∀ᶠ s in 𝓝[≠] (0 : ℂ),
      (c p).coordInv i s ∉ range (c p).point := fun p hp i => by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (ball_mem_nhds 0 T.radius_pos)] with s (hs0 : s ≠ 0) hs
    exact (T.coordInv_mem i p (hWT hp) s hs).2 hs0
  refine ⟨⟨fun t ht ψ hψ => ?_, ?_⟩, fun e ℓ hℓ hV => ⟨hℓ, fun φ hφ φ' hd t ht => ?_⟩⟩
  -- every tuple lies in a family
  · obtain ⟨g, hg, hexp⟩ := hψ
    let N : PointIndex S m → ℕ := fun i => (-(ψ i).order).toNat
    choose A hA hAe using fun i => (hexp i).exists_eq_polar_add (N := N i)
      fun k hk => coeff_eq_zero_of_lt_order (by simp only [N] at hk; omega)
    obtain ⟨h0, v, hv, hgv⟩ := T.sum_form_eq_zero_and_eq (hWT ht) (f := g) (fun y hy => hg y hy)
      (fun i k => (ψ i).coeff (-(k + 1 : ℤ))) hA hAe
    obtain ⟨b, hb, hbf, hb0⟩ := hcancel _ polarIndex
      (fun _ => realCoefficient fun i (k : Fin (N i)) => (ψ i).coeff (-(k + 1 : ℤ)))
      fun _ => contDiffOn_const
    obtain ⟨φ, hφ, hφe⟩ := hfam _ _ (T.isFunctionFamily hWo hWT
      (Sum.elim (polarIndex (N := N)) (polarIndex (N := fun _ : PointIndex S m => d)))
      (N := fun i => N i + d) (b := fun p => Sum.elim
        (realCoefficient fun i (k : Fin (N i)) => (ψ i).coeff (-(k + 1 : ℤ))) (b p))
      (Sum.rec (fun a => a.1.2.2.trans_le (Nat.le_add_right _ _))
        fun a => a.1.2.2.trans_le (Nat.le_add_left _ _))
      (Sum.rec (fun a => contDiffOn_const) fun a => (hb a).mono hWU)
      (fun p hp => by rw [Fintype.sum_sum_type]; exact hbf p (hWU hp)) hv)
    refine ⟨φ, hφ, funext fun i => (hφe t ht i).eq_series ((hexp i).of_eventuallyEq ?_)⟩
    filter_upwards [hoff t ht i] with s hs
    refine (hgv _ hs).trans ?_
    rw [Fintype.sum_sum_type]
    simp [hb0 t (hWU ht) h0]
  -- the monomials
  · let Q := PointIndex S m × Fin d
    let η := Fintype.equivFin Q
    refine ⟨Fintype.card Q, fun a =>
      InsertionData.polarMonomial ((η.symm a).1, ((η.symm a).2 : ℕ)),
      fun a => Submodule.subset_span (mem_range_self _), fun l => ?_⟩
    obtain ⟨b, hb, hbf, -⟩ := hcancel Unit (fun _ => (l, false)) (fun _ _ => 1)
      fun _ => contDiffOn_const
    obtain ⟨φ, hφ, hφe⟩ := hfam _ _ (T.isFunctionFamily hWo hWT
      (Sum.elim (fun _ : Unit => (l, false)) (polarIndex (N := fun _ : PointIndex S m => d)))
      (N := fun _ => l.2 + 1 + d) (b := fun p => Sum.elim (fun _ => 1) (b p))
      (Sum.rec (fun _ => show l.2 < l.2 + 1 + d by omega)
        fun a => a.1.2.2.trans_le (Nat.le_add_left _ _))
      (Sum.rec (fun _ => contDiffOn_const) fun a => (hb a).mono hWU)
      (fun p hp => by rw [Fintype.sum_sum_type]; exact hbf p (hWU hp))
      (IsLocallyConstant.const (0 : ℂ)))
    let β : P → Q → ℂ := fun p q =>
      (b p (⟨q.1, q.2⟩, false) : ℂ) + (b p (⟨q.1, q.2⟩, true) : ℂ) * Complex.I
    refine ⟨φ, hφ, fun p a => β p (η.symm a), contDiffOn_pi.2 fun a => ?_,
      fun t ht i n hn => ?_⟩
    · exact ((Complex.ofRealCLM.contDiff.comp_contDiffOn ((hb _).mono hWU))).add
        ((Complex.ofRealCLM.contDiff.comp_contDiffOn ((hb _).mono hWU)).mul contDiffOn_const)
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = -(k + 1 : ℤ) := ⟨(-n - 1).toNat, by omega⟩
    simp only [Pi.sub_apply, coeff_sub, Finset.sum_apply, coeff_sum, Pi.smul_apply,
      coeff_smul, smul_eq_mul, coeff_polarMonomial]
    rw [T.coeff_combination (hWT ht) _ _ (IsLocallyConstant.const (0 : ℂ)) (hφe t ht) i k,
      Fintype.sum_sum_type, Equiv.sum_comp η.symm
        fun q : Q => β t q * if (q.1, (q.2 : ℕ)) = (i, k) then 1 else 0]
    simp only [Sum.elim_inl, Sum.elim_inr, Finset.univ_unique, Finset.sum_singleton,
      Fintype.sum_prod_type, Fintype.sum_sigma, Fintype.sum_bool, polarUnit, polarIndex,
      cond_true, cond_false, Complex.ofReal_one, mul_one, β, Q]
    rw [sub_sub, sub_eq_zero]
    refine congrArg _ (Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun q _ => ?_)
    by_cases h : a = i ∧ (q : ℕ) = k
    · obtain ⟨rfl, rfl⟩ := h
      simp [add_comm]
    · simp [Prod.ext_iff, h]
  -- derivatives along motions
  · obtain ⟨V, hVt⟩ := hV t ht
    choose bd hbd using fun i => (hφ.1 i).2
    let N : PointIndex S m → ℕ := fun i => (-(bd i)).toNat
    let a : P → ∀ i, Fin (N i) → ℂ := fun p i k => (φ p i).coeff (-(k + 1 : ℤ))
    have hgv : ∀ p ∈ W, (∑ q, realCoefficient (a p) q • T.form (polarIndex q) p) = 0 ∧
        ∃ (g : S.surface.carrier → ℂ) (v : S.surface.carrier → ℂ), IsLocallyConstant v ∧
          (∀ i, (φ p i).IsExpansionAtZero fun s => g ((c p).coordInv i s)) ∧
          ∀ y ∉ range (c p).point,
            g y = (∑ q, (realCoefficient (a p) q : ℂ) * T.fn (polarIndex q) p y) + v y := by
      intro p hp
      obtain ⟨g, hg, hexp⟩ := hφ.2 p hp
      choose A hA hAe using fun i => (hexp i).exists_eq_polar_add (N := N i)
        fun k hk => hbd i p k (by simp only [N] at hk; omega)
      obtain ⟨h0, v, hv, hgv⟩ := T.sum_form_eq_zero_and_eq (hWT hp) (f := g)
        (fun y hy => hg y hy) (a p) hA hAe
      exact ⟨h0, g, v, hv, hexp, hgv⟩
    have hbs : ∀ q, ContDiffOn ℝ ∞ (fun p => realCoefficient (a p) q) W := by
      rintro ⟨l, _ | _⟩
      · exact Complex.reCLM.contDiff.comp_contDiffOn ((hφ.1 l.1).1 _)
      · exact Complex.imCLM.contDiff.comp_contDiffOn ((hφ.1 l.1).1 _)
    have hF := T.isFunctionFamily hWo hWT polarIndex (N := N) (fun q => q.1.2.2) hbs
      (fun p hp => (hgv p hp).1) (IsLocallyConstant.const (0 : ℂ))
    obtain ⟨χ, hχ, hχe⟩ := hfam _ _ hF
    let κ : P → PointIndex S m → ℂ := fun p i => (φ p i).coeff 0 - (χ p i).coeff 0
    have hG := hF.add_componentwise hWo hidx (a := κ) (fun i => ((hφ.1 i).1 0).sub ((hχ.1 i).1 0))
      T.radius_pos (fun i p hp s hs => (T.coordInv_mem i p (hWT hp) s hs).1)
      (fun p hp => (hW hp).2)
    refine hG.motion_mem_expansions hc hWo (φ := φ) ?_ ht (fun i k => hd i k t ht) hVt
    intro p hp i
    obtain ⟨-, g, v, hv, hexp, hgv⟩ := hgv p hp
    have hv0 : ∀ j, ∀ᶠ s in 𝓝[≠] (0 : ℂ), v ((c p).coordInv j s) = v ((c p).point j) := by
      intro j
      have ht0 := (((c p).insertion.coord j).continuousAt_symm
        (T.coordInv_mem j p (hWT hp) 0 (mem_ball_self T.radius_pos)).1)
      refine nhdsWithin_le_nhds (ht0.preimage_mem_nhds ((hv.isOpen_fiber _).mem_nhds ?_))
      show v ((c p).coordInv j 0) = _
      rw [coordInv_zero]
    have hκ : ∀ j, κ p j = v ((c p).point j) := fun j => by
      have h : (φ p j + (-1 : ℂ) • χ p j).IsExpansionAtZero
          fun _ => v ((c p).point j) * (0 : ℂ) ^ (0 : ℤ) := by
        refine ((hexp j).add_series ((hχe p hp j).smul_series (-1))).of_eventuallyEq ?_
        filter_upwards [hv0 j, hoff p hp j] with s hs hs'
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hgv _ hs', hs, zpow_zero, mul_one,
          Function.const_apply]
        ring
      have h' := h.eq_series ((LaurentSeries.isExpansionAtZero_monomial 0 (v ((c p).point j))
        ).of_eventuallyEq (.of_forall fun s => by simp))
      have h'' := congrArg (fun x : LaurentSeries ℂ => x.coeff 0) h'
      simp only [coeff_add, coeff_smul, smul_eq_mul, neg_one_mul, coeff_single_same,
        ← sub_eq_add_neg] at h''
      exact h''
    refine (hexp i).of_eventuallyEq ?_
    filter_upwards [hoff p hp i] with s hs
    show g _ = _
    rw [hgv _ hs, hκ, hv.apply_eq_of_isPreconnected isPreconnected_connectedComponent
      mem_connectedComponent (hpt p hp ((c p).coordInv i s))]
    simp

/-- **The inputs of the transport of vacua**: near every parameter, families of functions and in
every direction a family of fields of motions. -/
theorem IsSmoothFamily.exists_familyBridge (hc : IsSmoothFamily c) (p₀ : P) :
    ∃ (J : Set P) (ℓ : P → P → PointIndex S m → LaurentSeries ℂ), IsOpen J ∧ p₀ ∈ J ∧
      (∀ p ∈ J, ∀ v, ∃ V, IsMotion (fun τ : ℝ => c (p + τ • v)) 0 V (ℓ p v)) ∧
      (∀ p ∈ J, ∀ (a : ℝ) (v w : P),
        ℓ p (a • v + w) = fun i => (a : ℂ) • ℓ p v i + ℓ p w i) ∧
      ∀ W ⊆ J, IsOpen W → HasFunctionFamilies ∞ W (fun p => (c p).insertion.expansions) ∧
        ∀ e, IsMotionSeries ∞ W e (fun p => (c p).insertion.expansions) fun p => ℓ p e := by
  obtain ⟨J, hJ, hpJ, h⟩ := hc.exists_hasFunctionFamilies p₀
  obtain ⟨J', ℓ, hJ', hpJ', hm, hs, hl⟩ := hc.exists_motion_family p₀
  refine ⟨J ∩ J', ℓ, hJ.inter hJ', ⟨hpJ, hpJ'⟩, fun p hp => hm p hp.2, fun p hp => hl p hp.2,
    fun W hW hWo => ?_⟩
  obtain ⟨h1, h2⟩ := h W (fun p hp => (hW hp).1) hWo
  exact ⟨h1, fun e => h2 e _ (fun i => (hs e i).mono fun p hp => (hW hp).2)
    fun p hp => hm p (hW hp).2 e⟩

end PointedCurve

end FarTopology.ConformalBlocks

end
