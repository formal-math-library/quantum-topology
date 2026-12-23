/-
The variation of the periods from the principal parts of the varied forms.
-/
import Canon.TopologicalTheories.ConformalBlocks.BergmanConnection
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Morphisms.Rauch.Forms
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Morphisms.Rauch.Series

/-!
# The trace of the variation of the periods

Let `Ω j` be the holomorphic forms with unit periods on a basis of `L` and `R` their periods over
classes of `L'`.  Let `D j` be meromorphic forms without periods on `L`, with the periods `R'` over
the classes of `L'`, and with the principal parts of `d (f ℓ)` at finitely many points, `f` the
coefficient of `Ω j`.  Then the trace of `R⁻¹ R'` is a sixth of the sum of the residues of
`(S_L' - S_L) ℓ`.  Nothing beyond the uniqueness of the normalised forms enters.

## Main results

* `FarTopology.ConformalBlocks.trace_inv_mul_eq_sum_residues`: this trace.
-/

open Set Filter StableMappingClass.Moduli AlgebraicTopology LaurentSeries
open scoped Manifold ContDiff Topology

noncomputable section

namespace FarTopology.ConformalBlocks

/-- The point is the zero of a coordinate centred at it. -/
theorem symm_zero_eq {X : Type*} [TopologicalSpace X] {ξ : OpenPartialHomeomorph X ℂ} {x : X}
    (hx : x ∈ ξ.source) (hξx : ξ x = 0) : ξ.symm 0 = x := by
  rw [← hξx, ξ.left_inv hx]

section Expansions

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  {η : CovectorField X} {x : X} {ξ : OpenPartialHomeomorph X ℂ} {c : LaurentSeries ℂ}

/-- An expansion without negative powers is that of a function holomorphic at `0`. -/
theorem IsFormExpansion.exists_analyticAt (h : IsFormExpansion η ξ c) (hx : x ∈ ξ.source)
    (hξx : ξ x = 0) (hc : ∀ k < 0, c.coeff k = 0) :
    ∃ A : ℂ → ℂ, AnalyticAt ℂ A (ξ x) ∧
      ∀ᶠ y in 𝓝[≠] x, ∀ v, η y v = A (ξ y) * coordinateDifferential ξ y v := by
  obtain ⟨F, hF, hη⟩ := h
  rw [symm_zero_eq hx hξx] at hη
  obtain ⟨A, hA, hFA, -⟩ := hF.exists_eq_zpow_mul (N := 0) hc
  refine ⟨A, hξx.symm ▸ hA, ?_⟩
  have ht : Tendsto ξ (𝓝[≠] x) (𝓝[≠] (0 : ℂ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨hξx ▸ (ξ.continuousAt hx).tendsto.mono_left
      nhdsWithin_le_nhds, ?_⟩
    filter_upwards [nhdsWithin_le_nhds (ξ.open_source.mem_nhds hx), self_mem_nhdsWithin]
      with y hy (hyx : y ≠ x) e
    exact hyx (ξ.injOn hy hx (e.trans hξx.symm))
  filter_upwards [hη, ht.eventually hFA] with y hy hy' v
  rw [hy v, hy', zpow_zero, one_mul]

/-- The expansion only depends on the form next to the point. -/
theorem IsFormExpansion.congr {η' : CovectorField X} (h : IsFormExpansion η ξ c)
    (heq : ∀ᶠ y in 𝓝[≠] ξ.symm 0, η' y = η y) : IsFormExpansion η' ξ c := by
  obtain ⟨F, hF, hη⟩ := h
  refine ⟨F, hF, ?_⟩
  filter_upwards [hη, heq] with y hy hy' v
  rw [hy']
  exact hy v

variable [ChartedSpace ℂ X]

/-- A form holomorphic near a point has an expansion there without negative powers. -/
theorem IsHolomorphicFormOn.exists_isFormExpansion {U : Set X} (hη : IsHolomorphicFormOn η U)
    (hU : IsOpen U) (hξ : ξ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω X) (hx : x ∈ ξ.source) (hxU : x ∈ U)
    (hξx : ξ x = 0) : ∃ c, IsFormExpansion η ξ c ∧ ∀ k < 0, c.coeff k = 0 := by
  obtain ⟨g, hg, he⟩ := hη.exists_analyticAt hU hξ ⟨hx, hxU⟩
  obtain ⟨c, hc, hc0⟩ := exists_isExpansionAtZero_of_analyticAt (hξx ▸ hg)
  exact ⟨c, ⟨g, hc, (symm_zero_eq hx hξx).symm ▸ he.filter_mono nhdsWithin_le_nhds⟩, hc0⟩

end Expansions

/-- The expansion of a normalised form at its pole. -/
theorem IsNormalisedSecondKind.isFormExpansion {S : BordismB.ClosedOrientedManifold 2}
    [ChartedSpace ℂ S.carrier] {L : Submodule ℤ (singularCohomologyB ℤ S.carrier ℤ 1)}
    {x : S.carrier} {ξ : OpenPartialHomeomorph S.carrier ℂ} {m : ℕ} {η : CovectorField S.carrier}
    {c : LaurentSeries ℂ} (h : IsNormalisedSecondKind S L x ξ m η c) (hx : x ∈ ξ.source)
    (hξx : ξ x = 0) : IsFormExpansion η ξ c := by
  obtain ⟨-, -, -, f, hf, hfη⟩ := h
  refine ⟨f, hf, ?_⟩
  rw [symm_zero_eq hx hξx]
  filter_upwards [nhdsWithin_le_nhds (ξ.open_source.mem_nhds hx), self_mem_nhdsWithin]
    with y hy hyx v
  exact hfη y ⟨hy, hyx⟩ v

variable {S : BordismB.ClosedOrientedManifold 2} [ChartedSpace ℂ S.carrier]
  [RiemannSurface S.carrier] {L L' : Submodule ℤ (singularCohomologyB ℤ S.carrier ℤ 1)}
  {ι : Type*} [Fintype ι] {n : ℕ}

/-- **The trace of the variation of the periods** is a sixth of the sum of the residues of the
change of the projective connection times the expansions of the variation. -/
theorem trace_inv_mul_eq_sum_residues (hC : HasRegularCharts S.carrier)
    (hs : ∀ e ∈ atlas ℂ S.carrier, ContMDiffOn (𝓡 2) 𝓘(ℝ, ℂ) ∞ e e.source)
    {x : ι → S.carrier} (hinj : Function.Injective x) {ξ : ι → OpenPartialHomeomorph S.carrier ℂ}
    (hξ : ∀ i, ξ i ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S.carrier)
    (hx : ∀ i, x i ∈ (ξ i).source) (hξx : ∀ i, ξ i (x i) = 0)
    (hzero : ∀ θ ∈ holomorphicForms S.carrier, HasZeroPeriods S θ (range x)ᶜ L → θ = 0)
    {a b : Fin n → singularCohomologyB ℤ S.carrier ℤ 1} {γ δ : Fin n → ℝ → S.carrier}
    (ha : Submodule.span ℤ (range a) = L) (hb : ∀ k, b k ∈ L')
    (hγ : ∀ k, IsDualLoop S (a k) (γ k) ∧ range (γ k) ⊆ (range x)ᶜ)
    (hδ : ∀ k, IsDualLoop S (b k) (δ k) ∧ range (δ k) ⊆ (range x)ᶜ)
    {Ω : Fin n → CovectorField S.carrier} (hΩ : ∀ j, Ω j ∈ holomorphicForms S.carrier)
    {R R' : Matrix (Fin n) (Fin n) ℂ}
    (hΩγ : ∀ k j, pathIntegral (Ω j) (γ k) = if k = j then 1 else 0)
    (hΩδ : ∀ k j, pathIntegral (Ω j) (δ k) = R k j) (hR : R.det ≠ 0)
    {D : Fin n → CovectorField S.carrier} (hD : ∀ j, IsHolomorphicFormOn (D j) (range x)ᶜ)
    (hDγ : ∀ k j, pathIntegral (D j) (γ k) = 0)
    (hDδ : ∀ k j, pathIntegral (D j) (δ k) = R' k j)
    {ℓ σ σ' : ι → LaurentSeries ℂ} {f d : Fin n → ι → LaurentSeries ℂ}
    (hf : ∀ j i, IsFormExpansion (Ω j) (ξ i) (f j i))
    (hd : ∀ j i, IsFormExpansion (D j) (ξ i) (d j i) ∧
      ∀ k < 0, (d j i).coeff k = ((k + 1 : ℤ) : ℂ) * (f j i * ℓ i).coeff (k + 1))
    (hσ : ∀ i, IsProjectiveConnectionSeries S L (x i) (ξ i) (σ i))
    (hσ' : ∀ i, IsProjectiveConnectionSeries S L' (x i) (ξ i) (σ' i)) :
    (R⁻¹ * R').trace = (1 / 6 : ℂ) * ∑ i, ((σ' i - σ i) * ℓ i).coeff (-1) := by
  classical
  -- the normalised forms
  choose η c hc hsneg hsc using fun i => (hσ i).2
  choose η' c' hc' hsneg' hsc' using fun i => (hσ' i).2
  have hUx : ∀ i, IsOpen ({x i}ᶜ : Set S.carrier) := fun i => isOpen_compl_singleton
  have hQ : IsOpen (range x)ᶜ := (finite_range x).isClosed.isOpen_compl
  have hsub : ∀ i, (range x)ᶜ ⊆ ({x i}ᶜ : Set S.carrier) := fun i =>
    compl_subset_compl.2 (singleton_subset_iff.2 (mem_range_self i))
  have hmono : ∀ {θ : CovectorField S.carrier} {U V : Set S.carrier},
      IsHolomorphicFormOn θ U → V ⊆ U → IsHolomorphicFormOn θ V := fun {θ U V} h hVU e he => by
    obtain ⟨g, hg, hgη⟩ := h e he
    exact ⟨g, hg.mono (image_mono (inter_subset_inter_right _ hVU)),
      fun y hy => hgη y ⟨hy.1, hVU hy.2⟩⟩
  have h0t : ∀ i, (0 : ℂ) ∈ (ξ i).target := fun i => hξx i ▸ (ξ i).map_source (hx i)
  have hfneg : ∀ j i, ∀ k < 0, (f j i).coeff k = 0 := fun j i => by
    obtain ⟨e, he, he0⟩ := IsHolomorphicFormOn.exists_isFormExpansion (η := Ω j)
      (hΩ j) isOpen_univ (hξ i) (hx i) (mem_univ _) (hξx i)
    rw [(hf j i).unique hC (hξ i) (h0t i) he]
    exact he0
  -- the change of normalisation is by holomorphic forms
  have hchange : ∀ i m, ∃ α : Fin n → ℂ,
      (∀ k, pathIntegral (η i m) (δ k) = ∑ j, R k j * α j) ∧
        c' i m = c i m - ∑ j, α j • f j i := by
    intro i m
    set Δ : CovectorField S.carrier := η i m + (-1 : ℂ) • η' i m
    have hΔ : IsHolomorphicFormOn Δ ({x i}ᶜ : Set S.carrier) :=
      (hc i m).1.add ((hc' i m).1.const_smul (-1))
    have hΔexp : IsFormExpansion Δ (ξ i) (c i m + (-1 : ℂ) • c' i m) :=
      ((hc i m).isFormExpansion (hx i) (hξx i)).add
        (((hc' i m).isFormExpansion (hx i) (hξx i)).smul (-1))
    obtain ⟨A, hA, hnear⟩ := hΔexp.exists_analyticAt (hx i) (hξx i) fun k hk => by
      rw [HahnSeries.coeff_add, HahnSeries.coeff_smul, (hc i m).2.2.1 k hk, (hc' i m).2.2.1 k hk,
        smul_eq_mul, neg_one_mul, add_neg_cancel]
    obtain ⟨g, hg, hgΔ⟩ := exists_mem_holomorphicForms_eq_off hC {x i}
      (η := Δ) (by simpa using hΔ) fun y hy => by
        rw [Finset.mem_singleton] at hy
        subst hy
        exact ⟨ξ i, A, hξ i, hx i, hA, hnear⟩
    have hgγ : ∀ θ : ℝ → S.carrier, ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ θ → range θ ⊆ (range x)ᶜ →
        pathIntegral g θ = pathIntegral (η i m) θ - pathIntegral (η' i m) θ := by
      intro θ hθ hr
      have h2 : pathIntegral g θ = pathIntegral Δ θ := intervalIntegral.integral_congr fun t _ => by
        rw [hgΔ _ fun h => hr (mem_range_self t) ⟨i, (Finset.mem_singleton.1 h).symm⟩]
      rw [h2, pathIntegral_add ((hc i m).1.continuous_velocity hC hs (hUx i) hθ (hr.trans (hsub i)))
        (((hc' i m).1.const_smul (-1)).continuous_velocity hC hs (hUx i) hθ (hr.trans (hsub i)))]
      have h1 : pathIntegral ((-1 : ℂ) • η' i m) θ = -1 * pathIntegral (η' i m) θ :=
        intervalIntegral.integral_const_mul (-1 : ℂ) _
      rw [h1, neg_one_mul, sub_eq_add_neg]
    set α : Fin n → ℂ := fun j => pathIntegral g (γ j)
    have hgeq : g = ∑ j, α j • Ω j := by
      have hmem : (∑ j, α j • Ω j) ∈ holomorphicForms S.carrier :=
        Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hΩ j)
      set e : CovectorField S.carrier := g + (-1 : ℂ) • ∑ j, α j • Ω j
      have hemem : e ∈ holomorphicForms S.carrier :=
        Submodule.add_mem _ hg (Submodule.smul_mem _ _ hmem)
      have he : e = 0 := hzero e hemem (hasZeroPeriods_of_span hC hs hemem ha (fun k => (hγ k).1)
        (fun k => ?_) _)
      · refine funext fun y => ContinuousLinearMap.ext fun v => ?_
        have h := congrArg (fun u : CovectorField S.carrier => u y v) he
        change g y v + (-1 : ℂ) * (∑ j, α j • Ω j) y v = 0 at h
        linear_combination h
      · have hcont : ∀ {θ : CovectorField S.carrier}, θ ∈ holomorphicForms S.carrier →
            Continuous fun t => θ (γ k t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (γ k) t (1 : ℝ)) := fun h =>
          IsHolomorphicFormOn.continuous_velocity hC hs isOpen_univ h (hγ k).1.1 (subset_univ _)
        have h1 : pathIntegral ((-1 : ℂ) • ∑ j, α j • Ω j) (γ k) =
            -1 * pathIntegral (∑ j, α j • Ω j) (γ k) :=
          intervalIntegral.integral_const_mul (-1 : ℂ) _
        rw [pathIntegral_add (hcont hg) (hcont (Submodule.smul_mem _ _ hmem)), h1,
          pathIntegral_sum _ _ _ fun j _ => hcont (hΩ j)]
        simp [hΩγ, α]
    refine ⟨α, fun k => ?_, ?_⟩
    · have h := hgγ (δ k) (hδ k).1.1 (hδ k).2
      rw [(hc' i m).2.1 (b k) (hb k) (δ k) (hδ k).1 ((hδ k).2.trans (hsub i)), sub_zero, hgeq,
        pathIntegral_sum _ _ _ fun j _ => IsHolomorphicFormOn.continuous_velocity hC hs isOpen_univ
          (hΩ j) (hδ k).1.1 (subset_univ _)] at h
      rw [← h]
      exact Finset.sum_congr rfl fun j _ => by rw [hΩδ, mul_comm]
    · have hsum : IsFormExpansion (∑ j, α j • Ω j) (ξ i) (∑ j, α j • f j i) :=
        IsFormExpansion.sum fun j _ => (hf j i).smul (α j)
      have := hΔexp.unique hC (hξ i) (h0t i) (hsum.congr (by
        rw [symm_zero_eq (hx i) (hξx i)]
        filter_upwards [self_mem_nhdsWithin] with y (hy : y ≠ x i)
        rw [← hgeq, hgΔ y (by simpa using hy)]))
      ext q
      have h := congrArg (fun u : LaurentSeries ℂ => u.coeff q) this
      simp only [HahnSeries.coeff_add, HahnSeries.coeff_smul, smul_eq_mul] at h
      simp only [HahnSeries.coeff_sub]
      linear_combination -h
  choose α hα hαc using hchange
  -- a bound on the poles
  obtain ⟨M, hM⟩ : ∃ M : ℕ, ∀ i, ∀ k < -(M : ℤ), (ℓ i).coeff k = 0 :=
    ⟨Finset.univ.sup fun i => (-(ℓ i).order).toNat, fun i k hk => by
      refine HahnSeries.coeff_eq_zero_of_lt_order ?_
      have := Finset.le_sup (f := fun i => (-(ℓ i).order).toNat) (Finset.mem_univ i)
      have h2 : ((-(ℓ i).order).toNat : ℤ) ≤
          ((Finset.univ.sup fun i => (-(ℓ i).order).toNat : ℕ) : ℤ) := by exact_mod_cast this
      omega⟩
  set κ : Fin n → ι → ℕ → ℂ :=
    fun j i m => -((m : ℂ) + 1) * (f j i * ℓ i).coeff (-((m : ℤ) + 1))
  -- the varied forms are combinations of the normalised ones
  have hR' : ∀ k j, R' k j = ∑ i, ∑ m ∈ Finset.range M, κ j i m * ∑ l, R k l * α i m l := by
    intro k j
    set s : Finset (ι × ℕ) := Finset.univ ×ˢ Finset.range M
    set E : CovectorField S.carrier := D j + ∑ p ∈ s, (-κ j p.1 p.2) • η p.1 p.2
    have hηQ : ∀ p : ι × ℕ, IsHolomorphicFormOn (η p.1 p.2) (range x)ᶜ := fun p =>
      hmono (hc p.1 p.2).1 (hsub p.1)
    have hsumQ : IsHolomorphicFormOn (∑ p ∈ s, (-κ j p.1 p.2) • η p.1 p.2) (range x)ᶜ :=
      Finset.sum_induction _ (fun θ => IsHolomorphicFormOn θ (range x)ᶜ) (fun _ _ => .add)
        (isHolomorphicFormOn_zero _) fun p _ => (hηQ p).const_smul _
    have hEQ : IsHolomorphicFormOn E (range x)ᶜ := (hD j).add hsumQ
    obtain ⟨w, hw, hwE⟩ := exists_mem_holomorphicForms_eq_off hC (Finset.univ.image x) (η := E)
      (by simpa using hEQ) fun y hy => by
        obtain ⟨i₀, -, rfl⟩ := Finset.mem_image.1 hy
        have hloc : ∀ p : ι × ℕ, ∃ e, IsFormExpansion (η p.1 p.2) (ξ i₀) e ∧
            ∀ k < 0, e.coeff k = if p.1 = i₀ ∧ k = -((p.2 : ℤ) + 2) then 1 else 0 := by
          intro p
          by_cases hp : p.1 = i₀
          · refine ⟨c p.1 p.2, hp ▸ (hc p.1 p.2).isFormExpansion (hx p.1) (hξx p.1), fun k hk => ?_⟩
            rw [(hc p.1 p.2).2.2.1 k hk]
            simp [hp]
          · obtain ⟨e, he, he0⟩ := (hc p.1 p.2).1.exists_isFormExpansion (hUx p.1) (hξ i₀)
              (hx i₀) (fun h => hp (hinj h).symm) (hξx i₀)
            exact ⟨e, he, fun k hk => by rw [he0 k hk, if_neg fun h => hp h.1]⟩
        choose e he he' using hloc
        obtain ⟨hdexp, hdneg⟩ := hd j i₀
        obtain ⟨A, hA, hnear⟩ :=
          (hdexp.add (IsFormExpansion.sum (s := s) fun p _ => (he p).smul (-κ j p.1 p.2))
            ).exists_analyticAt (hx i₀) (hξx i₀) fun k hk => by
              have hterm : ∀ p : ι × ℕ, ((-κ j p.1 p.2) • e p).coeff k =
                  if p.1 = i₀ ∧ k = -((p.2 : ℤ) + 2) then -κ j p.1 p.2 else 0 := fun p => by
                rw [HahnSeries.coeff_smul, he' p k hk, smul_eq_mul]
                split_ifs <;> simp
              rw [HahnSeries.coeff_add, HahnSeries.coeff_sum, Finset.sum_congr rfl fun p _ => hterm p,
                hdneg k hk]
              by_cases hk1 : k = -1
              · rw [Finset.sum_eq_zero fun p _ => if_neg fun h => by omega, hk1]
                simp
              · obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = -((m : ℤ) + 2) := ⟨(-k - 2).toNat, by omega⟩
                have hcoef : ((-((m : ℤ) + 2) + 1 : ℤ) : ℂ) *
                    (f j i₀ * ℓ i₀).coeff (-((m : ℤ) + 2) + 1) = κ j i₀ m := by
                  rw [show -((m : ℤ) + 2) + 1 = -((m : ℤ) + 1) by ring]
                  simp [κ]
                rw [hcoef]
                by_cases hm : m < M
                · rw [Finset.sum_eq_single (i₀, m)
                    (fun p _ hp => if_neg fun h => hp (Prod.ext h.1 (by simp only; omega)))
                    (fun h => absurd (by simp [s, hm]) h), if_pos ⟨rfl, rfl⟩, add_neg_cancel]
                · rw [Finset.sum_eq_zero fun p hp => if_neg fun h => hm ?_, add_zero]
                  · show _ * _ = (0 : ℂ)
                    rw [coeff_mul_eq_sum_range (hfneg j i₀) (hM i₀) (N := 0) (by push_cast; omega),
                      Finset.sum_range_zero, mul_zero]
                  · simp only [s, Finset.mem_product, Finset.mem_range] at hp
                    omega
        exact ⟨ξ i₀, A, hξ i₀, hx i₀, hA, hnear⟩
    have hint : ∀ θ : ℝ → S.carrier, ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ θ → range θ ⊆ (range x)ᶜ →
        pathIntegral w θ = pathIntegral (D j) θ +
          ∑ p ∈ s, -κ j p.1 p.2 * pathIntegral (η p.1 p.2) θ := by
      intro θ hθ hr
      have h2 : pathIntegral w θ = pathIntegral E θ := intervalIntegral.integral_congr fun t _ => by
        rw [hwE _ fun h => hr (mem_range_self t) (by simpa using h)]
      rw [h2, pathIntegral_add ((hD j).continuous_velocity hC hs hQ hθ hr)
          (hsumQ.continuous_velocity hC hs hQ hθ hr),
        pathIntegral_sum _ _ _ fun p _ => (hηQ p).continuous_velocity hC hs hQ hθ hr]
    have hw0 : w = 0 := hzero w hw (hasZeroPeriods_of_span hC hs hw ha (fun k => (hγ k).1)
      (fun k => by
        rw [hint _ (hγ k).1.1 (hγ k).2, hDγ, zero_add]
        exact Finset.sum_eq_zero fun p _ => by
          rw [(hc p.1 p.2).2.1 (a k) (ha ▸ Submodule.subset_span (mem_range_self k)) (γ k) (hγ k).1
            ((hγ k).2.trans (hsub p.1)), mul_zero]) _)
    have h := hint (δ k) (hδ k).1.1 (hδ k).2
    rw [hw0, hDδ, Finset.sum_congr rfl fun p _ => by rw [hα p.1 p.2 k]] at h
    have h0 : pathIntegral (0 : CovectorField S.carrier) (δ k) = 0 := by simp [pathIntegral]
    rw [h0, Finset.sum_product] at h
    simp only [neg_mul, Finset.sum_neg_distrib] at h
    exact eq_of_sub_eq_zero (by rw [sub_eq_add_neg]; exact h.symm)
  -- the trace
  set A : Matrix (Fin n) (Fin n) ℂ :=
    Matrix.of fun l j => ∑ i, ∑ m ∈ Finset.range M, κ j i m * α i m l
  have hRA : R' = R * A := by
    ext k j
    rw [hR', Matrix.mul_apply]
    simp only [A, Matrix.of_apply, Finset.mul_sum]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    conv_rhs => rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun l _ => by ring
  rw [hRA, ← mul_assoc, Matrix.nonsing_inv_mul _ hR.isUnit, one_mul]
  rw [Finset.sum_congr rfl fun i _ => residue_change_mul (hsneg i) (hsneg' i) (hsc i) (hsc' i)
    (fun j => hfneg j i) (hαc i) (hM i), ← Finset.mul_sum, ← mul_assoc]
  simp only [Matrix.trace, Matrix.diag, A, Matrix.of_apply, κ]
  rw [Finset.mul_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun m _ => by ring

end FarTopology.ConformalBlocks

end
