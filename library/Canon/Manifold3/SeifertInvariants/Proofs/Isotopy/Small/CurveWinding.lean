/-
An exceptional fibre on a level winds once in the side below it.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.AnnulusSweep.Cabling
import Canon.Lemmas.Manifold3.SeifertIsotopy.AnnulusSweep.LevelFlow
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.Small.CurvePeripheral

/-!
# Winding one

A core of multiplicity at least two lies on a level whose band has a flow, and is a power of an
element below the level. Pushed down it is a loop of a small torus about it that runs once along
it. Its root off the core is peripheral, as the loop is not central there, so the exponent is one.

## Main results

* `Manifold3.SeifertIsotopy.exists_shifted_core`: the pushed core.
* `Manifold3.SeifertIsotopy.isPrimitivePowerIn_one`: the exponent is one.
-/

open Set Function Topology Metric FundamentalGroup
open scoped unitInterval

noncomputable section

namespace Manifold3.SeifertIsotopy

variable {M : Type} [TopologicalSpace M] {h : M → ℝ} {Θ : ℝ → M → M} {t δ : ℝ}
  {e : ℂ × Circle → M} {K : Set M} {a : ℝ}

/-- **The core pushed down** is a loop of the solid torus without its core that runs once along
it. -/
theorem exists_shifted_core (hΘ : Thin.IsBandFlow h Θ t δ) (ha : a ∈ Ioo (t - δ) (t + δ))
    (he : IsOpenEmbedding e) (hK : K = e '' {x | x.1 = 0}) (hKa : ∀ x ∈ K, h x = a) :
    ∃ ε > 0, a + ε ≤ t + δ ∧ ∃ ℓ : C(Circle, puncturedTorus),
      (∀ θ, e (ℓ θ).1 = Θ (-ε) (e (0, θ))) ∧
        (longitudeCoord.comp ℓ).Homotopic (ContinuousMap.id Circle) := by
  let F : ℝ × Circle → M := fun p => Θ (-p.1) (e (0, p.2))
  have hF : Continuous F := hΘ.continuous.comp
    ((continuous_fst.neg).prodMk (he.continuous.comp (by fun_prop)))
  obtain ⟨U, V, hU, -, h0U, hUV, hsub⟩ := generalized_tube_lemma (isCompact_singleton (x := (0 : ℝ)))
    (isCompact_univ (X := Circle)) (he.isOpen_range.preimage hF) (by
      rintro ⟨r, θ⟩ ⟨hr, -⟩
      obtain rfl : r = 0 := hr
      exact ⟨(0, θ), by simp [F, hΘ.map_zero]⟩)
  obtain ⟨η, hη, hball⟩ := Metric.isOpen_iff.1 hU 0 (h0U rfl)
  set ε := min (η / 2) (t + δ - a)
  have hε : 0 < ε := lt_min (half_pos hη) (by linarith [ha.2])
  have hεη : ε < η := (min_le_left _ _).trans_lt (half_lt_self hη)
  have hmem : ∀ (s : I) θ, F ((s : ℝ) * ε, θ) ∈ range e := fun s θ => by
    refine hsub (show ((s : ℝ) * ε, θ) ∈ U ×ˢ V from ⟨hball ?_, hUV (mem_univ θ)⟩)
    rw [mem_ball, dist_zero_right, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg s.2.1 hε.le)]
    exact (mul_le_of_le_one_left hε.le s.2.2).trans_lt hεη
  let E := he.isEmbedding.toHomeomorph
  let G : C(I × Circle, ℂ × Circle) := ⟨fun x => E.symm ⟨F ((x.1 : ℝ) * ε, x.2), hmem x.1 x.2⟩,
    E.symm.continuous.comp ((hF.comp (by fun_prop)).subtype_mk _)⟩
  have hG : ∀ x, e (G x) = F ((x.1 : ℝ) * ε, x.2) := fun x =>
    congrArg Subtype.val (E.apply_symm_apply ⟨F ((x.1 : ℝ) * ε, x.2), hmem x.1 x.2⟩)
  have hG1 : ∀ θ, e (G (1, θ)) = Θ (-ε) (e (0, θ)) := fun θ => by simp [hG, F]
  have hcore : ∀ θ : Circle, h (e (0, θ)) = a := fun θ => hKa _ (hK ▸ ⟨(0, θ), rfl, rfl⟩)
  have hne : ∀ θ, (G (1, θ)).1 ≠ 0 := fun θ h0 => by
    refine hΘ.height_push_ne hε (Ioo_subset_Icc_self ha)
      ⟨by linarith [ha.1], by linarith [min_le_right (η / 2) (t + δ - a)]⟩ (hcore θ).le ?_
    rw [← hG1]
    exact hKa _ (hK ▸ ⟨_, h0, rfl⟩)
  refine ⟨ε, hε, by linarith [min_le_right (η / 2) (t + δ - a)],
    ⟨fun θ => ⟨G (1, θ), hne θ⟩, (G.continuous.comp (by fun_prop)).subtype_mk _⟩, hG1,
    ContinuousMap.Homotopic.symm ⟨{
      toFun := fun x => (G x).2
      continuous_toFun := continuous_snd.comp G.continuous
      map_zero_left := fun θ => ?_
      map_one_left := fun θ => rfl }⟩⟩
  have : G (0, θ) = (0, θ) := he.injective (by simp [hG, F, hΘ.map_zero])
  show (G (0, θ)).2 = θ
  rw [this]

/-- The only number of times a loop that runs once along the core is a power there is one. -/
theorem eq_one_of_longitude_eq_pow {ℓ : C(Circle, puncturedTorus)}
    (hℓ : (longitudeCoord.comp ℓ).Homotopic (ContinuousMap.id Circle)) {n : ℕ}
    {w : FundamentalGroup Circle (longitudeCoord (ℓ 1))}
    (hw : FundamentalGroup.map longitudeCoord (ℓ 1) (circleClass ℓ) = w ^ n) : n = 1 := by
  obtain ⟨H⟩ := hℓ
  have h1 := map_eq_mulEquivOfPath_evalAt H 1 (circleClass (ContinuousMap.id Circle))
  have h1 := (map_id_apply _ _).symm.trans h1
  have h1 := h1.trans (congrArg (fundamentalGroupMulEquivOfPath (H.evalAt 1))
    ((map_comp_apply longitudeCoord ℓ 1 (circleClass (ContinuousMap.id Circle))).trans hw))
  rw [map_pow] at h1
  have h2 := congrArg (Circle.fundamentalGroupEquiv 1) h1
  rw [show Circle.fundamentalGroupEquiv 1 (circleClass (ContinuousMap.id Circle)) =
    Multiplicative.ofAdd 1 from Circle.fundamentalGroupEquiv_circleClass_id] at h2
  have h3 := congrArg Multiplicative.toAdd (h2.trans (map_pow _ _ n))
  simp only [toAdd_ofAdd, toAdd_pow, nsmul_eq_mul] at h3
  have h4 := Int.eq_one_or_neg_one_of_mul_eq_one h3.symm
  omega

/-- The exponent `-1` is as good as `1`. -/
theorem isPrimitivePowerIn_one_of_natAbs {T : Set M} {γ : Circle → M} {k : ℤ}
    (hk : k.natAbs = 1) (hγ : IsPrimitivePowerIn T γ k) : IsPrimitivePowerIn T γ 1 := by
  rcases Int.natAbs_eq k with h1 | h1 <;> rw [hk] at h1 <;> subst h1
  · exact hγ
  obtain ⟨σ', hσ, E, hE⟩ := hγ
  let f : FreeGroup (Fin 2) →* FreeGroup (Fin 2) := FreeGroup.lift ![(.of 0)⁻¹, .of 1]
  have hf : f.comp f = MonoidHom.id _ := FreeGroup.ext_hom _ _ fun i => by
    fin_cases i <;> simp [f]
  refine ⟨σ', hσ, E.trans (f.toMulEquiv f hf hf), ?_⟩
  show f (E (circleClass σ')) = _
  rw [hE]
  simp [f]

/-- **The exponent below is one.** A core whose peripheral group is injective, has the roots of
what is not central, and only multiples of `n ≥ 2` central is, on a level, no power below of
exponent other than one. -/
theorem isPrimitivePowerIn_one (hΘ : Thin.IsBandFlow h Θ t δ) (ha : a ∈ Ioo (t - δ) (t + δ))
    (he : IsOpenEmbedding e) (hK : K = e '' {x | x.1 = 0}) (hKa : ∀ x ∈ K, h x = a) {n : ℕ}
    (hn : 2 ≤ n) (hper : ∀ x, IsPeripheral (FundamentalGroup.map (offCore he hK) x)
      (FundamentalGroup.map longitudeCoord x) n)
    {k : ℤ} (hc : IsPrimitivePowerIn {x | h x ≤ a} (fun θ => e (0, θ)) k) :
    IsPrimitivePowerIn {x | h x ≤ a} (fun θ => e (0, θ)) 1 := by
  refine isPrimitivePowerIn_one_of_natAbs ?_ hc
  obtain ⟨ε, hε, haε, ℓ, hℓ, hlong⟩ := exists_shifted_core hΘ ha he hK hKa
  obtain ⟨ρ, u, hρ, hhom⟩ := hc.exists_homotopic_pow
  let P : C({x | h x ≤ a}, ↥Kᶜ) :=
    ⟨fun x => ⟨Θ (-ε) x, fun hx => hΘ.height_push_ne hε (Ioo_subset_Icc_self ha)
      ⟨by linarith [ha.1], haε⟩ x.2 (hKa _ hx)⟩,
      (hΘ.continuous.comp (continuous_const.prodMk continuous_subtype_val)).subtype_mk _⟩
  have hPρ : P.comp ρ = (offCore he hK).comp ℓ := ContinuousMap.ext fun θ => Subtype.ext <| by
    show Θ (-ε) (ρ θ : M) = e (ℓ θ).1
    rw [hρ, hℓ]
  obtain ⟨q, hq⟩ := (representsLoop_comp_pow (representsLoop_circleClass (P.comp u))
    k.natAbs).of_homotopic (γ' := (offCore he hK).comp ℓ) (by
      rw [← hPρ]
      exact ((ContinuousMap.Homotopic.refl P).comp hhom).symm)
  rw [map_pow] at hq
  have hj : FundamentalGroup.map (offCore he hK) (ℓ 1) (circleClass ℓ) =
      fundamentalGroupMulEquivOfPath q (circleClass (P.comp u)) ^ k.natAbs := hq.symm
  obtain ⟨hinj, hroot, hcentral⟩ := hper (ℓ 1)
  rcases Nat.eq_zero_or_pos k.natAbs with h0 | h0
  · rw [h0, pow_zero] at hj
    have hz : circleClass ℓ = 1 := hinj (hj.trans (map_one _).symm)
    exact absurd (eq_one_of_longitude_eq_pow hlong
      (w := (1 : FundamentalGroup Circle (longitudeCoord (ℓ 1)))) (n := 0)
      (by rw [hz, pow_zero]; exact map_one _)) zero_ne_one
  have hnc : FundamentalGroup.map (offCore he hK) (ℓ 1) (circleClass ℓ) ∉ Subgroup.center _ :=
    fun hc' => by
      obtain ⟨w, hw⟩ := hcentral _ hc'
      have := eq_one_of_longitude_eq_pow hlong hw
      omega
  obtain ⟨z, hz⟩ := hroot (fundamentalGroupMulEquivOfPath q (circleClass (P.comp u))) k.natAbs
    (by omega) ⟨circleClass ℓ, by rw [zpow_natCast]; exact hj⟩
    (by rw [zpow_natCast, ← hj]; exact hnc)
  rw [← hz, ← map_pow] at hj
  refine eq_one_of_longitude_eq_pow hlong (w := FundamentalGroup.map longitudeCoord (ℓ 1) z) ?_
  rw [hinj hj, map_pow]

end Manifold3.SeifertIsotopy

end
