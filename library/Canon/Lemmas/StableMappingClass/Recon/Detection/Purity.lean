/-
Purity of a linear stratum in a chart.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Orbifold.BallSimplex
import Canon.Lemmas.StableMappingClass.Moduli.Orbifold.Divisor.Chart
import Canon.Lemmas.StableMappingClass.Recon.Detection.PointGerm

/-!
# Purity of a linear stratum

Let a closed set be, in a chart at `x`, the common zero set of `e` independent functionals.  Near
`x` a cocycle vanishing off the set is null outside the degree `2 e`, and in degree `2 e` as soon
as it vanishes on one chain.  So the germs at `x` are pure for every such cocycle which no
neighbourhood of `x` annihilates; and a cocycle annihilated by a neighbourhood of one point of the
set near `x` is annihilated near `x`.

Route: a convex set round a point of the stratum retracts onto a small normal disc by the straight
homotopy, and the pair of a Euclidean space and the complement of `0` has one generator.

## Main results

* `StableMappingClass.Recon.exists_retraction`: the retraction.
* `StableMappingClass.Recon.exists_nhd_chain_killsRelCycles`: the germs.
* `StableMappingClass.Recon.isPureAt_ofSupport_of_linear`: purity.
-/

open AlgebraicTopology CategoryTheory Simplicial Opposite Set Topology
open StableMappingClass.Moduli

universe u

noncomputable section

namespace StableMappingClass.Recon

section Pair

variable {n k : ℕ}

/-- Off the degree of the dimension the relative cocycles at `0` are null. -/
theorem killsRelCycles_compl_zero_of_ne {T : singularCochain (EuclideanSpace ℝ (Fin n)) ℂ k}
    (hT : IsRelCocycleOn {0} univ T) (hk : k ≠ n) : KillsRelCycles {0} univ T := by
  intro z _ hz
  rw [← compl_eq_univ_sdiff] at hz
  have h := homologousRel_compl_zero_of_isOpenEmbedding (f := id) isOpen_univ
    isOpen_univ.isOpenEmbedding_subtypeVal isCompact_singleton (subset_univ {0})
    (by rw [image_id]; exact convex_singleton _) hk z hz
  rw [h.linearCombination_eq (hT.1.mono (compl_eq_univ_sdiff _).le)
    (isVanishingOn_univ_iff.1 hT.2), map_zero]

/-- In the degree of the dimension they are null once they vanish on one chain. -/
theorem exists_chain_killsRelCycles_compl_zero (n : ℕ) :
    ∃ z₀ : singularChain (EuclideanSpace ℝ (Fin n)) n,
      ∀ T : singularCochain (EuclideanSpace ℝ (Fin n)) ℂ n, IsRelCocycleOn {0} univ T →
        Finsupp.linearCombination ℤ T z₀ = 0 → KillsRelCycles {0} univ T := by
  rcases eq_or_ne n 0 with rfl | hn
  · refine ⟨Finsupp.single (SingularSimplex.vertexAt 0) 1, fun T _ h0 z _ _ => ?_⟩
    rw [Finsupp.linearCombination_single, one_smul] at h0
    have hT : T = 0 := funext fun σ => by
      obtain ⟨y, rfl⟩ := SingularSimplex.exists_vertexAt σ
      rw [Subsingleton.elim y 0]
      exact h0
    simp [hT]
  obtain ⟨a, b, N, ha, hb, hdet, -, hN, hN', -⟩ :=
    exists_affine_simplex_mem_nhds (p := (0 : EuclideanSpace ℝ (Fin n))) Filter.univ_mem
  obtain ⟨t₀, ht₀, h₀⟩ := hN' _ hN
  let e := OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin n))
  refine ⟨Finsupp.single (affineSimplexOn e.continuousOn_symm a ha) 1, fun T hT h0 z _ hz => ?_⟩
  rw [← compl_eq_univ_sdiff] at hz
  have hor : IsOrientationCycleAt id
      (Finsupp.single (affineSimplexOn e.continuousOn_symm a ha) (1 : ℤ)) 0 :=
    ⟨e, a, ha, t₀, b, mem_univ _, fun _ _ => rfl, ht₀, h₀, hb, hdet, HomologousRel.refl _ _⟩
  obtain ⟨m, hm⟩ := hor.exists_homologousRel_zsmul hn z hz
  rw [hm.linearCombination_eq (hT.1.mono (compl_eq_univ_sdiff _).le)
    (isVanishingOn_univ_iff.1 hT.2), map_zsmul, h0, smul_zero]

end Pair

section Retraction

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- A convex open set retracts, rel the complement of a kernel, onto a normal disc at a point of
the kernel, inside any given neighbourhood of the point. -/
theorem exists_retraction (L : E →L[ℝ] F) (s : F →L[ℝ] E) (hs : ∀ y, L (s y) = y) {C B : Set E}
    (hCc : Convex ℝ C) (hB : IsOpen B) (hBC : B ⊆ C) {w : E} (hwB : w ∈ B) (hLw : L w = 0) :
    ∃ g : C(F, E), (∀ y, g y ∈ B) ∧ (∀ y, L (g y) = 0 ↔ y = 0) ∧
      ∀ {k : ℕ} {T : singularCochain E ℂ k}, IsRelCocycleOn {v | L v = 0} C T →
        ∀ z ∈ singularChainsIn E C k, singularChainBoundary E k z ∈
          singularChainsIn E (C \ {v | L v = 0}) (k - 1) →
        Finsupp.linearCombination ℤ T z =
          Finsupp.linearCombination ℤ T
            (singularChainPush k g (singularChainPush k (L : C(E, F)) z)) := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hB w hwB
  set ρ : ℝ := r / (‖s‖ + 1) with hρ
  have hρ0 : 0 < ρ := by positivity
  let g : C(F, E) := ⟨fun y => w + (ρ / (1 + ‖y‖)) • s y,
    continuous_const.add ((continuous_const.div (continuous_const.add continuous_norm)
      fun (y : F) => (add_pos_of_pos_of_nonneg one_pos (norm_nonneg y)).ne').smul s.continuous)⟩
  have hgB : ∀ y, g y ∈ B := fun y => hball (by
    rw [mem_ball_iff_norm, show g y - w = (ρ / (1 + ‖y‖)) • s y from add_sub_cancel_left _ _]
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hρ0.le (by positivity)), div_mul_eq_mul_div,
      div_lt_iff₀ (by positivity)]
    have h1 := s.le_opNorm y
    have h2 : ρ * (‖s‖ + 1) = r := by rw [hρ]; field_simp
    nlinarith [norm_nonneg y, mul_le_mul_of_nonneg_left h1 hρ0.le, norm_nonneg s])
  have hgL : ∀ y, L (g y) = (ρ / (1 + ‖y‖)) • y := fun y => by simp [g, hs, hLw]
  refine ⟨g, hgB, fun y => ?_, @fun k T hT z hz hdz => ?_⟩
  · rw [hgL, smul_eq_zero]
    simp [(by positivity : ρ / (1 + ‖y‖) ≠ 0)]
  obtain ⟨d, rfl⟩ := exists_eq_push_subset hz
  let H : C(unitInterval × C, E) := ⟨fun p =>
    (1 - (p.1 : ℝ)) • (p.2 : E) + (p.1 : ℝ) • g (L p.2), by fun_prop⟩
  have h := hT.value_eq_of_homotopy H (A := (Subtype.val : C → E) ⁻¹' ({v | L v = 0} : Set E)ᶜ)
    (fun p => hCc p.2.2 (hBC (hgB _)) (sub_nonneg.2 p.1.2.2) p.1.2.1 (sub_add_cancel _ _))
    (fun x hx t hxt => hx ?_)
    (singularChainsIn_mono (preimage_mono fun v hv => hv.2) _ (boundary_mem_of_push hdz))
  · have e0 : homotopySlice H 0 = subsetInclusion C :=
      ContinuousMap.ext fun x => by simp [homotopySlice, H, subsetInclusion]
    have e1 : homotopySlice H 1 = (g.comp (L : C(E, F))).comp (subsetInclusion C) :=
      ContinuousMap.ext fun x => by simp [homotopySlice, H, subsetInclusion]
    rw [e0, e1, singularChainPush_comp, singularChainPush_comp] at h
    exact h.symm
  · have h0 : ((1 - (t : ℝ)) + (t : ℝ) * (ρ / (1 + ‖L x‖))) • L x = 0 := by
      rw [← show L (H (t, x)) = 0 from hxt, add_smul, mul_smul]
      simp [H, hgL]
    refine (smul_eq_zero.1 h0).resolve_left (ne_of_gt ?_)
    rcases eq_or_lt_of_le (unitInterval.nonneg t) with ht | ht
    · rw [← ht]; norm_num
    · exact add_pos_of_nonneg_of_pos (sub_nonneg.2 t.2.2) (mul_pos ht (by positivity))

end Retraction

variable {X : Type u} [TopologicalSpace X] {d e : ℕ} [Small.{0} X]

/-- Near the centre of a chart a cocycle vanishing off a linear stratum is null outside degree
`2 e`, and in degree `2 e` once it vanishes on one chain or is annihilated near one point of the
stratum. -/
theorem exists_nhd_chain_killsRelCycles (c : OrbifoldChart d X)
    (ℓ : (Fin d → ℂ) →L[ℂ] (Fin e → ℂ)) (hℓ : Function.Surjective ℓ) {S : Set X}
    (hS : IsClosed S) (hS' : ∀ v ∈ c.source, c.toFun v ∈ S ↔ ℓ v = 0) {N : Set X} (hN : IsOpen N)
    (hxN : c.toFun 0 ∈ N) :
    ∃ (N' : Set X) (z₀ : singularChain X (2 * e)), IsOpen N' ∧ c.toFun 0 ∈ N' ∧ N' ⊆ N ∧
      (∀ (k : ℕ) (T : singularCochain X ℂ k), k ≠ 2 * e → IsRelCocycleOn S N' T →
        KillsRelCycles S N' T) ∧
      (∀ T : singularCochain X ℂ (2 * e), IsRelCocycleOn S N' T →
        Finsupp.linearCombination ℤ T z₀ = 0 → KillsRelCycles S N' T) ∧
      ∀ T : singularCochain X ℂ (2 * e), IsRelCocycleOn S N' T → ∀ O : Set X, IsOpen O →
        ∀ y ∈ O ∩ N' ∩ S, KillsRelCycles S O T → KillsRelCycles S N' T := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (c.isOpen_over hN) 0 ⟨c.zero_mem, hxN⟩
  let C : Set (Fin d → ℂ) := ⋂ γ : c.G, c.act γ ⁻¹' Metric.ball 0 ε
  have hC : IsOpen C := isOpen_iInter_of_finite fun γ =>
    Metric.isOpen_ball.preimage (c.act γ).continuous
  have hC0 : (0 : Fin d → ℂ) ∈ C := mem_iInter.2 fun γ => by simp [hε]
  have hCc : Convex ℝ C := convex_iInter fun γ =>
    (convex_ball 0 ε).linear_preimage ((c.act γ).toLinearEquiv.toLinearMap.restrictScalars ℝ)
  have hCs : C ⊆ c.source ∩ c.toFun ⁻¹' N := fun v hv => hball (by
    have h := mem_iInter.1 hv 1
    rwa [mem_preimage, map_one] at h)
  let N' : Set X := c.toFun '' C
  have hN' : IsOpen N' := c.isOpen_image _ (hCs.trans inter_subset_left) hC
  have hpre : c.source ∩ c.toFun ⁻¹' N' = C := by
    refine subset_antisymm ?_ fun v hv => ⟨(hCs hv).1, mem_image_of_mem _ hv⟩
    rintro v ⟨hv, w, hw, hwv⟩
    obtain ⟨γ, rfl⟩ := (c.eq_iff w (hCs hw).1 v hv).1 hwv
    exact mem_iInter.2 fun γ' => by
      have h := mem_iInter.1 hw (γ' * γ)
      rwa [mem_preimage, map_mul] at h
  -- the normal space
  let L : (Fin d → ℂ) →L[ℝ] EuclideanSpace ℝ (Fin (2 * e)) :=
    (realCoord e).toContinuousLinearMap.comp (ℓ.restrictScalars ℝ)
  obtain ⟨s, hs⟩ := L.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.2 ((realCoord e).surjective.comp hℓ))
  have hs' : ∀ y, L (s y) = y := fun y => congrArg (fun f => f y) hs
  obtain ⟨g, hgC, hg0, hg⟩ :=
    exists_retraction L s hs' hCc hC Subset.rfl hC0 (map_zero L)
  have hL0 : ({v | L v = 0} : Set (Fin d → ℂ)) = {v | ℓ v = 0} := ext fun v => by
    change realCoord e (ℓ v) = 0 ↔ ℓ v = 0
    exact map_eq_zero_iff _ (realCoord e).injective
  have hS'' : ∀ v ∈ c.source, c.toFun v ∈ S ↔ v ∈ {v | L v = 0} := fun v hv => by
    rw [hL0]
    exact hS' v hv
  have hNc : N' ⊆ c.target := image_mono (hCs.trans inter_subset_left)
  have key : ∀ {k : ℕ} {T : singularCochain X ℂ k}, IsRelCocycleOn S N' T →
      (IsRelCocycleOn {0} univ (singularCochainMap ℂ ℂ k g (c.pullCochain T)) →
        KillsRelCycles {0} univ (singularCochainMap ℂ ℂ k g (c.pullCochain T))) →
      KillsRelCycles S N' T := by
    intro k T hT hkill
    have hT' := c.isRelCocycleOn_pullCochain hS'' hT
    refine c.killsRelCycles_of_pullCochain hS hS'' hN' hNc hT ?_
    rw [hpre] at hT' ⊢
    have hk := hkill ⟨(IsVanishingOn.singularCochainMap ℂ g hT'.1).mono fun y hy =>
        ⟨hgC y, fun h => hy.2 ((hg0 y).1 h)⟩, by
      rw [← singularCochainMap_singularCoboundary]
      exact (IsVanishingOn.singularCochainMap ℂ g hT'.2).mono fun y _ => hgC y⟩
    intro z hz hdz
    rw [hg hT' z hz hdz, ← linearCombination_singularCochainMap_eq (R := ℂ)]
    refine hk _ ((mem_singularChainsIn_iff _).2 fun _ _ _ => mem_univ _) ?_
    rw [singularChainBoundary_singularChainPush]
    exact singularChainPush_mem_singularChainsIn _ _
      (T := univ \ ({0} : Set (EuclideanSpace ℝ (Fin (2 * e)))))
      (fun v hv => ⟨mem_univ _, fun h : L v = 0 => hv.2 h⟩) hdz
  obtain ⟨z₁, hz₁⟩ := exists_chain_killsRelCycles_compl_zero (2 * e)
  let g' : C(EuclideanSpace ℝ (Fin (2 * e)), c.source) :=
    ⟨fun y => ⟨g y, (hCs (hgC y)).1⟩, g.continuous.subtype_mk _⟩
  refine ⟨N', singularChainTransport c.map (2 * e) (singularChainPush (2 * e) g' z₁), hN',
    mem_image_of_mem _ hC0, image_subset_iff.2 fun v hv => (hCs hv).2,
    fun k T hk hT => key hT fun h => killsRelCycles_compl_zero_of_ne h hk,
    fun T hT h0 => key hT fun h => hz₁ _ h ?_, fun T hT O hO y hy hkill => ?_⟩
  · rw [linearCombination_singularCochainMap_eq,
      show g = (subsetInclusion c.source).comp g' from rfl, singularChainPush_comp]
    exact (value_pullOn c.map T _).trans h0
  obtain ⟨⟨hyO, v, hvC, rfl⟩, hyS⟩ := hy
  have hsub : c.source ∩ c.toFun ⁻¹' O ∩ C ⊆ C := inter_subset_right
  obtain ⟨g₁, hg₁B, hg₁0, hg₁⟩ := exists_retraction L s hs' hCc ((c.isOpen_over hO).inter hC)
    hsub (w := v) ⟨⟨(hCs hvC).1, hyO⟩, hvC⟩ ((hS'' v (hCs hvC).1).1 hyS)
  have hT' := c.isRelCocycleOn_pullCochain hS'' hT
  refine c.killsRelCycles_of_pullCochain hS hS'' hN' hNc hT ?_
  rw [hpre] at hT' ⊢
  intro z hz hdz
  rw [hg₁ hT' z hz hdz]
  refine (KillsRelCycles.mono (c.killsRelCycles_pullCochain hS'' hkill)
    (inter_subset_left (t := C))) _ (singularChainPush_mem_singularChainsIn _ _ (S := univ)
      (fun y _ => hg₁B y) ((mem_singularChainsIn_iff _).2 fun _ _ _ => mem_univ _)) ?_
  rw [singularChainBoundary_singularChainPush, singularChainBoundary_singularChainPush]
  have hd : singularChainPush (2 * e - 1) (L : C(Fin d → ℂ, EuclideanSpace ℝ (Fin (2 * e))))
      (singularChainBoundary (Fin d → ℂ) (2 * e) z) ∈
        singularChainsIn (EuclideanSpace ℝ (Fin (2 * e))) ({0}ᶜ) (2 * e - 1) :=
    singularChainPush_mem_singularChainsIn _ (L : C(Fin d → ℂ, EuclideanSpace ℝ (Fin (2 * e))))
      (S := C \ {v | L v = 0}) (T := ({0} : Set (EuclideanSpace ℝ (Fin (2 * e))))ᶜ)
      (fun u hu (h : L u = 0) => hu.2 h) hdz
  exact singularChainPush_mem_singularChainsIn _ g₁
    (T := (c.source ∩ c.toFun ⁻¹' O ∩ C) \ {v | L v = 0})
    (S := ({0} : Set (EuclideanSpace ℝ (Fin (2 * e))))ᶜ)
    (fun y hy => ⟨hg₁B y, fun h => hy ((hg₁0 y).1 h)⟩) hd

/-- **Purity.**  A cocycle of degree `2 e` vanishing off a linear stratum is pure at the centre
of the chart when no neighbourhood of the centre annihilates it. -/
theorem isPureAt_ofSupport_of_linear (c : OrbifoldChart d X)
    (ℓ : (Fin d → ℂ) →L[ℂ] (Fin e → ℂ)) (hℓ : Function.Surjective ℓ) {S : Set X}
    (hS : IsClosed S) (hS' : ∀ v ∈ c.source, c.toFun v ∈ S ↔ ℓ v = 0) {V : Set X}
    (hV : IsOpen V) (hxV : c.toFun 0 ∈ V) {τ : singularCochain X ℂ (2 * e)}
    (hτ : IsRelCocycleOn S V τ)
    (hnot : ∀ N, IsOpen N → c.toFun 0 ∈ N → ¬ KillsRelCycles S N τ) :
    (GermTarget.ofSupport S hS).IsPureAt τ (c.toFun 0) := by
  refine ⟨fun N hN hxN k hk w hw => ?_, fun N hN hxN w hw => ?_,
    fun N hN hxN h => hnot N hN hxN h⟩
  · obtain ⟨N', z₀, hN', hx', hN'N, hne, -, -⟩ :=
      exists_nhd_chain_killsRelCycles c ℓ hℓ hS hS' hN hxN
    exact ⟨N', hN', hx', hN'N, hne k w hk (hw.2.mono hN'N)⟩
  · obtain ⟨N', z₀, hN', hx', hN'N, -, hz₀, -⟩ :=
      exists_nhd_chain_killsRelCycles c ℓ hℓ hS hS' (hN.inter hV) ⟨hxN, hxV⟩
    have hτ' : IsRelCocycleOn S N' τ := hτ.mono fun x hx => (hN'N hx).2
    have hw' : IsRelCocycleOn S N' w := hw.2.mono fun x hx => (hN'N hx).1
    have hne : Finsupp.linearCombination ℤ τ z₀ ≠ 0 := fun h =>
      hnot N' hN' hx' (hz₀ τ hτ' h)
    refine ⟨N', Finsupp.linearCombination ℤ w z₀ / Finsupp.linearCombination ℤ τ z₀, hN', hx',
      fun x hx => (hN'N hx).1, hz₀ _ ⟨hw'.1.sub (hτ'.1.smul _), ?_⟩ ?_⟩
    · rw [map_sub, map_smul]
      exact hw'.2.sub (hτ'.2.smul _)
    · rw [linearCombination_sub_cochain, linearCombination_smul_cochain, smul_eq_mul,
        div_mul_cancel₀ _ hne, sub_self]

end StableMappingClass.Recon
