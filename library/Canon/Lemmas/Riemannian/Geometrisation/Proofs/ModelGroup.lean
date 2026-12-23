/-
The fundamental group of a non-compact non-negatively curved model without torsion.
-/
import Canon.Lemmas.Riemannian.Geometrisation.AtoroidalGroup
import Canon.Lemmas.Riemannian.Geometrisation.Collapse.NonnegFundamentalGroup
import Canon.Lemmas.Riemannian.Geometrisation.LocalModels.CyclicSplitting
import Canon.Lemmas.Riemannian.Geometrisation.Proofs.PlaneFactor
import Canon.Lemmas.Riemannian.Geometrisation.Proofs.TorsionFree
import Canon.Other.Proofs.Lemmas.Topology.CoveringHomotopy

/-!
# The group of a model

A complete non-compact non-negatively curved three-manifold with infinite fundamental group has
a line times a plane as universal cover, so its group has no torsion
(`Geometrisation.eq_one_of_isOfFinOrder_model`), and it is cyclic unless a free abelian group of
rank two injects into it (`Geometrisation.isCyclic_fundamentalGroup_model`).

## Main results

* `Geometrisation.not_isCompact_zero_of_translated`: the complementary factor is not compact.
* `Geometrisation.eq_one_of_isOfFinOrder_model`, `Geometrisation.isCyclic_fundamentalGroup_model`.
-/

noncomputable section

open Set Function Topology Bundle
open scoped Manifold ContDiff Topology

namespace Geometrisation

open Riemannian
open Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)

/-- If a translation of a split real factor lies over a non-compact space, the complementary
factor is not compact. -/
theorem not_isCompact_zero_of_translated {Y H Γ : Type*} [MetricSpace Y] [TopologicalSpace H]
    [NoncompactSpace H] [Group Γ] [MulAction Γ Y] {q : Y → H} (hqc : Continuous q)
    (hqs : Surjective q) (hqk : ∀ (k : Γ) y, q (k • y) = q y) {b : Y → ℝ} {P : Y → Y} {o : Y}
    (hbP : ∀ y, b (P y) = 0) (hP : ∀ y, b y = 0 → P y = y)
    (hsq : ∀ x y, dist x y ^ 2 = (b x - b y) ^ 2 + dist (P x) (P y) ^ 2)
    (hsurj : ∀ y s, ∃ z, b z = s ∧ P z = P y) (heq : ∀ (k : Γ) y, b (k • y) = b y + b (k • o))
    {k : Γ} (hk : b (k • o) ≠ 0) : ¬ IsCompact {y | b y = 0} := fun hN => by
  obtain ⟨Θ, hΘ⟩ := _root_.LocalModels.exists_homeomorph_real_prod hbP hP hsq hsurj
  have : CompactSpace {y | b y = 0} := isCompact_iff_compactSpace.1 hN
  set a := b (k • o)
  let χ : Γ →* Multiplicative ℝ :=
    MonoidHom.mk' (fun k => Multiplicative.ofAdd (b (k • o))) fun k₁ k₂ => by
      rw [mul_smul, heq, add_comm, ofAdd_add]
  have hpow : ∀ n : ℤ, b ((k ^ n) • o) = n * a := fun n => by
    have := congrArg Multiplicative.toAdd (map_zpow χ k n)
    rw [toAdd_zpow, zsmul_eq_mul] at this
    exact this
  have himg : q '' (Θ.symm '' (Icc (-|a|) |a| ×ˢ univ)) = univ := eq_univ_of_forall fun z => by
    obtain ⟨y, rfl⟩ := hqs z
    refine ⟨(k ^ (-⌊b y / a⌋)) • y, ⟨Θ ((k ^ (-⌊b y / a⌋)) • y), ⟨?_, mem_univ _⟩,
      Θ.symm_apply_apply _⟩, hqk _ _⟩
    rw [(hΘ _).1, heq, hpow, Int.cast_neg, mem_Icc, ← abs_le]
    have h0 : b y = b y / a * a := (div_mul_cancel₀ _ hk).symm
    rw [show b y + -(⌊b y / a⌋ : ℝ) * a = Int.fract (b y / a) * a by
      rw [Int.fract]; linear_combination h0, abs_mul, abs_of_nonneg (Int.fract_nonneg _)]
    exact mul_le_of_le_one_left (abs_nonneg _) (Int.fract_lt_one _).le
  exact (not_compactSpace_iff.2 ‹NoncompactSpace H›) ⟨himg ▸
    (((isCompact_Icc.prod isCompact_univ).image Θ.symm.continuous).image hqc)⟩

variable {H : Type} [TopologicalSpace H] [T2Space H] [ConnectedSpace H] [NoncompactSpace H]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) H] [IsManifold (𝓡 3) ∞ H]

/-- **No torsion in the group of a non-compact model with infinite group.** -/
theorem eq_one_of_isOfFinOrder_model
    (g : ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : H => TangentSpace (𝓡 3) x))
    (hg : IsComplete g)
    (hK : ∀ e ∈ atlas (EuclideanSpace ℝ (Fin 3)) H, ∀ y ∈ e.target, ∀ u v : EuclideanSpace ℝ (Fin 3),
      LinearIndependent ℝ ![u, v] →
      0 ≤ sectionalCurvature (chartMetric g.inner e) y u v)
    {x : H} [Infinite (FundamentalGroup H x)] {γ : FundamentalGroup H x} (hγ : IsOfFinOrder γ) :
    γ = 1 := by
  obtain ⟨hfg, A, hA, hAc⟩ := exists_abelian_finiteIndex_of_sectionalCurvature_nonneg g hg hK x
  obtain ⟨Y, _, _, _, h, q, _, _, hqs, hq, _, hh, hd⟩ := exists_simplyConnected_cover_metric g hg
  have hY := isNonnegCurved_of_sectionalCurvature_nonneg h hd fun e he z hz u v huv =>
    le_sectionalCurvature_comap hqs hh hK he hz huv
  obtain ⟨y₀, hy₀⟩ := hq.surjective x
  let φ : FundamentalGroup H x ≃* Port.deckTransformations q :=
    (hq.fundamentalGroupEquiv ⟨y₀, hy₀⟩).trans (MulEquiv.inv' _).symm
  -- an element of infinite order, as the finitely generated abelian subgroup is infinite
  obtain ⟨a, haA, ha⟩ : ∃ a ∈ A, ¬ IsOfFinOrder a := by
    by_contra hcon
    push Not at hcon
    have := hfg
    have : Group.FG A := Subgroup.fg_of_index_ne_zero A
    let _ : CommGroup A := { mul_comm := fun a b => Subtype.ext (hAc a a.2 b b.2) }
    have hA' : Finite A := CommGroup.finite_of_fg_isMulTorsion A fun a =>
      Submonoid.isOfFinOrder_coe.1 (hcon a a.2)
    have : Finite (FundamentalGroup H x) :=
      (Subgroup.finite_iff_finite_and_finiteIndex A).2 ⟨hA', hA⟩
    exact _root_.not_finite (FundamentalGroup H x)
  let Z := Subgroup.zpowers (φ a)
  have : Infinite Z := (infinite_coe_iff.2 (infinite_zpowers.2
    (fun hf => ha (by simpa using φ.symm.toMonoidHom.isOfFinOrder hf))))
  have : IsIsometricSMul Z Y := ⟨fun k => Isometry.of_dist_eq fun u v => dist_smul k.1 u v⟩
  obtain ⟨b, P, -, hbP, hP, hsq, hsurj, heq, hne⟩ :=
    _root_.LocalModels.exists_splitting_translated (Γ := Z) hY y₀ fun R =>
      ((_root_.LocalModels.finite_setOf_dist_smul_le hq y₀ R).preimage
        Subtype.val_injective.injOn).subset fun k hk => hk
  obtain ⟨k, hk⟩ := exists_ne (1 : Z)
  obtain ⟨Θ, -⟩ := _root_.LocalModels.exists_homeomorph_real_prod_complex h hd
    finrank_euclideanSpace_fin hbP hP hsq hsurj
    (not_isCompact_zero_of_translated hqs.continuous hq.surjective
      (fun k : Z => fun y => hq.map_smul k.1) hbP hP hsq hsurj heq fun h0 => hk (hne k h0))
  refine eq_one_of_isOfFinOrder_of_piTwo (fun z => ?_) hγ
  obtain ⟨y, rfl⟩ := hq.surjective z
  -- two spheres in the cover are joined by the straight homotopy of the line times the plane
  have : Subsingleton (HomotopyGroup.Pi 2 Y y) := by
    refine ⟨?_⟩
    rintro ⟨f₁⟩ ⟨f₂⟩
    have c₁ : Continuous fun p : unitInterval × (Fin 2 → unitInterval) => Θ (f₁.1 p.2) :=
      Θ.continuous.comp (f₁.1.continuous.comp continuous_snd)
    have c₂ : Continuous fun p : unitInterval × (Fin 2 → unitInterval) => Θ (f₂.1 p.2) :=
      Θ.continuous.comp (f₂.1.continuous.comp continuous_snd)
    let K : ContinuousMap.HomotopyRel f₁.1 f₂.1 (Cube.boundary (Fin 2)) :=
      { toFun := fun p => Θ.symm (Θ (f₁.1 p.2) + (p.1 : ℝ) • (Θ (f₂.1 p.2) - Θ (f₁.1 p.2)))
        continuous_toFun := Θ.symm.continuous.comp
          (c₁.add ((continuous_subtype_val.comp continuous_fst).smul (c₂.sub c₁)))
        map_zero_left := fun t => by simp
        map_one_left := fun t => by simp
        prop' := fun s t ht => by
          have h₁ : f₁.1 t = y := f₁.2 t ht
          have h₂ : f₂.1 t = y := f₂.2 t ht
          change Θ.symm (Θ (f₁.1 t) + (s : ℝ) • (Θ (f₂.1 t) - Θ (f₁.1 t))) = f₁.1 t
          rw [h₁, h₂, sub_self, smul_zero, add_zero, Θ.symm_apply_apply] }
    exact Quotient.sound (s := GenLoop.Homotopic.setoid (Fin 2) y) (a := f₁) (b := f₂)
      (Nonempty.intro K)
  exact hq.isCoveringMap.subsingleton_homotopyGroup le_rfl y

/-- **The group of a non-compact model.** It is cyclic if it is infinite and has no `ℤ²`. -/
theorem isCyclic_fundamentalGroup_model
    (g : ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : H => TangentSpace (𝓡 3) x))
    (hg : IsComplete g)
    (hK : ∀ e ∈ atlas (EuclideanSpace ℝ (Fin 3)) H, ∀ y ∈ e.target, ∀ u v : EuclideanSpace ℝ (Fin 3),
      LinearIndependent ℝ ![u, v] →
      0 ≤ sectionalCurvature (chartMetric g.inner e) y u v)
    {x : H} [Infinite (FundamentalGroup H x)]
    (hab : ∀ f : Multiplicative (ℤ × ℤ) →* FundamentalGroup H x, ¬ Injective f) :
    IsCyclic (FundamentalGroup H x) := by
  obtain ⟨hfg, A, hA, hAc⟩ := exists_abelian_finiteIndex_of_sectionalCurvature_nonneg g hg hK x
  have : IsMulCommutative A := ⟨⟨fun a b => Subtype.ext (hAc a a.2 b b.2)⟩⟩
  have := hfg
  exact isCyclic_of_virtuallyAbelian (fun γ => eq_one_of_isOfFinOrder_model g hg hK) hab A

end Geometrisation
