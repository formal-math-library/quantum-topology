/-
Charts of stable curves as charts of the atlases of Deligne–Mumford data.
-/
import Canon.Lemmas.StableMappingClass.Recon.Assembly.Duality
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.Multiplicity.Point
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.ProductAtlas

/-!
# Charts with families as charts of the atlases

An atlas of charts with families admits every such chart: the changes of charts come from the
lifts of families and the weights are the orders of the automorphism groups.  So on
Deligne–Mumford data all charts with node parameters, and their products, are charts of atlases
with the given integrals.

## Main definitions

* `StableMappingClass.Recon.IsFamilyChart`: a chart with families.

## Main results

* `exists_isOrbifoldAtlas_space_familyCharts`: the atlases.
* `weight_eq_natCard_automorphisms`: the weights.
* `OrbifoldChart.IsChartOf.prod`: products.
-/

open Set AlgebraicTopology ModuliIntersectionData
open StableMappingClass.Moduli

universe u

noncomputable section

namespace StableMappingClass.Moduli

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] {d d' : ℕ}

/-- **A product of charts of two atlases** is a chart of their product. -/
theorem OrbifoldChart.IsChartOf.prod {c : OrbifoldChart d X} {w : X → ℕ}
    {ch : X → OrbifoldChart d X} {c' : OrbifoldChart d' Y} {w' : Y → ℕ}
    {ch' : Y → OrbifoldChart d' Y} (h : c.IsChartOf w ch) (h' : c'.IsChartOf w' ch') :
    (c.prod c').IsChartOf (fun z : X × Y => w z.1 * w' z.2)
      fun z => (ch z.1).prod (ch' z.2) where
  compatible z := (h.compatible z.1).prod (h'.compatible z.2)
  compatible' z := (h.compatible' z.1).prod (h'.compatible' z.2)
  weight_eq v hv := by
    change w (c.toFun (splitCoord d d' v).1) * w' (c'.toFun (splitCoord d d' v).2) = _
    rw [h.weight_eq _ hv.1, h'.weight_eq _ hv.2, OrbifoldChart.stabilizerCard_prod]

end StableMappingClass.Moduli

namespace StableMappingClass.Recon

variable {g n d : ℕ}

/-- A chart of the space of stable curves with the automorphism groups as stabilisers which has
and lifts families. -/
structure IsFamilyChart (c : OrbifoldChart d (StableNodalCurve.Moduli g n)) : Prop where
  /-- The stabilisers are the automorphism groups. -/
  card_automorphisms : ∀ v ∈ c.source, ∀ C', StableNodalCurve.Moduli.mk C' = c.toFun v →
    Nat.card (automorphisms C') = c.stabilizerCard v
  /-- Families centre in every open subset. -/
  hasFamilies : HasFamilies c
  /-- Families lift. -/
  liftsFamilies : LiftsFamilies c

/-- **An atlas of charts with families admits all of them.** -/
theorem IsFamilyChart.isChartOf {Y : Type*} [TopologicalSpace Y]
    (e : Y ≃ₜ StableNodalCurve.Moduli g n) {weight : Y → ℕ} {chart : Y → OrbifoldChart d Y}
    (h : IsOrbifoldAtlas weight chart)
    (hchart : ∀ y, ∃ c₀ : OrbifoldChart d (StableNodalCurve.Moduli g n),
      IsFamilyChart c₀ ∧ chart y = c₀.mapHomeomorph e.symm)
    {c : OrbifoldChart d (StableNodalCurve.Moduli g n)} (hc : IsFamilyChart c) :
    (c.mapHomeomorph e.symm).IsChartOf weight chart where
  compatible y := by
    obtain ⟨c₀, hc₀, hy⟩ := hchart y
    exact hy ▸ (isCompatible_of_lift hc.hasFamilies hc₀.liftsFamilies).mapHomeomorph e.symm
  compatible' y := by
    obtain ⟨c₀, hc₀, hy⟩ := hchart y
    exact hy ▸ (isCompatible_of_lift hc₀.hasFamilies hc.liftsFamilies).mapHomeomorph e.symm
  weight_eq v hv := by
    obtain ⟨C', hC'⟩ := exists_mk_eq (c.toFun v)
    obtain ⟨c₀, hc₀, hy⟩ := hchart (e.symm (c.toFun v))
    have h0 := h.apply_zero (e.symm (c.toFun v))
    have hw := h.weight_eq _ 0 (chart (e.symm (c.toFun v))).zero_mem
    rw [h0, hy] at hw
    rw [hy] at h0
    refine hw.trans ?_
    refine Eq.trans ?_ (hc.card_automorphisms v hv C' hC')
    exact (hc₀.card_automorphisms 0 c₀.zero_mem C' (hC'.trans (e.symm.injective h0).symm)).symm

/-- **The weight of a curve is the order of its automorphism group.** -/
theorem weight_eq_natCard_automorphisms (hs : 2 < 2 * g + n) {Y : Type*} [TopologicalSpace Y]
    (e : Y ≃ₜ StableNodalCurve.Moduli g n) {weight : Y → ℕ}
    {chart : Y → OrbifoldChart (3 * g + n - 3) Y}
    (h : ∀ c, IsFamilyChart c → (c.mapHomeomorph e.symm).IsChartOf weight chart) {y : Y}
    {C : StableNodalCurve g n} (hC : e y = StableNodalCurve.Moduli.mk C) :
    weight y = Nat.card (automorphisms C) := by
  obtain ⟨c, hc0, hcard, hfam, hlift, -⟩ := exists_orbifoldChart hs C
  have hy : (c.mapHomeomorph e.symm).toFun 0 = y := by
    change e.symm (c.toFun 0) = y
    rw [hc0, ← hC, Homeomorph.symm_apply_apply]
  have hw := (h c ⟨hcard, hfam, hlift⟩).weight_eq 0 c.zero_mem
  rw [hy] at hw
  exact hw.trans (hcard 0 c.zero_mem C hc0.symm).symm

/-- **Atlases of the spaces of Deligne–Mumford data with all family charts.** -/
theorem exists_isOrbifoldAtlas_space_familyCharts {M : ModuliIntersectionData.{1}}
    (hs : 2 < 2 * g + n) (e : M.space g n ≃ₜ StableNodalCurve.Moduli g n)
    (hd : 3 * g + n - 3 ≠ 0)
    (hint : (∀ k (a : singularCohomologyB ℂ (M.space g n) ℂ k), k ≠ 2 * (3 * g + n - 3) →
        M.integral g n (ComplexCohomology.of k a) = 0) ∧
      ∀ φ C, StableNodalCurve.IsLocalFamily (g := g) (n := n) (3 * g + n - 3) φ C →
        CountsPoint (fun b => e.symm (φ b)) (C ⟨0, by simp⟩).automorphismCount
          (M.integral g n)) :
    ∃ (_ : T2Space (M.space g n)) (_ : CompactSpace (M.space g n)) (weight : M.space g n → ℕ)
      (chart : M.space g n → OrbifoldChart (3 * g + n - 3) (M.space g n))
      (h : IsOrbifoldAtlas weight chart), M.integral g n = h.integral ∧
        ∀ c, IsFamilyChart c → (c.mapHomeomorph e.symm).IsChartOf weight chart := by
  obtain ⟨hT, hC, weight, chart, h, hi, hP⟩ :=
    exists_isOrbifoldAtlas_space_of e hd hint (P := IsFamilyChart) fun C =>
      (exists_orbifoldChart hs C).imp fun _ hc =>
        ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.1, hc.2.2.1, hc.2.2.2.1⟩
  exact ⟨hT, hC, weight, chart, h, hi, fun c hc => hc.isChartOf e h hP⟩

end StableMappingClass.Recon
