import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Curves.Return
import Canon.Other.Proofs.Lemmas.Topology.CoveringMap
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Homotopy.Lifting

/-!
# An arc that returns in a cylinder

An arc that leaves a circle of an embedded cylinder and comes back to it without meeting the circle
on the way cuts off a bigon with that circle.

## Main results

* `Canon.Sutured.hasBigon_of_return_cylinder`
-/

noncomputable section

open Set Function Topology Filter

namespace Canon.Sutured

/-- The lifts of the cylinder are the plane. -/
private def unroll : ℝ × ℝ → Circle × ℝ := fun v => (Circle.exp v.1, v.2)

private theorem isCoveringMap_unroll : IsCoveringMap unroll :=
  isCoveringMap_iff_isCoveringMapOn_univ.2 <| univ_prod_univ ▸
    (isCoveringMap_iff_isCoveringMapOn_univ.1 Circle.isCoveringMap_exp).prodMap_id (Y := ℝ)

/-- Near each point the cylinder is a plane with its height as a coordinate. -/
private theorem exists_chart (a : ℝ) (q : Circle × ℝ) :
    ∃ e : OpenPartialHomeomorph (Circle × ℝ) ℂ, q ∈ e.source ∧
      ∀ y ∈ e.source, (e y).im = y.2 - a := by
  obtain ⟨θ, hθ⟩ := Circle.exp_surjective q.1
  obtain ⟨φ, hφ, hφe⟩ := isCoveringMap_unroll.isLocalHomeomorph (θ, q.2)
  have hq : unroll (θ, q.2) = q := Prod.ext hθ rfl
  let L : ℝ × ℝ ≃ₜ ℂ := (Homeomorph.prodCongr (Homeomorph.refl ℝ)
    (Homeomorph.subRight a)).trans Complex.equivRealProdCLM.symm.toHomeomorph
  refine ⟨φ.symm.transHomeomorph L, ?_, fun y hy => ?_⟩
  · exact (show φ (θ, q.2) = q from (congrFun hφe (θ, q.2)).symm.trans hq) ▸ φ.map_source hφ
  · have h : unroll (φ.symm y) = y := by rw [hφe]; exact φ.right_inv hy
    show (φ.symm y).2 - a = y.2 - a
    rw [show (φ.symm y).2 = (unroll (φ.symm y)).2 from rfl, h]

/-- An arc of an embedded cylinder that leaves a circle at constant height and comes back to it
without meeting it on the way cuts off a bigon with that circle. -/
theorem hasBigon_of_return_cylinder {N : Type*} [TopologicalSpace N] [T2Space N]
    {band : Circle × ℝ → N} (hb : IsEmbedding band) {γ : ℝ → N} {a : ℝ}
    (hγ : ContinuousOn γ (Icc 0 1)) (hinj : InjOn γ (Icc 0 1))
    (hsub : MapsTo γ (Icc 0 1) (range band))
    (h0 : γ 0 ∈ band '' (univ ×ˢ {a})) (h1 : γ 1 ∈ band '' (univ ×ˢ {a}))
    (hne : ∀ t ∈ Ioo (0 : ℝ) 1, γ t ∉ band '' (univ ×ˢ {a})) :
    HasBigon (range band) (band '' (univ ×ˢ {a})) (γ '' Icc 0 1) := by
  -- the arc read in the cylinder
  choose! g hg using show ∀ t ∈ Icc (0 : ℝ) 1, ∃ v, band v = γ t from fun t ht => hsub ht
  have hgc : ContinuousOn g (Icc 0 1) :=
    hb.isInducing.continuousOn_iff.2 (hγ.congr hg)
  -- its lift to the plane
  let θ : C(ℝ, Circle) := ⟨IccExtend zero_le_one fun s : Icc (0 : ℝ) 1 => (g (s : ℝ)).1,
    (continuousOn_iff_continuous_domRestrict.1 hgc).fst.Icc_extend'⟩
  obtain ⟨θ₀, hθ₀⟩ := Circle.exp_surjective (θ 0)
  obtain ⟨ℓ, ⟨-, hℓ⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts θ 0 θ₀ hθ₀
  set α : ℝ → ℝ × ℝ := fun t => (ℓ t, (g t).2)
  have hα : ∀ t ∈ Icc (0 : ℝ) 1, unroll (α t) = g t := fun t ht => by
    refine Prod.ext ?_ rfl
    show Circle.exp (ℓ t) = _
    rw [show Circle.exp (ℓ t) = _ from congrFun hℓ t]
    exact IccExtend_of_mem zero_le_one (fun s : Icc (0 : ℝ) 1 => (g (s : ℝ)).1) ht
  have hheight : ∀ t ∈ Icc (0 : ℝ) 1, (g t).2 - a = 0 ↔ γ t ∈ band '' (univ ×ˢ {a}) :=
    fun t ht => ⟨fun h => ⟨g t, ⟨mem_univ _, sub_eq_zero.1 h⟩, hg t ht⟩,
      fun ⟨v, ⟨_, hv⟩, e⟩ => sub_eq_zero.2
        (hb.injective (e.trans (hg t ht).symm) ▸ hv)⟩
  have hflat : IsFlatZero fun q : Circle × ℝ => q.2 - a := fun q _ => by
    obtain ⟨e, he, hv⟩ := exists_chart a q
    exact ⟨e, he, fun y hy => by rw [hv y hy]; exact ⟨Iff.rfl, Iff.rfl⟩⟩
  have hcharts : HasPlaneCharts (Circle × ℝ) := fun q =>
    let ⟨e, he, _⟩ := exists_chart a q
    ⟨e, he⟩
  have hline : ((fun q : Circle × ℝ => q.2 - a) ∘ unroll) ⁻¹' {0} = (univ : Set ℝ) ×ˢ {a} := by
    ext v
    simp [unroll, sub_eq_zero]
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 ∧ (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  obtain ⟨G, hG, -⟩ := exists_hasBigon_of_return hcharts isCoveringMap_unroll
    (Q := fun q => q.2 - a) (by fun_prop) hflat (a := α)
    (ℓ.continuous.continuousOn.prodMk hgc.snd)
    ((Set.EqOn.injOn_iff hα).2 fun s hs t ht h =>
      hinj hs ht (by rw [← hg s hs, ← hg t ht, h]))
    ((hα 0 h01.1).symm ▸ (hheight 0 h01.1).2 h0)
    (by
      rw [hline]
      refine ((isPreconnected_univ.prod isPreconnected_singleton).subset_connectedComponentIn
        ?_ subset_rfl) ?_ <;> refine ⟨mem_univ _, sub_eq_zero.1 ?_⟩
      exacts [(hheight 0 h01.1).2 h0, (hheight 1 h01.2).2 h1])
    (fun t ht => fun h => hne t ht ((hheight t (Ioo_subset_Icc_self ht)).1
      (by simpa [hα t (Ioo_subset_Icc_self ht)] using h)))
  -- swap the two sides of the bigon and carry it to the manifold
  have hA : band '' ((unroll ∘ α) '' Icc 0 1) = γ '' Icc 0 1 := by
    rw [image_image]
    exact image_congr fun t ht => by rw [comp_apply, hα t ht, hg t ht]
  refine ⟨fun w => band (G (-w)), ⟨?_, fun w hw => ?_, fun w hw => ?_⟩, fun w _ => mem_range_self _⟩
  · exact ⟨hb.continuous.comp_continuousOn
      (hG.isDiscMap.continuousOn.comp continuous_neg.continuousOn
        fun w hw => by simpa using hw),
      fun v hv w hw h => neg_injective (hG.isDiscMap.injOn (by simpa using hv) (by simpa using hw)
        (hb.injective h))⟩
  · exact ⟨G (-w), ⟨mem_univ _, sub_eq_zero.1 (hG.lower ⟨by simpa using hw.1,
      by simpa using hw.2⟩)⟩, rfl⟩
  · exact hA ▸ mem_image_of_mem band (hG.upper ⟨by simpa using hw.1, by simpa using hw.2⟩)

end Canon.Sutured

end
