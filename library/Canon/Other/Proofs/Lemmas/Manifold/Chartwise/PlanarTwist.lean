import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.PlanarBandSide
import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.PlanarPush

/-!
# Twists along the bands of a planar model, on loops

Twists along the bands, in annuli thin enough, fix the loops off the cores and multiply each loop
crossing a band by the wanted power of the edge. Homomorphisms of the surface group agreeing on
the loops off the cores and on the crossings are equal.

## Main results

* `Canon.PlanarModel.exists_twists`
* `Canon.PlanarModel.eq_of_crossings`
-/

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff unitInterval
open Path.Homotopic (Quotient)

namespace Canon

open AxisPunctures

namespace PlanarModel

variable {S : Type} [TopologicalSpace S] [T2Space S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S] {g n : ℕ}
  {e : Fin g → ℝ × ℝ → S}

omit [T2Space S] [IsManifold (𝓡 2) ∞ S] in
/-- An edge tied in the complement of the cores is the class of a loop there. -/
theorem exists_loop_eq_tie (he : ∀ i, IsAnnularBand (𝓡 2) (e i))
    (hd : Pairwise (Disjoint on fun i => range (e i))) {x : S} (i : Fin g) {v : ℝ} (hv : v ≠ 0)
    (p : Path x (e i (0, v))) (hp : ∀ t, p t ∈ coreCompl e) :
    ∃ q : Path x x, (∀ t, q t ∈ coreCompl e) ∧
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk q) =
        tie (Path.Homotopic.Quotient.mk p) (Path.Homotopic.Quotient.mk (bandEdge (he i) v)) :=
  ⟨(p.trans (bandEdge (he i) v)).trans p.symm,
    trans_apply_mem (trans_apply_mem hp fun _ => apply_mem_coreCompl he hd i hv)
      (symm_apply_mem hp), (tieHom_fromPath p (bandEdge (he i) v)).symm⟩

omit [T2Space S] [IsManifold (𝓡 2) ∞ S] in
/-- Homomorphisms agreeing on the lassos of a model agree on all its loops. -/
theorem hom_eq_of_lassos (M : PlanarModel e n) {G : Type*} [Group G]
    {α β : FundamentalGroup S (M.chart (base n)) →* G}
    (h : ∀ j, α (M.hom (lasso n j)) = β (M.hom (lasso n j)))
    (c : FundamentalGroup (complement n) (base n)) : α (M.hom c) = β (M.hom c) := by
  obtain ⟨w, rfl⟩ := (bijective_lift_lasso n).2 c
  have hext : (α.comp M.hom).comp (FreeGroup.lift (lasso n)) =
      (β.comp M.hom).comp (FreeGroup.lift (lasso n)) :=
    FreeGroup.ext_hom _ _ fun j => by simpa using h j
  exact DFunLike.congr_fun hext w

omit [IsManifold (𝓡 2) ∞ S] in
/-- Twists along the bands with any numbers of turns, fixing the loops of the model. -/
theorem exists_twists (M : PlanarModel e n) (he : ∀ i, IsAnnularBand (𝓡 2) (e i))
    (hd : Pairwise (Disjoint on fun i => range (e i))) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (w : ∀ i b, Path (M.chart (base n)) (e i (0, coreSide b * r₀)))
    (hw : ∀ i b t, w i b t ∈ coreCompl e) (m : Fin g → ℤ) :
    ∃ (τ : S ≃ₘ⟮𝓡 2, 𝓡 2⟯ S) (hτ₀ : τ (M.chart (base n)) = M.chart (base n)),
      (∀ c, FundamentalGroup.mapOfEq (⟨τ, τ.continuous⟩ : C(S, S)) hτ₀ (M.hom c) = M.hom c) ∧
      ∀ i, FundamentalGroup.mapOfEq (⟨τ, τ.continuous⟩ : C(S, S)) hτ₀
          (crossingLoop (he i) (coreSide false * r₀) (coreSide true * r₀)
            (Path.Homotopic.Quotient.mk (w i false)) (Path.Homotopic.Quotient.mk (w i true))) =
        tie (Path.Homotopic.Quotient.mk (w i true))
            (Path.Homotopic.Quotient.mk (bandEdge (he i) (coreSide true * r₀))) ^ m i *
          crossingLoop (he i) (coreSide false * r₀) (coreSide true * r₀)
            (Path.Homotopic.Quotient.mk (w i false))
            (Path.Homotopic.Quotient.mk (w i true)) := by
  choose q hq using fun j => Path.Homotopic.Quotient.mk_surjective
    (FundamentalGroup.toPath (lasso n j))
  let K : Set S := {M.chart (base n)} ∪ (⋃ k : Fin g × Bool, range (w k.1 k.2)) ∪
    ⋃ j, range fun t => M.chart (q j t)
  have hwc : ∀ k : Fin g × Bool, IsCompact (range (w k.1 k.2)) := fun k =>
    isCompact_range (Path.continuous (w k.1 k.2))
  have hqc : ∀ j, Continuous fun t => M.chart (q j t) := fun j =>
    M.chart.continuous.comp (Path.continuous (q j))
  have hK : IsCompact K := IsCompact.union
    (IsCompact.union isCompact_singleton (isCompact_iUnion hwc))
    (isCompact_iUnion fun j => isCompact_range (hqc j))
  have hKe : K ⊆ coreCompl e := union_subset
    (union_subset (singleton_subset_iff.2 (M.mapsTo_toFun (base n).2))
      (iUnion_subset fun k => range_subset_iff.2 (hw k.1 k.2)))
    (iUnion_subset fun j => range_subset_iff.2 fun t => M.mapsTo_toFun (q j t).2)
  obtain ⟨δ, hδ, hstrip⟩ := exists_forall_notMem_strips he hK hKe
  set ε := min δ r₀
  have hε : 0 < ε := lt_min hδ hr₀
  obtain ⟨τ, hτfix, hτseg⟩ := exists_bandTwists he hd m (half_pos hε) (half_lt_self hε)
  have hτK : ∀ y ∈ K, τ y = y := fun y hy => hτfix y fun hy' => by
    obtain ⟨i, ⟨t, v⟩, ⟨-, hv1, hv2⟩, rfl⟩ := mem_iUnion.1 hy'
    exact hstrip i t v (by
      rw [abs_of_pos ((half_pos hε).trans hv1)]
      exact hv2.trans_le (min_le_left _ _)) hy
  have hwK : ∀ i b t, τ (w i b t) = w i b t := fun i b t =>
    hτK _ (Or.inl (Or.inr (mem_iUnion.2 ⟨(i, b), mem_range_self t⟩)))
  have hτ₀ : τ (M.chart (base n)) = M.chart (base n) := hτK _ (Or.inl (Or.inl rfl))
  refine ⟨τ, hτ₀, fun c => M.hom_eq_of_lassos (β := MonoidHom.id _) (fun j => ?_) c, fun i => ?_⟩
  · change FundamentalGroup.mapOfEq _ hτ₀ (M.hom (lasso n j)) = M.hom (lasso n j)
    rw [show lasso n j = FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (q j)) from
      (hq j).symm]
    exact mapOfEq_eq_self _ hτ₀ ((q j).map M.chart.continuous) fun t =>
      hτK _ (Or.inr (mem_iUnion.2 ⟨j, mem_range_self t⟩))
  · have hend : ∀ b, τ (e i (0, coreSide b * r₀)) = e i (0, coreSide b * r₀) := fun b => by
      simpa using hwK i b 1
    exact mapOfEq_crossingLoop (he i) _ hτ₀ (w i false) (w i true) (hwK i false) (hwK i true)
      (hend false) (hend true) (m i) (hτseg i r₀ (min_le_right _ _) (hend false) (hend true))

/-- Homomorphisms agreeing on the loops off the cores and on the crossings are equal. -/
theorem eq_of_crossings (M : PlanarModel e n) (he : ∀ i, IsAnnularBand (𝓡 2) (e i))
    (hd : Pairwise (Disjoint on fun i => range (e i))) (hc : IsConnected (coreCompl e)) {r₀ : ℝ}
    (hr₀ : 0 < r₀) (w : ∀ i b, Path (M.chart (base n)) (e i (0, coreSide b * r₀)))
    (hw : ∀ i b t, w i b t ∈ coreCompl e) {H : Type*} [Group H]
    {α β : FundamentalGroup S (M.chart (base n)) →* H} (hloop : ∀ c, α (M.hom c) = β (M.hom c))
    (hcross : ∀ i, α (crossingLoop (he i) (coreSide false * r₀) (coreSide true * r₀)
        (Path.Homotopic.Quotient.mk (w i false)) (Path.Homotopic.Quotient.mk (w i true))) =
      β (crossingLoop (he i) (coreSide false * r₀) (coreSide true * r₀)
        (Path.Homotopic.Quotient.mk (w i false)) (Path.Homotopic.Quotient.mk (w i true)))) :
    α = β := by
  refine MonoidHom.eq_of_eqOn_dense
    (closure_crossings_eq_top he hd hc (M.mapsTo_toFun (base n).2) hr₀ w hw) ?_
  rintro _ (⟨d, rfl⟩ | ⟨i, rfl⟩)
  · induction d using Path.Homotopic.Quotient.ind with | mk p => ?_
    obtain ⟨c, hc'⟩ := M.mem_range_hom_iff.2
      ⟨p.map continuous_subtype_val, fun t => (p t).2, rfl⟩
    exact (congrArg α hc'.symm).trans ((hloop c).trans (congrArg β hc'))
  · exact hcross i

end PlanarModel

end Canon

end
