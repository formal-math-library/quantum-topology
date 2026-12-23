/-
General position of a bottom circle with fewest crossings.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.LevelMove
import Canon.Lemmas.Surface.CircleDiagrams
import Canon.Lemmas.Surface.CrossingOrPush
import Canon.Lemmas.Topology.SliceChart
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.Small.Descent

/-!
# Position of the bottom circle

An isotopy of the level extends to a homeomorphism of the manifold that keeps the level, both
sides and the cores, so it carries framed discs to framed discs. Among these a bottom circle with
fewest crossings with a given circle of a disc crosses it transversally in finitely many points,
and likewise a dividing circle with fewest crossings for a given bottom disc.

## Main results

* `Manifold3.SeifertIsotopy.hasPlaneCharts_level`
* `Manifold3.SeifertIsotopy.LevelBlocks.exists_move`
* `Manifold3.SeifertIsotopy.LevelBlocks.transverse_of_least`
-/

open Set Function Topology Metric MarkedSurface
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace Manifold3.SeifertIsotopy

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

/-- A regular level of a smooth function on a threefold has plane charts. -/
theorem hasPlaneCharts_level {h : M → ℝ} (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) {t : ℝ}
    (hreg : ∀ x, h x = t → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x ≠ 0) :
    Port.HasPlaneCharts {x | h x = t} := by
  intro n
  set e := chartAt (EuclideanSpace ℝ (Fin 3)) (n : M)
  have hne : (n : M) ∈ e.source := mem_chart_source _ _
  set f' := fderiv ℝ (h ∘ e.symm) (e n)
  have hf : HasStrictFDerivAt (h ∘ e.symm) f' (e n) :=
    ((contMDiffOn_iff_contDiffOn.1 (hh.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas
      (IsManifold.subset_maximalAtlas (chart_mem_atlas _ _))))).contDiffAt
        (e.open_target.mem_nhds (e.map_source hne))).hasStrictFDerivAt (by simp)
  have hf0 : f' ≠ 0 := fun h0 => hreg _ n.2 <| by
    rw [(hh.mdifferentiableAt (by simp)).mfderiv]
    simp only [writtenInExtChartAt, ModelWithCorners.range_eq_univ, fderivWithin_univ]
    exact h0
  have h0 : (f' : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ) ≠ 0 := fun h =>
    hf0 (ContinuousLinearMap.coe_injective h)
  have hker : Module.finrank ℝ f'.ker = Module.finrank ℝ ℂ := by
    have h1 := Module.Dual.finrank_ker_add_one_of_ne_zero h0
    have h2 : Module.finrank ℝ f'.ker =
        Module.finrank ℝ (LinearMap.ker (f' : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ)) := rfl
    rw [finrank_euclideanSpace_fin] at h1
    rw [Complex.finrank_real_complex]
    omega
  let L : f'.ker ≃L[ℝ] ℂ := ContinuousLinearEquiv.ofFinrankEq hker
  let ψ := e.trans (hf.implicitToOpenPartialHomeomorph (h ∘ e.symm) f'
    (Module.Dual.range_eq_top_of_ne_zero h0))
  have hψ : ∀ z ∈ ψ.source, (ψ z).1 = h z := fun z hz => by
    show h (e.symm (e z)) = h z
    rw [e.left_inv hz.1]
  obtain ⟨c, hc, -⟩ := ψ.exists_sliceChart (S := {x | h x = t})
    ⟨fun w : ℂ => ((t : ℝ), L.symm w), continuous_const.prodMk L.symm.continuous⟩
    ⟨fun p => L p.2, L.continuous.comp continuous_snd⟩ (fun w => L.apply_symm_apply w)
    (fun y hy => by
      show h y = t ↔ ((t, L.symm (L (ψ y).2)) : ℝ × f'.ker) = ψ y
      rw [L.symm_apply_apply, ← hψ y hy]
      exact ⟨fun h => Prod.ext h.symm rfl, fun h => (congrArg Prod.fst h).symm⟩)
    (x := n) ⟨hne, hf.mem_implicitToOpenPartialHomeomorph_source _⟩
  exact ⟨c, hc⟩

variable [T2Space M] [CompactSpace M] {o : Manifold.Orientation (𝓡 3) M} {L A A' : Set M}

namespace LevelBlocks

omit [T2Space M] [CompactSpace M] in
/-- The level is a surface. -/
theorem hasPlaneCharts (X : LevelBlocks o L A A') : Port.HasPlaneCharts L := by
  obtain ⟨h1, h2, h3⟩ := X.isSweep.values_ordered
  have hpc := hasPlaneCharts_level (X.blocks.contMDiff_height X.ε) (t := X.t) fun x hx =>
    X.isSweep.mfderiv_ne_zero (hx ▸ ⟨h1.trans X.mem.1, X.mem.2.trans h3⟩) (hx ▸ X.mem.1.ne')
      (hx ▸ X.mem.2.ne)
  let e : {x | X.blocks.height X.ε x = X.t} ≃ₜ L :=
    (X.map.image _).trans (Homeomorph.setCongr X.image_level)
  intro y
  obtain ⟨c, hc⟩ := hpc (e.symm y)
  exact ⟨e.symm.toOpenPartialHomeomorph.trans c, by simpa using hc⟩

/-- **An isotopy of the level moves framed discs to framed discs.** -/
theorem exists_move (X : LevelBlocks o L A A') (H : I → L ≃ₜ L) (hc : Continuous fun p : I × L => H p.1 p.2)
    (h0 : H 0 = Homeomorph.refl L) :
    ∃ k : M ≃ₜ M, Homeomorph.IsotopicThrough ⊤ k 1 ∧ (∀ x : L, k x = H 1 x) ∧ k '' L = L ∧
      k '' A = A ∧ k '' A' = A' ∧ ∀ D F, X.IsFramed D F → X.IsFramed (k '' D) (k '' F) := by
  obtain ⟨h1, h2, h3⟩ := X.isSweep.values_ordered
  have ht : X.t ∈ Ioo (-6 : ℝ) 6 := ⟨h1.trans X.mem.1, X.mem.2.trans h3⟩
  obtain ⟨δ₀, Θ, hΘ₀, -, -⟩ := X.isSweep.exists_isBandFlow ht X.mem.1.ne' X.mem.2.ne
  -- a band narrow enough to miss the cores
  set δ := min δ₀ (min (X.t + 6) (6 - X.t))
  have hδ : 0 < δ := lt_min hΘ₀.pos (lt_min (by linarith [ht.1]) (by linarith [ht.2]))
  have hΘ : Thin.IsBandFlow (X.blocks.height X.ε) Θ X.t δ :=
    ⟨hδ, hΘ₀.continuous, hΘ₀.map_zero, hΘ₀.map_add, fun s x hx hs =>
      hΘ₀.height s x (hx.trans (min_le_left _ _)) (hs.trans (min_le_left _ _))⟩
  let e : {x // X.blocks.height X.ε x = X.t} ≃ₜ L :=
    (X.map.image _).trans (Homeomorph.setCongr X.image_level)
  obtain ⟨k₀, hiso₀, hk₀, hout, hon⟩ := exists_isotopicThrough_extend_level
    (X.blocks.contMDiff_height X.ε).continuous hΘ (fun u => (e.trans (H u)).trans e.symm)
    (e.symm.continuous.comp (hc.comp (continuous_fst.prodMk (e.continuous.comp continuous_snd))))
    (by ext y; simp [h0])
  set k : M ≃ₜ M := (X.map.symm.trans k₀).trans X.map
  have himg : ∀ S : Set ℝ, k '' (X.map '' (X.blocks.height X.ε ⁻¹' S)) =
      X.map '' (X.blocks.height X.ε ⁻¹' S) := by
    intro S
    rw [← image_comp, show ⇑k ∘ ⇑X.map = ⇑X.map ∘ ⇑k₀ by funext z; simp [k], image_comp]
    congr 1
    exact Subset.antisymm (image_subset_iff.2 fun z hz => by rwa [mem_preimage, mem_preimage, hk₀])
      fun z hz => ⟨k₀.symm z, by rwa [mem_preimage, ← hk₀, k₀.apply_symm_apply],
        k₀.apply_symm_apply z⟩
  have hkL : k '' L = L := X.image_level ▸ himg {X.t}
  have hkA : k '' A = A := X.image_bottom ▸ himg (Iic X.t)
  have hkA' : k '' A' = A' := X.image_top ▸ himg (Ici X.t)
  have hcore : ∀ j, ∀ x ∈ X.core j, k x = x := by
    rintro j _ ⟨_, ⟨s, rfl⟩, rfl⟩
    simp only [k, Homeomorph.trans_apply, Homeomorph.symm_apply_apply]
    rw [hout _ ?_]
    rw [X.blocks.height_core]
    have hm := min_le_right δ₀ (min (X.t + 6) (6 - X.t))
    have hm1 := hm.trans (min_le_left _ _)
    have hm2 := hm.trans (min_le_right _ _)
    fin_cases j <;>
      simp only [SeifertBlocks.coreValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Matrix.cons_val] <;>
      first
        | (rw [abs_of_nonpos (by linarith [ht.1])]; linarith)
        | (rw [abs_of_nonneg (by linarith [ht.2])]; linarith)
  have hdisj : ∀ {D C : Set M}, (∀ x ∈ C, k x = x) → Disjoint D C → Disjoint (k '' D) C :=
    fun hC hD => disjoint_left.2 fun x ⟨y, hy, hyx⟩ hx => disjoint_left.1 hD hy
      (k.injective (hyx.trans (hC x hx).symm) ▸ hx)
  have hiso : Homeomorph.IsotopicThrough ⊤ k 1 := by
    have he : k = X.map * k₀ * X.map⁻¹ := by ext x; rfl
    rw [he]
    simpa using ((Homeomorph.IsotopicThrough.refl (Subgroup.mem_top X.map)).mul hiso₀).mul
      (Homeomorph.IsotopicThrough.refl (Subgroup.mem_top X.map⁻¹))
  refine ⟨k, hiso, fun x => ?_, hkL, hkA, hkA', fun D F => ?_⟩
  · obtain ⟨y, rfl⟩ := e.surjective x
    show X.map (k₀ (X.map.symm (X.map y))) = H 1 (e y)
    rw [Homeomorph.symm_apply_apply, hon y y.2]
    exact congrArg Subtype.val (e.apply_symm_apply (H 1 (e y)))
  · rintro ⟨⟨⟨hD1, hD2⟩, hD3, hD4⟩, ⟨⟨hF1, hF2⟩, hF3, hF4⟩, ⟨Φ, hΦ⟩, hround⟩
    refine ⟨⟨⟨hkL ▸ hD1.image k, hkA ▸ image_mono hD2⟩, hdisj (hcore 0) hD3, ?_⟩,
      ⟨⟨hkL ▸ hF1.image k, hkA' ▸ image_mono hF2⟩,
        hdisj (fun x hx => hx.elim (hcore 1 x) (hcore 2 x)) hF3, fun C hC hCp => ?_⟩, ?_,
      fun K hK hKc hKp hd => ?_⟩
    · rw [← hkA, ← image_sdiff k.injective]
      exact hD4.image _ k.continuous.continuousOn
    · have hsub : k.symm '' C ⊆ A' \ F := by
        rintro _ ⟨x, hx, rfl⟩
        have := hC hx
        rw [← hkA', ← image_sdiff k.injective] at this
        obtain ⟨y, hy, rfl⟩ := this
        rwa [k.symm_apply_apply]
      refine (hF4 _ hsub (hCp.image _ k.symm.continuous.continuousOn)).imp ?_ ?_ <;>
      · intro hd
        refine disjoint_left.2 fun x hx hx' => disjoint_left.1 hd ⟨x, hx, rfl⟩ ?_
        rwa [k.symm_apply_eq.2 (hcore _ x hx').symm]
    · obtain ⟨G, hG⟩ := Φ.exists_image k
      have : ∃ G : LevelFrame (k '' L) (k '' A) (k '' A') (k '' D) (k '' F) X.α X.β,
          ∀ z, G.chart z = k (Φ.chart z) := ⟨G, fun z => by rw [hG]; rfl⟩
      rw [hkL, hkA, hkA'] at this
      obtain ⟨G, hG⟩ := this
      obtain ⟨j, hj, hjL, hjA, hjA', hjc⟩ := hΦ
      refine ⟨G, k * j, hiso.mul_one hj, ?_, ?_, ?_, fun z hz => by rw [hG, hjc z hz]; rfl⟩ <;>
        rw [show ⇑(k * j) = ⇑k ∘ ⇑j from rfl, image_comp]
      exacts [hjL.symm ▸ hkL, hjA.symm ▸ hkA, hjA'.symm ▸ hkA']
    · have hoff : ∀ S, Disjoint K (k '' S) → Disjoint (k.symm '' K) S := fun S hS =>
        disjoint_left.2 fun z ⟨x, hx, hxz⟩ hz =>
          disjoint_left.1 hS hx ⟨z, hz, by rw [← hxz, k.apply_symm_apply]⟩
      obtain ⟨h, hh, j, r, hr, hsub⟩ := hround (k.symm '' K)
        (by rintro _ ⟨x, hx, rfl⟩; obtain ⟨y, hy, rfl⟩ := hkL.ge (hK hx); rwa [k.symm_apply_apply])
        (hKc.image k.symm.continuous) (hKp.image _ k.symm.continuous.continuousOn)
        (hd.imp (hoff D) (hoff F))
      exact ⟨h * k⁻¹, by simpa using hh.mul hiso.inv, j, r, hr, by
        rw [show ⇑(h * k⁻¹) = ⇑h ∘ ⇑k.symm from rfl, image_comp]; exact hsub⟩

/-- **A bottom circle with fewest crossings is transverse.** -/
theorem transverse_of_least (X : LevelBlocks o L A A') {D E : Set M} (hD : IsEssentialDiscRel L D)
    (hE : IsEssentialDiscRel L E)
    (hleast : ∀ k : M ≃ₜ M, k '' L = L → (∀ H : Set M × Set M, X.IsFramed H.1 H.2 →
      X.IsFramed (k '' H.1) (k '' H.2)) → (D ∩ E ∩ L).encard ≤ (k '' D ∩ E ∩ L).encard) :
    (D ∩ E ∩ L).Finite ∧
      Transverse ∅ (Subtype.val ⁻¹' E : Set L) (Subtype.val ⁻¹' D) := by
  have hS := X.hasPlaneCharts
  obtain ⟨eE, heEe, heE⟩ := hE.1.isSimpleClosedCurve_preimage
  obtain ⟨eD, heDe, heD⟩ := hD.1.isSimpleClosedCurve_preimage
  have hkey : ∀ H : I → L ≃ₜ L, Continuous (fun p : I × L => H p.1 p.2) →
      H 0 = Homeomorph.refl L → (D ∩ E ∩ L).encard ≤
        ((Subtype.val ⁻¹' E : Set L) ∩ H 1 '' (Subtype.val ⁻¹' D)).encard := by
    intro H hc h0
    obtain ⟨k, -, hk, hkL, -, -, hkF⟩ := X.exists_move H hc h0
    refine (hleast k hkL fun Y => hkF _ _).trans (le_of_eq ?_)
    rw [← Subtype.val_injective.injOn.encard_image]
    congr 1
    ext x
    constructor
    · rintro ⟨⟨⟨y, hyD, hyx⟩, hxE⟩, hxL⟩
      have hy : y ∈ L := by
        obtain ⟨z, hz, hzx⟩ := hkL.ge hxL
        rwa [k.injective (hyx.trans hzx.symm)]
      refine ⟨⟨x, hxL⟩, ⟨hxE, ⟨y, hy⟩, hyD, Subtype.ext ?_⟩, rfl⟩
      rw [← hk, hyx]
    · rintro ⟨_, ⟨hxE, y, hyD, rfl⟩, rfl⟩
      exact ⟨⟨⟨y, hyD, hk y⟩, hxE⟩, (H 1 y).2⟩
  have hEd : IsCurveDiagram ∅ (Subtype.val ⁻¹' E : Set L) :=
    heE ▸ Surface.isCurveDiagram_range_circle hS heEe.continuous heEe.injective
  have hDd : IsCurveDiagram ∅ (Subtype.val ⁻¹' D : Set L) :=
    heD ▸ Surface.isCurveDiagram_range_circle hS heDe.continuous heDe.injective
  have himg : ∀ x, x ∈ Subtype.val '' ((Subtype.val ⁻¹' E : Set L) ∩ Subtype.val ⁻¹' D) ↔
      x ∈ D ∩ E ∩ L := fun x =>
    ⟨fun ⟨y, hy, hyx⟩ => hyx ▸ ⟨⟨hy.2, hy.1⟩, y.2⟩, fun hx => ⟨⟨x, hx.2⟩, ⟨hx.1.2, hx.1.1⟩, rfl⟩⟩
  have hfin : ((Subtype.val ⁻¹' E : Set L) ∩ Subtype.val ⁻¹' D).Finite := by
    obtain ⟨H, hc, h0, -, hf⟩ := Surface.exists_finite_crossings hEd hDd
    have hlt : (D ∩ E ∩ L).Finite := finite_of_encard_le_coe
      ((hkey H hc h0).trans hf.encard_eq_coe_toFinset_card.le)
    exact Finite.of_finite_image ((ext himg : _ = D ∩ E ∩ L) ▸ hlt) Subtype.val_injective.injOn
  refine ⟨(ext himg : _ = D ∩ E ∩ L) ▸ hfin.image _, Surface.transverse_of_least
    (fun x hx => heE ▸ ?_) (fun x hx => heD ▸ ?_) hfin fun H hc h0 => ?_⟩
  · obtain ⟨z, rfl⟩ := heE.ge hx
    exact Surface.planarAt_range_circle hS heEe.continuous heEe.injective z
  · obtain ⟨z, rfl⟩ := heD.ge hx
    exact Surface.planarAt_range_circle hS heDe.continuous heDe.injective z
  · refine le_trans (le_of_eq ?_) (hkey H hc h0)
    rw [← Subtype.val_injective.injOn.encard_image, ext himg]

end LevelBlocks

end Manifold3.SeifertIsotopy
