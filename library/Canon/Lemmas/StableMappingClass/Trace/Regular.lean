import Canon.Lemmas.CobordismProgram.LongManifold.Cylinder
import Canon.Lemmas.StableMappingClass.PositiveBoundary.Category
import Mathlib.Analysis.Calculus.ImplicitContDiff

/-!
# Positive boundary of families with regular heights

Where the height is regular a family has, over the same parameter, points of all nearby heights.
So a compact part with regular heights has no highest point below the upper end, and every
component reaches that end.

## Main results

* `StableMappingClass.Trace.exists_nearby_height`
* `StableMappingClass.Trace.reaches_of_isCutAt`
-/

open Bundle HigherBord CobordismProgram CobordismProgram.LongManifold Filter Set

open scoped ContDiff Topology

noncomputable section

namespace StableMappingClass.Trace

variable {r n l : ℕ} {M : Set (Total r 1 l)}

/-- Near a regular point there are points of the family at all nearby heights over the same
parameter. -/
theorem exists_nearby_height {x : Total r 1 l} (hx : IsCutAt n M x) {U : Set (Total r 1 l)}
    (hU : U ∈ 𝓝 x) :
    ∀ᶠ u in 𝓝 (x.2.1 0), ∃ y ∈ M ∩ U, y.2.1 0 = u ∧ y.2.2 = x.2.2 := by
  obtain ⟨hxM, c, F, -, hF, -, hT⟩ := hx
  obtain ⟨hFs, hsurj, V, hV, hxV, hMV⟩ := id hF
  let pr : (Fin (l + 1) → ℝ) →L[ℝ] (Fin (l + 1) → ℝ) :=
    ContinuousLinearMap.id ℝ _ -
      ((∑ j, ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (l + 1) => ℝ) j).smulRight
        (Pi.single 0 1))
  have hpr : ∀ w, pr w = w - (∑ j, w j) • Pi.single 0 1 := fun w => by simp [pr]
  let D : Submodule ℝ (Fin (l + 1) → ℝ) := simplexDirection l
  have hprD : ∀ w, pr w ∈ D := fun w => by
    simp [D, hpr, simplexDirection, Finset.sum_sub_distrib, ← Finset.mul_sum]
  let q : (Fin (l + 1) → ℝ) →L[ℝ] D := pr.codRestrict D hprD
  let G : Ambient r 1 l → (Fin c → ℝ) × ℝ × D := fun e => (F e, e.2.1 0, q e.2.2)
  let prj : Ambient r 1 l →L[ℝ] ℝ × D :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0).comp
      ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))).prod
    (q.comp ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)))
  have hG : HasStrictFDerivAt G ((fderiv ℝ F x.toAmbient).prod prj) x.toAmbient :=
    (hFs.contDiffAt.hasStrictFDerivAt (by simp)).prodMk prj.hasStrictFDerivAt
  have hrange : LinearMap.range
      ((fderiv ℝ F x.toAmbient).prod prj).toLinearMap = ⊤ := by
    refine LinearMap.range_eq_top.2 fun ⟨a, t, w⟩ => ?_
    obtain ⟨e₁, he₁⟩ := hsurj a
    obtain ⟨k, hk, hke⟩ := hT (fun _ => t - e₁.2.1 0, w.1 - pr e₁.2.2)
      ⟨trivial, D.sub_mem w.2 (hprD _)⟩
    have hk1 : k.2.1 0 = t - e₁.2.1 0 := congrFun (congrArg Prod.fst hke) ⟨0, le_rfl⟩
    have hk2 : k.2.2 = w.1 - pr e₁.2.2 := congrArg Prod.snd hke
    have hsum : ∑ j, k.2.2 j = 0 := by
      have h := D.sub_mem w.2 (hprD e₁.2.2)
      rw [← hk2] at h
      simpa [D, simplexDirection] using h
    have hk' : fderiv ℝ F x.toAmbient k = 0 := by simpa using hk
    refine ⟨e₁ + k, Prod.ext ?_ (Prod.ext ?_ (Subtype.ext ?_))⟩
    · simp [map_add, he₁, hk']
    · simp [prj, hk1]
    · change pr (e₁.2.2 + k.2.2) = w.1
      rw [map_add, show pr k.2.2 = k.2.2 by simp [hpr, hsum], hk2]
      abel
  obtain ⟨W, hW, hWU⟩ := (Total.isInducing_toAmbient.nhds_eq_comap x ▸ hU :
    U ∈ Filter.comap Total.toAmbient (𝓝 x.toAmbient))
  have himage : G '' (W ∩ V) ∈ 𝓝 (G x.toAmbient) :=
    hG.map_nhds_eq_of_surj hrange ▸ Filter.image_mem_map (Filter.inter_mem hW (hV.mem_nhds hxV))
  have hF0 : F x.toAmbient = 0 := hF.apply_eq_zero hxM
  have hline : Tendsto (fun u : ℝ => ((0 : Fin c → ℝ), u, q x.2.2.1)) (𝓝 (x.2.1 0))
      (𝓝 (G x.toAmbient)) := by
    have h := (continuous_const.prodMk (continuous_id.prodMk continuous_const) :
      Continuous fun u : ℝ => ((0 : Fin c → ℝ), u, q x.2.2.1)).tendsto (x.2.1 0)
    have he : G x.toAmbient = ((0 : Fin c → ℝ), x.2.1 0, q x.2.2.1) := Prod.ext hF0 rfl
    rw [he]
    exact h
  filter_upwards [hline himage] with u hu
  obtain ⟨e, ⟨heW, heV⟩, he⟩ := hu
  have heM : e ∈ Total.toAmbient '' M :=
    ((Set.ext_iff.1 hMV e).2 ⟨congrArg Prod.fst he, heV⟩).1
  obtain ⟨y, hy, rfl⟩ := heM
  refine ⟨y, ⟨hy, hWU heW⟩, congrArg (fun z => z.2.1) he, ExtSimplex.ext ?_⟩
  have h := congrArg (fun z : (Fin c → ℝ) × ℝ × D => (z.2.2 : Fin (l + 1) → ℝ)) he
  change pr y.2.2.1 = pr x.2.2.1 at h
  simpa [hpr, y.2.2.2, x.2.2.2] using h

variable {X : Type} {F : Type} {E : X → Type}

/-- The points of a graph at a parameter. -/
theorem mem_slice_bundleGraph {f : verticalBundle M → TotalSpace F E} {s : ExtSimplex l}
    {p : (ℕ → ℝ) × ℝ} :
    p ∈ PositiveBoundary.slice (bundleGraph f) s ↔
      ∃ x ∈ M, x.2.2 = s ∧ (extendZero r x.1, x.2.1 0) = p := by
  rw [PositiveBoundary.mem_slice_iff]
  constructor
  · rintro ⟨_, ⟨q, rfl⟩, h1, h2, h3⟩
    exact ⟨q.1.1, q.2.1, h3, Prod.ext h1 h2⟩
  · rintro ⟨x, hx, rfl, rfl⟩
    exact ⟨_, ⟨⟨(x, 0), hx, Submodule.zero_mem _⟩, rfl⟩, rfl, rfl, rfl⟩

/-- The point of `ℝ^∞ × ℝ` under a point of a family. -/
theorem continuous_slicePoint :
    Continuous fun x : Total r 1 l => ((extendZero r x.1, x.2.1 0) : (ℕ → ℝ) × ℝ) := by
  refine (continuous_pi fun i => ?_).prodMk
    ((continuous_apply 0).comp (continuous_fst.comp continuous_snd))
  by_cases h : i < r
  · simp only [extendZero, h, dite_true]
    exact (continuous_apply _).comp continuous_fst
  · simp only [extendZero, h, dite_false]
    exact continuous_const

/-- The slabs of the slices of a proper family are compact. -/
theorem isCompact_slab_slice {d : ℕ} {f : verticalBundle M → TotalSpace F E}
    {Ω : Set ((Fin 1 → ℝ) × ExtSimplex l)} (hM : IsFamily d Ω M) (s : ExtSimplex l)
    (hs : ∀ c : Fin 1 → ℝ, (c, s) ∈ Ω) (a b : ℝ) :
    IsCompact (PositiveBoundary.slab (PositiveBoundary.slice (bundleGraph f) s) Prod.snd a b) := by
  set S := PositiveBoundary.slice (bundleGraph f) s
  let g : Total r 1 l → (ℕ → ℝ) × ℝ := fun x => (extendZero r x.1, x.2.1 0)
  have hg : Continuous g := continuous_slicePoint
  let K : Set ((Fin 1 → ℝ) × ExtSimplex l) := (fun u : ℝ => ((fun _ => u), s)) '' Icc a b
  have hKc : IsCompact K := isCompact_Icc.image (by fun_prop)
  convert (hM.isCompact_inter K (image_subset_iff.2 fun u _ => hs _) hKc).image hg using 1
  ext p
  constructor
  · rintro ⟨hp, ha, hb⟩
    obtain ⟨x, hx, rfl, rfl⟩ := mem_slice_bundleGraph.1 hp
    exact ⟨x, ⟨hx, x.2.1 0, ⟨ha, hb⟩, Prod.ext (funext fun i => by
      rw [Subsingleton.elim i 0]) rfl⟩, rfl⟩
  · rintro ⟨x, ⟨hx, u, hu, he⟩, rfl⟩
    have h1 : x.2.1 0 = u := congrFun (congrArg Prod.fst he).symm 0
    exact ⟨mem_slice_bundleGraph.2 ⟨x, hx, (congrArg Prod.snd he).symm, rfl⟩,
      (h1.symm ▸ hu.1 : a ≤ x.2.1 0), (h1.symm ▸ hu.2 : x.2.1 0 ≤ b)⟩

/-- A proper family with regular heights reaches every level. -/
theorem reaches_of_isCutAt {d : ℕ} {f : verticalBundle M → TotalSpace F E}
    {Ω : Set ((Fin 1 → ℝ) × ExtSimplex l)} (hM : IsFamily d Ω M)
    (hcut : ∀ x ∈ M, IsCutAt d M x) (s : ExtSimplex l) (hs : ∀ c : Fin 1 → ℝ, (c, s) ∈ Ω)
    (a b : ℝ) :
    PositiveBoundary.Reaches (PositiveBoundary.slice (bundleGraph f) s) Prod.snd a b := by
  set S := PositiveBoundary.slice (bundleGraph f) s
  let g : Total r 1 l → (ℕ → ℝ) × ℝ := fun x => (extendZero r x.1, x.2.1 0)
  have hg : Continuous g := continuous_slicePoint
  have hK := isCompact_slab_slice (f := f) hM s hs a b
  rw [PositiveBoundary.reaches_iff_slab continuous_snd hK]
  intro y hy
  by_contra hno
  simp only [not_exists, not_and] at hno
  obtain ⟨O, U, hO, hU, hyO, hOb, he⟩ :=
    PositiveBoundary.exists_isolated continuous_snd hK hy hno
  obtain ⟨p, hp, hmax⟩ := hO.exists_isMaxOn ⟨y, hyO⟩ continuous_snd.continuousOn
  have hp' : p ∈ S ∩ {x | a ≤ x.2} ∩ U := he ▸ hp
  obtain ⟨x, hx, hxs, rfl⟩ := mem_slice_bundleGraph.1 hp'.1.1
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1
    (exists_nearby_height (hcut x hx) ((hU.preimage hg).mem_nhds hp'.2))
  obtain ⟨z, ⟨hz, hzU⟩, hzt, hzs⟩ := hball (y := x.2.1 0 + ε / 2) (by
    rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hε)]
    linarith)
  have hxa : a ≤ x.2.1 0 := hp'.1.2
  have hzO : g z ∈ O := by
    rw [he]
    refine ⟨⟨mem_slice_bundleGraph.2 ⟨z, hz, hzs.trans hxs, rfl⟩, ?_⟩, hzU⟩
    change a ≤ z.2.1 0
    linarith
  have h := hmax hzO
  change z.2.1 0 ≤ x.2.1 0 at h
  linarith

end StableMappingClass.Trace
