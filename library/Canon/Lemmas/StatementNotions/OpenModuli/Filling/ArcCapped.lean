/-
Arcs of a capped surface and of the surface without half discs.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.ArcClass
import Canon.Lemmas.StatementNotions.OpenModuli.Capped.Push

/-!
# Arcs and caps

A capped surface slides off the half discs of radius `1` of its half plane charts, its free boundary
along the edges. So it has the same classes of arcs with their ends in the free boundary as the
surface without these half discs.

## Main results

* `StatementNotions.OpenModuli.CappedSurface.bijective_map_free`: the bijection.
-/

open Set Filter Function Topology
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace StatementNotions.OpenModuli

open OpenClosedTFT Manifold

namespace CappedSurface

/-- The half plane slides off the half disc of radius `1`, the edge outside of it along itself. -/
private theorem exists_slide :
    ∃ f : I × EuclideanHalfSpace 2 → EuclideanHalfSpace 2, Continuous f ∧ (∀ y, f (0, y) = y) ∧
      (∀ t y, 2 ≤ ‖y.1‖ → f (t, y) = y) ∧ (∀ t y, ‖y.1‖ ≤ ‖(f (t, y)).1‖) ∧
      (∀ y, ‖y.1‖ ≤ 1 → 1 < ‖(f (1, y)).1‖) ∧
      ∀ t y, y.1 0 = 0 → 1 ≤ ‖y.1‖ → (f (t, y)).1 0 = 0 := by
  -- the two velocities
  let c : EuclideanHalfSpace 2 → ℝ := fun y => max 0 (min 1 (2 - ‖y.1‖))
  let a : EuclideanHalfSpace 2 → ℝ := fun y => max 0 (1 - |y.1 1|)
  have hc : ∀ y, 0 ≤ c y := fun y => le_max_left _ _
  have ha : ∀ y, 0 ≤ a y := fun y => le_max_left _ _
  have hv : ∀ (t : I) y, 0 ≤ t * (2 * c y * a y) := fun t y =>
    mul_nonneg t.2.1 (mul_nonneg (mul_nonneg zero_le_two (hc y)) (ha y))
  let f : I × EuclideanHalfSpace 2 → EuclideanHalfSpace 2 := fun p =>
    ⟨!₂[p.2.1 0 + p.1 * (2 * c p.2 * a p.2), (1 + p.1 * c p.2) * p.2.1 1],
      add_nonneg p.2.2 (hv p.1 p.2)⟩
  have h0 : ∀ t y, (f (t, y)).1 0 = y.1 0 + t * (2 * c y * a y) := fun _ _ => rfl
  have h1 : ∀ t y, (f (t, y)).1 1 = (1 + t * c y) * y.1 1 := fun _ _ => rfl
  have hfix : ∀ (t : I) y, t * c y = 0 → f (t, y) = y := fun t y h => by
    apply Subtype.ext
    ext i
    fin_cases i
    · show (f (t, y)).1 0 = y.1 0
      rw [h0]
      linear_combination 2 * a y * h
    · show (f (t, y)).1 1 = y.1 1
      rw [h1]
      linear_combination y.1 1 * h
  refine ⟨f, ?_, fun y => hfix 0 y (zero_mul _), fun t y hy => hfix t y ?_, fun t y => ?_,
    fun y hy => ?_, fun t y hy hy1 => ?_⟩
  · have h : Continuous fun p : I × EuclideanHalfSpace 2 => p.2.1 :=
      continuous_subtype_val.comp continuous_snd
    refine Continuous.subtype_mk ?_ _
    fun_prop
  · have : c y = 0 := max_eq_left ((min_le_right _ _).trans (by linarith))
    rw [this, mul_zero]
  · refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [norm_sq_plane, norm_sq_plane, h0, h1]
    have h2 := hv t y
    have h3 : 0 ≤ y.1 0 := y.2
    have h4 : 0 ≤ t * c y := mul_nonneg t.2.1 (hc y)
    nlinarith [sq_nonneg (y.1 1), mul_nonneg h4 (sq_nonneg (y.1 1)), mul_nonneg h3 h2,
      mul_nonneg (mul_nonneg h4 h4) (sq_nonneg (y.1 1))]
  · have h2 : c y = 1 := by
      show max 0 (min 1 (2 - ‖y.1‖)) = 1
      rw [min_eq_left (by linarith), max_eq_right zero_le_one]
    have h3 : |y.1 1| ≤ 1 := (PiLp.norm_apply_le y.1 1).trans hy
    have h4 : a y = 1 - |y.1 1| := max_eq_right (sub_nonneg.2 h3)
    have h5 : 0 ≤ y.1 0 := y.2
    refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
    rw [norm_sq_plane, h0, h1, h2, h4, Icc.coe_one]
    nlinarith [sq_abs (y.1 1), sq_nonneg (2 * |y.1 1| - 1), mul_nonneg h5 (sub_nonneg.2 h3)]
  · have h2 : ‖y.1‖ ^ 2 = |y.1 1| ^ 2 := by
      rw [norm_sq_plane, hy, sq_abs]
      ring
    have h3 : 1 ≤ |y.1 1| := hy1.trans_eq ((sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).1 h2)
    have h4 : a y = 0 := max_eq_left (sub_nonpos.2 h3)
    rw [h0, hy, h4]
    ring

variable {ι : Type} (M : CappedSurface ι)

/-- The free boundary, read in a half plane chart. -/
theorem cap_mem_free {i : ι} {y : EuclideanHalfSpace 2} :
    M.cap i y ∈ M.free ↔ y.1 0 = 0 ∧ 1 ≤ ‖y.1‖ := by
  have h : M.cap i y ∈ (𝓡∂ 2).boundary M.carrier ↔ y.1 0 = 0 := by
    rw [← mem_preimage, (M.isLocalDiffeomorph_cap i).preimage_boundary (by simp),
      HalfSpace.mem_boundary_iff]
  refine (and_congr_left' h).trans (and_congr_right fun hy => ⟨fun h1 => not_lt.1 fun h2 => ?_,
    fun h1 k u hu hk => ?_⟩)
  · have h3 : |y.1 1| < 1 := (PiLp.norm_apply_le y.1 1).trans_lt h2
    refine h1 i (y.1 1) (abs_lt.1 h3) (congrArg _ (Subtype.ext ?_))
    ext k
    fin_cases k
    · exact hy.symm
    · rfl
  · obtain ⟨rfl, rfl⟩ :=
      Prod.ext_iff.1 (M.injective_caps (a₁ := (k, edgePoint u)) (a₂ := (i, y)) hk)
    refine (abs_lt.2 hu).not_ge ?_
    simpa [edgePoint_val, norm_smul] using h1

/-- The free boundary is closed. -/
theorem isClosed_free : IsClosed M.free := by
  have h : M.free = (𝓡∂ 2).boundary M.carrier ∩ (⋃ i, M.cap i '' {y | ‖y.1‖ < 1})ᶜ := by
    refine Subset.antisymm (fun x hx => ⟨hx.1, fun hc => ?_⟩) fun x hx => ⟨hx.1, fun i u hu h => ?_⟩
    · obtain ⟨i, y, hy, rfl⟩ := mem_iUnion.1 hc
      exact (M.cap_mem_free.1 hx).2.not_gt hy
    · refine hx.2 (mem_iUnion.2 ⟨i, edgePoint u, ?_, h⟩)
      show ‖(edgePoint u).1‖ < 1
      simpa [edgePoint_val, norm_smul] using abs_lt.2 hu
  rw [h]
  refine ((𝓡∂ 2).isClosed_boundary (M := M.carrier) (n := ∞) (by simp)).inter
    (isOpen_iUnion fun i => ?_).isClosed_compl
  exact (M.isLocalDiffeomorph_cap i).isLocalHomeomorph.isOpenMap _
    (isOpen_lt continuous_subtype_val.norm continuous_const)

/-- The free boundary has finitely many components. -/
theorem finite_connectedComponents_free [Finite ι] : Finite (ConnectedComponents M.free) := by
  obtain ⟨C⟩ := M.nonempty_collar
  have hz : (Manifold.halfLineMk 0 : EuclideanHalfSpace 1) = ⟨0, le_rfl⟩ :=
    Manifold.halfLine_ext (by
      rw [Manifold.halfLineCoord_mk_of_nonneg le_rfl]
      rfl)
  obtain ⟨φ, -⟩ := exists_freeBoundary_homeomorph C.isLocalDiffeomorph_collar C.injective_collar
    C.boundary_eq C.arcs fun i t => hz ▸ C.collar_arc i t
  have : Finite (ConnectedComponents C.base.carrier) := inferInstance
  have h1 := Finite.of_equiv _ C.arcs.windowEquiv
  have h2 := Finite.of_equiv _ C.arcs.boundaryArcs.componentsEquiv
  refine Finite.of_surjective φ.continuous.connectedComponentsMap fun c => ?_
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
  obtain ⟨y, rfl⟩ := φ.surjective x
  exact ⟨.mk y, rfl⟩

/-- A capped surface slides off the half discs of radius `1`, the free boundary along itself. -/
theorem exists_slide_opened [Finite ι] :
    ∃ F : C(I × M.carrier, M.carrier), (∀ x, F (0, x) = x) ∧
      (∀ t, ∀ x ∈ M.free, F (t, x) ∈ M.free) ∧ (∀ t, ∀ x ∈ M.opened, F (t, x) ∈ M.opened) ∧
      ∀ x, F (1, x) ∈ M.opened := by
  obtain ⟨f, hf, hf0, hf2, hfn, hf1, hfe⟩ := exists_slide
  let F : C(I × M.carrier, M.carrier) := ⟨_, M.continuous_collarConj_caps hf hf2⟩
  have hF : ∀ t i y, F (t, M.cap i y) = M.cap i (f (t, y)) := fun t i y =>
    collarConj_apply M.injective_caps _ (i, y)
  have hF' : ∀ t, ∀ x ∉ range M.caps, F (t, x) = x := fun t x hx => collarConj_of_notMem_range hx _
  refine ⟨F, fun x => ?_, fun t x hx => ?_, fun t x hx => ?_, fun x => ?_⟩ <;>
    obtain ⟨i, y, rfl⟩ | hx' := M.exists_cap_eq_or x
  · rw [hF, hf0]
  · exact hF' 0 x hx'
  · obtain ⟨h1, h2⟩ := M.cap_mem_free.1 hx
    rw [hF, cap_mem_free]
    exact ⟨hfe t y h1 h2, h2.trans (hfn t y)⟩
  · rwa [hF' t x hx']
  · rw [hF, cap_mem_opened_iff]
    exact ((M.cap_mem_opened_iff i y).1 hx).trans_le (hfn t y)
  · rwa [hF' t x hx']
  · rw [hF, cap_mem_opened_iff]
    rcases le_or_gt ‖y.1‖ 1 with hy | hy
    · exact hf1 y hy
    · exact hy.trans_le (hfn 1 y)
  · rw [hF' 1 x hx']
    exact M.mem_opened_of_notMem hx'

/-- The boundary of the surface without the half discs of radius `1` is free. -/
theorem mapsTo_free {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
    [IsManifold (𝓡∂ 2) ∞ S] {j : S → M.carrier} (hj : IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ j)
    (hjr : range j ⊆ M.opened) : MapsTo j ((𝓡∂ 2).boundary S) M.free := fun x hx => by
  rw [← hj.preimage_boundary (by simp)] at hx
  refine ⟨hx, fun i u hu h => ?_⟩
  have h1 : 1 < ‖(edgePoint u).1‖ := (M.cap_mem_opened_iff i _).1 (h ▸ hjr (mem_range_self x))
  refine (abs_lt.2 hu).not_gt ?_
  simpa [edgePoint_val, norm_smul] using h1

/-- **The classes of arcs** of a capped surface and of the surface without the half discs of radius
`1` are the same. -/
theorem bijective_map_free [Finite ι] {S : Type*} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] {j : C(S, M.carrier)}
    (hj : IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ j) (hji : Injective j) (hjr : range j = M.opened)
    (hjf : MapsTo j ((𝓡∂ 2).boundary S) M.free) : Bijective (ArcClass.map j hjf) := by
  obtain ⟨F, hF0, hFf, hFo, hF1⟩ := M.exists_slide_opened
  have he : IsOpenEmbedding j := hj.isLocalHomeomorph.isOpenEmbedding_of_injective hji
  -- the inverse of `j`
  let k : M.opened ≃ₜ S := (Homeomorph.setCongr hjr.symm).trans he.isEmbedding.toHomeomorph.symm
  have hk : ∀ x, j (k x) = x := fun x =>
    congrArg Subtype.val (he.isEmbedding.toHomeomorph.apply_symm_apply _)
  have hkb : ∀ x : M.opened, (x : M.carrier) ∈ M.free → k x ∈ (𝓡∂ 2).boundary S := fun x hx => by
    rw [← hj.preimage_boundary (by simp), mem_preimage, hk]
    exact hx.1
  let r : C(M.carrier, S) :=
    ⟨fun x => k ⟨F (1, x), hF1 x⟩, k.continuous.comp (by fun_prop)⟩
  have hr : MapsTo r M.free ((𝓡∂ 2).boundary S) := fun x hx => hkb _ (hFf 1 x hx)
  have hjo : ∀ x, j x ∈ M.opened := fun x => hjr ▸ mem_range_self x
  refine bijective_iff_has_inverse.2 ⟨ArcClass.map r hr, fun c => ?_, fun c => ?_⟩
  · rw [ArcClass.map_map]
    refine Eq.trans ?_ (ArcClass.map_id c)
    refine (ArcClass.map_eq_map_of_homotopy
      ⟨fun p => k ⟨F (p.1, j p.2), hFo _ _ (hjo p.2)⟩, k.continuous.comp (by fun_prop)⟩
      (fun x => hji ?_) (fun x => rfl) (fun t x hx => hkb _ (hFf t _ (hjf hx))) c).symm
    exact (hk _).trans (hF0 _)
  · rw [ArcClass.map_map]
    refine Eq.trans ?_ (ArcClass.map_id c)
    exact (ArcClass.map_eq_map_of_homotopy F hF0 (fun x => (hk ⟨F (1, x), hF1 x⟩).symm) hFf c).symm

end CappedSurface

end StatementNotions.OpenModuli
