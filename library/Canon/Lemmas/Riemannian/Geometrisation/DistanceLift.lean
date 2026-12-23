/-
Distances in the source of a local immersion are bounded by those in the target.
-/
import Canon.Lemmas.Manifold.InverseDiffeomorph
import Mathlib.Geometry.Manifold.Riemannian.Basic

/-!
# Lifting short paths through an immersion

* `Manifold.ofReal_mul_riemannianEDist_le_of_lift`: let `f` be an injective `C¹` immersion of the
  open set `U` of `H` into `M` that multiplies lengths by at least `c` on a compact subset `K` of
  `U` containing the points at distance less than `R` from `p`. If the images of `p` and of
  `q ∈ U` have distance less than `c R`, then `c d(p, q) ≤ d(f p, f q)`.
-/

open Set Filter Bundle MeasureTheory Function
open scoped Manifold ContDiff Topology ENNReal

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {H M : Type*} [TopologicalSpace H] [ChartedSpace E H] [IsManifold 𝓘(ℝ, E) 1 H]
  [RiemannianBundle (fun x : H => TangentSpace 𝓘(ℝ, E) x)]
  [IsContinuousRiemannianBundle E (fun x : H => TangentSpace 𝓘(ℝ, E) x)]
  [TopologicalSpace M] [ChartedSpace E M] [T2Space M]
  [∀ x : M, ENorm (TangentSpace 𝓘(ℝ, E) x)]

omit [CompleteSpace E] in
/-- The points at Riemannian distance less than `R` from `p` form an open set. -/
theorem isOpen_setOf_riemannianEDist_lt (p : H) (R : ℝ≥0∞) :
    IsOpen {y : H | riemannianEDist 𝓘(ℝ, E) p y < R} := by
  refine isOpen_iff_mem_nhds.2 fun y (hy : riemannianEDist 𝓘(ℝ, E) p y < R) => ?_
  filter_upwards [eventually_riemannianEDist_lt 𝓘(ℝ, E) y (tsub_pos_of_lt hy)] with z hz
  calc riemannianEDist 𝓘(ℝ, E) p z ≤ riemannianEDist 𝓘(ℝ, E) p y + riemannianEDist 𝓘(ℝ, E) y z :=
        riemannianEDist_triangle
    _ < riemannianEDist 𝓘(ℝ, E) p y + (R - riemannianEDist 𝓘(ℝ, E) p y) :=
        ENNReal.add_lt_add_left hy.ne_top hz
    _ = R := add_tsub_cancel_of_le hy.le

/-- **Short paths lift through an immersion.** Let `f` be an injective `C¹` map with bijective
differential on the open set `U`, let the compact set `K ⊆ U` contain the points at distance less
than `R` from `p`, and let `f` multiply the norms of tangent vectors at points of `K` by at least
`c`. If `q ∈ U` and `d(f p, f q) < c R`, then `c d(p, q) ≤ d(f p, f q)`. -/
theorem ofReal_mul_riemannianEDist_le_of_lift {U K : Set H} (hU : IsOpen U) {f : H → M}
    (hf : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) 1 f U) (hinj : InjOn f U)
    (hd : ∀ x ∈ U, Bijective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f x))
    (hK : IsCompact K) (hKU : K ⊆ U) {p : H} {c : ℝ} (hc : 0 < c) {R : ℝ≥0∞}
    (hball : ∀ y, riemannianEDist 𝓘(ℝ, E) p y < R → y ∈ K)
    (hlow : ∀ x ∈ K, ∀ v : TangentSpace 𝓘(ℝ, E) x,
      ENNReal.ofReal c * ‖v‖ₑ ≤ ‖mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f x v‖ₑ)
    {q : H} (hq : q ∈ U)
    (hlt : riemannianEDist 𝓘(ℝ, E) (f p) (f q) < ENNReal.ofReal c * R) :
    ENNReal.ofReal c * riemannianEDist 𝓘(ℝ, E) p q ≤ riemannianEDist 𝓘(ℝ, E) (f p) (f q) := by
  have hc' : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.2 hc).ne'
  have hR : 0 < R := pos_iff_ne_zero.2 fun h => by simp [h] at hlt
  have hpK : p ∈ K := hball p (by rwa [riemannianEDist_self])
  -- the local inverse of `f` on `f '' U`
  have hfa : ∀ x ∈ U, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) 1 f x := fun x hx =>
    hf.contMDiffAt (hU.mem_nhds hx)
  have : Nonempty H := ⟨p⟩
  let e : OpenPartialHomeomorph H M :=
    OpenPartialHomeomorph.ofContinuousOpenRestrict (hinj.toPartialEquiv f U) hf.continuousOn
      (isOpenMap_iff_nhds_le.2 fun x => by
        rw [show (hinj.toPartialEquiv f U).source.domRestrict (hinj.toPartialEquiv f U) =
          f ∘ Subtype.val from rfl, ← Filter.map_map, map_nhds_subtype_val]
        have hx : 𝓝[(hinj.toPartialEquiv f U).source] (x : H) = 𝓝 (x : H) := hU.nhdsWithin_eq x.2
        rw [hx]
        exact (map_nhds_eq_of_bijective_mfderiv (hfa _ x.2) (hd _ x.2)).ge)
      hU
  have he : ⇑e = f := rfl
  have hes : e.source = U := rfl
  have hsymm : ∀ z ∈ e.target, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) 1 e.symm z := fun z hz =>
    e.contMDiffAt_symm_of_bijective_mfderiv hz one_ne_zero
      (he ▸ hfa _ (hes ▸ e.map_target hz)) (he ▸ hd _ (hes ▸ e.map_target hz))
  refine le_of_forall_lt fun r hr => lt_of_lt_of_le hr ?_
  refine le_of_forall_gt_imp_ge_of_dense fun L hL => ?_
  obtain ⟨γ, hγ0, hγ1, hγ, hγL⟩ :=
    exists_lt_of_riemannianEDist_lt (lt_min hlt hL)
  have hKe : f '' K ⊆ e.target := by
    rintro _ ⟨y, hy, rfl⟩
    exact he ▸ e.map_source (hes ▸ hKU hy)
  -- the lift of an initial piece that stays in `f '' K` is short
  have hlift : ∀ T ∈ Icc (0 : ℝ) 1, MapsTo γ (Icc 0 T) (f '' K) →
      ENNReal.ofReal c * riemannianEDist 𝓘(ℝ, E) p (e.symm (γ T)) ≤
        pathELength 𝓘(ℝ, E) γ 0 1 := by
    intro T hT hmaps
    have hσ : ContMDiffOn 𝓘(ℝ) 𝓘(ℝ, E) 1 (e.symm ∘ γ) (Icc 0 T) := fun t ht =>
      (hsymm _ (hKe (hmaps ht))).comp_contMDiffWithinAt t
        ((hγ t ⟨ht.1, ht.2.trans hT.2⟩).mono (Icc_subset_Icc le_rfl hT.2))
    have hσ0 : e.symm (γ 0) = p := by
      rw [hγ0, ← he]
      exact e.left_inv (hes ▸ hKU hpK)
    refine le_trans ?_ (pathELength_mono le_rfl hT.2)
    refine le_trans (mul_le_mul_right (riemannianEDist_le_pathELength hσ hσ0 rfl hT.1) _) ?_
    rw [pathELength_eq_lintegral_mfderiv_Ioo, pathELength_eq_lintegral_mfderiv_Ioo,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' measurableSet_Ioo fun t ht => ?_
    have htI : Icc 0 T ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
    have htT : t ∈ Icc 0 T := mem_of_mem_nhds htI
    have hmem : (e.symm ∘ γ) t ∈ K := by
      obtain ⟨y, hy, hyt⟩ := hmaps htT
      simp only [comp_apply, ← hyt, ← he, e.left_inv (hes ▸ hKU hy)]
      exact hy
    have hev : γ =ᶠ[𝓝 t] f ∘ (e.symm ∘ γ) := by
      filter_upwards [htI] with s hs
      exact ((congrFun he _).symm.trans (e.right_inv (hKe (hmaps hs)))).symm
    have hchain : mfderiv 𝓘(ℝ) 𝓘(ℝ, E) γ t =
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f ((e.symm ∘ γ) t)).comp
          (mfderiv 𝓘(ℝ) 𝓘(ℝ, E) (e.symm ∘ γ) t) :=
      hev.mfderiv_eq.trans (mfderiv_comp t ((hfa _ (hKU hmem)).mdifferentiableAt one_ne_zero)
        ((hσ.contMDiffAt htI).mdifferentiableAt one_ne_zero))
    have hpt : γ t = f ((e.symm ∘ γ) t) := hev.self_of_nhds
    have hnorm : ∀ x y : M, x = y → ∀ v : E,
        @enorm (TangentSpace 𝓘(ℝ, E) x) _ v = @enorm (TangentSpace 𝓘(ℝ, E) y) _ v := by
      rintro x _ rfl v
      rfl
    refine (hlow _ hmem _).trans_eq ?_
    refine Eq.trans ?_ (hnorm _ _ hpt.symm _)
    rw [hchain]
    rfl
  have hclosed : IsClosed (f '' K) :=
    (hK.image_of_continuousOn (hf.continuousOn.mono hKU)).isClosed
  have hγc : ContinuousOn γ (Icc 0 1) := hγ.continuousOn
  -- the whole path stays in `f '' K`
  have hall : Icc (0 : ℝ) 1 ⊆ {t | MapsTo γ (Icc 0 t) (f '' K)} := by
    refine IsClosed.Icc_subset_of_forall_mem_nhdsWithin ?_ ?_ ?_
    · refine isClosed_of_closure_subset fun t ht => ?_
      have htI : t ∈ Icc (0 : ℝ) 1 := closure_minimal inter_subset_right isClosed_Icc ht
      refine ⟨fun s hs => ?_, htI⟩
      rcases lt_or_eq_of_le hs.2 with hlt' | rfl
      · obtain ⟨t', ht't, ht'⟩ := mem_closure_iff_nhds.1 ht (Ioi s) (Ioi_mem_nhds hlt')
        exact ht'.1 ⟨hs.1, le_of_lt ht't⟩
      · have h0 : MapsTo γ ({t | MapsTo γ (Icc 0 t) (f '' K)} ∩ Icc 0 1) (f '' K) :=
          fun u hu => hu.1 ⟨hu.2.1, le_rfl⟩
        have hcw : ContinuousWithinAt γ ({t | MapsTo γ (Icc 0 t) (f '' K)} ∩ Icc 0 1) s :=
          (hγc s htI).mono inter_subset_right
        exact hclosed.closure_eq ▸ hcw.mem_closure ht h0
    · intro t ht
      rw [le_antisymm ht.2 ht.1, hγ0]
      exact mem_image_of_mem f hpK
    · intro t ht
      have htI : t ∈ Icc (0 : ℝ) 1 := Ico_subset_Icc_self ht.2
      have hsh : riemannianEDist 𝓘(ℝ, E) p (e.symm (γ t)) < R :=
        (ENNReal.mul_lt_mul_iff_right hc' ENNReal.ofReal_ne_top).1
          (lt_of_le_of_lt (hlift t htI ht.1) (hγL.trans_le (min_le_left _ _)))
      have hmem : γ t ∈ e.target := hKe (ht.1 ⟨htI.1, le_rfl⟩)
      have hV : e '' ({y | riemannianEDist 𝓘(ℝ, E) p y < R} ∩ e.source) ∈ 𝓝 (γ t) := by
        refine (e.isOpen_image_of_subset_source ((isOpen_setOf_riemannianEDist_lt p R).inter
          e.open_source) inter_subset_right).mem_nhds ⟨e.symm (γ t), ⟨hsh, e.map_target hmem⟩, ?_⟩
        exact e.right_inv hmem
      have hev : ∀ᶠ s in 𝓝[Icc 0 1] t, γ s ∈ f '' K :=
        (hγc t htI) |>.eventually_mem hV |>.mono fun s hs => by
          obtain ⟨y, hy, hys⟩ := hs
          exact ⟨y, hball y hy.1, hys⟩
      obtain ⟨ε, hε, hεs⟩ := Metric.mem_nhdsWithin_iff.1 hev
      filter_upwards [Ioo_mem_nhdsGT (lt_min (lt_add_of_pos_right t hε) ht.2.2)] with s hs
      intro u hu
      rcases le_or_gt u t with h | h
      · exact ht.1 ⟨hu.1, h⟩
      · refine hεs ⟨?_, hu.1, hu.2.trans (hs.2.le.trans (min_le_right _ _))⟩
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        constructor <;> linarith [hu.2, hs.2.trans_le (min_le_left (t + ε) 1)]
  have h1 := hlift 1 (right_mem_Icc.2 zero_le_one) (hall (right_mem_Icc.2 zero_le_one))
  rw [hγ1, ← he, e.left_inv (hes ▸ hq)] at h1
  exact h1.trans (hγL.le.trans (min_le_right _ _))

end Manifold
