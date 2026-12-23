/-
Motions that bring a small cube of a thickened surface close to the bottom, for the locality of
skein categories in Cooke, Excision of skein categories and factorisation homology.
-/
import Canon.Lemmas.RibbonGraph.Surface.BoxSqueeze
import Canon.Lemmas.RibbonGraph.Surface.Generic.Contraction
import Canon.Lemmas.RibbonGraph.Surface.Generic.OfDiagram
import Canon.Lemmas.RibbonGraph.Surface.LevelStack
import Canon.Lemmas.RibbonGraph.Surface.Slicing.Straighten
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Motions towards the collar

Three motions of `M × ℝ` together bring a small cube down into the collar at the bottom: a point
is moved horizontally off finitely many points of the surface, the coupons away from a closed set
are contracted almost to points, and a column over a small set of the surface is pushed down.

## Main definitions

* `RibbonGraphB.columnPush`: the push of a column.

## Main statements

* `RibbonGraphB.exists_horizontal_move`: the move of a point.
* `RibbonGraphB.SurfaceDiagram.exists_contraction_away`: the contraction.
* `RibbonGraphB.exists_mem_Ioo_deriv_ne_zero`: regular values of finitely many functions of a real
  variable are dense.
-/

open CategoryTheory MonoidalCategory Set Function Filter TopologicalSpace MeasureTheory
open scoped ContDiff Topology Manifold NNReal

universe v u

noncomputable section

namespace RibbonGraphB

/-- In every interval there is a common regular value of finitely many differentiable functions
of a real variable. -/
theorem exists_mem_Ioo_deriv_ne_zero {ι : Type*} [Finite ι] {f : ι → ℝ → ℝ}
    (hf : ∀ i, Differentiable ℝ (f i)) {a b : ℝ} (hab : a < b) :
    ∃ c ∈ Ioo a b, ∀ i s, f i s = c → deriv (f i) s ≠ 0 := by
  by_contra h
  push Not at h
  have h0 : volume (⋃ i, f i '' {s | deriv (f i) s = 0}) = 0 := measure_iUnion_null fun i =>
    addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume (f' := fun _ => 0)
      (fun s hs => by
        have h1 := ((hf i s).hasDerivAt).hasFDerivAt.hasFDerivWithinAt (s := {s | deriv (f i) s = 0})
        rw [show deriv (f i) s = 0 from hs] at h1
        simpa using h1)
      fun s _ => by simp
  have h1 : Ioo a b ⊆ ⋃ i, f i '' {s | deriv (f i) s = 0} := fun c hc => by
    obtain ⟨i, s, e, hs⟩ := h c hc
    exact mem_iUnion.2 ⟨i, s, hs, e⟩
  have h2 := measure_mono_null h1 h0
  rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at h2
  linarith

variable {M : Type*} [TopologicalSpace M]

/-- The push of the column over the points where `χ` is not zero: the height `h` over `p` is
squeezed towards `a` by the weight `w * t * χ p`, affinely between `a` and `b`. -/
def columnPush (r a b w : ℝ) (χ : M → ℝ) (t : ℝ) (x : M × ℝ) : M × ℝ :=
  (x.1, squeezeLine r a b a (w * t * χ x.1) x.2)

omit [TopologicalSpace M] in
/-- Outside the column the push fixes everything. -/
theorem columnPush_eq_self {r a b w t : ℝ} {χ : M → ℝ} {x : M × ℝ} (h : w * t * χ x.1 = 0) :
    columnPush r a b w χ t x = x :=
  Prod.ext rfl (by simp [columnPush, squeezeLine, h])

omit [TopologicalSpace M] in
/-- Above and below the column the push fixes everything. -/
theorem columnPush_eq_self_of_height {r a b w t : ℝ} {χ : M → ℝ} (hr : 0 < r) {x : M × ℝ}
    (h : x.2 ≤ a - r ∨ b + r ≤ x.2) : columnPush r a b w χ t x = x :=
  Prod.ext rfl (squeezeLine_eq_self hr h)

variable [ChartedSpace (ℝ × ℝ) M]

/-- The push of a column is smooth in the time and the point. -/
theorem contMDiff_columnPush (r a b w : ℝ) {χ : M → ℝ} (hχ : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) ∞ χ) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ))) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞
      (fun z : ℝ × M × ℝ => columnPush r a b w χ z.1 z.2) := by
  refine (contMDiff_fst.comp contMDiff_snd).prodMk ?_
  exact (contDiff_squeezeLine r a b a).contMDiff.comp (((((contDiff_const.mul
    contDiff_id).contMDiff).comp contMDiff_fst).smul (hχ.comp
      (contMDiff_fst.comp contMDiff_snd))).prodMk_space (contMDiff_snd.comp contMDiff_snd))

variable {r a b w t : ℝ} {χ : M → ℝ}

omit [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M] in
/-- The push of a column at a time in `[0, 1]` is injective. -/
theorem columnPush_injective (hr : 0 < r) (hab : a ≤ b) (hw : w ∈ Ico (0 : ℝ) 1)
    (ht : t ∈ Icc (0 : ℝ) 1) (hχ : ∀ p, χ p ∈ Icc (0 : ℝ) 1) :
    Injective (columnPush r a b w χ t : M × ℝ → M × ℝ) := by
  intro x y e
  have e1 : x.1 = y.1 := (congrArg Prod.fst e :)
  have e2 : squeezeLine r a b a (w * t * χ x.1) x.2 = squeezeLine r a b a (w * t * χ y.1) y.2 :=
    (congrArg Prod.snd e :)
  rw [← e1] at e2
  refine Prod.ext e1 ((strictMono_of_deriv_pos fun s => ?_).injective e2)
  exact deriv_squeezeLine_pos hr le_rfl hab (mul_nonneg (mul_nonneg hw.1 ht.1) (hχ _).1)
    (lt_of_le_of_lt (mul_le_of_le_one_right (mul_nonneg hw.1 ht.1) (hχ _).2)
      (lt_of_le_of_lt (mul_le_of_le_one_right hw.1 ht.2) hw.2))

/-- The differential of a push of a column is triangular. -/
theorem spaceMapDeriv_columnPush_basis (hχ : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) ∞ χ) (x : M × ℝ) :
    det3 (spaceMapDeriv (columnPush r a b w χ t) x (1, 0, 0))
      (spaceMapDeriv (columnPush r a b w χ t) x (0, 1, 0))
      (spaceMapDeriv (columnPush r a b w χ t) x (0, 0, 1)) =
    deriv (squeezeLine r a b a (w * t * χ x.1)) x.2 := by
  have hs : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞
      (columnPush r a b w χ t) :=
    (contMDiff_columnPush r a b w hχ).comp (contMDiff_const.prodMk contMDiff_id)
  have h1 : ∀ v : ℝ × ℝ × ℝ, (spaceMapDeriv (columnPush r a b w χ t) x v).1 = v.1 ∧
      (spaceMapDeriv (columnPush r a b w χ t) x v).2.1 = v.2.1 := fun v => by
    have h : mfderiv (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ × ℝ)
        (fun y => (columnPush r a b w χ t y).1) x = ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ :=
      (hasMFDerivAt_fst x).mfderiv
    exact ⟨(congrArg (fun L => (L ((v.1, v.2.1), v.2.2) : ℝ × ℝ).1) h :),
      (congrArg (fun L => (L ((v.1, v.2.1), v.2.2) : ℝ × ℝ).2) h :)⟩
  have hline : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ))
      (fun s : ℝ => (x.1, s)) x.2 :=
    (contMDiff_const.prodMk contMDiff_id).mdifferentiableAt (n := ∞) (by simp)
  have hl : spaceDeriv (fun s : ℝ => ((x.1, s) : M × ℝ)) x.2 1 = (0, 0, 1) := by
    unfold spaceDeriv
    rw [mfderiv_const]
    exact Prod.ext rfl (Prod.ext rfl (by simp))
  have h2 := spaceDeriv_comp_space (Θ := columnPush r a b w χ t) (g := fun s : ℝ => (x.1, s))
    (hs.mdifferentiableAt (by simp)) hline 1
  rw [hl, spaceMapCLM_apply] at h2
  have h3 : (spaceMapDeriv (columnPush r a b w χ t) x (0, 0, 1)).2.2 =
      deriv (squeezeLine r a b a (w * t * χ x.1)) x.2 := by
    rw [← fderiv_apply_one_eq_deriv]
    exact (congrArg (fun v : ℝ × ℝ × ℝ => v.2.2) h2).symm
  obtain ⟨a1, a2⟩ := h1 (1, 0, 0)
  obtain ⟨b1, b2⟩ := h1 (0, 1, 0)
  obtain ⟨c1, c2⟩ := h1 (0, 0, 1)
  simp only [det3, a1, a2, b1, b2, c1, c2, h3]
  ring

/-- Near a point where the weight is constant the push of a column keeps vectors upward. -/
theorem columnPush_upward (hr : 0 < r) (hab : a ≤ b) (hw : w ∈ Ico (0 : ℝ) 1)
    (ht : t ∈ Icc (0 : ℝ) 1) {x : M × ℝ} (hev : ∀ᶠ p in 𝓝 x.1, χ p = 1) {v : ℝ × ℝ × ℝ}
    (hv : 0 < v.2.2) : 0 < (spaceMapDeriv (columnPush r a b w χ t) x v).2.2 := by
  have hd : Differentiable ℝ (squeezeLine r a b a (w * t)) :=
    ((contDiff_squeezeLine r a b a).comp (contDiff_const.prodMk contDiff_id)).differentiable
      (by simp)
  have he : columnPush r a b w χ t =ᶠ[𝓝 x] fun y => (y.1, squeezeLine r a b a (w * t) y.2) := by
    filter_upwards [(continuous_fst.tendsto x).eventually hev] with y hy
    simp [columnPush, hy]
  rw [spaceMapDeriv_congr he, ← spaceMapCLM_apply, spaceMapCLM_height (hd _)]
  exact mul_pos (deriv_squeezeLine_pos hr le_rfl hab (mul_nonneg hw.1 ht.1)
    (lt_of_le_of_lt (mul_le_of_le_one_right hw.1 ht.2) hw.2)) hv

variable [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M] [T2Space M]

/-- **Moving a point horizontally off finitely many points** of the surface, inside a given
neighbourhood. -/
theorem exists_horizontal_move {I : Set (M × ℝ)} (hI : IsOpen I) {y : M × ℝ} (hy : y ∈ I)
    {s : Set M} (hs : s.Finite) :
    ∃ (G : ℝ → M × ℝ → M × ℝ) (K : Set (M × ℝ)), IsHorizontalMotion G K ∧ K ⊆ I ∧
      G 1 y ∈ I ∧ (G 1 y).1 ∉ s := by
  classical
  set e := chartAt (ℝ × ℝ) y.1 with he
  have hsrc : y.1 ∈ e.source := mem_chart_source _ _
  have hJ : IsOpen (e.target ×ˢ (univ : Set ℝ) ∩
      (fun z : (ℝ × ℝ) × ℝ => (e.symm z.1, z.2)) ⁻¹' I) :=
    ((e.continuousOn_symm.comp continuousOn_fst fun _ hz => hz.1).prodMk
      continuousOn_snd).isOpen_inter_preimage (e.open_target.prod isOpen_univ) hI
  obtain ⟨R, hR, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    (hJ.mem_nhds (x := (e y.1, y.2)) ⟨⟨e.map_source hsrc, trivial⟩, by
      show (e.symm (e y.1), y.2) ∈ I
      rwa [e.left_inv hsrc]⟩)
  rw [← closedBall_prod_same] at hsub
  let β : ContDiffBump y.2 := ⟨R / 2, R, half_pos hR, half_lt_self hR⟩
  let ψ : ContDiffBump (e y.1) := ⟨R / 2, R, half_pos hR, half_lt_self hR⟩
  obtain ⟨L, hL⟩ := (ψ.contDiff (n := 1)).lipschitzWith_of_hasCompactSupport
    ψ.hasCompactSupport one_ne_zero
  obtain ⟨κ, hκ, hκL, hκs⟩ : ∃ κ : ℝ, 0 < κ ∧ (L : ℝ) * κ ≤ 1 / 2 ∧
      e y.1 + (κ, 0) ∉ e '' (s ∩ e.source) := by
    have hf : ((fun κ : ℝ => e y.1 + (κ, 0)) ⁻¹' (e '' (s ∩ e.source))).Finite :=
      ((hs.inter_of_left _).image e).preimage fun _ _ _ _ h => by simpa using h
    obtain ⟨κ, hκ, hκn⟩ := ((Ioc_infinite (show (0 : ℝ) < 1 / (2 * ((L : ℝ) + 1)) by
      positivity)).sdiff hf).nonempty
    refine ⟨κ, hκ.1, ?_, hκn⟩
    have h1 := hκ.2
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith [hκ.1, L.2]
  set D : ℝ × ℝ × ℝ → ℝ × ℝ := fun z => (β z.1 * ψ z.2) • ((κ, 0) : ℝ × ℝ) with hD
  have hDs : ContDiff ℝ ∞ D :=
    ((β.contDiff.comp contDiff_fst).mul (ψ.contDiff.comp contDiff_snd)).smul contDiff_const
  have hD0 : ∀ z : ℝ × ℝ × ℝ,
      z.2 ∉ Metric.closedBall (e y.1) R ∨ R < |z.1 - y.2| → D z = 0 := by
    intro z hz
    rcases hz with h | h
    · simp [hD, ψ.zero_of_le_dist (not_le.1 (fun hle => h (Metric.mem_closedBall.2 hle))).le]
    · simp [hD, β.zero_of_le_dist (show R ≤ dist z.1 y.2 by rw [Real.dist_eq]; exact h.le)]
  have hκn : ‖((κ, 0) : ℝ × ℝ)‖ = κ := by simp [Prod.norm_def, abs_of_pos hκ, hκ.le]
  have hDL : ∀ h, LipschitzWith (1 / 2) fun u => D (h, u) := fun h =>
    LipschitzWith.of_dist_le_mul fun u u' => by
      show dist ((β h * ψ u) • ((κ, 0) : ℝ × ℝ)) ((β h * ψ u') • (κ, 0)) ≤ _
      rw [dist_eq_norm, ← sub_smul, norm_smul, hκn, ← mul_sub, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg β.nonneg]
      have h2 := hL.dist_le_mul u u'
      rw [Real.dist_eq] at h2
      calc β h * |ψ u - ψ u'| * κ ≤ 1 * ((L : ℝ) * dist u u') * κ := by
            gcongr
            exact β.le_one
        _ = ((L : ℝ) * κ) * dist u u' := by ring
        _ ≤ 1 / 2 * dist u u' := by gcongr
        _ = ((1 / 2 : ℝ≥0) : ℝ) * dist u u' := by simp
  have hRt : Metric.closedBall (e y.1) R ⊆ e.target := fun u hu =>
    (hsub (mk_mem_prod hu (Metric.mem_closedBall_self hR.le))).1.1
  obtain ⟨G, hG, hG1⟩ := exists_chart_motion y.1 hDs (l := y.2) (δ := R) hRt hD0 hDL
  have hKI : (e.symm '' Metric.closedBall (e y.1) R) ×ˢ Metric.closedBall y.2 R ⊆ I := by
    rintro ⟨_, h⟩ ⟨⟨u, hu, rfl⟩, hh⟩
    exact (hsub (mk_mem_prod hu hh)).2
  refine ⟨G, _, hG, hKI, hKI ?_, ?_⟩
  · rw [hG.apply_mem_iff]
    exact ⟨⟨e y.1, Metric.mem_closedBall_self hR.le, e.left_inv hsrc⟩,
      Metric.mem_closedBall_self hR.le⟩
  · intro h
    obtain ⟨h1, h2⟩ := hG1 y hsrc
    refine hκs ⟨(G 1 y).1, ⟨h, h1⟩, ?_⟩
    rw [h2]
    show e y.1 + (β y.2 * ψ (e y.1)) • ((κ, 0) : ℝ × ℝ) = _
    rw [β.one_of_mem_closedBall (Metric.mem_closedBall_self (half_pos hR).le),
      ψ.one_of_mem_closedBall (Metric.mem_closedBall_self (half_pos hR).le), one_mul, one_smul]

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {U : Opens M}
  {A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C}

/-- **Contracting the coupons away from a closed set.** When each coupon of a diagram lies in an
open set inside a closed set `K` or misses `K`, motions supported in one compact set away from `K`
bring the coupons that miss `K` as close as wanted to chosen points. -/
theorem SurfaceDiagram.exists_contraction_away (S : SurfaceDiagram U A B) {K I : Set (M × ℝ)}
    (hK : IsClosed K) (hI : IsOpen I) (hIK : I ⊆ K)
    (hS : ∀ c, (∀ q ∈ unitSquare, S.plaque c q ∈ I) ∨ ∀ q ∈ unitSquare, S.plaque c q ∉ K) :
    ∃ (Z : Set (M × ℝ)) (p : Fin S.graph.coupons → M × ℝ), IsCompact Z ∧
      Z ⊆ (U : Set M) ×ˢ Ioo 0 1 ∧ Disjoint Z K ∧
      ∀ L : Set (M × ℝ), IsClosed L → (∀ c, p c ∉ L) →
        ∃ G : ℝ → M × ℝ → M × ℝ,
          ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)))
            (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞ (fun z : ℝ × M × ℝ => G z.1 z.2) ∧
          (∀ x, G 0 x = x) ∧ (∀ s, ∀ x ∉ Z, G s x = x) ∧ (∀ s, Injective (G s)) ∧
          (∀ s x, 0 < det3 (spaceMapDeriv (G s) x (1, 0, 0)) (spaceMapDeriv (G s) x (0, 1, 0))
            (spaceMapDeriv (G s) x (0, 0, 1))) ∧
          ∀ c, (∀ q ∈ unitSquare, S.plaque c q ∉ K) → ∀ q ∈ unitSquare,
            (∀ s, 0 < (spaceMapDeriv (G s) (S.plaque c q)
              (spaceDeriv (S.plaque c) q (0, 1))).2.2) ∧ G 1 (S.plaque c q) ∉ L := by
  classical
  have h00 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  obtain ⟨Φ, Z₀, Cs, hΦ, hZ₀⟩ := S.isDiagramPath_const.exists_couponContraction
    (N := univ ×ˢ (Kᶜ ∪ I)) (isOpen_univ.prod (hK.isOpen_compl.union hI))
    fun t _ c q hq => ⟨trivial, (hS c).symm.imp (fun h => h q hq) fun h => h q hq⟩
  set Z : Set (M × ℝ) := Prod.mk (0 : ℝ) ⁻¹' Z₀ ∩ Iᶜ with hZ
  have hmem : ∀ {x}, ((0 : ℝ), x) ∈ Z₀ → x ∈ Kᶜ ∪ I := fun hx => (hZ₀ hx).1.2
  have hZK : Disjoint Z K := disjoint_left.2 fun x hx hxK =>
    ((hmem hx.1).resolve_left (not_not.2 hxK) : x ∈ I) |> hx.2
  have hZc : IsCompact Z := by
    refine IsCompact.of_isClosed_subset (hΦ.isCompact_Z.image continuous_snd)
      ((hΦ.isCompact_Z.isClosed.preimage (Continuous.prodMk_right 0)).inter hI.isClosed_compl) ?_
    exact fun x hx => ⟨(0, x), hx.1, rfl⟩
  have hΦs : ∀ e t, ContMDiff (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞
      (Φ e t) := fun e t => hΦ.smooth.comp (contMDiff_const.prodMk
    (contMDiff_const.prodMk contMDiff_id))
  -- the contraction does not cross `K`
  have hout : ∀ σ l, ∀ x ∉ K, Φ (σ, l) 0 x ∉ K := by
    intro σ l x hx
    by_cases hxZ : ((0 : ℝ), x) ∈ Z₀
    swap
    · rwa [hΦ.eq_of_notMem _ _ _ hxZ]
    have hc : IsPreconnected (range fun σ => Φ (σ, l) 0 x) :=
      isPreconnected_range (hΦ.smooth.continuous.comp ((continuous_id.prodMk
        continuous_const).prodMk (continuous_const.prodMk continuous_const)))
    have hsub := IsPreconnected.subset_left_of_subset_union (s := range fun σ : ℝ => Φ (σ, l) 0 x)
      hK.isOpen_compl hI
      (disjoint_compl_left.mono_right hIK)
      (range_subset_iff.2 fun σ => hmem (hΦ.mapsTo _ _ _ hxZ))
      ⟨x, ⟨0, hΦ.zero l 0 x⟩, hx⟩ hc
    exact hsub ⟨σ, rfl⟩
  refine ⟨Z, fun c => Φ (1, 0) 0 (S.plaque c (0, 0)), hZc, fun x hx => (hZ₀ hx.1).2.2, hZK,
    fun L hL hp => ?_⟩
  have hev : ∀ᶠ l in 𝓝[>] (0 : ℝ), ∀ c, ∀ q ∈ unitSquare, Φ (1, l) 0 (S.plaque c q) ∉ L := by
    refine nhdsWithin_le_nhds (Filter.eventually_all.2 fun c =>
      (isCompact_Icc.prod isCompact_Icc : IsCompact unitSquare)
        |>.eventually_forall_of_forall_eventually fun q hq => ?_)
    have hcont : Continuous fun z : ℝ × ℝ × ℝ => Φ (1, z.1) 0 (S.plaque c z.2) :=
      hΦ.smooth.continuous.comp ((continuous_const.prodMk continuous_fst).prodMk
        (continuous_const.prodMk ((S.contMDiff_plaque c).continuous.comp continuous_snd)))
    refine (hL.isOpen_compl.preimage hcont).mem_nhds ?_
    show Φ (1, 0) 0 (S.plaque c q) ∉ L
    rw [show Φ (1, 0) 0 (S.plaque c q) = Φ (1, 0) 0 (S.plaque c (0, 0)) from
      hΦ.plaque_point 0 h00 c q hq (0, 0) ⟨h00, h00⟩]
    exact hp c
  obtain ⟨l, hl, hl0⟩ := (hev.and self_mem_nhdsWithin).exists
  set G : ℝ → M × ℝ → M × ℝ := fun s x => if x ∈ K then x else Φ (s, l) 0 x with hG
  have hGK : ∀ s, ∀ x ∉ K, G s x = Φ (s, l) 0 x := fun s x hx => if_neg hx
  have hGZ : ∀ s, ∀ x ∉ Z, G s x = x := by
    intro s x hx
    by_cases hxK : x ∈ K
    · exact if_pos hxK
    · rw [hGK s x hxK]
      exact hΦ.eq_of_notMem _ _ _ fun h => hx ⟨h, fun hxI => hxK (hIK hxI)⟩
  have hsm : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)))
      (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞ (fun z : ℝ × M × ℝ => G z.1 z.2) := by
    intro z
    by_cases hz : z.2 ∈ Z
    · have h1 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)))
          (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞ (fun z : ℝ × M × ℝ => Φ (z.1, l) 0 z.2) :=
        hΦ.smooth.comp ((contMDiff_fst.prodMk_space contMDiff_const).prodMk
          (contMDiff_const.prodMk contMDiff_snd))
      exact h1.contMDiffAt.congr_of_eventuallyEq (eventually_of_mem
        ((hK.isOpen_compl.preimage continuous_snd).mem_nhds (disjoint_left.1 hZK hz))
        fun w hw => hGK _ _ hw)
    · exact contMDiffAt_snd.congr_of_eventuallyEq (eventually_of_mem
        ((hZc.isClosed.isOpen_compl.preimage continuous_snd).mem_nhds hz) fun w hw => hGZ _ _ hw)
  have hnear : ∀ s, ∀ x ∉ K, G s =ᶠ[𝓝 x] Φ (s, l) 0 := fun s x hx =>
    eventually_of_mem (hK.isOpen_compl.mem_nhds hx) fun w hw => hGK s w hw
  refine ⟨G, hsm, fun x => ?_, hGZ, fun s x y e => ?_, fun s x => ?_,
    fun c hc q hq => ⟨fun s => ?_, ?_⟩⟩
  · simp only [hG, hΦ.zero, ite_self]
  · by_cases hx : x ∈ K <;> by_cases hy : y ∈ K <;> simp only [hG, hx, hy, if_true, if_false] at e
    · exact e
    · exact absurd (e ▸ hx) (hout s l y hy)
    · exact absurd (e.symm ▸ hy) (hout s l x hx)
    · exact (hΦ.bijective s l 0 hl0).1.1 e
  · by_cases hx : x ∈ Z
    · rw [spaceMapDeriv_congr (hnear s x (disjoint_left.1 hZK hx)),
        spaceMapDeriv_congr (hnear s x (disjoint_left.1 hZK hx)),
        spaceMapDeriv_congr (hnear s x (disjoint_left.1 hZK hx))]
      exact (hΦ.bijective s l 0 hl0).2 x
    · have h : ∀ᶠ w in 𝓝 x, G s w = w :=
        eventually_of_mem (hZc.isClosed.isOpen_compl.mem_nhds hx) fun w hw => hGZ s w hw
      simp [spaceMapDeriv_of_eventually_eq_id h, det3]
  · rw [spaceMapDeriv_congr (hnear s _ (hc q hq)), ← spaceMapCLM_apply,
      ← spaceDeriv_comp_space ((hΦs _ _).mdifferentiableAt (by simp))
        ((S.contMDiff_plaque c).mdifferentiableAt (by simp))]
    exact hΦ.upward s l hl0 0 h00 c q hq
  · rw [hGK 1 _ (hc q hq)]
    exact hl c q hq

end RibbonGraphB

end
