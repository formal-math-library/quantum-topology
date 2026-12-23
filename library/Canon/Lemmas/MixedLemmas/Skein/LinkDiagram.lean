/-
The projection of a link of a surface without marked points.
-/
import Canon.Export.Skein.ShadowDiagram
import Canon.Lemmas.Skein.Fibred.ChartChange
import Canon.Lemmas.Skein.HalfPlaneDisc
import Canon.Lemmas.Skein.Relative.Push
import Canon.Lemmas.MixedLemmas.Skein.CrossingAxes
import Canon.Lemmas.MixedLemmas.Skein.ProjectedBands
import Canon.Skein.DiagramSkein.Statements.DrawnLink

/-!
# Projections and regular projections

On a surface without marked points the links drawn by a diagram are those made of flat annuli whose
centre lines have a regular projection with this diagram.

## Main results

* `MixedLemmas.Skein.isDiagramOf_iff_isLinkDiagramOver`: the projection of a system of flat annuli is
  its diagram in the sense of regular projections.
* `MixedLemmas.Skein.isDrawnBy_iff_isLinkDiagramOver`: the drawn links of a surface without marked
  points.
-/

open scoped Manifold ContDiff Topology
open Set _root_.Skein _root_.Skein.Fibred

noncomputable section

namespace MixedLemmas.Skein

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {o : Manifold.Orientation (𝓡∂ 2) F} {n : ℕ} {c : Fin n → ℝ × ℝ → F × ℝ}
  {D : SurfaceDiagram (∅ : Set F)}

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- Read in smooth coordinates of the surface, the projection of a flat annulus is an immersion. -/
theorem exists_hasFDerivAt_chart_fst (hc : IsBandFamily ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) c)
    (hf : ∀ i, IsFlatBand (𝓡∂ 2) (c i)) {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}
    (he : SurfaceDiagram.IsSmoothChart (𝓡 2) e) {i : Fin n} {s t : ℝ} (ht : |t| ≤ 1)
    (hs : (c i (s, t)).1 ∈ e.source) :
    ∃ L : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2), Function.Injective L ∧
      HasFDerivAt (fun q => e (c i q).1) L (s, t) := by
  have h1 := injective_mfderiv_fst_of_isFlatBand (hc.1 i) (hc.2.1 i) (hf i) s ht
  have hl := he.isLocalDiffeomorphAt hs
  have hd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) (fun q => (c i q).1) (s, t) :=
    mdifferentiableAt_fst.comp _ ((hc.1 i).mdifferentiable (by simp) _)
  have h2 : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (e ∘ fun q => (c i q).1) (s, t) _ :=
    HasMFDerivAt.comp (f := fun q => (c i q).1) _
      (hl.contMDiffAt.mdifferentiableAt (by simp)).hasMFDerivAt hd.hasMFDerivAt
  refine ⟨_, ?_, hasMFDerivAt_iff_hasFDerivAt.1 h2⟩
  exact (hl.mfderivToContinuousLinearEquiv (n := ∞) (by simp)).injective.comp h1

omit [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F] in
/-- The centre lines of a system of annuli. -/
theorem mem_relCoreSet_elim0 {x : F × ℝ} :
    x ∈ relCoreSet c (Fin.elim0 : Fin 0 → ℝ × ℝ → F × ℝ) ↔ ∃ i t, c i (t, 0) = x :=
  ⟨fun h => h.resolve_right fun ⟨j, _⟩ => j.elim0, Or.inl⟩

/-- Over a crossing of the diagram of a system of annuli there are fibre coordinates in which the
curves of the diagram are the axes, the upper strand on the first and the lower one on the
second. -/
theorem IsDiagramOf.exists_isFibreChart (hc : IsBandFamily ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) c)
    (hD : IsDiagramOf o D c Fin.elim0) {i j : Fin n} {s s' : ℝ} {x : F}
    (hi : (c i (s, 0)).1 = x) (hj : (c j (s', 0)).1 = x) (hlt : (c j (s', 0)).2 < (c i (s, 0)).2) :
    ∃ e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2)),
      IsFibreChart (thickenedOrientation o) Prod.fst e (fun q => (e.symm !₂[q 0, q 1], q 2)) ∧
        x ∈ e.source ∧ e x = 0 ∧ (∀ q ∈ e.source, (q ∈ D.carrier ↔ e q 0 = 0 ∨ e q 1 = 0)) ∧
        (∀ᶠ t in 𝓝 s, e (c i (t, 0)).1 1 = 0) ∧ ∀ᶠ t in 𝓝 s', e (c j (t, 0)).1 0 = 0 := by
  obtain ⟨e, he, hx, h0, ho, hax, -, h1, h2⟩ := hD.2.2.2.2 _ (mem_relCoreSet_elim0.2 ⟨i, s, rfl⟩) _
    (mem_relCoreSet_elim0.2 ⟨j, s', rfl⟩) (hi.trans hj.symm) hlt
  rw [SurfaceDiagram.image_inter_source_eq_iff] at hax
  rw [hi] at hx h0 ho
  obtain ⟨e', h, hx', hss, hval⟩ := MixedLemmas.Skein.exists_isFibreChart he hx h0 ho
    (ContinuousLinearEquiv.refl ℝ _) (zero_lt_one.trans_eq LinearMap.det_id.symm)
  have hval' : ∀ q ∈ e'.source, ∀ k, e' q k = 0 ↔ e q k = 0 := fun q hq k => by
    obtain ⟨r, hr, hq⟩ := hval q hq
    rw [hq]
    exact mul_eq_zero_iff_left hr.ne'
  have hcurve : ∀ {i s k}, (c i (s, 0)).1 = x →
      (∀ᶠ z in 𝓝[relCoreSet c Fin.elim0] c i (s, 0), e z.1 k = 0) →
      ∀ᶠ t in 𝓝 s, e' (c i (t, 0)).1 k = 0 := fun {i s k} hi h => by
    have hct : Continuous fun t : ℝ => c i (t, 0) :=
      (hc.1 i).continuous.comp (continuous_id.prodMk continuous_const)
    have h3 := (tendsto_nhdsWithin_iff.2 ⟨hct.tendsto s,
      .of_forall fun t => mem_relCoreSet_elim0.2 ⟨i, t, rfl⟩⟩).eventually h
    filter_upwards [h3, (continuous_fst.comp hct).continuousAt.eventually_mem
      (e'.open_source.mem_nhds (by rw [Function.comp_apply, hi]; exact hx'))] with t h3 ht
    exact (hval' _ ht k).2 h3
  refine ⟨e', h, hx', ?_, fun q hq => ?_, hcurve hi h1, hcurve hj h2⟩
  · ext k
    exact (hval' x hx' k).2 (by rw [h0]; rfl)
  · rw [hval' q hq, hval' q hq]
    exact hax q (hss hq)

/-- The projection of the centre lines is regular. -/
theorem IsDiagramOf.isRegularOver (hc : IsBandFamily ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) c)
    (hD : IsDiagramOf o D c Fin.elim0) :
    IsRegularOver (thickenedOrientation o) Prod.fst (fun i t => c i (t, 0)) univ := by
  have hfib := isSmoothlyFibred_of_isSectioned (isFibred_fst (I := 𝓡∂ 2) (by simp) o)
    isSectioned_fst
  have hcs := isCoreSystem_of_isBandFamily hc
  -- velocities
  have hv : ∀ e ψ, IsFibreChart (thickenedOrientation o) (Prod.fst : F × ℝ → F) e ψ → ∀ i s,
      (c i (s, 0)).1 ∈ e.source →
      HasDerivAt (fun t => e (c i (t, 0)).1) (deriv (fun t => e (c i (t, 0)).1) s) s ∧
        deriv (fun t => e (c i (t, 0)).1) s ≠ 0 := fun e ψ h i s hs => by
    obtain ⟨L, hL, hd⟩ := exists_hasFDerivAt_chart_fst hc hD.1 (hfib.2 e ψ h) (t := 0) (by simp) hs
    have h1 : HasDerivAt (fun t => e (c i (t, 0)).1) (L (1, 0)) s :=
      hd.comp_hasDerivAt (f := fun t => (t, (0 : ℝ))) s
        ((hasDerivAt_id s).prodMk (hasDerivAt_const s 0))
    rw [h1.deriv]
    refine ⟨h1, fun h2 => ?_⟩
    have h3 := hL (h2.trans (map_zero L).symm)
    exact one_ne_zero (congrArg Prod.fst h3)
  -- the heights of two points over one point
  have hne : ∀ i j s s', (c i (s, 0)).1 = (c j (s', 0)).1 → ¬ (i = j ∧ ∃ k : ℤ, s' = s + k) →
      (c j (s', 0)).2 < (c i (s, 0)).2 ∨ (c i (s, 0)).2 < (c j (s', 0)).2 :=
    fun i j s s' h hij => lt_or_gt_of_ne fun h2 => hij (hcs.2.2.2.1 i j s s' (Prod.ext h h2.symm))
  -- coordinates in which the two curves are the axes, in one order or the other
  have hax : ∀ i j s s' x, (c i (s, 0)).1 = x → (c j (s', 0)).1 = x →
      ¬ (i = j ∧ ∃ k : ℤ, s' = s + k) → ∃ e ψ, IsFibreChart (thickenedOrientation o) Prod.fst e ψ ∧
        x ∈ e.source ∧ e x = 0 ∧ (∀ q ∈ e.source, (q ∈ D.carrier ↔ e q 0 = 0 ∨ e q 1 = 0)) ∧
        ∃ k l : Fin 2, k ≠ l ∧ (deriv (fun t => e (c i (t, 0)).1) s) l = 0 ∧
          (deriv (fun t => e (c j (t, 0)).1) s') k = 0 := by
    intro i j s s' x hi hj hij
    have hz : ∀ e ψ, IsFibreChart (thickenedOrientation o) (Prod.fst : F × ℝ → F) e ψ →
        x ∈ e.source → ∀ i s (k : Fin 2), (c i (s, 0)).1 = x →
        (∀ᶠ t in 𝓝 s, e (c i (t, 0)).1 k = 0) → deriv (fun t => e (c i (t, 0)).1) s k = 0 :=
      fun e ψ h hx i s k hi h' => ((EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp_hasDerivAt s
        (hv e ψ h i s (hi.symm ▸ hx)).1).unique
          ((hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq h')
    rcases hne i j s s' (hi.trans hj.symm) hij with hlt | hlt
    · obtain ⟨e, h, hx, h0, hax, h1, h2⟩ := hD.exists_isFibreChart hc hi hj hlt
      exact ⟨e, _, h, hx, h0, hax, 0, 1, by simp, hz e _ h hx i s 1 hi h1, hz e _ h hx j s' 0 hj h2⟩
    · obtain ⟨e, h, hx, h0, hax, h1, h2⟩ := hD.exists_isFibreChart hc hj hi hlt
      exact ⟨e, _, h, hx, h0, hax, 1, 0, by simp, hz e _ h hx i s 0 hi h2, hz e _ h hx j s' 1 hj h1⟩
  have hzero : ∀ {k l : Fin 2} {v : EuclideanSpace ℝ (Fin 2)}, k ≠ l → v k = 0 → v l = 0 →
    v = 0 := by
    intro k l v hkl hk hl
    ext m
    fin_cases k <;> fin_cases l <;> fin_cases m <;> first | exact hk | exact hl |
      exact absurd rfl hkl
  -- transversality
  have htr : ∀ e ψ, IsFibreChart (thickenedOrientation o) (Prod.fst : F × ℝ → F) e ψ → ∀ i j s s',
      (c i (s, 0)).1 ∈ e.source → (c i (s, 0)).1 = (c j (s', 0)).1 →
      ¬ (i = j ∧ ∃ k : ℤ, s' = s + k) → LinearIndependent ℝ
        ![deriv (fun t => e (c i (t, 0)).1) s, deriv (fun t => e (c j (t, 0)).1) s'] := by
    intro e ψ h i j s s' hs h2 hij
    obtain ⟨e', ψ', h', hx', -, -, k, l, hkl, hl, hk⟩ := hax i j s s' _ rfl h2.symm hij
    obtain ⟨L, hL⟩ := h'.exists_linearEquiv_deriv h hx' hs
    rw [hL _ s (hcs.1 i).contMDiffAt (hcs.2.2.2.2 i s) rfl,
      hL _ s' (hcs.1 j).contMDiffAt (hcs.2.2.2.2 j s') h2.symm, LinearIndependent.pair_iff]
    have hvi := (hv e' ψ' h' i s hx').2
    have hvj := (hv e' ψ' h' j s' (h2 ▸ hx')).2
    intro a b hab
    rw [← map_smul, ← map_smul, ← map_add, map_eq_zero_iff L L.injective] at hab
    have h3 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v k) hab
    have h4 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v l) hab
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply] at h3 h4
    rw [hk, mul_zero, add_zero] at h3
    rw [hl, mul_zero, zero_add] at h4
    exact ⟨(mul_eq_zero.1 h3).resolve_right fun h => hvi (hzero hkl h hl),
      (mul_eq_zero.1 h4).resolve_right fun h => hvj (hzero hkl hk h)⟩
  refine ⟨fun e ψ h i s _ hs => (hv e ψ h i s hs).2, fun e ψ h i j s s' _ hs h2 hij =>
    htr e ψ h i j s s' hs h2 hij, fun i j m s s' s'' _ h1 h2 => ?_⟩
  -- no triple points
  by_contra hcon
  obtain ⟨hij, hcon⟩ := not_or.1 hcon
  obtain ⟨hjm, him⟩ := not_or.1 hcon
  obtain ⟨e, ψ, h, hx, h0, hcar, k, l, hkl, hl, hk⟩ := hax i j s s' _ rfl h1.symm hij
  have h3 : (c m (s'', 0)).1 = (c i (s, 0)).1 := (h1.trans h2).symm
  obtain ⟨hd, hvm⟩ := hv e ψ h m s'' (h3 ▸ hx)
  have hax := eventually_eq_zero_of_axes hd (by rw [h3, h0]) (by
    filter_upwards [((hcs.1 m).continuous.fst).continuousAt.eventually_mem
      (e.open_source.mem_nhds (h3.symm ▸ hx))] with t ht
    rw [← hcar _ ht, hD.2.2.2.1]
    exact ⟨_, mem_relCoreSet_elim0.2 ⟨m, t, rfl⟩, rfl⟩)
  have hz : ∀ k : Fin 2, (∀ᶠ t in 𝓝 s'', e (c m (t, 0)).1 k = 0) →
      deriv (fun t => e (c m (t, 0)).1) s'' k = 0 := fun k h' =>
    ((EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp_hasDerivAt s'' hd).unique
      ((hasDerivAt_const s'' (0 : ℝ)).congr_of_eventuallyEq h')
  have hdep : ∀ {k l : Fin 2} {v w : EuclideanSpace ℝ (Fin 2)}, k ≠ l → w ≠ 0 → v l = 0 → w l = 0 →
      ¬ LinearIndependent ℝ ![v, w] := by
    intro k l v w hkl hw hvl hwl h
    refine hw (hzero hkl (LinearIndependent.pair_iff.1 h (w k) (-v k) ?_).1 hwl)
    refine hzero hkl ?_ ?_
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hvl, hwl, mul_zero, add_zero]
  have hu : deriv (fun t => e (c m (t, 0)).1) s'' l = 0 ∨
      deriv (fun t => e (c m (t, 0)).1) s'' k = 0 := by
    have h01 : deriv (fun t => e (c m (t, 0)).1) s'' 0 = 0 ∨
        deriv (fun t => e (c m (t, 0)).1) s'' 1 = 0 :=
      or_iff_not_imp_left.2 fun h => hz 1 (hax.1 h)
    fin_cases k <;> fin_cases l <;> first | exact absurd rfl hkl | exact h01 | exact h01.symm
  rcases hu with hu | hu
  · exact hdep hkl hvm hl hu (htr e ψ h i m s s'' hx h3.symm him)
  · exact hdep hkl.symm hvm hk hu (htr e ψ h j m s' s'' (h1 ▸ hx) h2 hjm)

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- Near a point of a core system its curves run along the one branch through this point. -/
theorem eventually_exists_apply_eq [T2Space F] {k : Fin n → ℝ → F × ℝ}
    (hk : IsCoreSystem ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) k) (i : Fin n) {s : ℝ} {U : Set ℝ} (hU : U ∈ 𝓝 s) :
    ∀ᶠ z in 𝓝 (k i s), (∃ j t, k j t = z) → ∃ t ∈ U, k i t = z := by
  obtain ⟨V, hVU, hV, hs⟩ := mem_nhds_iff.1 hU
  set C : Set (F × ℝ) := ⋃ j, k j '' (Icc (s - 1 / 2) (s + 1 / 2) \ {t | j = i ∧ t ∈ V}) with hC
  have hCc : IsClosed C := isClosed_iUnion_of_finite fun j => by
    refine (IsCompact.image (isCompact_Icc.diff ?_) (hk.1 j).continuous).isClosed
    by_cases hj : j = i
    · simpa [hj] using hV
    · simp [hj]
  have hsC : k i s ∉ C := fun h => by
    obtain ⟨j, t, ⟨ht, htV⟩, h⟩ := mem_iUnion.1 h
    obtain ⟨rfl, m, rfl⟩ := hk.2.2.2.1 i j s t h.symm
    have hm : |(m : ℝ)| < 1 := by
      rw [abs_lt]
      constructor <;> linarith [ht.1, ht.2]
    have hm0 : m = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast hm)
    exact htV ⟨rfl, by simpa [hm0] using hs⟩
  filter_upwards [hCc.isOpen_compl.mem_nhds hsC] with z hz
  rintro ⟨j, t, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m : ℤ, t + m ∈ Icc (s - 1 / 2) (s + 1 / 2) :=
    ⟨round (s - t), by
      have := abs_le.1 (abs_sub_round (s - t))
      constructor <;> linarith [this.1, this.2]⟩
  by_contra h
  refine hz (mem_iUnion.2 ⟨j, t + m, ⟨hm, fun ⟨hj, hV'⟩ => h ⟨t + m, hVU hV', ?_⟩⟩,
    hk.apply_add_intCast j t m⟩)
  rw [← hj, hk.apply_add_intCast]

/-- The vertical charts of regular projections are the fibre charts. -/
theorem isVerticalChart_iff {p : F × ℝ → F} {oW : Manifold.Orientation ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))
    (F × ℝ)}
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}
    {ψ : EuclideanSpace ℝ (Fin 3) → F × ℝ} :
    Export.IsVerticalChart oW p e ψ ↔ IsFibreChart oW p e ψ :=
  ⟨fun ⟨h1, h2, h3, h4, h5, h6, h7⟩ => ⟨h1, h2, h3, h4, h5, h6, h7⟩,
    fun h => ⟨h.target_eq, h.contMDiff, h.preserves, h.injective, h.isInteriorPoint, h.proj,
      h.mem_range⟩⟩

/-- **The projection is the diagram of the link** in the sense of regular projections. -/
theorem isDiagramOf_iff_isLinkDiagramOver [T2Space F]
    (hc : IsBandFamily ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) c) (hf : ∀ i, IsFlatBand (𝓡∂ 2) (c i)) :
    IsDiagramOf o D c Fin.elim0 ↔
      Export.IsLinkDiagramOver (thickenedOrientation o) Prod.fst (fun i t => c i (t, 0)) D := by
  have hfib := isSmoothlyFibred_of_isSectioned (isFibred_fst (I := 𝓡∂ 2) (by simp) o)
    isSectioned_fst
  have hcs := isCoreSystem_of_isBandFamily hc
  have hvf : Export.IsVerticallyFibred (thickenedOrientation o) (Prod.fst : F × ℝ → F) := by
    simpa only [Export.IsVerticallyFibred, IsSmoothlyFibred, IsFibred,
      isVerticalChart_iff] using hfib
  have hreg : ∀ {p : F × ℝ → F}, Export.HasRegularShadows (thickenedOrientation o) p
      (fun i t => c i (t, 0)) ↔
        IsRegularOver (thickenedOrientation o) p (fun i t => c i (t, 0)) univ := by
    simp only [Export.HasRegularShadows, IsRegularOver, isVerticalChart_iff, mem_univ, true_implies,
      implies_true]
  have hcar : Prod.fst '' relCoreSet c (Fin.elim0 : Fin 0 → ℝ × ℝ → F × ℝ) =
      {y | ∃ i s, (c i (s, 0)).1 = y} := by
    ext y
    constructor
    · rintro ⟨_, hx, rfl⟩
      obtain ⟨i, t, rfl⟩ := mem_relCoreSet_elim0.1 hx
      exact ⟨i, t, rfl⟩
    · rintro ⟨i, t, rfl⟩
      exact ⟨_, mem_relCoreSet_elim0.2 ⟨i, t, rfl⟩, rfl⟩
  constructor
  · intro hD
    have hr := hD.isRegularOver hc
    refine ⟨hvf, hcs, hreg.2 hr, hD.2.2.2.1.trans hcar, fun e ψ h i j s s' hij hs hne hlt => ?_⟩
    obtain ⟨D₀, hD₀⟩ := exists_isShadowDiagram hfib hcs hr
    have key : ∀ i j s s', (c i (s, 0)).1 = (c j (s', 0)).1 → (c j (s', 0)).2 < (c i (s, 0)).2 →
        D.mark (c i (s, 0)).1 = D₀.mark (c i (s, 0)).1 := fun i j s s' hij hlt => by
      obtain ⟨e, he, hx, h0, ho, -, hm, h1, h2⟩ := hD.2.2.2.2 _
        (mem_relCoreSet_elim0.2 ⟨i, s, rfl⟩) _ (mem_relCoreSet_elim0.2 ⟨j, s', rfl⟩) hij hlt
      have hcurve : ∀ {i s k}, (∀ᶠ z in 𝓝[relCoreSet c Fin.elim0] c i (s, 0), e z.1 k = 0) →
          ∀ᶠ t in 𝓝 s, e (c i (t, 0)).1 k = 0 := fun {i s k} h =>
        (tendsto_nhdsWithin_iff.2 ⟨(hcs.1 i).continuous.tendsto s,
          .of_forall fun t => mem_relCoreSet_elim0.2 ⟨i, t, rfl⟩⟩).eventually h
      rw [hm]
      exact (mark_eq_of_axes hcs hr hD₀ he rfl hij.symm hlt hx h0 ho (hcurve h1) (hcurve h2)).symm
    have hm : D.mark (c i (s, 0)).1 = D₀.mark (c i (s, 0)).1 := by
      rcases lt_or_gt_of_ne fun h2 => hne (hcs.2.2.2.1 i j s s' (Prod.ext hij h2)) with h2 | h2
      · have h3 := key j i s' s hij.symm h2
        rw [← hij] at h3
        exact h3
      · exact key i j s s' hij h2
    rw [hm]
    exact hD₀.2 e ψ (isVerticalChart_iff.1 h) i j s s' hij hs hne hlt
  · rintro ⟨-, -, hr, hcar', hm⟩
    have hD : IsShadowDiagram (thickenedOrientation o) Prod.fst (fun i t => c i (t, 0)) D :=
      ⟨hcar', fun e ψ h => hm e ψ (isVerticalChart_iff.2 h)⟩
    refine ⟨hf, fun j => j.elim0, fun j => j.elim0, hcar'.trans hcar.symm,
      fun x hx y hy hxy hlt => ?_⟩
    obtain ⟨i, s, rfl⟩ := mem_relCoreSet_elim0.1 hx
    obtain ⟨j, s', rfl⟩ := mem_relCoreSet_elim0.1 hy
    obtain ⟨e, he, hx, h0, ho, hax, hmark, h1, h2⟩ := exists_axes hcs (hreg.1 hr) hD rfl
      hxy.symm hlt
    have hK : ∀ {i s k}, (∀ᶠ t in 𝓝 s, e (c i (t, 0)).1 k = 0) →
        ∀ᶠ z in 𝓝[relCoreSet c Fin.elim0] c i (s, 0), e z.1 k = 0 := fun {i s k} h => by
      rw [eventually_nhdsWithin_iff]
      filter_upwards [eventually_exists_apply_eq hcs i h] with z hz hzK
      obtain ⟨t, ht, rfl⟩ := hz (mem_relCoreSet_elim0.1 hzK)
      exact ht
    exact ⟨e, he, hx, h0, ho, (SurfaceDiagram.image_inter_source_eq_iff ..).2 hax, hmark,
      hK h1, hK h2⟩

/-- Without marked points a forward flow stands still. -/
theorem IsForwardFlow.apply_eq_of_empty {φ : ℝ → F → F} (h : IsForwardFlow o ∅ φ) (t : ℝ) (x : F) :
    φ t x = x := by
  obtain ⟨-, -, -, ψ, -, -, h, -⟩ := h
  exact h t x fun b => b.2.elim

/-- **Without marked points** the drawn links are those with flat annuli whose diagram, in the sense
of regular projections, is the given one. -/
theorem isDrawnBy_iff_isLinkDiagramOver [T2Space F] {L : MarkedLink (𝓡∂ 2) (∅ : Set F)} :
    IsDrawnBy o L D ↔ ∃ (n : ℕ) (c : Fin n → ℝ × ℝ → F × ℝ),
      IsBandFamily ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) c ∧ (∀ i, IsFlatBand (𝓡∂ 2) (c i)) ∧ L.1 = bandSet c ∧
        Export.IsLinkDiagramOver (thickenedOrientation o) Prod.fst (fun i t => c i (t, 0)) D := by
  constructor
  · rintro ⟨φ, η, n, m, c, a, hφ, hη, hp, hL, he, hD⟩
    obtain rfl : m = 0 := by
      by_contra h
      exact (he ⟨0, Nat.pos_of_ne_zero h⟩).1
    obtain rfl : a = Fin.elim0 := funext fun j => j.elim0
    have hpush : ∀ x, fibrePush φ η x = (x.1, x.2 - η x.1) := fun x => by
      rw [fibrePush, push, hφ.apply_eq_of_empty]
    have hcore := relCoreSet_comp (fibrePush φ η) c Fin.elim0
    have hf : ∀ i, IsFlatBand (𝓡∂ 2) (c i) := fun i => by
      have h := hD.1 i
      rwa [IsFlatBand, show (fun q => (fibrePush φ η (c i q)).1) = fun q => (c i q).1 from
        funext fun q => (congrArg Prod.fst (hpush (c i q)) :)] at h
    have hcont : Continuous (fibrePush φ η) := by
      rw [funext hpush]
      exact continuous_fst.prodMk (continuous_snd.sub (hη.continuous.comp continuous_fst))
    refine ⟨n, c, hp.1.1, hf, hL.trans (HalfPlaneBand.bandSystemSet_elim0_right c),
      (isDiagramOf_iff_isLinkDiagramOver hp.1.1 hf).1 ⟨hf, fun j => j.elim0, fun j => j.elim0, ?_,
        fun x hx y hy hxy hlt => ?_⟩⟩
    · rw [hD.2.2.2.1, hcore, image_image]
      exact image_congr fun x _ => (congrArg Prod.fst (hpush x) :)
    · obtain ⟨e, he, hx', h0, ho, hax, hm, h1, h2⟩ := hD.2.2.2.2 (fibrePush φ η x)
        (hcore ▸ mem_image_of_mem _ hx) (fibrePush φ η y) (hcore ▸ mem_image_of_mem _ hy)
        (by rwa [hpush, hpush]) (by rw [hpush, hpush, hxy]; exact sub_lt_sub_right hlt _)
      have hev : ∀ (z : F × ℝ) (k : Fin 2), (∀ᶠ w in 𝓝[relCoreSet (fun i p => fibrePush φ η (c i p))
          fun j p => fibrePush φ η ((Fin.elim0 : Fin 0 → ℝ × ℝ → F × ℝ) j p)] fibrePush φ η z,
            e w.1 k = 0) →
          ∀ᶠ w in 𝓝[relCoreSet c Fin.elim0] z, e w.1 k = 0 := fun z k h => by
        have h3 := (tendsto_nhdsWithin_iff.2 ⟨(hcont.tendsto z).mono_left nhdsWithin_le_nhds,
          eventually_nhdsWithin_of_forall fun w hw =>
            hcore.ge (mem_image_of_mem _ hw)⟩).eventually h
        simpa only [hpush] using h3
      have h3 := hev x 1 h1
      have h4 := hev y 0 h2
      rw [hpush] at hx' h0 ho hm
      exact ⟨e, he, hx', h0, ho, hax, hm, h3, h4⟩
  · rintro ⟨n, c, hc, hf, hL, hD⟩
    refine ⟨fun _ x => x, fun _ => 0, n, 0, c, Fin.elim0, ⟨contMDiff_snd, fun _ => rfl,
      fun _ _ _ => rfl, fun b => b.2.elim, fun b => b.2.elim, fun b => b.2.elim, fun _ _ _ => rfl,
      fun b => b.2.elim⟩, contMDiff_const, hc.isMarkedLinkParam,
      hL.trans (HalfPlaneBand.bandSystemSet_elim0_right c).symm, fun j => j.elim0, ?_⟩
    have h1 : ∀ x : F × ℝ, fibrePush (fun _ x => x) (fun _ => 0) x = x := fun x =>
      Prod.ext rfl (sub_zero _)
    have h2 : (fun (j : Fin 0) (p : ℝ × ℝ) => (Fin.elim0 j : F × ℝ)) = Fin.elim0 :=
      funext fun j => j.elim0
    simp only [h1]
    exact (isDiagramOf_iff_isLinkDiagramOver hc hf).2 hD

end MixedLemmas.Skein
