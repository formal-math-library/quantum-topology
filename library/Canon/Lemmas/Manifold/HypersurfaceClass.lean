/-
Hypersurfaces give homomorphisms on the first homology group.
-/
import Canon.Lemmas.Manifold.HypersurfaceJoin
import Canon.Lemmas.Manifold.SmoothLoopRepresentative
import Canon.Lemmas.Published5.Coincidence.Generic
import Canon.Lemmas.SingularHomology.LoopValues
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.SmoothedFamily

/-!
# The homomorphism of a hypersurface

Let `g` be a proper map of an oriented manifold without boundary to an oriented manifold `N` of one
dimension more.  The number of points of closed curves on `g` is given by a homomorphism on the
first homology group of `N`.

## Main result

* `Manifold.exists_hom_loopCount`: the homomorphism.
-/

open Module Set Function Filter AlgebraicTopology
open scoped Manifold ContDiff Real Topology

noncomputable section

namespace Manifold

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB} [IB.Boundaryless]
  {S : Type*} [TopologicalSpace S] [ChartedSpace HB S] [IsManifold IB ∞ S] [T2Space S]
  {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  {HN : Type*} [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN} [IN.Boundaryless]
  {N : Type} [TopologicalSpace N] [ChartedSpace HN N] [IsManifold IN ∞ N] [T2Space N]
  {g : S → N} {G : Type*} [AddCommGroup G] {κ : S → G} {c : C(Circle, N)} {v v' : ℝ → N}

variable (IN c v) in
/-- The smooth closed curve `v` of period one is freely homotopic to `c`. -/
structure IsCurveOf : Prop where
  contMDiff : ContMDiff 𝓘(ℝ, ℝ) IN ∞ v
  add_one : ∀ θ, v (θ + 1) = v θ
  homotopic : ∃ ℓ : C(Circle, N), (∀ θ, ℓ (unitExp θ) = v θ) ∧ c.Homotopic ℓ

omit [IN.Boundaryless] [T2Space N] in
/-- Homotopic smooth closed curves are joined by a smooth homotopy. -/
theorem IsCurveOf.exists_homotopy (h : IsCurveOf IN c v) (h' : IsCurveOf IN c v') :
    ∃ H : ℝ × ℝ → N, ContMDiff 𝓘(ℝ, ℝ × ℝ) IN ∞ H ∧ (∀ t θ, H (t, θ + 1) = H (t, θ)) ∧
      (∀ θ, H (0, θ) = v θ) ∧ ∀ θ, H (1, θ) = v' θ := by
  obtain ⟨ℓ, hℓ, hc⟩ := h.homotopic
  obtain ⟨ℓ', hℓ', hc'⟩ := h'.homotopic
  obtain ⟨K⟩ := hc.symm.trans hc'
  have hexp : Continuous unitExp := contMDiff_unitExp.continuous
  let f : C(ℝ × ℝ, N) := ⟨fun p => K (projIcc 0 1 zero_le_one (2 * p.1 - 1 / 2), unitExp p.2),
    K.continuous.comp ((continuous_projIcc.comp (by fun_prop)).prodMk
      (hexp.comp continuous_snd))⟩
  have hf₀ : ∀ p : ℝ × ℝ, p.1 ≤ 1 / 4 → f p = v p.2 := fun p hp => by
    refine Eq.trans ?_ (hℓ p.2)
    show K (projIcc 0 1 _ _, _) = _
    rw [projIcc_of_le_left _ (by linarith)]
    exact K.apply_zero _
  have hf₁ : ∀ p : ℝ × ℝ, 3 / 4 ≤ p.1 → f p = v' p.2 := fun p hp => by
    refine Eq.trans ?_ (hℓ' p.2)
    show K (projIcc 0 1 _ _, _) = _
    rw [projIcc_of_right_le _ (by linarith)]
    exact K.apply_one _
  have hper : ∀ θ, unitExp (θ + 1) = unitExp θ := fun θ =>
    Circle.exp_eq_exp.2 ⟨1, by push_cast; ring⟩
  obtain ⟨H, hH, hHper, hHf⟩ := Canon.Skein.exists_smoothed_family (I := IN) f
    (fun s t => congrArg (fun z => K (projIcc 0 1 zero_le_one (2 * s - 1 / 2), z)) (hper t))
    fun p hp => by
      rw [mem_Icc, not_and_or, not_le, not_le] at hp
      rcases hp with hp | hp
      · refine ((h.contMDiff.comp contDiff_snd.contMDiff) p).congr_of_eventuallyEq ?_
        filter_upwards [(continuous_fst.tendsto p).eventually
          (eventually_lt_nhds (show p.1 < 1 / 4 by linarith))] with q hq using hf₀ q hq.le
      · refine ((h'.contMDiff.comp contDiff_snd.contMDiff) p).congr_of_eventuallyEq ?_
        filter_upwards [(continuous_fst.tendsto p).eventually
          (eventually_gt_nhds (show 3 / 4 < p.1 by linarith))] with q hq using hf₁ q hq.le
  refine ⟨H, hH, hHper, fun θ => ?_, fun θ => ?_⟩
  · exact (hHf (0, θ) fun h => by norm_num at h).trans (hf₀ _ (by norm_num))
  · exact (hHf (1, θ) fun h => by norm_num at h).trans (hf₁ _ (by norm_num))

omit [FiniteDimensional ℝ EN] [IsManifold IN ∞ N] [IN.Boundaryless] [T2Space N] in
/-- A closed curve that is moved along with its manifold stays in its class. -/
theorem IsCurveOf.moved (h : IsCurveOf IN c v) {Ψ : ℝ × N → N}
    (hΨ : ContMDiff (𝓘(ℝ, ℝ).prod IN) IN ∞ Ψ) (h0 : ∀ x, Ψ (0, x) = x) :
    IsCurveOf IN c fun θ => Ψ (1, v θ) := by
  obtain ⟨ℓ, hℓ, hc⟩ := h.homotopic
  refine ⟨hΨ.comp (contMDiff_const.prodMk h.contMDiff), fun θ => by rw [h.add_one],
    ⟨fun z => Ψ (1, ℓ z), hΨ.continuous.comp (continuous_const.prodMk ℓ.continuous)⟩,
    fun θ => congrArg (fun x => Ψ (1, x)) (hℓ θ), hc.trans ⟨⟨⟨fun p => Ψ (p.1, ℓ p.2),
      hΨ.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk
        (ℓ.continuous.comp continuous_snd))⟩, fun z => h0 _, fun z => rfl⟩⟩⟩

/-- **General position**: an isotopy with compact support makes a closed curve transverse to a
proper map. -/
theorem exists_isotopy_transverse_curve (oS : Orientation IB S) (oN : Orientation IN N)
    (hdim : 1 + finrank ℝ EB = finrank ℝ EN) (hg : ContMDiff IB IN ∞ g) (hgp : IsProperMap g)
    (hv : ContMDiff 𝓘(ℝ, ℝ) IN ∞ v) (hper : ∀ θ, v (θ + 1) = v θ) :
    ∃ ψ : ℝ → N ≃ₘ⟮IN, IN⟯ N, IsCompactlySupportedIsotopy IN ψ ∧
      Transverse 𝓘(ℝ, ℝ) IB IN (fun θ => ψ 1 (v θ)) g := by
  have hs : ContMDiff (𝓡 1) IN ∞ (unitDescent v) := by
    have h : ContMDiff 𝓘(ℝ, ℝ × ℝ) IN ∞ fun q : ℝ × ℝ => v q.2 := hv.comp contDiff_snd.contMDiff
    exact (contMDiff_unitDescent h fun _ => hper).comp
      (contMDiff_const (c := (0 : ℝ)) |>.prodMk contMDiff_id)
  have hc : IsCompact {p : Circle × S | unitDescent v p.1 = g p.2} :=
    (isCompact_univ.prod
      (hgp.isCompact_preimage (isCompact_range hs.continuous))).of_isClosed_subset
      (isClosed_eq (hs.continuous.comp continuous_fst) (hg.continuous.comp continuous_snd))
      fun p hp => ⟨trivial, p.1, hp⟩
  obtain ⟨ψ, hψ, hψt, -⟩ := Published5.exists_isotopy_transverse
    Surface.circleOrientation oS oN (by rw [finrank_euclideanSpace_fin, hdim])
    hs hg hs.continuous.isProperMap hgp hc
  refine ⟨ψ, hψ, ?_⟩
  have hd : unitDescent (fun θ => ψ 1 (v θ)) = ψ 1 ∘ unitDescent v := funext fun z => by
    obtain ⟨θ, -, rfl⟩ := bijOn_unitExp.surjOn (mem_univ z)
    exact (congrFun (unitDescent_comp_unitExp fun θ => congrArg (ψ 1) (hper θ)) θ).trans
      (congrArg (ψ 1) (congrFun (unitDescent_comp_unitExp hper) θ).symm)
  have hψ1 : ContMDiff IN IN ∞ (ψ 1) := (ψ 1).contMDiff
  refine (transverse_unitDescent_iff (hd ▸ (hψ1.comp hs).mdifferentiable (by simp))
    fun θ => congrArg (ψ 1) (hper θ)).1 ?_
  rwa [hd]

/-- **General position**: a motion of the manifold makes a closed curve transverse to a proper
map. -/
theorem exists_motion_transverse (oS : Orientation IB S) (oN : Orientation IN N)
    (hdim : 1 + finrank ℝ EB = finrank ℝ EN) (hg : ContMDiff IB IN ∞ g) (hgp : IsProperMap g)
    (hv : ContMDiff 𝓘(ℝ, ℝ) IN ∞ v) (hper : ∀ θ, v (θ + 1) = v θ) :
    ∃ Ψ : ℝ × N → N, ContMDiff (𝓘(ℝ, ℝ).prod IN) IN ∞ Ψ ∧ (∀ x, Ψ (0, x) = x) ∧
      Transverse 𝓘(ℝ, ℝ) IB IN (fun θ => Ψ (1, v θ)) g := by
  obtain ⟨ψ, ⟨hψ, hψ0, -⟩, ht⟩ := exists_isotopy_transverse_curve oS oN hdim hg hgp hv hper
  exact ⟨fun p => ψ p.1 p.2, hψ, fun x => by simp only [hψ0]; rfl, ht⟩

omit [FiniteDimensional ℝ EN] [IsManifold IN ∞ N] [IN.Boundaryless] [T2Space N] in
/-- The closed curve of a smooth path that rests at its ends. -/
theorem isCurveOf_looped {f : ℝ → N} {x : N} {ε : ℝ} (hf : ContMDiff 𝓘(ℝ, ℝ) IN ∞ f) (hε : 0 < ε)
    (h0 : ∀ t ≤ ε, f t = x) (h1 : ∀ t, 1 - ε ≤ t → f t = x) {γ δ : Path x x}
    (hδ : ∀ t : unitInterval, δ t = f t) (h : δ.Homotopic γ)
    (hc : ∀ t : unitInterval, c (Circle.exp (2 * π * t)) = γ t) : IsCurveOf IN c (looped f) := by
  have hs := contMDiff_looped hf hε h0 h1
  have hcont : Continuous (unitDescent (looped f)) := by
    have h : ContMDiff 𝓘(ℝ, ℝ × ℝ) IN ∞ fun q : ℝ × ℝ => looped f q.2 :=
      hs.comp contDiff_snd.contMDiff
    exact ((contMDiff_unitDescent h fun _ => looped_add_one f).comp
      (contMDiff_const (c := (0 : ℝ)) |>.prodMk contMDiff_id)).continuous
  have hu (θ : ℝ) : unitDescent (looped f) (unitExp θ) = looped f θ :=
    congrFun (unitDescent_comp_unitExp (looped_add_one f)) θ
  refine ⟨hs, looped_add_one f, ⟨_, hcont⟩, hu, ?_⟩
  refine FundamentalGroup.homotopic_of_path_homotopic h.symm hc fun t => (hu t).trans ?_
  rw [hδ, looped]
  rcases eq_or_lt_of_le t.2.2 with ht | ht
  · rw [ht, Int.fract_one, h0 0 hε.le, h1 1 (by linarith)]
  · rw [Int.fract_eq_self.2 ⟨t.2.1, ht⟩]

/-- **The number of points on a hypersurface is a homomorphism** on the first homology group. -/
theorem exists_hom_loopCount (oS : Orientation IB S) (oN : Orientation IN N)
    (hdim : 1 + finrank ℝ EB = finrank ℝ EN) (hg : ContMDiff IB IN ∞ g) (hgp : IsProperMap g)
    (hκ : IsLocallyConstant κ) :
    ∃ K : (singularChainComplexB ℤ N).homology 1 →+ G, ∀ (c : C(Circle, N)) (v : ℝ → N),
      IsCurveOf IN c v → Transverse 𝓘(ℝ, ℝ) IB IN v g →
      K (cycleClass ℤ (singularChainComplexB ℤ N) 1
        ((singularChainLinearEquivFinsupp ℤ N 1).symm (loopChain c))) = loopCount g κ oS oN v := by
  have huniq {c : C(Circle, N)} {v v' : ℝ → N} (h : IsCurveOf IN c v) (h' : IsCurveOf IN c v')
      (ht : Transverse 𝓘(ℝ, ℝ) IB IN v g) (ht' : Transverse 𝓘(ℝ, ℝ) IB IN v' g) :
      loopCount g κ oS oN v = loopCount g κ oS oN v' := by
    obtain ⟨H, hH, hper, h0, h1⟩ := h.exists_homotopy h'
    obtain rfl : (fun θ => H (0, θ)) = v := funext h0
    obtain rfl : (fun θ => H (1, θ)) = v' := funext h1
    exact loopCount_eq_of_homotopy oS oN hdim hH hper hg hgp hκ ht ht'
  have hflat {x : N} (γ : Path x x) := exists_contMDiff_path_homotopic (I := IN) γ
  have hex (c : C(Circle, N)) : ∃ v, IsCurveOf IN c v ∧ Transverse 𝓘(ℝ, ℝ) IB IN v g := by
    obtain ⟨f, δ, hf, ⟨ε, hε, h0, h1⟩, hδ, h⟩ := hflat (FundamentalGroup.circleLoop c)
    have hc := isCurveOf_looped hf hε h0 h1 hδ h fun t => rfl
    obtain ⟨Ψ, hΨ, hΨ0, ht⟩ := exists_motion_transverse oS oN hdim hg hgp hc.contMDiff hc.add_one
    exact ⟨_, hc.moved hΨ hΨ0, ht⟩
  choose V hV hVt using hex
  obtain ⟨K, hK⟩ := exists_hom_of_loopValues (fun c => loopCount g κ oS oN (V c))
    (fun c c' h => huniq (c := c) (hV c) ⟨(hV c').contMDiff, (hV c').add_one, by
      obtain ⟨ℓ, hℓ, h'⟩ := (hV c').homotopic
      exact ⟨ℓ, hℓ, h.trans h'⟩⟩ (hVt c) (hVt c')) fun x p q c d e hc hd he => by
    obtain ⟨f, δ, hf, ⟨ε, hε, f0, f1⟩, hδ, hp⟩ := hflat p
    obtain ⟨h, η, hh, ⟨ε', hε', h0, h1⟩, hη, hq⟩ := hflat q
    -- one time of rest for both
    let r := min ε (min ε' (1 / 2))
    have hr : 0 < r := lt_min hε (lt_min hε' (by norm_num))
    have r1 : r ≤ ε := min_le_left _ _
    have r2 : r ≤ ε' := (min_le_right _ _).trans (min_le_left _ _)
    have r3 : r ≤ 1 / 2 := (min_le_right _ _).trans (min_le_right _ _)
    have f0' : ∀ t ≤ r, f t = x := fun t ht => f0 t (ht.trans r1)
    have f1' : ∀ t, 1 - r ≤ t → f t = x := fun t ht => f1 t (by linarith)
    have h0' : ∀ t ≤ r, h t = x := fun t ht => h0 t (ht.trans r2)
    have h1' : ∀ t, 1 - r ≤ t → h t = x := fun t ht => h1 t (by linarith)
    have hk := contMDiff_joinCurves hf hh hr hr f1' h0'
    have cf := isCurveOf_looped hf hr f0' f1' hδ hp hc
    have ch := isCurveOf_looped hh hr h0' h1' hη hq hd
    have ck : IsCurveOf IN e (looped (joinCurves f h)) := by
      refine isCurveOf_looped hk (x := x) (ε := r / 2) (by linarith) (fun t ht => ?_)
        (fun t ht => ?_) (δ := δ.trans η) (fun t => ?_) (hp.hcomp hq) he
      · rw [joinCurves, if_pos (by linarith)]
        exact f0' _ (by linarith)
      · rw [joinCurves, if_neg (by linarith)]
        exact h1' _ (by linarith)
      · rw [Path.trans_apply, joinCurves]
        split_ifs
        · exact hδ _
        · exact hη _
    obtain ⟨Ψ, hΨ, hΨ0, ht⟩ := exists_motion_transverse oS oN hdim hg hgp ck.contMDiff ck.add_one
    have hΨ1 : ContMDiff IN IN ∞ fun y => Ψ (1, y) :=
      hΨ.comp (contMDiff_const.prodMk contMDiff_id)
    have hj : (fun θ => Ψ (1, looped (joinCurves f h) θ)) =
        looped (joinCurves (fun t => Ψ (1, f t)) fun t => Ψ (1, h t)) := funext fun θ =>
      apply_ite (fun y => Ψ (1, y)) _ _ _
    rw [hj] at ht
    obtain ⟨tf, th, hsum⟩ := loopCount_joinCurves (κ := κ) (x := Ψ (1, x)) oS oN hdim hg hgp
      (hΨ1.comp hf) (hΨ1.comp hh) hr (fun t ht => congrArg (fun y => Ψ (1, y)) (f0' t ht))
      (fun t ht => congrArg (fun y => Ψ (1, y)) (f1' t ht))
      (fun t ht => congrArg (fun y => Ψ (1, y)) (h0' t ht))
      (fun t ht => congrArg (fun y => Ψ (1, y)) (h1' t ht)) ht
    refine (huniq (hV e) (hj ▸ ck.moved hΨ hΨ0) (hVt e) ht).trans (hsum.trans ?_)
    exact congrArg₂ (· + ·) (huniq (cf.moved hΨ hΨ0) (hV c) tf (hVt c))
      (huniq (ch.moved hΨ hΨ0) (hV d) th (hVt d))
  exact ⟨K, fun c v h ht => (hK c).trans (huniq (hV c) h (hVt c) ht)⟩

end Manifold
