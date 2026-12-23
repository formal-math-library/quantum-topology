/-
Degrees of runs of pushed arcs under maps to the circle of a level.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Sporadic.FaceCrossing
import Canon.Lemmas.Manifold3.SeifertIsotopy.Sporadic.PushedRun

/-!
# Degrees of runs

A map to the circle of a level less the vertices of its graph is read on a level off the knot by
the projection of a flow. A closed run is, up to pushing less, a loop of the face beside its
cycle, near the cycle. So where the map extends to the graph with logarithms along the arcs, the
run gains what the arcs of the cycle gain, and where it has a logarithm on the face, nothing.

## Main results

* `Manifold3.SeifertIsotopy.IsPushed.exists_levelMap`
* `Manifold3.SeifertIsotopy.IsPushed.exists_faceLoop`
* `Manifold3.SeifertIsotopy.IsPushed.loopDegree_run`
* `Manifold3.SeifertIsotopy.IsPushed.loopDegree_run_eq_one`
-/

open Set Function Filter Topology Port Surface Bruschlinsky
open scoped Manifold unitInterval Real

noncomputable section

namespace Manifold3.SeifertIsotopy

open Thin

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {h : M → ℝ}
  {γ : ℝ → M} {Θ : ℝ → M → M} {c d t ta : ℝ} {Φ : C(SolidTorus, M)} {b : ℤ → C(I, Cover)}
  {sh q t' : ℤ} {η : I} {n : ℕ} {P : Finset {y : M // h y = ta}}
  {cc : ZMod n → C(I, {y : M // h y = ta})} {U : Set M}

namespace IsPushed

variable (hp : IsPushed h γ Θ c d t Φ b sh t' η)
include hp

/-- The projection of the flow to the level of a graph whose vertices are the knot. -/
theorem exists_levelMap (hta : ta ∈ Icc c d) (hP : ∀ y ∈ P, (y : M) ∈ range γ) :
    ∃ ρ : C(LevelOff h γ t, ↥((↑P : Set {y : M // h y = ta})ᶜ)),
      ∀ x, ((ρ x : {y : M // h y = ta}) : M) = levelProj h Θ ta (x : {y : M // h y = t}) := by
  have hmem : ∀ x : LevelOff h γ t, h ((x : {y : M // h y = t}) : M) ∈ Icc c d := fun x =>
    (x : {y : M // h y = t}).2.symm ▸ hp.level
  refine ⟨⟨fun x => ⟨⟨_, hp.flow.height_levelProj hta (hmem x)⟩, fun hx =>
    x.2 ((hp.flow.levelProj_mem_range_iff hta (hmem x)).1 (hP _ (Finset.mem_coe.1 hx)))⟩, ?_⟩,
    fun x => rfl⟩
  exact (((hp.flow.continuous_levelProj hp.continuous).comp
    (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _).subtype_mk _

variable (hoff : ∀ x ∈ openSolidTorus, Φ x ∉ range γ) [T2Space M] [NeZero n]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) {y : M // h y = ta}]
  (hs : IsGraphSide ⟨Subtype.val, continuous_subtype_val⟩ P cc U Φ b sh q t')
  (hP : IsArcGraph P cc) (hends : ∀ v ∈ P, ∃ l, cc l 0 = v) (hta : ta ∈ Icc c d)
  (hdom : ∀ x, h (Φ (coverMap x)) = ta → pushDomain h Φ c d η ∈ 𝓝 x)
  {ρ : C(LevelOff h γ t, ↥((↑P : Set {y : M // h y = ta})ᶜ))}
  (hρ : ∀ x, ((ρ x : {y : M // h y = ta}) : M) = levelProj h Θ ta (x : {y : M // h y = t}))
  {l : ℤ} {k : ℕ} {jc : ℤ} (hk : (k : ℤ) * sh = n * jc)
  {y : {y : M // h y = ta}} {f : Set {y : M // h y = ta}}
  (hfy : f = connectedComponentIn (graph P cc)ᶜ y)
  (hfl : IsAdjacentFace ⟨Subtype.val, continuous_subtype_val⟩ Φ b l f)
  (e : hp.base l = hp.base (l + k * sh))
include hoff hs hP hends hta hdom hρ hk hfy hfl

/-- **A run is a loop of the face near its cycle**, as far as maps to the circle can tell. -/
theorem exists_faceLoop {δ : ℝ} (hδ : 0 < δ) :
    ∃ Z : C(I, ↥((↑P : Set {y : M // h y = ta})ᶜ)), Z 0 = Z 1 ∧
      (∀ s, (Z s : {y : M // h y = ta}) ∈ f) ∧
      (∀ s : I, ∃ w, dist w (chainArc b sh t' l ((k : ℝ) * s)) < δ ∧
        ((Z s : {y : M // h y = ta}) : M) = Φ (coverMap w)) ∧
      ∀ (Γ : C(↥((↑P : Set {y : M // h y = ta})ᶜ), Circle)) (ℓ : C(I, ℝ)) (m : ℤ),
        (∀ s, Circle.exp (ℓ s) = Γ (Z s)) → ℓ 1 = ℓ 0 + m * (2 * π) →
          loopDegree (hp.base l) (Γ.comp ρ)
            (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ((hp.run l k).cast rfl e))) =
            Multiplicative.ofAdd m := by
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) {y : M // h y = ta}
  set j : C({y : M // h y = ta}, M) := ⟨Subtype.val, continuous_subtype_val⟩
  set i := q * jc + t' * k
  let Y : C(I, Cover) := ⟨fun s => chainArc b sh t' l ((k : ℝ) * s),
    (continuous_chainArc hs.glue l).comp (by fun_prop)⟩
  have hY0 : Y 0 = b l 0 := by
    have h0 := chainArc_eq hs.glue l 0 0
    simp only [Int.cast_zero, Icc.coe_zero, add_zero, zero_mul, shift_zero] at h0
    simp [Y, h0]
  have hY1 : Y 1 = shift i (b l 0) := by
    have h0 := chainArc_eq hs.glue l k 0
    rw [Int.cast_natCast, Icc.coe_zero, add_zero] at h0
    show chainArc b sh t' l ((k : ℝ) * ((1 : I) : ℝ)) = _
    rw [Icc.coe_one, mul_one, h0, hk, mul_comm (n : ℤ), hs.period_mul, shift_shift]
    congr 2
    simp only [i]
    ring
  have hYlev : ∀ s, h (Φ (coverMap (Y s))) = ta := fun s => by
    show h (Φ (coverMap (shift _ _))) = ta
    rw [coverMap_shift, hs.lift]
    exact (cc _ _).2
  obtain ⟨κ, hκ, hsub⟩ := (isCompact_range Y.continuous).exists_thickening_subset_open
    isOpen_interior (range_subset_iff.2 fun s => mem_interior_iff_mem_nhds.2 (hdom _ (hYlev s)))
  obtain ⟨r, hr, hpath⟩ := exists_nearby_path (T := sideTrace j Φ) Y
    (fun s N hN => hs.exists_isPathConnected_nhds hP IsEmbedding.subtypeVal hends
      (Or.inr ⟨_, _, _, rfl⟩) hN) (lt_min hδ hκ)
  obtain ⟨x, hxd, hxT, hxf⟩ : ∃ x, dist x (b l 0) < r ∧ x ∈ sideTrace j Φ ∧
      Φ (coverMap x) ∈ j '' f := by
    have := hs.neBot_sideTrace hP IsEmbedding.subtypeVal hends l 0
    obtain ⟨x, hxd, hxT, hxf⟩ := Filter.nonempty_of_mem (f := 𝓝[sideTrace j Φ] b l 0)
      (inter_mem (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds _ hr))
        (inter_mem self_mem_nhdsWithin (hfl 0)))
    exact ⟨x, hxd, hxT, hxf⟩
  obtain ⟨W, hW⟩ := hpath x hxT (hY0 ▸ hxd) (shift i x) (mem_sideTrace_shift hxT)
    (by rw [hY1, dist_shift_shift]; exact hxd)
  simp only [lt_min_iff] at hW
  choose F hF using fun w : sideTrace j Φ => w.2.2
  have hFc : Continuous F := IsEmbedding.subtypeVal.isInducing.continuous_iff.2 <|
    (Φ.continuous.comp (coverMap.continuous.comp continuous_subtype_val)).congr fun w => (hF w).symm
  let Wt : C(I, sideTrace j Φ) := ⟨fun s => ⟨W s, (hW s).1⟩, W.continuous.subtype_mk _⟩
  have hFG : ∀ w, F w ∈ (graph P cc)ᶜ := fun w =>
    hs.notMem_graph_of_mem_sideTrace hends w.2 (hF w)
  obtain ⟨y₀, hy₀, hy₀e⟩ := hxf
  have hFW : ∀ s, F (Wt s) ∈ f := fun s => by
    have h0 : F (Wt 0) = y₀ := Subtype.ext (by
      show j (F (Wt 0)) = j y₀
      rw [hF, hy₀e]
      show Φ (coverMap (W 0)) = _
      rw [W.source])
    rw [hfy] at hy₀ ⊢
    rw [connectedComponentIn_eq hy₀]
    exact (isPreconnected_range (hFc.comp Wt.continuous)).subset_connectedComponentIn
      ⟨0, h0⟩ (range_subset_iff.2 fun u => hFG _) (mem_range_self s)
  have hFP : ∀ w, F w ∈ (↑P : Set {y : M // h y = ta})ᶜ := fun w hw => hFG w (Or.inl hw)
  let Z : C(I, ↥((↑P : Set {y : M // h y = ta})ᶜ)) :=
    ⟨fun s => ⟨F (Wt s), hFP _⟩, (hFc.comp Wt.continuous).subtype_mk _⟩
  have hZΦ : ∀ s, ((Z s : {y : M // h y = ta}) : M) = Φ (coverMap (W s)) := fun s => hF (Wt s)
  refine ⟨Z, ?_, hFW, fun s => ⟨W s, (hW s).2.1, hZΦ s⟩, fun Γ ℓ m hℓ hm => ?_⟩
  · refine Subtype.ext (Subtype.ext ?_)
    rw [hZΦ, hZΦ, W.source, W.target, coverMap_shift]
  -- pushing less and less
  obtain ⟨G, hG⟩ := hp.exists_approach hoff Y W.toContinuousMap (fun s => (hW s).1)
    fun s r' => interior_subset (hsub (Metric.mem_thickening_iff.2
      ⟨Y s, mem_range_self s, (dist_coverLerp_le r' _ _).trans_lt (hW s).2.2⟩))
  have hlv : ∀ {x x' : LevelOff h γ t},
      ((x : {y : M // h y = t}) : M) = ((x' : {y : M // h y = t}) : M) → x = x' :=
    fun hx => Subtype.ext (Subtype.ext hx)
  have hG01 : ∀ r', G (r', 0) = G (r', 1) := fun r' => hlv (by
    rw [hG, hG, Path.coe_toContinuousMap, W.source, W.target, hY0, hY1, coverLerp_shift]
    exact (congrArg (levelProj h Θ t) (pushPoint_shift Φ _ _ _)).symm)
  have hG1 : ∀ s, ρ (G (1, s)) = Z s := fun s => by
    refine Subtype.ext (Subtype.ext ?_)
    rw [hρ, hG, hZΦ]
    simp only [unitInterval.symm_one, zero_mul, pushProj, pushPoint, ContinuousMap.comp_apply,
      shrinkCover_zero, coverLerp_one, Path.coe_toContinuousMap]
    have hh : h (Φ (coverMap (W s))) = ta := by
      rw [← hZΦ]
      exact (Z s : {y : M // h y = ta}).2
    rw [hp.flow.levelProj_levelProj hp.level (hh.symm ▸ hta), levelProj_of_eq hp.flow.map_zero hh]
  let H : C(I × I, Circle) := ⟨fun z => Γ (ρ (G (σ z.1, z.2))), by fun_prop⟩
  have hH0 : ∀ s, H (0, s) = Circle.exp (ℓ s) := fun s => by
    show Γ (ρ (G (σ 0, s))) = _
    rw [unitInterval.symm_zero, hG1, hℓ]
  set L := Circle.isCoveringMap_exp.liftHomotopy H ℓ hH0
  have hL : ∀ z, Circle.exp (L z) = H z :=
    congrFun (Circle.isCoveringMap_exp.liftHomotopy_lifts H ℓ hH0)
  have hgain : (fun r' : I => L (r', 1)) = fun r' : I => L (r', 0) + m * (2 * π) := by
    refine Circle.isCoveringMap_exp.eq_of_comp_eq (by fun_prop) (by fun_prop) (funext fun r' => ?_)
      0 (by simp only [L, IsCoveringMap.liftHomotopy_zero, hm])
    simp only [Function.comp_apply, hL, Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one]
    show Γ (ρ (G (σ r', 1))) = Γ (ρ (G (σ r', 0)))
    rw [hG01]
  obtain ⟨Fc, hFc', hrun⟩ := hp.exists_chain hoff l
  let τ : Path (0 : ℝ) k := ⟨⟨fun s => (k : ℝ) * s, by fun_prop⟩, by simp, by simp⟩
  have hG00 : G (0, 0) = hp.base l := hlv (by
    rw [hG, coverLerp_zero, hY0, unitInterval.symm_zero, one_mul]
    rfl)
  let p : Path (hp.base l) (hp.base (l + k * sh)) := ⟨⟨fun s => G (0, s), by fun_prop⟩, hG00,
    ((hG01 0).symm.trans hG00).trans e⟩
  have hp' : p.Homotopic (hp.run l k) := hrun k τ p fun s => hlv (by
    show (((G (0, s)) : {y : M // h y = t}) : M) = _
    rw [hG, coverLerp_zero, unitInterval.symm_zero, one_mul, hFc']
    rfl)
  rw [← Path.Homotopic.Quotient.eq.2 (hp'.pathCast rfl e)]
  refine loopDegree_eq_of_lift _ _ ⟨fun s => L (1, s), by fun_prop⟩ (fun s => ?_)
    (congrFun hgain 1)
  show Circle.exp (L (1, s)) = Γ (ρ (G (0, s)))
  rw [hL]
  show Γ (ρ (G (σ 1, s))) = _
  rw [unitInterval.symm_one]

/-- **A run gains what the arcs of its cycle gain**, for a map that extends to the graph with
logarithms along the arcs. -/
theorem loopDegree_run (Γ : C(↥((↑P : Set {y : M // h y = ta})ᶜ), Circle))
    (Γ' : {y : M // h y = ta} → Circle) (hΓc : ContinuousOn Γ' (f ∪ graph P cc))
    (hΓ : ∀ x : ↥((↑P : Set {y : M // h y = ta})ᶜ), (x : {y : M // h y = ta}) ∈ f → Γ x = Γ' x)
    (G : ZMod n → C(I, ℝ)) (hG : ∀ m s, Γ' (cc m s) = Circle.exp (2 * π * G m s))
    (gain : ZMod n → ℤ) (hgain : ∀ m, G m 1 = G m 0 + gain m) :
    loopDegree (hp.base l) (Γ.comp ρ)
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ((hp.run l k).cast rfl e))) =
      Multiplicative.ofAdd (∑ i ∈ Finset.range k, gain ((l + i * sh : ℤ) : ZMod n)) := by
  set m' := ∑ i ∈ Finset.range k, gain ((l + i * sh : ℤ) : ZMod n)
  -- the cycle on the level
  have hlev : ∀ u, h (Φ (coverMap (chainArc b sh t' l u))) = ta := fun u => by
    show h (Φ (coverMap (shift _ _))) = ta
    rw [coverMap_shift, hs.lift]
    exact (cc _ _).2
  let z : C(ℝ, {y : M // h y = ta}) := ⟨fun u => ⟨_, hlev u⟩,
    (Φ.continuous.comp (coverMap.continuous.comp (continuous_chainArc hs.glue l))).subtype_mk _⟩
  have hzarc : ∀ (i : ℤ) (s : I), z ((i : ℝ) + s) = cc ((l + i * sh : ℤ) : ZMod n) s := fun i s => by
    refine Subtype.ext ?_
    show Φ (coverMap (chainArc b sh t' l _)) = _
    rw [chainArc_eq hs.glue, coverMap_shift, hs.lift]
    rfl
  have hzG : ∀ u, z u ∈ graph P cc := fun u => by
    refine Or.inr (mem_iUnion.2 ⟨((l + ⌊u⌋ * sh : ℤ) : ZMod n),
      ⟨Int.fract u, Int.fract_nonneg u, (Int.fract_lt_one u).le⟩, ?_⟩)
    rw [← hzarc]
    exact congrArg z (Int.floor_add_fract u)
  let V : C(ℝ, Circle) :=
    ⟨fun u => Γ' (z u), hΓc.comp_continuous z.continuous fun u => Or.inr (hzG u)⟩
  obtain ⟨e₀, he₀⟩ := Circle.exp_surjective (V 0)
  obtain ⟨lam, ⟨-, hlam⟩, -⟩ :=
    Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts V (0 : ℝ) e₀ he₀
  have hstep : ∀ i : ℤ, lam ((i : ℝ) + 1) = lam i + gain ((l + i * sh : ℤ) : ZMod n) * (2 * π) := by
    intro i
    set m := ((l + i * sh : ℤ) : ZMod n)
    have hi : ∀ s : I, Circle.exp (lam ((i : ℝ) + s)) = Circle.exp (2 * π * G m s) := fun s => by
      rw [show Circle.exp (lam ((i : ℝ) + s)) = V _ from congrFun hlam _, ← hG, ← hzarc]
      rfl
    have h0 := hi 0
    rw [Icc.coe_zero, add_zero] at h0
    have he : (fun s : I => lam ((i : ℝ) + s)) =
        fun s : I => 2 * π * G m s + (lam i - 2 * π * G m 0) := by
      refine Circle.isCoveringMap_exp.eq_of_comp_eq (by fun_prop) (by fun_prop)
        (funext fun s => ?_) 0 (by simp)
      simp only [Function.comp_apply, Circle.exp_add, Circle.exp_sub, h0, div_self', mul_one, hi]
    have h1 := congrFun he 1
    simp only [Icc.coe_one, hgain] at h1
    rw [h1]
    ring
  have hsum : ∀ k' : ℕ, lam k' = lam 0 +
      (∑ i ∈ Finset.range k', gain ((l + i * sh : ℤ) : ZMod n) : ℤ) * (2 * π) := by
    intro k'
    induction k' with
    | zero => simp
    | succ k' ih =>
      have h1 := hstep k'
      simp only [Int.cast_natCast] at h1
      rw [Nat.cast_succ, h1, ih, Finset.sum_range_succ]
      push_cast
      ring
  -- nearby points of the face have nearby values
  obtain ⟨δ, hnear, hδ⟩ : ∃ δ : ℝ, (∀ s ∈ (univ : Set I), ∀ w x, dist w
      (chainArc b sh t' l ((k : ℝ) * s)) < δ → x ∈ f → (x : M) = Φ (coverMap w) →
      dist (Γ' x : ℂ) (V ((k : ℝ) * s)) < 2) ∧ 0 < δ := by
    refine (Filter.Eventually.and (nhdsWithin_le_nhds (a := (0 : ℝ)) (s := Ioi (0 : ℝ))
      (isCompact_univ.eventually_forall_of_forall_eventually fun s _ => ?_))
      self_mem_nhdsWithin).exists
    obtain ⟨O, hO, hOd⟩ : ∃ O ∈ 𝓝 (z ((k : ℝ) * s) : M), ∀ x ∈ f, (x : M) ∈ O →
        dist (Γ' x : ℂ) (V ((k : ℝ) * s)) < 1 := by
      have hc : ContinuousWithinAt (fun x => (Γ' x : ℂ)) (f ∪ graph P cc) (z ((k : ℝ) * s)) :=
        (continuous_subtype_val.comp_continuousOn hΓc) _ (Or.inr (hzG _))
      obtain ⟨O₁, hO₁, hO₁e⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1
        (hc.preimage_mem_nhdsWithin (Metric.ball_mem_nhds _ one_pos))
      rw [nhds_induced, mem_comap] at hO₁
      obtain ⟨O, hO, hOO⟩ := hO₁
      exact ⟨O, hO, fun x hx hxO => hO₁e ⟨hOO hxO, Or.inl hx⟩⟩
    have hcY : Continuous fun u : I => chainArc b sh t' l ((k : ℝ) * u) :=
      (continuous_chainArc hs.glue l).comp (by fun_prop)
    obtain ⟨r, hr, hrO⟩ := Metric.mem_nhds_iff.1
      ((Φ.continuous.comp coverMap.continuous).continuousAt.preimage_mem_nhds
        (x := chainArc b sh t' l ((k : ℝ) * s)) hO)
    have hVc : Continuous fun u : I => (V ((k : ℝ) * u) : ℂ) := by fun_prop
    have h1 : ∀ᶠ u : I in 𝓝 s, dist (chainArc b sh t' l ((k : ℝ) * (u : ℝ)))
        (chainArc b sh t' l ((k : ℝ) * (s : ℝ))) < r / 2 ∧
        dist (V ((k : ℝ) * (u : ℝ)) : ℂ) (V ((k : ℝ) * (s : ℝ))) < 1 :=
      Filter.Eventually.and
        (hcY.continuousAt.preimage_mem_nhds (x := s) (Metric.ball_mem_nhds _ (half_pos hr)))
        (hVc.continuousAt.preimage_mem_nhds (x := s) (Metric.ball_mem_nhds _ one_pos))
    rw [nhds_prod_eq]
    filter_upwards [(eventually_lt_nhds (half_pos hr)).prod_mk h1] with ⟨δ, u⟩ ⟨hd', hu1, hu2⟩
    intro w x hw hx hxw
    have hxO : (x : M) ∈ O := hxw ▸ hrO (Metric.mem_ball.2 (by
      linarith [dist_triangle w (chainArc b sh t' l ((k : ℝ) * u))
        (chainArc b sh t' l ((k : ℝ) * s))]))
    linarith [dist_triangle_right (Γ' x : ℂ) (V ((k : ℝ) * u)) (V ((k : ℝ) * s)), hOd x hx hxO]
  obtain ⟨Z, hZ01, hZf, hZnear, hZdeg⟩ :=
    hp.exists_faceLoop hoff hs hP hends hta hdom hρ hk hfy hfl e hδ
  obtain ⟨L, hL, hL1⟩ := exists_lift_of_dist_lt (Γ.comp Z)
    ⟨fun s => lam ((k : ℝ) * s), by fun_prop⟩ (fun s => by
      obtain ⟨w, hw, hwe⟩ := hZnear s
      show dist (Γ (Z s) : ℂ) (Circle.exp (lam ((k : ℝ) * s)) : ℂ) < 2
      rw [show Circle.exp (lam ((k : ℝ) * s)) = V _ from congrFun hlam _, hΓ _ (hZf s)]
      exact hnear s (mem_univ s) w _ hw (hZf s) hwe)
    (k := m') (by simp [hsum, m']) (congrArg Γ hZ01)
  exact hZdeg Γ L m' hL hL1

/-- **A run beside a face with a logarithm does not wind.** -/
theorem loopDegree_run_eq_one (Γ : C(↥((↑P : Set {y : M // h y = ta})ᶜ), Circle))
    (L : C(↥((↑P : Set {y : M // h y = ta})ᶜ), ℝ))
    (hΓ : ∀ x : ↥((↑P : Set {y : M // h y = ta})ᶜ), (x : {y : M // h y = ta}) ∈ f →
      Γ x = Circle.exp (L x)) :
    loopDegree (hp.base l) (Γ.comp ρ)
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ((hp.run l k).cast rfl e))) = 1 := by
  obtain ⟨Z, hZ01, hZf, -, hZdeg⟩ :=
    hp.exists_faceLoop hoff hs hP hends hta hdom hρ hk hfy hfl e one_pos
  exact hZdeg Γ ⟨fun s => L (Z s), by fun_prop⟩ 0 (fun s => (hΓ _ (hZf s)).symm)
    (by simp [hZ01])

end IsPushed

end Manifold3.SeifertIsotopy

end
