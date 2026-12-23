import Canon.Other.Proofs.Lemmas.Manifold.ConstrainedBand
import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.SideExtension.DiscChart
import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.SideExtension.MeridianChart
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.DiscStep
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.LevelShift
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.NearbyLevel
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Cut.Width
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.CutDiscs
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Splitting
import Canon.Other.Proofs.Lemmas.Topology.Plane.DiscImage

/-!
# Cutting a side along level discs one after another

Finitely many discs in disjoint open sets are cut out of a compact side by the zeros of one
function independent of the height on their rims. At a small height one of them is the middle disc
of a meridian chart and the others are still such discs of the side cut there, so disc cuts lead to
a side that misses them all.

## Main results

* `Canon.Chartwise.IsCompactSide.exists_discCuts`
-/

noncomputable section

open Set Metric Filter Function Topology
open scoped Manifold ContDiff

namespace Canon.Chartwise

variable {N : Type} [TopologicalSpace N] [T2Space N] [SigmaCompactSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]

/-- A disc cut out of the side of `h` in the open set `O` as the zeros of `G`. -/
private def IsLevelDisc (h G : N → ℝ) (O : Set N) : Prop :=
  (∃ φ : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 → N, Continuous φ ∧ Injective φ ∧
      range φ = {y | y ∈ O ∧ G y = 0 ∧ 0 ≤ h y} ∧
      ∀ p, h (φ p) = 0 ↔ ‖(p : EuclideanSpace ℝ (Fin 2))‖ = 1) ∧
    ∀ y ∈ O, G y = 0 → h y = 0 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun x => (h x, G x)) y)

omit [T2Space N] [SigmaCompactSpace N] in
/-- The points where the height and `G` are independent contain the rims. -/
private theorem rim_mem_interior {h G : N → ℝ} {O : Set N}
    (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) (hG : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ G)
    (hd : IsLevelDisc h G O) {y : N} (hyO : y ∈ O) (hyG : G y = 0) (hy0 : h y = 0) :
    y ∈ interior {x | Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun x => (h x, G x)) x)} :=
  mem_interior_iff_mem_nhds.2
    (Sutured.eventually_surjective_mfderiv_prod hh hG (hd.2 y hyO hyG hy0))

omit [SigmaCompactSpace N] in
/-- Below some height such a disc is a level disc in a chart, and it is still such a disc of every
function that is near it the height less the level. -/
private theorem IsLevelDisc.exists_chart {h G : N → ℝ} {O : Set N} (hd : IsLevelDisc h G O)
    (hh : IsCompactSide h) (hG : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ G) (hO : IsOpen O)
    (hreg : ∀ y, 0 ≤ h y → y ∈ O → G y = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) G y ≠ 0) :
    ∃ ε₀ > (0 : ℝ), ∀ ε, 0 < ε → ε < ε₀ →
      (∃ (j : ℂ → N) (e : OpenPartialHomeomorph (ℂ × ℝ) N), Injective j ∧
        {y | y ∈ O ∧ G y = 0 ∧ ε ≤ h y} = j '' closedBall 0 1 ∧
        (∀ z, ‖z‖ < 1 → ε < h (j z)) ∧ (∀ z, ‖z‖ = 1 → h (j z) = ε) ∧
        (∀ z, ‖z‖ = 1 → fderiv ℝ (h ∘ j) z ≠ 0) ∧
        (∀ z, ‖z‖ ≤ 1 → (z, 0) ∈ e.source ∧ e (z, 0) = j z) ∧ e.target ⊆ O ∧
        (∀ p ∈ e.source, G (e p) = p.2) ∧
        ContMDiffOn 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ e e.source ∧
        ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ × ℝ) ∞ e.symm e.target) ∧
      ∀ k : N → ℝ, (∀ y ∈ O, (0 ≤ k y ↔ ε ≤ h y) ∧ (k y = 0 ↔ h y = ε) ∧
        k =ᶠ[𝓝 y] fun x => h x - ε) → IsLevelDisc k G O := by
  obtain ⟨⟨φ, hφ, hφi, hrange, hrim⟩, htr⟩ := id hd
  have hmem : ∀ y ∈ range φ, y ∈ O ∧ G y = 0 ∧ 0 ≤ h y := fun y hy => hrange.subset hy
  have hdG : ∀ y ∈ range φ, ∃ v : EuclideanSpace ℝ (Fin 3),
      mfderiv (𝓡 3) 𝓘(ℝ, ℝ) G y v ≠ (0 : ℝ) := fun y hy => by
    by_contra hall
    push Not at hall
    exact hreg y (hmem y hy).2.2 (hmem y hy).1 (hmem y hy).2.1 (ContinuousLinearMap.ext hall)
  have hind : ∀ y ∈ range φ, h y = 0 → ∃ v : EuclideanSpace ℝ (Fin 3),
      mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h y v = (0 : ℝ) ∧ mfderiv (𝓡 3) 𝓘(ℝ, ℝ) G y v ≠ (0 : ℝ) :=
    fun y hy h0 => by
      obtain ⟨w, hwh, hwG⟩ := exists_mfderiv_pair ((hh.contMDiff y).mdifferentiableAt (by simp))
        ((hG y).mdifferentiableAt (by simp)) (htr y (hmem y hy).1 (hmem y hy).2.1 h0) 0 (1 : ℝ)
      exact ⟨w, hwh, fun h => (one_ne_zero : (1 : ℝ) ≠ 0) (hwG.symm.trans h)⟩
  obtain ⟨ε₀, hε₀, hchart⟩ := exists_discChart hO hG.contMDiffOn hh.contMDiff.contMDiffOn hφ hφi
    hrange hrim hdG hind (fun y _ h0 => by
      by_contra hall
      push Not at hall
      exact hh.regular y h0 (ContinuousLinearMap.ext hall))
    (Ω := interior {x | Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun x => (h x, G x)) x)})
    isOpen_interior (fun y hy h0 => rim_mem_interior hh.contMDiff hG hd (hmem y hy).1
      (hmem y hy).2.1 h0)
  refine ⟨ε₀, hε₀, fun ε hε hεlt => ?_⟩
  obtain ⟨j, e, hj, hjr, hjeq, hjlt, hjΩ, hjd, hje, het, heG, he, he'⟩ := hchart ε hε hεlt
  have hle : ∀ z, ε ≤ h (j z) ↔ ‖z‖ ≤ 1 := fun z => by
    rw [le_iff_lt_or_eq, le_iff_lt_or_eq, hjlt, eq_comm, hjeq]
  have hset : {y | y ∈ O ∧ G y = 0 ∧ ε ≤ h y} = j '' closedBall 0 1 := by
    ext y
    constructor
    · rintro ⟨h1, h2, h3⟩
      obtain ⟨z, rfl⟩ := hjr.superset ⟨h1, h2, hε.trans_le h3⟩
      exact ⟨z, mem_closedBall_zero_iff.2 ((hle z).1 h3), rfl⟩
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨h1, h2, -⟩ := hjr.subset (mem_range_self z)
      exact ⟨h1, h2, (hle z).2 (mem_closedBall_zero_iff.1 hz)⟩
  refine ⟨⟨j, e, hj.injective, hset, fun z => (hjlt z).2, fun z => (hjeq z).2, hjd, hje, het, heG,
    he, he'⟩, fun k hk => ⟨?_, fun y hyO hyG hy0 => ?_⟩⟩
  · let L : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 → ℂ :=
      fun p => Complex.orthonormalBasisOneI.repr.symm p
    refine ⟨j ∘ L, hj.continuous.comp
        (Complex.orthonormalBasisOneI.repr.symm.continuous.comp continuous_subtype_val),
      hj.injective.comp (Complex.orthonormalBasisOneI.repr.symm.injective.comp
        Subtype.val_injective), ?_, fun p => ?_⟩
    · rw [range_comp]
      have hL : range L = closedBall 0 1 := by
        ext z
        constructor
        · rintro ⟨p, rfl⟩
          rw [mem_closedBall_zero_iff, LinearIsometryEquiv.norm_map]
          exact mem_closedBall_zero_iff.1 p.2
        · intro hz
          exact ⟨⟨Complex.orthonormalBasisOneI.repr z, by
            simpa using mem_closedBall_zero_iff.1 hz⟩,
            Complex.orthonormalBasisOneI.repr.symm_apply_apply z⟩
      rw [hL, ← hset]
      ext y
      exact ⟨fun hy => ⟨hy.1, hy.2.1, (hk y hy.1).1.2 hy.2.2⟩,
        fun hy => ⟨hy.1, hy.2.1, (hk y hy.1).1.1 hy.2.2⟩⟩
    · rw [comp_apply, (hk _ (hjr.subset (mem_range_self (L p))).1).2.1]
      exact (hjeq _).trans (by rw [LinearIsometryEquiv.norm_map])
  · have hy : h y = ε := (hk y hyO).2.1.1 hy0
    obtain ⟨z, -, rfl⟩ := hset.subset ⟨hyO, hyG, hy.ge⟩
    have hsurj := interior_subset (hjΩ z ((hjeq z).1 hy).ge)
    exact Sutured.surjective_mfderiv_shift (hk _ hyO).2.2
      ((hh.contMDiff _).mdifferentiableAt (by simp)) ((hG _).mdifferentiableAt (by simp)) hsurj

/-- Disc cuts lead from a compact side to one that misses finitely many discs cut out of it in
disjoint open sets by the zeros of a function independent of the height on their rims. -/
theorem IsCompactSide.exists_discCuts {n : ℕ} {h G : N → ℝ} (hh : IsCompactSide h)
    (hG : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ G) {O : Fin n → Set N} (hO : ∀ i, IsOpen (O i))
    (hdisj : Pairwise fun i j => Disjoint (O i) (O j))
    (hreg : ∀ i y, 0 ≤ h y → y ∈ O i → G y = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) G y ≠ 0)
    (hdisc : ∀ i, ∃ φ : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 → N,
      Continuous φ ∧ Injective φ ∧ range φ = {y | y ∈ O i ∧ G y = 0 ∧ 0 ≤ h y} ∧
      ∀ p, h (φ p) = 0 ↔ ‖(p : EuclideanSpace ℝ (Fin 2))‖ = 1)
    (htr : ∀ i, ∀ y ∈ O i, G y = 0 → h y = 0 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun x => (h x, G x)) y)) :
    ∃ l, Relation.ReflTransGen IsDiscCut h l ∧ IsCompactSide l ∧
      {x | 0 ≤ l x} ⊆ {x | 0 ≤ h x} ∧ ∀ i, ∀ y ∈ O i, G y = 0 → l y < 0 := by
  induction n generalizing h with
  | zero => exact ⟨h, .refl, hh, subset_rfl, fun i => i.elim0⟩
  | succ n ih =>
    choose ε₀ hε₀ hchart using fun i =>
      IsLevelDisc.exists_chart ⟨hdisc i, htr i⟩ hh hG (hO i) (hreg i)
    obtain ⟨δ₁, hδ₁, hshrink⟩ := hh.exists_shrink
    obtain ⟨δ₂, hδ₂, hshift⟩ := hh.exists_diffeomorph_sub
    obtain ⟨δ₃, hδ₃, hlevel⟩ := hh.exists_nearby_levels
    obtain ⟨ε, hε, hεi, hε₁, hε₂, hε₃⟩ : ∃ ε > (0 : ℝ),
        (∀ i, ε < ε₀ i) ∧ ε ≤ δ₁ ∧ ε ≤ δ₂ ∧ ε ≤ δ₃ := by
      have h1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Ioi (0 : ℝ) ∧
          (∀ i, ε < ε₀ i) ∧ ε ≤ δ₁ ∧ ε ≤ δ₂ ∧ ε ≤ δ₃ :=
        (eventually_mem_nhdsWithin).and (((eventually_all.2 fun i =>
          eventually_lt_nhds (hε₀ i)).and ((eventually_le_nhds hδ₁).and
            ((eventually_le_nhds hδ₂).and (eventually_le_nhds hδ₃)))).filter_mono
              nhdsWithin_le_nhds)
      exact h1.exists
    obtain ⟨hhε, -, -⟩ := hlevel ε hε.le hε₃
    -- the first disc as the middle of a meridian chart
    obtain ⟨⟨j, e₀, hj, hset, hjin, hjrim, hjd, hje, he₀t, he₀G, he₀, he₀'⟩, -⟩ :=
      hchart 0 ε hε (hεi 0)
    have hsrc : closedBall (0 : ℂ) 1 ×ˢ {(0 : ℝ)} ⊆ e₀.source := by
      rintro ⟨z, t⟩ ⟨hz, rfl : t = 0⟩
      exact (hje z (mem_closedBall_zero_iff.1 hz)).1
    obtain ⟨e, he1, he2, he3, he4, hlev, hdiscs, herim⟩ := exists_straightened_chart hhε.contMDiff
      he₀ he₀' hsrc (fun z hz => by rw [(hje z hz.le).2]; exact sub_pos.2 (hjin z hz))
      (fun z hz => by rw [(hje z hz.le).2]; exact sub_eq_zero.2 (hjrim z hz))
      fun z hz hd => by
        have hj' : DifferentiableAt ℝ (h ∘ j) z := by
          by_contra hn
          exact hjd z hz (fderiv_zero_of_not_differentiableAt hn)
        have hmem : (z, (0 : ℝ)) ∈ e₀.source := (hje z hz.le).1
        have he : DifferentiableAt ℝ (fun w : ℂ => h (e₀ (w, 0)) - ε) z :=
          (contMDiffAt_iff_contDiffAt.1 (hhε.contMDiff.contMDiffAt.comp z
            ((he₀.contMDiffAt (e₀.open_source.mem_nhds hmem)).comp z
              (contDiff_id.prodMk contDiff_const).contMDiff.contMDiffAt))).differentiableAt
            (by simp)
        have hu : UniqueDiffWithinAt ℝ (closedBall (0 : ℂ) 1) z :=
          (uniqueDiffOn_convex (convex_closedBall _ _) (by simp [interior_closedBall]))
            z (mem_closedBall_zero_iff.2 hz.le)
        have heq : EqOn (fun w : ℂ => h (e₀ (w, 0)) - ε) (fun w => (h ∘ j) w - ε)
            (closedBall 0 1) := fun w hw => by
          simp only [comp_apply, (hje w (mem_closedBall_zero_iff.1 hw)).2]
        refine hjd z hz ?_
        rw [← fderiv_sub_const ε, ← (hj'.sub_const ε).fderivWithin hu,
          ← fderivWithin_congr heq (heq (mem_closedBall_zero_iff.2 hz.le)),
          he.fderivWithin hu, hd]
    have hmer : IsMeridianChart (fun x => h x - ε) e :=
      ⟨he1, he2, he3, fun p hp => (he4 p hp).1, fun p hp => (he4 p hp).2⟩
    have het : e.target ⊆ O 0 := fun y hy => he₀t (by
      simpa [e.right_inv hy] using (hlev _ (e.map_target hy)).1)
    obtain ⟨τ, hτ, hslab⟩ := exists_slab_subset e.open_source he3
    obtain ⟨h₁, hs, hc, ho, hfar, hr⟩ := hmer.exists_cutFunction hhε.contMDiff hτ (hslab τ le_rfl)
    have hcut : IsHandleCut (fun x => h x - ε) e τ h₁ := ⟨hτ, hslab τ le_rfl, hs,
      fun x => hr x (hhε.regular x), fun p hp => (hc p hp).1, fun p hp => (hc p hp).2,
      fun x hx => (ho x hx).1, fun x hx => (ho x hx).2⟩
    have hh₁ : IsCompactSide h₁ := hcut.isCompactSide hmer hhε
    have hsub : ∀ x, 0 ≤ h₁ x → ε ≤ h x := fun x hx =>
      sub_nonneg.1 (hcut.nonneg_of_nonneg hmer hx)
    -- the other discs, off the chart
    have hnext : ∀ i : Fin n, IsLevelDisc h₁ G (O i.succ) := fun i => by
      refine (hchart i.succ ε hε (hεi _)).2 h₁ fun y hy => ?_
      have hyt : y ∉ e.target := fun h' =>
        disjoint_left.1 (hdisj (Fin.succ_ne_zero i)) hy (het h')
      have heq : h₁ y = h y - ε := (hfar y hyt).eq_of_nhds
      rw [heq]
      exact ⟨sub_nonneg, sub_eq_zero, hfar y hyt⟩
    obtain ⟨l, hl, hlc, hlsub, hlO⟩ := ih hh₁ (O := fun i => O i.succ) (fun i => hO _)
      (fun i k hik => hdisj ((Fin.succ_injective n).ne hik))
      (fun i y hy => hreg i.succ y (hε.le.trans (hsub y hy)))
      (fun i => (hnext i).1) fun i => (hnext i).2
    refine ⟨l, .head ⟨ε, e, τ, hε, hshrink ε hε.le hε₁, hshift ε hε.le hε₂, hhε, hmer, hcut⟩ hl,
      hlc, hlsub.trans fun x hx => hε.le.trans (hsub x hx), Fin.cases (fun y hyO hyG => ?_) hlO⟩
    -- the first disc is cut away
    by_contra hly
    have h0 : 0 ≤ h₁ y := hlsub (not_lt.1 hly)
    obtain ⟨w, hw, rfl⟩ := hset.subset ⟨hyO, hyG, hsub y h0⟩
    have hmaps : ∀ z ∈ closedBall (0 : ℂ) 1, e (z, 0) ∈ j '' closedBall 0 1 := fun z hz => by
      obtain ⟨u, hu, hzu⟩ := hdiscs z hz
      exact ⟨u, hu, (hzu.trans (hje u (mem_closedBall_zero_iff.1 hu)).2).symm⟩
    set q : ℂ → ℂ := fun z => invFunOn j (closedBall 0 1) (e (z, 0))
    have hjc : ContinuousOn j (closedBall 0 1) := (e₀.continuousOn.comp
      (continuous_id.prodMk continuous_const).continuousOn fun z hz => hsrc ⟨hz, rfl⟩).congr
        fun z hz => ((hje z (mem_closedBall_zero_iff.1 hz)).2).symm
    have hqc : ContinuousOn q (closedBall 0 1) :=
      (continuousOn_invFunOn (isCompact_closedBall _ _) hjc hj.injOn).comp
        (e.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
          fun z hz => he3 ⟨hz, rfl⟩) hmaps
    have hqj : ∀ z ∈ closedBall (0 : ℂ) 1, j (q z) = e (z, 0) := fun z hz =>
      invFunOn_eq (hmaps z hz)
    have hqi : InjOn q (closedBall 0 1) := fun a ha b hb hab => by
      have := e.injOn (he3 (show (a, (0 : ℝ)) ∈ _ from ⟨ha, rfl⟩))
        (he3 (show (b, (0 : ℝ)) ∈ _ from ⟨hb, rfl⟩))
        (((hqj a ha).symm.trans (congrArg j hab)).trans (hqj b hb))
      exact congrArg Prod.fst this
    have hqs : q '' sphere 0 1 = sphere 0 1 := by
      ext u
      constructor
      · rintro ⟨z, hz, rfl⟩
        obtain ⟨v, hv, hvz⟩ := herim.subset (mem_image_of_mem _ hz)
        have : q z = v := hj (((hqj z (sphere_subset_closedBall hz)).trans hvz.symm).trans
          (hje v (mem_sphere_zero_iff_norm.1 hv).le).2)
        exact this ▸ hv
      · intro hu
        obtain ⟨z, hz, hzu⟩ := herim.superset (mem_image_of_mem _ hu)
        exact ⟨z, hz, hj (((hqj z (sphere_subset_closedBall hz)).trans hzu).trans
          (hje u (mem_sphere_zero_iff_norm.1 hu).le).2)⟩
    obtain ⟨z, hz, hzw⟩ := (image_closedBall_of_image_sphere hqc hqi hqs).superset hw
    rw [← hzw, hqj z hz] at h0
    have hzs : ((z, (0 : ℝ)) : ℂ × ℝ) ∈ e.source := he3 ⟨hz, rfl⟩
    rcases h0.lt_or_eq with h' | h'
    · exact ((hc _ hzs).1.1 h').not_gt (handleModel_neg z)
    · exact (handleModel_neg z).ne ((hc _ hzs).2.1 h'.symm)

end Canon.Chartwise

end
