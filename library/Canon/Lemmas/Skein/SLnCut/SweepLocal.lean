import Canon.Lemmas.Skein.SLnCut.BendRays
import Canon.Lemmas.Skein.SLnCut.SweepLevels
import Canon.Lemmas.Skein.SLnCut.SweepMorse

/-!
# A generic web near one of its points in a window

Near a point at the levels `|x| ≤ δ` of a web generic for the sweep there is no other event and
no other point on the level of the point, and for all but finitely many `ε` the map
`(x, y, h) ↦ (x, h + ε y)` is injective on the web.

## Main definitions

* `Skein.SLnCut.levelMap ε`: the map `(x, y, h) ↦ (x, h + ε y)`.

## Main results

* `Skein.SLnCut.IsSweepWindow.eventually_isolated`: events and levels near one point.
* `Skein.SLnCut.IsSweepWindow.eventually_levelMap_injective`: generic `ε` near one point.
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

namespace Skein.SLnCut

open KRel Fibred

/-- The level and the height at `ε` of the point with the coordinates `q`. -/
def levelMap (ε : ℝ) : Coords →L[ℝ] ℝ × ℝ :=
  (EuclideanSpace.proj (0 : Fin 3) : Coords →L[ℝ] ℝ).prod
    ((EuclideanSpace.proj (2 : Fin 3) : Coords →L[ℝ] ℝ) +
      ε • (EuclideanSpace.proj (1 : Fin 3) : Coords →L[ℝ] ℝ))

/-- The level map keeps the first coordinate and takes the tilted height. -/
theorem levelMap_apply (ε : ℝ) (q : Coords) : levelMap ε q = (q 0, levelHeight ε q) := by
  simp [levelMap, levelHeight]

/-- At most one level map kills a nonzero vector. -/
theorem eventually_levelMap_ne_zero {z : Coords} (hz : z ≠ 0) :
    ∀ᶠ ε in (cofinite : Filter ℝ), levelMap ε z ≠ 0 := by
  rw [eventually_cofinite]
  refine (finite_singleton (-(z 2) / z 1)).subset fun ε hε => ?_
  simp only [mem_ofPred_eq, not_not, levelMap_apply, Prod.mk_eq_zero, levelHeight] at hε
  obtain ⟨h0, h2⟩ := hε
  rcases eq_or_ne (z 1) 0 with h1 | h1
  · refine absurd ?_ hz
    rw [h1, mul_zero, add_zero] at h2
    ext i
    fin_cases i
    exacts [h0, h1, h2]
  · rw [mem_singleton_iff, eq_div_iff h1]
    linarith

/-- Points with values near one in the image of a compact set come from points near its fibre. -/
theorem eventually_forall_of_preimage {Y P : Type*} [TopologicalSpace Y] [TopologicalSpace P]
    [T2Space P] {D : Set Y} (hD : IsCompact D) {f : Y → P} (hf : ContinuousOn f D) {Q : Y → Prop}
    {p : P} (h : ∀ y ∈ D, f y = p → ∀ᶠ y' in 𝓝[D] y, Q y') :
    ∀ᶠ p' in 𝓝 p, ∀ y ∈ D, f y = p' → Q y := by
  have key : ∀ y ∈ D, ∀ᶠ z : P × Y in 𝓝 p ×ˢ 𝓝 y, z.2 ∈ D → f z.2 = z.1 → Q z.2 := fun y hy => by
    by_cases hfy : f y = p
    · filter_upwards [(eventually_nhdsWithin_iff.1 (h y hy hfy)).prod_inr (𝓝 p)] with z hz hzD _
      exact hz hzD
    · obtain ⟨u, v, hu, hv, hyu, hpv, huv⟩ := t2_separation hfy
      filter_upwards [Filter.Eventually.prod_mk (hv.mem_nhds hpv)
        (eventually_nhdsWithin_iff.1 ((hf y hy).eventually (hu.mem_nhds hyu)))] with z hz hzD hfz
      exact absurd hz.1 (disjoint_left.1 huv (hfz ▸ hz.2 hzD))
  filter_upwards [hD.eventually_forall_of_forall_eventually
    (P := fun p' y => y ∈ D → f y = p' → Q y)
    (fun y hy => by rw [nhds_prod_eq]; exact key y hy)] with p' hp' y hy
  exact hp' y hy hy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
  [ChartedSpace H S] [IsManifold I ∞ S] {n nC nE : ℕ}
  {o : Manifold.Orientation I S} {A : Set S}
  {ch : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))} {ψ : Coords → S × ℝ}
  {χ : Coords → ℝ} {U : Set Coords} {K : Set (S × ℝ)}
  {c : Fin nC → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}
  {e : Fin nE → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}

omit [FiniteDimensional ℝ E] in
/-- A point of a web is reached at finitely many times in `[0, 1]`. -/
theorem finite_fibre (h : IsWebParam n c e) (p : S × ℝ) :
    ({z : (Fin nC ⊕ Fin nE) × ℝ |
      z.2 ∈ Icc (0 : ℝ) 1 ∧ (Sum.elim c e z.1 z.2).proj = p}).Finite := by
  refine ((finite_univ.prod ((finite_singleton (0 : ℝ)).insert 1)).union
    (finite_univ.biUnion fun k _ => ((Set.finite_empty (α := ℝ)).union
      (?_ : {t ∈ Ioo (0 : ℝ) 1 | (Sum.elim c e k t).proj = p}.Finite)).image (Prod.mk k))).subset ?_
  · refine Set.Subsingleton.finite fun t ht t' ht' => ?_
    rcases k with i | j
    · obtain ⟨-, m, rfl⟩ := h.2.2.1 i i t t' (ht.2.trans ht'.2.symm)
      have h1 : (-1 : ℝ) < m ∧ (m : ℝ) < 1 :=
        ⟨by linarith [ht.1.2, ht'.1.1], by linarith [ht.1.1, ht'.1.2]⟩
      have h2 : m = 0 := by
        have : (-1 : ℤ) < m ∧ m < 1 := by exact_mod_cast h1
        omega
      simp [h2]
    · rcases h.2.2.2.2.1 j j t (Ioo_subset_Icc_self ht.1) t' (Ioo_subset_Icc_self ht'.1)
        (ht.2.trans ht'.2.symm) with ⟨-, h2⟩ | ⟨h2, -, -⟩
      · exact h2
      · rcases h2 with h2 | h2
        · exact absurd h2 ht.1.1.ne'
        · exact absurd h2 ht.1.2.ne
  · rintro ⟨k, t⟩ ⟨ht, hp⟩
    by_cases h1 : t ∈ Ioo (0 : ℝ) 1
    · exact .inr (mem_biUnion (mem_univ k) ⟨t, .inr ⟨h1, hp⟩, rfl⟩)
    · refine .inl ⟨mem_univ k, ?_⟩
      rcases eq_or_lt_of_le ht.1 with h0 | h0
      · exact .inr h0.symm
      · exact .inl (le_antisymm ht.2 (not_lt.1 fun h2 => h1 ⟨h0, h2⟩))

namespace IsSweepWindow

variable (hw : IsSweepWindow o A ch ψ χ U K)
include hw

/-- Near a time at which a framed curve is in the chart its coordinates are smooth on an interval,
with the velocity as derivative. -/
theorem exists_coord_interval {F : ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)} {s : Set ℝ}
    (hF : IsFramedCurve F s) {l r t : ℝ} (hlr : l < r) (hsub : Icc l r ⊆ s) (ht : t ∈ Icc l r)
    (hr : (F t).proj ∈ range ψ) :
    ∃ a b, a < b ∧ t ∈ Icc a b ∧ Icc a b ∈ 𝓝[Icc l r] t ∧ Icc a b ⊆ Icc l r ∧
      (∀ u ∈ Icc a b, (F u).proj ∈ range ψ) ∧
      ContDiffOn ℝ ∞ (fun u => fibreInv ψ (F u).proj) (Icc a b) ∧
      derivWithin (fun u => fibreInv ψ (F u).proj) (Icc a b) t = curveCoord ψ F s t := by
  have hev : ∀ᶠ u in 𝓝[Icc l r] t, (F u).proj ∈ range ψ :=
    ((hF.1.continuousOn.mono hsub) t ht).eventually
      (hw.isWallChart.isFibreChart.isOpen_range.mem_nhds hr)
  obtain ⟨η, hη, hball⟩ := Metric.mem_nhdsWithin_iff.1 hev
  have hab : max l (t - η / 2) < min r (t + η / 2) := by
    rw [max_lt_iff, lt_min_iff, lt_min_iff]
    exact ⟨⟨hlr, by linarith [ht.1]⟩, by linarith [ht.2], by linarith⟩
  have hsub' : Icc (max l (t - η / 2)) (min r (t + η / 2)) ⊆ Icc l r :=
    Icc_subset_Icc (le_max_left _ _) (min_le_left _ _)
  have hran : ∀ u ∈ Icc (max l (t - η / 2)) (min r (t + η / 2)), (F u).proj ∈ range ψ :=
    fun u hu => hball ⟨by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [(max_le_iff.1 hu.1).2, (le_min_iff.1 hu.2).2], hsub' hu⟩
  have htab : t ∈ Icc (max l (t - η / 2)) (min r (t + η / 2)) :=
    ⟨max_le ht.1 (by linarith), le_min ht.2 (by linarith)⟩
  refine ⟨_, _, hab, htab, ?_, hsub', hran, contDiffOn_euclidean.2 fun i => hw.contDiffOn_coord hF
    (hsub'.trans hsub) hran i, ?_⟩
  · refine mem_of_superset (inter_mem_nhdsWithin _ (Metric.ball_mem_nhds t (half_pos hη)))
      fun u hu => ?_
    obtain ⟨hu, hu'⟩ := hu
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hu'
    exact ⟨max_le hu.1 (by linarith), le_min hu.2 (by linarith)⟩
  · exact ((hw.hasDerivWithinAt_curveCoord hF (hsub ht) hr).mono
      (hsub'.trans hsub)).derivWithin (uniqueDiffOn_Icc hab t htab)

variable [T2Space S] (hp : IsWebParam n c e) {δ : ℝ} (hg : IsSweepGeneric ψ U δ c e)
  {q : Coords} (hqU : q ∈ U) (hqδ : |q 0| ≤ δ)
include hp hg hqU hqδ

omit [T2Space S] in
/-- Near a time at which a circle or an edge is at the point `q` the velocity is across the wall,
except possibly at this time. -/
theorem eventually_velocity_zero {k : Fin nC ⊕ Fin nE} {t : ℝ}
    (ht : t ∈ Sum.elim (fun _ => univ) (fun _ => Icc (0 : ℝ) 1) k)
    (hkt : (Sum.elim c e k t).proj = ψ q) :
    ∀ᶠ u in 𝓝[Sum.elim (fun _ => univ) (fun _ => Icc (0 : ℝ) 1) k] t,
      curveCoord ψ (Sum.elim c e k) (Sum.elim (fun _ => univ) (fun _ => Icc (0 : ℝ) 1) k) u 0 = 0 →
        u = t := by
  set F := Sum.elim c e k with hFdef
  set s : Set ℝ := Sum.elim (fun _ => univ) (fun _ => Icc (0 : ℝ) 1) k with hs
  have hF : IsFramedCurve F s := by
    rcases k with i | j
    exacts [(hp.1 i).1, (hp.2.1 j).1]
  have hud : UniqueDiffOn ℝ s := by
    rcases k with i | j
    exacts [uniqueDiffOn_univ, uniqueDiffOn_Icc zero_lt_one]
  have hr : (F t).proj ∈ range ψ := hkt ▸ mem_range_self q
  have hU : (F t).proj ∈ ψ '' U := hkt ▸ mem_image_of_mem ψ hqU
  have hx : coordX ψ F t = q 0 := by
    rw [coordX, hkt, hw.isWallChart.isFibreChart.fibreInv_apply]
  have hlev : |coordX ψ F t| ≤ δ := hx ▸ hqδ
  by_cases h0 : curveCoord ψ F s t 0 = 0
  swap
  · filter_upwards [((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0).continuousAt
      |>.comp_continuousWithinAt
        (hw.continuousWithinAt_curveCoord hF hud ht hr)).eventually_ne h0] with u hu h
    exact absurd h hu
  have hnhds : s ∈ 𝓝 t ∧ deriv (deriv (coordX ψ F)) t ≠ 0 := by
    rcases k with i | j
    · exact ⟨univ_mem, hg.circle i t hU hlev
        ((hw.deriv_coordX hF univ_mem hr).trans h0)⟩
    · have ht' : t ∈ Icc (0 : ℝ) 1 := ht
      have hint : t ∈ Ioo (0 : ℝ) 1 := by
        refine ⟨lt_of_le_of_ne ht'.1 fun h => ?_, lt_of_le_of_ne ht'.2 fun h => ?_⟩
        · subst h
          exact (hg.tail j hU hlev).ne' ((hw.derivWithin_coordX hF hud ht hr).trans h0)
        · subst h
          exact (hg.head j hU hlev).ne ((hw.derivWithin_coordX hF hud ht hr).trans h0)
      exact ⟨Icc_mem_nhds hint.1 hint.2, hg.edge j t hint hU hlev
        ((hw.deriv_coordX hF (Icc_mem_nhds hint.1 hint.2) hr).trans h0)⟩
  obtain ⟨hst, hdd⟩ := hnhds
  have hne := (differentiableAt_of_deriv_ne_zero hdd).hasDerivAt.eventually_ne hdd
    (c := (0 : ℝ))
  have hgood : ∀ᶠ u in 𝓝[s] t, (u ≠ t → deriv (coordX ψ F) u ≠ 0) ∧ s ∈ 𝓝 u ∧
      (F u).proj ∈ range ψ := by
    refine ((eventually_nhdsWithin_of_eventually_nhds (eventually_nhdsWithin_iff.1 hne)).and
      ((eventually_nhdsWithin_of_eventually_nhds (eventually_mem_nhds_iff.2 hst)).and
        ((hF.1.continuousOn t ht).eventually
          (hw.isWallChart.isFibreChart.isOpen_range.mem_nhds hr)))).mono fun u hu => hu
  filter_upwards [hgood] with u ⟨hu, hus, hur⟩ hu0
  by_contra hne'
  exact hu hne' ((hw.deriv_coordX hF hus hur).trans hu0)

/-- **Isolation.**  Near the point `q` at the levels no other point of the web is an event, and no
other one is on the level of `q`. -/
theorem eventually_isolated :
    ∀ᶠ q' in 𝓝 q, (q' ∈ sweepEvents ψ U δ c e → q' = q) ∧
      (ψ q' ∈ Sigma.fst '' webFrames c e → q' 0 = q 0 → q' = q) := by
  have hF := hw.isWallChart.isFibreChart
  set γ : Fin nC ⊕ Fin nE → ℝ → S × ℝ := fun k u => (Sum.elim c e k u).proj with hγ
  set dom : Fin nC ⊕ Fin nE → Set ℝ := Sum.elim (fun _ => univ) (fun _ => Icc (0 : ℝ) 1) with hdom
  have hfr : ∀ k, IsFramedCurve (Sum.elim c e k) (dom k) :=
    Sum.rec (fun i => (hp.1 i).1) fun j => (hp.2.1 j).1
  have hsub : ∀ k, Icc (0 : ℝ) 1 ⊆ dom k := Sum.rec (fun _ => subset_univ _) fun _ => subset_rfl
  have hk : ∀ k, ∀ᶠ p in 𝓝 (ψ q), ∀ u ∈ Icc (0 : ℝ) 1, γ k u = p →
      ((u ∈ Ioo (0 : ℝ) 1 ∨ dom k = univ) → deriv (coordX ψ (Sum.elim c e k)) u = 0 → p = ψ q) ∧
      (fibreInv ψ p 0 = q 0 → p = ψ q) := by
    intro k
    refine (eventually_forall_of_preimage isCompact_Icc ((hfr k).1.continuousOn.mono (hsub k))
      (Q := fun u => ((u ∈ Ioo (0 : ℝ) 1 ∨ dom k = univ) →
          deriv (coordX ψ (Sum.elim c e k)) u = 0 → γ k u = ψ q) ∧
        (fibreInv ψ (γ k u) 0 = q 0 → γ k u = ψ q)) fun t ht hkt => ?_).mono
      fun p hp' u hu hup => by simpa only [hup] using hp' u hu hup
    have hr : γ k t ∈ range ψ := ⟨q, hkt.symm⟩
    have hv := hw.eventually_velocity_zero hp hg hqU hqδ (hsub k ht) hkt
    obtain ⟨a, b, hab, htab, hnb, habsub, hran, hsm, -⟩ :=
      hw.exists_coord_interval (hfr k) zero_lt_one (hsub k) ht hr
    obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hv)
    have hint : ∀ u, (u ∈ Ioo (0 : ℝ) 1 ∨ dom k = univ) → dom k ∈ 𝓝 u := fun u hu => by
      rcases hu with hu | hu
      · exact mem_of_superset (Icc_mem_nhds hu.1 hu.2) (hsub k)
      · rw [hu]; exact univ_mem
    filter_upwards [hnb, self_mem_nhdsWithin,
      eventually_nhdsWithin_of_eventually_nhds (Metric.ball_mem_nhds t hη)] with u hu hu01 hd
    refine ⟨fun hui hu0 => ?_, fun hlev => ?_⟩
    · rw [hball hd (hsub k hu01)
        ((hw.deriv_coordX (hfr k) (hint u hui) (hran u hu)).symm.trans hu0)]
      exact hkt
    by_contra hne
    have hut : u ≠ t := fun h => hne (h ▸ hkt)
    have hlt : min u t < max u t := min_lt_max.2 hut
    have hIcc : Icc (min u t) (max u t) ⊆ Icc a b :=
      Icc_subset_Icc (le_min hu.1 htab.1) (max_le hu.2 htab.2)
    have hlev' : fibreInv ψ (γ k u) 0 = fibreInv ψ (γ k t) 0 := by
      rw [hlev]
      show q 0 = fibreInv ψ ((Sum.elim c e k t).proj) 0
      rw [hkt, hF.fibreInv_apply]
    obtain ⟨z, hz, hz0⟩ := exists_deriv_eq_zero hlt
      (f := fun u => fibreInv ψ (γ k u) 0)
      (((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0).comp_continuousOn hsm.continuousOn).mono
        hIcc)
      (by rcases le_total u t with h | h
          · simpa [min_eq_left h, max_eq_right h] using hlev'
          · simpa [min_eq_right h, max_eq_left h] using hlev'.symm)
    have hzab := hIcc (Ioo_subset_Icc_self hz)
    have hz01 := habsub hzab
    have hzd : dist z t < η := by
      rw [Real.dist_eq, abs_lt] at hd
      rw [Real.dist_eq, abs_lt]
      constructor
      · rcases le_total u t with h | h <;> simp [h] at hz <;> linarith [hz.1, hz.2]
      · rcases le_total u t with h | h <;> simp [h] at hz <;> linarith [hz.1, hz.2]
    have hzI : z ∈ Ioo (0 : ℝ) 1 :=
      ⟨lt_of_le_of_lt (le_min hu01.1 ht.1) hz.1, lt_of_lt_of_le hz.2 (max_le hu01.2 ht.2)⟩
    have := hball hzd (hsub k hz01)
      ((hw.deriv_coordX (hfr k) (hint z (.inl hzI)) (hran z hzab)).symm.trans hz0)
    subst this
    rcases le_total u z with h | h <;> simp [h] at hz
  have hends : ∀ᶠ p in 𝓝 (ψ q), ∀ x, (endFrame e x).proj = p → p = ψ q := by
    refine eventually_all.2 fun x => ?_
    by_cases hx : (endFrame e x).proj = ψ q
    · exact .of_forall fun p hp' => hp'.symm.trans hx
    · exact (eventually_ne_nhds (Ne.symm hx)).mono fun p hp' h => absurd h.symm hp'
  filter_upwards [hF.contMDiff.continuous.continuousAt.eventually ((eventually_all.2 hk).and hends)]
    with q' hq'
  obtain ⟨hq', hend⟩ := hq'
  refine ⟨?_, fun hW hlev => ?_⟩
  · rintro ⟨-, -, ⟨i, u, hu, hu0⟩ | ⟨j, u, hu, hu', hu0⟩ | ⟨x, hx⟩⟩
    · have hper : Function.Periodic (c i) 1 := (hp.1 i).2.1
      have hfr' : c i (Int.fract u) = c i u := by
        rw [Int.fract]
        simpa using hper.sub_int_mul_eq (x := u) ⌊u⌋
      refine hF.injective (((hq' (.inl i)) (Int.fract u)
        ⟨Int.fract_nonneg u, (Int.fract_lt_one u).le⟩
        ((congrArg Bundle.TotalSpace.proj hfr').trans hu)).1 (.inr rfl) ?_)
      have hX : (fun r => coordX ψ (c i) (r - (⌊u⌋ : ℝ))) = coordX ψ (c i) := funext fun r =>
        congrArg (fun z => fibreInv ψ (Bundle.TotalSpace.proj z) 0)
          (by simpa using hper.sub_int_mul_eq (x := r) ⌊u⌋)
      show deriv (coordX ψ (c i)) (Int.fract u) = 0
      rw [Int.fract, ← deriv_comp_sub_const, hX]
      exact hu0
    · exact hF.injective (((hq' (.inr j)) u (Ioo_subset_Icc_self hu) hu').1 (.inl hu) hu0)
    · exact hF.injective (hend x hx)
  · have h0 : fibreInv ψ (ψ q') 0 = q 0 := by rw [hF.fibreInv_apply]; exact hlev
    refine hF.injective ?_
    rcases mem_fst_webFrames_iff.1 hW with ⟨i, u, hu⟩ | ⟨j, u, hu, hu'⟩
    · have hfr' : c i (Int.fract u) = c i u := by
        rw [Int.fract]
        simpa using Function.Periodic.sub_int_mul_eq (hp.1 i).2.1 (x := u) ⌊u⌋
      exact ((hq' (.inl i)) (Int.fract u) ⟨Int.fract_nonneg u, (Int.fract_lt_one u).le⟩
        ((congrArg Bundle.TotalSpace.proj hfr').trans hu)).2 h0
    · exact ((hq' (.inr j)) u hu hu').2 h0

omit [T2Space S] in
/-- Two passages through `q` meet near it only there, after almost every level map. -/
theorem eventually_pair_injective {k k' : Fin nC ⊕ Fin nE} {t t' : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (ht' : t' ∈ Icc (0 : ℝ) 1) (hkt : (Sum.elim c e k t).proj = ψ q)
    (hkt' : (Sum.elim c e k' t').proj = ψ q) :
    ∀ᶠ ε in (cofinite : Filter ℝ),
      ∀ᶠ z in (𝓝[Icc (0 : ℝ) 1] t) ×ˢ (𝓝[Icc (0 : ℝ) 1] t'),
        levelMap ε (fibreInv ψ (Sum.elim c e k z.1).proj) =
          levelMap ε (fibreInv ψ (Sum.elim c e k' z.2).proj) →
        (Sum.elim c e k z.1).proj = (Sum.elim c e k' z.2).proj := by
  have hF := hw.isWallChart.isFibreChart
  set dom : Fin nC ⊕ Fin nE → Set ℝ := Sum.elim (fun _ => univ) (fun _ => Icc (0 : ℝ) 1) with hdom
  have hfr : ∀ k, IsFramedCurve (Sum.elim c e k) (dom k) :=
    Sum.rec (fun i => (hp.1 i).1) fun j => (hp.2.1 j).1
  have hr : (Sum.elim c e k t).proj ∈ range ψ := hkt ▸ mem_range_self q
  have hinj : ∀ (k : Fin nC ⊕ Fin nE) (l r t : ℝ), l < r → Icc l r ⊆ dom k → t ∈ Icc l r →
      (Sum.elim c e k t).proj ∈ range ψ → ∀ᶠ ε in (cofinite : Filter ℝ),
      ∀ᶠ z in (𝓝[Icc l r] t) ×ˢ (𝓝[Icc l r] t),
        levelMap ε (fibreInv ψ (Sum.elim c e k z.1).proj) =
          levelMap ε (fibreInv ψ (Sum.elim c e k z.2).proj) → z.1 = z.2 := by
    intro k l r t hlr hsub ht hr
    obtain ⟨a, b, hab, htab, hnb, -, -, hsm, hd⟩ :=
      hw.exists_coord_interval (hfr k) hlr hsub ht hr
    filter_upwards [eventually_levelMap_ne_zero (hw.curveCoord_ne_zero (hfr k) (hsub ht) hr)]
      with ε hε
    have hne : derivWithin (fun u => levelMap ε (fibreInv ψ (Sum.elim c e k u).proj)) (Icc a b) t ≠
        0 := by
      refine ne_of_eq_of_ne ((((levelMap ε).hasFDerivAt.comp_hasDerivWithinAt t
        (hsm.differentiableOn (by simp) t htab).hasDerivWithinAt).derivWithin
          (uniqueDiffOn_Icc hab t htab)).trans (by rw [hd])) hε
    exact (eventually_injective hab htab ((levelMap ε).contDiff.comp_contDiffOn hsm)
      hne).filter_mono (prod_mono (nhdsWithin_le_of_mem hnb) (nhdsWithin_le_of_mem hnb))
  rcases k with i | j <;> rcases k' with i' | j'
  · obtain ⟨rfl, m, rfl⟩ := hp.2.2.1 i i' t t' (hkt.trans hkt'.symm)
    filter_upwards [hinj (.inl i) (t - 1) (t + 1) t (by linarith) (subset_univ _)
      ⟨by linarith, by linarith⟩ hr] with ε hε
    rw [nhdsWithin_eq_nhds.2 (Icc_mem_nhds (by linarith) (by linarith))] at hε
    have hT : Tendsto (fun z : ℝ × ℝ => (z.1, z.2 - m))
        ((𝓝[Icc (0 : ℝ) 1] t) ×ˢ (𝓝[Icc (0 : ℝ) 1] (t + m))) (𝓝 t ×ˢ 𝓝 t) :=
      Tendsto.prodMap (f := id) (g := fun u : ℝ => u - (m : ℝ)) nhdsWithin_le_nhds
        (((continuous_id.sub continuous_const).tendsto' (t + (m : ℝ)) t (by simp)).mono_left
          nhdsWithin_le_nhds)
    filter_upwards [hT.eventually hε] with z hz heq
    have hper : c i (z.2 - m) = c i z.2 := by
      simpa using Function.Periodic.sub_int_mul_eq (hp.1 i).2.1 (x := z.2) m
    simp only [Sum.elim_inl] at hz heq ⊢
    rw [hper] at hz
    rw [hz heq, hper]
  · exact absurd (hkt.trans hkt'.symm) (hp.2.2.2.1 i j' t t' ht')
  · exact absurd (hkt'.trans hkt.symm) (hp.2.2.2.1 i' j t' t ht)
  rcases hp.2.2.2.2.1 j j' t ht t' ht' (hkt.trans hkt'.symm) with ⟨rfl, rfl⟩ | ⟨hb, hb', hint⟩
  · filter_upwards [hinj (.inr j) 0 1 t zero_lt_one subset_rfl ht hr] with ε hε
    filter_upwards [hε] with z hz heq
    rw [hz heq]
  obtain ⟨b, rfl⟩ : ∃ b, t = endTime b := hb.elim (fun h => ⟨false, h⟩) fun h => ⟨true, h⟩
  obtain ⟨b', rfl⟩ : ∃ b', t' = endTime b' := hb'.elim (fun h => ⟨false, h⟩) fun h => ⟨true, h⟩
  have hint' : (endFrame e (j', b')).proj.1 ∈ I.interior S := by
    have h1 : (endFrame e (j', b')).proj = (endFrame e (j, b)).proj := hkt'.trans hkt.symm
    rw [h1]
    exact hint
  obtain ⟨hbb, -, hrays⟩ := (hp.2.2.2.2.2.2.2 (j', b') hint').2 (j, b) (hkt.trans hkt'.symm)
  simp only at hbb
  subst hbb
  rcases hrays with hyx | hrays
  · obtain rfl : j = j' := congrArg Prod.fst hyx
    filter_upwards [hinj (.inr j) 0 1 (endTime b) zero_lt_one subset_rfl ht hr] with ε hε
    filter_upwards [hε] with z hz heq
    rw [hz heq]
  have hud : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  have hr' : (e j' (endTime b)).proj ∈ range ψ := hkt' ▸ mem_range_self q
  have hr₁ : (e j (endTime b)).proj ∈ range ψ := hkt ▸ mem_range_self q
  set v := curveCoord ψ (e j) (Icc 0 1) (endTime b) with hv
  set w := curveCoord ψ (e j') (Icc 0 1) (endTime b) with hwdef
  have hsign : ∀ j, (e j (endTime b)).proj = ψ q → b = false ∧
      0 < curveCoord ψ (e j) (Icc 0 1) (endTime b) 0 ∨ b = true ∧
      curveCoord ψ (e j) (Icc 0 1) (endTime b) 0 < 0 := by
    intro j hj
    have hU : (e j (endTime b)).proj ∈ ψ '' U := hj ▸ mem_image_of_mem ψ hqU
    have hlev : |coordX ψ (e j) (endTime b)| ≤ δ := by
      rw [coordX, hj, hF.fibreInv_apply]
      exact hqδ
    rw [← hw.derivWithin_coordX (hp.2.1 j).1 hud (by cases b <;> simp [endTime])
      (image_subset_range _ _ hU)]
    cases b
    exacts [.inl ⟨rfl, hg.tail j hU hlev⟩, .inr ⟨rfl, hg.head j hU hlev⟩]
  have hw0 : w 0 ≠ 0 := by
    rcases hsign j' hkt' with ⟨-, h⟩ | ⟨-, h⟩
    exacts [h.ne', h.ne]
  have hpos : 0 < v 0 / w 0 := by
    rcases hsign j hkt with ⟨h1, h⟩ | ⟨h1, h⟩ <;> rcases hsign j' hkt' with ⟨h1', h'⟩ | ⟨h1', h'⟩
    · exact div_pos h h'
    · exact absurd (h1.symm.trans h1') Bool.false_ne_true
    · exact absurd (h1'.symm.trans h1) Bool.false_ne_true
    · exact div_pos_of_neg_of_neg h h'
  have hz0 : v - (v 0 / w 0) • w ≠ 0 := by
    intro h0
    rw [sub_eq_zero] at h0
    refine hrays (v 0 / w 0) 0 hpos ?_
    rw [zero_smul, add_zero]
    refine injective_fibreCoord hF (I := I.prod 𝓘(ℝ, ℝ)) hr' ?_
    refine Eq.trans ?_ (map_smul (mfderiv (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, Coords) (fibreInv ψ)
      (e j' (endTime b)).proj) _ _).symm
    have h1 : (e j (endTime b)).proj = (e j' (endTime b)).proj := hkt.trans hkt'.symm
    have h2 : v =
        fibreCoord (I := I.prod 𝓘(ℝ, ℝ)) ψ (e j' (endTime b)).proj (endVelocity e (j, b)) := by
      rw [hv, curveCoord, h1]
      rfl
    exact h2.symm.trans h0
  filter_upwards [eventually_levelMap_ne_zero hz0] with ε hε
  have hd : ∀ j, (e j (endTime b)).proj ∈ range ψ → HasDerivWithinAt
      (fun u => levelMap ε (fibreInv ψ (e j u).proj))
      (levelMap ε (curveCoord ψ (e j) (Icc 0 1) (endTime b))) (Icc 0 1) (endTime b) := fun j hj =>
    (levelMap ε).hasFDerivAt.comp_hasDerivWithinAt _
      (hw.hasDerivWithinAt_curveCoord (hp.2.1 j).1 (by cases b <;> simp [endTime]) hj)
  have hside : Icc (0 : ℝ) 1 ⊆ Ici (endTime b) ∨ Icc (0 : ℝ) 1 ⊆ Iic (endTime b) := by
    cases b
    exacts [.inl fun u hu => hu.1, .inr fun u hu => hu.2]
  refine (eventually_rays_disjoint hside (hd j hr₁) (hd j' hr')
    (congrArg (fun p => levelMap ε (fibreInv ψ p)) (hkt.trans hkt'.symm)) ?_
      fun a _ h => ?_).mono fun z hz heq => ?_
  · intro h0
    exact hw0 (by simpa [levelMap_apply] using congrArg Prod.fst h0)
  · have h1 : v 0 = a * w 0 := by simpa [levelMap_apply] using congrArg Prod.fst h
    refine hε ?_
    rw [map_sub, map_smul, show v 0 / w 0 = a by rw [h1, mul_div_cancel_right₀ a hw0], h, sub_self]
  · obtain ⟨h1, h2⟩ := hz heq
    rw [h1, h2]
    exact hkt.trans hkt'.symm

/-- **Generic `ε` near a point.**  For all but finitely many `ε` the level map is injective on the
web near `q`. -/
theorem eventually_levelMap_injective :
    ∀ᶠ ε in (cofinite : Filter ℝ), ∀ᶠ z in 𝓝 (q, q),
      ψ z.1 ∈ Sigma.fst '' webFrames c e → ψ z.2 ∈ Sigma.fst '' webFrames c e →
        levelMap ε z.1 = levelMap ε z.2 → z.1 = z.2 := by
  have hF := hw.isWallChart.isFibreChart
  set dom : Fin nC ⊕ Fin nE → Set ℝ := Sum.elim (fun _ => univ) (fun _ => Icc (0 : ℝ) 1) with hdom
  have hfr : ∀ k, IsFramedCurve (Sum.elim c e k) (dom k) :=
    Sum.rec (fun i => (hp.1 i).1) fun j => (hp.2.1 j).1
  have hsub : ∀ k, Icc (0 : ℝ) 1 ⊆ dom k := Sum.rec (fun _ => subset_univ _) fun _ => subset_rfl
  have hall : ∀ᶠ ε in (cofinite : Filter ℝ),
      ∀ x ∈ {z : (Fin nC ⊕ Fin nE) × ℝ |
        z.2 ∈ Icc (0 : ℝ) 1 ∧ (Sum.elim c e z.1 z.2).proj = ψ q},
      ∀ y ∈ {z : (Fin nC ⊕ Fin nE) × ℝ |
        z.2 ∈ Icc (0 : ℝ) 1 ∧ (Sum.elim c e z.1 z.2).proj = ψ q},
      ∀ᶠ z in (𝓝[Icc (0 : ℝ) 1] x.2) ×ˢ (𝓝[Icc (0 : ℝ) 1] y.2),
        levelMap ε (fibreInv ψ (Sum.elim c e x.1 z.1).proj) =
          levelMap ε (fibreInv ψ (Sum.elim c e y.1 z.2).proj) →
        (Sum.elim c e x.1 z.1).proj = (Sum.elim c e y.1 z.2).proj :=
    (finite_fibre hp _).eventually_all.2 fun x hx => (finite_fibre hp _).eventually_all.2
      fun y hy => hw.eventually_pair_injective hp hg hqU hqδ hx.1 hy.1 hx.2 hy.2
  filter_upwards [hall] with ε hε
  have hk : ∀ k k', ∀ᶠ p in 𝓝 (ψ q, ψ q), ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      ((Sum.elim c e k z.1).proj, (Sum.elim c e k' z.2).proj) = p →
      levelMap ε (fibreInv ψ (Sum.elim c e k z.1).proj) =
          levelMap ε (fibreInv ψ (Sum.elim c e k' z.2).proj) →
        (Sum.elim c e k z.1).proj = (Sum.elim c e k' z.2).proj := fun k k' =>
    eventually_forall_of_preimage (isCompact_Icc.prod isCompact_Icc)
      ((((hfr k).1.continuousOn.mono (hsub k)).comp continuousOn_fst fun _ h => h.1).prodMk
        (((hfr k').1.continuousOn.mono (hsub k')).comp continuousOn_snd fun _ h => h.2))
      fun z hz heq => by
        rw [nhdsWithin_prod_eq]
        exact hε (k, z.1) ⟨hz.1, congrArg Prod.fst heq⟩ (k', z.2) ⟨hz.2, congrArg Prod.snd heq⟩
  have hψc : Continuous fun z : Coords × Coords => (ψ z.1, ψ z.2) :=
    (hF.contMDiff.continuous.comp continuous_fst).prodMk
      (hF.contMDiff.continuous.comp continuous_snd)
  filter_upwards [hψc.continuousAt.eventually
    (eventually_all.2 fun k => eventually_all.2 (hk k))] with z hz h1 h2 heq
  have hmem : ∀ p, p ∈ Sigma.fst '' webFrames c e →
      ∃ k, ∃ u ∈ Icc (0 : ℝ) 1, (Sum.elim c e k u).proj = p := by
    intro p hp'
    rcases mem_fst_webFrames_iff.1 hp' with ⟨i, u, rfl⟩ | ⟨j, u, hu, rfl⟩
    · refine ⟨.inl i, Int.fract u, ⟨Int.fract_nonneg u, (Int.fract_lt_one u).le⟩,
        congrArg Bundle.TotalSpace.proj ?_⟩
      show c i (Int.fract u) = c i u
      rw [Int.fract]
      simpa using Function.Periodic.sub_int_mul_eq (hp.1 i).2.1 (x := u) ⌊u⌋
    · exact ⟨.inr j, u, hu, rfl⟩
  obtain ⟨k, u, hu, hku⟩ := hmem _ h1
  obtain ⟨k', u', hu', hku'⟩ := hmem _ h2
  refine hF.injective ?_
  rw [← hku, ← hku']
  refine hz k k' (u, u') ⟨hu, hu'⟩ (by rw [hku, hku']) ?_
  simpa [hku, hku', hF.fibreInv_apply] using heq

end IsSweepWindow

end Skein.SLnCut
