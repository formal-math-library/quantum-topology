/-
The code of the plane diagram of a tangle is constant along an isotopy of plane diagrams.
-/
import Canon.Lemmas.Tangle.CrossingMatch
import Canon.Lemmas.Tangle.CrossingCount
import Canon.Lemmas.Tangle.LocalChange
import Canon.Lemmas.Reidemeister.Assembly
import Canon.Lemmas.Reidemeister.Smooth.DividedDifference

/-!
# The code of a tangle diagram is constant along an isotopy of plane diagrams

Let `F` be a smooth family of tangles with fixed end points whose member `F u₀` is in generic
position.  The crossings of `F u₀` are transversal double points of the projection, so each of
them persists in the nearby members, and the parameters of its two branches can be followed
(`Reidemeister.Smooth.exists_crossing`); the nearby members have no other crossings
(`TangleB.IsSmoothFamily.eventually_encard_crossings_le`).  The followed parameters stay close to
the original ones, closer than half the least distance between two passages of `F u₀` through
crossings, so that the passages keep their order along every component; the branch in front and
the sign of the pair of projected velocities at a crossing do not change either, by continuity.
Hence the crossings of every nearby member in generic position are matched with those of `F u₀`
(`TangleB.IsSmoothFamily.eventually_exists_isCrossingMatch`), and the two tangles have the same
codes (`TangleB.RawPD.Presents.of_isCrossingMatch`).

A code is therefore locally constant, hence constant, along a family of tangles in generic
position.

## Main results

* `TangleB.IsSmoothFamily.eventually_exists_isCrossingMatch`: the crossings of the members near a
  member in generic position are matched with its crossings.
* `TangleB.RawPD.Presents.of_genericJoined`: a code of a tangle is a code of every tangle to which
  it is carried by a smooth family of tangles in generic position with fixed end points.
-/

open Set Filter Topology
open scoped ContDiff

namespace TangleB

variable {k l a b : ℕ}

/-! ### Finitely many parameters on the line and on the circle are uniformly apart -/

/-- The distances of a real number to the integers, the number itself excepted, are bounded
below by a positive number. -/
theorem exists_pos_le_abs_add_intCast (x : ℝ) :
    ∃ η > 0, ∀ z : ℤ, x + z ≠ 0 → η ≤ |x + z| := by
  by_cases hx : Int.fract x = 0
  · refine ⟨1, one_pos, fun z hz => ?_⟩
    have hxe : x = ⌊x⌋ := by
      have := Int.fract_add_floor x
      linarith
    have hm : x + z = ((⌊x⌋ + z : ℤ) : ℝ) := by
      push_cast
      rw [← hxe]
    rw [hm] at hz ⊢
    have hm0 : ⌊x⌋ + z ≠ 0 := fun h0 => hz (by rw [h0]; simp)
    have h1 := Int.one_le_abs hm0
    rw [← Int.cast_abs]
    exact_mod_cast h1
  · have h0 : 0 < Int.fract x := lt_of_le_of_ne (Int.fract_nonneg x) (Ne.symm hx)
    have h1 : Int.fract x < 1 := Int.fract_lt_one x
    refine ⟨min (Int.fract x) (1 - Int.fract x), lt_min h0 (by linarith), fun z _ => ?_⟩
    have hm : x + z = Int.fract x + ((⌊x⌋ + z : ℤ) : ℝ) := by
      push_cast
      linarith [Int.fract_add_floor x]
    rw [hm]
    rcases le_or_gt 0 (⌊x⌋ + z) with hpos | hneg
    · have h2 : (0 : ℝ) ≤ ((⌊x⌋ + z : ℤ) : ℝ) := by exact_mod_cast hpos
      rw [abs_of_nonneg (by linarith)]
      exact (min_le_left _ _).trans (by linarith)
    · have h2 : ((⌊x⌋ + z : ℤ) : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hneg
      rw [abs_of_neg (by linarith)]
      exact (min_le_right _ _).trans (by linarith)

/-- The translates by integers of finitely many real numbers are uniformly apart: two of them
that are different differ by at least a fixed positive number. -/
theorem exists_pos_forall_le_abs_add_intCast_sub {ι : Type*} [Finite ι] (t : ι → ℝ) :
    ∃ η > 0, ∀ (q q' : ι) (n n' : ℤ), t q + n ≠ t q' + n' →
      2 * η ≤ |t q + n - (t q' + n')| := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨1, one_pos, fun q => isEmptyElim q⟩
  choose g hg0 hg using fun p : ι × ι => exists_pos_le_abs_add_intCast (t p.1 - t p.2)
  obtain ⟨p₀, hp₀⟩ := Finite.exists_min g
  refine ⟨g p₀ / 2, half_pos (hg0 p₀), fun q q' n n' hne => ?_⟩
  have e : t q + n - (t q' + n') = t q - t q' + ((n - n' : ℤ) : ℝ) := by
    push_cast
    ring
  rw [e]
  have h1 := hg (q, q') (n - n') (by rw [← e]; exact sub_ne_zero.2 hne)
  linarith [hp₀ (q, q')]

/-! ### The crossings of the members near a member in generic position -/

/-- **The crossings of nearby members are matched.**  If a member `F u₀` of a smooth family of
tangles with fixed end points is in generic position, then the crossings of every member in
generic position close enough to it are matched with the crossings of `F u₀`. -/
theorem IsSmoothFamily.eventually_exists_isCrossingMatch {F : ℝ → TangleB k l}
    (hF : IsSmoothFamily F) (hE : HasFixedEnds F) {u₀ : ℝ} (hg : (F u₀).HasGenericProjection) :
    ∀ᶠ u in 𝓝 u₀, (F u).HasGenericProjection →
      ∃ R : Fin k ⊕ Fin l → ℝ → ℝ → Prop, IsCrossingMatch (F u₀) (F u) R := by
  classical
  have hfin := finite_crossings_of_hasGenericProjection hg
  have : Finite (F u₀).crossings := hfin.to_subtype
  -- the two branches through each crossing
  have hdata : ∀ x : (F u₀).crossings, ∃ (κ κ' : Fin k ⊕ Fin l) (τ τ' : ℝ),
      τ ∈ Icc (0 : ℝ) 1 ∧ τ' ∈ Icc (0 : ℝ) 1 ∧
      familyCurve F κ u₀ τ ≠ familyCurve F κ' u₀ τ' ∧
      projCurve F κ u₀ τ = x ∧ projCurve F κ' u₀ τ' = x := by
    rintro ⟨x, p, hp, q, hq, hpq, hpx, hqx⟩
    obtain ⟨κ, τ, hτ, rfl⟩ := EventBigon.exists_familyCurve_eq_of_mem_carrier F u₀ hp
    obtain ⟨κ', τ', hτ', rfl⟩ := EventBigon.exists_familyCurve_eq_of_mem_carrier F u₀ hq
    exact ⟨κ, κ', τ, τ', hτ, hτ', hpq, hpx, hqx⟩
  choose κa κb ta tb hta htb hne₀ hpa hpb using hdata
  have hda : ∀ x, ta x ∈ familyDomain (κa x) := fun x => mem_familyDomain_of_mem_Icc _ (hta x)
  have hdb : ∀ x, tb x ∈ familyDomain (κb x) := fun x => mem_familyDomain_of_mem_Icc _ (htb x)
  have hproj₀ : ∀ x, projCurve F (κa x) u₀ (ta x) = projCurve F (κb x) u₀ (tb x) := fun x =>
    (hpa x).trans (hpb x).symm
  -- the two branches of each crossing are followed in the nearby members
  have hcont : ∀ x : (F u₀).crossings, ∃ α β : ℝ → ℝ, Tendsto α (𝓝 u₀) (𝓝 (ta x)) ∧
      Tendsto β (𝓝 u₀) (𝓝 (tb x)) ∧
      ∀ᶠ u in 𝓝 u₀, projCurve F (κa x) u (α u) = projCurve F (κb x) u (β u) := by
    intro x
    have htr : det2L (deriv (projCurve F (κa x) u₀) (ta x))
        (deriv (projCurve F (κb x) u₀) (tb x)) ≠ 0 := by
      rw [det2L_apply, deriv_projCurve, deriv_projCurve]
      exact hg.2.1 _ ((mem_jets_iff_familyCurve F u₀).2 ⟨κa x, ta x, hda x, rfl⟩) _
        ((mem_jets_iff_familyCurve F u₀).2 ⟨κb x, tb x, hdb x, rfl⟩) (hne₀ x) (hproj₀ x)
    obtain ⟨α, β, hα, hβ, ⟨α', β', hα', hβ', -⟩, hloc⟩ :=
      Reidemeister.Smooth.exists_crossing isAreaForm_det2L (hF.contDiff_projCurve (κa x))
        (hF.contDiff_projCurve (κb x)) (hproj₀ x) htr
    obtain ⟨δ, -, -, ε, hε, hall⟩ := hloc 1 one_pos
    refine ⟨α, β, by rw [← hα]; exact hα'.continuousAt, by rw [← hβ]; exact hβ'.continuousAt, ?_⟩
    filter_upwards [Metric.ball_mem_nhds u₀ hε] with u hu
    exact (hall u (by simpa [Real.dist_eq] using hu)).2.2.1
  choose αa αb hαa hαb hαβ using hcont
  -- the lists of the passages through the crossings
  let κ : (F u₀).crossings × Bool → Fin k ⊕ Fin l := fun q => cond q.2 (κb q.1) (κa q.1)
  let w₀ : (F u₀).crossings × Bool → ℝ := fun q => cond q.2 (tb q.1) (ta q.1)
  let w : ℝ → (F u₀).crossings × Bool → ℝ := fun u q => cond q.2 (αb q.1 u) (αa q.1 u)
  have hw₀ : ∀ q, Tendsto (fun u => w u q) (𝓝 u₀) (𝓝 (w₀ q)) := by
    rintro ⟨x, b⟩
    cases b
    · exact hαa x
    · exact hαb x
  -- the list of the crossings of `F u₀`
  have hL₀ : IsCrossingList (F u₀) κ w₀ := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rintro ⟨x, b⟩
      cases b
      · exact hda x
      · exact hdb x
    · intro x
      change (F u₀).curve (κa x) (ta x) ≠ (F u₀).curve (κb x) (tb x)
      rw [curve_family, curve_family]
      exact hne₀ x
    · intro x
      change proj ((F u₀).curve (κa x) (ta x)) = proj ((F u₀).curve (κb x) (tb x))
      rw [curve_family, curve_family]
      exact hproj₀ x
    · intro x x' hxx
      have hxx' : proj ((F u₀).curve (κa x) (ta x)) = proj ((F u₀).curve (κa x') (ta x')) := hxx
      rw [curve_family, curve_family] at hxx'
      exact Subtype.ext ((hpa x).symm.trans (hxx'.trans (hpa x')))
    · intro c hc
      refine ⟨⟨c, hc⟩, ?_⟩
      change proj ((F u₀).curve (κa ⟨c, hc⟩) (ta ⟨c, hc⟩)) = c
      rw [curve_family]
      exact hpa ⟨c, hc⟩
  -- the followed parameters stay in the parameter sets
  have e2a : ∀ x, ∀ᶠ u in 𝓝 u₀, αa x u ∈ familyDomain (κa x) := fun x =>
    (hαa x).eventually
      (eventually_mem_familyDomain_of_ne F u₀ (hda x) (hdb x) (hne₀ x) (hproj₀ x))
  have e2b : ∀ x, ∀ᶠ u in 𝓝 u₀, αb x u ∈ familyDomain (κb x) := fun x =>
    (hαb x).eventually
      (eventually_mem_familyDomain_of_ne F u₀ (hdb x) (hda x) (hne₀ x).symm (hproj₀ x).symm)
  -- the followed points
  have hPa : ∀ x, Tendsto (fun u => familyCurve F (κa x) u (αa x u)) (𝓝 u₀)
      (𝓝 (familyCurve F (κa x) u₀ (ta x))) := fun x =>
    ((hF.contDiff_familyCurve (κa x)).continuous.tendsto (u₀, ta x)).comp
      (tendsto_id.prodMk_nhds (hαa x))
  have hPb : ∀ x, Tendsto (fun u => familyCurve F (κb x) u (αb x u)) (𝓝 u₀)
      (𝓝 (familyCurve F (κb x) u₀ (tb x))) := fun x =>
    ((hF.contDiff_familyCurve (κb x)).continuous.tendsto (u₀, tb x)).comp
      (tendsto_id.prodMk_nhds (hαb x))
  -- the two followed branches stay different points
  have e4 : ∀ x, ∀ᶠ u in 𝓝 u₀,
      familyCurve F (κa x) u (αa x u) ≠ familyCurve F (κb x) u (αb x u) := fun x =>
    ((hPa x).prodMk_nhds (hPb x)).eventually (isClosed_diagonal.isOpen_compl.mem_nhds (hne₀ x))
  -- the followed crossings stay apart
  obtain ⟨U, hU, hdisj⟩ := hfin.t2_separation
  have e5 : ∀ x : (F u₀).crossings, ∀ᶠ u in 𝓝 u₀, projCurve F (κa x) u (αa x u) ∈ U x := by
    intro x
    have hX : Tendsto (fun u => projCurve F (κa x) u (αa x u)) (𝓝 u₀) (𝓝 (x : ℝ × ℝ)) := by
      rw [← hpa x]
      exact ((hF.contDiff_projCurve (κa x)).continuous.tendsto (u₀, ta x)).comp
        (tendsto_id.prodMk_nhds (hαa x))
    exact hX.eventually ((hU x).2.mem_nhds (hU x).1)
  -- the followed parameters stay close
  obtain ⟨η, hη, hgap⟩ := exists_pos_forall_le_abs_add_intCast_sub w₀
  have e1 : ∀ q, ∀ᶠ u in 𝓝 u₀, |w u q - w₀ q| < η := by
    intro q
    filter_upwards [(hw₀ q).eventually (Metric.ball_mem_nhds _ hη)] with u hu
    rwa [Real.dist_eq] at hu
  -- the branch in front stays in front
  have e7 : ∀ x, ∀ᶠ u in 𝓝 u₀,
      ((familyCurve F (κa x) u₀ (ta x)).2.1 < (familyCurve F (κb x) u₀ (tb x)).2.1 →
        (familyCurve F (κa x) u (αa x u)).2.1 < (familyCurve F (κb x) u (αb x u)).2.1) ∧
      ((familyCurve F (κb x) u₀ (tb x)).2.1 < (familyCurve F (κa x) u₀ (ta x)).2.1 →
        (familyCurve F (κb x) u (αb x u)).2.1 < (familyCurve F (κa x) u (αa x u)).2.1) := by
    intro x
    have hc : Continuous fun p : ℝ × ℝ × ℝ => p.2.1 := continuous_fst.comp continuous_snd
    have ha := (hc.tendsto _).comp (hPa x)
    have hb := (hc.tendsto _).comp (hPb x)
    have h1 : ∀ᶠ u in 𝓝 u₀,
        (familyCurve F (κa x) u₀ (ta x)).2.1 < (familyCurve F (κb x) u₀ (tb x)).2.1 →
        (familyCurve F (κa x) u (αa x u)).2.1 < (familyCurve F (κb x) u (αb x u)).2.1 := by
      by_cases hlt : (familyCurve F (κa x) u₀ (ta x)).2.1 < (familyCurve F (κb x) u₀ (tb x)).2.1
      · exact (ha.eventually_lt hb hlt).mono fun u hu _ => hu
      · exact Eventually.of_forall fun u h => absurd h hlt
    have h2 : ∀ᶠ u in 𝓝 u₀,
        (familyCurve F (κb x) u₀ (tb x)).2.1 < (familyCurve F (κa x) u₀ (ta x)).2.1 →
        (familyCurve F (κb x) u (αb x u)).2.1 < (familyCurve F (κa x) u (αa x u)).2.1 := by
      by_cases hlt : (familyCurve F (κb x) u₀ (tb x)).2.1 < (familyCurve F (κa x) u₀ (ta x)).2.1
      · exact (hb.eventually_lt ha hlt).mono fun u hu _ => hu
      · exact Eventually.of_forall fun u h => absurd h hlt
    exact h1.and h2
  -- the pair of the projected velocities keeps its sign
  have hvel : ∀ y : Fin k ⊕ Fin l,
      Continuous fun p : ℝ × ℝ => deriv (familyCurve F y p.1) p.2 := fun y =>
    (Reidemeister.Smooth.contDiff_deriv_snd (hF.contDiff_familyCurve y)).continuous
  have hdetc : Continuous fun p : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => det2 (proj p.1) (proj p.2) := by
    unfold det2 proj
    fun_prop
  have e8 : ∀ x, ∀ᶠ u in 𝓝 u₀,
      (0 < det2 (proj (deriv (familyCurve F (κa x) u₀) (ta x)))
          (proj (deriv (familyCurve F (κb x) u₀) (tb x))) →
        0 < det2 (proj (deriv (familyCurve F (κa x) u) (αa x u)))
          (proj (deriv (familyCurve F (κb x) u) (αb x u)))) ∧
      (det2 (proj (deriv (familyCurve F (κa x) u₀) (ta x)))
          (proj (deriv (familyCurve F (κb x) u₀) (tb x))) < 0 →
        det2 (proj (deriv (familyCurve F (κa x) u) (αa x u)))
          (proj (deriv (familyCurve F (κb x) u) (αb x u))) < 0) := by
    intro x
    have hVa : Tendsto (fun u => deriv (familyCurve F (κa x) u) (αa x u)) (𝓝 u₀)
        (𝓝 (deriv (familyCurve F (κa x) u₀) (ta x))) :=
      ((hvel (κa x)).tendsto (u₀, ta x)).comp (tendsto_id.prodMk_nhds (hαa x))
    have hVb : Tendsto (fun u => deriv (familyCurve F (κb x) u) (αb x u)) (𝓝 u₀)
        (𝓝 (deriv (familyCurve F (κb x) u₀) (tb x))) :=
      ((hvel (κb x)).tendsto (u₀, tb x)).comp (tendsto_id.prodMk_nhds (hαb x))
    have hD := (hdetc.tendsto _).comp (hVa.prodMk_nhds hVb)
    have h1 : ∀ᶠ u in 𝓝 u₀,
        0 < det2 (proj (deriv (familyCurve F (κa x) u₀) (ta x)))
          (proj (deriv (familyCurve F (κb x) u₀) (tb x))) →
        0 < det2 (proj (deriv (familyCurve F (κa x) u) (αa x u)))
          (proj (deriv (familyCurve F (κb x) u) (αb x u))) := by
      by_cases hlt : 0 < det2 (proj (deriv (familyCurve F (κa x) u₀) (ta x)))
          (proj (deriv (familyCurve F (κb x) u₀) (tb x)))
      · exact ((tendsto_const_nhds (x := (0 : ℝ))).eventually_lt hD hlt).mono fun u hu _ => hu
      · exact Eventually.of_forall fun u h => absurd h hlt
    have h2 : ∀ᶠ u in 𝓝 u₀,
        det2 (proj (deriv (familyCurve F (κa x) u₀) (ta x)))
          (proj (deriv (familyCurve F (κb x) u₀) (tb x))) < 0 →
        det2 (proj (deriv (familyCurve F (κa x) u) (αa x u)))
          (proj (deriv (familyCurve F (κb x) u) (αb x u))) < 0 := by
      by_cases hlt : det2 (proj (deriv (familyCurve F (κa x) u₀) (ta x)))
          (proj (deriv (familyCurve F (κb x) u₀) (tb x))) < 0
      · exact (hD.eventually_lt (tendsto_const_nhds (x := (0 : ℝ))) hlt).mono fun u hu _ => hu
      · exact Eventually.of_forall fun u h => absurd h hlt
    exact h1.and h2
  filter_upwards [eventually_all.2 e2a, eventually_all.2 e2b, eventually_all.2 hαβ,
    eventually_all.2 e4, eventually_all.2 e5, eventually_all.2 e1, eventually_all.2 e7,
    eventually_all.2 e8, hF.eventually_encard_crossings_le hg]
    with u h2a h2b h3 h4 h5 h1 h7 h8 h6 hgu
  -- the list of the crossings of `F u`
  have hinj : Function.Injective fun x : (F u₀).crossings =>
      projCurve F (κa x) u (αa x u) := by
    intro x x' hxx
    by_contra hne
    have hd := hdisj x.2 x'.2 fun h => hne (Subtype.ext h)
    have hxx' : projCurve F (κa x) u (αa x u) = projCurve F (κa x') u (αa x' u) := hxx
    exact (disjoint_left.1 hd) (h5 x) (hxx' ▸ h5 x')
  have hmemcr : ∀ x, projCurve F (κa x) u (αa x u) ∈ (F u).crossings := fun x =>
    ⟨_, EventBigon.familyCurve_mem_carrier F u (κa x) (h2a x), _,
      EventBigon.familyCurve_mem_carrier F u (κb x) (h2b x), h4 x, rfl, (h3 x).symm⟩
  have hrange : range (fun x : (F u₀).crossings => projCurve F (κa x) u (αa x u)) =
      (F u).crossings := by
    refine (finite_range _).eq_of_subset_of_encard_le (range_subset_iff.2 hmemcr) ?_
    exact h6.trans hinj.encard_range
  have hL : IsCrossingList (F u) κ (w u) := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rintro ⟨x, b⟩
      cases b
      · exact h2a x
      · exact h2b x
    · intro x
      change (F u).curve (κa x) (αa x u) ≠ (F u).curve (κb x) (αb x u)
      rw [curve_family, curve_family]
      exact h4 x
    · intro x
      change proj ((F u).curve (κa x) (αa x u)) = proj ((F u).curve (κb x) (αb x u))
      rw [curve_family, curve_family]
      exact h3 x
    · intro x x' hxx
      have hxx' : proj ((F u).curve (κa x) (αa x u)) = proj ((F u).curve (κa x') (αa x' u)) := hxx
      rw [curve_family, curve_family] at hxx'
      exact hinj hxx'
    · intro c hc
      rw [← hrange] at hc
      obtain ⟨x, hx⟩ := hc
      refine ⟨x, ?_⟩
      change proj ((F u).curve (κa x) (αa x u)) = c
      rw [curve_family]
      exact hx
  -- the order of the passages
  have hstep : ∀ (q q' : (F u₀).crossings × Bool) (n n' : ℤ), w₀ q + n < w₀ q' + n' →
      w u q + n < w u q' + n' := by
    intro q q' n n' hlt
    have hg2 := hgap q q' n n' hlt.ne
    rw [abs_of_neg (by linarith)] at hg2
    have a1 := abs_lt.1 (h1 q)
    have a2 := abs_lt.1 (h1 q')
    linarith
  refine ⟨_, hL₀.isCrossingMatch hL hg hgu (hF.height_eq u u₀)
    (fun e => congrFun (hE.endPoint_eq u u₀) e) ?_ ?_ ?_⟩
  · intro q q' n n' hκ hn
    refine ⟨hstep q q' n n', fun hlt => ?_⟩
    rcases lt_trichotomy (w₀ q + n) (w₀ q' + n') with hc | hc | hc
    · exact hc
    · obtain ⟨rfl, rfl⟩ := hL₀.eq_of_add_int_eq hκ hn hc
      exact absurd hlt (lt_irrefl _)
    · exact absurd (hstep q' q n' n hc) (lt_asymm hlt)
  · intro x
    change ((F u₀).curve (κa x) (ta x)).2.1 < ((F u₀).curve (κb x) (tb x)).2.1 ↔
      ((F u).curve (κa x) (αa x u)).2.1 < ((F u).curve (κb x) (αb x u)).2.1
    rw [curve_family, curve_family, curve_family, curve_family]
    have n1 : (familyCurve F (κa x) u₀ (ta x)).2.1 ≠ (familyCurve F (κb x) u₀ (tb x)).2.1 :=
      depth_ne_of_proj_eq (hne₀ x) (hproj₀ x)
    refine ⟨(h7 x).1, fun hlt => ?_⟩
    rcases lt_or_gt_of_ne n1 with hc | hc
    · exact hc
    · exact absurd ((h7 x).2 hc) (lt_asymm hlt)
  · intro x
    change 0 < det2 (proj (deriv ((F u₀).curve (κa x)) (ta x)))
        (proj (deriv ((F u₀).curve (κb x)) (tb x))) ↔
      0 < det2 (proj (deriv ((F u).curve (κa x)) (αa x u)))
        (proj (deriv ((F u).curve (κb x)) (αb x u)))
    rw [curve_family, curve_family, curve_family, curve_family]
    have n1 : det2 (proj (deriv (familyCurve F (κa x) u₀) (ta x)))
        (proj (deriv (familyCurve F (κb x) u₀) (tb x))) ≠ 0 :=
      hg.2.1 _ ((mem_jets_iff_familyCurve F u₀).2 ⟨κa x, ta x, hda x, rfl⟩) _
        ((mem_jets_iff_familyCurve F u₀).2 ⟨κb x, tb x, hdb x, rfl⟩) (hne₀ x) (hproj₀ x)
    refine ⟨(h8 x).1, fun hlt => ?_⟩
    rcases lt_or_gt_of_ne n1 with hc | hc
    · exact absurd ((h8 x).2 hc) (lt_asymm hlt)
    · exact hc

/-! ### The code is constant along an isotopy of plane diagrams -/

/-- **The code of a tangle diagram is constant along an isotopy of plane diagrams.**  A code of
the plane diagram of a tangle is a code of the plane diagram of every tangle to which the first
is carried by a smooth family of tangles in generic position with fixed end points. -/
theorem RawPD.Presents.of_genericJoined {T T' : TangleB k l} {D : RawPD a b} {o : D.Orientation}
    (h : D.Presents o T) (hT : T.GenericJoined T') : D.Presents o T' := by
  obtain ⟨F, hF, hE, hgen, h0, h1⟩ := hT
  refine RawPD.Presents.of_isReparam ?_ h1
  have key : D.Presents o (F 0) ↔ D.Presents o (F 1) := by
    refine Reidemeister.rel_of_locally_rel
      (ρ := fun u u' => D.Presents o (F u) ↔ D.Presents o (F u')) zero_le_one ?_
      (fun x _ y _ hxy => hxy.symm) (fun x _ y _ z _ hxy hyz => hxy.trans hyz)
    intro u hu
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1
      (hF.eventually_exists_isCrossingMatch hE (hgen u hu))
    refine ⟨δ, hδ, fun u' hu' hdist => ?_⟩
    obtain ⟨R, hR⟩ := hball (by rwa [Real.dist_eq]) (hgen u' hu')
    exact ⟨fun hP => hP.of_isCrossingMatch (hgen u' hu') hR,
      fun hP => hP.of_isCrossingMatch (hgen u hu) hR.symm⟩
  exact key.1 (h.of_isReparam h0)

end TangleB
