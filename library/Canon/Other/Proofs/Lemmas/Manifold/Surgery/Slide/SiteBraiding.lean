import Canon.Other.Proofs.Lemmas.Braid.Braiding.KeepBox
import Canon.Other.Proofs.Lemmas.Braid.Braiding.Origin
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Slide.SiteMove
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Slide.SiteShear
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Slide.SiteTwist

/-!
# Braiding with a crossing site kept

A framed link with a crossing site can be moved to a braided link in general position so that the
site is only translated: seen from a point far out to the west both branches of the crossing
already turn anticlockwise, so braiding can leave the box over the crossing alone.

## Main results

* `Canon.SpatialFramedLink.CrossingSite.move`
* `Canon.SpatialFramedLink.CrossingSite.exists_isBraided`
* `Canon.SpatialFramedLink.CrossingSite.exists_braided_blackboard`
-/

noncomputable section

open scoped ContDiff Topology
open Filter Set Function

namespace Canon.SpatialFramedLink.CrossingSite

open Link (planeCross)

private abbrev E := EuclideanSpace ℝ (Fin 3)

variable {F : SpatialFramedLink} {i j : Fin F.numComponents} {p p' : ℝ × ℝ} {r ρ r' : ℝ}

/-- An isotopy that translates the box over a square carries a site to a site over a smaller
square, if nothing else comes into that smaller box. -/
def move (hs : F.CrossingSite i j p r) (ψ : AmbientIsotopy) (hr' : 0 < r') (hρ : r' < ρ)
    (hρr : ρ ≤ r)
    (h : ∀ q : E, ‖(q 0, q 1) - p‖ ≤ ρ → |q 2| ≤ 2 →
      ψ.toFun 1 q = q + !₂[p'.1 - p.1, p'.2 - p.2, 0])
    (hclear : ∀ k t, ‖(F.move ψ).toLink.shadow k t - p'‖ ≤ r' → |(F.move ψ).curve k t 2| ≤ 2 →
      ‖F.shadow k t - p‖ ≤ ρ ∧ |F.curve k t 2| ≤ 2) :
    (F.move ψ).CrossingSite i j p' r' where
  upper := hs.upper
  lower := hs.lower
  ne := hs.ne
  pos := hr'
  upper_eq s hs' := by
    obtain ⟨e1, e2⟩ := hs.upper_eq s (by linarith)
    have hf : ψ.toFun 1 =ᶠ[𝓝 (F.curve i (hs.upper + s))]
        fun q => q + !₂[p'.1 - p.1, p'.2 - p.2, 0] := by
      have c : ∀ l : Fin 3, Continuous fun y : E => y l := fun l =>
        (EuclideanSpace.proj (𝕜 := ℝ) l).continuous
      filter_upwards [(isOpen_lt ((((c 0).prodMk (c 1)).sub continuous_const).norm)
        continuous_const).mem_nhds (show ‖((F.curve i (hs.upper + s)) 0,
          (F.curve i (hs.upper + s)) 1) - p‖ < ρ by rw [e1]; simp [Prod.norm_def]; linarith),
        (isOpen_lt (c 2).abs continuous_const).mem_nhds
          (show |(F.curve i (hs.upper + s)) 2| < 2 by rw [e1]; simp)] with y hy hy2
      exact h y (le_of_lt hy) (le_of_lt hy2)
    refine ⟨(show _ = ψ.toFun 1 (F.curve i (hs.upper + s)) from rfl).trans ?_,
      (show _ = fderiv ℝ (ψ.toFun 1) _ _ from rfl).trans (by
        rw [hf.fderiv_eq, fderiv_add_const, fderiv_fun_id, e2]; rfl)⟩
    rw [hf.eq_of_nhds, e1]
    ext l
    fin_cases l <;> simp <;> ring
  lower_eq s hs' := by
    obtain ⟨e1, e2⟩ := hs.lower_eq s (by linarith)
    have hf : ψ.toFun 1 =ᶠ[𝓝 (F.curve j (hs.lower + s))]
        fun q => q + !₂[p'.1 - p.1, p'.2 - p.2, 0] := by
      have c : ∀ l : Fin 3, Continuous fun y : E => y l := fun l =>
        (EuclideanSpace.proj (𝕜 := ℝ) l).continuous
      filter_upwards [(isOpen_lt ((((c 0).prodMk (c 1)).sub continuous_const).norm)
        continuous_const).mem_nhds (show ‖((F.curve j (hs.lower + s)) 0,
          (F.curve j (hs.lower + s)) 1) - p‖ < ρ by rw [e1]; simp [Prod.norm_def]; linarith),
        (isOpen_lt (c 2).abs continuous_const).mem_nhds
          (show |(F.curve j (hs.lower + s)) 2| < 2 by rw [e1]; simp)] with y hy hy2
      exact h y (le_of_lt hy) (le_of_lt hy2)
    refine ⟨(show _ = ψ.toFun 1 (F.curve j (hs.lower + s)) from rfl).trans ?_,
      (show _ = fderiv ℝ (ψ.toFun 1) _ _ from rfl).trans (by
        rw [hf.fderiv_eq, fderiv_add_const, fderiv_fun_id, e2]; rfl)⟩
    rw [hf.eq_of_nhds, e1]
    ext l
    fin_cases l <;> simp; ring
  clear k t hk hz := by
    change Fin F.numComponents at k
    obtain ⟨h1, h2⟩ := hclear k t hk hz
    obtain ⟨s, hsr, m, hkt⟩ := hs.clear k t (h1.trans hρr) h2
    refine ⟨s, ?_, m, hkt⟩
    have hc : ‖(ψ.toFun 1 (F.curve k t) 0, ψ.toFun 1 (F.curve k t) 1) - p'‖ ≤ r' := hk
    rw [h _ h1 h2] at hc
    rcases hkt with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [F.curve_add_int, (hs.upper_eq s hsr).1] at hc
      simp [Prod.norm_def] at hc
      rw [show p.1 + s + (p'.1 - p.1) - p'.1 = s by ring] at hc
      exact hc.1
    · rw [F.curve_add_int, (hs.lower_eq s hsr).1] at hc
      simp [Prod.norm_def] at hc
      exact hc.1

/-- The upper branch at the crossing lies over `p`, heading north-east. -/
lemma shadow_upper (hs : F.CrossingSite i j p r) :
    F.shadow i hs.upper = p ∧ deriv (F.shadow i) hs.upper = (1, 1) := by
  have hev : F.shadow i =ᶠ[𝓝 hs.upper] fun u => (p.1 + (u - hs.upper), p.2 + (u - hs.upper)) := by
    filter_upwards [Metric.ball_mem_nhds _ hs.pos] with u hu
    rw [Metric.mem_ball, Real.dist_eq] at hu
    have := (hs.upper_eq (u - hs.upper) hu.le).1
    rw [add_sub_cancel] at this
    simp [Link.shadow, this]
  have hd : HasDerivAt (fun u => (p.1 + (u - hs.upper), p.2 + (u - hs.upper))) ((1 : ℝ), (1 : ℝ))
      hs.upper :=
    (((hasDerivAt_id' hs.upper).sub_const _).const_add _).prodMk
      (((hasDerivAt_id' hs.upper).sub_const _).const_add _)
  exact ⟨by rw [hev.eq_of_nhds]; simp, (hd.congr_of_eventuallyEq hev).deriv⟩

/-- The lower branch at the crossing lies over `p`, heading north-west. -/
lemma shadow_lower (hs : F.CrossingSite i j p r) :
    F.shadow j hs.lower = p ∧ deriv (F.shadow j) hs.lower = (-1, 1) := by
  have hev : F.shadow j =ᶠ[𝓝 hs.lower] fun u => (p.1 - (u - hs.lower), p.2 + (u - hs.lower)) := by
    filter_upwards [Metric.ball_mem_nhds _ hs.pos] with u hu
    rw [Metric.mem_ball, Real.dist_eq] at hu
    have := (hs.lower_eq (u - hs.lower) hu.le).1
    rw [add_sub_cancel] at this
    simp [Link.shadow, this]
  have hd : HasDerivAt (fun u => (p.1 - (u - hs.lower), p.2 + (u - hs.lower))) ((-1 : ℝ), (1 : ℝ))
      hs.lower :=
    (((hasDerivAt_id' hs.lower).sub_const _).const_sub _).prodMk
      (((hasDerivAt_id' hs.lower).sub_const _).const_add _)
  exact ⟨by rw [hev.eq_of_nhds]; simp, (hd.congr_of_eventuallyEq hev).deriv⟩

/-- In general position only the two branches lie over the crossing, so if both turn
anticlockwise then so does everything seen over a small square. -/
lemma exists_turn_pos (hs : F.CrossingSite i j p r) (hg : F.toLink.IsGeneric)
    (h1 : 0 < planeCross p (1, 1)) (h2 : 0 < planeCross p (-1, 1)) :
    ∃ r₂ > 0, ∀ k t, ‖F.shadow k t - p‖ ≤ r₂ → 0 < F.toLink.turn k t := by
  have hpt : ∀ k t, F.shadow k t = p → 0 < F.toLink.turn k t := by
    intro k t hkt
    have hfr : ∀ l u, F.shadow l (Int.fract u) = F.shadow l u ∧
        F.toLink.turn l (Int.fract u) = F.toLink.turn l u := fun l u => by
      rw [← F.shadow_add_int l (Int.fract u) ⌊u⌋, ← F.toLink.turn_add_int l (Int.fract u) ⌊u⌋,
        Int.fract_add_floor]
      exact ⟨rfl, rfl⟩
    have hI : ∀ u : ℝ, Int.fract u ∈ Ico (0 : ℝ) 1 := fun u =>
      ⟨Int.fract_nonneg u, Int.fract_lt_one u⟩
    have hu : 0 < F.toLink.turn i hs.upper := by
      rw [Link.turn, hs.shadow_upper.1, hs.shadow_upper.2]; exact h1
    have hl : 0 < F.toLink.turn j hs.lower := by
      rw [Link.turn, hs.shadow_lower.1, hs.shadow_lower.2]; exact h2
    rcases hg.double (i, Int.fract hs.upper) (j, Int.fract hs.lower) (k, Int.fract t) (hI _)
      (hI _) (hI _) (by simp [hfr, hs.shadow_upper.1, hs.shadow_lower.1])
      (by simp [hfr, hs.shadow_upper.1, hkt]) with h | h | h
    · exact absurd (Prod.ext_iff.1 h).1 hs.ne
    · obtain ⟨rfl, h⟩ := Prod.ext_iff.1 h
      dsimp only at h ⊢
      rw [← (hfr i t).2, ← h, (hfr _ _).2]; exact hu
    · obtain ⟨rfl, h⟩ := Prod.ext_iff.1 h
      dsimp only at h ⊢
      rw [← (hfr j t).2, ← h, (hfr _ _).2]; exact hl
  have hc : ∀ k, Continuous fun t => ‖F.shadow k t - p‖ := fun k =>
    ((F.contDiff_shadow_infty k).continuous.sub continuous_const).norm
  have hS : ∀ k, IsCompact {t ∈ Icc (0 : ℝ) 1 | F.toLink.turn k t ≤ 0} := fun k =>
    isCompact_Icc.inter_right (isClosed_le (F.toLink.continuous_turn k) continuous_const)
  obtain ⟨c, hc0, hle⟩ := ((eventually_mem_nhdsWithin : ∀ᶠ c in 𝓝[>] (0 : ℝ), c ∈ Ioi (0 : ℝ)).and
    (eventually_all.2 fun k => Braiding.eventually_le_of_pos (hS k) (hc k).continuousOn
      fun t ht => norm_pos_iff.2 (sub_ne_zero.2 fun h => (hpt k t h).not_ge ht.2))).exists
  refine ⟨c / 2, half_pos hc0, fun k t ht => not_le.1 fun h0 => ?_⟩
  have := hle k (Int.fract t) ⟨⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, by
    rw [← F.toLink.turn_add_int k (Int.fract t) ⌊t⌋, Int.fract_add_floor]; exact h0⟩
  simp only [← F.shadow_add_int k (Int.fract t) ⌊t⌋, Int.fract_add_floor] at this
  linarith [show (0 : ℝ) < c from hc0]

/-- Some translation makes a link in general position centred, with both branches of the site
turning anticlockwise. -/
lemma exists_isCentred (hs : F.CrossingSite i j p r) (hg : F.toLink.IsGeneric) :
    ∃ (M : SpatialFramedLink) (e : Fin F.numComponents ≃ Fin M.numComponents) (p' : ℝ × ℝ),
      M.toLink.IsGeneric ∧ M.toLink.IsCentred ∧ 0 < planeCross p' (1, 1) ∧
        0 < planeCross p' (-1, 1) ∧ Nonempty (M.CrossingSite (e i) (e j) p' (r / 2)) ∧
        F.IsSiteMove M e p p' := by
  have hr := hs.pos
  let U : Set (ℝ × ℝ) := {o | 0 < planeCross (p - o) (1, 1)} ∩ {o | 0 < planeCross (p - o)
    (-1, 1)} ∩
    ⋂ k, {o | ∃ t, 0 < planeCross (F.shadow k t - o) (deriv (F.shadow k) t)}
  have hU : IsOpen U := by
    refine ((isOpen_lt continuous_const (by simp only [planeCross]; fun_prop)).inter
      (isOpen_lt continuous_const (by simp only [planeCross]; fun_prop))).inter
      (isOpen_iInter_of_finite fun k => ?_)
    rw [show {o : ℝ × ℝ | ∃ t, 0 < planeCross (F.shadow k t - o) (deriv (F.shadow k) t)} =
      ⋃ t, {o | 0 < planeCross (F.shadow k t - o) (deriv (F.shadow k) t)} from
        (iUnion_ofPred _).symm]
    refine isOpen_iUnion fun t => isOpen_lt continuous_const ?_
    simp only [planeCross]
    fun_prop
  choose t ht using Braiding.exists_pos_snd hg
  obtain ⟨R, ⟨hR1, hR2⟩, hR⟩ : ∃ R : ℝ, (p.2 - p.1 < R ∧ -p.1 - p.2 < R) ∧ ∀ k,
      -planeCross (F.shadow k (t k)) (deriv (F.shadow k) (t k)) <
      R * (deriv (F.shadow k) (t k)).2 :=
    (((eventually_gt_atTop _).and (eventually_gt_atTop _)).and (eventually_all.2 fun k =>
      (tendsto_id.atTop_mul_const (ht k)).eventually_gt_atTop _)).exists
  have hne : U.Nonempty := ⟨(-R, 0), ⟨by simp [planeCross]; linarith,
    by simp [planeCross]; linarith⟩, mem_iInter.2 fun k => ⟨t k, by
      have := hR k
      simp only [planeCross, Prod.fst_sub, Prod.snd_sub] at this ⊢
      linarith⟩⟩
  obtain ⟨o, ⟨⟨ho1, ho2⟩, ho3⟩, ho⟩ := Braiding.exists_origin_mem (L := F.toLink) hU hne
  obtain ⟨hgen, hcen⟩ := Braiding.isCentred_move_translation hg (o := o)
    fun k => ⟨ho k, mem_iInter.1 ho3 k⟩
  set ψ := AmbientIsotopy.translation !₂[-o.1, -o.2, 0]
  have hψ : ∀ q : E, ψ.toFun 1 q = q + !₂[(p - o).1 - p.1, (p - o).2 - p.2, 0] := fun q => by
    ext l
    fin_cases l <;> simp [ψ, AmbientIsotopy.translation]
  refine ⟨F.move ψ, Equiv.refl _, p - o, hgen, hcen, ho1, ho2,
    ⟨hs.move ψ (ρ := r) (half_pos hr) (half_lt_self hr) le_rfl (fun q _ _ => hψ q)
      fun k u hk hz => ?_⟩, F.isSiteMove_move ψ hr fun q _ _ => hψ q⟩
  change Fin F.numComponents at k
  change ‖((ψ.toFun 1 (F.curve k u)) 0, (ψ.toFun 1 (F.curve k u)) 1) - (p - o)‖ ≤ r / 2 at hk
  change |(ψ.toFun 1 (F.curve k u)) 2| ≤ 2 at hz
  rw [hψ] at hk hz
  refine ⟨le_trans (le_of_eq ?_) (hk.trans (half_le_self hr.le)), by simpa using hz⟩
  congr 1
  ext <;> simp [Link.shadow] <;> ring

/-- **A link with a crossing site can be braided with the site only translated.** -/
theorem exists_isBraided (hs : F.CrossingSite i j p r) :
    ∃ (M : SpatialFramedLink) (e : Fin F.numComponents ≃ Fin M.numComponents) (p' : ℝ × ℝ)
      (r' : ℝ), M.toLink.IsBraided ∧ M.toLink.IsGeneric ∧
        Nonempty (M.CrossingSite (e i) (e j) p' r') ∧ F.IsSiteMove M e p p' := by
  obtain ⟨M₁, e₁, p₁, r₁, hg₁, ⟨hs₁⟩, hm₁, -, -⟩ := hs.exists_isGeneric one_pos
  obtain ⟨M₂, e₂, p₂, hg₂, hc₂, hx, hy, ⟨hs₂⟩, hm₂⟩ := hs₁.exists_isCentred hg₁
  obtain ⟨r₂, hr₂, hturn⟩ := hs₂.exists_turn_pos hg₂ hx hy
  have hr := hs₂.pos
  set w := min r₂ (r₁ / 2) with hw
  have hw0 : 0 < w := lt_min hr₂ hr
  obtain ⟨L, e, ψ, hL, hcurve, hfix, hbox⟩ := Link.exists_isBraided_fixing hg₂ hc₂ hw0
    (fun k t h => hturn k t (h.trans (min_le_left _ _))) 2
  have hψ : ∀ q : E, ‖(q 0, q 1) - p₂‖ ≤ w / 2 → |q 2| ≤ 2 →
      ψ.toFun 1 q = q + !₂[p₂.1 - p₂.1, p₂.2 - p₂.2, 0] := fun q hq hz => by
    rw [hfix q hq hz]
    ext l
    fin_cases l <;> simp
  have hs₃ : (M₂.move ψ).CrossingSite (e₂ (e₁ i)) (e₂ (e₁ j)) p₂ (w / 4) :=
    hs₂.move ψ (ρ := w / 2) (by positivity) (by linarith)
      ((half_le_self hw0.le).trans (min_le_right _ _)) hψ fun k t hk hz => by
        change Fin M₂.numComponents at k
        change ‖((ψ.toFun 1 (M₂.curve k t)) 0, (ψ.toFun 1 (M₂.curve k t)) 1) - p₂‖ ≤ w / 4 at hk
        change |(ψ.toFun 1 (M₂.curve k t)) 2| ≤ 2 at hz
        rw [hcurve] at hk hz
        have h := hbox k t (le_trans hk (by linarith)) hz
        rw [h] at hk hz
        exact ⟨le_trans hk (by linarith), hz⟩
  have hb₃ : (M₂.move ψ).toLink.IsBraided := fun k t => by
    change Fin M₂.numComponents at k
    have hsh : (M₂.move ψ).toLink.shadow k = L.shadow (e k) := funext fun u =>
      congrArg (fun q : E => (q 0, q 1)) (hcurve k u)
    erw [hsh]
    exact hL (e k) t
  obtain ⟨M₄, e₄, p₄, r₄, hg₄, hs₄, hm₄, -, hb₄⟩ := hs₃.exists_isGeneric one_pos
  exact ⟨M₄, ((e₁.trans e₂).trans (Equiv.refl _)).trans e₄, p₄, r₄, (hb₄ hb₃).1, hg₄, hs₄,
    ((hm₁.trans hm₂).trans (M₂.isSiteMove_move ψ (by positivity) hψ)).trans hm₄⟩

/-- **A link with a crossing site is a braided one with its blackboard framing**, up to a move
that only translates the site. -/
theorem exists_braided_blackboard (hs : F.CrossingSite i j p r) :
    ∃ (M : SpatialFramedLink) (e : Fin F.numComponents ≃ Fin M.numComponents) (p' : ℝ × ℝ)
      (r' : ℝ), M.toLink.IsBraided ∧ M.toLink.IsGeneric ∧
      (∀ k, AreFramingsHomotopic (M.curve k) (M.framing k) (blackboardField (M.curve k))) ∧
      Nonempty (M.CrossingSite (e i) (e j) p' r') ∧ F.IsSiteMove M e p p' := by
  obtain ⟨N, e₁, p₁, r₁, hb, hg, ⟨hN⟩, hFN⟩ := hs.exists_isBraided
  obtain ⟨M, e₂, p₂, r₂, hb', hg', hbb, hM, hNM⟩ := hN.exists_blackboard hb hg
  exact ⟨M, e₁.trans e₂, p₂, r₂, hb', hg', hbb, hM, hFN.trans hNM⟩

end Canon.SpatialFramedLink.CrossingSite

end
