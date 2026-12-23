/-
Horizontal rays crossing a compact region with vertical sides.
-/
import Canon.Lemmas.Surface.FlatCover.Star
import Canon.Lemmas.Surface.FlatCover.Sweep
import Mathlib.Data.Finite.Prod

/-!
# Rays across a chamber

A chamber is an open set with compact closure which a horizontal segment leaves only through
finitely many vertical sides or finitely many corners.  The runs of a side are the horizontal rays
which start inwards from the side and stay inside.  A run which leaves through a side does so,
with the reversed parameter, also for the starting points nearby, and two runs meet only when
they are reverse to each other.  By compactness a run cannot stay inside for ever on a whole
interval of starting points, so between the finitely many breaks, where it runs into a corner
or a special point, the runs of an interval all leave through one side, by a translation.

* `Surface.FlatCover.Chamber`, `Chamber.IsRun`, `Exits`, `Stays`, `IsBreak`.
* `Chamber.Exits.symm`, `Exits.eventually`, `IsRun.eq_or_exits`.
* `Chamber.finite_breaks`, `exists_translation`.
-/

open Complex Filter Topology Set Metric

namespace Surface.FlatCover

variable {X : Type*} [TopologicalSpace X] {G : Type*} [Group G] [MulAction G X]

/-- An open set with compact closure which horizontal segments leave only through finitely many
vertical sides or finitely many corners. -/
structure Chamber (D : FlatCover G X) where
  /-- The inside. -/
  inner : Set X
  isOpen_inner : IsOpen inner
  isCompact_closure : IsCompact (closure inner)
  /-- The indices of the sides. -/
  ι : Type
  finite_ι : Finite ι
  /-- The lengths of the sides. -/
  len : ι → ℝ
  len_pos : ∀ i, 0 < len i
  /-- The width of the strips along the sides. -/
  width : ℝ
  width_pos : 0 < width
  /-- The strips along the sides, the inside on the right. -/
  side : ι → ℂ → X
  side_natural : ∀ i,
    IsNatural D.charts (side i) {z | |z.re| < width ∧ z.im ∈ Ioo (-width) (len i + width)}
  inner_side : ∀ i, ∀ x ∈ Ioo 0 width, ∀ y ∈ Ioo 0 (len i), side i (x + y * I) ∈ inner
  notMem_inner : ∀ i, ∀ x ∈ Ioc (-width) 0, ∀ y ∈ Ioo 0 (len i), side i (x + y * I) ∉ inner
  side_injective : ∀ i j, ∀ y ∈ Icc 0 (len i), ∀ y' ∈ Icc 0 (len j),
    side i (y * I) = side j (y' * I) → i = j ∧ y = y'
  side_ne : ∀ i j, ∀ x ∈ Ioo (-width) width, x ≠ 0 → ∀ y ∈ Ioo 0 (len i), ∀ y' ∈ Icc 0 (len j),
    side i (x + y * I) ≠ side j (y' * I)
  /-- The corners. -/
  corners : Set X
  finite_corners : corners.Finite
  exit : ∀ (h : ℝ → X) (a b : ℝ), a < b → D.IsHSeg h (Icc a b) → (∀ x ∈ Ioo a b, h x ∈ inner) →
    h b ∉ inner → (∃ i, ∃ y ∈ Ioo 0 (len i), h b = side i (y * I)) ∨ h b ∈ corners

namespace Chamber

variable {D : FlatCover G X} (C : Chamber D) {i j i' j' : C.ι} {y y' t T T' : ℝ} {h h' : ℝ → X}

/-- The strip of a side is an open set of parameters. -/
theorem isOpen_strip (i : C.ι) :
    IsOpen {z : ℂ | |z.re| < C.width ∧ z.im ∈ Ioo (-C.width) (C.len i + C.width)} :=
  (isOpen_lt continuous_re.abs continuous_const).inter (isOpen_Ioo.preimage continuous_im)

/-- The axis of a strip. -/
theorem mul_I_mem_strip (hy : y ∈ Icc 0 (C.len i)) :
    (y : ℂ) * I ∈ {z : ℂ | |z.re| < C.width ∧ z.im ∈ Ioo (-C.width) (C.len i + C.width)} := by
  have := C.width_pos
  exact ⟨by simpa using this, by simp; constructor <;> linarith [hy.1, hy.2]⟩

/-- A horizontal segment of length `T` from the side `i` at height `y` into the inside. -/
def IsRun (i : C.ι) (y T : ℝ) (h : ℝ → X) : Prop :=
  0 < T ∧ D.IsHSeg h (Icc 0 T) ∧ (h =ᶠ[𝓝[≥] 0] fun x : ℝ => C.side i (x + y * I)) ∧
    ∀ x ∈ Ioo 0 T, h x ∈ C.inner

/-- The run of the side `i` at height `y` ends at length `T` on the side `j` at height `y'`. -/
def Exits (i : C.ι) (y T : ℝ) (j : C.ι) (y' : ℝ) : Prop :=
  y ∈ Ioo 0 (C.len i) ∧ y' ∈ Ioo 0 (C.len j) ∧ ∃ h, C.IsRun i y T h ∧ h T = C.side j (y' * I)

/-- The ray from the side `i` at height `y` stays inside for ever. -/
def Stays (i : C.ι) (y : ℝ) : Prop :=
  ∀ T > 0, ∃ h, C.IsRun i y T h ∧ h T ∈ C.inner

/-- The ray from the side `i` at height `y` runs into a corner or a special point. -/
def IsBreak (i : C.ι) (y : ℝ) : Prop :=
  y ∈ Ioo 0 (C.len i) ∧ ¬C.Stays i y ∧ ¬∃ T j y', C.Exits i y T j y'

variable {C}

/-- A run starts on its side. -/
theorem IsRun.apply_zero (hh : C.IsRun i y T h) : h 0 = C.side i (y * I) := by
  simpa using hh.2.2.1.self_of_nhdsWithin self_mem_Ici

/-- A point of a side is not inside. -/
theorem side_notMem (hy : y ∈ Ioo 0 (C.len i)) : C.side i (y * I) ∉ C.inner := by
  simpa using C.notMem_inner i 0 ⟨neg_lt_zero.2 C.width_pos, le_rfl⟩ y hy

variable [T2Space X]

/-- Two runs agree. -/
theorem IsRun.eqOn (hh : C.IsRun i y T h) (hh' : C.IsRun i y T' h') :
    EqOn h h' (Icc 0 (min T T')) := by
  refine (hh.2.1.mono (Icc_subset_Icc_right (min_le_left _ _))).eqOn_of_start
    (hh'.2.1.mono (Icc_subset_Icc_right (min_le_right _ _))) isPreconnected_Icc
    ⟨le_rfl, (lt_min hh.1 hh'.1).le⟩ Icc_subset_Ici_self (hh.2.2.1.trans hh'.2.2.1.symm)

/-- A run leaves the inside once, at one place. -/
theorem Exits.eq (H : C.Exits i y T j y') {y'' : ℝ} (H' : C.Exits i y T' j' y'') :
    T = T' ∧ j = j' ∧ y' = y'' := by
  obtain ⟨-, hy', h, hh, he⟩ := H
  obtain ⟨-, hy'', h', hh', he'⟩ := H'
  rcases lt_trichotomy T T' with hlt | rfl | hlt
  · have := hh'.2.2.2 T ⟨hh.1, hlt⟩
    rw [← hh.eqOn hh' ⟨hh.1.le, le_min le_rfl hlt.le⟩, he] at this
    exact absurd this (side_notMem hy')
  · exact ⟨rfl, C.side_injective j j' y' (Ioo_subset_Icc_self hy') y'' (Ioo_subset_Icc_self hy'')
      (by rw [← he, ← he', hh.eqOn hh' ⟨hh.1.le, (min_self T).ge⟩])⟩
  · have := hh.2.2.2 T' ⟨hh'.1, hlt⟩
    rw [hh.eqOn hh' ⟨hh'.1.le, le_min hlt.le le_rfl⟩, he'] at this
    exact absurd this (side_notMem hy'')

/-- A ray which stays inside exits nowhere. -/
theorem Stays.not_exits (H : C.Stays i y) : ¬C.Exits i y T j y' := fun ⟨_, hy', h, hh, he⟩ => by
  obtain ⟨h', hh', hin⟩ := H T hh.1
  rw [← hh.eqOn hh' ⟨hh.1.le, (min_self T).ge⟩, he] at hin
  exact side_notMem hy' hin

/-- Near the end of a run which ends on a side the run is the horizontal line of that side,
running outwards. -/
theorem Exits.eventuallyEq_end (H : C.Exits i y T j y') (hh : C.IsRun i y T h) :
    ∀ᶠ x : ℝ in 𝓝[≤] T, h x = C.side j ((T - x : ℝ) + y' * I) := by
  obtain ⟨-, hy', h', hh', he'⟩ := H
  have he : h T = C.side j (y' * I) := by rw [hh.eqOn hh' ⟨hh.1.le, (min_self T).ge⟩, he']
  obtain ⟨σ, hσ⟩ := exists_affine_eq hh.2.1 (C.side_natural j)
    ((C.isOpen_strip j).mem_nhds (C.mul_I_mem_strip (Ioo_subset_Icc_self hy')))
    (mem_image_of_mem ofReal (right_mem_Icc.2 hh.1.le)) (by simpa using he)
  rw [EventuallyEq, nhdsWithin_real, eventually_map] at hσ
  simp only [ofReal_re] at hσ
  rw [← nhdsWithin_Icc_eq_nhdsLE hh.1]
  rcases Int.units_eq_one_or σ with rfl | rfl
  · -- the line would come from outside
    exfalso
    obtain ⟨x, hx, hxw, hxI⟩ := ((hσ.filter_mono (nhdsWithin_le_iff.2
      (mem_of_superset (Ioo_mem_nhdsLT hh.1) Ioo_subset_Icc_self))).and
        (Eventually.and (Ioo_mem_nhdsLT (show T - C.width < T by linarith [C.width_pos]))
          (Ioo_mem_nhdsLT hh.1))).exists
    have := hh.2.2.2 x hxI
    rw [hx] at this
    refine C.notMem_inner j (x - T) ⟨by linarith [hxw.1], by linarith [hxI.2]⟩ y' hy' ?_
    simpa using this
  · filter_upwards [hσ] with x hx
    rw [hx]
    congr 1
    simp

/-- **A run which leaves runs back.** -/
theorem Exits.symm (H : C.Exits i y T j y') : C.Exits j y' T i y := by
  obtain ⟨hy, hy', h, hh, he⟩ := H
  refine ⟨hy', hy, fun u => h (T - u), ⟨hh.1,
    hh.2.1.comp_const_sub T fun u hu => ⟨by linarith [hu.2], by linarith [hu.1]⟩, ?_,
    fun u hu => hh.2.2.2 _ ⟨by linarith [hu.2], by linarith [hu.1]⟩⟩,
    by simpa using hh.apply_zero⟩
  have hlim : Tendsto (fun u => T - u) (𝓝[≥] 0) (𝓝[≤] T) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((Continuous.tendsto' (by fun_prop) 0 T (sub_zero T)).mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun u (hu : 0 ≤ u) => show T - u ≤ T by linarith)
  filter_upwards [hlim.eventually ((show C.Exits i y T j y' from ⟨hy, hy', h, hh, he⟩).eventuallyEq_end
    hh)] with u hu
  simpa using hu

omit [T2Space X] in
/-- A natural map which agrees with the strip near a point of the side carries the runs nearby. -/
theorem isRun_of_natural {Ψ : ℂ → X} {S : Set ℂ} (hΨ : IsNatural D.charts Ψ S) (hT : 0 < T)
    (hS : ∀ x ∈ Icc 0 T, (x : ℂ) + t * I ∈ S)
    (hF : Ψ =ᶠ[𝓝[S] ((t : ℂ) * I)] C.side i) (hin : ∀ x ∈ Ioo 0 T, Ψ (x + t * I) ∈ C.inner) :
    C.IsRun i t T fun x => Ψ (x + t * I) := by
  refine ⟨hT, isHSeg_line hΨ _ hS, ?_, hin⟩
  have hlim : Tendsto (fun x : ℝ => (x : ℂ) + t * I) (𝓝[≥] 0) (𝓝[S] ((t : ℂ) * I)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left nhdsWithin_le_nhds)
      ((Icc_mem_nhdsGE hT : Icc 0 T ∈ 𝓝[≥] (0 : ℝ)) |> fun h => mem_of_superset h hS)
  exact hlim.eventually hF

/-- The runs near a run, as one natural map. -/
theorem IsRun.exists_sweep (hh : C.IsRun i y T h) (hy : y ∈ Ioo 0 (C.len i)) :
    ∃ δ > 0, ∃ Ψ : ℂ → X,
      IsNatural D.charts Ψ {z | z.re ∈ Ioo (-δ) (T + δ) ∧ |z.im - y| < δ} ∧
      (∀ᶠ t : ℝ in 𝓝 y, Ψ =ᶠ[𝓝 ((t : ℂ) * I)] C.side i) ∧
      ∀ x ∈ Icc 0 T, Ψ (x + y * I) = h x := by
  obtain ⟨δ, hδ, Ψ, hΨ, hF, hΨh⟩ := FlatCover.exists_sweep (C.isOpen_strip i) (C.side_natural i)
    (C.mul_I_mem_strip (Ioo_subset_Icc_self hy)) hh.1 hh.2.1 hh.2.2.1
  exact ⟨δ, hδ, Ψ, hΨ, (Continuous.tendsto' (f := fun t : ℝ => (t : ℂ) * I) (by fun_prop) y _
    rfl).eventually hF.eventually_nhds, hΨh⟩

/-- **The runs nearby leave by the same translation.** -/
theorem Exits.eventually (H : C.Exits i y T j y') :
    ∀ᶠ t in 𝓝 y, C.Exits i t T j (y' + y - t) := by
  obtain ⟨hy, hy', h, hh, he⟩ := id H
  obtain ⟨δ, hδ, Ψ, hΨ, hF, hΨh⟩ := hh.exists_sweep hy
  set R := {z : ℂ | z.re ∈ Ioo (-δ) (T + δ) ∧ |z.im - y| < δ}
  have hRo : IsOpen R :=
    (isOpen_Ioo.preimage continuous_re).inter (isOpen_lt (continuous_im.sub continuous_const).abs continuous_const)
  have hR : ∀ x ∈ Icc 0 T, (x : ℂ) + y * I ∈ R := fun x hx =>
    ⟨⟨by simp; linarith [hx.1], by simp; linarith [hx.2]⟩, by simpa using hδ⟩
  set p : ℂ := (T : ℂ) + y * I with hp
  set B : Set ℂ :=
    {z : ℂ | |z.re| < C.width ∧ z.im ∈ Ioo (-C.width) (C.len j + C.width)}
  -- at the end the sweep is the strip of `j`, turned
  have hend : ∀ᶠ z in 𝓝 p, Ψ z = C.side j (-(z - p) + y' * I) := by
    set m : ℂ → ℂ := fun z => -(z - p) + y' * I
    have hm : Continuous m := by fun_prop
    obtain ⟨η, hη, hball⟩ := Metric.isOpen_iff.1 (hRo.inter ((C.isOpen_strip j).preimage hm)) p
      ⟨hR T ⟨hh.1.le, le_rfl⟩, show m p ∈ B by
        simpa [m, B] using C.mul_I_mem_strip (Ioo_subset_Icc_self hy')⟩
    have hme : ∀ z, (((-1 : ℤˣ) : ℤ) : ℂ) * z + (p + y' * I) = m z := fun z => by
      simp [m]
      ring
    have hside : IsNatural D.charts (fun z => C.side j (m z)) (ball p η) :=
      ((C.side_natural j).comp_affine (-1) (p + y' * I) (U := ball p η) fun z hz => by
        simp only
        rw [hme]
        exact (hball hz).2).congr fun z _ => by
          simp only
          rw [hme]
    refine mem_of_superset (ball_mem_nhds _ hη) (D.eqOn_of_eventuallyEq
      (hΨ.mono fun z hz => (hball hz).1) hside (convex_ball _ _).isPreconnected (mem_ball_self hη)
      (D.eventuallyEq_of_frequently (hΨ.mono fun z hz => (hball hz).1) hside (mem_ball_self hη) ?_))
    have hlim : Tendsto (fun x : ℝ => (x : ℂ) + y * I) (𝓝[<] T) (𝓝[ball p η \ {p}] p) := by
      have h0 : Tendsto (fun x : ℝ => (x : ℂ) + y * I) (𝓝[<] T) (𝓝 p) :=
        (Continuous.tendsto' (by fun_prop) _ _ (by simp [hp])).mono_left nhdsWithin_le_nhds
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h0 ?_
      filter_upwards [h0.eventually (ball_mem_nhds _ hη), self_mem_nhdsWithin] with x hx (hxT : x < T)
      exact ⟨hx, fun e => hxT.ne (by simpa [hp] using e)⟩
    refine hlim.frequently (Eventually.frequently ?_)
    filter_upwards [(H.eventuallyEq_end hh).filter_mono (nhdsWithin_mono _ Iio_subset_Iic_self),
      Ioo_mem_nhdsLT hh.1] with x hx hxI
    rw [hΨh x ⟨hxI.1.le, hxI.2.le⟩, hx]
    congr 1
    simp [m, hp]
  -- in between it stays inside
  have hmid : ∀ᶠ t : ℝ in 𝓝 y, ∀ x ∈ Icc 0 T, x ∈ Ioo 0 T → Ψ (x + t * I) ∈ C.inner := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun x hx => ?_
    have hc : Tendsto (fun z : ℝ × ℝ => (z.2 : ℂ) + z.1 * I) (𝓝 (y, x)) (𝓝 ((x : ℂ) + y * I)) :=
      Continuous.tendsto' (by fun_prop) _ _ rfl
    have hty : ∀ᶠ z : ℝ × ℝ in 𝓝 (y, x), z.1 ∈ Ioo 0 (C.len i) :=
      continuous_fst.continuousAt.eventually (isOpen_Ioo.eventually_mem hy)
    rcases hx.1.eq_or_lt with rfl | h0
    · have h1 : ∀ᶠ z in 𝓝 ((y : ℂ) * I), Ψ z = C.side i z := hF.self_of_nhds
      have h2 : ∀ᶠ z : ℝ × ℝ in 𝓝 (y, (0 : ℝ)), z.2 < C.width :=
        continuous_snd.continuousAt.eventually (eventually_lt_nhds C.width_pos)
      filter_upwards [hc.eventually (by simpa using h1), hty, h2] with z hz hz1 hz2 hzI
      rw [hz]
      exact C.inner_side i _ ⟨hzI.1, hz2⟩ _ hz1
    rcases hx.2.eq_or_lt with rfl | hT
    · have hty' : ∀ᶠ z : ℝ × ℝ in 𝓝 (y, x), y' + y - z.1 ∈ Ioo 0 (C.len j) :=
        (Continuous.tendsto' (by fun_prop) (y, x) y' (by simp)).eventually
          (isOpen_Ioo.eventually_mem hy')
      have h2 : ∀ᶠ z : ℝ × ℝ in 𝓝 (y, x), x - z.2 < C.width :=
        (Continuous.tendsto' (by fun_prop) (y, x) 0 (by simp)).eventually
          (eventually_lt_nhds C.width_pos)
      filter_upwards [hc.eventually hend, hty', h2] with z hz hz1 hz2 hzI
      rw [hz, show -(((z.2 : ℂ) + z.1 * I) - p) + y' * I =
        ((x - z.2 : ℝ) : ℂ) + ((y' + y - z.1 : ℝ) : ℂ) * I by rw [hp]; push_cast; ring]
      exact C.inner_side j _ ⟨by linarith [hzI.2], hz2⟩ _ hz1
    · have hin : ∀ᶠ z in 𝓝 ((x : ℂ) + y * I), Ψ z ∈ C.inner :=
        (hΨ.continuousOn.continuousAt (hRo.mem_nhds (hR x hx))).eventually
          (C.isOpen_inner.mem_nhds (hΨh x hx ▸ hh.2.2.2 x ⟨h0, hT⟩))
      exact (hc.eventually hin).mono fun z hz _ => hz
  have hT' : ∀ᶠ t : ℝ in 𝓝 y, Ψ (T + t * I) = C.side j (((y' + y - t : ℝ) : ℂ) * I) := by
    filter_upwards [(Continuous.tendsto' (f := fun t : ℝ => (T : ℂ) + t * I) (by fun_prop) y p
      rfl).eventually hend] with t ht
    rw [ht]
    congr 1
    rw [hp]
    push_cast
    ring
  filter_upwards [hT', hmid, hF, isOpen_Ioo.eventually_mem hy,
    (Continuous.tendsto' (f := fun t => y' + y - t) (by fun_prop) y y' (by simp)).eventually
      (isOpen_Ioo.eventually_mem hy'),
    (Continuous.tendsto' (f := fun t => |t - y|) (by fun_prop) y 0 (by simp)).eventually
      (eventually_lt_nhds hδ)] with t ht1 ht2 ht3 ht4 ht5 ht6
  refine ⟨ht4, ht5, fun x => Ψ (x + t * I), isRun_of_natural hΨ hh.1 (fun x hx =>
    ⟨⟨by simp; linarith [hx.1], by simp; linarith [hx.2]⟩, by simpa using ht6⟩)
    (ht3.filter_mono nhdsWithin_le_nhds) (fun x hx => ht2 x (Ioo_subset_Icc_self hx) hx), ht1⟩

/-- **Two runs meet only if they are reverse to each other.** -/
theorem IsRun.eq_or_exits (hh : C.IsRun i y T h) (hh' : C.IsRun i' y' T' h')
    (hy : y ∈ Ioo 0 (C.len i)) (hy' : y' ∈ Ioo 0 (C.len i')) {s s' : ℝ} (hs : s ∈ Ioo 0 T)
    (hs' : s' ∈ Ioo 0 T') (hT : s + s' ≤ T ∨ h T ∉ C.inner) (e : h s = h' s') :
    (i = i' ∧ y = y' ∧ s = s') ∨ C.Exits i y (s + s') i' y' := by
  rcases (hh.2.1.mono Ioo_subset_Icc_self).eventuallyEq_or_reverse
    (hh'.2.1.mono Ioo_subset_Icc_self) (Ioo_mem_nhds hs.1 hs.2) (Ioo_mem_nhds hs'.1 hs'.2) e
    with hd | hd
  · left
    set m := min s s'
    have hm : 0 < m := lt_min hs.1 hs'.1
    have key : EqOn (fun v => h (v + (s - m))) (fun v => h' (v + (s' - m))) (Icc 0 m) := by
      refine (hh.2.1.comp_add_const _ fun v hv => ⟨by linarith [hv.1, min_le_left s s'],
        by linarith [hv.2, hs.2]⟩).eqOn (hh'.2.1.comp_add_const _ fun v hv =>
          ⟨by linarith [hv.1, min_le_right s s'], by linarith [hv.2, hs'.2]⟩)
        isPreconnected_Icc (t := m) ⟨hm.le, le_rfl⟩ ?_
      have hl : Tendsto (fun v => v + (s - m)) (𝓝[Icc 0 m] m) (𝓝 s) :=
        (Continuous.tendsto' (by fun_prop) m s (by ring)).mono_left nhdsWithin_le_nhds
      filter_upwards [hl.eventually hd] with v hv
      rw [← hv]
      congr 1
      ring
    have e0 := key ⟨le_rfl, hm.le⟩
    simp only [zero_add] at e0
    rcases lt_trichotomy s s' with hlt | rfl | hlt
    · rw [show m = s from min_eq_left hlt.le, sub_self, hh.apply_zero] at e0
      exact absurd (e0 ▸ hh'.2.2.2 _ ⟨by linarith, by linarith [hs'.2, hs.1]⟩) (side_notMem hy)
    · rw [show m = s from min_self s, sub_self, hh.apply_zero, hh'.apply_zero] at e0
      obtain ⟨h1, h2⟩ := C.side_injective i i' y (Ioo_subset_Icc_self hy) y'
        (Ioo_subset_Icc_self hy') e0
      exact ⟨h1, h2, rfl⟩
    · rw [show m = s' from min_eq_right hlt.le, sub_self, hh'.apply_zero] at e0
      exact absurd (e0.symm ▸ hh.2.2.2 _ ⟨by linarith, by linarith [hs.2, hs'.1]⟩)
        (side_notMem hy')
  · right
    set m := min (T - s) s'
    have hm : 0 < m := lt_min (sub_pos.2 hs.2) hs'.1
    have key : EqOn (fun v => h (v + s)) (fun v => h' (s' - v)) (Icc 0 m) := by
      refine (hh.2.1.comp_add_const _ fun v hv => ⟨by linarith [hv.1, hs.1],
        by linarith [hv.2, min_le_left (T - s) s']⟩).eqOn (hh'.2.1.comp_const_sub _ fun v hv =>
          ⟨by linarith [hv.2, min_le_right (T - s) s'], by linarith [hv.1, hs'.2]⟩)
        isPreconnected_Icc (t := 0) ⟨le_rfl, hm.le⟩ ?_
      have hl : Tendsto (fun v => v + s) (𝓝[Icc 0 m] 0) (𝓝 s) :=
        (Continuous.tendsto' (by fun_prop) 0 s (zero_add s)).mono_left nhdsWithin_le_nhds
      filter_upwards [hl.eventually hd] with v hv
      rw [← hv]
      congr 1
      ring
    have e0 := key ⟨hm.le, le_rfl⟩
    simp only at e0
    rcases le_or_gt s' (T - s) with hle | hlt
    · rw [show m = s' from min_eq_right hle, sub_self, hh'.apply_zero] at e0
      exact ⟨hy, hy', h, ⟨by linarith [hs.1, hs'.1],
        hh.2.1.mono (Icc_subset_Icc_right (by linarith)), hh.2.2.1,
        fun x hx => hh.2.2.2 x ⟨hx.1, by linarith [hx.2]⟩⟩, by rw [add_comm]; exact e0⟩
    · rw [show m = T - s from min_eq_left hlt.le, sub_add_cancel] at e0
      refine absurd ?_ (hT.resolve_left (by linarith))
      rw [e0]
      exact hh'.2.2.2 _ ⟨by linarith, by linarith [hs'.2, hs.2]⟩

/-- A ray which does not stay inside leaves through a side, meets a corner, or runs into one of
the special points of the closure. -/
theorem exits_or_corner_or_germ (hy : y ∈ Ioo 0 (C.len i)) (hst : ¬C.Stays i y) :
    (∃ T j y', C.Exits i y T j y') ∨ (∃ T h, C.IsRun i y T h ∧ h T ∈ C.corners) ∨
      ∃ L > 0, ∃ h, D.IsHSeg h (Ico 0 L) ∧ (h =ᶠ[𝓝[≥] 0] fun x : ℝ => C.side i (x + y * I)) ∧
        (∀ x ∈ Ioo 0 L, h x ∈ C.inner) ∧ ∃ q j, (∃ x ∈ closure C.inner, D.point q = some x) ∧
          ∀ᶠ u in 𝓝[>] (0 : ℝ), h (L - u) = D.quarter q (2 * j) u := by
  have hw := C.width_pos
  -- the first point outside along a segment
  have first : ∀ (h : ℝ → X) (T : ℝ), 0 < T → D.IsHSeg h (Icc 0 T) →
      (h =ᶠ[𝓝[≥] 0] fun x : ℝ => C.side i (x + y * I)) → (∃ x ∈ Ioc 0 T, h x ∉ C.inner) →
      ∃ b ∈ Ioc 0 T, C.IsRun i y b h ∧ h b ∉ C.inner := by
    intro h T hT hh hst' hbad
    obtain ⟨x, hx, hxn⟩ := hbad
    obtain ⟨η, hη, hsub⟩ := mem_nhdsGE_iff_exists_Ico_subset.1 hst'
    set η' := min (min η C.width) x / 2 with hη'def
    have hη' : 0 < η' := half_pos (lt_min (lt_min hη hw) hx.1)
    have hnear : ∀ v ∈ Ioc 0 η', h v ∈ C.inner := fun v hv => by
      have h1 : v < η := by
        linarith [hv.2, hη'def, min_le_left (min η C.width) x, min_le_left η C.width]
      have h2 : v < C.width := by
        linarith [hv.2, hη'def, min_le_left (min η C.width) x, min_le_right η C.width]
      rw [show h v = C.side i (v + y * I) from hsub ⟨hv.1.le, h1⟩]
      exact C.inner_side i v ⟨hv.1, h2⟩ y hy
    have hη'x : η' ≤ x := by linarith [hη'def, min_le_right (min η C.width) x, hx.1]
    set S := Icc η' T ∩ h ⁻¹' C.innerᶜ
    have hS : IsClosed S := (hh.continuousOn.mono (Icc_subset_Icc_left hη'.le))
      |>.preimage_isClosed_of_isClosed isClosed_Icc C.isOpen_inner.isClosed_compl
    have hne : S.Nonempty := ⟨x, ⟨hη'x, hx.2⟩, hxn⟩
    have hbdd : BddBelow S := ⟨η', fun v hv => hv.1.1⟩
    obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hS.csInf_mem hne hbdd
    refine ⟨sInf S, ⟨hη'.trans_le hb1, hb2⟩,
      ⟨hη'.trans_le hb1, hh.mono (Icc_subset_Icc_right hb2), hst', fun v hv => ?_⟩, hb3⟩
    rcases le_or_gt v η' with hle | hgt
    · exact hnear v ⟨hv.1, hle⟩
    · by_contra hvn
      exact (csInf_le hbdd ⟨⟨hgt.le, hv.2.le.trans hb2⟩, hvn⟩).not_gt hv.2
  have concl : ∀ (h : ℝ → X) b, C.IsRun i y b h → h b ∉ C.inner →
      (∃ T j y', C.Exits i y T j y') ∨ ∃ T h, C.IsRun i y T h ∧ h T ∈ C.corners := by
    intro h b hb hbn
    rcases C.exit h 0 b hb.1 hb.2.1 hb.2.2.2 hbn with ⟨j, y', hy', e⟩ | hc
    · exact Or.inl ⟨b, j, y', hy, hy', h, hb, e⟩
    · exact Or.inr ⟨b, h, hb, hc⟩
  rcases exists_ray (C.isOpen_strip i) (C.side_natural i)
      (C.mul_I_mem_strip (Ioo_subset_Icc_self hy)) with
    ⟨h, hh, hs⟩ | ⟨L, hL, h, hh, hs, q, j, hgerm⟩
  · obtain ⟨T, hT, hbad⟩ : ∃ T > 0, ∃ x ∈ Ioc 0 T, h x ∉ C.inner := by
      by_contra! hc
      exact hst fun T hT => ⟨h, ⟨hT, hh.mono Icc_subset_Ici_self, hs,
        fun x hx => hc x hx.1 x ⟨hx.1, le_rfl⟩⟩, hc T hT T ⟨hT, le_rfl⟩⟩
    obtain ⟨b, -, hb, hbn⟩ := first h T hT (hh.mono Icc_subset_Ici_self) hs hbad
    exact (concl h b hb hbn).imp_right Or.inl
  by_cases hall : ∀ x ∈ Ioo 0 L, h x ∈ C.inner
  swap
  · push Not at hall
    obtain ⟨x, hx, hxn⟩ := hall
    obtain ⟨b, -, hb, hbn⟩ := first h x hx.1 (hh.mono fun v hv => ⟨hv.1, hv.2.trans_lt hx.2⟩) hs
      ⟨x, ⟨hx.1, le_rfl⟩, hxn⟩
    exact (concl h b hb hbn).imp_right Or.inl
  refine Or.inr (Or.inr ⟨L, hL, h, hh, hs, hall, q, j, ?_, hgerm⟩)
  have hev : ∀ᶠ u in 𝓝[>] (0 : ℝ), h (L - u) ∈ C.inner := by
    filter_upwards [Ioo_mem_nhdsGT hL] with u hu
    exact hall _ ⟨by linarith [hu.2], by linarith [hu.1]⟩
  cases hq : D.point q with
  | none =>
    obtain ⟨r, hr, hout⟩ := D.eventually_notMem_compact q hq _ C.isCompact_closure
    obtain ⟨u, hu, hu', hu''⟩ := (hev.and (hgerm.and (Ioo_mem_nhdsGT hr : ∀ᶠ u in 𝓝[>] (0 : ℝ),
      u ∈ Ioo 0 r))).exists
    exact absurd (subset_closure (hu' ▸ hu)) (hout _ _ (ofReal_mem_quarterDisc hu''))
  | some x =>
    refine ⟨x, mem_closure_of_tendsto (((D.tendsto_point q x hq (2 * j)).comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((continuous_ofReal.tendsto' 0 0 ofReal_zero).mono_left nhdsWithin_le_nhds)
        (Filter.mem_of_superset (Ioo_mem_nhdsGT D.radius_pos)
          fun u hu => ofReal_mem_quarterDisc hu))).congr' (hgerm.mono fun u hu => hu.symm))
      hev, rfl⟩

/-- Two runs with the same end germ are one. -/
theorem eq_of_end_eq {L L' : ℝ} (hy : y ∈ Ioo 0 (C.len i)) (hy' : y' ∈ Ioo 0 (C.len i'))
    (hL : 0 < L) (hL' : 0 < L') (hh : D.IsHSeg h (Ico 0 L)) (hh' : D.IsHSeg h' (Ico 0 L'))
    (h0 : h 0 = C.side i (y * I)) (h0' : h' 0 = C.side i' (y' * I))
    (hin : ∀ x ∈ Ioo 0 L, h x ∈ C.inner) (hin' : ∀ x ∈ Ioo 0 L', h' x ∈ C.inner)
    (e : ∀ᶠ u in 𝓝[>] (0 : ℝ), h (L - u) = h' (L' - u)) : i = i' ∧ y = y' := by
  set m := min L L'
  have hm : 0 < m := lt_min hL hL'
  obtain ⟨η, hη, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 e
  set η' := min η m / 2 with hη'def
  have hη' : 0 < η' := half_pos (lt_min hη hm)
  have hη1 : η' < η := by linarith [hη'def, min_le_left η m, show (0 : ℝ) < η from hη]
  have hη2 : η' < m := by linarith [hη'def, min_le_right η m]
  have key : EqOn (fun v => h (L - v)) (fun v => h' (L' - v)) (Ioc 0 m) := by
    refine (hh.comp_const_sub L fun v hv => ⟨by linarith [hv.2, min_le_left L L'],
      by linarith [hv.1]⟩).eqOn (hh'.comp_const_sub L' fun v hv =>
        ⟨by linarith [hv.2, min_le_right L L'], by linarith [hv.1]⟩) isPreconnected_Ioc
      (t := η') ⟨hη', hη2.le⟩ (mem_of_superset
        (mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds hη' hη1)) hsub)
  have e0 := key ⟨hm, le_rfl⟩
  simp only at e0
  rcases lt_trichotomy L L' with hlt | rfl | hlt
  · rw [show m = L from min_eq_left hlt.le, sub_self, h0] at e0
    exact absurd (e0 ▸ hin' _ ⟨by linarith, by linarith⟩) (side_notMem hy)
  · rw [show m = L from min_self L, sub_self, h0, h0'] at e0
    exact C.side_injective i i' y (Ioo_subset_Icc_self hy) y' (Ioo_subset_Icc_self hy') e0
  · rw [show m = L' from min_eq_right hlt.le, sub_self, h0'] at e0
    exact absurd (e0.symm ▸ hin _ ⟨by linarith, by linarith⟩) (side_notMem hy')

/-- **There are finitely many breaks.** -/
theorem finite_breaks : {p : C.ι × ℝ | C.IsBreak p.1 p.2}.Finite := by
  classical
  -- segments into a point have two possible ends
  set A : Set (C.ι × ℝ) := {p | p.2 ∈ Ioo 0 (C.len p.1) ∧
    ∃ T h, C.IsRun p.1 p.2 T h ∧ h T ∈ C.corners}
  set Q := {q : D.Special | ∃ x ∈ closure C.inner, D.point q = some x}
  set B : Set (C.ι × ℝ) := {p | p.2 ∈ Ioo 0 (C.len p.1) ∧ ∃ L > 0, ∃ h, D.IsHSeg h (Ico 0 L) ∧
    h 0 = C.side p.1 (p.2 * I) ∧ (∀ x ∈ Ioo 0 L, h x ∈ C.inner) ∧ ∃ q ∈ Q, ∃ j : ℤ,
      ∀ᶠ u in 𝓝[>] (0 : ℝ), h (L - u) = D.quarter q (2 * j) u}
  suffices hAB : A.Finite ∧ B.Finite by
    refine (hAB.1.union hAB.2).subset fun p hp => ?_
    rcases exits_or_corner_or_germ hp.1 hp.2.1 with he | hc | ⟨L, hL, h, hh, hs, hin, q, j, hq, hg⟩
    · exact absurd he hp.2.2
    · exact Or.inl ⟨hp.1, hc⟩
    · exact Or.inr ⟨hp.1, L, hL, h, hh, by simpa using hs.self_of_nhdsWithin self_mem_Ici, hin,
        q, hq, j, hg⟩
  constructor
  · -- the key of a run into a corner is the corner and the sign in a fixed chart
    have hch : ∀ c : X, ∃ e : OpenPartialHomeomorph X ℂ,
        (∃ e ∈ D.charts, c ∈ e.source) → e ∈ D.charts ∧ c ∈ e.source := fun c => by
      by_cases hc : ∃ e ∈ D.charts, c ∈ e.source
      · obtain ⟨e, he, hs⟩ := hc
        exact ⟨e, fun _ => ⟨he, hs⟩⟩
      · exact ⟨⟨⟨⟨fun _ => 0, fun _ => c, ∅, ∅, by simp, by simp, by simp, by simp⟩,
          continuousOn_empty _, continuousOn_empty _⟩, isOpen_empty, isOpen_empty⟩,
          fun h => absurd h hc⟩
    choose ch hch using hch
    have hk2 : ∀ p : A, ∃ (c : X) (σ : ℤˣ) (T : ℝ) (h : ℝ → X), c ∈ C.corners ∧
        C.IsRun p.1.1 p.1.2 T h ∧
        ∀ᶠ u : ℝ in 𝓝[>] 0, h (T - u) = (ch c).symm (((σ : ℤ) : ℂ) * u + ch c c) := by
      rintro ⟨p, hp⟩
      obtain ⟨T, h, hh, hc⟩ := hp.2
      set c := h T with he
      have hce : ∃ e ∈ D.charts, c ∈ e.source := by
        obtain ⟨e, hee, -, -, hs, -⟩ := isHSeg_iff.1 hh.2.1 T (right_mem_Icc.2 hh.1.le)
        exact ⟨e, hee, hs⟩
      obtain ⟨hec, hcs⟩ := hch c hce
      have hrev : D.IsHSeg (fun u => h (T - u)) (Icc 0 T) :=
        hh.2.1.comp_const_sub T fun u hu => ⟨by linarith [hu.2], by linarith [hu.1]⟩
      obtain ⟨σ, hσ⟩ := exists_affine_eq hrev (D.isNatural_symm hec)
        ((ch c).open_target.mem_nhds ((ch c).map_source hcs))
        (mem_image_of_mem ofReal (left_mem_Icc.2 hh.1.le))
        (show h (T - ((0 : ℝ) : ℂ).re) = (ch c).symm (ch c c) by
          rw [ofReal_re, sub_zero, (ch c).left_inv hcs])
      rw [EventuallyEq, nhdsWithin_real, eventually_map] at hσ
      refine ⟨c, σ, T, h, hc, hh, ?_⟩
      rw [← nhdsWithin_Ioc_eq_nhdsGT hh.1]
      filter_upwards [hσ.filter_mono (nhdsWithin_mono _ Ioc_subset_Icc_self)] with u hu
      simpa using hu
    choose c σ T h hc hh hev using hk2
    have := C.finite_corners.to_subtype
    refine Set.finite_coe_iff.1 (Finite.of_injective
      (fun p : A => ((⟨c p, hc p⟩ : C.corners), σ p)) fun p p' hpp => ?_)
    simp only [Prod.mk.injEq, Subtype.mk.injEq] at hpp
    have := eq_of_end_eq p.2.1 p'.2.1 (hh p).1 (hh p').1
      ((hh p).2.1.mono Ico_subset_Icc_self) ((hh p').2.1.mono Ico_subset_Icc_self)
      (hh p).apply_zero (hh p').apply_zero (hh p).2.2.2 (hh p').2.2.2
      (by filter_upwards [hev p, hev p'] with u hu hu'; rw [hu, hu', hpp.1, hpp.2])
    exact Subtype.ext (Prod.ext this.1 this.2)
  · have hQ : Q.Finite := D.finite_special C.isCompact_closure
    choose L hL h hh h0 hin q hq j hev using fun p : B => p.2.2
    have := hQ.to_subtype
    set K : Set (D.Special × ℤ) := ⋃ q ∈ Q, {q} ×ˢ Icc 0 (D.period q : ℤ)
    have hKf : K.Finite :=
      hQ.biUnion fun q _ => (finite_singleton q).prod (finite_Icc _ _)
    have := hKf.to_subtype
    have hmem : ∀ p : B, (q p, (2 * j p) % (D.period (q p) : ℤ)) ∈ K := fun p => by
      obtain ⟨x, -, hx⟩ := hq p
      have hne : D.period (q p) ≠ 0 := fun h => by
        rw [(D.period_eq_zero_iff _).1 h] at hx
        simp at hx
      refine mem_biUnion (hq p) ⟨rfl, Int.emod_nonneg _ (by exact_mod_cast hne), ?_⟩
      exact (Int.emod_lt_of_pos _ (by exact_mod_cast Nat.pos_of_ne_zero hne)).le
    refine Set.finite_coe_iff.1 (Finite.of_injective (fun p : B => (⟨_, hmem p⟩ : K))
      fun p p' hpp => ?_)
    simp only [Subtype.mk.injEq, Prod.mk.injEq] at hpp
    have := eq_of_end_eq p.2.1 p'.2.1 (hL p) (hL p') (hh p) (hh p') (h0 p) (h0 p') (hin p)
      (hin p') (by
        filter_upwards [hev p, hev p'] with u hu hu'
        rw [hu, hu', ← hpp.1, quarter_eq_of_dvd (q p) (k := 2 * j p) (k' := 2 * j p')]
        rw [← hpp.1] at hpp
        exact Int.ModEq.dvd hpp.2)
    exact Subtype.ext (Prod.ext this.1 this.2)

/-- A ray which stays inside has runs of every length, injectively. -/
theorem Stays.eq_of_apply_eq (H : C.Stays i y) (hy : y ∈ Ioo 0 (C.len i))
    (hy' : y' ∈ Ioo 0 (C.len i)) (hh : C.IsRun i y T h) (hh' : C.IsRun i y' T' h') {s s' : ℝ}
    (hs : s ∈ Ioo 0 T) (hs' : s' ∈ Ioo 0 T') (e : h s = h' s') : y = y' ∧ s = s' := by
  obtain ⟨k, hk, hkin⟩ := H (max T (s + s')) (lt_max_of_lt_left hh.1)
  rw [hh.eqOn hk ⟨hs.1.le, le_min hs.2.le (hs.2.le.trans (le_max_left _ _))⟩] at e
  rcases hk.eq_or_exits hh' hy hy' ⟨hs.1, hs.2.trans_le (le_max_left _ _)⟩ hs'
    (Or.inl (le_max_right _ _)) e with ⟨-, h1, h2⟩ | hx
  · exact ⟨h1, h2⟩
  · exact absurd hx H.not_exits

/-- The rays of an interval which stay inside fill a natural map of a half strip. -/
theorem exists_natural_of_stays {α β : ℝ} (hJ : Ioo α β ⊆ Ioo 0 (C.len i))
    (H : ∀ t ∈ Ioo α β, C.Stays i t) :
    ∃ Ψ : ℂ → X, IsNatural D.charts Ψ {z | 0 < z.re ∧ z.im ∈ Ioo α β} ∧
      ∀ x t : ℝ, 0 < x → t ∈ Ioo α β → ∃ T h, C.IsRun i t T h ∧ x < T ∧ Ψ (x + t * I) = h x := by
  classical
  let P : ℂ → Prop := fun z => 0 < z.re ∧ z.im ∈ Ioo α β
  choose r hr hrin using fun z : {z // P z} => H z.1.im z.2.2 (z.1.re + 1) (by linarith [z.2.1])
  let Ψ : ℂ → X := fun z => if hz : P z then r ⟨z, hz⟩ z.re else C.side i 0
  have hΨ : ∀ z (hz : P z), ∀ T h, C.IsRun i z.im T h → z.re ≤ T → Ψ z = h z.re := by
    intro z hz T h hh hle
    simp only [Ψ, dif_pos hz]
    exact (hr ⟨z, hz⟩).eqOn hh ⟨hz.1.le, le_min (by linarith) hle⟩
  have hPo : IsOpen {z | P z} :=
    (isOpen_Ioi.preimage continuous_re).inter (isOpen_Ioo.preimage continuous_im)
  refine ⟨Ψ, IsNatural.of_nhdsWithin fun z hz => ?_, fun x t hx ht => ?_⟩
  · obtain ⟨h, hh, -⟩ := H z.im hz.2 (z.re + 2) (by linarith [hz.1])
    obtain ⟨δ, hδ, Φ, hΦ, hF, -⟩ := hh.exists_sweep (hJ hz.2)
    obtain ⟨ε, hε, hFε⟩ := Metric.eventually_nhds_iff.1 hF
    set U := {w : ℂ | P w ∧ w.re < z.re + 1 ∧ |w.im - z.im| < min δ ε}
    have hUo : IsOpen U := hPo.inter ((isOpen_Iio.preimage continuous_re).inter
      (isOpen_lt (continuous_im.sub continuous_const).abs continuous_const))
    have hzU : z ∈ U := ⟨hz, by linarith, by simp [lt_min hδ hε]⟩
    refine ⟨U, hzU, mem_nhdsWithin_of_mem_nhds (hUo.mem_nhds hzU),
      (hΦ.mono (fun w (hw : w ∈ U) => ⟨⟨by linarith [hw.1.1], by linarith [hw.2.1]⟩,
        hw.2.2.trans_le (min_le_left _ _)⟩)).congr fun w hw => ?_⟩
    obtain ⟨k, hk, -⟩ := H w.im hw.1.2 (z.re + 1) (by linarith [hw.1.1, hw.2.1])
    rw [hΨ w hw.1 _ k hk hw.2.1.le]
    have hline : ∀ x ∈ Icc 0 (z.re + 1), (x : ℂ) + w.im * I ∈
        {v : ℂ | v.re ∈ Ioo (-δ) (z.re + 2 + δ) ∧ |v.im - z.im| < δ} := fun x hx =>
      ⟨⟨by simp; linarith [hx.1], by simp; linarith [hx.2]⟩,
        by simpa using hw.2.2.trans_le (min_le_left _ _)⟩
    have heq : EqOn k (fun x : ℝ => Φ (x + w.im * I)) (Icc 0 (z.re + 1)) := by
      refine hk.2.1.eqOn_of_start (isHSeg_line hΦ _ hline) isPreconnected_Icc
        ⟨le_rfl, hk.1.le⟩ Icc_subset_Ici_self (hk.2.2.1.trans ?_)
      have h1 := hFε (show dist w.im z.im < ε by
        rw [Real.dist_eq]; exact hw.2.2.trans_le (min_le_right _ _))
      exact ((Continuous.tendsto' (f := fun x : ℝ => (x : ℂ) + w.im * I) (by fun_prop) 0 _
        (by simp)).mono_left nhdsWithin_le_nhds).eventually (h1.mono fun v hv => hv.symm)
    rw [heq ⟨hw.1.1.le, hw.2.1.le⟩]
    simp [re_add_im]
  · obtain ⟨h, hh, -⟩ := H t ht (x + 1) (by linarith)
    refine ⟨x + 1, h, hh, by linarith, ?_⟩
    have := hΨ (x + t * I) ⟨by simpa using hx, by simpa using ht⟩ (x + 1) h (by simpa using hh)
      (by simp)
    simpa using this

omit [T2Space X] in
/-- A compact set is covered, off the special points, by finitely many small convex natural
pieces. -/
theorem exists_pieces {K : Set X} (hK : IsCompact K) {η : ℝ} (hη : 0 < η) :
    ∃ (κ : Type) (_ : Finite κ) (φ : κ → ℂ → X) (S : κ → Set ℂ),
      (∀ k, IsNatural D.charts (φ k) (S k) ∧ Convex ℝ (S k) ∧ ∀ z ∈ S k, ∀ w ∈ S k, dist z w < η) ∧
      ∀ x ∈ K, (∀ q, D.point q ≠ some x) → ∃ k, ∃ z ∈ S k, φ k z = x := by
  classical
  have hloc : ∀ x : X, ∃ (U : Set X) (l : List ((ℂ → X) × Set ℂ)), U ∈ 𝓝 x ∧
      (∀ p ∈ l, IsNatural D.charts p.1 p.2 ∧ Convex ℝ p.2 ∧ ∀ z ∈ p.2, ∀ w ∈ p.2, dist z w < η) ∧
      ∀ x' ∈ U, (∀ q, D.point q ≠ some x') → ∃ p ∈ l, ∃ z ∈ p.2, p.1 z = x' := by
    intro x
    by_cases hx : ∃ q, D.point q = some x
    · obtain ⟨q, hq⟩ := hx
      set s := min (η / 2) (D.radius / 2)
      have hs : 0 < s := lt_min (half_pos hη) (half_pos D.radius_pos)
      have hsr : s < D.radius := (min_le_right _ _).trans_lt (half_lt_self D.radius_pos)
      have hne : D.period q ≠ 0 := fun h => by
        rw [(D.period_eq_zero_iff _).1 h] at hq
        simp at hq
      refine ⟨_, (List.range (D.period q)).map fun k : ℕ => (fun w => D.quarter q k (w / I ^ (k : ℤ)),
        (fun z => I ^ (k : ℤ) * z) '' quarterDisc s), D.mem_nhds_point q x hq s ⟨hs, hsr⟩, ?_, ?_⟩
      · simp only [List.mem_map, forall_exists_index, and_imp]
        rintro _ k - rfl
        refine ⟨(D.quarter_natural q k).mono (image_mono (quarterDisc_mono hsr.le)),
          (convex_quarterDisc s).linear_image (LinearMap.mulLeft ℝ (I ^ (k : ℤ))), ?_⟩
        rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩
        rw [dist_eq_norm, ← mul_sub, norm_mul, norm_zpow, norm_I, one_zpow, one_mul]
        linarith [norm_sub_le z w, hz.2.2.2, hw.2.2.2, min_le_left (η / 2) (D.radius / 2)]
      · rintro x' hx' hreg
        rcases hx' with rfl | hx'
        · exact absurd hq (hreg q)
        obtain ⟨k, z, hz, rfl⟩ := mem_iUnion.1 hx'
        have hp : (0 : ℤ) < (D.period q : ℤ) := by exact_mod_cast Nat.pos_of_ne_zero hne
        refine ⟨_, List.mem_map.2 ⟨(k % (D.period q : ℤ)).toNat, List.mem_range.2 ?_, rfl⟩, _,
          mem_image_of_mem _ hz, ?_⟩
        · have := Int.emod_lt_of_pos k hp
          have := Int.emod_nonneg k hp.ne'
          omega
        · simp only [Int.toNat_of_nonneg (Int.emod_nonneg k hp.ne'),
            mul_div_cancel_left₀ _ (zpow_ne_zero _ I_ne_zero)]
          rw [quarter_eq_of_dvd q (Int.dvd_self_sub_emod : (D.period q : ℤ) ∣ k - _)]
    · obtain ⟨e, he, hxe⟩ := D.exists_chart x (not_exists.1 hx)
      obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.1 (e.open_target.mem_nhds (e.map_source hxe))
      set r' := min r (η / 2)
      have hr' : 0 < r' := lt_min hr (half_pos hη)
      refine ⟨e.source ∩ e ⁻¹' ball (e x) r', [(e.symm, ball (e x) r')],
        (e.isOpen_inter_preimage isOpen_ball).mem_nhds ⟨hxe, mem_ball_self hr'⟩, ?_, ?_⟩
      · simp only [List.mem_singleton, forall_eq]
        refine ⟨(D.isNatural_symm he).mono
          ((ball_subset_ball (min_le_left _ _)).trans hsub), convex_ball _ _, fun z hz w hw => ?_⟩
        linarith [dist_triangle_right z w (e x), mem_ball.1 hz, mem_ball.1 hw,
          min_le_right r (η / 2)]
      · intro x' hx' _
        exact ⟨_, List.mem_singleton_self _, e x', hx'.2, e.left_inv hx'.1⟩
  choose U l hU hl hcov using hloc
  obtain ⟨T, -, hT⟩ := hK.elim_nhds_subcover U fun x _ => hU x
  set L := T.toList.flatMap l
  refine ⟨Fin L.length, inferInstance, fun k => (L.get k).1, fun k => (L.get k).2, fun k => ?_,
    fun x hx hreg => ?_⟩
  · obtain ⟨a, -, ha⟩ := List.mem_flatMap.1 (L.get_mem k)
    exact hl a _ ha
  · obtain ⟨a, ha, hxa⟩ := mem_iUnion₂.1 (hT hx)
    obtain ⟨p, hp, z, hz, e⟩ := hcov a x hxa hreg
    obtain ⟨k, hk⟩ := List.mem_iff_get.1 (List.mem_flatMap.2 ⟨a, Finset.mem_toList.2 ha, hp⟩ : p ∈ L)
    subst hk
    exact ⟨k, z, hz, e⟩

/-- **No interval of rays stays inside for ever.** -/
theorem not_forall_stays {α β : ℝ} (hαβ : α < β) (hJ : Ioo α β ⊆ Ioo 0 (C.len i)) :
    ¬∀ t ∈ Ioo α β, C.Stays i t := by
  intro H
  obtain ⟨Ψ, hΨ, hrun⟩ := exists_natural_of_stays hJ H
  set η := (β - α) / 4 with hη
  have hη0 : 0 < η := by linarith
  obtain ⟨κ, hκ, φ, S, hS, hcov⟩ := exists_pieces (D := D) C.isCompact_closure hη0
  set y₀ := (α + β) / 2 with hy₀def
  have hy₀ : y₀ ∈ Ioo α β := ⟨by linarith, by linarith⟩
  set ζ : ℕ → ℂ := fun n => ((4 * η * (n + 1) : ℝ) : ℂ) + y₀ * I with hζdef
  have hζ : ∀ n, ζ n ∈ {z : ℂ | 0 < z.re ∧ z.im ∈ Ioo α β} := fun n =>
    ⟨by simp [hζdef]; positivity, by simpa [hζdef] using hy₀⟩
  have hpick : ∀ n, ∃ k, ∃ z ∈ S k, φ k z = Ψ (ζ n) := by
    intro n
    obtain ⟨T, h, hh, hlt, he⟩ := hrun (4 * η * (n + 1)) y₀ (by positivity) hy₀
    refine hcov _ (subset_closure ?_) fun q hq => ?_
    · rw [hζdef, he]
      exact hh.2.2.2 _ ⟨by positivity, hlt⟩
    · obtain ⟨e, he', -, -, hs, -⟩ := hΨ _ (hζ n)
      exact D.notMem_source q _ hq e he' hs
  choose k z hz hφ using hpick
  obtain ⟨n, n', hne, hk⟩ := Finite.exists_ne_map_eq_of_infinite k
  obtain ⟨hnat, hconv, hdiam⟩ := hS (k n)
  have hz' : z n' ∈ S (k n) := hk ▸ hz n'
  obtain ⟨σ, hσ⟩ := exists_eqOn_comp_affine hΨ hnat (hζ n) (hz n) (hφ n).symm
  have hsub : segment ℝ (z n) (z n') ⊆ S (k n) := hconv.segment_subset (hz n) hz'
  have hσ1 : ∀ v, ‖((σ : ℤ) : ℂ) * v‖ = ‖v‖ := fun v => by
    rcases Int.units_eq_one_or σ with rfl | rfl <;> simp
  have hmap : ∀ v ∈ segment ℝ (z n) (z n'),
      |((((σ : ℤ) : ℂ) * (v - z n) + ζ n)).re - 4 * η * (n + 1)| < η ∧
      |((((σ : ℤ) : ℂ) * (v - z n) + ζ n)).im - y₀| < η := fun v hv => by
    have hd := hdiam _ (hsub hv) _ (hz n)
    rw [dist_eq_norm, ← hσ1] at hd
    constructor
    · have := (abs_re_le_norm _).trans_lt hd
      simpa [hζdef] using this
    · have := (abs_im_le_norm _).trans_lt hd
      simpa [hζdef] using this
  have hdom : ∀ v ∈ segment ℝ (z n) (z n'),
      ((σ : ℤ) : ℂ) * (v - z n) + ζ n ∈ {z : ℂ | 0 < z.re ∧ z.im ∈ Ioo α β} := fun v hv => by
    obtain ⟨h1, h2⟩ := hmap v hv
    rw [abs_lt] at h1 h2
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    exact ⟨by nlinarith, by linarith, by linarith⟩
  have heq := hσ (segment ℝ (z n) (z n')) hsub (convex_segment _ _).isPreconnected
    (left_mem_segment _ _ _) hdom (right_mem_segment _ _ _)
  simp only at heq
  rw [hk, hφ n'] at heq
  set w := ((σ : ℤ) : ℂ) * (z n' - z n) + ζ n
  obtain ⟨hw1, hw2⟩ := hdom _ (right_mem_segment _ _ _)
  obtain ⟨T, h, hh, hlt, he⟩ := hrun (4 * η * (n' + 1)) y₀ (by positivity) hy₀
  obtain ⟨T', h', hh', hlt', he'⟩ := hrun w.re w.im hw1 hw2
  have e : h (4 * η * (n' + 1)) = h' w.re := by
    rw [← he, ← he', re_add_im]
    exact heq
  obtain ⟨-, hs⟩ := (H y₀ hy₀).eq_of_apply_eq (hJ hy₀) (hJ hw2) hh hh'
    ⟨by positivity, hlt⟩ ⟨hw1, hlt'⟩ e
  have h1 := (hmap _ (right_mem_segment _ _ _)).1
  rw [← hs] at h1
  have : |((n' : ℝ) - n)| * (4 * η) < η := by
    rw [← abs_of_pos (by linarith : (0 : ℝ) < 4 * η), ← abs_mul]
    rw [show ((n' : ℝ) - n) * (4 * η) = 4 * η * (n' + 1) - 4 * η * (n + 1) by ring]
    exact h1
  have h1' : (1 : ℝ) ≤ |((n' : ℝ) - n)| := by
    have : (1 : ℤ) ≤ |(n' : ℤ) - n| := Int.one_le_abs (sub_ne_zero.2 (by exact_mod_cast hne.symm))
    exact_mod_cast this
  nlinarith

/-- **Between breaks the rays leave by one translation.** -/
theorem exists_translation {α β : ℝ} (hαβ : α < β) (hJ : Ioo α β ⊆ Ioo 0 (C.len i))
    (hbr : ∀ t ∈ Ioo α β, ¬C.IsBreak i t) :
    ∃ T j c, ∀ t ∈ Ioo α β, C.Exits i t T j (c - t) := by
  have hdich : ∀ t ∈ Ioo α β, C.Stays i t ∨ ∃ T j y', C.Exits i t T j y' := fun t ht => by
    have := hbr t ht
    unfold IsBreak at this
    tauto
  obtain ⟨y₁, hy₁, T, j, y', hex⟩ : ∃ y₁ ∈ Ioo α β, ∃ T j y', C.Exits i y₁ T j y' := by
    by_contra hc
    exact not_forall_stays hαβ hJ fun t ht => (hdich t ht).resolve_right fun he =>
      hc ⟨t, ht, he⟩
  refine ⟨T, j, y' + y₁, ?_⟩
  have : PreconnectedSpace (Ioo α β) := Subtype.preconnectedSpace isPreconnected_Ioo
  set S := {t : Ioo α β | C.Exits i t T j (y' + y₁ - t)}
  suffices hS : S = univ by
    intro t ht
    have : (⟨t, ht⟩ : Ioo α β) ∈ S := hS ▸ mem_univ _
    exact this
  refine IsClopen.eq_univ ⟨isClosed_iff_clusterPt.2 fun t₀ ht₀ => ?_, ?_⟩
    ⟨⟨y₁, hy₁⟩, by simpa [S] using hex⟩
  · -- a limit of exits at length `T` exits at length `T`
    have hfreq : ∃ᶠ t in 𝓝 (t₀ : ℝ), C.Exits i t T j (y' + y₁ - t) :=
      (continuous_subtype_val.tendsto t₀).frequently (clusterPt_principal_iff_frequently.1 ht₀)
    obtain ⟨-, -, h, hh, he⟩ := hex
    rcases hdich t₀ t₀.2 with hst | ⟨T', j', y'', hex'⟩
    · exfalso
      obtain ⟨k, hk, hkin⟩ := hst T hh.1
      obtain ⟨δ, hδ, Ψ, hΨ, hF, hΨk⟩ := hk.exists_sweep (hJ t₀.2)
      have hRo : IsOpen {z : ℂ | z.re ∈ Ioo (-δ) (T + δ) ∧ |z.im - t₀| < δ} :=
        (isOpen_Ioo.preimage continuous_re).inter (isOpen_lt (continuous_im.sub continuous_const).abs continuous_const)
      have hin : ∀ᶠ t : ℝ in 𝓝 (t₀ : ℝ), Ψ (T + t * I) ∈ C.inner := by
        refine (Continuous.tendsto' (f := fun t : ℝ => (T : ℂ) + t * I) (by fun_prop) t₀ _
          rfl).eventually ((hΨ.continuousOn.continuousAt (hRo.mem_nhds ⟨⟨by simp; linarith [hh.1],
            by simp; linarith⟩, by simpa using hδ⟩)).eventually ?_)
        exact C.isOpen_inner.mem_nhds ((hΨk T ⟨hh.1.le, le_rfl⟩).symm ▸ hkin)
      obtain ⟨t, ⟨-, hy'', k', hk', hke⟩, hti, htF, htδ⟩ := (hfreq.and_eventually (hin.and (hF.and
        ((Continuous.tendsto' (f := fun t : ℝ => |t - (t₀ : ℝ)|) (by fun_prop) (t₀ : ℝ) 0 (by simp)).eventually
          (eventually_lt_nhds hδ))))).exists
      have heq : EqOn k' (fun x : ℝ => Ψ (x + t * I)) (Icc 0 T) := by
        refine hk'.2.1.eqOn_of_start (isHSeg_line hΨ _ fun x hx =>
          ⟨⟨by simp; linarith [hx.1], by simp; linarith [hx.2]⟩, by simpa using htδ⟩)
          isPreconnected_Icc ⟨le_rfl, hh.1.le⟩ Icc_subset_Ici_self (hk'.2.2.1.trans ?_)
        exact ((Continuous.tendsto' (f := fun x : ℝ => (x : ℂ) + t * I) (by fun_prop) 0 _
          (by simp)).mono_left nhdsWithin_le_nhds).eventually (htF.mono fun v hv => hv.symm)
      have hke' : k' T = Ψ (T + t * I) := heq ⟨hh.1.le, le_rfl⟩
      rw [← hke', hke] at hti
      exact side_notMem hy'' hti
    · obtain ⟨t, ht, ht'⟩ := (hfreq.and_eventually hex'.eventually).exists
      obtain ⟨rfl, rfl, e⟩ := ht.eq ht'
      show C.Exits i t₀ T j (y' + y₁ - t₀)
      rwa [show y' + y₁ - t₀ = y'' by linarith]
  · rw [isOpen_iff_mem_nhds]
    intro t ht
    filter_upwards [continuous_subtype_val.continuousAt.eventually ht.eventually] with v hv
    simpa [S] using hv

end Chamber

end Surface.FlatCover
