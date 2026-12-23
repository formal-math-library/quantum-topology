/-
The ends of a holomorphic curve in tubes with linear flow as graphs of periodic functions.
-/
import Canon.Lemmas.EmbeddedContact.Flat.TamedFrame
import Canon.Lemmas.EmbeddedContact.SheetedEnd.PeriodicValues
import Canon.Lemmas.EmbeddedContact.SheetedEnd.ValueCount
import Canon.Lemmas.SeibergWitten.VortexLine.GaugeGluing
import Canon.Lemmas.SeibergWitten.VortexSurface.FlatChart

/-!
# The ends of a curve in flat tubes

Let the closed orbits at the ends of a holomorphic curve be the cores of tubes with linear flow. At
great heights the curve is in these tubes the union of the graphs of finitely many functions of
height and time. They decay exponentially and close up after several periods.

## Main result

* `SeibergWitten.VortexSurface.exists_ends_eq_graph`
-/

open Complex EmbeddedContact FarFloer.Taubes Filter Function Set
open SeibergWitten.LargeField SeibergWitten.VortexLine
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {o : Manifold.Orientation (𝓡 3) Y}
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {α : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ} {v : Y → Fin 3 → ℝ} {L : ℝ} {ι : Type*}
  {T : ι → LinearTube e} [T2Space Y] [CompactSpace Y] {w : Parametrisation Y}
  {p : ℤˣ → Set Y →₀ ℕ}

/-- **The ends of a curve in one tube** are graphs of functions. -/
private theorem exists_graphs (hα : IsReebFrame o he α v) (hL : IsFlatBelow v L T)
    (hw : w.IsTamedCurve α (leftMul he v)) (hp : w.HasEnds α (p 1) (p (-1)))
    (hpT : ∀ ς, ∀ C ∈ (p ς).support, ∃ i, (T i).orbit = C) (ς : ℤˣ) (i : ι) :
    ∃ (r : ℝ) (l : ℕ) (q : Fin l → ℕ) (ζ : Fin l → ℝ × ℝ → ℂ), (0 < r ∧ r < (T i).radius) ∧
      (∀ c, 0 < q c ∧ (∃ δ > 0, Ends.HasDecay δ (ζ c)) ∧
        ∀ s t, ζ c (s, t + q c * (T i).period) = ζ c (s, t)) ∧
      ∑ c, q c = p ς (T i).orbit ∧ ∀ᶠ s : ℝ in atTop, ∀ t : ℝ,
        (∀ c c' (k : ℤ), ζ c (s, t) = ζ c' (s, t + k * (T i).period) → c = c' ∧ (q c : ℤ) ∣ k) ∧
        ∀ z : ℂ, ‖z‖ < r → (((ς : ℤ) * s, T i (t, z)) ∈ w.image ↔
          ∃ c, ∃ k : ℤ, z = ζ c (s, t + k * (T i).period)) := by
  have hτ := (T i).period_pos
  set τ := (T i).period with hτ0
  obtain ⟨r, hr, hr'⟩ := exists_between (T i).radius_pos
  obtain ⟨K, Φ, hΦ, hK, -, hΦT⟩ := exists_isFibredChart_tube hα hL i ς hr hr'
  have hrz {z : ℂ} (hz : ‖z‖ < 1) : ‖(r : ℂ) * z‖ < r := by
    rw [norm_mul, norm_real, Real.norm_of_nonneg hr.le]
    exact mul_lt_of_lt_one_right hr hz
  -- the closed tube does not meet the other orbits
  obtain ⟨s₀, y, y', h, hy⟩ := Parametrisation.exists_isSheeted_eq (U := T i '' {p | ‖p.2‖ ≤ r})
    hα.isContactForm he (isTamedStructure_leftMul hα) hw hp hΦ
    (fun x hx => hΦT _ _ _ hx ▸ ⟨_, (hrz hx).le, rfl⟩) fun C hC hne => by
      obtain ⟨j, rfl⟩ : ∃ j, (T j).orbit = C := by
        rw [Finsupp.mem_support_iff, Finsupp.add_apply] at hC
        by_cases h1 : p 1 C = 0
        · exact hpT (-1) C (Finsupp.mem_support_iff.2 (by omega))
        · exact hpT 1 C (Finsupp.mem_support_iff.2 h1)
      have hij : i ≠ j := fun h => hne (h ▸ rfl)
      rw [(LinearTube.isClosed_image hr').closure_eq]
      refine (hL.disjoint hij).mono ?_ ?_
      · exact image_mono fun q hq => lt_of_le_of_lt hq hr'
      · exact image_mono fun q hq => by simpa [show q.2 = 0 from hq] using (T j).radius_pos
  -- the values as functions, in the units of the tube
  obtain ⟨l, q, ζ, hζ, hq, hyζ⟩ := h.exists_periodic hΦ.toIsFibredTube (hK _)
  have hς : ((ς : ℤ) : ℝ) * (ς : ℤ) = 1 := by exact_mod_cast Int.units_coe_mul_self ς
  have hςτ : (ς : ℤ) * τ ≠ 0 := mul_ne_zero (left_ne_zero_of_mul_eq_one hς) hτ.ne'
  have hx (t : ℝ) (k : ℤ) : (t + k * τ) / ((ς : ℤ) * τ) =
      t / ((ς : ℤ) * τ) + ((ς * k : ℤ) : ℝ) := by
    field_simp
    push_cast
    linear_combination (-(k * τ)) * hς
  refine ⟨r, l, q, fun c x => r * ζ c (x.1 / τ, x.2 / ((ς : ℤ) * τ)), ⟨hr, hr'⟩,
    fun c => ⟨(hζ c).1, ?_, fun s t => ?_⟩, hq, ?_⟩
  · obtain ⟨δ, hδ, h1⟩ := (hζ c).2.1
    exact ⟨δ / τ, div_pos hδ hτ, (h1.comp_div hτ hςτ).clm (r • ContinuousLinearMap.id ℝ ℂ)⟩
  · have h1 : Periodic (fun t => ζ c (s / τ, t)) (q c) := fun t => (hζ c).2.2 _ t
    have h2 := h1.int_mul ς (t / ((ς : ℤ) * τ))
    have h3 := hx t (q c)
    push_cast at h3
    simp only [h3]
    exact congrArg _ h2
  · filter_upwards [(tendsto_id.atTop_div_const hτ).eventually hyζ,
      (tendsto_id.atTop_div_const hτ).eventually_gt_atTop s₀] with s h1 h2 t
    obtain ⟨h3, h4⟩ := h1 (t / ((ς : ℤ) * τ))
    have hr0 : (r : ℂ) ≠ 0 := ofReal_ne_zero.2 hr.ne'
    refine ⟨fun c c' k h5 => ?_, fun z hz => ?_⟩
    · simp only [hx] at h5
      obtain ⟨h6, h7⟩ := h4 c c' (ς * k) (mul_left_cancel₀ hr0 h5)
      exact ⟨h6, ς.isUnit.dvd_mul_left.1 h7⟩
    · have hz1 : ‖z / r‖ < 1 := by
        rwa [norm_div, norm_real, Real.norm_of_nonneg hr.le, div_lt_one hr]
      have h5 : ((ς : ℤ) * s, T i (t, z)) = Φ (s / τ, t / ((ς : ℤ) * τ), z / r) := by
        rw [hΦT _ _ _ hz1, mul_div_cancel₀ _ hr0, mul_div_cancel₀ _ hςτ, mul_assoc,
          mul_div_cancel₀ _ hτ.ne']
      have h6 := hy (s / τ, t / ((ς : ℤ) * τ)) h2
      rw [h5]
      refine (and_iff_right hz1).symm.trans ((Set.ext_iff.1 h6 (z / r)).trans
        ((h3 (z / r)).trans (exists_congr fun c => ?_)))
      have h7 (k : ℤ) : z / r = ζ c (s / τ, t / ((ς : ℤ) * τ) + k) ↔
          z = r * ζ c (s / τ, (t + (ς * k : ℤ) * τ) / ((ς : ℤ) * τ)) := by
        rw [hx, ← mul_assoc, Int.units_coe_mul_self, one_mul, div_eq_iff hr0, mul_comm]
      constructor
      · rintro ⟨k, hk⟩
        exact ⟨ς * k, (h7 k).1 hk⟩
      · rintro ⟨k, hk⟩
        refine ⟨ς * k, (h7 _).2 ?_⟩
        rwa [← mul_assoc, Int.units_coe_mul_self, one_mul]

/-- Functions that decay are small far out. -/
private theorem eventually_norm_lt {ζ : ℝ × ℝ → ℂ} (hζ : ∃ δ > 0, Ends.HasDecay δ ζ) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ s : ℝ in atTop, ∀ t, ‖ζ (s, t)‖ < ε := by
  obtain ⟨δ, hδ, h⟩ := hζ
  exact (eventually_comap.1 ((h.tendsto hδ).norm.eventually_lt_const (norm_zero.trans_lt hε))).mono
    fun s hs t => hs (s, t) rfl

omit [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y] in
open Classical in
/-- The number of values of the functions in a fibre. -/
private theorem eventually_ncard_eq
    (hd : Pairwise fun i j => Disjoint ((T i).image (T i).radius) ((T j).image (T j).radius))
    {Z : Set (ℝ × Y)} {ς : ℝ} {n : ℕ} {i : Fin n → ι} {q : Fin n → ℕ} {ζ : Fin n → ℝ × ℝ → ℂ}
    (hq : ∀ j, 0 < q j) (hζ : ∀ j, ∃ δ > 0, Ends.HasDecay δ (ζ j))
    (hp : ∀ j s t, ζ j (s, t + q j * (T (i j)).period) = ζ j (s, t))
    (hi : ∀ᶠ s in atTop, ∀ j j' t, ∀ n : ℤ, i j = i j' →
      ζ j (s, t) = ζ j' (s, t + n * (T (i j)).period) → j = j' ∧ (q j : ℤ) ∣ n)
    (hZ : ∀ᶠ s : ℝ in atTop, ∀ y, (ς * s, y) ∈ Z ↔ ∃ j t, y = T (i j) (t, ζ j (s, t))) (i' : ι) :
    ∀ᶠ s : ℝ in atTop, ∀ t, {z | ‖z‖ < (T i').radius / 2 ∧ (ς * s, T i' (t, z)) ∈ Z}.ncard =
      ∑ j with i j = i', q j := by
  filter_upwards [eventually_all.2 fun j => eventually_norm_lt (hζ j)
    (half_pos (T (i j)).radius_pos), hi, hZ] with s h0 hi hZ t
  let F (x : (j : {j // i j = i'}) × Fin (q j)) : ℂ := ζ x.1 (s, t + x.2 * (T i').period)
  have hF : Injective F := by
    rintro ⟨⟨j, rfl⟩, k⟩ ⟨⟨j', hj'⟩, k'⟩ h
    obtain ⟨rfl, h1⟩ := hi j j' (t + k * (T (i j)).period) ((k' : ℤ) - k) hj'.symm (by
      refine h.trans (congrArg (fun t => ζ j' (s, t)) ?_)
      push_cast
      ring)
    have h2 := Int.emod_eq_emod_iff_emod_sub_eq_zero.2 (Int.emod_eq_zero_of_dvd h1)
    rw [Int.emod_eq_of_lt (by positivity) (by exact_mod_cast k'.2),
      Int.emod_eq_of_lt (by positivity) (by exact_mod_cast k.2)] at h2
    obtain rfl : k' = k := Fin.ext (by exact_mod_cast h2)
    rfl
  have hr : {z | ‖z‖ < (T i').radius / 2 ∧ (ς * s, T i' (t, z)) ∈ Z} = range F := by
    ext z
    constructor
    · rintro ⟨hz, h1⟩
      obtain ⟨j, t', h2⟩ := (hZ _).1 h1
      have hz' : ‖((t, z) : ℝ × ℂ).2‖ < (T i').radius := hz.trans (half_lt_self (T i').radius_pos)
      have h3 : ‖((t', ζ j (s, t')) : ℝ × ℂ).2‖ < (T (i j)).radius :=
        (h0 j t').trans (half_lt_self (T (i j)).radius_pos)
      obtain rfl : i j = i' := by_contra fun h => disjoint_left.1 (hd h) ⟨_, h3, rfl⟩ ⟨_, hz', h2⟩
      obtain ⟨h4, k, h5 : t' = t + k * (T (i j)).period⟩ := ((T (i j)).eq_iff _ _ hz' h3).1 h2
      have hqj : (0 : ℤ) < q j := Nat.cast_pos.2 (hq j)
      obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (Int.emod_nonneg k hqj.ne')
      refine ⟨⟨⟨j, rfl⟩, m, by exact_mod_cast hm ▸ Int.emod_lt_of_pos k hqj⟩, ?_⟩
      have h6 : Periodic (fun t => ζ j (s, t)) (q j * (T (i j)).period) := hp j s
      have h7 : (k : ℝ) = m + (k / q j : ℤ) * q j := by
        exact_mod_cast (hm ▸ (Int.emod_add_ediv_mul k (q j)).symm)
      refine (h6.int_mul (k / q j) _).symm.trans ((congrArg (fun t => ζ j (s, t)) ?_).trans h4.symm)
      rw [h5, h7]
      ring
    · rintro ⟨⟨⟨j, rfl⟩, k⟩, rfl⟩
      have h1 := h0 j (t + k * (T (i j)).period)
      refine ⟨h1, (hZ _).2 ⟨j, t + k * (T (i j)).period, ?_⟩⟩
      have h2 := h1.trans (half_lt_self (T (i j)).radius_pos)
      exact ((T (i j)).eq_iff _ _ h2 h2).2 ⟨rfl, k, by simp⟩
  rw [hr, ← image_univ, ncard_image_of_injective _ hF, ncard_univ, Nat.card_eq_fintype_card,
    Fintype.card_sigma]
  simpa using (Finset.sum_subtype {j | i j = i'} (by simp) q).symm

open Classical in
/-- **The ends of a curve** in flat tubes are the graphs of functions that decay exponentially. -/
theorem exists_ends_eq_graph (hα : IsReebFrame o he α v) (hL : IsFlatBelow v L T)
    (hw : w.IsTamedCurve α (leftMul he v)) (hp : w.HasEnds α (p 1) (p (-1)))
    (hpT : ∀ ς, ∀ C ∈ (p ς).support, ∃ i, (T i).orbit = C) (ς : ℤˣ) :
    ∃ (n : ℕ) (i : Fin n → ι) (q : Fin n → ℕ) (ζ : Fin n → ℝ × ℝ → ℂ),
      (∀ j, 0 < q j) ∧ (∀ i', ∑ j with i j = i', q j = p ς (T i').orbit) ∧
      (∀ j, ∃ δ > 0, Ends.HasDecay δ (ζ j)) ∧
      (∀ j s t, ζ j (s, t + q j * (T (i j)).period) = ζ j (s, t)) ∧
      (∀ᶠ s in atTop, ∀ j j' t, ∀ n : ℤ, i j = i j' →
        ζ j (s, t) = ζ j' (s, t + n * (T (i j)).period) → j = j' ∧ (q j : ℤ) ∣ n) ∧
      (∀ᶠ s : ℝ in atTop, ∀ y, ((ς : ℤ) * s, y) ∈ w.image ↔
        ∃ j t, y = T (i j) (t, ζ j (s, t))) ∧
      ∀ i', ∀ᶠ s : ℝ in atTop, ∀ t, {z | ‖z‖ < (T i').radius / 2 ∧
        ((ς : ℤ) * s, T i' (t, z)) ∈ w.image}.ncard = p ς (T i').orbit := by
  choose i₀ hi₀ using hpT ς
  let I (C : (p ς).support) : ι := i₀ C C.2
  choose r l q ζ hr hζ hq hF using fun C => exists_graphs hα hL hw hp hpT ς (I C)
  have hT {i j : ι} {a b : ℝ × ℂ} (ha : ‖a.2‖ < (T i).radius) (hb : ‖b.2‖ < (T j).radius)
      (h : T i a = T j b) : i = j :=
    by_contra fun hij => disjoint_left.1 (hL.disjoint hij) ⟨a, ha, rfl⟩ (h ▸ ⟨b, hb, rfl⟩)
  have hI (C : (p ς).support) (i' : ι) : I C = i' ↔ (C : Set Y) = (T i').orbit := by
    refine ⟨fun h => h ▸ (hi₀ C C.2).symm, fun h => ?_⟩
    obtain ⟨b, hb, h1⟩ : T (I C) (0, 0) ∈ (T i').orbit := by
      rw [← h, ← hi₀ C C.2]
      exact ⟨_, rfl, rfl⟩
    exact hT (by simpa using (T (I C)).radius_pos)
      (by simpa [show b.2 = 0 from hb] using (T i').radius_pos) h1.symm
  let e := Fintype.equivFin ((C : (p ς).support) × Fin (l C))
  have hsum (i' : ι) : ∑ j with I (e.symm j).1 = i', q (e.symm j).1 (e.symm j).2 =
      p ς (T i').orbit := by
    rw [Finset.sum_filter, e.symm.sum_comp fun x => if I x.1 = i' then q x.1 x.2 else 0,
      Fintype.sum_sigma]
    have h1 (C : (p ς).support) : ∑ c, (if I C = i' then q C c else 0) =
        if (C : Set Y) = (T i').orbit then p ς C else 0 := by
      by_cases h : I C = i'
      · rw [if_pos ((hI C i').1 h)]
        simp only [if_pos h]
        rw [hq, hi₀]
      · simp [h, mt (hI C i').2 h]
    simp only [h1]
    rw [Finset.sum_coe_sort (p ς).support fun C => if C = (T i').orbit then p ς C else 0,
      Finset.sum_ite_eq']
    exact ite_eq_left_iff.2 fun h => (Finsupp.notMem_support_iff.1 h).symm
  have hper (j) (s t : ℝ) : ζ (e.symm j).1 (e.symm j).2
      (s, t + q (e.symm j).1 (e.symm j).2 * (T (I (e.symm j).1)).period) =
        ζ (e.symm j).1 (e.symm j).2 (s, t) := (hζ _ _).2.2 s t
  have hinj : ∀ᶠ s in atTop, ∀ j j' t, ∀ n : ℤ, I (e.symm j).1 = I (e.symm j').1 →
      ζ (e.symm j).1 (e.symm j).2 (s, t) =
        ζ (e.symm j').1 (e.symm j').2 (s, t + n * (T (I (e.symm j).1)).period) →
          j = j' ∧ (q (e.symm j).1 (e.symm j).2 : ℤ) ∣ n := by
    filter_upwards [eventually_all.2 hF] with s hs j j' t n h h1
    refine (show ∀ x x' : (C : (p ς).support) × Fin (l C), I x.1 = I x'.1 →
      ζ x.1 x.2 (s, t) = ζ x'.1 x'.2 (s, t + n * (T (I x.1)).period) →
        x = x' ∧ (q x.1 x.2 : ℤ) ∣ n from ?_) _ _ h h1 |>.imp_left fun h => e.symm.injective h
    rintro ⟨C, c⟩ ⟨C', c'⟩ h h1
    obtain rfl : C = C' := Subtype.ext (((hI C _).1 h).trans (hi₀ C' C'.2))
    obtain ⟨rfl, h2⟩ := (hs C t).1 c c' n h1
    exact ⟨rfl, h2⟩
  have himage : ∀ᶠ s : ℝ in atTop, ∀ y, ((ς : ℤ) * s, y) ∈ w.image ↔
      ∃ j t, y = T (I (e.symm j).1) (t, ζ (e.symm j).1 (e.symm j).2 (s, t)) := by
    have := hw.1
    obtain ⟨τ, D, k, hD, h1, h2⟩ := id hp
    have h3 : p ς = ∑ z ∈ w.punctures with τ z = ς, Finsupp.single (D z) (k z) := by
      rcases Int.units_eq_one_or ς with rfl | rfl <;> assumption
    obtain ⟨H, hH⟩ := Parametrisation.exists_forall_mem_of_mem_nhdsSet hα.isContactForm
      hw.2.2.2.2.1.continuousOn hD (σ := ς) (N := ⋃ C, (T (I C)).image (r C)) fun z hz hzς => by
        have h4 : D z ∈ (p ς).support := by
          have h4 := Finset.single_le_sum (f := fun z' => Finsupp.single (D z') (k z') (D z))
            (fun _ _ => Nat.zero_le _) (Finset.mem_filter (p := fun z => τ z = ς).2 ⟨hz, hzς⟩)
          rw [Finsupp.single_eq_same] at h4
          rw [Finsupp.mem_support_iff, h3, Finsupp.finsetSum_apply]
          exact ((hD z hz).1.trans_le h4).ne'
        refine (isOpen_iUnion fun C => (T (I C)).isOpen_image he (hr C).2.le).mem_nhdsSet.2
          fun y hy => mem_iUnion.2 ⟨⟨D z, h4⟩, ?_⟩
        rw [← hi₀ _ h4] at hy
        obtain ⟨b, hb, rfl⟩ := hy
        exact ⟨b, by simpa [show b.2 = 0 from hb] using (hr ⟨D z, h4⟩).1, rfl⟩
    filter_upwards [eventually_all.2 hF, eventually_gt_atTop H,
      eventually_all.2 fun j => eventually_norm_lt (hζ (e.symm j).1 (e.symm j).2).2.1
        (hr (e.symm j).1).1] with s hs hsH hsr y
    constructor
    · rintro ⟨z, hz, hzy⟩
      have hς : ((ς : ℤ) : ℝ) * (ς : ℤ) = 1 := by exact_mod_cast Int.units_coe_mul_self ς
      have h4 := hH z hz (by rwa [hzy, ← mul_assoc, hς, one_mul])
      rw [hzy] at h4
      obtain ⟨C, a, ha, rfl⟩ := mem_iUnion.1 h4
      obtain ⟨c, k, h5⟩ := ((hs C a.1).2 a.2 ha).1 ⟨z, hz, hzy⟩
      refine (e.symm.surjective.exists (p := fun x => ∃ t, T (I C) a =
        T (I x.1) (t, ζ x.1 x.2 (s, t)))).1 ⟨⟨C, c⟩, a.1 + k * (T (I C)).period, ?_⟩
      have h6 := lt_trans ha (hr C).2
      exact ((T (I C)).eq_iff _ _ h6 (h5 ▸ h6)).2 ⟨h5, k, rfl⟩
    · rintro ⟨j, t, rfl⟩
      exact ((hs _ t).2 _ (hsr j t)).2 ⟨(e.symm j).2, 0, by simp⟩
  refine ⟨_, fun j => I (e.symm j).1, fun j => q (e.symm j).1 (e.symm j).2,
    fun j => ζ (e.symm j).1 (e.symm j).2, fun j => (hζ _ _).1, hsum, fun j => (hζ _ _).2.1, hper,
    hinj, himage, fun i' => ?_⟩
  rw [← hsum i']
  exact eventually_ncard_eq hL.disjoint (fun j => (hζ _ _).1) (fun j => (hζ _ _).2.1) hper hinj
    himage i'

end SeibergWitten.VortexSurface
