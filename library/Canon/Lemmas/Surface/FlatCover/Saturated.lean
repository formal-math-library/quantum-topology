/-
Sets of leaves of a flat structure without saddle connections and invariant leaves.
-/
import Canon.Lemmas.Surface.FlatCover.Development
import Canon.Lemmas.Surface.FlatCover.RegularPart

/-!
# Saturated invariant sets

Let a flat structure on a connected space have no horizontal saddle connection and no invariant
horizontal leaf. A set of regular points which is invariant under the deck transformations,
contains with a point all horizontal segments through it and is closed among the regular points is
empty or consists of all regular points: at a boundary point the development of a disc would be
either a free strip, whose translates meet only along an invariant leaf, or would end in
infinitely many quarters, two of which are translates of each other.

* `Surface.FlatCover.mem_of_saturated`.
-/

open Complex Filter Topology Set Metric

namespace Surface.FlatCover

variable {X : Type*} [TopologicalSpace X] {G : Type*} [Group G] [MulAction G X]
  {D : FlatCover G X} {M : Set X}

/-- A saturated set contains with a point its horizontal chord in a convex natural map. -/
theorem mem_of_natural (hsat : ∀ g s, D.IsHSeg g s → OrdConnected s →
    ∀ t ∈ s, ∀ t' ∈ s, g t ∈ M → g t' ∈ M) {f : ℂ → X} {U : Set ℂ}
    (hf : IsNatural D.charts f U) (hU : Convex ℝ U) {w v : ℂ} (hw : w ∈ U) (hv : v ∈ U)
    (him : w.im = v.im) (h : f w ∈ M) : f v ∈ M := by
  set s : Set ℝ := {u | (u : ℂ) + w.im * I ∈ U}
  have hs : Convex ℝ s := fun x hx y hy a b ha hb hab => by
    have := hU hx hy ha hb hab
    show ((a • x + b • y : ℝ) : ℂ) + w.im * I ∈ U
    convert this using 1
    simp only [smul_eq_mul, Complex.real_smul]
    push_cast
    linear_combination (-(w.im : ℂ) * I) * (by exact_mod_cast hab : (a : ℂ) + b = 1)
  have hg : D.IsHSeg (fun u => f (u + w.im * I)) s := by
    simpa using isHSeg_comp hf 1 ((w.im : ℂ) * I) (s := s) fun u hu => by
      have : (u : ℂ) + w.im * I ∈ U := hu
      simpa using this
  have hwv : (v.re : ℂ) + w.im * I = v := by rw [him, re_add_im]
  have := hsat _ s hg hs.ordConnected w.re (by simpa [s, re_add_im] using hw) v.re
    (by simpa [s, hwv] using hv) (by simpa [re_add_im] using h)
  simpa [hwv] using this

/-- A set of regular points which is open and relatively closed among them, but not all of
them, disconnects the space. -/
theorem exists_notMem_nhds [PreconnectedSpace X]
    (hcl : ∀ x, (∀ q, D.point q ≠ some x) → x ∈ closure M → x ∈ M) (hne : M.Nonempty) {x : X}
    (hx : ∀ q, D.point q ≠ some x) (hxM : x ∉ M) : ∃ y ∈ M, M ∉ 𝓝 y := by
  by_contra! hopen
  exact hxM (mem_of_isClosed_in_regular isPreconnected_univ isOpen_univ
    (isOpen_iff_mem_nhds.2 hopen) (by simpa using hne) (fun y _ => hcl y) trivial hx)

/-- At a boundary point of a saturated set there is a natural disc, one side of whose middle
line lies outside the set. -/
theorem exists_side (hreg : ∀ x ∈ M, ∀ q, D.point q ≠ some x)
    (hcl : ∀ x, (∀ q, D.point q ≠ some x) → x ∈ closure M → x ∈ M)
    (hsat : ∀ g s, D.IsHSeg g s → OrdConnected s → ∀ t ∈ s, ∀ t' ∈ s, g t ∈ M → g t' ∈ M)
    {x : X} (hxM : x ∈ M) (hx : M ∉ 𝓝 x) :
    ∃ (F : ℂ → X) (δ ε : ℝ), 0 < δ ∧ |ε| = 1 ∧ IsNatural D.charts F (ball 0 (2 * δ)) ∧ F 0 ∈ M ∧
      ∀ η ∈ Ioo 0 (2 * δ), F ((ε * η : ℝ) * I) ∉ M := by
  obtain ⟨e, he, hxe⟩ := D.exists_chart x (hreg x hxM)
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.1 (e.open_target.mem_nhds (e.map_source hxe))
  set f : ℂ → X := fun v => e.symm (v + e x)
  have hf : IsNatural D.charts f (ball 0 r) := by
    simpa using (D.isNatural_symm he).comp_affine 1 (e x) (U := ball 0 r) fun v hv => hsub (by
      simpa [mem_ball, dist_eq_norm] using hv)
  have hf0 : f 0 = x := by simp [f, e.left_inv hxe]
  -- a nearby point outside
  obtain ⟨v, hv, hvM⟩ : ∃ v ∈ ball (0 : ℂ) (r / 4), f v ∉ M := by
    by_contra! h
    refine hx (mem_of_superset ?_ (image_subset_iff.2 h))
    rw [← hf0, ← D.map_nhds_eq hf isOpen_ball (mem_ball_self hr)]
    exact image_mem_map (ball_mem_nhds 0 (by linarith))
  have hvr : v ∈ ball (0 : ℂ) r := ball_subset_ball (by linarith) hv
  rw [mem_ball_zero_iff] at hv
  have him : ((v.im : ℂ) * I) ∈ ball (0 : ℂ) r := by
    rw [mem_ball_zero_iff, norm_mul, norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    linarith [abs_im_le_norm v]
  have hv0 : v.im ≠ 0 := fun h => hvM (mem_of_natural hsat hf (convex_ball _ _)
    (mem_ball_self hr) hvr (by simp [h]) (hf0.symm ▸ hxM))
  set ε : ℝ := v.im / |v.im|
  have hε : |ε| = 1 := by
    rw [abs_div, abs_abs, div_self (abs_ne_zero.2 hv0)]
  set y₁ := |v.im|
  have hy₁ : 0 < y₁ := abs_pos.2 hv0
  have hy₁r : y₁ < r / 4 := (abs_im_le_norm v).trans_lt hv
  have hεy : ε * y₁ = v.im := div_mul_cancel₀ _ (abs_ne_zero.2 hv0)
  have hmem : ∀ y : ℝ, |y| < r → ((ε * y : ℝ) : ℂ) * I ∈ ball (0 : ℂ) r := fun y hy => by
    rwa [mem_ball_zero_iff, norm_mul, norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_mul, hε, one_mul]
  have hout : f ((ε * y₁ : ℝ) * I) ∉ M := fun h =>
    hvM (mem_of_natural hsat hf (convex_ball _ _) (hmem y₁ (by rw [abs_of_pos hy₁]; linarith))
      hvr (by simp [hεy]) h)
  -- the last height inside
  set T := Icc 0 y₁ ∩ (fun y : ℝ => f ((ε * y : ℝ) * I)) ⁻¹' closure M
  have hc : ContinuousOn (fun y : ℝ => f ((ε * y : ℝ) * I)) (Icc 0 y₁) :=
    hf.continuousOn.comp (by fun_prop) fun y hy => hmem y (by
      rw [abs_of_nonneg hy.1]; linarith [hy.2])
  have hTM : ∀ y ∈ T, f ((ε * y : ℝ) * I) ∈ M := fun y hy =>
    hcl _ (point_ne_of_isNatural hf (hmem y (by rw [abs_of_nonneg hy.1.1]; linarith [hy.1.2])))
      hy.2
  obtain ⟨y₀, hy₀, hmax⟩ := (isCompact_Icc.of_isClosed_subset
    (hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_closure)
    inter_subset_left).exists_isMaxOn (f := id)
      ⟨0, ⟨le_rfl, hy₁.le⟩, subset_closure (by simpa [hf0] using hxM)⟩ continuousOn_id
  have hlt : y₀ < y₁ := hy₀.1.2.lt_of_ne fun h => hout (h ▸ hTM y₀ hy₀)
  set δ := (y₁ - y₀) / 2
  have hδ : 0 < δ := half_pos (sub_pos.2 hlt)
  refine ⟨fun z => f (z + ((ε * y₀ : ℝ) : ℂ) * I), δ, ε, hδ, hε, ?_, by simpa using hTM y₀ hy₀,
    fun η hη h => ?_⟩
  · simpa using hf.comp_affine 1 (((ε * y₀ : ℝ) : ℂ) * I) (U := ball 0 (2 * δ)) fun z hz => by
      simp only [Units.val_one, Int.cast_one, one_mul]
      rw [mem_ball_zero_iff] at hz ⊢
      refine (norm_add_le _ _).trans_lt ?_
      rw [norm_mul, norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul, hε, one_mul,
        abs_of_nonneg hy₀.1.1]
      simp only [δ] at hz
      linarith [hy₀.1.2]
  · have hη' : η + y₀ ∈ Icc 0 y₁ :=
      ⟨by linarith [hη.1, hy₀.1.1], by simp only [δ] at hη; linarith [hη.2]⟩
    have hmem' : η + y₀ ∈ T := ⟨hη', subset_closure (by
      convert h using 2
      push_cast
      ring_nf)⟩
    have := isMaxOn_iff.1 hmax _ hmem'
    simp only [id] at this
    linarith [hη.1]

/-- A ray which a deck transformation shifts along itself spans an invariant leaf. -/
theorem false_of_shift [ContinuousConstSMul G X] (hNIL : D.NoInvariantLeaf) {ℓ : ℝ → X}
    (hℓ : D.IsHSeg ℓ (Ici 0)) {γ : G} {c : ℝ} (hc : 0 < c)
    (h : ∀ t, 0 ≤ t → γ • ℓ t = ℓ (t + c)) : False := by
  set K : ℝ → ℕ := fun t => ⌈-t / c⌉₊
  have hK : ∀ t (n : ℕ), K t ≤ n → 0 ≤ t + n * c := fun t n hn => by
    have h1 : -t / c ≤ n := (Nat.le_ceil _).trans (Nat.cast_le.2 hn)
    rw [div_le_iff₀ hc] at h1
    linarith
  set g : ℝ → X := fun t => γ⁻¹ ^ K t • ℓ (t + K t * c)
  have hg : ∀ t (n : ℕ), K t ≤ n → g t = γ⁻¹ ^ n • ℓ (t + n * c) := fun t n hn => by
    induction n, hn using Nat.le_induction with
    | base => rfl
    | succ n hn ih =>
      rw [ih, pow_succ, mul_smul, show t + ((n + 1 : ℕ) : ℝ) * c = t + n * c + c by push_cast; ring,
        ← h _ (hK t n hn), inv_smul_smul]
  have hseg : D.IsHSeg g univ := IsHSeg.of_nhdsWithin fun t _ => by
    refine ⟨Ioo (t - 1) (t + 1), ⟨by linarith, by linarith⟩,
      mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds (by linarith) (by linarith)), ?_⟩
    have hmono : ∀ u ∈ Ioo (t - 1) (t + 1), K u ≤ K (t - 1) := fun u hu =>
      Nat.ceil_mono ((div_le_div_iff_of_pos_right hc).2 (by linarith [hu.1]))
    exact ((hℓ.comp_add_const (K (t - 1) * c) (s' := Ioo (t - 1) (t + 1))
      fun u hu => hK u _ (hmono u hu)).smul (γ⁻¹ ^ K (t - 1))).congr
        fun u hu => (hg u _ (hmono u hu)).symm
  obtain ⟨hinj, hrange⟩ := hNIL g hseg
  have key : ∀ t, g (t + c) = γ • g t := fun t => by
    set n := max (K t) (K (t + c))
    rw [hg t n (le_max_left _ _), hg (t + c) n (le_max_right _ _), smul_smul,
      ((Commute.refl γ).inv_right.pow_right n).eq, mul_smul, h _ (hK t n (le_max_left _ _))]
    congr 2
    ring
  by_cases hγ : γ = 1
  · have := hinj (a₁ := 0 + c) (a₂ := 0) (by rw [key, hγ, one_smul])
    linarith
  · refine hrange γ hγ (Subset.antisymm ?_ ?_)
    · rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩
      exact ⟨t + c, key t⟩
    · rintro _ ⟨t, rfl⟩
      exact ⟨g (t - c), ⟨t - c, rfl⟩, by
        show γ • g (t - c) = g t
        rw [← key, sub_add_cancel]⟩

/-- A free infinite strip over a ray of the set leads to an invariant leaf. -/
theorem false_of_strip [T2Space X] [ContinuousConstSMul G X] (hNIL : D.NoInvariantLeaf)
    (hinv : ∀ γ : G, ∀ x ∈ M, γ • x ∈ M) {Φ : ℂ → X} {ε h : ℝ} (hε : |ε| = 1) (hh : 0 < h)
    (hh' : h ≤ 1) (hΦ : IsNatural D.charts Φ {z | 0 ≤ z.re ∧ ε * z.im ∈ Icc 0 (4 * h)})
    (hbot : ∀ t : ℝ, 0 ≤ t → Φ t ∈ M)
    (hfree : ∀ z : ℂ, 0 ≤ z.re → ε * z.im ∈ Ioc 0 (4 * h) → Φ z ∉ M) : False := by
  set band := {z : ℂ | 0 ≤ z.re ∧ ε * z.im ∈ Icc 0 (4 * h)}
  have hεε : ε * ε = 1 := by rw [← abs_mul_abs_self, hε, one_mul]
  have hband : Convex ℝ band :=
    ((convex_Ici (0 : ℝ)).linear_preimage reLm).inter
      ((convex_Icc (0 : ℝ) (4 * h)).linear_preimage (ε • imLm))
  -- the centres, a unit apart at the same height
  set c : ℕ → ℂ := fun n => ((n + 1 : ℕ) : ℝ) + ((ε * h : ℝ) : ℂ) * I
  have hcre : ∀ n, (c n).re = n + 1 := fun n => by simp [c]
  have hcim : ∀ n, (c n).im = ε * h := fun n => by simp [c]
  have hball : ∀ n, ball (c n) h ⊆ band := fun n v hv => by
    rw [mem_ball, dist_eq_norm] at hv
    have h1 := abs_lt.1 ((abs_re_le_norm _).trans_lt hv)
    have h2 : |ε * v.im - h| < h := by
      rw [show ε * v.im - h = ε * (v.im - ε * h) by linear_combination h * hεε, abs_mul, hε,
        one_mul]
      simpa [hcim] using (abs_im_le_norm (v - c n)).trans_lt hv
    rw [sub_re, hcre] at h1
    rw [abs_lt] at h2
    exact ⟨by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)], by linarith, by linarith⟩
  have hout : ∀ n, D.OutsideStars (min h D.radius) (Φ (c n)) := fun n =>
    outsideStars_of_isNatural (hΦ.mono (hball n)) hh (min_le_left _ _) (min_le_right _ _)
  obtain ⟨T, e, r, hT, hcov⟩ := exists_finite_cover (D := D) (lt_min hh D.radius_pos)
    (min_le_right _ _) (show (0 : ℝ) < h / 20 by linarith)
  choose p hp γ hγs hγb using fun n => hcov _ (hout n)
  obtain ⟨n₁, n₂, hne, heq⟩ :=
    Finite.exists_ne_map_eq_of_infinite fun n => (⟨p n, hp n⟩ : T)
  simp only [Subtype.mk.injEq] at heq
  obtain ⟨n, m, hnm, hpe⟩ : ∃ n m, n < m ∧ p n = p m := by
    rcases hne.lt_or_gt with h | h
    exacts [⟨n₁, n₂, h, heq⟩, ⟨n₂, n₁, h, heq.symm⟩]
  obtain ⟨he, -, hr, hrh, hsub⟩ := hT _ (hp m)
  set bn := e (p m) (γ n • Φ (c n))
  set bm := e (p m) (γ m • Φ (c m))
  have hsn : γ n • Φ (c n) ∈ (e (p m)).source := hpe ▸ hγs n
  have hdist : ‖bn - bm‖ < 2 * r (p m) := by
    have h1 : bn ∈ ball (e (p m) (p m)) (r (p m)) := by
      simp only [bn, ← hpe]
      exact hγb n
    have h2 : bm ∈ ball (e (p m) (p m)) (r (p m)) := hγb m
    rw [mem_ball] at h1 h2
    rw [← dist_eq_norm]
    linarith [dist_triangle_right bn bm (e (p m) (p m))]
  -- the point of the strip at the place of the other centre
  obtain ⟨σ, hσ⟩ := exists_eqOn_comp_affine (D.isNatural_symm he)
    ((D.natural_smul (hΦ.mono (hball m)) (γ m))) ((e (p m)).map_source (hγs m))
    (mem_ball_self hh) ((e (p m)).left_inv (hγs m))
  set v := c m + ((σ : ℤ) : ℂ) * (bn - bm)
  have hσn : ∀ z : ℂ, ‖((σ : ℤ) : ℂ) * z‖ = ‖z‖ := fun z => by
    rcases Int.units_eq_one_or σ with rfl | rfl <;> simp
  have hvm : v ∈ ball (c m) (2 * r (p m)) := by
    rwa [mem_ball, dist_eq_norm, add_sub_cancel_left, hσn]
  have hvh : v ∈ ball (c m) h := ball_subset_ball (by linarith) hvm
  have hval : γ m • Φ v = γ n • Φ (c n) := by
    have := hσ (ball (c m) (2 * r (p m))) (ball_subset_ball (by linarith))
      (convex_ball _ _).isPreconnected (mem_ball_self (by linarith)) (fun z hz => hsub (by
        rw [mem_ball, dist_eq_norm] at hz
        have h2 : bm ∈ ball (e (p m) (p m)) (r (p m)) := hγb m
        rw [mem_ball, dist_eq_norm] at h2 ⊢
        rw [add_sub_assoc]
        refine (norm_add_le _ _).trans_lt ?_
        rw [hσn]
        linarith)) hvm
    simp only [v, add_sub_cancel_left, ← mul_assoc, sign_mul_self, one_mul] at this
    rw [this, sub_add_cancel]
    exact (e (p m)).left_inv hsn
  set δ := (γ m)⁻¹ * γ n
  have hδ : Φ v = δ • Φ (c n) := by rw [mul_smul, ← hval, inv_smul_smul]
  obtain ⟨τ, hτ⟩ := exists_eqOn_comp_affine hΦ (D.natural_smul hΦ δ) (hball m hvh)
    (hball n (mem_ball_self hh)) hδ
  set A : ℂ → ℂ := fun z => ((τ : ℤ) : ℂ) * (z - c n) + v
  have hS : Convex ℝ (band ∩ A ⁻¹' band) := by
    refine hband.inter fun x hx y hy a b ha hb hab => ?_
    show A (a • x + b • y) ∈ band
    convert hband hx hy ha hb hab using 1
    simp only [A, Complex.real_smul]
    linear_combination (((τ : ℤ) : ℂ) * c n - v) * (by exact_mod_cast hab : (a : ℂ) + b = 1)
  have hrel : ∀ z ∈ band, A z ∈ band → δ • Φ z = Φ (A z) := fun z hz hz' =>
    hτ _ inter_subset_left hS.isPreconnected
      ⟨hball n (mem_ball_self hh), by simpa [A] using hball m hvh⟩
      (fun w hw => hw.2) ⟨hz, hz'⟩
  -- the position of the other centre
  set d := ε * v.im - h
  have hvre : (n : ℝ) + 1 < v.re ∧ |d| < h := by
    rw [mem_ball, dist_eq_norm] at hvm
    have h1 := abs_lt.1 ((abs_re_le_norm _).trans_lt hvm)
    have h2 := (abs_im_le_norm _).trans_lt hvm
    rw [sub_re, hcre] at h1
    rw [sub_im, hcim] at h2
    refine ⟨?_, ?_⟩
    · have : (n : ℝ) + 1 ≤ m := by exact_mod_cast hnm
      linarith
    · rw [show d = ε * (v.im - ε * h) by simp only [d]; linear_combination h * hεε, abs_mul, hε,
        one_mul]
      linarith
  obtain ⟨hd1, hd2⟩ := abs_lt.1 hvre.2
  have hn1 : (0 : ℝ) ≤ (n + 1 : ℕ) := Nat.cast_nonneg _
  have hbase : (((n + 1 : ℕ) : ℝ) : ℂ) ∈ band := ⟨by simpa using hn1, by simp [hh.le]⟩
  have hvd : ε * v.im = h + d := by simp only [d]; ring
  rcases Int.units_eq_one_or τ with rfl | rfl
  · have hA : ∀ z, A z = z - c n + v := fun z => by simp [A]
    rcases lt_trichotomy d 0 with hd | hd | hd
    · set z : ℂ := ((n + 1 : ℕ) : ℝ) + ((ε * -d : ℝ) : ℂ) * I
      have hzim : ε * z.im = -d := by simp [z, ← mul_assoc, hεε]
      have hAz : A z = (v.re : ℂ) := by
        rw [hA]
        apply Complex.ext
        · simp [z, hcre]
        · simp [z, hcim]
          linear_combination (ε : ℝ) * hvd - v.im * hεε
      have hzb : z ∈ band := ⟨by simpa [z] using hn1, by rw [hzim]; exact ⟨by linarith, by linarith⟩⟩
      have hv0 : (0 : ℝ) ≤ v.re := by linarith [hvre.1, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
      have := hrel z hzb (by rw [hAz]; exact ⟨by simpa using hv0, by simp [hh.le]⟩)
      rw [hAz] at this
      refine hfree z hzb.1 ⟨by linarith, hzb.2.2⟩ ?_
      have h2 := hinv δ⁻¹ _ (this.symm ▸ hbot v.re hv0 : δ • Φ z ∈ M)
      rwa [inv_smul_smul] at h2
    · -- a shift along the bottom
      have hℓ : D.IsHSeg (fun t : ℝ => Φ t) (Ici 0) := by
        simpa using isHSeg_comp hΦ 1 0 (s := Ici 0) fun t (ht : 0 ≤ t) =>
          show _ ∈ band from ⟨by simpa using ht, by simp [hh.le]⟩
      refine false_of_shift hNIL hℓ (γ := δ) (c := v.re - (n + 1))
        (by linarith [hvre.1]) fun t ht => ?_
      have hAt : A t = ((t + (v.re - (n + 1)) : ℝ) : ℂ) := by
        rw [hA]
        apply Complex.ext
        · simp [hcre]
          ring
        · simp [hcim]
          linear_combination (ε : ℝ) * hvd - v.im * hεε + ε * hd
      have := hrel t ⟨by simpa using ht, by simp [hh.le]⟩ (by
        rw [hAt]
        exact ⟨by simp; linarith [hvre.1], by simp [hh.le]⟩)
      rw [hAt] at this
      exact this
    · have hAz : ε * (A (((n + 1 : ℕ) : ℝ) : ℂ)).im = d ∧
          (A (((n + 1 : ℕ) : ℝ) : ℂ)).re = v.re := by
        rw [hA]
        simp [hcre, hcim]
        linear_combination hvd - h * hεε
      have hv0 : (0 : ℝ) ≤ v.re := by linarith [hvre.1, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
      have hAb : A (((n + 1 : ℕ) : ℝ) : ℂ) ∈ band :=
        ⟨hAz.2 ▸ hv0, by rw [hAz.1]; exact ⟨hd.le, by linarith⟩⟩
      exact hfree _ hAb.1 ⟨hAz.1.symm ▸ hd, hAb.2.2⟩
        (hrel _ hbase hAb ▸ hinv δ _ (hbot _ hn1))
  · have hA : ∀ z, A z = c n - z + v := fun z => by simp [A]
    have hAz : ε * (A (((n + 1 : ℕ) : ℝ) : ℂ)).im = 2 * h + d ∧
        (A (((n + 1 : ℕ) : ℝ) : ℂ)).re = v.re := by
      rw [hA]
      simp [hcre, hcim]
      linear_combination hvd + h * hεε
    have hv0 : (0 : ℝ) ≤ v.re := by linarith [hvre.1, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have hAb : A (((n + 1 : ℕ) : ℝ) : ℂ) ∈ band :=
      ⟨hAz.2 ▸ hv0, by rw [hAz.1]; exact ⟨by linarith, by linarith⟩⟩
    exact hfree _ hAb.1 ⟨by rw [hAz.1]; linarith, hAb.2.2⟩
      (hrel _ hbase hAb ▸ hinv δ _ (hbot _ hn1))

/-- The first parameter at which one of a compact set of lines leaves a relatively open subset of
the half plane. -/
theorem exists_first_exit {W : Set ℂ} (hW : ∀ w ∈ W, W ∈ 𝓝[{z | 0 ≤ z.re}] w) {Y : Set ℝ}
    (hY : IsCompact Y) {t₁ y₁ : ℝ} (ht : 0 ≤ t₁) (hy : y₁ ∈ Y) (h : (t₁ : ℂ) + y₁ * I ∉ W) :
    ∃ s y : ℝ, 0 ≤ s ∧ y ∈ Y ∧ (s : ℂ) + y * I ∉ W ∧
      ∀ t ∈ Ico 0 s, ∀ y' ∈ Y, (t : ℂ) + y' * I ∈ W := by
  set O := interior (W ∪ {z : ℂ | z.re < 0})
  have hO : ∀ p ∈ Icc 0 t₁ ×ˢ Y, ((p.1 : ℂ) + p.2 * I ∈ O ↔ (p.1 : ℂ) + p.2 * I ∈ W) := by
    intro p hp
    refine ⟨fun h => (interior_subset h).resolve_right fun h' => ?_, fun h => ?_⟩
    · simp at h'
      linarith [hp.1.1]
    · refine mem_interior_iff_mem_nhds.2 ?_
      obtain ⟨o, ho, hwo, hsub⟩ := mem_nhdsWithin.1 (hW _ h)
      refine mem_of_superset (ho.mem_nhds hwo) fun z hz => ?_
      by_cases hz0 : 0 ≤ z.re
      · exact Or.inl (hsub ⟨hz, hz0⟩)
      · exact Or.inr (not_le.1 hz0 : z.re < 0)
  set B := (Icc 0 t₁ ×ˢ Y) ∩ (fun p : ℝ × ℝ => (p.1 : ℂ) + p.2 * I) ⁻¹' Oᶜ
  obtain ⟨⟨s, y⟩, hB, hmin⟩ := ((isCompact_Icc.prod hY).inter_right
    (isOpen_interior.isClosed_compl.preimage (by fun_prop))).exists_isMinOn (f := Prod.fst)
      (s := B) ⟨(t₁, y₁), ⟨⟨ht, le_rfl⟩, hy⟩, fun h' => h ((hO _ ⟨⟨ht, le_rfl⟩, hy⟩).1 h')⟩
      continuous_fst.continuousOn
  refine ⟨s, y, hB.1.1.1, hB.1.2, fun h' => hB.2 ((hO _ hB.1).2 h'), fun t ht' y' hy' => ?_⟩
  by_contra hW'
  have hp : (t, y') ∈ Icc 0 t₁ ×ˢ Y := ⟨⟨ht'.1, ht'.2.le.trans hB.1.1.2⟩, hy'⟩
  exact absurd (isMinOn_iff.1 hmin (t, y') ⟨hp, fun h' => hW' ((hO _ hp).1 h')⟩) ht'.2.not_ge

/-- The development over a ray of the set leads to a contradiction. -/
theorem false_of_ray [T2Space X] [ContinuousConstSMul G X] (hNIL : D.NoInvariantLeaf)
    (hinv : ∀ γ : G, ∀ x ∈ M, γ • x ∈ M)
    (hsat : ∀ g s, D.IsHSeg g s → OrdConnected s → ∀ t ∈ s, ∀ t' ∈ s, g t ∈ M → g t' ∈ M)
    {F Φ : ℂ → X} {W : Set ℂ} {δ ε : ℝ} (hδ : 0 < δ) (hε : |ε| = 1) (hF0 : F 0 ∈ M)
    (hFfree : ∀ η ∈ Ioo 0 (2 * δ), F ((ε * η : ℝ) * I) ∉ M) (hΦ : IsNatural D.charts Φ W)
    (hsec : ∀ w ∈ W, ∀ t ∈ Icc 0 w.re, (t : ℂ) + w.im * I ∈ W)
    (hW : ∀ w ∈ W, W ∈ 𝓝[{z | 0 ≤ z.re}] w)
    (hbase : ∀ w ∈ ball (0 : ℂ) (2 * δ), 0 ≤ w.re → |w.im| < δ → w ∈ W ∧ Φ w = F w)
    (hgerm : ∀ y s : ℝ, |y| < δ → 0 < s → (∀ t ∈ Ico 0 s, (t : ℂ) + y * I ∈ W) →
      (s : ℂ) + y * I ∉ W →
        ∃ q k, ∀ᶠ u in 𝓝[>] (0 : ℝ), Φ (((s - u : ℝ) : ℂ) + y * I) = D.quarter q k u)
    (hray : ∀ t : ℝ, 0 ≤ t → (t : ℂ) ∈ W) : False := by
  have hεε : ε * ε = 1 := by rw [← abs_mul_abs_self, hε, one_mul]
  set P : ℝ → ℝ → ℂ := fun t η => (t : ℂ) + ((ε * η : ℝ) : ℂ) * I
  have hPz : ∀ z : ℂ, P z.re (ε * z.im) = z := fun z => by
    simp only [P, ← mul_assoc, hεε, one_mul, re_add_im]
  have h0 : ∀ η, |η| < δ → P 0 η ∈ W ∧ Φ (P 0 η) = F ((ε * η : ℝ) * I) := fun η hη => by
    have : |ε * η| < δ := by rwa [abs_mul, hε, one_mul]
    have hb := hbase (P 0 η) (by
      rw [mem_ball_zero_iff, norm_add_mul_I]
      rw [show (0 : ℝ) ^ 2 + (ε * η) ^ 2 = (ε * η) ^ 2 by ring, Real.sqrt_sq_eq_abs]
      linarith) (by simp [P]) (by simpa [P] using this)
    exact ⟨hb.1, hb.2.trans (congrArg F (by simp [P]))⟩
  -- membership in the set is constant along the horizontal sections
  have hconst : ∀ t η, 0 ≤ t → P t η ∈ W → ∀ a ∈ Icc 0 t, ∀ b ∈ Icc 0 t,
      Φ (P a η) ∈ M → Φ (P b η) ∈ M := fun t η ht hw => by
    have hseg : D.IsHSeg (fun u => Φ (P u η)) (Icc 0 t) := by
      simpa [P] using isHSeg_comp hΦ 1 (((ε * η : ℝ) : ℂ) * I) (s := Icc 0 t) fun u hu => by
        simpa [P] using hsec _ hw u (by simpa [P] using hu)
    exact hsat _ _ hseg ordConnected_Icc
  have hbot : ∀ t : ℝ, 0 ≤ t → Φ t ∈ M := fun t ht => by
    have := hconst t 0 ht (by simpa [P] using hray t ht) 0 ⟨le_rfl, ht⟩ t ⟨ht, le_rfl⟩ (by
      rw [(h0 0 (by simpa using hδ)).2]
      simpa using hF0)
    simpa [P] using this
  have hfree : ∀ t η, 0 ≤ t → η ∈ Ioo 0 δ → P t η ∈ W → Φ (P t η) ∉ M :=
    fun t η ht hη hw hM => hFfree η ⟨hη.1, by linarith [hη.2]⟩ (by
      rw [← (h0 η (by rw [abs_of_pos hη.1]; exact hη.2)).2]
      exact hconst t η ht hw t ⟨ht, le_rfl⟩ 0 ⟨le_rfl, ht⟩ hM)
  by_cases hA : ∃ d ∈ Ioo 0 δ, ∀ t : ℝ, 0 ≤ t → ∀ η ∈ Icc 0 d, P t η ∈ W
  · obtain ⟨d, hd, hstrip⟩ := hA
    set h := min (d / 4) 1
    have hh : 4 * h ≤ d := by linarith [min_le_left (d / 4) 1]
    refine false_of_strip hNIL hinv hε (lt_min (by linarith [hd.1]) one_pos) (min_le_right _ _)
      (hΦ.mono fun z hz => hPz z ▸ hstrip z.re hz.1 _ ⟨hz.2.1, hz.2.2.trans hh⟩) hbot
      fun z hz hzi hM => ?_
    have hη : ε * z.im ∈ Ioo 0 δ := ⟨hzi.1, by linarith [hzi.2, hd.2]⟩
    exact hfree z.re _ hz hη (hstrip z.re hz _ ⟨hzi.1.le, hzi.2.trans hh⟩) (by rwa [hPz])
  push Not at hA
  obtain ⟨L, hL, hlabel⟩ := exists_finite_quarters (D := D)
  set R : D.Special × ℤ → ℝ → Prop := fun p η => η ∈ Ioo 0 δ ∧ ∃ (s : ℝ) (γ : G), 0 < s ∧
    (∀ t ∈ Ico 0 s, ∀ η' ∈ Icc 0 η, P t η' ∈ W) ∧
    ∀ᶠ u in 𝓝[>] (0 : ℝ), γ • Φ (P (s - u) η) = D.quarter p.1 p.2 u
  have hrec : ∀ d ∈ Ioo 0 δ, ∃ p ∈ L, ∃ η ≤ d, R p η := fun d hd => by
    obtain ⟨t₁, ht₁, η₁, hη₁, hbad⟩ := hA d hd
    obtain ⟨s, y, hs, ⟨η, hη, rfl⟩, hsy, hin⟩ := exists_first_exit hW
      ((isCompact_Icc (a := (0 : ℝ)) (b := d)).image (continuous_const_mul ε)) ht₁
      (mem_image_of_mem _ hη₁) hbad
    have hη0 : 0 < η := hη.1.lt_of_ne fun h => hsy (by
      rw [← h]
      simpa using hray s hs)
    have hηδ : η < δ := hη.2.trans_lt hd.2
    have hs0 : 0 < s := hs.lt_of_ne fun h => hsy (by
      rw [← h]
      exact (h0 η (by rwa [abs_of_pos hη0])).1)
    obtain ⟨q, k, hqk⟩ := hgerm (ε * η) s (by rwa [abs_mul, hε, one_mul, abs_of_pos hη0]) hs0
      (fun t ht => hin t ht _ (mem_image_of_mem _ hη)) hsy
    obtain ⟨γ, p, hp, hγ⟩ := hlabel q k
    refine ⟨p, hp, η, hη.2, ⟨hη0, hηδ⟩, s, γ, hs0,
      fun t ht η' hη' => hin t ht _ (mem_image_of_mem _ ⟨hη'.1, hη'.2.trans hη.2⟩), ?_⟩
    filter_upwards [hqk, Ioo_mem_nhdsGT D.radius_pos] with u hu hu'
    rw [show P (s - u) η = ((s - u : ℝ) : ℂ) + ((ε * η : ℝ) : ℂ) * I from rfl, hu]
    exact hγ _ (ofReal_mem_quarterDisc hu')
  -- two records in translates of one quarter
  obtain ⟨p, -, hp⟩ : ∃ p ∈ L, ∀ c > 0, ∃ η ≤ c, R p η := by
    by_contra! h
    have hev : ∀ p ∈ L, ∀ᶠ c : ℝ in 𝓝[>] 0, ∀ η ≤ c, ¬ R p η := fun p hp => by
      obtain ⟨c, hc, hcR⟩ := h p hp
      filter_upwards [Ioo_mem_nhdsGT hc] with c' hc' η hη
      exact hcR η (hη.trans hc'.2.le)
    obtain ⟨c, hc, hcδ⟩ :=
      (((hL.eventually_all).2 hev).and (Ioo_mem_nhdsGT hδ)).exists
    obtain ⟨p, hp, η, hη, hR⟩ := hrec c hcδ
    exact hc p hp η hη hR
  obtain ⟨ηa, -, hηa, sa, γa, hsa, hrecta, hga⟩ := hp δ hδ
  obtain ⟨ηb, hηba, hηb, sb, γb, hsb, hrectb, hgb⟩ := hp (ηa / 2) (half_pos hηa.1)
  set γ := γa⁻¹ * γb
  have hev : ∀ᶠ u in 𝓝[>] (0 : ℝ),
      u < sa ∧ u < sb ∧ γ • Φ (P (sb - u) ηb) = Φ (P (sa - u) ηa) := by
    filter_upwards [hga, hgb, Ioo_mem_nhdsGT hsa, Ioo_mem_nhdsGT hsb] with u h1 h2 h3 h4
    exact ⟨h3.2, h4.2, by rw [mul_smul, h2, ← h1, inv_smul_smul]⟩
  obtain ⟨u₀, hu₀, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hev
  have hu₀' : (0 : ℝ) < u₀ := hu₀
  obtain ⟨hu2a, hu2b, -⟩ := hsub (show u₀ / 2 ∈ Ioo 0 u₀ from ⟨by linarith, by linarith⟩)
  set S := {z : ℂ | z.re ∈ Icc (sb - u₀ / 2) (sb - u₀ / 4) ∧ ε * z.im ∈ Icc 0 ηb}
  set C := P (sa - sb) (ηa - ηb)
  have hCre : C.re = sa - sb := by simp [C, P]
  have hCim : ε * C.im = ηa - ηb := by simp [C, P, ← mul_assoc, hεε]
  have hSW : S ⊆ W := fun z hz => hPz z ▸ hrectb z.re
    ⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩ _ hz.2
  have hSA : MapsTo (fun z => ((1 : ℤˣ) : ℤ) * z + C) S W := fun z hz => by
    simp only [Units.val_one, Int.cast_one, one_mul]
    rw [← hPz (z + C)]
    refine hrecta _ ⟨?_, ?_⟩ _ ?_
    · rw [add_re, hCre]
      linarith [hz.1.1]
    · rw [add_re, hCre]
      linarith [hz.1.2]
    · rw [add_im, mul_add, hCim]
      exact ⟨by linarith [hz.2.1, hηba, hηa.1, hηb.1], by linarith [hz.2.2]⟩
  have hS : Convex ℝ S := ((convex_Icc _ _).linear_preimage reLm).inter
    ((convex_Icc (0 : ℝ) ηb).linear_preimage (ε • imLm))
  set z₀ := P (sb - u₀ / 2) ηb
  have hPS : ∀ u ∈ Icc (u₀ / 4) (u₀ / 2), P (sb - u) ηb ∈ S := fun u hu =>
    ⟨by simp [P]; constructor <;> linarith [hu.1, hu.2],
      by simp [P, ← mul_assoc, hεε, hηb.1.le]⟩
  have hz₀ : z₀ ∈ S := hPS _ ⟨by linarith, le_rfl⟩
  have heq : EqOn (fun z => γ • Φ z) (fun z => Φ (z + C)) S := by
    have h1 := D.natural_smul (hΦ.mono hSW) γ
    have h2 : IsNatural D.charts (fun z => Φ (z + C)) S := by
      simpa using hΦ.comp_affine 1 C hSA
    refine D.eqOn_of_eventuallyEq h1 h2 hS.isPreconnected hz₀
      (D.eventuallyEq_of_frequently h1 h2 hz₀ ?_)
    have hI : ∀ᶠ u in 𝓝[<] (u₀ / 2), u ∈ Ioo (u₀ / 4) (u₀ / 2) := Ioo_mem_nhdsLT (by linarith)
    have ht : Tendsto (fun u => P (sb - u) ηb) (𝓝[<] (u₀ / 2)) (𝓝[S \ {z₀}] z₀) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((Continuous.tendsto' (by fun_prop) _ _ rfl).mono_left nhdsWithin_le_nhds) ?_
      filter_upwards [hI] with u hu
      refine ⟨hPS u (Ioo_subset_Icc_self hu), fun h => ?_⟩
      have := congrArg re (mem_singleton_iff.1 h)
      simp [z₀, P] at this
      linarith [hu.2]
    refine ht.frequently (Eventually.frequently (hI.mono fun u hu => ?_))
    obtain ⟨-, -, h⟩ := hsub (show u ∈ Ioo 0 u₀ from ⟨by linarith [hu.1], by linarith [hu.2]⟩)
    rw [h]
    congr 1
    simp only [C, P]
    push_cast
    ring
  have hz : ((sb - u₀ / 2 : ℝ) : ℂ) ∈ S :=
    ⟨by rw [ofReal_re]; exact ⟨by linarith, by linarith⟩, by simp [hηb.1.le]⟩
  have hsum : ((sb - u₀ / 2 : ℝ) : ℂ) + C = P (sa - u₀ / 2) (ηa - ηb) := by
    simp only [C, P]
    push_cast
    ring
  have h1 := heq hz
  simp only [hsum] at h1
  refine hfree (sa - u₀ / 2) (ηa - ηb) (by linarith) ⟨by linarith [hηba, hηa.1], ?_⟩ ?_
    (h1 ▸ hinv γ _ (hbot _ (by linarith)))
  · linarith [hηa.2, hηb.1]
  · exact hrecta _ ⟨by linarith, by linarith⟩ _ ⟨by linarith [hηba, hηa.1], by linarith [hηb.1]⟩

/-- **Saturated invariant sets are trivial.** -/
theorem mem_of_saturated [T2Space X] [PreconnectedSpace X] [ContinuousConstSMul G X]
    (hNS : D.NoSaddle) (hNIL : D.NoInvariantLeaf) (hreg : ∀ x ∈ M, ∀ q, D.point q ≠ some x)
    (hcl : ∀ x, (∀ q, D.point q ≠ some x) → x ∈ closure M → x ∈ M)
    (hinv : ∀ γ : G, ∀ x ∈ M, γ • x ∈ M)
    (hsat : ∀ g s, D.IsHSeg g s → OrdConnected s → ∀ t ∈ s, ∀ t' ∈ s, g t ∈ M → g t' ∈ M)
    (hne : M.Nonempty) {x : X} (hx : ∀ q, D.point q ≠ some x) : x ∈ M := by
  by_contra hxM
  obtain ⟨y, hy, hyn⟩ := exists_notMem_nhds hcl hne hx hxM
  obtain ⟨F, δ, ε, hδ, hε, hF, hF0, hfree⟩ := exists_side hreg hcl hsat hy hyn
  have hF' : IsNatural D.charts (fun z => F (-z)) (ball 0 (2 * δ)) := by
    simpa using hF.comp_affine (-1) 0 (U := ball 0 (2 * δ)) fun z hz => by simpa using hz
  obtain ⟨W, Φ, hΦ, hsec, hW, hbase, hgerm⟩ := exists_development hδ hF
  obtain ⟨W', Φ', hΦ', hsec', hW', hbase', hgerm'⟩ := exists_development hδ hF'
  -- the two ends of the middle line are germs of quarters
  obtain ⟨s, hs, hin, q, k, hqk⟩ : ∃ s : ℝ, 0 < s ∧ (∀ t ∈ Ico 0 s, (t : ℂ) ∈ W) ∧
      ∃ q k, ∀ᶠ u in 𝓝[>] (0 : ℝ), Φ ((s - u : ℝ) : ℂ) = D.quarter q k u := by
    by_cases hall : ∀ t : ℝ, 0 ≤ t → (t : ℂ) ∈ W
    · exact (false_of_ray hNIL hinv hsat hδ hε hF0 hfree hΦ hsec hW hbase hgerm hall).elim
    push Not at hall
    obtain ⟨t, ht, hbad⟩ := hall
    obtain ⟨s, y, hs, rfl, hsy, hin⟩ :=
      exists_first_exit hW isCompact_singleton ht (mem_singleton (0 : ℝ)) (by simpa using hbad)
    have hin' : ∀ t ∈ Ico 0 s, (t : ℂ) ∈ W := fun t ht => by simpa using hin t ht 0 rfl
    have hs0 : 0 < s := hs.lt_of_ne fun h => hsy (by
      rw [← h]
      exact (hbase _ (by simpa using hδ) (by simp) (by simpa using hδ)).1)
    obtain ⟨q, k, hqk⟩ := hgerm 0 s (by simpa using hδ) hs0 (fun t ht => hin t ht 0 rfl) hsy
    exact ⟨s, hs0, hin', q, k, by simpa using hqk⟩
  obtain ⟨s', hs', hin', q', k', hqk'⟩ : ∃ s : ℝ, 0 < s ∧ (∀ t ∈ Ico 0 s, (t : ℂ) ∈ W') ∧
      ∃ q k, ∀ᶠ u in 𝓝[>] (0 : ℝ), Φ' ((s - u : ℝ) : ℂ) = D.quarter q k u := by
    by_cases hall : ∀ t : ℝ, 0 ≤ t → (t : ℂ) ∈ W'
    · refine (false_of_ray hNIL hinv hsat hδ (ε := -ε) (by rwa [abs_neg]) (by simpa using hF0)
        (fun η hη => ?_) hΦ' hsec' hW' hbase' hgerm' hall).elim
      simpa using hfree η hη
    push Not at hall
    obtain ⟨t, ht, hbad⟩ := hall
    obtain ⟨s, y, hs, rfl, hsy, hin⟩ :=
      exists_first_exit hW' isCompact_singleton ht (mem_singleton (0 : ℝ)) (by simpa using hbad)
    have hin' : ∀ t ∈ Ico 0 s, (t : ℂ) ∈ W' := fun t ht => by simpa using hin t ht 0 rfl
    have hs0 : 0 < s := hs.lt_of_ne fun h => hsy (by
      rw [← h]
      exact (hbase' _ (by simpa using hδ) (by simp) (by simpa using hδ)).1)
    obtain ⟨q, k, hqk⟩ := hgerm' 0 s (by simpa using hδ) hs0 (fun t ht => hin t ht 0 rfl) hsy
    exact ⟨s, hs0, hin', q, k, by simpa using hqk⟩
  set g : ℝ → X := fun t => if t < s' then Φ' ((s' - t : ℝ) : ℂ) else Φ ((t - s' : ℝ) : ℂ)
  have hℓ : D.IsHSeg (fun t : ℝ => Φ t) (Ico 0 s) := by
    simpa using isHSeg_comp hΦ 1 0 (s := Ico 0 s) fun t ht => by simpa using hin t ht
  have hℓ' : D.IsHSeg (fun t : ℝ => Φ' t) (Ico 0 s') := by
    simpa using isHSeg_comp hΦ' 1 0 (s := Ico 0 s') fun t ht => by simpa using hin' t ht
  have hg : D.IsHSeg g (Ioo 0 (s' + s)) := IsHSeg.of_nhdsWithin fun t ht => by
    rcases lt_trichotomy t s' with h | h | h
    · exact ⟨Ioo 0 s', ⟨ht.1, h⟩, mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds ht.1 h),
        (hℓ'.comp_const_sub s' fun u hu => ⟨by linarith [hu.2], by linarith [hu.1]⟩).congr
          fun u hu => (if_pos hu.2).symm⟩
    · have hF₀ : D.IsHSeg (fun u : ℝ => F (((u - s' : ℝ)) : ℂ))
          (Ioo (s' - δ) (s' + δ)) := by
        simpa [sub_eq_add_neg] using isHSeg_comp hF 1 (-(s' : ℂ))
          (s := Ioo (s' - δ) (s' + δ)) fun u hu => by
            simp only [Units.val_one, Int.cast_one, one_mul, mem_ball_zero_iff,
              ← sub_eq_add_neg, ← ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt]
            constructor <;> linarith [hu.1, hu.2]
      refine ⟨Ioo (s' - δ) (s' + δ), ⟨by linarith, by linarith⟩,
        mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds (by linarith) (by linarith)),
        hF₀.congr fun u hu => ?_⟩
      show F _ = if u < s' then _ else _
      split_ifs with hu'
      · rw [(hbase' _ (by
          rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
          linarith [hu.1]) (by simp; linarith) (by simpa using hδ)).2]
        simp
      · rw [(hbase _ (by
          rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
          linarith [hu.2]) (by simp; linarith) (by simpa using hδ)).2]
    · refine ⟨Ioo s' (s' + s), ⟨h, ht.2⟩, mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds h ht.2), ?_⟩
      have := hℓ.comp_add_const (-s') (s' := Ioo s' (s' + s))
        fun u hu => ⟨by linarith [hu.1], by linarith [hu.2]⟩
      exact this.congr fun u hu => by simp [g, hu.1.not_gt, sub_eq_add_neg]
  refine hNS g (s' + s) q' q k' k (by linarith) hg ?_ ?_
  · filter_upwards [hqk', Ioo_mem_nhdsGT hs'] with u hu hu'
    rw [← hu]
    exact if_pos hu'.2
  · filter_upwards [hqk, Ioo_mem_nhdsGT hs] with u hu hu'
    rw [← hu, show g (s' + s - u) = Φ (((s' + s - u) - s' : ℝ) : ℂ) from
      if_neg (by linarith [hu'.2])]
    congr 2
    ring

end Surface.FlatCover
