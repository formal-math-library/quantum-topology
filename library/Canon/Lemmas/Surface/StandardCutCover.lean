/-
The two halves of the cut standard surface over a collar of the seams of the cut holed disc.
-/
import Canon.Lemmas.Surface.StandardCutSheet

/-!
# A cover of the cut standard surface by two thickened sheets

The standard surface of genus `g` cut by the half-space `x ≤ level g` is the union of two sheets
over the cut holed disc `Surface.StandardCut.disc g`, which agree over the zero set of the
profile: the boundary circles of the holes and the outer arc.  For a set `N` of the plane, the
points of the surface that lie over `N` or strictly on one side form a thickened sheet
`Surface.StandardCut.sheetNhd g N s`.  When `N` is an open set that contains the zero set of the
profile and deforms onto it inside the cut holed disc, the two thickened sheets are open and path
connected and cover the surface.

## Main statements

* `Surface.StandardCut.isOpen_sheetNhd`, `Surface.StandardCut.sheetNhd_union`,
  `Surface.StandardCut.isPathConnected_sheetNhd`: the cover.
* `Surface.StandardCut.exists_path_profile_eq_zero`: a point over the collar slides to the zero
  set of the profile.
* `Surface.StandardCut.exists_path_hole`, `Surface.StandardCut.exists_path_arc`: the boundary
  circle of a hole and the outer arc are path connected.
-/

open Set Metric unitInterval Topology

noncomputable section

namespace Surface.StandardCut

open StandardModel

/-- The projection of a point of the cut surface to the plane lies in the cut holed disc. -/
theorem shadow_mem_disc {g : ℕ} (q : ↥(carrier g)) :
    (⟨(q : EuclideanSpace ℝ (Fin 3)) 0, (q : EuclideanSpace ℝ (Fin 3)) 1⟩ : ℂ) ∈ disc g := by
  have h : (q : EuclideanSpace ℝ (Fin 3)) 2 ^ 2 =
      profile g ((q : EuclideanSpace ℝ (Fin 3)) 0) ((q : EuclideanSpace ℝ (Fin 3)) 1) := q.2.1
  exact ⟨h ▸ sq_nonneg _, q.2.2⟩

/-- The first coordinate of a point of a sheet. -/
theorem sheetMap_apply_zero {g : ℕ} (s : ℝ) (hs : s ^ 2 = 1) (w : ↥(disc g)) :
    (sheetMap g s hs w : EuclideanSpace ℝ (Fin 3)) 0 = (w : ℂ).re :=
  rfl

/-- The second coordinate of a point of a sheet. -/
theorem sheetMap_apply_one {g : ℕ} (s : ℝ) (hs : s ^ 2 = 1) (w : ↥(disc g)) :
    (sheetMap g s hs w : EuclideanSpace ℝ (Fin 3)) 1 = (w : ℂ).im :=
  rfl

/-- The third coordinate of a point of a sheet. -/
theorem sheetMap_apply_two {g : ℕ} (s : ℝ) (hs : s ^ 2 = 1) (w : ↥(disc g)) :
    (sheetMap g s hs w : EuclideanSpace ℝ (Fin 3)) 2 =
      s * Real.sqrt (profile g (w : ℂ).re (w : ℂ).im) :=
  rfl

/-- A point of the cut surface on the side `s` is the point of the sheet `s` over its
projection. -/
theorem sheetMap_shadow {g : ℕ} {s : ℝ} (hs : s ^ 2 = 1) (q : ↥(carrier g))
    (h : 0 ≤ s * (q : EuclideanSpace ℝ (Fin 3)) 2) :
    sheetMap g s hs ⟨⟨(q : EuclideanSpace ℝ (Fin 3)) 0, (q : EuclideanSpace ℝ (Fin 3)) 1⟩,
      shadow_mem_disc q⟩ = q := by
  have hq : (q : EuclideanSpace ℝ (Fin 3)) 2 ^ 2 =
      profile g ((q : EuclideanSpace ℝ (Fin 3)) 0) ((q : EuclideanSpace ℝ (Fin 3)) 1) := q.2.1
  apply Subtype.ext
  ext i
  fin_cases i
  · rfl
  · rfl
  · change s * Real.sqrt (profile g ((q : EuclideanSpace ℝ (Fin 3)) 0)
      ((q : EuclideanSpace ℝ (Fin 3)) 1)) = (q : EuclideanSpace ℝ (Fin 3)) 2
    rw [← hq, Real.sqrt_sq_eq_abs]
    rcases sq_eq_one_iff.1 hs with rfl | rfl
    · rw [one_mul] at h ⊢
      exact abs_of_nonneg h
    · rw [neg_one_mul] at h ⊢
      rw [abs_of_nonpos (neg_nonneg.1 h), neg_neg]

/-- The two sheets, for any two signs, agree over the zero set of the profile. -/
theorem sheetMap_eq_sheetMap_of_profile_eq_zero {g : ℕ} {s s' : ℝ} (hs : s ^ 2 = 1)
    (hs' : s' ^ 2 = 1) {w : ↥(disc g)} (hw : profile g (w : ℂ).re (w : ℂ).im = 0) :
    sheetMap g s hs w = sheetMap g s' hs' w := by
  apply Subtype.ext
  ext i
  fin_cases i
  · rfl
  · rfl
  · change s * Real.sqrt (profile g (w : ℂ).re (w : ℂ).im) =
      s' * Real.sqrt (profile g (w : ℂ).re (w : ℂ).im)
    rw [hw, Real.sqrt_zero, mul_zero, mul_zero]

/-- The points of the cut surface that lie over the set `N` of the plane or strictly on the
side `s`. -/
def sheetNhd (g : ℕ) (N : Set ℂ) (s : ℝ) : Set ↥(carrier g) :=
  {q | (⟨(q : EuclideanSpace ℝ (Fin 3)) 0, (q : EuclideanSpace ℝ (Fin 3)) 1⟩ : ℂ) ∈ N ∨
    0 < s * (q : EuclideanSpace ℝ (Fin 3)) 2}

/-- The projection of the cut surface to the plane is continuous. -/
theorem continuous_shadow (g : ℕ) : Continuous fun q : ↥(carrier g) =>
    (⟨(q : EuclideanSpace ℝ (Fin 3)) 0, (q : EuclideanSpace ℝ (Fin 3)) 1⟩ : ℂ) := by
  have h1 : Continuous fun q : ↥(carrier g) => (q : EuclideanSpace ℝ (Fin 3)) 0 := by fun_prop
  have h2 : Continuous fun q : ↥(carrier g) => (q : EuclideanSpace ℝ (Fin 3)) 1 := by fun_prop
  exact Complex.equivRealProdCLM.symm.continuous.comp (h1.prodMk h2)

/-- The part of the cut surface over an open set or strictly on one side is open. -/
theorem isOpen_sheetNhd {g : ℕ} {N : Set ℂ} (hN : IsOpen N) (s : ℝ) :
    IsOpen (sheetNhd g N s) :=
  (hN.preimage (continuous_shadow g)).union (isOpen_lt continuous_const
    (show Continuous fun q : ↥(carrier g) => s * (q : EuclideanSpace ℝ (Fin 3)) 2 by fun_prop))

/-- When `N` contains the zero set of the profile, the two parts of the cut surface over `N` or
strictly on one side cover it. -/
theorem sheetNhd_union {g : ℕ} {N : Set ℂ}
    (hseam : ∀ w ∈ disc g, profile g w.re w.im = 0 → w ∈ N) :
    sheetNhd g N 1 ∪ sheetNhd g N (-1) = univ := by
  refine eq_univ_of_forall fun q => ?_
  have hq : (q : EuclideanSpace ℝ (Fin 3)) 2 ^ 2 =
      profile g ((q : EuclideanSpace ℝ (Fin 3)) 0) ((q : EuclideanSpace ℝ (Fin 3)) 1) := q.2.1
  rcases lt_trichotomy ((q : EuclideanSpace ℝ (Fin 3)) 2) 0 with h | h | h
  · exact Or.inr (Or.inr (by linarith))
  · refine Or.inl (Or.inl (hseam _ (shadow_mem_disc q) ?_))
    rw [← hq, h]
    norm_num
  · exact Or.inl (Or.inr (by linarith))

/-- The sheet `s` lies in the part of the cut surface over `N` or strictly on the side `s`. -/
theorem sheetMap_mem_sheetNhd {g : ℕ} {N : Set ℂ}
    (hseam : ∀ w ∈ disc g, profile g w.re w.im = 0 → w ∈ N) {s : ℝ} (hs : s ^ 2 = 1)
    (w : ↥(disc g)) : sheetMap g s hs w ∈ sheetNhd g N s := by
  by_cases hw : profile g (w : ℂ).re (w : ℂ).im = 0
  · exact Or.inl (hseam _ w.2 hw)
  · refine Or.inr ?_
    rw [sheetMap_apply_two, ← mul_assoc, ← sq, hs, one_mul]
    exact Real.sqrt_pos.2 (lt_of_le_of_ne w.2.1 (Ne.symm hw))

/-- The points of both sheets over `N` lie in both parts of the cut surface. -/
theorem sheetMap_mem_sheetNhd_of_mem {g : ℕ} {N : Set ℂ} (s : ℝ) {s' : ℝ} (hs' : s' ^ 2 = 1)
    {w : ↥(disc g)} (hw : (w : ℂ) ∈ N) : sheetMap g s' hs' w ∈ sheetNhd g N s :=
  Or.inl hw

/-- A point of the cut surface over the collar `N` is joined, by a path over `N`, to a point over
the zero set of the profile: the lift of its track under the deformation of the collar. -/
theorem exists_path_profile_eq_zero {g : ℕ} {N : Set ℂ} {Φ : ℂ × ℝ → ℂ}
    (hΦc : ContinuousOn Φ ((N ∩ disc g) ×ˢ Icc (0 : ℝ) 1))
    (hΦ0 : ∀ w ∈ N ∩ disc g, Φ (w, 0) = w)
    (hΦm : ∀ w ∈ N ∩ disc g, ∀ t ∈ Icc (0 : ℝ) 1, Φ (w, t) ∈ N ∩ disc g)
    (hΦ1 : ∀ w ∈ N ∩ disc g, profile g (Φ (w, 1)).re (Φ (w, 1)).im = 0)
    (q : ↥(carrier g))
    (hq : (⟨(q : EuclideanSpace ℝ (Fin 3)) 0, (q : EuclideanSpace ℝ (Fin 3)) 1⟩ : ℂ) ∈ N) :
    ∃ (b : ↥(disc g)) (_ : profile g (b : ℂ).re (b : ℂ).im = 0)
      (p : Path q (sheetMap g 1 (by norm_num) b)),
      ∀ t, (⟨(p t : EuclideanSpace ℝ (Fin 3)) 0, (p t : EuclideanSpace ℝ (Fin 3)) 1⟩ : ℂ) ∈ N := by
  set w : ℂ := ⟨(q : EuclideanSpace ℝ (Fin 3)) 0, (q : EuclideanSpace ℝ (Fin 3)) 1⟩ with hw
  have hwN : w ∈ N ∩ disc g := ⟨hq, shadow_mem_disc q⟩
  have hcont : Continuous fun t : I => Φ (w, (t : ℝ)) :=
    hΦc.comp_continuous (by fun_prop) fun t => ⟨hwN, t.2⟩
  obtain ⟨s, hs, hsq⟩ : ∃ s : ℝ, s ^ 2 = 1 ∧ 0 ≤ s * (q : EuclideanSpace ℝ (Fin 3)) 2 := by
    rcases le_total 0 ((q : EuclideanSpace ℝ (Fin 3)) 2) with h | h
    · exact ⟨1, by norm_num, by linarith⟩
    · exact ⟨-1, by norm_num, by linarith⟩
  have h1 := hΦ1 w hwN
  refine ⟨⟨Φ (w, 1), (hΦm w hwN 1 ⟨zero_le_one, le_rfl⟩).2⟩, h1,
    ⟨⟨fun t => sheetMap g s hs ⟨Φ (w, (t : ℝ)), (hΦm w hwN t t.2).2⟩,
      (sheetMap g s hs).continuous.comp (hcont.subtype_mk _)⟩, ?_, ?_⟩, fun t => ?_⟩
  · have h0 : (⟨Φ (w, ((0 : I) : ℝ)), (hΦm w hwN _ (0 : I).2).2⟩ : ↥(disc g)) =
        ⟨w, hwN.2⟩ := Subtype.ext (by simp only [Icc.coe_zero]; exact hΦ0 w hwN)
    change sheetMap g s hs ⟨Φ (w, ((0 : I) : ℝ)), _⟩ = q
    rw [h0]
    exact sheetMap_shadow hs q hsq
  · have h0 : (⟨Φ (w, ((1 : I) : ℝ)), (hΦm w hwN _ (1 : I).2).2⟩ : ↥(disc g)) =
        ⟨Φ (w, 1), (hΦm w hwN 1 ⟨zero_le_one, le_rfl⟩).2⟩ :=
      Subtype.ext (by simp only [Icc.coe_one])
    change sheetMap g s hs ⟨Φ (w, ((1 : I) : ℝ)), _⟩ = _
    rw [h0]
    exact sheetMap_eq_sheetMap_of_profile_eq_zero hs _ h1
  · exact (hΦm w hwN t t.2).1

/-- The cut holed disc is path connected. -/
theorem isPathConnected_disc (g : ℕ) : IsPathConnected (disc g) :=
  (closure_loopGenerators_holedDisc_eq_top g (by linarith [level_pos g] : (-1 : ℝ) ≤ level g)
    (fun i => (centre_add_radius_lt_level i).le)).1

/-- The part of the cut surface over the collar `N` or strictly on the side `s` is path
connected: it consists of the sheet `s` and of points that slide to it over the collar. -/
theorem isPathConnected_sheetNhd {g : ℕ} {N : Set ℂ} {Φ : ℂ × ℝ → ℂ}
    (hseam : ∀ w ∈ disc g, profile g w.re w.im = 0 → w ∈ N)
    (hΦc : ContinuousOn Φ ((N ∩ disc g) ×ˢ Icc (0 : ℝ) 1))
    (hΦ0 : ∀ w ∈ N ∩ disc g, Φ (w, 0) = w)
    (hΦm : ∀ w ∈ N ∩ disc g, ∀ t ∈ Icc (0 : ℝ) 1, Φ (w, t) ∈ N ∩ disc g)
    (hΦ1 : ∀ w ∈ N ∩ disc g, profile g (Φ (w, 1)).re (Φ (w, 1)).im = 0)
    {s : ℝ} (hs : s ^ 2 = 1) : IsPathConnected (sheetNhd g N s) := by
  have : PathConnectedSpace ↥(disc g) := isPathConnected_iff_pathConnectedSpace.1
    (isPathConnected_disc g)
  have hrange : IsPathConnected (range (sheetMap g s hs)) :=
    isPathConnected_range (sheetMap g s hs).continuous
  have hsub : range (sheetMap g s hs) ⊆ sheetNhd g N s := by
    rintro _ ⟨w, rfl⟩
    exact sheetMap_mem_sheetNhd hseam hs w
  obtain ⟨x₀, hx₀⟩ := hrange.nonempty
  refine ⟨x₀, hsub hx₀, fun q hq => ?_⟩
  by_cases hside : 0 ≤ s * (q : EuclideanSpace ℝ (Fin 3)) 2
  · exact (hrange.joinedIn x₀ hx₀ q ⟨_, sheetMap_shadow hs q hside⟩).mono hsub
  · have hqN := hq.resolve_right fun h => hside h.le
    obtain ⟨b, hb, p, hp⟩ := exists_path_profile_eq_zero hΦc hΦ0 hΦm hΦ1 q hqN
    have hmem : sheetMap g 1 (by norm_num) b ∈ range (sheetMap g s hs) :=
      ⟨b, sheetMap_eq_sheetMap_of_profile_eq_zero hs _ hb⟩
    exact ((hrange.joinedIn x₀ hx₀ _ hmem).mono hsub).trans
      (JoinedIn.symm ⟨p, fun t => Or.inl (hp t)⟩)

/-- A path of the plane inside a subset of the zero set of the profile to the left of the cut,
between two points of the cut holed disc, is a path of the cut holed disc inside the zero set of
the profile. -/
theorem exists_path_of_joinedIn {g : ℕ} {Z : Set ℂ}
    (hZ : ∀ w ∈ Z, profile g w.re w.im = 0 ∧ w.re ≤ level g) {a b : ↥(disc g)}
    (h : JoinedIn Z (a : ℂ) (b : ℂ)) :
    ∃ κ : Path a b, ∀ t, profile g (κ t : ℂ).re (κ t : ℂ).im = 0 := by
  obtain ⟨γ, hγ⟩ := h
  exact ⟨⟨⟨fun t => ⟨γ t, (hZ _ (hγ t)).1.ge, (hZ _ (hγ t)).2⟩, γ.continuous.subtype_mk _⟩,
    Subtype.ext γ.source, Subtype.ext γ.target⟩, fun t => (hZ _ (hγ t)).1⟩

/-- Two points of the boundary circle of a hole are joined inside the circle. -/
theorem exists_path_hole {g : ℕ} {k : Fin g} {a b : ↥(disc g)}
    (ha : hole g k (a : ℂ).re (a : ℂ).im = 0) (hb : hole g k (b : ℂ).re (b : ℂ).im = 0) :
    ∃ κ : Path a b, ∀ t, profile g (κ t : ℂ).re (κ t : ℂ).im = 0 := by
  refine exists_path_of_joinedIn
    (Z := sphere (((-1 + (2 * (k : ℝ) + 1) / g : ℝ) : ℂ)) (1 / (3 * (g : ℝ)))) (fun w hw => ?_) ?_
  · have h0 := (mem_sphere_iff_hole_eq_zero k w).1 hw
    refine ⟨profile_eq_zero_iff.2 (Or.inr ⟨k, h0⟩), ?_⟩
    have h1 := centre_add_radius_lt_level k
    have h2 := radius_pos k
    unfold hole at h0
    by_contra hcon
    push Not at hcon
    nlinarith [sq_nonneg w.im]
  · exact (isPathConnected_sphere (by rw [Complex.rank_real_complex]; norm_num) _
      (radius_pos k).le).joinedIn _ ((mem_sphere_iff_hole_eq_zero k _).2 ha) _
      ((mem_sphere_iff_hole_eq_zero k _).2 hb)

/-- The leftmost point `-1` of the outer arc, as a point of the cut holed disc. -/
def arcBase (g : ℕ) : ↥(disc g) :=
  ⟨arcPoint g 0, (profile_arcPoint g 0).ge, arcPoint_re_le (by norm_num)⟩

/-- The profile vanishes at the leftmost point of the outer arc. -/
theorem profile_arcBase (g : ℕ) :
    profile g (arcBase g : ℂ).re (arcBase g : ℂ).im = 0 :=
  profile_arcPoint g 0

/-- A point of the cut holed disc on the unit circle is joined to the leftmost point of the
outer arc inside the arc. -/
theorem exists_path_arc {g : ℕ} {b : ↥(disc g)}
    (hb : 1 - (b : ℂ).re ^ 2 - (b : ℂ).im ^ 2 = 0) :
    ∃ τ : Path (arcBase g) b, ∀ t, profile g (τ t : ℂ).re (τ t : ℂ).im = 0 := by
  refine exists_path_of_joinedIn (Z := arcPoint g '' Icc (-1 : ℝ) 1) ?_ ?_
  · rintro _ ⟨v, hv, rfl⟩
    exact ⟨profile_arcPoint g v, arcPoint_re_le (by nlinarith [hv.1, hv.2])⟩
  · have hconn : IsPathConnected (arcPoint g '' Icc (-1 : ℝ) 1) :=
      ((convex_Icc (-1 : ℝ) 1).isPathConnected ⟨0, by norm_num⟩).image (continuous_arcPoint g)
    refine hconn.joinedIn _ ⟨0, by norm_num, rfl⟩ _ ?_
    have hp := param_pos g
    have hx : (b : ℂ).re ≤ level g := b.2.2
    have hx1 : 0 < 1 - (b : ℂ).re := by linarith [level_lt_one g]
    have hlev : (b : ℂ).re * (1 + param g ^ 2) ≤ 1 - param g ^ 2 := by
      unfold level at hx
      rwa [le_div_iff₀ (by positivity)] at hx
    refine ⟨param g * (b : ℂ).im / (1 - (b : ℂ).re), ?_, ?_⟩
    · have h1 : (param g * (b : ℂ).im / (1 - (b : ℂ).re)) ^ 2 ≤ 1 := by
        rw [div_pow, div_le_one (by positivity)]
        nlinarith [mul_nonneg hx1.le (sub_nonneg.2 hlev), sq_nonneg (param g)]
      exact abs_le.1 ((sq_le_one_iff_abs_le_one _).1 h1)
    · have hD : (param g * (b : ℂ).im / (1 - (b : ℂ).re)) ^ 2 + param g ^ 2 =
          2 * param g ^ 2 / (1 - (b : ℂ).re) := by
        field_simp
        linear_combination (-1 : ℝ) * hb
      apply Complex.ext
      · change ((param g * (b : ℂ).im / (1 - (b : ℂ).re)) ^ 2 - param g ^ 2) /
          ((param g * (b : ℂ).im / (1 - (b : ℂ).re)) ^ 2 + param g ^ 2) = (b : ℂ).re
        rw [hD]
        field_simp
        linear_combination (-1 : ℝ) * hb
      · change 2 * param g * (param g * (b : ℂ).im / (1 - (b : ℂ).re)) /
          ((param g * (b : ℂ).im / (1 - (b : ℂ).re)) ^ 2 + param g ^ 2) = (b : ℂ).im
        rw [hD]
        field_simp

end Surface.StandardCut
