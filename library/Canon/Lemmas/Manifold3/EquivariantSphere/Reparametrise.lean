/-
Pushing the depths of fills towards the rims of the tetrahedra.
-/
import Canon.Lemmas.Manifold3.EquivariantSphere.CellHomeo

/-!
# Pushing depths towards the rims

The maps `t ↦ k t / (1 + (k - 1) t)` are the increasing bijections of the unit interval which fix
its ends and form a group in `k > 0`.  Applied to the radial coordinate of every tetrahedron they
give homeomorphisms of the polyhedron which are the identity on the triangles and carry the fill
of given depths to the fill of the pushed depths.  For large `k` the depths lie beyond any given
bound below one.

## Main definitions

* `EquivariantSphere.bend`: the maps of the interval.

## Main results

* `EquivariantSphere.exists_homeomorph_bend`: the homeomorphism and the images of fills.
* `EquivariantSphere.IsFillData.bend`: pushed depths are depths.
-/

open Set Topology

noncomputable section

namespace EquivariantSphere

/-- An increasing bijection of the unit interval, pushing towards one for large `k`. -/
def bend (k t : ℝ) : ℝ :=
  k * t / (1 + (k - 1) * t)

variable {k t u : ℝ}

/-- The denominator is positive on the interval. -/
theorem bend_den_pos (hk : 0 < k) (h0 : 0 ≤ t) (h1 : t ≤ 1) : 0 < 1 + (k - 1) * t := by
  rcases h1.lt_or_eq with h | rfl
  · nlinarith
  · linarith

/-- The interval is kept. -/
theorem bend_mem_Icc (hk : 0 < k) (h0 : 0 ≤ t) (h1 : t ≤ 1) : bend k t ∈ Icc (0 : ℝ) 1 := by
  have hd := bend_den_pos hk h0 h1
  exact ⟨by unfold bend; positivity, (div_le_one hd).2 (by nlinarith)⟩

/-- The open interval is kept. -/
theorem bend_mem_Ioo (hk : 0 < k) (h0 : 0 < t) (h1 : t < 1) : bend k t ∈ Ioo (0 : ℝ) 1 := by
  have hd := bend_den_pos hk h0.le h1.le
  exact ⟨by unfold bend; positivity, (div_lt_one hd).2 (by nlinarith)⟩

/-- The maps increase. -/
theorem bend_lt_bend (hk : 0 < k) (h0 : 0 ≤ t) (h : t < u) (h1 : u ≤ 1) :
    bend k t < bend k u := by
  rw [bend, bend, div_lt_div_iff₀ (bend_den_pos hk h0 (h.le.trans h1))
    (bend_den_pos hk (h0.trans h.le) h1)]
  nlinarith [mul_pos hk (sub_pos.2 h)]

/-- The ends are fixed. -/
theorem bend_one (hk : 0 < k) : bend k 1 = 1 := by
  rw [bend, mul_one, mul_one, add_sub_cancel, div_self hk.ne']

/-- The inverse has the inverse parameter. -/
theorem bend_inv_bend (hk : 0 < k) (h0 : 0 ≤ t) (h1 : t ≤ 1) : bend k⁻¹ (bend k t) = t := by
  have hd := (bend_den_pos hk h0 h1).ne'
  have hden : 1 + (k⁻¹ - 1) * (k * t / (1 + (k - 1) * t)) = (1 + (k - 1) * t)⁻¹ := by
    have hk' : k⁻¹ * k = 1 := inv_mul_cancel₀ hk.ne'
    refine eq_inv_of_mul_eq_one_left ?_
    linear_combination (t * hk') + (k⁻¹ - 1) * div_mul_cancel₀ (k * t) hd
  rw [bend, bend, hden, div_inv_eq_mul, mul_assoc, div_mul_cancel₀ _ hd, ← mul_assoc,
    inv_mul_cancel₀ hk.ne', one_mul]

/-- For large parameters a positive point is pushed beyond any bound below one. -/
theorem exists_bend_gt {a ρ : ℝ} (ha : 0 < a) (hρ : ρ < 1) :
    ∃ k, 0 < k ∧ ∀ t, a ≤ t → t ≤ 1 → ρ < bend k t := by
  refine ⟨max 1 (|ρ| / ((1 - ρ) * a) + 1), by positivity, fun t hat ht => ?_⟩
  set k := max 1 (|ρ| / ((1 - ρ) * a) + 1)
  have hk : 0 < k := by positivity
  rw [bend, lt_div_iff₀ (bend_den_pos hk (ha.le.trans hat) ht)]
  have hka : |ρ| < k * ((1 - ρ) * a) := by
    have h : |ρ| / ((1 - ρ) * a) < k := (lt_add_one _).trans_le (le_max_right _ _)
    rwa [div_lt_iff₀ (by nlinarith)] at h
  nlinarith [mul_le_mul_of_nonneg_left hat (mul_nonneg hk.le (sub_nonneg.2 hρ.le)),
    le_abs_self ρ, abs_nonneg ρ, mul_le_mul_of_nonneg_left ht (abs_nonneg ρ),
    mul_nonneg (sub_nonneg.2 (le_abs_self ρ)) (sub_nonneg.2 ht)]

variable {V : Type*} {T : Set (Finset V)} {s : Finset V}

/-- The radial push of one simplex. -/
def bendCell (k : ℝ) (s : Finset V) (w : V → ℝ) : V → ℝ :=
  centre s + (k / (1 + (k - 1) * radius s w)) • (w - centre s)

/-- The push of a point of a ray. -/
theorem bendCell_radial (k : ℝ) {x : V → ℝ} (hx : x ∈ rim s) (h0 : 0 ≤ t) :
    bendCell k s (radial s t x) = radial s (bend k t) x := by
  rw [bendCell, radius_radial (nonempty_of_mem_cell hx.1) h0, radius_eq_one_of_mem_rim hx, mul_one,
    radial_eq, radial_eq, add_sub_cancel_left, smul_smul, div_mul_eq_mul_div, bend]

/-- The push keeps the simplex. -/
theorem mapsTo_bendCell (hk : 0 < k) : MapsTo (bendCell k s) (cell s) (cell s) := fun w hw => by
  by_cases hr : radius s w = 0
  · rw [bendCell, eq_centre_of_radius_eq_zero hw hr, sub_self, smul_zero, add_zero]
    exact centre_mem_cell (nonempty_of_mem_cell hw)
  · rw [← radial_rimPoint hw, bendCell_radial _ (rimPoint_mem_rim hw hr) (radius_nonneg hw)]
    have hb := bend_mem_Icc hk (radius_nonneg hw) (radius_le_one hw)
    exact radial_mem_cell (rimPoint_mem_rim hw hr).1 hb.1 hb.2

/-- The push is continuous on the simplex. -/
theorem continuousOn_bendCell (hk : 0 < k) : ContinuousOn (bendCell k s) (cell s) :=
  continuousOn_const.add ((continuousOn_const.div (continuousOn_const.add
    (continuousOn_const.mul (continuous_radius s).continuousOn))
      fun _ hw => (bend_den_pos hk (radius_nonneg hw) (radius_le_one hw)).ne').smul
        (continuousOn_id.sub continuousOn_const))

/-- The push is a bijection of the simplex. -/
theorem bijOn_bendCell (hk : 0 < k) : BijOn (bendCell k s) (cell s) (cell s) := by
  have key : ∀ {c : ℝ}, 0 < c → ∀ w ∈ cell s, bendCell c⁻¹ s (bendCell c s w) = w := by
    intro c hc w hw
    by_cases hr : radius s w = 0
    · simp [bendCell, eq_centre_of_radius_eq_zero hw hr]
    · conv_lhs => rw [← radial_rimPoint hw]
      rw [bendCell_radial c (rimPoint_mem_rim hw hr) (radius_nonneg hw),
        bendCell_radial _ (rimPoint_mem_rim hw hr)
          (bend_mem_Icc hc (radius_nonneg hw) (radius_le_one hw)).1,
        bend_inv_bend hc (radius_nonneg hw) (radius_le_one hw), radial_rimPoint hw]
  exact InvOn.bijOn ⟨fun w hw => key hk w hw, fun w hw => by
    simpa using key (inv_pos.2 hk) w hw⟩ (mapsTo_bendCell hk) (mapsTo_bendCell (inv_pos.2 hk))

/-- **Pushing depths.**  A homeomorphism of the polyhedron fixes the triangles, pushes every ray
and carries fills to the fills of the pushed depths. -/
theorem exists_homeomorph_bend (hT : IsManifoldComplex T) (hk : 0 < k) :
    ∃ H : polyhedron T ≃ₜ polyhedron T,
      (∀ w : polyhedron T, (w : V → ℝ) ∈ skeleton T 3 → (H w : V → ℝ) = w) ∧
      ∀ (τ : Set (V → ℝ)) (q : Finset V → V → ℝ) (r : Finset V → Set (V → ℝ) → ℝ),
        IsFillData T τ q r →
          Subtype.val '' (H '' (Subtype.val ⁻¹' fill T τ q r)) =
            fill T τ q fun s c => bend k (r s c) := by
  have hcell : IsCellHomeo 4 (extendStep 4 (id : (V → ℝ) → V → ℝ) (bendCell k)) :=
    (isCellHomeo_id 3).extendStep fun s _ => ⟨bijOn_bendCell hk, continuousOn_bendCell hk,
      fun w hw => by
        have h := bendCell_radial (s := s) k hw zero_le_one
        simpa [radial, bend_one hk] using h⟩
  obtain ⟨H, hH⟩ := hcell.exists_homeomorph hT.finite_star fun t ht => (hT.card_eq t ht).le
  have hray : ∀ s ∈ T, ∀ x ∈ rim s, ∀ t, 0 ≤ t → t ≤ 1 → ∀ w : polyhedron T,
      (w : V → ℝ) = radial s t x → (H w : V → ℝ) = radial s (bend k t) x := by
    intro s hs x hx t h0 h1 w hw
    rw [hH, hw, extendStep_of_card_eq (fun w hw => by
      have h := bendCell_radial (s := s) k hw zero_le_one
      simpa [radial, bend_one hk] using h) (radial_mem_cell hx.1 h0 h1) (hT.card_eq s hs),
      bendCell_radial k hx h0]
  refine ⟨H, fun w hw => ?_, fun τ q r hd => ?_⟩
  · obtain ⟨F, hF, -, hwF⟩ := hw
    rw [hH, extendStep_of_card_le hwF hF]
    rfl
  · ext z
    simp only [fill, mem_image, mem_preimage, mem_iUnion₂, mem_union, mem_image2]
    constructor
    · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      obtain ⟨s, hs, x, hx, hw⟩ := hw
      obtain ⟨h0, h1⟩ := hd.depth_mem s hs x hx
      refine ⟨s, hs, x, hx, hw.imp ?_ ?_⟩
      · rintro ⟨t, ht, y, hy, hty⟩
        refine ⟨bend k t, ⟨?_, (bend_mem_Icc hk (h0.le.trans ht.1) ht.2).2⟩, y, hy,
          (hray s hs y (connectedComponentIn_subset _ _ hy).2 t (h0.le.trans ht.1) ht.2 w
            hty.symm).symm⟩
        rcases ht.1.lt_or_eq with h | h
        · exact (bend_lt_bend hk h0.le h ht.2).le
        · rw [h]
      · rintro ⟨y, hy, hty⟩
        exact ⟨y, hy, (hray s hs y hy.1 _ h0.le h1.le w hty.symm).symm⟩
    · rintro ⟨s, hs, x, hx, hz⟩
      obtain ⟨h0, h1⟩ := hd.depth_mem s hs x hx
      have pre : ∀ y ∈ rim s, ∀ t, 0 ≤ t → t ≤ 1 →
          ∃ w : polyhedron T, (w : V → ℝ) = radial s t y ∧
            (H w : V → ℝ) = radial s (bend k t) y := fun y hy t h0 h1 =>
        ⟨⟨_, mem_iUnion₂.2 ⟨s, hs, radial_mem_cell hy.1 h0 h1⟩⟩, rfl, hray s hs y hy t h0 h1 _ rfl⟩
      rcases hz with ⟨t, ht, y, hy, rfl⟩ | ⟨y, hy, rfl⟩
      · have hk' : 0 < k⁻¹ := inv_pos.2 hk
        have ht0 : 0 ≤ t := (bend_mem_Icc hk h0.le h1.le).1.trans ht.1
        have hb := bend_mem_Icc hk' ht0 ht.2
        have hrt : r s (curveAt τ s x) ≤ bend k⁻¹ t := by
          rw [← bend_inv_bend hk h0.le h1.le]
          rcases ht.1.lt_or_eq with h | h
          · exact (bend_lt_bend hk' (bend_mem_Icc hk h0.le h1.le).1 h ht.2).le
          · rw [h]
        have hback : bend k (bend k⁻¹ t) = t := by simpa using bend_inv_bend hk' ht0 ht.2
        obtain ⟨w, hw, he⟩ := pre y (connectedComponentIn_subset _ _ hy).2 _ hb.1 hb.2
        exact ⟨H w, ⟨w, ⟨s, hs, x, hx, Or.inl ⟨_, ⟨hrt, hb.2⟩, y, hy, hw.symm⟩⟩, rfl⟩,
          he.trans (by rw [hback])⟩
      · obtain ⟨w, hw, he⟩ := pre y hy.1 _ h0.le h1.le
        exact ⟨H w, ⟨w, ⟨s, hs, x, hx, Or.inr ⟨y, hy, hw.symm⟩⟩, rfl⟩, he⟩

/-- Pushed depths are depths. -/
theorem IsFillData.bend {τ : Set (V → ℝ)} {q : Finset V → V → ℝ}
    {r : Finset V → Set (V → ℝ) → ℝ} (hd : IsFillData T τ q r) (hk : 0 < k) :
    IsFillData T τ q fun s c => EquivariantSphere.bend k (r s c) where
  marker_mem := hd.marker_mem
  depth_mem s hs x hx := bend_mem_Ioo hk (hd.depth_mem s hs x hx).1 (hd.depth_mem s hs x hx).2
  depth_lt s hs x hx y hy h := bend_lt_bend hk (hd.depth_mem s hs y hy).1.le
    (hd.depth_lt s hs x hx y hy h) (hd.depth_mem s hs x hx).2.le

end EquivariantSphere
