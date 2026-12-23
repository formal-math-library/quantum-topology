import Canon.Lemmas.Topology.Conical.Folds.FlatRays
import Canon.Lemmas.Topology.Conical.Folds.WallBasics
import Canon.Lemmas.Topology.Conical.RadialLimits

/-!
# Radial derivatives at a wall

The parametrisation of an open mapping cylinder at a wall by a basic has radial derivatives: if the
cylinder is mapped to a normed space by `x ↦ (x, 0, 0)` on `X₀` and `(y, t) ↦ (p y, t, t y)` on the
rest, the difference quotients along the rays from the wall have limits, and every value is taken
finitely often.

## Main definitions

* `Topology.Fold.rayQuotient`: the quotients of a map of the cylinder along the rays.

## Main results

* `Topology.Fold.IsRays.exists_hasRadialDeriv`: the radial derivatives.
-/

open Set Filter Topology
open scoped NNReal ContDiff

noncomputable section

namespace Topology.Fold

section Chart

variable {E V V' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V]
  [NormedSpace ℝ V] {X A U : Set V} {p : V → V'} {s s₀ Q : Set ℤˣ} {δ₀ δ η : ℝ} {c₀ : E × ℝ → V'}
  {C : Chart E V} {S : E × ℝ × ℝ → ℝ} {u : E} {ε σ : ℤˣ}

/-- The derivative of a chart at the wall is injective on the tangents to its sides. -/
theorem IsBoxChart.injOn_fderiv {c : E × ℝ → V} {φ : V → E × ℝ} (h : IsBoxChart X A s δ c φ)
    (hu : ‖u‖ < δ) :
    InjOn (fderiv ℝ c (u, 0)) {w | w.2 ∈ range (OpenCone.height (s := s))} := by
  have hδ : 0 < δ := (norm_nonneg u).trans_lt hu
  have hb : (u, (0 : ℝ)) ∈ box E δ := ⟨hu, by simpa⟩
  have h0 : (u, (0 : ℝ)) ∈ sideBox E s δ := ⟨hb, OpenCone.apex, rfl⟩
  have hφ := ((h.contDiffOn_inv.differentiableOn (by simp)) _
    (mem_image_of_mem c h0)).hasFDerivWithinAt
  have hc := ((h.contDiffOn.contDiffAt ((isOpen_thinBox δ δ).mem_nhds hb)).differentiableAt
    (by simp)).hasFDerivAt
  refine LeftInvOn.injOn (f₁' := fderivWithin ℝ φ (c '' sideBox E s δ) (c (u, 0))) fun w hw => ?_
  let γ (r : ℝ) : E × ℝ := (u, 0) + r • w
  have hγ : γ 0 = (u, 0) := by simp [γ]
  have hd : HasDerivAt γ w 0 := by
    have := ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add (u, (0 : ℝ))
    rwa [one_smul] at this
  have hm : ∀ᶠ r in 𝓝[≥] 0, γ r ∈ sideBox E s δ := by
    filter_upwards [self_mem_nhdsWithin, hd.continuousAt.continuousWithinAt.eventually_mem
      (hγ ▸ (isOpen_thinBox δ δ).mem_nhds hb)] with r hr hr'
    exact ⟨hr', by simpa [γ] using mul_mem_range_height hr hw⟩
  have h1 : HasDerivWithinAt (φ ∘ c ∘ γ) (fderivWithin ℝ φ (c '' sideBox E s δ) (c (u, 0))
      (fderiv ℝ c (u, 0) w)) (Ici 0 ∩ γ ⁻¹' sideBox E s δ) 0 := by
    refine HasFDerivWithinAt.comp_hasDerivWithinAt_of_eq 0 hφ
      (HasFDerivAt.comp_hasDerivAt_of_eq 0 hc hd hγ.symm).hasDerivWithinAt ?_ ?_
    · exact fun r hr => mem_image_of_mem c hr.2
    · simp [hγ]
  have h2 : HasDerivWithinAt (φ ∘ c ∘ γ) w (Ici 0 ∩ γ ⁻¹' sideBox E s δ) 0 :=
    hd.hasDerivWithinAt.congr (fun r hr => h.left_inv _ hr.2) (h.left_inv _ (hγ ▸ h0))
  refine UniqueDiffWithinAt.eq_deriv _ ?_ h1 h2
  exact (uniqueDiffOn_Ici (0 : ℝ) 0 self_mem_Ici).mono_nhds
    (nhdsWithin_le_of_mem (inter_mem self_mem_nhdsWithin hm))

/-- The coordinate and the height of a point on a ray. -/
theorem IsPolar.mem_ray (hS : IsPolar C Q S η δ) (hC : IsFoldChart U A p s₀ δ₀ c₀ δ C) {t l : ℝ}
    (ht : 0 < t) (h : (u, l * t, t) ∈ region E C.sides Q η δ) :
    (u, S (u, l * t, t)) ∈ sideBox E C.sides δ ∧
      polarHeight C.height ((u, S (u, l * t, t)), t) = l * t ∧
      (C.height (u, S (u, l * t, t)) / t) ^ 2 + S (u, l * t, t) ^ 2 = l ^ 2 ∧
        ∀ ε : ℤˣ, 0 < ((ε : ℤ) : ℝ) * l → 0 < ((ε : ℤ) : ℝ) * S (u, l * t, t) := by
  obtain ⟨h₁, h₂⟩ : (u, S (u, l * t, t)) ∈ sideBox E C.sides δ ∧
      polarHeight C.height ((u, S (u, l * t, t)), t) = l * t := hS.mem _ h
  refine ⟨h₁, h₂, ?_, fun ε hε => ?_⟩
  · have hsq := polarHeight_sq (x := ((u, S (u, l * t, t)), t)) (hC.height_zero u h₁.1.1)
    rw [h₂] at hsq
    field_simp
    linarith
  · rw [← pos_mul_polarHeight_iff ht, h₂, ← mul_assoc]
    exact mul_pos hε ht

/-- On the rays with large labels over a side that is not flat the height is near the time. -/
theorem IsPolar.abs_height_sub_le (hS : IsPolar C Q S η δ) (hC : IsFoldChart U A p s₀ δ₀ c₀ δ C)
    {l ρ : ℝ} (hl : l ∈ labels C.sides Q δ) (hu : ‖u‖ < η) (hρ : 0 < ρ) (hρη : ρ < η) (hε : ε ∈ Q)
    (h1 : 1 ≤ ((ε : ℤ) : ℝ) * l)
    (hσ : ∀ z ∈ sideBox E C.sides δ, 0 < ((ε : ℤ) : ℝ) * z.2 → 0 < ((σ : ℤ) : ℝ) * C.height z)
    {t : ℝ} (ht : t = ρ * speed Q l) :
    |C.height (u, S (u, l * t, t)) - (σ : ℤ) * ρ| ≤ (1 + δ) * t := by
  have h₀ := mem_region hl hu hρ hρη
  have h₁ := mul_pos hρ (speed_pos Q l)
  have h₂ : t ^ 2 * (1 + l ^ 2) = ρ ^ 2 := by
    rw [ht, speed_eq hε h1, mul_pow, inv_pow, Real.sq_sqrt (by positivity), mul_assoc,
      inv_mul_cancel₀ (by positivity), mul_one]
  rw [← ht] at h₀ h₁
  obtain ⟨h₃, h₄, h₅, h₆⟩ := hS.mem_ray hC h₁ h₀
  have h₇ := hσ _ h₃ (h₆ ε (one_pos.trans_le h1))
  have h₈ := hS.abs_height_le (l := l) hC hρ h₃ (by rw [← ht]; exact h₄)
  set r := S (u, l * t, t)
  have hδ := hS.pos.trans hS.lt
  have h₉ : C.height (u, r) ^ 2 + r ^ 2 * t ^ 2 = l ^ 2 * t ^ 2 := by
    rw [← h₅]
    field_simp
  have h₁₀ : r ^ 2 ≤ δ ^ 2 := sq_le_sq' (abs_lt.1 h₃.1.2).1.le (abs_lt.1 h₃.1.2).2.le
  have h₁₁ : (C.height (u, r) - (σ : ℤ) * ρ) ^ 2 ≤ ρ ^ 2 - C.height (u, r) ^ 2 := by
    rw [abs_eq_of_nonneg h₇.le] at h₈
    rcases Int.units_eq_one_or σ with rfl | rfl <;> push_cast at * <;> nlinarith
  refine abs_le_of_sq_le_sq (h₁₁.trans ?_) (by positivity)
  nlinarith [mul_le_mul_of_nonneg_right h₁₀ (sq_nonneg t), mul_nonneg hδ.le (sq_nonneg t)]

variable {α : Type*} {𝓕 : Filter α} {u' : α → E} {t l' : α → ℝ} {l : ℝ}

/-- The coordinates and the heights on rays near the wall tend to zero if the labels do. -/
theorem IsPolar.tendsto_zero (hS : IsPolar C Q S η δ) (hC : IsFoldChart U A p s₀ δ₀ c₀ δ C)
    (hl : Tendsto l' 𝓕 (𝓝 0)) (hm : ∀ᶠ a in 𝓕, 0 < t a ∧
      (u' a, l' a * t a, t a) ∈ region E C.sides Q η δ) :
    Tendsto (fun a => S (u' a, l' a * t a, t a)) 𝓕 (𝓝 0) ∧
      Tendsto (fun a => C.height (u' a, S (u' a, l' a * t a, t a)) / t a) 𝓕 (𝓝 0) := by
  have key := hm.mono fun a h => (hS.mem_ray hC h.1 h.2).2.2.1
  refine ⟨squeeze_zero_norm' (a := fun a => |l' a|) (key.mono fun a h => ?_)
    (by simpa using hl.abs), squeeze_zero_norm' (a := fun a => |l' a|) (key.mono fun a h => ?_)
    (by simpa using hl.abs)⟩
  · exact sq_le_sq.1 (by linarith [sq_nonneg (C.height (u' a, S (u' a, l' a * t a, t a)) / t a)])
  · exact sq_le_sq.1 (by linarith [sq_nonneg (S (u' a, l' a * t a, t a))])

/-- The limits of the coordinates and of the heights on rays near the wall whose labels tend to one
on a flat side. -/
theorem IsPolar.tendsto_of_notMem (hS : IsPolar C Q S η δ) (hC : IsFoldChart U A p s₀ δ₀ c₀ δ C)
    (hl : Tendsto l' 𝓕 (𝓝 l)) (hm : ∀ᶠ a in 𝓕, 0 < t a ∧
      (u' a, l' a * t a, t a) ∈ region E C.sides Q η δ) (hε : 0 ≤ ((ε : ℤ) : ℝ) * l) (hεQ : ε ∉ Q) :
    Tendsto (fun a => S (u' a, l' a * t a, t a)) 𝓕 (𝓝 l) ∧
      Tendsto (fun a => C.height (u' a, S (u' a, l' a * t a, t a)) / t a) 𝓕 (𝓝 0) := by
  rcases eq_or_ne l 0 with rfl | hl0
  · exact hS.tendsto_zero hC hl hm
  have key : ∀ᶠ a in 𝓕, S (u' a, l' a * t a, t a) = l' a ∧
      C.height (u' a, S (u' a, l' a * t a, t a)) = 0 := by
    filter_upwards [hm, (hl.const_mul ((ε : ℤ) : ℝ)).eventually_const_lt
      (hε.lt_of_ne' (mul_ne_zero (by simp) hl0))] with a ⟨h₁, h₂⟩ h₃
    obtain ⟨h₄, h₅, -, h₆⟩ := hS.mem_ray hC h₁ h₂
    have h₆ := h₆ ε h₃
    have h₇ := hS.height_eq ε ⟨mem_sides_of_mem_sideBox h₄ h₆, hεQ⟩ _ h₄ h₆
    rw [polarHeight_of_eq_zero (hC.height_zero _ h₄.1.1) h₇ h₁.le] at h₅
    exact ⟨mul_right_cancel₀ h₁.ne' h₅, h₇⟩
  exact ⟨hl.congr' (key.mono fun a h => h.1.symm),
    tendsto_const_nhds.congr' (key.mono fun a h => by simp only [h.2, zero_div])⟩

/-- The limits of the coordinates and of the heights on rays near the wall whose labels tend to one
on a side that is not flat. -/
theorem IsPolar.tendsto_of_mem (hS : IsPolar C Q S η δ) (hC : IsFoldChart U A p s₀ δ₀ c₀ δ C)
    (hu : ‖u‖ < η) (hu' : Tendsto u' 𝓕 (𝓝 u)) (ht : Tendsto t 𝓕 (𝓝 0))
    (hl : Tendsto l' 𝓕 (𝓝 l)) (hm : ∀ᶠ a in 𝓕, 0 < t a ∧
      (u' a, l' a * t a, t a) ∈ region E C.sides Q η δ) (hε : 0 ≤ ((ε : ℤ) : ℝ) * l) (hεQ : ε ∈ Q)
    (hσ : ∀ z ∈ sideBox E C.sides δ, 0 < ((ε : ℤ) : ℝ) * z.2 → 0 < ((σ : ℤ) : ℝ) * C.height z) :
    Tendsto (fun a => S (u' a, l' a * t a, t a)) 𝓕 (𝓝 0) ∧
      Tendsto (fun a => C.height (u' a, S (u' a, l' a * t a, t a)) / t a) 𝓕
        (𝓝 ((σ : ℤ) * |l|)) := by
  rcases eq_or_ne l 0 with rfl | hl0
  · simpa using hS.tendsto_zero hC hl hm
  have hpos := (hl.const_mul ((ε : ℤ) : ℝ)).eventually_const_lt
    (hε.lt_of_ne' (mul_ne_zero (by simp) hl0))
  have hr : Tendsto (fun a => S (u' a, l' a * t a, t a)) 𝓕 (𝓝 0) := by
    have h₀ : Tendsto (fun a => l' a * t a) 𝓕 (𝓝 0) := by simpa using hl.mul ht
    refine (hS.tendsto ε hεQ u hu).comp (tendsto_nhdsWithin_iff.2
      ⟨hu'.prodMk_nhds (h₀.prodMk_nhds ht), ?_⟩)
    filter_upwards [hm, hpos] with a h₁ h₂
    exact ⟨h₁.2, (mul_pos h₂ h₁.1).trans_eq (mul_assoc _ _ _)⟩
  refine ⟨hr, ?_⟩
  have h₀ : Tendsto (fun a => ((σ : ℤ) : ℝ) * √(l' a ^ 2 - S (u' a, l' a * t a, t a) ^ 2)) 𝓕
      (𝓝 ((σ : ℤ) * |l|)) := by
    have := ((hl.pow 2).sub (hr.pow 2)).sqrt.const_mul ((σ : ℤ) : ℝ)
    simpa [Real.sqrt_sq_eq_abs] using this
  refine h₀.congr' ?_
  filter_upwards [hm, hpos] with a ⟨h₁, h₂⟩ h₃
  obtain ⟨h₄, -, h₅, h₆⟩ := hS.mem_ray hC h₁ h₂
  rw [← h₅, add_sub_cancel_right, Real.sqrt_sq_eq_abs, abs_div, abs_of_pos h₁,
    abs_eq_of_nonneg (hσ _ h₄ (h₆ ε h₃)).le, ← mul_div_assoc, ← mul_assoc]
  rcases Int.units_eq_one_or σ with rfl | rfl <;> simp

end Chart

section Rays

variable {n : ℕ} {V V' T Λ J : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup V'] [NormedSpace ℝ V'] [TopologicalSpace T] [TopologicalSpace Λ]
  {X₀ A₀ : Set V'} {X₁ U A : Set V} {p : V → V'} {s₀ : Set ℤˣ} {δ₀ δ η : ℝ}
  {c₀ : EuclideanSpace ℝ (Fin n) × ℝ → V'} {φ₀ : V' → EuclideanSpace ℝ (Fin n) × ℝ}
  {C : J → Chart (EuclideanSpace ℝ (Fin n)) V} {Q : J → Set ℤˣ}
  {S : J → EuclideanSpace ℝ (Fin n) × ℝ × ℝ → ℝ} {i₀ : X₀ → T}
  {i₁ : (X₁ ×ˢ Ioo (0 : ℝ) 1 : Set (V × ℝ)) → T}
  {κ : (EuclideanSpace ℝ (Fin n) × ℝ) × Λ → T} {lab : ∀ j, labels (C j).sides (Q j) δ → Λ}
  {ver : s₀ → Λ} {γ : EuclideanSpace ℝ (Fin n) → T} {Ψ : T → ℝ × ℝ × V}
  {u : EuclideanSpace ℝ (Fin n)} {c : ℝ≥0}

-- the map `Ψ` takes a point near the wall to its height over the wall, its time `t` and `t` times
-- its point of `X₁`
variable (h : IsRays i₀ i₁ s₀ c₀ C Q S δ η κ lab ver)
  (hc : IsPolarCover X₀ A₀ U A p s₀ δ₀ c₀ φ₀ C Q S δ η)
  (hγ : ∀ u, ‖u‖ < η → ∃ h, γ u = i₀ ⟨c₀ (u, 0), h⟩)
  (hΨ₀ : ∀ z ∈ sideBox _ s₀ δ₀, ∀ h, Ψ (i₀ ⟨c₀ z, h⟩) = (z.2, 0, 0))
  (hΨ₁ : ∀ x, ∀ z ∈ sideBox _ s₀ δ₀, p x.1.1 = c₀ z → Ψ (i₁ x) = (z.2, x.1.2, x.1.2 • x.1.1))

include h hc hΨ₀ in
/-- The coordinates of a point on the ray of a vertex. -/
theorem IsRays.coord_ver (hu : ‖u‖ < η) (hc0 : 0 < c) (hcη : (c : ℝ) < η) (σ : s₀) :
    Ψ (wallBasic η γ κ (u, OpenCone.mk c (ver σ))) = (((σ.1 : ℤ) : ℝ) * c, 0, 0) := by
  obtain ⟨h', e⟩ := h.wallBasic_ver (γ := γ) hu hc0 hcη σ
  exact (congrArg Ψ e).trans (hΨ₀ _ (hc.mem_sideBox hu σ.2 c.2 hcη) _)

include h hc hΨ₁ in
/-- The coordinates of a point on a ray with a label. -/
theorem IsRays.coord_lab (hu : ‖u‖ < η) (hc0 : 0 < c) (hcη : (c : ℝ) < η) (j)
    (l : labels (C j).sides (Q j) δ) {t : ℝ} (ht : t = c * speed (Q j) l) :
    Ψ (wallBasic η γ κ (u, OpenCone.mk c (lab j l))) =
      ((C j).height (u, S j (u, l * t, t)), t, t • (C j).param (u, S j (u, l * t, t))) := by
  obtain ⟨h', e⟩ := h.wallBasic_lab (γ := γ) hu hc0 hcη j l
  have h₁ := (hc.isPolar j).mem _ (mem_region l.2 hu (NNReal.coe_pos.2 hc0) hcη)
  rw [← ht] at h₁
  have h₂ := (hc.isCover.isFoldChart j).map_eq _ h₁.1
  rw [e, hΨ₁ _ _ h₂.1 (by simpa only [ray, ← ht] using h₂.2)]
  simp only [ray, ← ht]

/-- The quotients of a map along the rays: at the time `s`, the value at the point of the basic that
is `s` times a given one, divided by `s`. -/
def rayQuotient (η : ℝ) (γ : EuclideanSpace ℝ (Fin n) → T)
    (κ : (EuclideanSpace ℝ (Fin n) × ℝ) × Λ → T) (Ψ : T → ℝ × ℝ × V)
    (q : ℝ≥0 × EuclideanSpace ℝ (Fin n) × OpenCone Λ) : ℝ × ℝ × V :=
  (q.1 : ℝ)⁻¹ • Ψ (wallBasic η γ κ (q.2.1, OpenCone.scale q.1 q.2.2))

include h hc hΨ₁ in
/-- The limits on the rays with labels, from those of the coordinates and of the heights in a chart.
-/
theorem IsRays.tendsto_lab (hu : ‖u‖ < η) (hc0 : 0 < c) (j) (l : labels (C j).sides (Q j) δ)
    {r a : ℝ} (hr : |r| < δ)
    (hra : ∀ {α : Type} {𝓕 : Filter α} {u' : α → EuclideanSpace ℝ (Fin n)} {t l' : α → ℝ},
      Tendsto u' 𝓕 (𝓝 u) → Tendsto t 𝓕 (𝓝 0) → Tendsto l' 𝓕 (𝓝 l) → (∀ᶠ a in 𝓕, 0 < t a ∧
        (u' a, l' a * t a, t a) ∈ region _ (C j).sides (Q j) η δ) →
          Tendsto (fun a => S j (u' a, l' a * t a, t a)) 𝓕 (𝓝 r) ∧
            Tendsto (fun a => (C j).height (u' a, S j (u' a, l' a * t a, t a)) / t a) 𝓕 (𝓝 a)) :
    Tendsto (rayQuotient η γ κ Ψ) (𝓝[>] 0 ×ˢ 𝓝 (u, OpenCone.mk c (lab j l)))
      (𝓝 (a * (c * speed (Q j) l), c * speed (Q j) l,
        (c * speed (Q j) l) • (C j).param (u, r))) := by
  let e : EuclideanSpace ℝ (Fin n) × Ioi (0 : ℝ≥0) × labels (C j).sides (Q j) δ →
      EuclideanSpace ℝ (Fin n) × OpenCone Λ := Prod.map id fun q => OpenCone.mk q.1 (lab j q.2)
  have he : IsOpenEmbedding e := IsOpenEmbedding.id.prodMap
    (OpenCone.isOpenEmbedding_mk.comp (IsOpenEmbedding.id.prodMap (h.isOpenEmbedding_lab j)))
  have hF : 𝓝[>] 0 ×ˢ 𝓝 (u, OpenCone.mk c (lab j l)) =
      map (Prod.map id e) (𝓝[>] (0 : ℝ≥0) ×ˢ 𝓝 (u, ⟨c, hc0⟩, l)) := by
    rw [← prod_map_right, he.map_nhds_eq]
    rfl
  rw [hF, tendsto_map'_iff]
  have hle : 𝓝[>] (0 : ℝ≥0) ×ˢ 𝓝 (u, (⟨c, hc0⟩ : Ioi (0 : ℝ≥0)), l) ≤ 𝓝 (0, u, ⟨c, hc0⟩, l) :=
    (Filter.prod_mono nhdsWithin_le_nhds le_rfl).trans_eq nhds_prod_eq.symm
  let b (q : ℝ≥0 × EuclideanSpace ℝ (Fin n) × Ioi (0 : ℝ≥0) × labels (C j).sides (Q j) δ) : ℝ :=
    (q.2.2.1 : ℝ≥0) * speed (Q j) q.2.2.2
  have hbc : Continuous b := by
    have := (contDiff_speed (Q j)).continuous
    fun_prop
  have hb := (hbc.tendsto (0, u, ⟨c, hc0⟩, l)).mono_left hle
  have hu' := (continuous_snd.fst.tendsto (0, u, (⟨c, hc0⟩ : Ioi (0 : ℝ≥0)), l)).mono_left hle
  have hl' := ((continuous_subtype_val.comp continuous_snd.snd.snd).tendsto
    (0, u, (⟨c, hc0⟩ : Ioi (0 : ℝ≥0)), l)).mono_left hle
  have ht : Tendsto (fun q => (q.1 : ℝ) * b q)
      (𝓝[>] (0 : ℝ≥0) ×ˢ 𝓝 (u, (⟨c, hc0⟩ : Ioi (0 : ℝ≥0)), l)) (𝓝 0) :=
    (((NNReal.continuous_coe.comp continuous_fst).mul hbc).tendsto' (0, u, ⟨c, hc0⟩, l) 0
      (by simp)).mono_left hle
  have hev : ∀ᶠ q in 𝓝[>] (0 : ℝ≥0) ×ˢ 𝓝 (u, (⟨c, hc0⟩ : Ioi (0 : ℝ≥0)), l),
      0 < q.1 ∧ ‖q.2.1‖ < η ∧ ((q.1 * q.2.2.1 : ℝ≥0) : ℝ) < η := by
    have h₁ : Continuous fun q : ℝ≥0 × EuclideanSpace ℝ (Fin n) × Ioi (0 : ℝ≥0) ×
        labels (C j).sides (Q j) δ => ((q.1 * q.2.2.1 : ℝ≥0) : ℝ) := by fun_prop
    exact (tendsto_fst.eventually self_mem_nhdsWithin).and
      ((hu'.norm.eventually_lt_const hu).and (((h₁.tendsto' (0, u, ⟨c, hc0⟩, l) 0
        (by simp)).mono_left hle).eventually_lt_const hc.pos))
  have hm : ∀ᶠ q in 𝓝[>] (0 : ℝ≥0) ×ˢ 𝓝 (u, (⟨c, hc0⟩ : Ioi (0 : ℝ≥0)), l),
      0 < (q.1 : ℝ) * b q ∧ (q.2.1, (q.2.2.2 : ℝ) * ((q.1 : ℝ) * b q), (q.1 : ℝ) * b q) ∈
        region _ (C j).sides (Q j) η δ :=
    hev.mono fun q ⟨h₁, h₂, h₃⟩ => by
      have h₄ : (q.1 : ℝ) * b q = ((q.1 * q.2.2.1 : ℝ≥0) : ℝ) * speed (Q j) q.2.2.2 := by
        push_cast
        ring
      have h₅ : 0 < ((q.1 * q.2.2.1 : ℝ≥0) : ℝ) := NNReal.coe_pos.2 (mul_pos h₁ q.2.2.1.2)
      rw [h₄]
      exact ⟨mul_pos h₅ (speed_pos _ _), mem_region q.2.2.2.2 h₂ h₅ h₃⟩
  obtain ⟨h₁, h₂⟩ := hra hu' ht hl' hm
  have h₃ : ContinuousAt (C j).param (u, r) :=
    (hc.isCover.isFoldChart j).isBoxChart.contDiffOn.continuousOn.continuousAt
      ((isOpen_thinBox δ δ).mem_nhds ⟨hu.trans hc.lt, hr⟩)
  refine ((h₂.mul hb).prodMk_nhds (hb.prodMk_nhds
    (hb.smul (h₃.tendsto.comp (hu'.prodMk_nhds h₁))))).congr' ?_
  filter_upwards [hev, hm] with q ⟨h₄, h₅, h₆⟩ ⟨h₉, _⟩
  have h₇ : (q.1 : ℝ) ≠ 0 := (NNReal.coe_pos.2 h₄).ne'
  have h₈ := h.coord_lab (γ := γ) hc hΨ₁ h₅ (mul_pos h₄ q.2.2.1.2) h₆ j q.2.2.2 (t := q.1 * b q) (by
    push_cast
    ring)
  simp only [Function.comp_apply, rayQuotient, Prod.map_fst, Prod.map_snd, e, id_eq,
    OpenCone.scale_mk]
  rw [h₈]
  refine Prod.ext ?_ (Prod.ext (inv_mul_cancel_left₀ h₇ _).symm ?_)
  · have := right_ne_zero_of_mul h₉.ne'
    simp only [Prod.smul_mk, smul_eq_mul]
    field_simp
  · simp only [Prod.smul_mk, mul_smul, inv_smul_smul₀ h₇]

include h hc hγ hΨ₀ hΨ₁ in
/-- Near the wall the coordinates are at most the time. -/
theorem IsRays.exists_bound [CompactSpace Λ] (hp : ∀ K ⊆ X₀, IsCompact K → IsCompact (U ∩ p ⁻¹' K))
    (hu : ‖u‖ < η) : ∃ M : ℝ, ∀ᶠ z in 𝓝 (u, OpenCone.apex),
      |(Ψ (wallBasic η γ κ z)).1| ≤ OpenCone.radius z.2 ∧
        |(Ψ (wallBasic η γ κ z)).2.1| ≤ OpenCone.radius z.2 ∧
          ‖(Ψ (wallBasic η γ κ z)).2.2‖ ≤ M * |(Ψ (wallBasic η γ κ z)).2.1| := by
  have hb := hc.zero_mem_sideBox hu
  obtain ⟨ρ, hρ, hρb⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    ((isOpen_thinBox δ₀ δ₀).mem_nhds hb.1)
  let K : Set (EuclideanSpace ℝ (Fin n) × ℝ) :=
    Metric.closedBall (u, 0) ρ ∩ {z | z.2 ∈ range (OpenCone.height (s := s₀))}
  have hK : K ⊆ sideBox _ s₀ δ₀ := fun z hz => ⟨hρb hz.1, hz.2⟩
  have hKc : IsCompact (c₀ '' K) := ((isCompact_closedBall _ _).inter_right
    (OpenCone.isLinear_height.isClosedEmbedding.isClosed_range.preimage
      continuous_snd)).image_of_continuousOn
        (hc.isCover.isBoxChart.contDiffOn.continuousOn.mono fun z hz => (hK hz).1)
  obtain ⟨O, -, hO⟩ := hc.isCover.isBoxChart.exists_isOpen
  obtain ⟨M, hM⟩ :=
    (hp _ ((image_mono hK).trans (hO ▸ inter_subset_left)) hKc).isBounded.exists_norm_le
  refine ⟨M, ?_⟩
  have hr : Continuous fun z : EuclideanSpace ℝ (Fin n) × OpenCone Λ =>
      (OpenCone.radius z.2 : ℝ) :=
    NNReal.continuous_coe.comp (OpenCone.continuous_radius.comp continuous_snd)
  have hη : 0 < η := hc.pos
  filter_upwards
    [(continuous_fst.tendsto (u, OpenCone.apex)).eventually (Metric.closedBall_mem_nhds u hρ),
    isOpen_basicPart.mem_nhds (show (u, OpenCone.apex) ∈ basicPart n Λ η from ⟨hu, hη⟩),
    (hr.tendsto (u, OpenCone.apex)).eventually (Iic_mem_nhds hρ)]
  rintro ⟨u', a⟩ hz₁ ⟨hz₂, hz₃⟩ hz₄
  rcases OpenCone.eq_apex_or_eq_mk a with rfl | ⟨c, x, hc0, rfl⟩
  · obtain ⟨h', e'⟩ := hγ u' hz₂
    have e : Ψ (wallBasic η γ κ (u', OpenCone.apex)) = (0, 0, 0) :=
      (congrArg Ψ e').trans (hΨ₀ _ (hc.zero_mem_sideBox hz₂) _)
    simp [e]
  rcases h.eq_lab_or_ver x with ⟨j, l, rfl⟩ | ⟨σ, rfl⟩
  · have hc0' := NNReal.coe_pos.2 hc0
    have ht := mul_pos hc0' (speed_pos (Q j) l)
    rw [h.coord_lab hc hΨ₁ hz₂ hc0 hz₃ j l rfl]
    have hC := hc.isCover.isFoldChart j
    obtain ⟨h₁, h₂, -⟩ := (hc.isPolar j).mem_ray hC ht (mem_region l.2 hz₂ hc0' hz₃)
    obtain ⟨h₃, h₄⟩ := hC.map_eq _ h₁
    have h₅ := (hc.isPolar j).abs_height_le hC hc0' h₁ h₂
    refine ⟨h₅, ?_, ?_⟩
    · rw [abs_of_pos ht]
      exact mul_le_of_le_one_right c.2 (speed_le_one _ _)
    · rw [norm_smul, Real.norm_eq_abs, mul_comm]
      refine mul_le_mul_of_nonneg_right (hM _ ⟨?_, ?_⟩) (abs_nonneg _)
      · obtain ⟨W, -, hW⟩ := hC.isBoxChart.exists_isOpen
        exact (hW.ge ⟨_, h₁, rfl⟩).1
      · rw [mem_preimage, h₄]
        exact mem_image_of_mem _ ⟨max_le hz₁ (by simpa using h₅.trans hz₄), h₃.2⟩
  · rw [h.coord_ver hc hΨ₀ hz₂ hc0 hz₃ σ]
    rcases Int.units_eq_one_or σ.1 with h | h <;> simp [h]

include h hc hγ hΨ₀ hΨ₁ in
/-- Near the wall the quotients of the coordinates are at most the radius. -/
theorem IsRays.exists_rayQuotient_le [CompactSpace Λ]
    (hp : ∀ K ⊆ X₀, IsCompact K → IsCompact (U ∩ p ⁻¹' K)) (hu : ‖u‖ < η) (a : OpenCone Λ) :
    ∃ M : ℝ, ∀ᶠ q in 𝓝[>] 0 ×ˢ 𝓝 (u, a), |(rayQuotient η γ κ Ψ q).1| ≤ OpenCone.radius q.2.2 ∧
      |(rayQuotient η γ κ Ψ q).2.1| ≤ OpenCone.radius q.2.2 ∧
        ‖(rayQuotient η γ κ Ψ q).2.2‖ ≤ M * |(rayQuotient η γ κ Ψ q).2.1| := by
  obtain ⟨M, hM⟩ := h.exists_bound hc hγ hΨ₀ hΨ₁ hp hu
  refine ⟨M, ?_⟩
  have ht : Tendsto (fun q : ℝ≥0 × EuclideanSpace ℝ (Fin n) × OpenCone Λ =>
      (q.2.1, OpenCone.scale q.1 q.2.2)) (𝓝[>] 0 ×ˢ 𝓝 (u, a)) (𝓝 (u, OpenCone.apex)) := by
    have hle : 𝓝[>] (0 : ℝ≥0) ×ˢ 𝓝 (u, a) ≤ 𝓝 (0, u, a) :=
      (Filter.prod_mono nhdsWithin_le_nhds le_rfl).trans_eq nhds_prod_eq.symm
    refine ((continuous_snd.fst.tendsto (0, u, a)).mono_left hle).prodMk_nhds
      (OpenCone.tendsto_nhds_apex ?_)
    simp only [OpenCone.radius_scale]
    exact ((continuous_fst.mul (OpenCone.continuous_radius.comp continuous_snd.snd)).tendsto'
      (0, u, a) 0 (zero_mul _)).mono_left hle
  filter_upwards [ht.eventually hM, tendsto_fst.eventually self_mem_nhdsWithin]
    with q ⟨h₁, h₂, h₃⟩ (hq : 0 < q.1)
  have hq₀ := NNReal.coe_pos.2 hq
  have hq' := inv_pos.2 hq₀
  simp only [OpenCone.radius_scale, NNReal.coe_mul] at h₁ h₂
  simp only [rayQuotient, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, abs_mul, abs_of_pos hq',
    norm_smul, Real.norm_eq_abs]
  refine ⟨(inv_mul_le_iff₀ hq₀).2 h₁, (inv_mul_le_iff₀ hq₀).2 h₂, ?_⟩
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left h₃ hq'.le

include h hc hγ hΨ₀ hΨ₁ in
/-- The limits on the cone-locus. -/
theorem IsRays.tendsto_rayQuotient_apex [CompactSpace Λ]
    (hp : ∀ K ⊆ X₀, IsCompact K → IsCompact (U ∩ p ⁻¹' K)) (hu : ‖u‖ < η) :
    Tendsto (rayQuotient η γ κ Ψ) (𝓝[>] 0 ×ˢ 𝓝 (u, OpenCone.apex)) (𝓝 0) := by
  obtain ⟨M, hM⟩ := h.exists_rayQuotient_le hc hγ hΨ₀ hΨ₁ hp hu OpenCone.apex
  have hr : Tendsto (fun q : ℝ≥0 × EuclideanSpace ℝ (Fin n) × OpenCone Λ =>
      (OpenCone.radius q.2.2 : ℝ)) (𝓝[>] 0 ×ˢ 𝓝 (u, OpenCone.apex)) (𝓝 0) :=
    ((NNReal.continuous_coe.comp (OpenCone.continuous_radius.comp continuous_snd)).tendsto'
      (u, OpenCone.apex) 0 rfl).comp tendsto_snd
  have h₁ : Tendsto (fun q => (rayQuotient η γ κ Ψ q).2.1) _ _ :=
    squeeze_zero_norm' (hM.mono fun q h => h.2.1) hr
  refine (squeeze_zero_norm' (hM.mono fun q h => h.1) hr).prodMk_nhds (h₁.prodMk_nhds
    (squeeze_zero_norm' (hM.mono fun q h => h.2.2) ?_))
  simpa using h₁.abs.const_mul M

include h hc hγ hΨ₀ hΨ₁ in
/-- The limits on the rays of the vertices. -/
theorem IsRays.tendsto_rayQuotient_ver [CompactSpace Λ]
    (hp : ∀ K ⊆ X₀, IsCompact K → IsCompact (U ∩ p ⁻¹' K)) (hu : ‖u‖ < η) (hc0 : 0 < c) (σ : s₀) :
    Tendsto (rayQuotient η γ κ Ψ) (𝓝[>] 0 ×ˢ 𝓝 (u, OpenCone.mk c (ver σ)))
      (𝓝 (((σ.1 : ℤ) : ℝ) * c, 0, 0)) := by
  obtain ⟨M, hM⟩ := h.exists_rayQuotient_le hc hγ hΨ₀ hΨ₁ hp hu (OpenCone.mk c (ver σ))
  have hr : Tendsto (fun q : ℝ≥0 × EuclideanSpace ℝ (Fin n) × OpenCone Λ =>
      (OpenCone.radius q.2.2 : ℝ)) (𝓝[>] 0 ×ˢ 𝓝 (u, OpenCone.mk c (ver σ))) (𝓝 c) :=
    ((NNReal.continuous_coe.comp (OpenCone.continuous_radius.comp continuous_snd)).tendsto'
      (u, OpenCone.mk c (ver σ)) c rfl).comp tendsto_snd
  have key (R : ℝ) (hR : 1 ≤ R) : ∀ᶠ q in 𝓝[>] 0 ×ˢ 𝓝 (u, OpenCone.mk c (ver σ)),
      |(rayQuotient η γ κ Ψ q).2.1| * R ≤ OpenCone.radius q.2.2 ∧
        |(rayQuotient η γ κ Ψ q).1 - (σ.1 : ℤ) * OpenCone.radius q.2.2| ≤
          (1 + δ) * |(rayQuotient η γ κ Ψ q).2.1| := by
    have hN : ∀ᶠ a in 𝓝 (OpenCone.mk c (ver σ)), ∃ g x, 0 < g ∧ a = OpenCone.mk g x ∧
        (x = ver σ ∨ ∃ j l, lab j l = x ∧ ∃ ε ∈ Q j, R < ((ε : ℤ) : ℝ) * l.1 ∧
          ∀ z ∈ sideBox (EuclideanSpace ℝ (Fin n)) (C j).sides δ,
            0 < ((ε : ℤ) : ℝ) * z.2 → 0 < ((σ.1 : ℤ) : ℝ) * (C j).height z) := by
      rw [← OpenCone.isOpenEmbedding_mk.map_nhds_eq (⟨c, hc0⟩, ver σ), eventually_map]
      filter_upwards [(continuous_snd.tendsto _).eventually (h.mem_nhds σ R)] with x hx
      exact ⟨x.1, x.2, x.1.2, rfl, hx⟩
    have hs : Tendsto (fun q : ℝ≥0 × EuclideanSpace ℝ (Fin n) × OpenCone Λ =>
        (q.1 : ℝ) * OpenCone.radius q.2.2) (𝓝[>] 0 ×ˢ 𝓝 (u, OpenCone.mk c (ver σ))) (𝓝 0) := by
      have := ((NNReal.continuous_coe.tendsto' 0 0 rfl).mono_left nhdsWithin_le_nhds).comp
        (tendsto_fst (f := 𝓝[>] (0 : ℝ≥0)) (g := 𝓝 (u, OpenCone.mk c (ver σ)))) |>.mul hr
      simpa using this
    filter_upwards [tendsto_fst.eventually self_mem_nhdsWithin,
      ((continuous_fst.tendsto _).comp tendsto_snd).norm.eventually_lt_const hu,
      hs.eventually_lt_const hc.pos, ((continuous_snd.tendsto _).comp tendsto_snd).eventually hN]
      with q h₁ h₂ h₃ ⟨g, x, hg, h₄, h₅⟩
    obtain ⟨s, u', a⟩ := q
    obtain rfl : a = OpenCone.mk g x := h₄
    replace h₂ : ‖u'‖ < η := h₂
    replace h₃ : ((s * g : ℝ≥0) : ℝ) < η := h₃
    have hs' : 0 < (s : ℝ) := NNReal.coe_pos.2 h₁
    have hsg : 0 < s * g := mul_pos h₁ hg
    have h₆ : |(Ψ (wallBasic η γ κ (u', OpenCone.mk (s * g) x))).2.1| * R ≤ (s * g : ℝ≥0) ∧
        |(Ψ (wallBasic η γ κ (u', OpenCone.mk (s * g) x))).1 - (σ.1 : ℤ) * (s * g : ℝ≥0)| ≤
          (1 + δ) * |(Ψ (wallBasic η γ κ (u', OpenCone.mk (s * g) x))).2.1| := by
      rcases h₅ with rfl | ⟨j, l, rfl, ε, hε, hl, hσ⟩
      · rw [h.coord_ver hc hΨ₀ h₂ hsg h₃ σ]
        simpa using mul_nonneg s.2 g.2
      · have hl1 := hR.trans hl.le
        have h₇ := NNReal.coe_pos.2 hsg
        have h₈ := mul_pos h₇ (speed_pos (Q j) l)
        rw [h.coord_lab hc hΨ₁ h₂ hsg h₃ j l rfl, abs_of_pos h₈]
        refine ⟨?_, (hc.isPolar j).abs_height_sub_le (hc.isCover.isFoldChart j) l.2 h₂ h₇ h₃ hε hl1
          hσ rfl⟩
        have h₉ := abs_mul_speed_lt_one hε (one_pos.trans_le hl1)
        rw [abs_eq_of_nonneg (zero_le_one.trans hl1)] at h₉
        nlinarith [mul_lt_mul_of_pos_right hl (speed_pos (Q j) l)]
    simp only [rayQuotient, OpenCone.scale_mk, OpenCone.radius_mk, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul, abs_mul, abs_inv, abs_of_pos hs']
    push_cast at h₆
    refine ⟨?_, ?_⟩
    · rw [mul_assoc, inv_mul_le_iff₀ hs']
      exact h₆.1
    · have h₇ (a : ℝ) : (s : ℝ)⁻¹ * a - (σ.1 : ℤ) * g = (s : ℝ)⁻¹ * (a - (σ.1 : ℤ) * (s * g)) := by
        field_simp
      rw [h₇, abs_mul, abs_of_pos (inv_pos.2 hs'), mul_left_comm (1 + δ)]
      exact mul_le_mul_of_nonneg_left h₆.2 (inv_pos.2 hs').le
  have h₁ : Tendsto (fun q => (rayQuotient η γ κ Ψ q).2.1)
      (𝓝[>] 0 ×ˢ 𝓝 (u, OpenCone.mk c (ver σ))) (𝓝 0) := by
    refine Metric.tendsto_nhds.2 fun e he => ?_
    filter_upwards [key (max 1 ((c + 1) / e)) (le_max_left _ _),
      hr.eventually_lt_const (lt_add_one (c : ℝ))] with q h₁ h₂
    rw [dist_zero_right, Real.norm_eq_abs]
    have h₃ := (mul_le_mul_of_nonneg_left (le_max_right 1 (((c : ℝ) + 1) / e))
      (abs_nonneg _)).trans_lt (h₁.1.trans_lt h₂)
    rw [mul_div_assoc', div_lt_iff₀ he, mul_comm] at h₃
    exact lt_of_mul_lt_mul_left h₃ (by positivity)
  have h₂ : Tendsto (fun q => (rayQuotient η γ κ Ψ q).1 - (σ.1 : ℤ) * OpenCone.radius q.2.2) _ _ :=
    squeeze_zero_norm' ((key 1 le_rfl).mono fun q h => h.2)
      (by simpa using h₁.abs.const_mul (1 + δ))
  have h₃ := h₂.add (hr.const_mul ((σ.1 : ℤ) : ℝ))
  simp only [sub_add_cancel, zero_add] at h₃
  refine h₃.prodMk_nhds (h₁.prodMk_nhds (squeeze_zero_norm' (hM.mono fun q h => h.2.2) ?_))
  simpa using h₁.abs.const_mul M

include h hc hΨ₁ in
/-- The limits on the rays with labels on the flat sides. -/
theorem IsRays.tendsto_of_notMem (hu : ‖u‖ < η) (hc0 : 0 < c) {j} (l : labels (C j).sides (Q j) δ)
    {ε : ℤˣ} (hε : 0 ≤ ((ε : ℤ) : ℝ) * l) (hεQ : ε ∉ Q j) :
    (u, (l : ℝ)) ∈ sideBox _ (C j).sides δ ∧
      Tendsto (rayQuotient η γ κ Ψ) (𝓝[>] 0 ×ˢ 𝓝 (u, OpenCone.mk c (lab j l)))
        (𝓝 (0, c * speed (Q j) l, (c * speed (Q j) l) • (C j).param (u, (l : ℝ)))) := by
  have hl : |(l : ℝ)| < δ ∧ (l : ℝ) ∈ range (OpenCone.height (s := (C j).sides)) := by
    rcases eq_or_ne (l : ℝ) 0 with h0 | h0
    · exact ⟨by simpa [h0] using hc.pos.trans hc.lt, h0 ▸ ⟨OpenCone.apex, rfl⟩⟩
    · obtain ⟨h₁, h₂⟩ := l.2 ε (hε.lt_of_ne' (mul_ne_zero (by simp) h0))
      exact ⟨h₂ hεQ, mem_range_height_of_nonneg h₁ hε⟩
  refine ⟨⟨⟨hu.trans hc.lt, hl.1⟩, hl.2⟩, ?_⟩
  simpa using h.tendsto_lab (γ := γ) hc hΨ₁ hu hc0 j l hl.1 fun _ _ hl' hm =>
    (hc.isPolar j).tendsto_of_notMem (hc.isCover.isFoldChart j) hl' hm hε hεQ

include h hc hΨ₁ in
/-- The limits on the rays with labels on the other sides. -/
theorem IsRays.tendsto_of_mem (hu : ‖u‖ < η) (hc0 : 0 < c) {j} (l : labels (C j).sides (Q j) δ)
    {ε σ : ℤˣ} (hε : 0 ≤ ((ε : ℤ) : ℝ) * l) (hεQ : ε ∈ Q j)
    (hσ : ∀ z ∈ sideBox _ (C j).sides δ, 0 < ((ε : ℤ) : ℝ) * z.2 →
      0 < ((σ : ℤ) : ℝ) * (C j).height z) :
    Tendsto (rayQuotient η γ κ Ψ) (𝓝[>] 0 ×ˢ 𝓝 (u, OpenCone.mk c (lab j l)))
      (𝓝 ((σ : ℤ) * |(l : ℝ)| * (c * speed (Q j) l), c * speed (Q j) l,
        (c * speed (Q j) l) • (C j).param (u, 0))) :=
  h.tendsto_lab hc hΨ₁ hu hc0 j l (by simpa using hc.pos.trans hc.lt) fun hu' ht hl' hm =>
    (hc.isPolar j).tendsto_of_mem (hc.isCover.isFoldChart j) hu hu' ht hl' hm hε hεQ hσ

include h hc hγ hΨ₀ hΨ₁ in
/-- The quotients of the coordinates along the rays have limits, and every value is taken finitely
often. -/
theorem IsRays.exists_tendsto_rayQuotient [CompactSpace Λ]
    (hp : ∀ K ⊆ X₀, IsCompact K → IsCompact (U ∩ p ⁻¹' K)) (hu : ‖u‖ < η) :
    ∃ B : OpenCone Λ → ℝ × ℝ × V,
      (∀ a, Tendsto (rayQuotient η γ κ Ψ) (𝓝[>] 0 ×ˢ 𝓝 (u, a)) (𝓝 (B a))) ∧
        (∀ a, (B a).1 ∈ range (OpenCone.height (s := s₀))) ∧ ∀ m, {a | B a = m}.Finite := by
  have h₀ {σ : ℤˣ} (hσ : σ ∈ s₀) {c : ℝ} (hc : 0 ≤ c) :
      ((σ : ℤ) : ℝ) * c ∈ range (OpenCone.height (s := s₀)) := by
    refine mem_range_height_of_nonneg hσ ?_
    rcases Int.units_eq_one_or σ with rfl | rfl <;> simpa
  have hlim (a : OpenCone Λ) : ∃ y, Tendsto (rayQuotient η γ κ Ψ) (𝓝[>] 0 ×ˢ 𝓝 (u, a)) (𝓝 y) ∧
      y.1 ∈ range (OpenCone.height (s := s₀)) := by
    rcases OpenCone.eq_apex_or_eq_mk a with rfl | ⟨c, x, hc0, rfl⟩
    · exact ⟨_, h.tendsto_rayQuotient_apex hc hγ hΨ₀ hΨ₁ hp hu, OpenCone.apex, rfl⟩
    rcases h.eq_lab_or_ver x with ⟨j, l, rfl⟩ | ⟨σ, rfl⟩
    · obtain ⟨ε, hε⟩ := exists_nonneg (l : ℝ)
      by_cases hεQ : ε ∈ Q j
      · obtain ⟨σ, hσs, hσ⟩ := (hc.isPolar j).exists_side (hc.isCover.isFoldChart j) hεQ
        exact ⟨_, h.tendsto_of_mem hc hΨ₁ hu hc0 l hε hεQ hσ, mem_of_eq_of_mem (mul_assoc _ _ _)
          (h₀ hσs (mul_nonneg (abs_nonneg _) (mul_nonneg c.2 (speed_pos _ _).le)))⟩
      · exact ⟨_, (h.tendsto_of_notMem hc hΨ₁ hu hc0 l hε hεQ).2, OpenCone.apex, rfl⟩
    · exact ⟨_, h.tendsto_rayQuotient_ver hc hγ hΨ₀ hΨ₁ hp hu hc0 σ, h₀ σ.2 c.2⟩
  choose B hB hBs using hlim
  refine ⟨B, hB, hBs, fun m => ?_⟩
  have := hc.isCover.finite
  refine ((((finite_singleton (OpenCone.apex : OpenCone Λ)).union (finite_iUnion (ι := s₀)
    (f := fun σ => {a | B a = m ∧ ∃ c, 0 < c ∧ a = OpenCone.mk c (ver σ)}) fun σ =>
      Subsingleton.finite ?_))).union (finite_iUnion (ι := J × ℤˣ) (f := fun i =>
        {a | B a = m ∧ ∃ (c : ℝ≥0) (l : labels (C i.1).sides (Q i.1) δ), 0 < c ∧
          0 ≤ ((i.2 : ℤ) : ℝ) * (l : ℝ) ∧ a = OpenCone.mk c (lab i.1 l)})
          fun i => Subsingleton.finite ?_)).subset fun a ha => ?_
  · rintro _ ⟨h₁, c, hc0, rfl⟩ _ ⟨h₂, c', hc0', rfl⟩
    have h₃ := tendsto_nhds_unique (hB _) (h.tendsto_rayQuotient_ver hc hγ hΨ₀ hΨ₁ hp hu hc0 σ)
    have h₄ := tendsto_nhds_unique (hB _) (h.tendsto_rayQuotient_ver hc hγ hΨ₀ hΨ₁ hp hu hc0' σ)
    have h₅ := congrArg Prod.fst (h₃.symm.trans ((h₁.trans h₂.symm).trans h₄))
    exact congrArg (OpenCone.mk · (ver σ)) (NNReal.coe_injective (mul_left_cancel₀ (by simp) h₅))
  · obtain ⟨j, ε⟩ := i
    rintro _ ⟨h₁, c, l, hc0, hε, rfl⟩ _ ⟨h₂, c', l', hc0', hε', rfl⟩
    obtain ⟨h₃, h₄⟩ : (c : ℝ) * speed (Q j) l = c' * speed (Q j) l' ∧ l = l' := by
      have hinj := (hc.isCover.isFoldChart j).isBoxChart.injOn
      by_cases hεQ : ε ∈ Q j
      · obtain ⟨σ, -, hσ⟩ := (hc.isPolar j).exists_side (hc.isCover.isFoldChart j) hεQ
        have h₃ := tendsto_nhds_unique (hB _) (h.tendsto_of_mem hc hΨ₁ hu hc0 l hε hεQ hσ)
        have h₄ := tendsto_nhds_unique (hB _) (h.tendsto_of_mem hc hΨ₁ hu hc0' l' hε' hεQ hσ)
        have h₅ := h₃.symm.trans ((h₁.trans h₂.symm).trans h₄)
        simp only [Prod.mk.injEq] at h₅
        obtain ⟨h₅, h₆, -⟩ := h₅
        have h₇ := (mul_pos (NNReal.coe_pos.2 hc0') (speed_pos (Q j) l')).ne'
        rw [h₆] at h₅
        have h₈ := mul_left_cancel₀ (by simp) (mul_right_cancel₀ h₇ h₅)
        rw [abs_eq_of_nonneg hε, abs_eq_of_nonneg hε'] at h₈
        exact ⟨h₆, Subtype.ext (mul_left_cancel₀ (by simp) h₈)⟩
      · obtain ⟨h₃, h₄⟩ := h.tendsto_of_notMem (γ := γ) hc hΨ₁ hu hc0 l hε hεQ
        obtain ⟨h₅, h₆⟩ := h.tendsto_of_notMem (γ := γ) hc hΨ₁ hu hc0' l' hε' hεQ
        have h₇ := (tendsto_nhds_unique (hB _) h₄).symm.trans ((h₁.trans h₂.symm).trans
          (tendsto_nhds_unique (hB _) h₆))
        simp only [Prod.mk.injEq, true_and] at h₇
        obtain ⟨h₇, h₈⟩ := h₇
        have h₉ := (mul_pos (NNReal.coe_pos.2 hc0') (speed_pos (Q j) l')).ne'
        rw [h₇] at h₈
        exact ⟨h₇, Subtype.ext (congrArg Prod.snd (hinj h₃ h₅ (smul_right_injective V h₉ h₈) :))⟩
    subst h₄
    exact congrArg (OpenCone.mk · (lab j l))
      (NNReal.coe_injective (mul_right_cancel₀ (speed_pos _ _).ne' h₃))
  · rcases OpenCone.eq_apex_or_eq_mk a with rfl | ⟨c, x, hc0, rfl⟩
    · exact .inl (.inl rfl)
    rcases h.eq_lab_or_ver x with ⟨j, l, rfl⟩ | ⟨σ, rfl⟩
    · obtain ⟨ε, hε⟩ := exists_nonneg (l : ℝ)
      exact .inr (mem_iUnion.2 ⟨(j, ε), ha, c, l, hc0, hε, rfl⟩)
    · exact .inl (.inr (mem_iUnion.2 ⟨σ, ha, c, hc0, rfl⟩))

/-- **Radial derivatives at a wall.**  Let an open mapping cylinder be mapped to a normed space by
`x ↦ (x, 0, 0)` on `X₀` and `(y, t) ↦ (p y, t, t y)` on the rest.  In the parametrisation by the
basic at a wall this map has radial derivatives, and they take each value finitely often. -/
theorem IsRays.exists_hasRadialDeriv [CompactSpace Λ]
    (h : IsRays i₀ i₁ s₀ c₀ C Q S δ η κ lab ver)
    (hc : IsPolarCover X₀ A₀ U A p s₀ δ₀ c₀ φ₀ C Q S δ η)
    (hp : ∀ K ⊆ X₀, IsCompact K → IsCompact (U ∩ p ⁻¹' K))
    (hγ : ∀ u, ‖u‖ < η → ∃ h, γ u = i₀ ⟨c₀ (u, 0), h⟩) {Φ : T → V' × ℝ × V}
    (hΦ₀ : ∀ x, Φ (i₀ x) = (x.1, 0, 0))
    (hΦ₁ : ∀ z, Φ (i₁ z) = (p z.1.1, z.1.2, z.1.2 • z.1.1)) :
    ∃ D : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) × OpenCone Λ → V' × ℝ × V,
      HasRadialDeriv (basicPart n Λ η) (Φ ∘ wallBasic η γ κ) D ∧
        ∀ u, ‖u‖ < η → ∀ m, {w | D u w = m}.Finite := by
  have hbox := hc.isCover.isBoxChart
  let Ψ (τ : T) : ℝ × ℝ × V := ((φ₀ (Φ τ).1).2, (Φ τ).2)
  have hΨ₀ : ∀ z ∈ sideBox _ s₀ δ₀, ∀ h, Ψ (i₀ ⟨c₀ z, h⟩) = (z.2, 0, 0) := fun z hz h => by
    simp only [Ψ, hΦ₀, hbox.left_inv z hz]
  have hΨ₁ : ∀ x, ∀ z ∈ sideBox _ s₀ δ₀, p x.1.1 = c₀ z →
      Ψ (i₁ x) = (z.2, x.1.2, x.1.2 • x.1.1) := fun x z hz h => by
    simp only [Ψ, hΦ₁, h, hbox.left_inv z hz]
  have hΦ (z : EuclideanSpace ℝ (Fin n) × OpenCone Λ) (hz : z ∈ basicPart n Λ η) :
      (Φ (wallBasic η γ κ z)).1 = c₀ (z.1, (Ψ (wallBasic η γ κ z)).1) := by
    suffices ∃ a, (z.1, a) ∈ sideBox _ s₀ δ₀ ∧ (Φ (wallBasic η γ κ z)).1 = c₀ (z.1, a) by
      obtain ⟨a, h₁, h₂⟩ := this
      simp only [Ψ, h₂, hbox.left_inv _ h₁]
    obtain ⟨u, a⟩ := z
    rcases OpenCone.eq_apex_or_eq_mk a with rfl | ⟨c, x, hc0, rfl⟩
    · obtain ⟨h', e⟩ := hγ u hz.1
      exact ⟨0, hc.zero_mem_sideBox hz.1, by rw [wallBasic_apex, e, hΦ₀]⟩
    rcases h.eq_lab_or_ver x with ⟨j, l, rfl⟩ | ⟨σ, rfl⟩
    · obtain ⟨h', e⟩ := h.wallBasic_lab (γ := γ) hz.1 hc0 hz.2 j l
      obtain ⟨r, h₁, h₂, -⟩ := (hc.isPolar j).ray_eq l.2 hz.1 (NNReal.coe_pos.2 hc0) hz.2
      have h₃ := (hc.isCover.isFoldChart j).map_eq _ h₁
      exact ⟨_, h₃.1, by rw [e, hΦ₁, ← h₃.2]; exact congrArg (fun y => p y.1) h₂⟩
    · obtain ⟨h', e⟩ := h.wallBasic_ver (γ := γ) hz.1 hc0 hz.2 σ
      exact ⟨_, hc.mem_sideBox (c := (c : ℝ)) hz.1 σ.2 c.2 hz.2, by rw [e, hΦ₀]⟩
  choose! B hB hBs hBf using fun u hu =>
    h.exists_tendsto_rayQuotient (γ := γ) (u := u) hc hγ hΨ₀ hΨ₁ hp hu
  let D (u : EuclideanSpace ℝ (Fin n)) (w : EuclideanSpace ℝ (Fin n) × OpenCone Λ) : V' × ℝ × V :=
    (fderiv ℝ c₀ (u, 0) (w.1, (B u w.2).1), (B u w.2).2)
  refine ⟨D, fun x hx => ?_, fun u hu m => ?_⟩
  · rw [nhdsWithin_quotientDomain isOpen_basicPart hx]
    have hm : Tendsto (fun q : ℝ≥0 × (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ×
        OpenCone Λ => (q.1, q.2.1.1 + (q.1 : ℝ) • q.2.1.2, q.2.2)) (𝓝[>] 0 ×ˢ 𝓝 x)
          (𝓝[>] 0 ×ˢ 𝓝 (x.1.1, x.2)) := by
      refine tendsto_fst.prodMk (Tendsto.mono_left ?_ ((Filter.prod_mono nhdsWithin_le_nhds
        le_rfl).trans_eq nhds_prod_eq.symm))
      have : Continuous fun q : ℝ≥0 × (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ×
        OpenCone Λ => (q.2.1.1 + (q.1 : ℝ) • q.2.1.2, q.2.2) := by fun_prop
      exact this.tendsto' _ _ (by simp)
    have h₁ := (hB x.1.1 hx.1 x.2).comp hm
    have h₂ := tendsto_smul_sub_smul (Y := PEmpty) ((hbox.contDiffOn.contDiffAt
      ((isOpen_thinBox δ₀ δ₀).mem_nhds (hc.zero_mem_sideBox hx.1).1)).hasStrictFDerivAt (by simp))
        univ (x.1.2, (B x.1.1 x.2).1) OpenCone.apex
    have h₃ : Tendsto (fun q : ℝ≥0 × (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ×
        OpenCone Λ => (q.1, ((q.2.1.1, (0 : ℝ)), (q.2.1.2, (rayQuotient η γ κ Ψ
          (q.1, q.2.1.1 + (q.1 : ℝ) • q.2.1.2, q.2.2)).1)), (OpenCone.apex : OpenCone PEmpty.{1})))
        (𝓝[>] 0 ×ˢ 𝓝 x) (𝓝[quotientDomain univ] (0, (((x.1.1, 0), (x.1.2, (B x.1.1 x.2).1)),
          OpenCone.apex))) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, (tendsto_fst.eventually self_mem_nhdsWithin).mono
        fun q hq => ⟨hq, trivial, trivial⟩⟩
      exact (tendsto_fst.mono_right nhdsWithin_le_nhds).prodMk_nhds
        (((((continuous_fst.fst.tendsto x).comp tendsto_snd).prodMk_nhds
          tendsto_const_nhds).prodMk_nhds (((continuous_fst.snd.tendsto x).comp
            tendsto_snd).prodMk_nhds h₁.fst_nhds)).prodMk_nhds tendsto_const_nhds)
    refine ((h₂.comp h₃).prodMk_nhds h₁.snd_nhds).congr' ?_
    have h₄ := self_mem_nhdsWithin (s := quotientDomain (basicPart n Λ η)) (a := (0, x))
    rw [nhdsWithin_quotientDomain isOpen_basicPart hx] at h₄
    filter_upwards [h₄] with q ⟨h₅, h₆, h₇⟩
    have h₈ : (q.1 : ℝ) ≠ 0 := (NNReal.coe_pos.2 h₅).ne'
    have h₉ : Φ (wallBasic η γ κ (q.2.1.1, OpenCone.apex)) = (c₀ (q.2.1.1, 0), 0, 0) := by
      obtain ⟨h', e⟩ := hγ _ h₆.1
      rw [wallBasic_apex, e, hΦ₀]
    have h₁₀ := hΦ _ h₇
    have h₁₁ : (q.2.1.1, (0 : ℝ)) + (q.1 : ℝ) • (q.2.1.2, (rayQuotient η γ κ Ψ
        (q.1, q.2.1.1 + (q.1 : ℝ) • q.2.1.2, q.2.2)).1) =
          ((coneRay q).1, (Ψ (wallBasic η γ κ (coneRay q))).1) :=
      Prod.ext rfl ((zero_add _).trans (mul_inv_cancel_left₀ h₈ _))
    simp only [Function.comp_apply, h₉, h₁₁, ← h₁₀]
    refine Prod.ext rfl ?_
    change (q.1 : ℝ)⁻¹ • (Φ _).2 = (q.1 : ℝ)⁻¹ • ((Φ _).2 - 0)
    rw [sub_zero]
    rfl
  · rcases eq_empty_or_nonempty {w | D u w = m} with h₀ | ⟨w₀, rfl⟩
    · exact h₀ ▸ finite_empty
    refine ((finite_singleton w₀.1).prod (hBf u hu (B u w₀.2))).subset
      fun w (hw : D u w = D u w₀) => ?_
    have h₁ := hbox.injOn_fderiv (hu.trans (hc.lt.trans_le hc.isCover.le)) (hBs u hu w.2)
      (hBs u hu w₀.2) (congrArg Prod.fst hw)
    exact ⟨(congrArg Prod.fst h₁ :), Prod.ext (congrArg Prod.snd h₁ :) (congrArg Prod.snd hw :)⟩

end Rays

end Topology.Fold

end
