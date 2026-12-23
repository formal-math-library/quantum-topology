/-
The product box around the crossing of two forward maps to the circle.
-/
import Canon.Lemmas.CircleFibration.RegularFibre
import Canon.Lemmas.CircleFibration.PeriodicLift

/-!
# The box around a transverse crossing

Two maps to the circle that are forward along one field and transverse at their common level, the
boundary included, have near it two fields that turn one of them at unit speed and fix the other.
Their flows make the part where both arguments are small a product of the common level and a
square.

## Main results

* `Circle.isOpen_setOf_abs_arg_lt`, `Circle.isClosed_setOf_abs_arg_le`
* `Circle.exists_crossing_box`
-/

open scoped Topology Manifold ContDiff Real
open Set Filter Metric

namespace Circle

/-- The arcs around `1` as images of intervals. -/
theorem setOf_arg_mem_eq_image {s : Set ℝ} (hs : s ⊆ Ioc (-π) π) :
    {z : Circle | Complex.arg z ∈ s} = Circle.exp '' s :=
  Set.ext fun z => ⟨fun h => ⟨_, h, exp_arg z⟩, fun ⟨t, ht, h⟩ => by
    subst h
    rwa [mem_ofPred_eq, arg_exp (hs ht).1 (hs ht).2]⟩

/-- An open arc around `1` is open. -/
theorem isOpen_setOf_abs_arg_lt {c : ℝ} (hc : c ≤ π) :
    IsOpen {z : Circle | |Complex.arg z| < c} := by
  have h := setOf_arg_mem_eq_image (s := Ioo (-c) c) fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  simp only [mem_Ioo, ← abs_lt] at h
  exact h ▸ Circle.isCoveringMap_exp.isLocalHomeomorph.isOpenMap _ isOpen_Ioo

/-- A closed arc around `1` is closed. -/
theorem isClosed_setOf_abs_arg_le {c : ℝ} (hc : c < π) :
    IsClosed {z : Circle | |Complex.arg z| ≤ c} := by
  have h := setOf_arg_mem_eq_image (s := Icc (-c) c) fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  simp only [mem_Icc, ← abs_le] at h
  exact h ▸ (isCompact_Icc.image Circle.exp.continuous).isClosed

variable {N : Type} [TopologicalSpace N] [T2Space N] [CompactSpace N]
  [ChartedSpace (EuclideanHalfSpace 3) N] [IsManifold (𝓡∂ 3) ∞ N] {a b : N → Circle}

/-- Near the common level of two transverse forward maps, two fields tangent to the boundary turn
one of the maps at unit speed and fix the other. -/
theorem exists_crossing_fields (ha : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℂ) ∞ fun y => (a y : ℂ))
    (hb : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℂ) ∞ fun y => (b y : ℂ))
    {v : (x : N) → TangentSpace (𝓡∂ 3) x}
    (hv : ContMDiff (𝓡∂ 3) (𝓡∂ 3).tangent ∞ (fun x => (⟨x, v x⟩ : TangentBundle (𝓡∂ 3) N)))
    (htan : ∀ x, (𝓡∂ 3).IsBoundaryPoint x → @id (EuclideanSpace ℝ (Fin 3)) (v x) 0 = 0)
    (hvb : ∀ x, 0 < angularSpeed (𝓡∂ 3) b x (v x))
    (hK : ∀ x, a x = 1 → b x = 1 → ∃ X : EuclideanSpace ℝ (Fin 3),
      ((𝓡∂ 3).IsBoundaryPoint x → X 0 = 0) ∧ angularSpeed (𝓡∂ 3) b x X = 0 ∧
        angularSpeed (𝓡∂ 3) a x X ≠ 0) :
    ∃ (u w : (x : N) → TangentSpace (𝓡∂ 3) x) (O : Set N),
      ContMDiff (𝓡∂ 3) (𝓡∂ 3).tangent 1 (fun x => (⟨x, u x⟩ : TangentBundle (𝓡∂ 3) N)) ∧
      ContMDiff (𝓡∂ 3) (𝓡∂ 3).tangent 1 (fun x => (⟨x, w x⟩ : TangentBundle (𝓡∂ 3) N)) ∧
      (∀ x, (𝓡∂ 3).IsBoundaryPoint x → @id (EuclideanSpace ℝ (Fin 3)) (u x) 0 = 0) ∧
      (∀ x, (𝓡∂ 3).IsBoundaryPoint x → @id (EuclideanSpace ℝ (Fin 3)) (w x) 0 = 0) ∧
      IsOpen O ∧ {x | a x = 1 ∧ b x = 1} ⊆ O ∧ ∀ x ∈ O,
        angularSpeed (𝓡∂ 3) a x (u x) = 1 ∧ angularSpeed (𝓡∂ 3) b x (u x) = 0 ∧
        angularSpeed (𝓡∂ 3) a x (w x) = 0 ∧ angularSpeed (𝓡∂ 3) b x (w x) = 1 := by
  have hadd : ∀ (g : N → Circle) (x : N) (X Y : EuclideanSpace ℝ (Fin 3)),
      angularSpeed (𝓡∂ 3) g x (X + Y) =
        angularSpeed (𝓡∂ 3) g x X + angularSpeed (𝓡∂ 3) g x Y := fun g x X Y => by
    simp only [angularSpeed, map_add]; ring
  have hsa : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ fun x => angularSpeed (𝓡∂ 3) a x (v x) :=
    contMDiff_angularSpeed ha hv
  have hsb : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ fun x => angularSpeed (𝓡∂ 3) b x (v x) :=
    contMDiff_angularSpeed hb hv
  have hac : Continuous a := continuous_induced_rng.2 ha.continuous
  have hbc : Continuous b := continuous_induced_rng.2 hb.continuous
  have hA : IsClosed {x | a x = 1 ∧ b x = 1} :=
    (isClosed_eq hac continuous_const).inter (isClosed_eq hbc continuous_const)
  -- the determinant of `(v, X)` in the two speeds
  obtain ⟨U, hU, hUtan, hUpos⟩ := exists_field_pos_on (W := N)
    (ℓ := fun x X => angularSpeed (𝓡∂ 3) b x (v x) * angularSpeed (𝓡∂ 3) a x X -
      angularSpeed (𝓡∂ 3) a x (v x) * angularSpeed (𝓡∂ 3) b x X)
    (fun x => ⟨fun X Y => by simp only [hadd]; ring,
      fun c X => by simp only [angularSpeed_smul, smul_eq_mul]; ring⟩)
    (fun V σ hV hσ => (hsb.continuous.continuousOn.mul (continuousOn_angularSpeed ha hV hσ)).sub
      (hsa.continuous.continuousOn.mul (continuousOn_angularSpeed hb hV hσ))) hA fun x hx => by
    obtain ⟨X, hX0, hXb, hXa⟩ := hK x hx.1 hx.2
    rcases hXa.lt_or_gt with h | h
    · refine ⟨-X, fun hbd => by simp [hX0 hbd], ?_⟩
      rw [show -X = (-1 : ℝ) • X by simp, angularSpeed_smul, angularSpeed_smul, hXb]
      nlinarith [hvb x]
    · exact ⟨X, hX0, by rw [hXb]; nlinarith [hvb x]⟩
  have hsaU : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ fun x => angularSpeed (𝓡∂ 3) a x (U x) :=
    contMDiff_angularSpeed ha hU
  have hsbU : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ fun x => angularSpeed (𝓡∂ 3) b x (U x) :=
    contMDiff_angularSpeed hb hU
  let Δ : N → ℝ := fun x => angularSpeed (𝓡∂ 3) b x (v x) * angularSpeed (𝓡∂ 3) a x (U x) -
    angularSpeed (𝓡∂ 3) a x (v x) * angularSpeed (𝓡∂ 3) b x (U x)
  have hΔ : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ Δ := (hsb.mul hsaU).sub (hsa.mul hsbU)
  obtain ⟨χ, hχ0, hχ1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (n := ⊤) (𝓡∂ 3)
    (isClosed_le hΔ.continuous continuous_const : IsClosed {x | Δ x ≤ 0}) hA
    (disjoint_left.2 fun x hx hxK => (hUpos x hxK).not_ge hx)
  have hc : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ fun x => χ x * (Δ x)⁻¹ := fun x => by
    by_cases hx : Δ x ≤ 0
    · refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [(eventually_nhdsSet_iff_forall.1 hχ0) x hx] with y hy
      rw [hy, zero_mul]
    · exact χ.contMDiff.contMDiffAt.mul ((hΔ x).inv₀ (not_le.1 hx).ne')
  let p : N → ℝ := fun x => χ x * (Δ x)⁻¹ * angularSpeed (𝓡∂ 3) b x (v x)
  let q : N → ℝ := fun x => -(χ x * (Δ x)⁻¹ * angularSpeed (𝓡∂ 3) b x (U x))
  let u : (x : N) → TangentSpace (𝓡∂ 3) x := fun x => p x • U x + q x • v x
  have hu : ContMDiff (𝓡∂ 3) (𝓡∂ 3).tangent ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡∂ 3) N)) :=
    ((hc.mul hsb).smul_section hU).add_section (((hc.mul hsbU).neg).smul_section hv)
  let k : N → ℝ := fun x => (angularSpeed (𝓡∂ 3) b x (v x))⁻¹
  let l : N → ℝ := fun x => -((angularSpeed (𝓡∂ 3) b x (v x))⁻¹ * angularSpeed (𝓡∂ 3) a x (v x))
  let w : (x : N) → TangentSpace (𝓡∂ 3) x := fun x => k x • v x + l x • u x
  have hk : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ k := hsb.inv₀ fun x => (hvb x).ne'
  have hw : ContMDiff (𝓡∂ 3) (𝓡∂ 3).tangent ∞
      (fun x => (⟨x, w x⟩ : TangentBundle (𝓡∂ 3) N)) :=
    (hk.smul_section hv).add_section (((hk.mul hsa).neg).smul_section hu)
  have hcomb : ∀ (r s : ℝ) (X Y : EuclideanSpace ℝ (Fin 3)), X 0 = 0 → Y 0 = 0 →
      (r • X + s • Y) 0 = 0 := fun r s X Y hX hY => by simp [hX, hY]
  have hutan : ∀ x, (𝓡∂ 3).IsBoundaryPoint x →
      @id (EuclideanSpace ℝ (Fin 3)) (u x) 0 = 0 := fun x hx =>
    hcomb (p x) (q x) (U x) (v x) (hUtan x hx) (htan x hx)
  obtain ⟨O, hO, hKO, hO1⟩ := mem_nhdsSet_iff_exists.1 hχ1
  refine ⟨u, w, O ∩ {x | 0 < Δ x}, hu.of_le (by simp), hw.of_le (by simp), hutan,
    fun x hx => hcomb (k x) (l x) (v x) (u x) (htan x hx) (hutan x hx),
    hO.inter (isOpen_lt continuous_const hΔ.continuous), fun x hx => ⟨hKO hx, hUpos x hx⟩,
    fun x hx => ?_⟩
  have hχ : χ x = 1 := hO1 hx.1
  have hΔ0 : Δ x ≠ 0 := hx.2.ne'
  have hexp : ∀ (g : N → Circle) (r s : ℝ) (X Y : EuclideanSpace ℝ (Fin 3)),
      angularSpeed (𝓡∂ 3) g x (r • X + s • Y) =
        r * angularSpeed (𝓡∂ 3) g x X + s * angularSpeed (𝓡∂ 3) g x Y := fun g r s X Y => by
    rw [hadd, angularSpeed_smul, angularSpeed_smul]
  have h1 : angularSpeed (𝓡∂ 3) a x (u x) = 1 := by
    refine (hexp a (p x) (q x) (U x) (v x)).trans ?_
    have e : p x * angularSpeed (𝓡∂ 3) a x (U x) + q x * angularSpeed (𝓡∂ 3) a x (v x) =
        χ x * ((Δ x)⁻¹ * Δ x) := by simp only [p, q, Δ]; ring
    exact e.trans (by rw [hχ, inv_mul_cancel₀ hΔ0, one_mul])
  have h2 : angularSpeed (𝓡∂ 3) b x (u x) = 0 :=
    (hexp b (p x) (q x) (U x) (v x)).trans (by simp only [p, q]; ring)
  refine ⟨h1, h2, (hexp a (k x) (l x) (v x) (u x)).trans ?_,
    (hexp b (k x) (l x) (v x) (u x)).trans ?_⟩
  · erw [h1]; simp only [k, l]; ring
  · erw [h2]; simp only [k, mul_zero, add_zero]
    exact inv_mul_cancel₀ (hvb x).ne'

/-- **The box.**  For small `r` the points where the arguments of both maps are less than `2 π r`
form a product of the common level and the square. -/
theorem exists_crossing_box (ha : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℂ) ∞ fun y => (a y : ℂ))
    (hb : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℂ) ∞ fun y => (b y : ℂ))
    {v : (x : N) → TangentSpace (𝓡∂ 3) x}
    (hv : ContMDiff (𝓡∂ 3) (𝓡∂ 3).tangent ∞ (fun x => (⟨x, v x⟩ : TangentBundle (𝓡∂ 3) N)))
    (htan : ∀ x, (𝓡∂ 3).IsBoundaryPoint x → @id (EuclideanSpace ℝ (Fin 3)) (v x) 0 = 0)
    (hvb : ∀ x, 0 < angularSpeed (𝓡∂ 3) b x (v x))
    (hK : ∀ x, a x = 1 → b x = 1 → ∃ X : EuclideanSpace ℝ (Fin 3),
      ((𝓡∂ 3).IsBoundaryPoint x → X 0 = 0) ∧ angularSpeed (𝓡∂ 3) b x X = 0 ∧
        angularSpeed (𝓡∂ 3) a x X ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 / 4 ∧
      ∃ e : {x | ‖(Complex.arg (a x) / (2 * π), -Complex.arg (b x) / (2 * π))‖ < r} ≃ₜ
          {x | a x = 1 ∧ b x = 1} × ball (0 : ℝ × ℝ) r,
        ∀ x, ((e x).2 : ℝ × ℝ) =
          (Complex.arg (a x) / (2 * π), -Complex.arg (b x) / (2 * π)) := by
  obtain ⟨u, w, O, hu, hw, hutan, hwtan, hO, hKO, hOs⟩ :=
    exists_crossing_fields ha hb hv htan hvb hK
  obtain ⟨Θ, hΘc, hΘ0, hΘ, hΘadd⟩ := Manifold.exists_continuous_flow_of_tangent hu hutan
  obtain ⟨Ψ, hΨc, hΨ0, hΨ, hΨadd⟩ := Manifold.exists_continuous_flow_of_tangent hw hwtan
  have hΘ' : Continuous fun p : ℝ × N => Θ p.1 p.2 := hΘc
  have hΨ' : Continuous fun p : ℝ × N => Ψ p.1 p.2 := hΨc
  have hac : Continuous a := continuous_induced_rng.2 ha.continuous
  have hbc : Continuous b := continuous_induced_rng.2 hb.continuous
  have hKc : IsCompact {x | a x = 1 ∧ b x = 1} :=
    ((isClosed_eq hac continuous_const).inter (isClosed_eq hbc continuous_const)).isCompact
  -- a time during which both flows stay in `O`, in either order
  have hboth : (Continuous fun p : (ℝ × ℝ) × N => Θ p.1.1 (Ψ p.1.2 p.2)) ∧
      Continuous fun p : (ℝ × ℝ) × N => Ψ p.1.2 (Θ p.1.1 p.2) := by
    exact ⟨hΘ'.comp ((continuous_fst.comp continuous_fst).prodMk
        (hΨ'.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd))),
      hΨ'.comp ((continuous_snd.comp continuous_fst).prodMk
        (hΘ'.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)))⟩
  obtain ⟨T, O', hT, hO', h0T, hKO', hsub⟩ := generalized_tube_lemma
    (isCompact_singleton (x := ((0 : ℝ), (0 : ℝ)))) hKc
    (((hO.preimage hboth.1).inter (hO.preimage hboth.2))) fun p hp => by
      obtain ⟨⟨s, t⟩, x⟩ := p
      obtain ⟨h1, h2⟩ := hp
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (show ((s, t) : ℝ × ℝ) = (0, 0) from h1)
      simp only [mem_inter_iff, mem_preimage, hΘ0, hΨ0, and_self]
      exact hKO h2
  obtain ⟨ε, hε, hεT⟩ := Metric.isOpen_iff.1 hT (0, 0) (h0T rfl)
  set η : ℝ := min ε 1 with hη
  have hη0 : 0 < η := lt_min hε one_pos
  have hstay : ∀ x ∈ O', ∀ s ∈ Ioo (-η) η, ∀ t ∈ Ioo (-η) η,
      Θ s (Ψ t x) ∈ O ∧ Ψ t (Θ s x) ∈ O := fun x hx s hs t ht =>
    hsub (show ((s, t), x) ∈ T ×ˢ O' from ⟨hεT (by
      rw [mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero,
        abs_lt, abs_lt]
      exact ⟨⟨by linarith [hs.1, min_le_left ε 1], by linarith [hs.2, min_le_left ε 1]⟩,
        by linarith [ht.1, min_le_left ε 1], by linarith [ht.2, min_le_left ε 1]⟩), hx⟩)
  have h0η : (0 : ℝ) ∈ Ioo (-η) η := ⟨by linarith, hη0⟩
  -- along the flows the maps turn as prescribed
  have hab : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℂ) 1 fun y => ((a y * b y : Circle) : ℂ) :=
    (contMDiff_mul ha hb).of_le (by simp)
  have hmul : ∀ y X, angularSpeed (𝓡∂ 3) (fun y => a y * b y) y X =
      angularSpeed (𝓡∂ 3) a y X + angularSpeed (𝓡∂ 3) b y X := fun y X =>
    angularSpeed_mul (ha.of_le (by simp)) (hb.of_le (by simp)) X
  have hturnΘ : ∀ {y : N}, (∀ τ ∈ Ioo (-η) η, Θ τ y ∈ O) → ∀ s ∈ Ioo (-η) η,
      a (Θ s y) = Circle.exp s * a y ∧ b (Θ s y) = b y := fun {y} h s hs => by
    have e1 := apply_eq_exp_mul_of_angularSpeed_eq_one_on (ha.of_le (by simp)) (hΘ y) isOpen_Ioo
      isPreconnected_Ioo (fun τ hτ => (hOs _ (h τ hτ)).1) h0η hs
    have e2 := apply_eq_exp_mul_of_angularSpeed_eq_one_on hab (hΘ y) isOpen_Ioo
      isPreconnected_Ioo (fun τ hτ => by
        refine (hmul _ _).trans ?_; erw [(hOs _ (h τ hτ)).1, (hOs _ (h τ hτ)).2.1]; norm_num) h0η hs
    rw [hΘ0] at e1 e2
    exact ⟨e1, mul_left_cancel (a := Circle.exp s * a y) (by rw [← e1, e2, e1, mul_assoc])⟩
  have hturnΨ : ∀ {y : N}, (∀ τ ∈ Ioo (-η) η, Ψ τ y ∈ O) → ∀ s ∈ Ioo (-η) η,
      a (Ψ s y) = a y ∧ b (Ψ s y) = Circle.exp s * b y := fun {y} h s hs => by
    have e1 := apply_eq_exp_mul_of_angularSpeed_eq_one_on (hb.of_le (by simp)) (hΨ y) isOpen_Ioo
      isPreconnected_Ioo (fun τ hτ => (hOs _ (h τ hτ)).2.2.2) h0η hs
    have e2 := apply_eq_exp_mul_of_angularSpeed_eq_one_on hab (hΨ y) isOpen_Ioo
      isPreconnected_Ioo (fun τ hτ => by
        refine (hmul _ _).trans ?_
        erw [(hOs _ (h τ hτ)).2.2.1, (hOs _ (h τ hτ)).2.2.2]; norm_num) h0η hs
    rw [hΨ0] at e1 e2
    exact ⟨mul_right_cancel (b := Circle.exp s * b y)
      (by rw [← e1, e2, e1, ← mul_assoc, ← mul_assoc, mul_comm (a y)]), e1⟩
  have hΘΨ : ∀ x ∈ O', ∀ s ∈ Ioo (-η) η, ∀ t ∈ Ioo (-η) η,
      a (Θ s (Ψ t x)) = Circle.exp s * a x ∧ b (Θ s (Ψ t x)) = Circle.exp t * b x := by
    intro x hx s hs t ht
    obtain ⟨e1, e2⟩ := hturnΨ (y := x) (fun τ hτ => by
      simpa [hΘ0] using (hstay x hx 0 h0η τ hτ).1) t ht
    obtain ⟨e3, e4⟩ := hturnΘ (y := Ψ t x) (fun τ hτ => (hstay x hx τ hτ t ht).1) s hs
    exact ⟨e3.trans (by rw [e1]), e4.trans e2⟩
  have hΨΘ : ∀ x ∈ O', ∀ s ∈ Ioo (-η) η, ∀ t ∈ Ioo (-η) η,
      a (Ψ t (Θ s x)) = Circle.exp s * a x ∧ b (Ψ t (Θ s x)) = Circle.exp t * b x := by
    intro x hx s hs t ht
    obtain ⟨e1, e2⟩ := hturnΘ (y := x) (fun τ hτ => by
      simpa [hΨ0] using (hstay x hx τ hτ 0 h0η).1) s hs
    obtain ⟨e3, e4⟩ := hturnΨ (y := Θ s x) (fun τ hτ => (hstay x hx s hs τ hτ).2) t ht
    exact ⟨e3.trans e1, e4.trans (by rw [e2])⟩
  -- small arguments are only taken near the common level
  have hclosed : IsClosed ((fun x => (a x, b x)) '' O'ᶜ) :=
    (hO'.isClosed_compl.isCompact.image (hac.prodMk hbc)).isClosed
  have h11 : ((1 : Circle), (1 : Circle)) ∉ (fun x => (a x, b x)) '' O'ᶜ := fun ⟨x, hx, h⟩ =>
    hx (hKO' (Prod.ext_iff.1 h))
  obtain ⟨δ, hδ, hδO⟩ := Metric.isOpen_iff.1
    (hclosed.isOpen_compl.preimage ((Circle.exp.continuous.comp continuous_fst).prodMk
      (Circle.exp.continuous.comp continuous_snd))) ((0 : ℝ), (0 : ℝ)) (by simpa using h11)
  set r : ℝ := min (min δ η) 1 / (4 * π) with hr
  have hr0 : 0 < r := div_pos (lt_min (lt_min hδ hη0) one_pos) (by positivity)
  have h2πr : 2 * π * r < δ ∧ 2 * π * r < η ∧ 2 * π * r < π := by
    have e : 2 * π * r = min (min δ η) 1 / 2 := by rw [hr]; field_simp; ring
    rw [e]
    have := min_le_left (min δ η) 1
    have := min_le_right (min δ η) 1
    have := min_le_left δ η
    have := min_le_right δ η
    have := Real.two_le_pi
    refine ⟨?_, ?_, ?_⟩ <;> linarith
  have hr4 : r ≤ 1 / 4 := by
    rw [hr, div_le_div_iff₀ (by positivity) (by norm_num)]
    have := min_le_right (min δ η) 1
    nlinarith [Real.two_le_pi]
  let τ : N → ℝ × ℝ := fun x => (Complex.arg (a x) / (2 * π), -Complex.arg (b x) / (2 * π))
  let U₁ : Set N := {x | ‖τ x‖ < r}
  have harg : ∀ x ∈ U₁, |Complex.arg (a x)| < 2 * π * r ∧ |Complex.arg (b x)| < 2 * π * r :=
    fun x hx => by
      have h : ‖τ x‖ < r := hx
      simp only [τ, Prod.norm_def, max_lt_iff, Real.norm_eq_abs, abs_div, abs_neg,
        abs_of_pos Real.two_pi_pos, div_lt_iff₀ Real.two_pi_pos] at h
      constructor <;> linarith
  have hU₁O : U₁ ⊆ O' := fun x hx => by_contra fun hx' => by
    obtain ⟨h1, h2⟩ := harg x hx
    refine hδO (a := (Complex.arg (a x), Complex.arg (b x))) ?_
      ⟨x, hx', by simp [exp_arg]⟩
    rw [mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero]
    exact ⟨h1.trans h2πr.1, h2.trans h2πr.1⟩
  have hin : ∀ {s : ℝ}, |s| < 2 * π * r → s ∈ Ioo (-η) η ∧ -s ∈ Ioo (-η) η := fun {s} h => by
    obtain ⟨h1, h2⟩ := abs_lt.1 (h.trans h2πr.2.1)
    exact ⟨⟨h1, h2⟩, by linarith, by linarith⟩
  have hfwd : ∀ x : U₁, Θ (-Complex.arg (a x)) (Ψ (-Complex.arg (b x)) x) ∈
      {x | a x = 1 ∧ b x = 1} := fun x => by
    obtain ⟨h1, h2⟩ := harg x x.2
    obtain ⟨e1, e2⟩ := hΘΨ x (hU₁O x.2) _ (hin h1).2 _ (hin h2).2
    refine ⟨e1.trans ?_, e2.trans ?_⟩ <;> rw [Circle.exp_neg, exp_arg, inv_mul_cancel]
  have hq : ∀ q : ball (0 : ℝ × ℝ) r,
      |2 * π * q.1.1| < 2 * π * r ∧ |-(2 * π * q.1.2)| < 2 * π * r := fun q => by
    have h := mem_ball_zero_iff.1 q.2
    rw [Prod.norm_def, max_lt_iff, Real.norm_eq_abs, Real.norm_eq_abs] at h
    simp only [abs_neg, abs_mul, abs_of_pos Real.two_pi_pos]
    exact ⟨mul_lt_mul_of_pos_left h.1 (by positivity), mul_lt_mul_of_pos_left h.2 (by positivity)⟩
  have hback : ∀ p : {x | a x = 1 ∧ b x = 1} × ball (0 : ℝ × ℝ) r,
      τ (Ψ (-(2 * π * p.2.1.2)) (Θ (2 * π * p.2.1.1) p.1)) = p.2.1 ∧
      Complex.arg (a (Ψ (-(2 * π * p.2.1.2)) (Θ (2 * π * p.2.1.1) p.1))) = 2 * π * p.2.1.1 ∧
      Complex.arg (b (Ψ (-(2 * π * p.2.1.2)) (Θ (2 * π * p.2.1.1) p.1))) = -(2 * π * p.2.1.2) :=
    fun p => by
      obtain ⟨h1, h2⟩ := hq p.2
      obtain ⟨e1, e2⟩ := hΨΘ p.1 (hKO' p.1.2) _ (hin h1).1 _ (hin h2).1
      rw [p.1.2.1, mul_one] at e1
      rw [p.1.2.2, mul_one] at e2
      have h3 := abs_lt.1 (h1.trans h2πr.2.2)
      have h4 := abs_lt.1 (h2.trans h2πr.2.2)
      have e3 : Complex.arg (a (Ψ (-(2 * π * p.2.1.2)) (Θ (2 * π * p.2.1.1) p.1))) =
          2 * π * p.2.1.1 := by rw [e1, arg_exp h3.1 h3.2.le]
      have e4 : Complex.arg (b (Ψ (-(2 * π * p.2.1.2)) (Θ (2 * π * p.2.1.1) p.1))) =
          -(2 * π * p.2.1.2) := by rw [e2, arg_exp h4.1 h4.2.le]
      refine ⟨?_, e3, e4⟩
      simp only [τ, e3, e4, neg_neg]
      exact Prod.ext (by field_simp) (by field_simp)
  have hargc : ∀ {g : N → Circle}, Continuous g → (∀ x ∈ U₁, |Complex.arg (g x)| < π) →
      Continuous fun x : U₁ => Complex.arg (g x) := fun {g} hg hlt =>
    continuous_iff_continuousAt.2 fun x => (Complex.continuousAt_arg
      (Complex.mem_slitPlane_iff_arg.2
        ⟨(abs_lt.1 (hlt x x.2)).2.ne, coe_ne_zero _⟩)).comp_of_eq
      (continuous_subtype_val.comp (hg.comp continuous_subtype_val)).continuousAt rfl
  have hA := hargc hac fun x hx => (harg x hx).1.trans h2πr.2.2
  have hB := hargc hbc fun x hx => (harg x hx).2.trans h2πr.2.2
  let e : U₁ ≃ₜ {x | a x = 1 ∧ b x = 1} × ball (0 : ℝ × ℝ) r :=
    { toFun := fun x => (⟨_, hfwd x⟩, ⟨τ x, mem_ball_zero_iff.2 x.2⟩)
      invFun := fun p => ⟨Ψ (-(2 * π * p.2.1.2)) (Θ (2 * π * p.2.1.1) p.1), by
        show ‖τ _‖ < r
        rw [(hback p).1]
        exact mem_ball_zero_iff.1 p.2.2⟩
      left_inv := fun x => Subtype.ext (by
        show Ψ (-(2 * π * (-Complex.arg (b x) / (2 * π))))
          (Θ (2 * π * (Complex.arg (a x) / (2 * π)))
            (Θ (-Complex.arg (a x)) (Ψ (-Complex.arg (b x)) x))) = x
        rw [mul_div_cancel₀ _ Real.two_pi_pos.ne', mul_div_cancel₀ _ Real.two_pi_pos.ne', neg_neg,
          ← hΘadd, add_neg_cancel, hΘ0, ← hΨadd, add_neg_cancel, hΨ0])
      right_inv := fun p => by
        obtain ⟨h1, h2, h3⟩ := hback p
        refine Prod.ext (Subtype.ext ?_) (Subtype.ext h1)
        show Θ (-Complex.arg _) (Ψ (-Complex.arg _) _) = _
        rw [h2, h3, ← hΨadd, neg_add_cancel, hΨ0, ← hΘadd, neg_add_cancel, hΘ0]
      continuous_toFun := ((hΘ'.comp (hA.neg.prodMk
          (hΨ'.comp (hB.neg.prodMk continuous_subtype_val)))).subtype_mk _).prodMk
        (((hA.div_const _).prodMk (hB.neg.div_const _)).subtype_mk _)
      continuous_invFun := by
        refine Continuous.subtype_mk ?_ _
        have h1 : Continuous fun p : {x | a x = 1 ∧ b x = 1} × ball (0 : ℝ × ℝ) r =>
            2 * π * p.2.1.1 := by fun_prop
        have h2 : Continuous fun p : {x | a x = 1 ∧ b x = 1} × ball (0 : ℝ × ℝ) r =>
            -(2 * π * p.2.1.2) := by fun_prop
        exact hΨ'.comp (h2.prodMk (hΘ'.comp
          (h1.prodMk (continuous_subtype_val.comp continuous_fst)))) }
  exact ⟨r, hr0, hr4, e, fun x => rfl⟩

end Circle
