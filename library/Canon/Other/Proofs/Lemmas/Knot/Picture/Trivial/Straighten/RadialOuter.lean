import Canon.Other.Proofs.Lemmas.Knot.Picture.Trivial.Straighten.RadialPicture

/-!
# Radial arcs up to the rim

Between the annulus of the legs and the rim nothing meets and the ends keep the order of the outer
slots, so the code over the whole disc is the one over the outer rim of the annulus; and a link
with radial arcs that is in general position outside their disc is in general position.

## Main results

* `Canon.Link.DescendingArcs.isRimList_outerEnds`, `Canon.Link.DescendingArcs.isIso_outer`;
* `Canon.Link.DescendingArcs.isGeneric_of_radial`.
-/

noncomputable section

open Set Filter Topology Real

namespace Canon.Link.DescendingArcs

variable {L : Link} {c : ℝ × ℝ} {r : ℝ} {m : ℕ} {A : L.DescendingArcs c r m} {n : ℕ}
  {σ : Fin n ≃ Fin m × Bool} {α ρ₀ ρ₁ : ℝ} {ψ φ : Fin m × Bool → ℝ} {R Θ : Fin m → ℝ → ℝ}
  {t : Fin m → ℝ} {τ : Fin n → ℝ → ℝ}

variable (A σ ψ φ) in
/-- The ends at the rim, numbered by the order of their outer slots. -/
def outerEnds (i : Fin n) : PictureEnd :=
  let e := σ ((A.legTable σ ψ φ).order 1 i)
  (L.curve (A.comp e.1) (A.endParam e), e.2)

variable (hS : IsRadialShape α ψ φ A.lo A.hi R Θ t ρ₀ ρ₁)
  (hshadow : ∀ j, ∀ s ∈ Icc (A.lo j) (A.hi j), L.shadow (A.comp j) s = radialCurve c R Θ j s)

include hS hshadow in
/-- The two ends of a radial arc are at the radius of the rim. -/
theorem radius_endParam (e : Fin m × Bool) : A.endParam e ∈ Icc (A.lo e.1) (A.hi e.1) ∧
    R e.1 (A.endParam e) = r ∧ legOf t e.1 (A.endParam e) = e := by
  obtain ⟨j, b⟩ := e
  cases b
  · have h := sqDist_eq_of_radial hshadow (left_mem_Icc.2 (A.lo_lt j).le)
    rw [A.sqDist_lo] at h
    refine ⟨left_mem_Icc.2 (A.lo_lt j).le, ((pow_left_inj₀ A.radius_pos.le
      (hS.radius_pos j _ (left_mem_Icc.2 (A.lo_lt j).le)).le two_ne_zero).1 h).symm, ?_⟩
    simp [legOf, endParam, (hS.lo_lt j).le]
  · have h := sqDist_eq_of_radial hshadow (right_mem_Icc.2 (A.lo_lt j).le)
    rw [A.sqDist_hi] at h
    refine ⟨right_mem_Icc.2 (A.lo_lt j).le, ((pow_left_inj₀ A.radius_pos.le
      (hS.radius_pos j _ (right_mem_Icc.2 (A.lo_lt j).le)).le two_ne_zero).1 h).symm, ?_⟩
    simp [legOf, endParam, hS.lt_hi j]

include hS hshadow in
/-- The ends at the rim in the order of their outer slots number it. -/
theorem isRimList_outerEnds (hρ : ρ₁ ≤ r) (hψ : Function.Injective ψ) :
    L.IsRimList c r (A.outerEnds σ ψ φ) := by
  set T := A.legTable σ ψ φ
  let e : Fin n → Fin m × Bool := fun i => σ (T.order 1 i)
  refine ⟨fun i => ⟨_, _, rfl, ?_, ?_⟩, fun i s hs => ?_,
    fun i => Θ (e i).1 (A.endParam (e i)), fun a b hab => ?_, fun a b => ?_, fun i => ?_⟩
  · show L.radialSpeed c (A.comp (e i).1) (A.endParam (e i)) ≠ 0
    rcases e i with ⟨j, _ | _⟩
    exacts [(A.speed_lo j).ne, (A.speed_hi j).ne']
  · show (e i).2 = true ↔ 0 < L.radialSpeed c (A.comp (e i).1) (A.endParam (e i))
    rcases e i with ⟨j, _ | _⟩
    · simpa [endParam] using (A.speed_lo j).le
    · simpa [endParam] using A.speed_hi j
  · obtain ⟨j, rfl, N, hN⟩ := A.cover i s (show L.sqDist c i s ≤ r ^ 2 from hs.le)
    have hend : s + N = A.lo j ∨ s + N = A.hi j := by
      by_contra! hne
      have := A.mem_open j _ ⟨lt_of_le_of_ne hN.1 (Ne.symm hne.1), lt_of_le_of_ne hN.2 hne.2⟩
      exact (show L.sqDist c (A.comp j) (s + N) < r ^ 2 from this).ne
        (by rw [sqDist, L.shadow_add_int]; exact hs)
    obtain ⟨e₀, he₁, he₂⟩ : ∃ e₀ : Fin m × Bool, e₀.1 = j ∧ A.endParam e₀ = s + N := by
      rcases hend with h | h
      exacts [⟨(j, false), rfl, h.symm⟩, ⟨(j, true), rfl, h.symm⟩]
    refine ⟨(T.order 1).symm (σ.symm e₀), ?_⟩
    simp only [outerEnds, T, Equiv.apply_symm_apply, he₁, he₂, L.curve_add_int]
  · have hlt : ψ (e a) < ψ (e b) := by
      have := T.strictMono_order (u := 1) (fun ⟨k, l, hkl, h⟩ => hkl (σ.injective (hψ
        (by simpa [T, legTable, LegTable.angle_one] using h)))) hab
      simpa [Function.comp_apply, LegTable.angle_one, T, legTable, e] using this
    obtain ⟨ha, hRa, hla⟩ := radius_endParam hS hshadow (e a)
    obtain ⟨hb, hRb, hlb⟩ := radius_endParam hS hshadow (e b)
    exact hS.outer _ _ _ ha _ hb (hRa.trans hRb.symm) (hRa.symm ▸ hρ) (by rwa [hla, hlb])
  · obtain ⟨ha, -, -⟩ := radius_endParam hS hshadow (e a)
    obtain ⟨hb, -, -⟩ := radius_endParam hS hshadow (e b)
    linarith [(hS.angle_mem _ _ ha).1, (hS.angle_mem _ _ hb).2]
  · obtain ⟨hi, hR, -⟩ := radius_endParam hS hshadow (e i)
    have := hshadow _ _ hi
    rwa [radialCurve, hR] at this

include hS hshadow in
/-- Beyond the annulus the code stays the same. -/
theorem isIso_outer (hL : L.IsGeneric) (hρ : ρ₁ < r) (hψ : Function.Injective ψ)
    (H : L.IsLegPicture c α ρ₀ ρ₁ (A.legTable σ ψ φ) (fun k => A.comp (σ k).1) τ)
    (hτ : ∀ k, ∀ u ∈ Icc (0 : ℝ) 1, τ k u ∈ Icc (A.lo (σ k).1) (A.hi (σ k).1) ∧
      legOf t (σ k).1 (τ k u) = σ k ∧ R (σ k).1 (τ k u) = ρ₀ + u * (ρ₁ - ρ₀))
    {D D' : VirtualTangleDiagram n} {point : Fin D.numCrossings → ℝ × ℝ}
    {ends : Fin D.numCrossings → Fin 4 → PictureEnd}
    {circle : Fin D.numFreeCircles → Set (EuclideanSpace ℝ (Fin 3))}
    {point' : Fin D'.numCrossings → ℝ × ℝ}
    {ends' : Fin D'.numCrossings → Fin 4 → PictureEnd}
    {circle' : Fin D'.numFreeCircles → Set (EuclideanSpace ℝ (Fin 3))} (hD : D.IsPlanar)
    (hin : L.IsTangleIn c ρ₁ D point ends (H.ends 1) circle)
    (hin' : L.IsTangleIn c r D' point' ends' (A.outerEnds σ ψ φ) circle') : D'.IsIso D := by
  set T := A.legTable σ ψ φ with hT
  have hone : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hρ₁ : 0 < ρ₁ := hS.inner_pos.trans hS.inner_lt
  have hno : ¬T.IsMeetingLevel 1 := fun ⟨k, l, hkl, h⟩ => hkl (σ.injective (hψ
    (by simpa [hT, legTable, LegTable.angle_one] using h)))
  have hrim : L.IsRimList c ρ₁ (H.ends 1) := by
    have := H.isRimList hone hno
    rwa [show Link.IsLegPicture.radiusAt ρ₀ ρ₁ 1 = ρ₁ by simp [Link.IsLegPicture.radiusAt]] at this
  refine Link.isIso_of_straight_annulus hL hρ₁ hρ hrim (isRimList_outerEnds hS hshadow hρ.le hψ)
    (fun i j s u hs he => ?_) (fun i => ?_) (fun k => ?_) hD hin hin'
  · obtain ⟨a, rfl, N, hN⟩ := A.cover i s (show L.sqDist c i s ≤ r ^ 2 from hs.1.le)
    obtain ⟨b, rfl, M, hM⟩ := A.cover j u (show L.sqDist c j u ≤ r ^ 2 from (he ▸ hs).1.le)
    have hpt : radialCurve c R Θ a (s + N) = radialCurve c R Θ b (u + M) := by
      rw [← hshadow a _ hN, ← hshadow b _ hM, L.shadow_add_int, L.shadow_add_int, he]
    by_contra hne
    obtain ⟨-, hmem, -, -⟩ := hS.meeting hψ hN hM hpt fun ⟨hab, hsu⟩ => hne (by
      subst hab
      rw [← L.curve_add_int (A.comp a) s N, hsu, L.curve_add_int])
    refine hs.2 ?_
    show L.sqDist c (A.comp a) s ≤ ρ₁ ^ 2
    rw [show L.sqDist c (A.comp a) s = R a (s + N) ^ 2 by
      rw [← sqDist_eq_of_radial hshadow hN, sqDist, sqDist, L.shadow_add_int]]
    exact pow_le_pow_left₀ (hS.radius_pos a _ hN).le hmem.2.le 2
  · by_contra! hall
    obtain ⟨j, rfl, -⟩ := A.cover i 0 (show L.sqDist c i 0 ≤ r ^ 2 from (hall 0).1.le)
    exact (show L.sqDist c (A.comp j) (A.lo j) < r ^ 2 from (hall (A.lo j)).1).ne (A.sqDist_lo j)
  · show L.Joins _ ((A.outerEnds σ ψ φ k).1, !(A.outerEnds σ ψ φ k).2) (H.ends 1 k)
    set l := T.order 1 k with hl
    obtain ⟨hend, hRend, hlend⟩ := radius_endParam hS hshadow (σ l)
    obtain ⟨hs, hls, hRs⟩ := hτ l 1 hone
    rw [one_mul, add_sub_cancel] at hRs
    set j := (σ l).1 with hj
    have hin_of : ∀ x ∈ Icc (A.lo j) (A.hi j), ρ₁ < R j x → R j x < r →
        L.shadow (A.comp j) x ∈ openRoundDisc c r \ roundDisc c ρ₁ := fun x hx h₁ h₂ => by
      have hd := sqDist_eq_of_radial hshadow hx
      exact ⟨hd.trans_lt (pow_lt_pow_left₀ h₂ (hS.radius_pos j x hx).le two_ne_zero),
        fun h => (pow_lt_pow_left₀ h₁ hρ₁.le two_ne_zero).not_ge (hd.symm.trans_le h)⟩
    have hout₁ : L.shadow (A.comp j) (τ l 1) ∉ openRoundDisc c r \ roundDisc c ρ₁ := fun h =>
      h.2 ((sqDist_eq_of_radial hshadow hs).trans_le (by rw [hRs]))
    have hout₂ : L.shadow (A.comp j) (A.endParam (σ l)) ∉ openRoundDisc c r \ roundDisc c ρ₁ :=
      fun h => ((sqDist_eq_of_radial hshadow hend).symm.trans_lt h.1).ne (by rw [hRend])
    show L.Joins _ (L.curve (A.comp j) (A.endParam (σ l)), !(σ l).2)
      (L.curve (A.comp j) (τ l 1), (σ l).2)
    have hside : decide (t j < τ l 1) = (σ l).2 := congrArg Prod.snd hls
    cases hb : (σ l).2
    · have hp : A.endParam (σ l) = A.lo j := by simp [endParam, hb, hj]
      rw [hb, decide_eq_false_iff_not, not_lt] at hside
      have hlt : A.lo j < τ l 1 := lt_of_le_of_ne hs.1 fun e =>
        (hS.lt_radius_lo j).ne (e ▸ hRs.symm)
      rw [hp] at hout₂ hRend ⊢
      refine ⟨rfl, fun _ => ⟨_, A.lo j, τ l 1 - A.lo j, sub_pos.2 hlt, rfl,
        by rw [add_sub_cancel], hout₂, by rw [add_sub_cancel]; exact hout₁,
        fun x hx => ?_⟩, fun h => by simp at h⟩
      rw [add_sub_cancel] at hx
      have hxI : x ∈ Icc (A.lo j) (A.hi j) := ⟨hx.1.le, hx.2.le.trans hs.2⟩
      refine hin_of x hxI ?_ ?_
      · rw [← hRs]
        exact hS.strictAntiOn j ⟨hxI.1, hx.2.le.trans hside⟩ ⟨hs.1, hside⟩ hx.2
      · rw [← hRend]
        exact hS.strictAntiOn j ⟨le_rfl, (hS.lo_lt j).le⟩ ⟨hxI.1, hx.2.le.trans hside⟩ hx.1
    · have hp : A.endParam (σ l) = A.hi j := by simp [endParam, hb, hj]
      rw [hb, decide_eq_true_eq] at hside
      have hlt : τ l 1 < A.hi j := lt_of_le_of_ne hs.2 fun e =>
        (hS.lt_radius_hi j).ne (e ▸ hRs.symm)
      rw [hp] at hout₂ hRend ⊢
      refine ⟨rfl, fun h => by simp at h, fun _ => ⟨_, τ l 1, A.hi j - τ l 1, sub_pos.2 hlt, rfl,
        by rw [add_sub_cancel], hout₁, by rw [add_sub_cancel]; exact hout₂, fun x hx => ?_⟩⟩
      rw [add_sub_cancel] at hx
      have hxI : x ∈ Icc (A.lo j) (A.hi j) := ⟨hs.1.trans hx.1.le, hx.2.le⟩
      refine hin_of x hxI ?_ ?_
      · rw [← hRs]
        exact hS.strictMonoOn j ⟨hside.le, hs.2⟩ ⟨(hside.trans hx.1).le, hxI.2⟩ hx.1
      · rw [← hRend]
        exact hS.strictMonoOn j ⟨(hside.trans hx.1).le, hxI.2⟩ ⟨(hS.lt_hi j).le, le_rfl⟩ hx.2

include hS hshadow in
/-- With distinct meetings, radial arcs in a link in general position outside their disc make a
link in general position. -/
theorem isGeneric_of_radial (hT : (A.legTable σ ψ φ).IsSimple)
    (himm : ∀ i s, L.shadow i s ∉ roundDisc c r → deriv (L.shadow i) s ≠ 0)
    (hdouble : ∀ p q o : Fin L.numComponents × ℝ, p.2 ∈ Ico (0 : ℝ) 1 → q.2 ∈ Ico (0 : ℝ) 1 →
      o.2 ∈ Ico (0 : ℝ) 1 → L.shadow p.1 p.2 ∉ roundDisc c r →
      L.shadow p.1 p.2 = L.shadow q.1 q.2 → L.shadow p.1 p.2 = L.shadow o.1 o.2 →
      p = q ∨ p = o ∨ q = o)
    (htrans : ∀ p q : Fin L.numComponents × ℝ, p.2 ∈ Ico (0 : ℝ) 1 → q.2 ∈ Ico (0 : ℝ) 1 →
      p ≠ q → L.shadow p.1 p.2 ∉ roundDisc c r → L.shadow p.1 p.2 = L.shadow q.1 q.2 →
      planeCross (deriv (L.shadow p.1) p.2) (deriv (L.shadow q.1) q.2) ≠ 0) : L.IsGeneric := by
  have hψi : Function.Injective ψ := fun x y h => σ.symm.injective (hT.outer_injective
    (show ψ (σ (σ.symm x)) = ψ (σ (σ.symm y)) by simpa using h))
  have hφi : Function.Injective φ := fun x y h => σ.symm.injective (hT.inner_injective
    (show φ (σ (σ.symm x)) = φ (σ (σ.symm y)) by simpa using h))
  have hderiv : ∀ {j s}, s ∈ Icc (A.lo j) (A.hi j) →
      deriv (L.shadow (A.comp j)) s = deriv (radialCurve c R Θ j) s := fun {j s} hs => by
    have h₁ : HasDerivWithinAt (L.shadow (A.comp j)) _ (Icc (A.lo j) (A.hi j)) s :=
      ((L.contDiff_shadow_infty (A.comp j)).differentiable (by simp) s).hasDerivAt.hasDerivWithinAt
    have h₂ : HasDerivWithinAt (radialCurve c R Θ j) _ (Icc (A.lo j) (A.hi j)) s :=
      (hasDerivAt_circlePlanePoint (c := c)
        ((hS.contDiff_radius j).differentiable (by simp) s).hasDerivAt
        ((hS.contDiff_angle j).differentiable (by simp) s).hasDerivAt).hasDerivWithinAt
    have h₃ := h₂.congr (fun x hx => hshadow j x hx) (hshadow j s hs)
    rw [(uniqueDiffOn_Icc (A.lo_lt j) s hs).eq_deriv _ h₁ h₃]
    exact (hasDerivAt_circlePlanePoint (c := c)
      ((hS.contDiff_radius j).differentiable (by simp) s).hasDerivAt
      ((hS.contDiff_angle j).differentiable (by simp) s).hasDerivAt).deriv.symm
  have harc : ∀ {p : Fin L.numComponents × ℝ}, L.shadow p.1 p.2 ∈ roundDisc c r →
      ∃ j, ∃ s ∈ Icc (A.lo j) (A.hi j), A.comp j = p.1 ∧ (∃ N : ℤ, s = p.2 + N) ∧
        L.shadow p.1 p.2 = radialCurve c R Θ j s ∧
        deriv (L.shadow p.1) p.2 = deriv (radialCurve c R Θ j) s := fun {p} hp => by
    obtain ⟨j, hj, N, hN⟩ := A.cover p.1 p.2 hp
    refine ⟨j, _, hN, hj, ⟨N, rfl⟩, ?_, ?_⟩
    · rw [← hshadow j _ hN, hj, L.shadow_add_int]
    · rw [← hderiv hN, hj, L.deriv_shadow_add_int]
  have hsame : ∀ {p q : Fin L.numComponents × ℝ} {j s}, p.2 ∈ Ico (0 : ℝ) 1 →
      q.2 ∈ Ico (0 : ℝ) 1 → A.comp j = p.1 → (∃ N : ℤ, s = p.2 + N) → A.comp j = q.1 →
      (∃ N : ℤ, s = q.2 + N) → p = q := by
    rintro ⟨i, a⟩ ⟨i', b⟩ j s ha hb rfl ⟨N, rfl⟩ hj ⟨M, hM⟩
    refine Prod.ext hj ?_
    simp only at hM ha hb ⊢
    have := congrArg Int.fract hM
    rwa [Int.fract_add_intCast, Int.fract_add_intCast, Int.fract_eq_self.2 ha,
      Int.fract_eq_self.2 hb] at this
  refine ⟨fun i s => ?_, fun p q o hp hq ho hpq hpo => ?_, fun p q hp hq hne hpq => ?_⟩
  · by_cases hmem : L.shadow i s ∈ roundDisc c r
    swap
    · exact himm i s hmem
    obtain ⟨j, x, hx, -, -, -, hd⟩ := harc (p := (i, s)) hmem
    rw [hd]
    intro h0
    have hv := (hasDerivAt_circlePlanePoint (c := c)
      ((hS.contDiff_radius j).differentiable (by simp) x).hasDerivAt
      ((hS.contDiff_angle j).differentiable (by simp) x).hasDerivAt).deriv.symm.trans h0
    simp only [Prod.mk_eq_zero] at hv
    have hsq := cos_sq_add_sin_sq (Θ j x)
    have h₁ : deriv (R j) x = 0 := by
      linear_combination cos (Θ j x) * hv.1 + sin (Θ j x) * hv.2 - deriv (R j) x * hsq
    have h₂ : R j x * deriv (Θ j) x = 0 := by
      linear_combination cos (Θ j x) * hv.2 - sin (Θ j x) * hv.1 - R j x * deriv (Θ j) x * hsq
    rcases lt_trichotomy x (t j) with h | rfl | h
    · exact (hS.radius_deriv_neg j x ⟨hx.1, h⟩).ne h₁
    · exact mul_ne_zero (hS.radius_pos j _ hx).ne' (hS.turn_immersed j) h₂
    · exact (hS.radius_deriv_pos j x ⟨h, hx.2⟩).ne' h₁
  · by_cases hmem : L.shadow p.1 p.2 ∈ roundDisc c r
    swap
    · exact hdouble p q o hp hq ho hmem hpq hpo
    obtain ⟨j, a, ha, hj, haN, hsa, -⟩ := harc hmem
    obtain ⟨j', b, hb, hj', hbN, hsb, -⟩ := harc (p := q) (hpq ▸ hmem)
    obtain ⟨j'', d, hd, hj'', hdN, hsd, -⟩ := harc (p := o) (hpo ▸ hmem)
    by_contra! hne
    obtain ⟨hR, hmem', hlab, hang⟩ := hS.meeting hψi ha hb (hsa.symm.trans (hpq.trans hsb))
      fun ⟨e, e'⟩ => hne.1 (by subst e e'; exact hsame hp hq hj haN hj' hbN)
    obtain ⟨hR', -, hlad, hang'⟩ := hS.meeting hψi ha hd (hsa.symm.trans (hpo.trans hsd))
      fun ⟨e, e'⟩ => hne.2.1 (by subst e e'; exact hsame hp ho hj haN hj'' hdN)
    have hgap := sub_pos.2 hS.inner_lt
    set u := (R j a - ρ₀) / (ρ₁ - ρ₀) with hu
    have huI : u ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (by linarith [hmem'.1]) hgap.le, (div_le_one hgap).2 (by linarith [hmem'.2])⟩
    have hangle : ∀ e, (A.legTable σ ψ φ).angle u (σ.symm e) =
        legAngle (φ e) (ψ e) ρ₀ ρ₁ (R j a) := fun e => by
      simp [LegTable.angle, legTable, legAngle, hu]
    rcases hT.unique u huI (σ.symm (legOf t j a)) (σ.symm (legOf t j' b))
      (σ.symm (legOf t j a)) (σ.symm (legOf t j'' d)) (σ.symm.injective.ne hlab)
      (σ.symm.injective.ne hlad) (by rw [hangle, hangle, hang]) (by rw [hangle, hangle, hang'])
      with ⟨-, h⟩ | ⟨h, -⟩
    · obtain ⟨e, e'⟩ := hS.eq_of_radius_eq hb hd (σ.symm.injective h) (hR.symm.trans hR')
      subst e e'
      exact hne.2.2 (hsame hq ho hj' hbN hj'' hdN)
    · exact hlad (σ.symm.injective h)
  · by_cases hmem : L.shadow p.1 p.2 ∈ roundDisc c r
    swap
    · exact htrans p q hp hq hne hmem hpq
    obtain ⟨j, a, ha, hj, haN, hsa, hda⟩ := harc hmem
    obtain ⟨j', b, hb, hj', hbN, hsb, hdb⟩ := harc (p := q) (hpq ▸ hmem)
    rw [hda, hdb]
    exact hS.transverse hψi hφi ha hb (hsa.symm.trans (hpq.trans hsb))
      fun ⟨e, e'⟩ => hne (by subst e e'; exact hsame hp hq hj haN hj' hbN)

end Canon.Link.DescendingArcs

end
