import Canon.Other.Proofs.Lemmas.Knot.Picture.Trivial.Straighten.LegPicture

/-!
# Radial arcs as a picture of legs

Descending arcs with a radial shape are, over the annulus of the shape, a picture of legs, and
the code over the disc inside has no crossing and no circle: it joins the two ends of each arc.

## Main definitions

* `Canon.Link.DescendingArcs.legTable`: the table of the legs of radial arcs.

## Main results

* `Canon.Link.DescendingArcs.exists_isLegPicture`: the picture of legs;
* `Canon.Link.DescendingArcs.crossingless_inner`: the code inside.
-/

noncomputable section

open Set Filter Topology Real
open scoped ContDiff

namespace Canon.Link.DescendingArcs

variable {L : Link} {c : ℝ × ℝ} {r : ℝ} {m : ℕ} (A : L.DescendingArcs c r m) {n : ℕ}
  (σ : Fin n ≃ Fin m × Bool)

/-- The table of the legs of the arcs numbered by `σ`: the leg after the turn runs outwards, and
below is the earlier, in the order of the arcs and then their directions. -/
def legTable (ψ φ : Fin m × Bool → ℝ) : LegTable n where
  inner k := φ (σ k)
  outer k := ψ (σ k)
  out k := (σ k).2
  below k l := decide ((σ k).1 < (σ l).1) ||
    (decide ((σ k).1 = (σ l).1) && (decide (A.dir (σ k).1 = 1) == (σ l).2))

variable {α ρ₀ ρ₁ : ℝ} {ψ φ : Fin m × Bool → ℝ} {R Θ : Fin m → ℝ → ℝ} {t : Fin m → ℝ}
  {τ : Fin n → ℝ → ℝ} {A σ}

/-- The radius of a radial arc is the distance of its shadow. -/
theorem sqDist_eq_of_radial
    (hshadow : ∀ j, ∀ s ∈ Icc (A.lo j) (A.hi j),
      L.shadow (A.comp j) s = radialCurve c R Θ j s) {j : Fin m} {s : ℝ}
    (hs : s ∈ Icc (A.lo j) (A.hi j)) : L.sqDist c (A.comp j) s = R j s ^ 2 := by
  rw [sqDist, hshadow j s hs]
  exact sqDist_circlePlanePoint c _ _

/-- Radial descending arcs are a picture of legs over their annulus. -/
theorem exists_isLegPicture (hS : IsRadialShape α ψ φ A.lo A.hi R Θ t ρ₀ ρ₁) (hρ : ρ₁ ≤ r)
    (hψ : ∀ e, ψ e ∈ Ioo α (α + 2 * π)) (hφ : ∀ e, φ e ∈ Ioo α (α + 2 * π))
    (hshadow : ∀ j, ∀ s ∈ Icc (A.lo j) (A.hi j),
      L.shadow (A.comp j) s = radialCurve c R Θ j s) :
    ∃ τ : Fin n → ℝ → ℝ,
      L.IsLegPicture c α ρ₀ ρ₁ (A.legTable σ ψ φ) (fun k => A.comp (σ k).1) τ ∧
      ∀ k, ∀ u ∈ Icc (0 : ℝ) 1, τ k u ∈ Icc (A.lo (σ k).1) (A.hi (σ k).1) ∧
        legOf t (σ k).1 (τ k u) = σ k ∧ R (σ k).1 (τ k u) = ρ₀ + u * (ρ₁ - ρ₀) := by
  have hgap := sub_pos.2 hS.inner_lt
  have hrad : ∀ u ∈ Icc (0 : ℝ) 1, ρ₀ ≤ ρ₀ + u * (ρ₁ - ρ₀) ∧ ρ₀ + u * (ρ₁ - ρ₀) ≤ ρ₁ :=
    fun u hu => ⟨le_add_of_nonneg_right (mul_nonneg hu.1 hgap.le),
      by linarith [mul_le_of_le_one_left hgap.le hu.2]⟩
  let dom : Fin n → Set ℝ := fun k =>
    if (σ k).2 then Icc (t (σ k).1) (A.hi (σ k).1) else Icc (A.lo (σ k).1) (t (σ k).1)
  have hdom : ∀ k, dom k ⊆ Icc (A.lo (σ k).1) (A.hi (σ k).1) := fun k => by
    simp only [dom]
    split_ifs
    exacts [Icc_subset_Icc_left (hS.lo_lt _).le, Icc_subset_Icc_right (hS.lt_hi _).le]
  have hinj : ∀ k, InjOn (R (σ k).1) (dom k) := fun k => by
    simp only [dom]
    split_ifs
    exacts [(hS.strictMonoOn _).injOn, (hS.strictAntiOn _).injOn]
  have hexists : ∀ k, ∀ u : Icc (0 : ℝ) 1, ∃ s ∈ dom k, R (σ k).1 s = ρ₀ + u * (ρ₁ - ρ₀) := by
    intro k u
    obtain ⟨h0, h1⟩ := hrad u u.2
    have hcont := (hS.contDiff_radius (σ k).1).continuous.continuousOn (s := dom k)
    have ht := hS.turn_lt (σ k).1
    simp only [dom] at hcont ⊢
    split_ifs at hcont ⊢
    · exact intermediate_value_Icc (hS.lt_hi _).le hcont
        ⟨ht.le.trans h0, h1.trans (hS.lt_radius_hi _).le⟩
    · exact intermediate_value_Icc' (hS.lo_lt _).le hcont
        ⟨ht.le.trans h0, h1.trans (hS.lt_radius_lo _).le⟩
  choose f hfdom hfR using hexists
  let τ : Fin n → ℝ → ℝ := fun k => IccExtend zero_le_one fun u => f k u
  have hτ : ∀ k, ∀ u ∈ Icc (0 : ℝ) 1, τ k u ∈ dom k ∧
      R (σ k).1 (τ k u) = ρ₀ + u * (ρ₁ - ρ₀) := fun k u hu => by
    simp only [τ, IccExtend_of_mem _ _ hu]
    exact ⟨hfdom k ⟨u, hu⟩, hfR k ⟨u, hu⟩⟩
  have hne : ∀ k, ∀ u ∈ Icc (0 : ℝ) 1, τ k u ≠ t (σ k).1 := fun k u hu =>
    hS.ne_turn ((hrad u hu).1.trans (hτ k u hu).2.ge)
  have hleg : ∀ k, ∀ u ∈ Icc (0 : ℝ) 1, legOf t (σ k).1 (τ k u) = σ k := fun k u hu => by
    refine Prod.ext rfl ?_
    have hmem := (hτ k u hu).1
    simp only [dom] at hmem
    cases hb : (σ k).2 <;> simp only [hb, Bool.false_eq_true, if_false, if_true] at hmem <;>
      simp only [legOf, decide_eq_false_iff_not, decide_eq_true_eq, not_lt]
    exacts [hmem.2, lt_of_le_of_ne hmem.1 (hne k u hu).symm]
  have hcont : ∀ k, Continuous (f k) := fun k => by
    have : CompactSpace (dom k) := isCompact_iff_compactSpace.1 (by
      simp only [dom]
      split_ifs <;> exact isCompact_Icc)
    let g : dom k → ℝ := fun s => R (σ k).1 s
    have hg : Continuous g := (hS.contDiff_radius _).continuous.comp continuous_subtype_val
    have hemb := (hg.isClosedEmbedding fun a b h => Subtype.ext (hinj k a.2 b.2 h)).isEmbedding
    have hc : Continuous fun u : Icc (0 : ℝ) 1 => (⟨f k u, hfdom k u⟩ : dom k) :=
      hemb.continuous_iff.2 ((continuous_const.add (continuous_subtype_val.mul
        continuous_const)).congr fun u => (hfR k u).symm)
    exact continuous_subtype_val.comp hc
  refine ⟨τ, ?_, fun k u hu => ⟨hdom k (hτ k u hu).1, hleg k u hu, (hτ k u hu).2⟩⟩
  refine
    { pos := hS.inner_pos
      lt := hS.inner_lt
      continuousOn := fun k => (hcont k).Icc_extend'.continuousOn
      inner_mem := fun k => hφ _
      outer_mem := fun k => hψ _
      shadow_eq := fun k u hu => ?_
      cover := fun i s h₁ h₂ => ?_
      speed := fun k u hu => ?_
      higher := fun k l hkl u hu he => ?_ }
  · obtain ⟨hmem, hR⟩ := hτ k u hu
    have hin : R (σ k).1 (τ k u) ∈ Icc ρ₀ ρ₁ := hR ▸ ⟨(hrad u hu).1, (hrad u hu).2⟩
    rw [hshadow _ _ (hdom k hmem), radialCurve, hS.leg _ _ (hdom k hmem) hin, hleg k u hu, hR,
      LegTable.angle]
    congr 1
    simp [legAngle, legTable, hgap.ne']
  · obtain ⟨j, hj, N, hs'⟩ := A.cover i s (show L.sqDist c i s ≤ r ^ 2 from
      h₂.trans (pow_le_pow_left₀ (hS.inner_pos.trans hS.inner_lt).le hρ 2))
    subst hj
    have hd : L.sqDist c (A.comp j) s = R j (s + N) ^ 2 := by
      rw [← sqDist_eq_of_radial hshadow hs', sqDist, sqDist, L.shadow_add_int]
    rw [hd] at h₁ h₂
    have hp := hS.radius_pos j _ hs'
    have hR₀ : ρ₀ ≤ R j (s + N) := (pow_le_pow_iff_left₀ hS.inner_pos.le hp.le two_ne_zero).1 h₁
    have hR₁ : R j (s + N) ≤ ρ₁ :=
      (pow_le_pow_iff_left₀ hp.le (hS.inner_pos.trans hS.inner_lt).le two_ne_zero).1 h₂
    set k := σ.symm (legOf t j (s + N)) with hk
    have hσk : σ k = legOf t j (s + N) := σ.apply_symm_apply _
    set u := (R j (s + N) - ρ₀) / (ρ₁ - ρ₀) with hu
    have huI : u ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (sub_nonneg.2 hR₀) hgap.le, (div_le_one hgap).2 (by linarith)⟩
    refine ⟨k, u, huI, ?_⟩
    have hj : (σ k).1 = j := by rw [hσk]; rfl
    have hparam := hdom k (hτ k u huI).1
    have hRu := (hτ k u huI).2
    have hlegk := hleg k u huI
    rw [hj] at hparam hRu hlegk
    have := (hS.eq_of_radius_eq hparam hs' (hlegk.trans hσk) (by
      rw [hRu, hu]; field_simp [hgap.ne']; ring)).2
    rw [hj, this, L.curve_add_int]
  · obtain ⟨hmem, hR⟩ := hτ k u hu
    set j := (σ k).1 with hj
    set s := τ k u with hs
    have hI := hdom k hmem
    have hin : R j s ∈ Icc ρ₀ ρ₁ := hR ▸ ⟨(hrad u hu).1, (hrad u hu).2⟩
    have hlo : A.lo j < s := lt_of_le_of_ne hI.1 fun e =>
      (hS.lt_radius_lo j).not_ge (e ▸ hin.2)
    have hhi : s < A.hi j := lt_of_le_of_ne hI.2 fun e =>
      (hS.lt_radius_hi j).not_ge (e ▸ hin.2)
    have hsq : L.sqDist c (A.comp j) =ᶠ[𝓝 s] fun x => R j x ^ 2 := by
      filter_upwards [Icc_mem_nhds hlo hhi] with x hx using sqDist_eq_of_radial hshadow hx
    have hd := (L.hasDerivAt_sqDist_self c (A.comp j) s).unique
      ((((hS.contDiff_radius j).differentiable (by simp) s).hasDerivAt.pow 2).congr_of_eventuallyEq
        hsq)
    have hRpos := hS.radius_pos j s hI
    have hspeed : L.radialSpeed c (A.comp j) s = R j s * deriv (R j) s := by
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one] at hd
      linarith
    show if (σ k).2 then _ else _
    simp only [dom] at hmem
    rw [hspeed]
    split_ifs with hb
    · simp only [hb, if_true] at hmem
      exact mul_pos hRpos (hS.radius_deriv_pos j s
        ⟨lt_of_le_of_ne hmem.1 (hne k u hu).symm, hI.2⟩)
    · simp only [hb] at hmem
      exact mul_neg_of_pos_of_neg hRpos (hS.radius_deriv_neg j s
        ⟨hI.1, lt_of_le_of_ne hmem.2 (hne k u hu)⟩)
  · have hparam : ∀ k, τ k u ∈ Icc (A.lo (σ k).1) (A.hi (σ k).1) := fun k => hdom k (hτ k u hu).1
    have hsh : L.shadow (A.comp (σ k).1) (τ k u) = L.shadow (A.comp (σ l).1) (τ l u) := by
      have key : ∀ k, L.shadow (A.comp (σ k).1) (τ k u) =
          circlePlanePoint c (ρ₀ + u * (ρ₁ - ρ₀))
            (legAngle (φ (σ k)) (ψ (σ k)) ρ₀ ρ₁ (ρ₀ + u * (ρ₁ - ρ₀))) := fun k => by
        obtain ⟨hmem, hR⟩ := hτ k u hu
        rw [hshadow _ _ (hparam k), radialCurve,
          hS.leg _ _ (hparam k) (hR ▸ ⟨(hrad u hu).1, (hrad u hu).2⟩), hleg k u hu, hR]
      rw [key k, key l]
      congr 1
      simpa [LegTable.angle, legAngle, legTable, hgap.ne'] using he
    have hmain : ∀ {k l : Fin n}, k ≠ l → (A.legTable σ ψ φ).below k l = true →
        (σ k).1 < (σ l).1 ∨
          (σ k).1 = (σ l).1 ∧ A.dir (σ k).1 * τ k u < A.dir (σ k).1 * τ l u := by
      intro k l hkl hb
      simp only [legTable, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hb
      rcases hb with hb | ⟨hj, hb⟩
      · exact .inl hb
      refine .inr ⟨hj, ?_⟩
      have hflag : (σ k).2 ≠ (σ l).2 := fun e => hkl (σ.injective (Prod.ext hj e))
      have hmk := (hτ k u hu).1
      have hml := (hτ l u hu).1
      have hnk := hne k u hu
      have hnl := hne l u hu
      rw [← hj] at hnl
      simp only [dom] at hmk hml
      rw [← hj] at hml
      cases hl : (σ l).2
      · have hkk : (σ k).2 = true := by simpa [hl] using hflag
        simp only [hkk, hl, if_true, Bool.false_eq_true, if_false] at hmk hml
        have hd := (A.dir_eq (σ k).1).resolve_left (by simpa [hl] using hb)
        rw [hd]
        linarith [hml.2, lt_of_le_of_ne hmk.1 hnk.symm]
      · have hkk : (σ k).2 = false := by simpa [hl] using hflag
        simp only [hkk, hl, if_true, Bool.false_eq_true, if_false] at hmk hml
        have hd : A.dir (σ k).1 = 1 := by simpa [hl] using hb
        rw [hd]
        linarith [hml.1, lt_of_le_of_ne hmk.2 hnk]
    have hflip : (A.legTable σ ψ φ).below k l = false →
        (A.legTable σ ψ φ).below l k = true := fun hb => by
      simp only [legTable, Bool.or_eq_false_iff, Bool.and_eq_false_imp, decide_eq_false_iff_not,
        decide_eq_true_eq, not_lt] at hb
      simp only [legTable, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      rcases hb.1.lt_or_eq with h | h
      · exact .inl h
      · refine .inr ⟨h, ?_⟩
        have hflag : (σ k).2 ≠ (σ l).2 := fun e => hkl (σ.injective (Prod.ext h.symm e))
        have := hb.2 h.symm
        rw [h]
        cases hk : (σ k).2 <;> cases hl : (σ l).2 <;>
          cases hd : decide (A.dir (σ k).1 = 1) <;> simp_all
    show if (A.legTable σ ψ φ).below k l then _ else _
    cases hb : (A.legTable σ ψ φ).below k l
    · exact A.later_higher _ _ _ (hparam l) _ (hparam k) (hmain hkl.symm (hflip hb)) hsh.symm
    · exact A.later_higher _ _ _ (hparam k) _ (hparam l) (hmain hkl hb) hsh

/-- Over the disc inside the annulus the code has neither crossing nor circle and joins the two
ends of each arc. -/
theorem crossingless_inner (hS : IsRadialShape α ψ φ A.lo A.hi R Θ t ρ₀ ρ₁) (hρ : ρ₁ ≤ r)
    (hshadow : ∀ j, ∀ s ∈ Icc (A.lo j) (A.hi j),
      L.shadow (A.comp j) s = radialCurve c R Θ j s)
    (H : L.IsLegPicture c α ρ₀ ρ₁ (A.legTable σ ψ φ) (fun k => A.comp (σ k).1) τ)
    (hτ : ∀ k, ∀ u ∈ Icc (0 : ℝ) 1, τ k u ∈ Icc (A.lo (σ k).1) (A.hi (σ k).1) ∧
      legOf t (σ k).1 (τ k u) = σ k ∧ R (σ k).1 (τ k u) = ρ₀ + u * (ρ₁ - ρ₀))
    {D : VirtualTangleDiagram n} {point : Fin D.numCrossings → ℝ × ℝ}
    {ends : Fin D.numCrossings → Fin 4 → PictureEnd}
    {circle : Fin D.numFreeCircles → Set (EuclideanSpace ℝ (Fin 3))}
    (hD : L.IsTangleIn c ρ₀ D point ends (H.ends 0) circle) :
    D.numCrossings = 0 ∧ D.numFreeCircles = 0 ∧ ∀ i i',
      σ ((A.legTable σ ψ φ).order 0 i) = ((σ ((A.legTable σ ψ φ).order 0 i')).1, false) →
      (σ ((A.legTable σ ψ φ).order 0 i')).2 = true →
        D.edge (Sum.inr i) = Sum.inr i' := by
  have hρ₀ : ρ₀ ^ 2 ≤ r ^ 2 :=
    pow_le_pow_left₀ hS.inner_pos.le (hS.inner_lt.le.trans hρ) 2
  have hcover : ∀ {i s}, L.shadow i s ∈ openRoundDisc c ρ₀ →
      ∃ j, ∃ s' ∈ Icc (A.lo j) (A.hi j), L.curve i s = L.curve (A.comp j) s' ∧
        A.comp j = i ∧ R j s' < ρ₀ := fun {i s} hs => by
    have hs0 : L.sqDist c i s < ρ₀ ^ 2 := hs
    obtain ⟨j, rfl, N, hs'⟩ := A.cover i s (show L.sqDist c i s ≤ r ^ 2 from hs0.le.trans hρ₀)
    refine ⟨j, _, hs', (L.curve_add_int _ _ _).symm, rfl, ?_⟩
    refine (pow_lt_pow_iff_left₀ (hS.radius_pos j _ hs').le hS.inner_pos.le two_ne_zero).1 ?_
    rwa [← sqDist_eq_of_radial hshadow hs', sqDist, L.shadow_add_int]
  have hnone : D.numCrossings = 0 := Nat.eq_zero_of_not_pos fun hpos => by
    obtain ⟨hk, u, w, -, hu, hw, hz, -⟩ := hD.isPiece.isHoleList ⟨0, hpos⟩
    have hP := hD.isPiece.proper.subset ⟨0, hpos⟩ rfl
    obtain ⟨j, a, ha, hja, -, hRa⟩ := hcover (i := u.1) (s := u.2) (hu ▸ hP)
    obtain ⟨j', b, hb, hjb, -, -⟩ := hcover (i := w.1) (s := w.2) (hw ▸ hP)
    have he : radialCurve c R Θ j a = radialCurve c R Θ j' b := by
      rw [← hshadow j a ha, ← hshadow j' b hb]
      simp only [Link.shadow, ← hja, ← hjb]
      exact hu.trans hw.symm
    have h₁ := hS.angle_mem j a ha
    have h₂ := hS.angle_mem j' b hb
    obtain ⟨hR, hΘ⟩ := circlePlanePoint_inj (hS.radius_pos j a ha) (hS.radius_pos j' b hb) he
      (abs_lt.2 ⟨by linarith [h₁.1, h₂.2], by linarith [h₁.2, h₂.1]⟩)
    obtain ⟨rfl, rfl⟩ := hS.inner j j' a ha b hb hR hRa.le hΘ
    rw [hja, ← hjb] at hz
    exact lt_irrefl _ hz
  have hfree : D.numFreeCircles = 0 := Nat.eq_zero_of_not_pos fun hpos => by
    obtain ⟨i, -, hi⟩ : circle ⟨0, hpos⟩ ∈ {X | ∃ i, X = range (L.curve i) ∧ ∀ s, L.shadow i s ∈
        (PictureRegion.interior ⟨c, ρ₀, fun x => .crossing (point x)⟩)} :=
      hD.isPiece.range_circle ▸ mem_range_self _
    obtain ⟨j, -, -, -, rfl, -⟩ := hcover (hi 0).1
    exact ((hi (A.lo j)).1 : L.sqDist c (A.comp j) (A.lo j) < ρ₀ ^ 2).not_ge
      (A.sqDist_lo j ▸ hρ₀)
  refine ⟨hnone, hfree, fun i i' hi hi' => ?_⟩
  set k := (A.legTable σ ψ φ).order 0 i with hk
  set k' := (A.legTable σ ψ φ).order 0 i' with hk'
  obtain ⟨hs, hleg, hR⟩ := hτ k 0 ⟨le_rfl, zero_le_one⟩
  obtain ⟨hs', hleg', hR'⟩ := hτ k' 0 ⟨le_rfl, zero_le_one⟩
  simp only [zero_mul, add_zero] at hR hR'
  have hj : (σ k).1 = (σ k').1 := (congrArg Prod.fst hi :)
  have hb : (σ k).2 = false := (congrArg Prod.snd hi :)
  rw [hj] at hs hleg hR
  have hlt : τ k 0 ≤ t (σ k').1 := by
    have := congrArg Prod.snd hleg
    simpa [legOf, hb] using this
  have hlt' : t (σ k').1 < τ k' 0 := by
    have := congrArg Prod.snd hleg'
    simpa [legOf, hi'] using this
  have hint : ∀ x ∈ Ioo (τ k 0) (τ k' 0), L.shadow (A.comp (σ k').1) x ∈
      PictureRegion.interior ⟨c, ρ₀, fun x => .crossing (point x)⟩ := fun x hx => by
    have hxI : x ∈ Icc (A.lo (σ k').1) (A.hi (σ k').1) :=
      ⟨hs.1.trans hx.1.le, hx.2.le.trans hs'.2⟩
    have hxR : R (σ k').1 x < ρ₀ := by
      rcases le_or_gt x (t (σ k').1) with h | h
      · rw [← hR]
        exact hS.strictAntiOn _ ⟨hs.1, hlt⟩ ⟨hxI.1, h⟩ hx.1
      · rw [← hR']
        exact hS.strictMonoOn _ ⟨h.le, hxI.2⟩ ⟨hlt'.le, hs'.2⟩ hx.2
    refine ⟨(sqDist_eq_of_radial hshadow hxI).trans_lt
      (pow_lt_pow_left₀ hxR (hS.radius_pos _ _ hxI).le two_ne_zero), fun h => ?_⟩
    obtain ⟨a, -⟩ := mem_iUnion.1 h
    exact (Fin.cast hnone a).elim0
  have hout : ∀ {s}, s ∈ Icc (A.lo (σ k').1) (A.hi (σ k').1) → R (σ k').1 s = ρ₀ →
      L.shadow (A.comp (σ k').1) s ∉
        PictureRegion.interior ⟨c, ρ₀, fun x => .crossing (point x)⟩ := fun {s} hs hR hmem =>
    ((sqDist_eq_of_radial hshadow hs).symm.trans_lt hmem.1).ne (by rw [hR])
  have hjoin : L.Joins (PictureRegion.interior ⟨c, ρ₀, fun x => .crossing (point x)⟩)
      ((H.ends 0 i).1, !(H.ends 0 i).2) ((H.ends 0 i').1, !(H.ends 0 i').2) := by
    show L.Joins _ (L.curve (A.comp (σ k).1) (τ k 0), !(σ k).2)
      (L.curve (A.comp (σ k').1) (τ k' 0), !(σ k').2)
    rw [hb, hi', hj]
    refine ⟨rfl, fun _ => ⟨_, τ k 0, τ k' 0 - τ k 0, by linarith, rfl, by rw [add_sub_cancel],
      hout hs hR, by rw [add_sub_cancel]; exact hout hs' hR',
      fun x hx => hint x ⟨hx.1, by linarith [hx.2]⟩⟩, fun h => absurd h (by simp)⟩
  have := hD.isPiece.arc_eq_of_joins (x := .inr i) (y := .inr i') hjoin
  exact (ArcCode.crossingPointEquiv _ n).symm_apply_eq.1 this

end Canon.Link.DescendingArcs

end
