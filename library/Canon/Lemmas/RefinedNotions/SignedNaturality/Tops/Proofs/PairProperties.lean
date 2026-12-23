/-
Properties of pairs of families of circles that moves keep.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.TopClass.Proofs.MoveChain
import Canon.Lemmas.FloerAnalysis.SURG.BandScale
import Canon.Lemmas.FurtherProofs.FloerNaturality.TopConstant.Proofs.Backgrounds
import Canon.Lemmas.FurtherProofs.FloerNaturality.TopConstant.Proofs.BandTriples
import Canon.Lemmas.FurtherProofs.FloerNaturality.TopConstant.Proofs.TipWitness

/-!
# Properties of pairs of families of circles that moves keep

Admissible pairs of families of circles that are joined by isotopies and handleslides come from a
family and a small translate of it by short steps of one of the two families, for which finitely
many points prove that the pairs are admissible, and by handleslides.  So a property of pairs that
depends on the circles alone holds for all of them when it holds for translates and these moves keep
it.

## Main definitions

* `RefinedNotions.SignedNaturality.IsJoinedPair E a c`: the pairs.
* `RefinedNotions.SignedNaturality.IsWitnessedStep E a c c'`: a short step of the second family.
* `RefinedNotions.SignedNaturality.IsStepProperty`: short steps keep a property.
* `RefinedNotions.SignedNaturality.IsMoveProperty`: it holds for translates, and handleslides keep it.

## Main results

* `RefinedNotions.SignedNaturality.IsMoveProperty.of_isJoinedPair`: it holds for all these pairs.
-/

open Set Function Filter HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality Manifold3
open FurtherProofs.FloerNaturality
open FloerAnalysis.Isotopy
open scoped Manifold Real

noncomputable section

namespace RefinedNotions.SignedNaturality

variable {E : PointedDiagram} {a a' b c c' v : Fin E.d → Circle → E.Surface}

/-- Two families of circles that make an admissible diagram and are joined by isotopies and
handleslides. -/
structure IsJoinedPair (E : PointedDiagram) (a c : Fin E.d → Circle → E.Surface) : Prop where
  /-- The lower circles. -/
  lower : IsDiagramFamily E a
  /-- The upper circles. -/
  upper : IsDiagramFamily E c
  /-- The families cross. -/
  crosses : CurveFamily.Crosses a c
  /-- The diagram is admissible. -/
  isAdmissible : (withCircles lower upper crosses).IsAdmissible
  /-- The families are joined. -/
  joined : MOV.SystemsJoined (range E.w) a c

/-- The circles `c'` are a *short step* from the circles `c` against `a`: bands about `c` avoid the
basepoints and finitely many points that prove that `a` and `c` make an admissible diagram, and `c'`
are the graphs of a multiple of the sine in the bands, which meet `c` off `a`. -/
structure IsWitnessedStep (E : PointedDiagram) (a c c' : Fin E.d → Circle → E.Surface) : Prop where
  /-- The fixed circles. -/
  lower : IsDiagramFamily E a
  /-- The old circles. -/
  left : IsDiagramFamily E c
  /-- The new circles. -/
  right : IsDiagramFamily E c'
  /-- The old circles cross the fixed ones. -/
  crosses_left : CurveFamily.Crosses a c
  /-- The new circles cross the fixed ones. -/
  crosses_right : CurveFamily.Crosses a c'
  /-- The points and the bands. -/
  exists_bands : ∃ (Q : Set E.Surface) (G : Fin E.d → ℝ × ℝ → E.Surface) (r : ℝ), 0 < r ∧ r < 1 ∧
    Q.Finite ∧ IsCircleWitness (range E.w) Q a c ∧ IsBandFamily (range E.w ∪ Q) G ∧
    (∀ i, range (c i) = range fun t => G i (t, 0)) ∧
    (∀ i, range (c' i) = range fun t => G i (t, r * Real.sin t)) ∧
    ∀ i t, Real.sin t = 0 → G i (t, 0) ∉ circleSet a

/-- The graphs of a multiple of the sine in bands. -/
theorem range_eq_bandCurve {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    {n : Type*} {K : Set S} {G : n → ℝ × ℝ → S} (hG : IsBandFamily K G) {r : ℝ}
    {c : n → Circle → S} (h : ∀ i, range (c i) = range fun t => G i (t, r * Real.sin t)) (i : n) :
    range (c i) = range (bandCurve G (r, 0) i) :=
  (h i).trans ((hG.range_bandCurve _ i).trans (congrArg range (by simp [wave]))).symm

/-- The bands of a short step back. -/
theorem exists_bands_back {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
    {n : Type*} {K : Set S} {G : n → ℝ × ℝ → S} (hG : IsBandFamily K G) {r : ℝ} (hr : 0 < r)
    (hr1 : r < 1) : ∃ G' : n → ℝ × ℝ → S, IsBandFamily K G' ∧
      (∀ i, (range fun t => G' i (t, 0)) = range fun t => G i (t, r * Real.sin t)) ∧
        ∀ i, (range fun t => G' i (t, r * Real.sin t)) = range fun t => G i (t, 0) := by
  have htwo : ∃ a b, IsTwoCrossing (fun θ => 0 - r * Real.sin θ) a b := by
    obtain ⟨a, b, hab⟩ := exists_isTwoCrossing_sin_sub (f := fun _ => (0 : ℝ)) (K := r)
      contDiff_const (fun _ => rfl) (fun θ => by simpa using hr) fun θ => by simpa using hr
    exact ⟨b, a + 2 * π, by simpa using hab.neg_fun⟩
  obtain ⟨G', hG', h0, h1, -⟩ := hG.exists_normalForm (f := fun _ θ => r * Real.sin θ)
    (g := fun _ _ => 0) (fun _ => contDiff_const.mul Real.contDiff_sin) (fun _ => contDiff_const)
    (fun _ θ => by simp) (fun _ θ => rfl)
    (fun _ θ => by
      rw [abs_mul, abs_of_pos hr]
      exact (mul_le_of_le_one_right hr.le (Real.abs_sin_le_one θ)).trans_lt hr1)
    (fun _ θ => by simp) (fun _ => htwo) hr
  exact ⟨G', hG', h0, h1⟩

/-- **A short step back** is a short step. -/
theorem IsWitnessedStep.symm (h : IsWitnessedStep E a c c') : IsWitnessedStep E a c' c := by
  obtain ⟨Q, G, r, hr, hr1, hQ, hw, hG, h0, h1, hoff⟩ := h.exists_bands
  obtain ⟨G', hG', h0', h1'⟩ := exists_bands_back hG hr hr1
  have e0 : ∀ i, range (bandCurve G 0 i) = range (c i) := fun i =>
    (hG.range_bandCurve_zero i).trans (h0 i).symm
  refine ⟨h.lower, h.right, h.left, h.crosses_right, h.crosses_left, Q, G', r, hr, hr1, hQ,
    ((hw.of_range_eq e0).move ((finite_range E.w).union hQ).isClosed subset_rfl
      (hG.isSmoothCircleIsotopy_bandCurve (v := 0) (v' := (r, 0)) (by simp)
        (by simpa [abs_of_pos hr] using hr1))).of_range_eq (range_eq_bandCurve hG h1), hG',
    fun i => (h1 i).trans (h0' i).symm, fun i => (h0 i).trans (h1' i).symm, fun i t ht hm => ?_⟩
  -- the circles and the step meet where the sine vanishes
  obtain ⟨s, hs⟩ : G' i (t, 0) ∈ range fun t => G i (t, 0) := by
    rw [← h1']
    exact ⟨t, by simp only [ht, mul_zero]⟩
  obtain ⟨s', hs'⟩ : G' i (t, 0) ∈ range fun t => G i (t, r * Real.sin t) := by
    rw [← h0']
    exact ⟨t, rfl⟩
  dsimp only at hs hs'
  have hlt : |r * Real.sin s'| < 1 := by
    rw [abs_mul, abs_of_pos hr]
    exact (mul_le_of_le_one_right hr.le (Real.abs_sin_le_one s')).trans_lt hr1
  obtain ⟨h2, -⟩ := (hG.isBand i).injective _ _ (by simp) hlt (hs.trans hs'.symm)
  have h3 : Real.sin s' = 0 := (mul_eq_zero.1 h2.symm).resolve_left hr.ne'
  refine hoff i s' h3 ?_
  rw [← hs', h3, mul_zero] at hm
  exact hm

/-- A property of pairs of families of circles that depends on the circles alone and that short
steps of either family keep. -/
structure IsStepProperty (E : PointedDiagram)
    (R : (Fin E.d → Circle → E.Surface) → (Fin E.d → Circle → E.Surface) → Prop) : Prop where
  /-- The property depends on the circles alone. -/
  of_range_eq {a c a' c' : Fin E.d → Circle → E.Surface} : IsJoinedPair E a c →
    IsJoinedPair E a' c' → range (range ∘ a') = range (range ∘ a) →
    range (range ∘ c') = range (range ∘ c) → R a c → R a' c'
  /-- Short steps of the upper circles keep it. -/
  upper {a c c' : Fin E.d → Circle → E.Surface} : IsWitnessedStep E a c c' → IsJoinedPair E a c →
    R a c → R a c'
  /-- Short steps of the lower circles keep it. -/
  lower {a c c' : Fin E.d → Circle → E.Surface} : IsWitnessedStep E a c c' → IsJoinedPair E c a →
    R c a → R c' a

/-- A property that short steps keep, that holds for a family and some translate of it up to
isotopy and that handleslides keep up to isotopy. -/
structure IsMoveProperty (E : PointedDiagram)
    (R : (Fin E.d → Circle → E.Surface) → (Fin E.d → Circle → E.Surface) → Prop) : Prop extends
    IsStepProperty E R where
  /-- It holds for two families isotopic to a given one. -/
  translate {a : Fin E.d → Circle → E.Surface} : IsDiagramFamily E a → ∃ b b',
    IsJoinedPair E b b' ∧ IsSmoothCircleIsotopy (range E.w) b a ∧
      IsSmoothCircleIsotopy (range E.w) b' a ∧ R b b'
  /-- Handleslides keep it for families isotopic to given ones. -/
  slide {v c c' : Fin E.d → Circle → E.Surface} : IsJoinedPair E v c → IsJoinedPair E v c' →
    IsSmoothHandleslide (range E.w) c c' → ∃ b b₀ b₁, IsJoinedPair E b b₀ ∧ IsJoinedPair E b b₁ ∧
      IsSmoothCircleIsotopy (range E.w) v b ∧ IsSmoothCircleIsotopy (range E.w) c b₀ ∧
        IsSmoothCircleIsotopy (range E.w) c' b₁ ∧ (R b b₀ → R b b₁)

/-- Two families of a block. -/
theorem isJoinedPair_of_isBlock {n : ℕ} {c : Fin n → Fin E.d → Circle → E.Surface}
    (h : AreFamilies E c) (hB : IsBlock h.multi) {i j : Fin n} (hij : i ≠ j) :
    IsJoinedPair E (c i) (c j) :=
  ⟨h.isDiagramFamily i, h.isDiagramFamily j, h.crosses i j hij,
    h.isAdmissible_withCircles hB.isAdmissible hij, hB.joined i j⟩

/-- The pair in the other order. -/
theorem IsJoinedPair.symm (h : IsJoinedPair E a c) : IsJoinedPair E c a :=
  ⟨h.upper, h.lower, crosses_swap h.crosses, Duality.isAdmissible_dual _ h.isAdmissible,
    h.joined.symm⟩

variable (hk : E.k = 1)
include hk

/-- A short step joins the old circles to the new ones. -/
theorem IsWitnessedStep.joined (h : IsWitnessedStep E a c c') :
    MOV.SystemsJoined (range E.w) c c' := by
  obtain ⟨Q, G, r, hr, hr1, -, -, hG, h0, h1, -⟩ := h.exists_bands
  have hG' : IsBandFamily (range E.w) G :=
    ⟨hG.isBand, hG.eq_of_apply_eq, fun i p hp hp' => hG.notMem i p hp (.inl hp')⟩
  have hs := fun {b : Fin E.d → Circle → E.Surface} (h : IsDiagramFamily E b) =>
    (isDiagramFamily_iff_isSystem hk).1 h
  have hr' : |((r, 0) : ℝ × ℝ).1| + |((r, 0) : ℝ × ℝ).2| < 1 := by simpa [abs_of_pos hr] using hr1
  have e0 : ∀ i, range (bandCurve G 0 i) = range (c i) := fun i =>
    (hG.range_bandCurve_zero i).trans (h0 i).symm
  have hc₀ := isDiagramFamily_bandCurve hG' (v := 0) (by simp) h.left e0
  have hc₁ := isDiagramFamily_bandCurve hG' hr' h.left e0
  exact (systemsJoined_of_range_eq hk h.left hc₀ (congrArg range (funext e0))).trans
    (.head ⟨hs hc₀, hs hc₁, .inl (hG'.isSmoothCircleIsotopy_bandCurve (by simp) hr')⟩
      (systemsJoined_of_range_eq hk hc₁ h.right
        (congrArg range (funext (range_eq_bandCurve hG' h1)))))

/-- **The three families of a short step** form a block when the first two are joined. -/
theorem IsWitnessedStep.exists_isBlock (h : IsWitnessedStep E a c c')
    (hj : MOV.SystemsJoined (range E.w) a c) :
    ∃ hF : AreFamilies E ![a, c, c'], IsBlock hF.multi := by
  obtain ⟨Q, G, r, hr, hr1, hQ, hwit, hG, h0, h1, hoff⟩ := h.exists_bands
  have hG' : IsBandFamily (range E.w ∪ ↑(∅ : Finset E.Surface) ∪ Q) G := by simpa using hG
  obtain ⟨φ, η₀, hη₀, -, hb⟩ := exists_isBandModel
    (D := withCircles h.lower h.left h.crosses_left) ⟨h.left.1, h.left.2, h.left.3, h.left.4⟩
    ⟨h.right.1, h.right.2, h.right.3, h.right.4⟩ h.crosses_left h.crosses_right hQ hwit hG' h0 hr
    hr1 h1 hoff
  have hm := hb (η₀ / 2) ⟨half_pos hη₀, half_lt_self hη₀⟩
  have e0 : range (range ∘ c) = range (range ∘ bandCurve G 0) := congrArg range (funext fun i =>
    ((hG.range_bandCurve_zero i).trans (h0 i).symm).symm)
  have e1 : range (range ∘ c') = range (range ∘ bandCurve G (r, 0)) :=
    congrArg range (funext (range_eq_bandCurve hG h1))
  have hF := (areFamilies_bandQuadruple hm).of_withCircles
  have hB : IsBlock hF.multi := isBlock_bandQuadruple hm hk
    (hj.trans (systemsJoined_of_range_eq hk h.left (hF.isDiagramFamily 1) e0.symm))
  have he := injective_vec₃ (i := (0 : Fin 4)) (j := 1) (l := 2) (by decide) (by decide) (by decide)
  have hF₃ := hF.comp he (by norm_num)
  have hd : ∀ i, IsDiagramFamily E (![a, c, c'] i) :=
    Fin.forall_fin_succ.2 ⟨h.lower, Fin.forall_fin_two.2 ⟨h.left, h.right⟩⟩
  have hr₃ : ∀ i, range (range ∘ ![a, c, c'] i) =
      range (range ∘ ((bandQuadruple hm).curve ∘ ![0, 1, 2]) i) :=
    Fin.forall_fin_succ.2 ⟨rfl, Fin.forall_fin_two.2 ⟨e0, e1⟩⟩
  exact ⟨hF₃.of_range_eq hd hr₃, IsBlock.of_range_eq hF₃ hd hr₃ _ (hB.face he (by norm_num))⟩

omit hk in
/-- **Short steps against background families**: background families have tips outside the bands of
the step. -/
theorem eventually_isWitnessedStep (hc : IsDiagramFamily E c) (hc' : IsDiagramFamily E c')
    {G : Fin E.d → ℝ × ℝ → E.Surface} (hG : IsBandFamily (range E.w) G)
    (h0 : ∀ i, range (c i) = range fun t => G i (t, 0)) {r : ℝ} (hr : 0 < r) (hr1 : r < 1)
    (h1 : ∀ i, range (c' i) = range fun t => G i (t, r * Real.sin t)) :
    ∀ᶠ t in backgrounds E c, IsWitnessedStep E t c c' ∧ IsJoinedPair E t c := by
  obtain ⟨ρ, hrρ, hρ1⟩ := exists_between hr1
  have hρ := hr.trans hrρ
  let C : Set E.Surface := ⋃ i, G i '' (Icc 0 (2 * π) ×ˢ Icc (-ρ) ρ)
  have hC : ∀ i s y, |y| ≤ ρ → G i (s, y) ∈ C := fun i s y hy => by
    obtain ⟨s', hs', e⟩ := (hG.isBandSystem.periodic i y).exists_mem_Ico₀ Real.two_pi_pos s
    exact mem_iUnion.2 ⟨i, (s', y), ⟨Ico_subset_Icc_self hs', abs_le.1 hy⟩, e.symm⟩
  have hCw : Disjoint (range E.w) C := disjoint_iUnion_right.2 fun i => disjoint_left.2 (by
    rintro _ hw ⟨p, hp, rfl⟩
    exact hG.notMem i p ((abs_le.2 hp.2).trans_lt hρ1) hw)
  have hCcl : IsClosed C := isClosed_iUnion_of_finite fun i =>
    ((isCompact_Icc.prod isCompact_Icc).image (hG.isBand i).contMDiff.continuous).isClosed
  filter_upwards [eventually_isBackground (e := c) (C := C)
    (X := ⋃ i, {G i (0, 0), G i (π, 0)}) (F := {c, c'}) hCcl hCw
    (finite_iUnion fun i => (finite_singleton _).insert _) ((finite_singleton _).insert _) (by
      rintro _ (rfl | rfl)
      exacts [hc, hc'])] with t ht
  obtain ⟨Q, hQ, hQC, hwit⟩ := ht.hasTips.exists_isCircleWitness ht.isDiagramFamily hc
    (iUnion_subset fun i => by
      rw [h0]
      rintro _ ⟨s, rfl⟩
      exact hC i s 0 (by simpa using hρ.le))
  have hlt : ∀ {y : ℝ}, |y| < 1 → |ρ * y| < ρ := fun {y} hy => by
    rw [abs_mul, abs_of_pos hρ]
    exact mul_lt_of_lt_one_right hρ hy
  have hx := crosses_swap (ht.crosses c (.inl rfl))
  have hx' := crosses_swap (ht.crosses c' (.inr rfl))
  refine ⟨⟨ht.isDiagramFamily, hc, hc', hx, hx', Q, fun i p => G i (p.1, ρ * p.2), r / ρ,
    div_pos hr hρ, (div_lt_one hρ).2 hrρ, hQ, hwit, ⟨fun i => Surgery.isBand_scale (hG.isBand i) hρ
      hρ1.le, fun i j p q hp hq e => hG.eq_of_apply_eq i j _ _ ((hlt hp).trans hρ1)
        ((hlt hq).trans hρ1) e, ?_⟩, fun i => by simpa using h0 i, fun i => ?_,
    fun i s hs hst => ?_⟩, ht.isDiagramFamily, hc, hx,
      isAdmissible_withCircles ht.isDiagramFamily hc hx hwit, ht.joined.symm⟩
  · rintro i p hp (hw | hq)
    · exact hG.notMem i _ ((hlt hp).trans hρ1) hw
    · exact disjoint_left.1 hQC hq (hC i _ _ (hlt hp).le)
  · rw [h1]
    refine congrArg range (funext fun s => ?_)
    dsimp only
    rw [← mul_assoc, mul_div_cancel₀ _ hρ.ne']
  · simp only [mul_zero] at hst
    refine disjoint_left.1 ht.disjoint (mem_iUnion.2 ⟨i, ?_⟩) hst
    obtain ⟨n, rfl⟩ := Real.sin_eq_zero_iff.1 hs
    obtain ⟨m, rfl | rfl⟩ := n.even_or_odd'
    · left
      rw [← (hG.isBand i).periodic_int m 0 0]
      congr 2
      push_cast
      ring
    · right
      rw [mem_singleton_iff, ← (hG.isBand i).periodic_int m π 0]
      congr 2
      push_cast
      ring

variable {R : (Fin E.d → Circle → E.Surface) → (Fin E.d → Circle → E.Surface) → Prop}

/-- **Moves of one family** that keep a witness keep the property. -/
theorem IsStepProperty.iff_of_witnessedMove (hR : IsStepProperty E R) (h : IsJoinedPair E a c)
    (hc' : IsDiagramFamily E c') (hx' : CurveFamily.Crosses a c')
    (hm : IsWitnessedMove E (↑(∅ : Finset E.Surface)) a c c') :
    IsJoinedPair E a c' ∧ (R a c ↔ R a c') ∧ (R c a ↔ R c' a) := by
  have hE : ∀ {b}, IsDiagramFamily (withCircles h.lower h.upper h.crosses) b →
      IsDiagramFamily E b := fun hb => ⟨hb.1, hb.2, hb.3, hb.4⟩
  have hw : ∀ {b : Fin E.d → Circle → E.Surface}, IsDiagramFamily E b →
      CurveFamily.Crosses a b → (∃ Q, IsCircleWitness (range E.w) Q a b) →
      MOV.SystemsJoined (range E.w) a b → IsJoinedPair E a b := fun hb hx ⟨Q, hQ⟩ hj =>
    ⟨h.lower, hb, hx, isAdmissible_withCircles h.lower hb hx hQ, hj⟩
  obtain ⟨Q, hQ, hwc'⟩ := hm.exists_witness (Finset.finite_toSet _)
  suffices key : MOV.SystemsJoined (range E.w) a c' ∧ (R a c ↔ R a c') ∧ (R c a ↔ R c' a) from
    ⟨hw hc' hx' ⟨Q, hwc'⟩ key.1, key.2⟩
  refine rel_of_witnessedMove (D := withCircles h.lower h.upper h.crosses)
    (T := fun c₀ c₁ => MOV.SystemsJoined (range E.w) a c₀ → MOV.SystemsJoined (range E.w) a c₁ ∧
      (R a c₀ ↔ R a c₁) ∧ (R c₀ a ↔ R c₁ a)) (fun c₀ c₁ h₀ h₁ x₀ x₁ hwit _ hr hj => ?_)
    (fun c₀ c₁ c₂ _ _ h₀₁ h₁₂ hj => ?_) (fun Q c₀ c₁ G h₀ h₁ x₀ x₁ hQ hwit hG e₀ e₁ hoff hj => ?_)
    ⟨h.upper.1, h.upper.2, h.upper.3, h.upper.4⟩ ⟨hc'.1, hc'.2, hc'.3, hc'.4⟩ h.crosses hx' hm
    h.joined
  · have hj' := hj.trans (systemsJoined_of_range_eq hk (hE h₀) (hE h₁) hr)
    obtain ⟨Q, -, hQ⟩ := hwit
    have p₀ := hw (hE h₀) x₀ ⟨Q, hQ⟩ hj
    have p₁ : IsJoinedPair E a c₁ := hw (hE h₁) x₁ ⟨Q, by
      obtain ⟨hd, F, G, hF, hG, hW⟩ := hQ
      exact ⟨by rwa [circleSet_eq_of_range_eq hr], F, G, hF, hG.trans hr.symm, hW⟩⟩ hj'
    exact ⟨hj', ⟨hR.of_range_eq p₀ p₁ rfl hr, hR.of_range_eq p₁ p₀ rfl hr.symm⟩,
      ⟨hR.of_range_eq p₀.symm p₁.symm hr rfl, hR.of_range_eq p₁.symm p₀.symm hr.symm rfl⟩⟩
  · obtain ⟨j₁, i₁, i₁'⟩ := h₀₁ hj
    obtain ⟨j₂, i₂, i₂'⟩ := h₁₂ j₁
    exact ⟨j₂, i₁.trans i₂, i₁'.trans i₂'⟩
  · have hs : IsWitnessedStep E a c₀ c₁ :=
      ⟨h.lower, hE h₀, hE h₁, x₀, x₁, Q, G, 1 / 4, by norm_num, by norm_num, hQ, hwit,
        by simpa using hG, e₀, e₁, hoff⟩
    have hj' := hj.trans (hs.joined hk)
    have p₀ := hw (hE h₀) x₀ ⟨Q, hwit⟩ hj
    obtain ⟨Q', -, -, -, -, -, hwit', -⟩ := hs.symm.exists_bands
    have p₁ := hw (hE h₁) x₁ ⟨Q', hwit'⟩ hj'
    exact ⟨hj', ⟨hR.upper hs p₀, hR.upper hs.symm p₁⟩, ⟨hR.lower hs p₀.symm,
      hR.lower hs.symm p₁.symm⟩⟩

/-- **Isotopies keep the property.** -/
theorem IsStepProperty.iff_of_isotopy (hR : IsStepProperty E R) (h : IsJoinedPair E a c)
    (h' : IsJoinedPair E a' c') (Ha : IsSmoothCircleIsotopy (range E.w) a a')
    (Hc : IsSmoothCircleIsotopy (range E.w) c c') : R a c ↔ R a' c' := by
  have hD : ∀ {b}, IsDiagramFamily E b →
      IsDiagramFamily (withCircles h.lower h.upper h.crosses) b := fun hb =>
    ⟨hb.1, hb.2, hb.3, hb.4⟩
  obtain ⟨a₁, c₁, ha₁, hc₁, x₁, x₂, x₃, M₁, M₂, M₃, M₄⟩ := exists_witnessed_segments
    (D := withCircles h.lower h.upper h.crosses) h.isAdmissible (z := ↑(∅ : Finset E.Surface))
    (Finset.finite_toSet _) (by simp) (hD h'.lower) (hD h'.upper) h'.crosses h'.isAdmissible
    (by simpa using Ha) (by simpa using Hc)
  have hE : ∀ {b}, IsDiagramFamily (withCircles h.lower h.upper h.crosses) b →
      IsDiagramFamily E b := fun hb => ⟨hb.1, hb.2, hb.3, hb.4⟩
  obtain ⟨p₁, -, e₁⟩ := hR.iff_of_witnessedMove hk h.symm (hE ha₁) (crosses_swap x₁) M₁
  obtain ⟨p₂, e₂, -⟩ := hR.iff_of_witnessedMove hk p₁.symm (hE hc₁) x₂ M₂
  obtain ⟨p₃, -, e₃⟩ := hR.iff_of_witnessedMove hk p₂.symm h'.lower (crosses_swap x₃) M₃
  exact e₁.trans (e₂.trans (e₃.trans (hR.iff_of_witnessedMove hk p₃.symm h'.upper h'.crosses
    M₄).2.1))

/-- **All admissible pairs of joined families** have a property that moves keep. -/
theorem IsMoveProperty.of_isJoinedPair (hR : IsMoveProperty E R) (h : IsJoinedPair E a c) :
    R a c := by
  have hs := fun {b : Fin E.d → Circle → E.Surface} (h : IsDiagramFamily E b) =>
    (isDiagramFamily_iff_isSystem hk).1 h
  suffices key : ∀ {a c : Fin E.d → Circle → E.Surface}, IsDiagramFamily E a →
      MOV.SystemsJoined (range E.w) a c → ∀ {a' : Fin E.d → Circle → E.Surface},
      IsJoinedPair E a' c → IsSmoothCircleIsotopy (range E.w) a a' → R a' c from
    key h.lower h.joined h ((hs h.lower).isSmoothCircleIsotopy rfl)
  intro a c ha hj
  induction hj with
  | refl =>
    intro a' h Ha
    obtain ⟨b, b', hb, i, i', hu⟩ := hR.translate ha
    exact (hR.iff_of_isotopy hk hb h (MOV.isSmoothCircleIsotopy_trans i Ha) i').1 hu
  | @tail e e' he hst ih =>
    intro a' h Ha
    have hes := (isDiagramFamily_iff_isSystem hk).2 hst.1
    obtain ⟨v, hv, xv, xv', hav, hDv, hDv'⟩ := exists_wound_two hk ha hes h.upper
    have hvj := MOV.SystemsJoined.symm (.single ⟨hs ha, hs hv, .inl hav⟩)
    have p : IsJoinedPair E v e := ⟨hv, hes, xv, hDv, hvj.trans he⟩
    have p' : IsJoinedPair E v e' := ⟨hv, h.upper, xv', hDv', hvj.trans (he.tail hst)⟩
    have h₁ := ih p hav
    have h₂ : R v e' := by
      rcases hst.2.2 with hi | hi
      · exact (hR.iff_of_isotopy hk p p' ((hs hv).isSmoothCircleIsotopy rfl) hi).1 h₁
      · obtain ⟨b, b₀, b₁, q, q', i, i₀, i₁, hb⟩ := hR.slide p p' hi
        exact (hR.iff_of_isotopy hk p' q' i i₁).2 (hb ((hR.iff_of_isotopy hk p q i i₀).1 h₁))
    exact (hR.iff_of_isotopy hk p' h (MOV.isSmoothCircleIsotopy_trans
      (MOV.isSmoothCircleIsotopy_symm hav) Ha) ((hs h.upper).isSmoothCircleIsotopy rfl)).1 h₂

end RefinedNotions.SignedNaturality
