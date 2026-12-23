/-
The tangles of a blow down with standard ends.
-/
import Canon.Lemmas.FiniteTypeFoundations.FiniteType.CircleReversal
import Canon.Lemmas.StatementNotions.BlowDown.Pair

/-!
# Putting in and erasing a twisted circle

Two morphisms of the category of tangles that differ by a circle, twisted together with some
strands, have tangles on which surgery gives one tangle.

Route: the tangle with the circle and its image without the circle are moved to standard ends by a
shear which is the identity at the height of the circle.

## Main results

* `StatementNotions.BlowDown.exists_withCircle`: a tangle with the circle.
* `StatementNotions.BlowDown.exists_withoutCircle`: a tangle without it.
-/

open Set Filter Topology CategoryTheory MonoidalCategory
open Real (smoothTransition)
open scoped ContDiff
open TangleB (RibbonCat FramedHom IsXShear IsIncrDiffeo xShearMap xShearVec)
open TangleB.RibbonCat (ofList twistedCircle)
open FiniteTypeFoundations

noncomputable section

namespace StatementNotions.BlowDown

/-- The shear that is `b` below, `t` above and the identity between the levels `lo` and `hi`. -/
def endShear (b t : ℝ → ℝ) (lo hi H : ℝ) (p : ℝ × ℝ) : ℝ :=
  p.1 + smoothTransition ((lo - p.2) * (2 / lo)) * (b p.1 - p.1) +
    smoothTransition ((p.2 - hi) * (2 / (H - hi))) * (t p.1 - p.1)

variable {b t : ℝ → ℝ} {lo hi H w : ℝ}

/-- Between the two levels the shear is the identity. -/
theorem endShear_band (hlo : 0 < lo) (hhi : hi < H) {z : ℝ} (h1 : lo ≤ z) (h2 : z ≤ hi) (x : ℝ) :
    endShear b t lo hi H (x, z) = x := by
  have e1 : (lo - z) * (2 / lo) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  have e2 : (z - hi) * (2 / (H - hi)) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by linarith) (div_nonneg two_pos.le (by linarith))
  simp [endShear, smoothTransition.zero_of_nonpos e1, smoothTransition.zero_of_nonpos e2]

/-- Near the bottom the shear is `b`. -/
theorem endShear_low (hlo : 0 < lo) (hlh : lo ≤ hi) (hhi : hi < H) {z : ℝ} (hz : z ≤ lo / 2)
    (x : ℝ) : endShear b t lo hi H (x, z) = b x := by
  have e1 : 1 ≤ (lo - z) * (2 / lo) := by
    rw [mul_div_assoc', le_div_iff₀ hlo]; linarith
  have e2 : (z - hi) * (2 / (H - hi)) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by linarith) (div_nonneg two_pos.le (by linarith))
  simp [endShear, smoothTransition.one_of_one_le e1, smoothTransition.zero_of_nonpos e2]

/-- Near the top the shear is `t`. -/
theorem endShear_high (hlo : 0 < lo) (hlh : lo ≤ hi) (hhi : hi < H) {z : ℝ}
    (hz : (hi + H) / 2 ≤ z) (x : ℝ) : endShear b t lo hi H (x, z) = t x := by
  have e1 : (lo - z) * (2 / lo) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  have e2 : 1 ≤ (z - hi) * (2 / (H - hi)) := by
    rw [mul_div_assoc', le_div_iff₀ (by linarith)]; linarith
  simp [endShear, smoothTransition.zero_of_nonpos e1, smoothTransition.one_of_one_le e2]

/-- It is a horizontal shear. -/
theorem isXShear_endShear (hlo : 0 < lo) (hlh : lo ≤ hi) (hhi : hi < H) (hb : IsIncrDiffeo b)
    (ht : IsIncrDiffeo t) (hb0 : b 0 = 0) (ht0 : t 0 = 0) (hbw : b w = w) (htw : t w = w) :
    IsXShear (endShear b t lo hi H) w where
  contDiff := by
    have h := smoothTransition.contDiff (n := (⊤ : ℕ∞))
    have hb' := hb.contDiff
    have ht' := ht.contDiff
    unfold endShear
    fun_prop
  isIncrDiffeo z := by
    rcases le_total z hi with hz | hz
    · have e : (fun x => endShear b t lo hi H (x, z)) =
          fun x => x + smoothTransition ((lo - z) * (2 / lo)) * (b x - x) := funext fun x => by
        simp [endShear, smoothTransition.zero_of_nonpos (mul_nonpos_of_nonpos_of_nonneg
          (by linarith : z - hi ≤ 0) (div_nonneg two_pos.le (by linarith : 0 ≤ H - hi)))]
      rw [e]
      exact hb.lerp_id (smoothTransition.nonneg _) (smoothTransition.le_one _)
    · have e : (fun x => endShear b t lo hi H (x, z)) =
          fun x => x + smoothTransition ((z - hi) * (2 / (H - hi))) * (t x - x) :=
        funext fun x => by
          simp [endShear, smoothTransition.zero_of_nonpos (mul_nonpos_of_nonpos_of_nonneg
            (by linarith : lo - z ≤ 0) (by positivity : (0 : ℝ) ≤ 2 / lo))]
      rw [e]
      exact ht.lerp_id (smoothTransition.nonneg _) (smoothTransition.le_one _)
  apply_zero z := by simp [endShear, hb0, ht0]
  apply_width z := by simp [endShear, hbw, htw]

/-- The shear of a point with a vector. -/
def shearTangent (χ : ℝ × ℝ → ℝ) (q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) :
    (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) :=
  (xShearMap χ q.1, xShearVec χ q.1 q.2)

variable {χ : ℝ × ℝ → ℝ} {a c : ℕ} {x₀ r z₀ h : ℝ} {n : ℤ}

/-- A shear that is the identity on a band is the identity there to the first order. -/
theorem shearTangent_eq_self (hχ : ContDiff ℝ ∞ χ)
    (hid : ∀ x z, lo ≤ z → z ≤ hi → χ (x, z) = x) (hlh : lo < hi)
    {q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)} (h1 : lo ≤ q.1.2.2) (h2 : q.1.2.2 ≤ hi) :
    shearTangent χ q = q := by
  obtain ⟨p, v⟩ := q
  have hu : UniqueDiffWithinAt ℝ (univ ×ˢ Icc lo hi : Set (ℝ × ℝ)) (p.1, p.2.2) :=
    (uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hlh)) _ ⟨trivial, h1, h2⟩
  have hd : fderiv ℝ χ (p.1, p.2.2) = ContinuousLinearMap.fst ℝ ℝ ℝ := by
    rw [← ((hχ.differentiable (by simp)) _).fderivWithin hu,
      fderivWithin_congr (fun q hq => hid q.1 q.2 hq.2.1 hq.2.2) (hid _ _ h1 h2)]
    exact hasFDerivAt_fst.hasFDerivWithinAt.fderivWithin hu
  exact Prod.ext (Prod.ext (hid _ _ h1 h2) rfl)
    (Prod.ext (by show fderiv ℝ χ _ (v.1, v.2.2) = v.1; rw [hd]; rfl) rfl)

/-- A shear that is the identity at the band of the cylinder commutes with the twist. -/
theorem twistTangent_shearTangent (hh : 0 < h) (hχ : ContDiff ℝ ∞ χ)
    (hid : ∀ x z, z₀ - 2 * h ≤ z → z ≤ z₀ + 2 * h → χ (x, z) = x)
    (q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) :
    twistTangent x₀ r z₀ h n (shearTangent χ q) =
      shearTangent χ (twistTangent x₀ r z₀ h n q) := by
  obtain ⟨hz, hoff⟩ := twistTangent_band (x₀ := x₀) (z₀ := z₀) (r := r) (n := n) hh q
  rcases le_or_gt |q.1.2.2 - z₀| (2 * h) with hq | hq
  · obtain ⟨h1, h2⟩ := abs_le.1 hq
    rw [shearTangent_eq_self hχ hid (by linarith) (by linarith) (by linarith),
      shearTangent_eq_self hχ hid (by linarith) (by rw [hz]; linarith) (by rw [hz]; linarith)]
  · rw [hoff (by linarith), (twistTangent_band hh (shearTangent χ q)).2
      (show h < |q.1.2.2 - z₀| by linarith)]

variable {D D' : FramedTangleB a c}

/-- The points and vectors of a sheared tangle. -/
theorem sets_xShear (T : FramedTangleB a c) (hχ : IsXShear χ T.width) :
    (T.xShear χ hχ).toTangleB.orientedCarrier = shearTangent χ '' T.toTangleB.orientedCarrier ∧
      (T.xShear χ hχ).framing = shearTangent χ '' T.framing :=
  ⟨TangleB.orientedCarrier_xShear T.toTangleB hχ, FramedTangleB.framing_xShear T hχ⟩

/-- Renumbering the arcs keeps the points with their vectors. -/
theorem sets_renumberArcs (P : FramedTangleB a c) (π : Equiv.Perm (Fin a)) :
    (renumberArcs P π).toTangleB.orientedCarrier = P.toTangleB.orientedCarrier ∧
      (renumberArcs P π).framing = P.framing := by
  constructor <;> ext q <;> constructor
  · rintro (⟨i, hi⟩ | hq)
    exacts [Or.inl ⟨π i, hi⟩, Or.inr hq]
  · rintro (⟨i, hi⟩ | hq)
    · obtain ⟨l, rfl⟩ := π.surjective i
      exact Or.inl ⟨l, hi⟩
    · exact Or.inr hq
  · rintro (⟨i, hi⟩ | hq)
    exacts [Or.inl ⟨π i, hi⟩, Or.inr hq]
  · rintro (⟨i, hi⟩ | hq)
    · obtain ⟨l, rfl⟩ := π.surjective i
      exact Or.inl ⟨l, hi⟩
    · exact Or.inr hq

/-- Tangles with the same points and vectors in one box are isotopic with free ends. -/
theorem freeEndIsotopic_of_sets_eq {T T' : FramedTangleB a c} (hw : T.width = T'.width)
    (hh : T.height = T'.height)
    (hoc : T.toTangleB.orientedCarrier = T'.toTangleB.orientedCarrier)
    (hfr : T.framing = T'.framing) : T.FreeEndIsotopic T' :=
  (FramedTangleB.isReparam_of_orientedCarrier_eq_of_framing_eq hw hh hoc
    hfr).fixedEndIsotopic.isotopic.freeEndIsotopic

/-- The pair moved by the shear and renumbered. -/
theorem exists_sheared (hχ : IsXShear χ D.width) (hχ' : IsXShear χ D'.width)
    (π : Equiv.Perm (Fin a)) (hfit : RingFits D.toTangleB x₀ r z₀ h)
    (hid : ∀ x z, z₀ - 2 * h ≤ z → z ≤ z₀ + 2 * h → χ (x, z) = x)
    (hfree : ∀ p ∈ D.carrier, p ∉ ringZone x₀ r z₀ h)
    (hD : IsImageUnder (ringTwist x₀ r z₀ h n) D D') :
    (∀ p ∈ (renumberArcs (D.xShear χ hχ) π).carrier, p ∉ ringZone x₀ r z₀ h) ∧
      IsImageUnder (ringTwist x₀ r z₀ h n) (renumberArcs (D.xShear χ hχ) π)
        (renumberArcs (D'.xShear χ hχ') π) ∧
      ∀ e, (renumberArcs (D.xShear χ hχ) π).endPoint e =
        (renumberArcs (D'.xShear χ hχ') π).endPoint e := by
  have hh := hfit.half_pos
  have hlo := hfit.below
  have hhi := hfit.above
  have key : ∀ p v p' v' : ℝ × ℝ × ℝ,
      p' = ringTwist x₀ r z₀ h n p →
      v' = fderiv ℝ (ringTwist x₀ r z₀ h n) p v →
      xShearMap χ p' = ringTwist x₀ r z₀ h n (xShearMap χ p) ∧
        xShearVec χ p' v' =
          fderiv ℝ (ringTwist x₀ r z₀ h n) (xShearMap χ p)
            (xShearVec χ p v) := by
    rintro p v p' v' rfl rfl
    have e := twistTangent_shearTangent (x₀ := x₀) (r := r) (n := n) hh hχ.contDiff hid (p, v)
    exact ⟨(congrArg Prod.fst e).symm, (congrArg Prod.snd e).symm⟩
  refine ⟨fun p hp hz => ?_, ⟨hD.size_eq, fun i s hs => ?_, fun l s => ?_⟩, ?_⟩
  · have hp' : p ∈ (renumberArcs (D.xShear χ hχ) π).toTangleB.carrier := hp
    rw [← TangleB.image_fst_orientedCarrier, (sets_renumberArcs _ π).1] at hp'
    obtain ⟨q, hq, rfl⟩ := hp'
    rw [(sets_xShear D hχ).1] at hq
    obtain ⟨q₀, hq₀, rfl⟩ := hq
    have hzq : |q₀.1.2.2 - z₀| ≤ 2 * h := hz.2.2
    obtain ⟨z1, z2⟩ := abs_le.1 hzq
    have e := shearTangent_eq_self hχ.contDiff hid (by linarith) (q := q₀) (by linarith)
      (by linarith)
    have hm : q₀.1 ∈ D.carrier := by
      show q₀.1 ∈ D.toTangleB.carrier
      rw [← D.toTangleB.image_fst_orientedCarrier]
      exact ⟨q₀, hq₀, rfl⟩
    refine hfree _ hm ?_
    have e1 : xShearMap χ q₀.1 = q₀.1 := congrArg Prod.fst e
    rwa [← e1]
  · exact key _ _ _ _ (hD.arc (π i) s hs).1 (hD.arc (π i) s hs).2
  · exact key _ _ _ _ (hD.circle l s).1 (hD.circle l s).2
  · rintro ⟨i, b⟩
    have hb : (if b then (1 : ℝ) else 0) ∈ Icc (0 : ℝ) 1 := by cases b <;> simp
    show xShearMap χ (D.arc (π i) (if b then 1 else 0)) =
      xShearMap χ (D'.arc (π i) (if b then 1 else 0))
    rw [(hD.arc (π i) _ hb).1]
    have hl : D.arc (π i) (if b then 1 else 0) ∈ TangleB.endLines D.width D.height := by
      cases b
      exacts [D.arc_zero_mem _, D.arc_one_mem _]
    have hband : h < |(D.arc (π i) (if b then 1 else 0)).2.2 - z₀| := by
      rcases hl.2.2.2 with hz | hz <;> rw [hz]
      · exact lt_abs.2 (Or.inr (by linarith))
      · exact lt_abs.2 (Or.inl (by linarith))
    have e := (twistTangent_band (x₀ := x₀) (r := r) (n := n) hh
      (D.arc (π i) (if b then 1 else 0), 0)).2 hband
    exact congrArg (xShearMap χ) (congrArg Prod.fst e).symm

variable {g f k : ℕ}

/-- A linear rescaling keeps standard ends. -/
theorem exists_rescaled {S : FramedTangleB (g + f) k} (hS : HasStandardEnds S) {W H : ℝ}
    (hW : 0 < W) (hH : 0 < H) : ∃ T : FramedTangleB (g + f) k,
      S.FreeEndIsotopic T ∧ T.width = W ∧ T.height = H ∧ HasStandardEnds T := by
  have hf := FramedTangleB.isIncrDiffeo_const_mul (div_pos hW S.width_pos)
  have hg := FramedTangleB.isIncrDiffeo_const_mul (div_pos hH S.height_pos)
  refine ⟨S.rescale _ _ hf hg (mul_zero _) (mul_zero _),
    (S.isRescaling_rescale hf hg _ _).isotopic.freeEndIsotopic,
    div_mul_cancel₀ W S.width_pos.ne', div_mul_cancel₀ H S.height_pos.ne', fun a b => ?_⟩
  rw [← hS a b]
  have := S.width_pos
  have := S.height_pos
  simp only [boxToCube]
  show !₂[2 * (W / S.width * (S.endPoint (finSumFinEquiv a, b)).1) / (W / S.width * S.width) - 1,
    (S.endPoint (finSumFinEquiv a, b)).2.1,
    2 * (H / S.height * (S.endPoint (finSumFinEquiv a, b)).2.2) / (H / S.height * S.height) - 1]
      = _
  field_simp

/-- The two tangles of a blow down have the same end points. -/
theorem endPoint_eq_of_isImageUnder (hfit : RingFits D.toTangleB x₀ r z₀ h)
    (hfree : ∀ p ∈ D.carrier, p ∉ ringZone x₀ r z₀ h)
    (hD : IsImageUnder (ringTwist x₀ r z₀ h n) D D') (e : Fin a × Bool) :
    D.endPoint e = D'.endPoint e := by
  have hid : ∀ w, IsXShear Prod.fst w := fun w =>
    ⟨contDiff_fst, fun _ => TangleB.isIncrDiffeo_id, fun _ => rfl, fun _ => rfl⟩
  exact (exists_sheared (hid _) (hid _) (Equiv.refl _) hfit (fun _ _ _ _ => rfl) hfree hD).2.2 e

variable {ε : ℤ} {v w p u : List Bool}

/-- **A twisted circle is put in.**  For a tangle with standard ends there is one with the circle
that has the same surgery. -/
theorem exists_withCircle (hε : ε = 1 ∨ ε = -1) (L : ofList v ⟶ ofList w ⊗ ofList p)
    (U : ofList w ⊗ ofList p ⟶ ofList u) {S' : FramedTangleB (g + f) k}
    (hS' : HasStandardEnds S') (hcl : (FramedHom.stacking.real (L ≫ U)).IsClassOf S') :
    ∃ (S : FramedTangleB (g + f) (k + 1)) (T : FramedTangleB (g + f) k),
      (FramedHom.stacking.real (L ≫ twistedCircle ε w ▷ ofList p ≫ U)).IsClassOf S ∧
        SameSurgery S T ∧ T.FreeEndIsotopic S' := by
  obtain ⟨a, c, D, D', z₀, hfit, hfree, hv, hbb, himg, hring, hD'⟩ :=
    exists_isClassOf_withRing_twisted hε L U
  obtain ⟨he', hm'⟩ := hcl
  obtain ⟨he, hm⟩ := hD'
  obtain ⟨rfl, rfl⟩ := FramedHom.mk_components he he' (hm.symm.trans hm')
  have hiso : D'.FreeEndIsotopic S' :=
    (FramedHom.mk_eq_mk_iff he he').1 (hm.symm.trans hm')
  obtain ⟨T, hT, hTw, hTh, hTs⟩ := exists_rescaled hS' D.width_pos D.height_pos
  obtain ⟨χ₀, hχ₀, -, -, hfix⟩ := (hiso.trans hT).exists_xShear_fixedEndIsotopic
    (himg.size_eq.1.trans hTw.symm) (himg.size_eq.2.trans hTh.symm)
  obtain ⟨π, -, hend⟩ := exists_renumber_fixedEndIsotopic hfix.symm
  have hlo : 0 < z₀ - 2 * (1 / 8) := by linarith [hfit.below]
  have hhi : z₀ + 2 * (1 / 8) < D.height := hfit.above
  have hlh : z₀ - 2 * (1 / 8) ≤ z₀ + 2 * (1 / 8) := by linarith
  set b := fun x => χ₀ (x, 0)
  set t := fun x => χ₀ (x, D.height)
  set χ := endShear b t (z₀ - 2 * (1 / 8)) (z₀ + 2 * (1 / 8)) D.height
  have hχ : IsXShear χ D.width := by
    refine isXShear_endShear hlo hlh hhi (hχ₀.isIncrDiffeo 0) (hχ₀.isIncrDiffeo _)
      (hχ₀.apply_zero 0) (hχ₀.apply_zero _) ?_ ?_ <;>
      (rw [← himg.size_eq.1]; exact hχ₀.apply_width _)
  have hχ' : IsXShear χ D'.width := himg.size_eq.1.symm ▸ hχ
  have hid : ∀ x z, z₀ - 2 * (1 / 8) ≤ z → z ≤ z₀ + 2 * (1 / 8) → χ (x, z) = x :=
    fun x z h1 h2 => endShear_band hlo hhi h1 h2 x
  obtain ⟨hfree₁, himg₁, hends⟩ := exists_sheared hχ hχ' π hfit hid hfree himg
  set D₁ := renumberArcs (D.xShear χ hχ) π
  set D₁' := renumberArcs (D'.xShear χ hχ') π
  have hfit₁ : RingFits D₁.toTangleB 1 (1 / 2) z₀ (1 / 8) :=
    ⟨hfit.radius_pos, hfit.half_pos, hfit.left, hfit.right, hfit.depth, hfit.below, hfit.above⟩
  -- standard ends
  have hend₁ : ∀ e, D₁.endPoint e = T.endPoint e := by
    rintro ⟨i, s⟩
    rw [hends, ← hend]
    show xShearMap χ (D'.endPoint (π i, s)) = xShearMap χ₀ (D'.endPoint (π i, s))
    refine Prod.ext ?_ rfl
    show χ _ = χ₀ _
    rcases (D'.toTangleB.endPoint_mem_endLines (π i, s)).2.2.2 with hz | hz <;> rw [hz]
    · exact endShear_low hlo hlh hhi (by linarith) _
    · rw [himg.size_eq.2]
      exact endShear_high hlo hlh hhi (by linarith) _
  have hst : HasStandardEnds (withRing D₁ ε hfit₁ hfree₁) := fun a s => by
    rw [← hTs a s, ← hend₁]
    simp only [boxToCube, hTw, hTh]
    rfl
  have hdrop : (dropCircle (withRing D₁ ε hfit₁ hfree₁) 0).toTangleB.carrier =
      D₁.toTangleB.carrier := by
    simp only [TangleB.carrier, dropCircle, withRing, Fin.succAbove_zero, Fin.cons_succ]
  obtain ⟨B, B', F, hB, hB', hF, hFt⟩ := sameSurgery_dropCircle (R := withRing D₁ ε hfit₁ hfree₁)
    (R' := D₁') (j := 0) hε ⟨hfit₁.radius_pos, hfit₁.half_pos, hfit₁.left, hfit₁.right,
      hfit₁.depth, hfit₁.below, hfit₁.above⟩ (fun _ => rfl) (fun _ => rfl)
    (fun p hp => hfree₁ p (hdrop ▸ hp))
    (isImageUnder_dropCircle_withRing hfit₁ hfree₁ himg₁) hst
    (fun i => (hv.xShear hχ (δ := min ((z₀ - 2 * (1 / 8)) / 2)
      ((D.height - (z₀ + 2 * (1 / 8))) / 2)) (lt_min (by linarith) (by linarith))
      (fun x z hz => by
        show endShear b t _ _ _ (x, z) = endShear b t _ _ _ (x, 0)
        rw [endShear_low hlo hlh hhi (hz.trans (min_le_left _ _)),
          endShear_low hlo hlh hhi (by linarith)])
      (fun x z hz => by
        have := min_le_right ((z₀ - 2 * (1 / 8)) / 2) ((D.height - (z₀ + 2 * (1 / 8))) / 2)
        show endShear b t _ _ _ (x, z) = endShear b t _ _ _ (x, _)
        rw [endShear_high hlo hlh hhi (by linarith),
          endShear_high hlo hlh hhi (by linarith)])) (π i))
    (fun i => (hbb.xShear hχ) (π i))
  have hD₁' : D'.FreeEndIsotopic D₁' :=
    (D'.freeEndIsotopic_xShear hχ').trans (freeEndIsotopic_of_sets_eq rfl rfl
      (sets_renumberArcs _ π).1.symm (sets_renumberArcs _ π).2.symm)
  refine ⟨_, D₁', hring.of_freeEndIsotopic ?_, ⟨B, B', F,
    hB.reverse_circles fun l => decide (l = 0 ∧ ε = -1), hB', hF, hFt⟩, hD₁'.symm.trans hiso⟩
  set R := (withRing D ε hfit hfree).reverse (fun _ => false)
    fun l => decide (l = 0 ∧ ε = -1) with hR
  have hbandring : ∀ q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ), q.1.2.2 = z₀ → shearTangent χ q = q :=
    fun q hq => shearTangent_eq_self hχ.contDiff hid (by linarith) (by linarith) (by linarith)
  have hχR : IsXShear χ R.width := hχ
  refine (R.freeEndIsotopic_xShear (χ := χ) hχR).trans (freeEndIsotopic_of_sets_eq rfl rfl ?_ ?_)
  · rw [orientedCarrier_reverse_withRing hε, (sets_renumberArcs _ π).1, (sets_xShear D hχ).1,
      (sets_xShear R hχR).1, hR, orientedCarrier_reverse_withRing hε, image_union]
    refine congrArg _ ((image_congr fun q hq => hbandring q ?_).trans (image_id' _))
    obtain ⟨s, κ, -, rfl⟩ := hq
    rfl
  · rw [framing_reverse_withRing, (sets_renumberArcs _ π).2, (sets_xShear D hχ).2,
      (sets_xShear R hχR).2, hR, framing_reverse_withRing, image_union]
    refine congrArg _ ((image_congr fun q hq => hbandring q ?_).trans (image_id' _))
    obtain ⟨s, rfl⟩ := hq
    rfl

/-- **A twisted circle is erased.**  For a tangle with the circle and standard ends there is one
without it on which surgery can be done. -/
theorem exists_withoutCircle (hε : ε = 1 ∨ ε = -1) (L : ofList v ⟶ ofList w ⊗ ofList p)
    (U : ofList w ⊗ ofList p ⟶ ofList u) {S : FramedTangleB (g + f) k} (hS : HasStandardEnds S)
    (hcl : (FramedHom.stacking.real (L ≫ twistedCircle ε w ▷ ofList p ≫ U)).IsClassOf S) :
    ∃ (c : ℕ) (S' : FramedTangleB (g + f) c) (x : CobordismClass g f),
      (FramedHom.stacking.real (L ≫ U)).IsClassOf S' ∧ IsPresentedClass S' x := by
  obtain ⟨a, c, D, D', z₀, hfit, hfree, -, -, himg, hring, hD'⟩ :=
    exists_isClassOf_withRing_twisted hε L U
  set R := (withRing D ε hfit hfree).reverse (fun _ => false)
    fun l => decide (l = 0 ∧ ε = -1)
  obtain ⟨he, hm⟩ := hring
  obtain ⟨he', hm'⟩ := hcl
  obtain ⟨rfl, rfl⟩ := FramedHom.mk_components he he' (hm.symm.trans hm')
  have hiso : R.FreeEndIsotopic S := (FramedHom.mk_eq_mk_iff he he').1 (hm.symm.trans hm')
  obtain ⟨T, hT, hTw, hTh, hTs⟩ := exists_rescaled hS D.width_pos D.height_pos
  obtain ⟨χ, hχ, -, -, hfix⟩ :=
    (hiso.trans hT).exists_xShear_fixedEndIsotopic hTw.symm hTh.symm
  obtain ⟨π, -, hend⟩ := exists_renumber_fixedEndIsotopic hfix.symm
  have hχ' : IsXShear χ D'.width := by rw [himg.size_eq.1]; exact hχ
  have hst : HasStandardEnds (renumberArcs (D'.xShear χ hχ') π) := fun i s => by
    rw [← hTs i s, ← hend]
    simp only [boxToCube]
    show _ = !₂[2 * (xShearMap χ (R.endPoint (π (finSumFinEquiv i), s))).1 / T.width - 1,
      (xShearMap χ (R.endPoint (π (finSumFinEquiv i), s))).2.1,
      2 * (xShearMap χ (R.endPoint (π (finSumFinEquiv i), s))).2.2 / T.height - 1]
    rw [show R.endPoint (π (finSumFinEquiv i), s) = D.endPoint (π (finSumFinEquiv i), s) from rfl,
      endPoint_eq_of_isImageUnder hfit hfree himg, hTw, hTh, ← himg.size_eq.1, ← himg.size_eq.2]
    rfl
  obtain ⟨S', x, -, hiso', hx⟩ := exists_freeEndIsotopic_isPresentedClass hst
  have hπ : (D'.xShear χ hχ').FreeEndIsotopic (renumberArcs (D'.xShear χ hχ') π) :=
    freeEndIsotopic_of_sets_eq rfl rfl (sets_renumberArcs _ π).1.symm
      (sets_renumberArcs _ π).2.symm
  have hS' := hD'.of_freeEndIsotopic (((D'.freeEndIsotopic_xShear hχ').trans hπ).trans hiso')
  exact ⟨_, S', x, hS', hx⟩

end StatementNotions.BlowDown

end
