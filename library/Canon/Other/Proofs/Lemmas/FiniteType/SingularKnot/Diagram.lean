import Canon.Other.Proofs.Lemmas.FiniteType.Resolution.Basic
import Canon.Other.Proofs.Lemmas.FiniteType.SingularKnot.Direction
import Canon.Other.Proofs.Lemmas.Knot.CircleParameters
import Canon.Other.Proofs.Lemmas.Knot.ProjectionCode
import Canon.Other.Proofs.Lemmas.Knot.SkeinRealisation.Visits
import Canon.Other.Proofs.Lemmas.Knot.DiagramCode.SwitchProjection

/-!
# The resolutions of a singular knot on one diagram

Lifting the branches at the double points along a direction of general position gives knots with
one shadow. So there is a code with a positive crossing for each double point whose switches at
these crossings are codes of all the resolutions.
-/

noncomputable section

open Set Filter Function Topology
open scoped ContDiff

namespace Canon.SingularKnot

open GeneralPosition

/-- The direction that the shear by `v` makes vertical. -/
def projectionDirection (v : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) := !₂[-v.1, -v.2, 1]

lemma tilt_add_smul_projectionDirection (v : ℝ × ℝ) (x : EuclideanSpace ℝ (Fin 3)) (r : ℝ) :
    tilt v (x + r • projectionDirection v) = tilt v x := by
  ext <;> simp [tilt, projectionDirection] <;> ring

lemma tripleProduct_projectionDirection (v : ℝ × ℝ) (a b : EuclideanSpace ℝ (Fin 3)) (r : ℝ) :
    tripleProduct a b (r • projectionDirection v) =
      r * Link.planeCross (tilt v a) (tilt v b) := by
  simp [tripleProduct, Matrix.det_fin_three, Link.planeCross, tilt, projectionDirection]
  ring

/-- The curve lifted by `u φ` along the direction of the projection. -/
def lift (S : SingularKnot) (v : ℝ × ℝ) (φ : ℝ → ℝ) (u t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  S.toFun t + (u * φ t) • projectionDirection v

lemma coe_eq_of_sameParam {p q : Fin 1 × ℝ} (h : SameParam p q) : (p.2 : UnitAddCircle) = q.2 := by
  obtain ⟨-, k, hk⟩ := h
  refine (QuotientAddGroup.eq).mpr (AddSubgroup.mem_zmultiples_iff.mpr ⟨k, ?_⟩)
  rw [hk]
  simp

variable (S : SingularKnot) {v : ℝ × ℝ}

lemma toFun_eq_of_coe_eq {x y : ℝ} (h : (x : UnitAddCircle) = y) : S.toFun x = S.toFun y :=
  CircleParam.eq_of_coe_eq S.periodic h

/-- Heights that lift the branches at each double point to crossings of prescribed signs. -/
lemma exists_lifting
    (hv : ∀ s t : ℝ, S.toFun s = S.toFun t → (s : UnitAddCircle) ≠ t →
      Link.planeCross (tilt v (deriv S.toFun s)) (tilt v (deriv S.toFun t)) ≠ 0)
    (ε : S.doublePoints → ℤˣ) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ Periodic φ 1 ∧ ∀ (p : S.doublePoints) (s t : ℝ),
      S.toFun s = p → S.toFun t = p → (s : UnitAddCircle) ≠ t → 0 < ((ε p : ℤ) : ℝ) *
        ((φ s - φ t) * Link.planeCross (tilt v (deriv S.toFun s)) (tilt v (deriv S.toFun t))) := by
  choose a b hab ha hb using fun p : S.doublePoints => mem_doublePoints.mp p.2
  let c : S.doublePoints → ℝ := fun p =>
    Link.planeCross (tilt v (deriv S.toFun (a p))) (tilt v (deriv S.toFun (b p)))
  have hc : ∀ p, c p ≠ 0 := fun p => hv _ _ ((ha p).trans (hb p).symm) (hab p)
  obtain ⟨ψ, hψ, hper, hval⟩ := exists_periodic_eq (Sum.elim a b)
    (by
      rintro (p | p) (q | q) h <;> simp only [Sum.elim_inl, Sum.elim_inr] at h <;>
        have e := S.toFun_eq_of_coe_eq h <;> simp only [ha, hb] at e <;> obtain rfl := Subtype.ext e
      · rfl
      · exact absurd h (hab p)
      · exact absurd h.symm (hab p)
      · rfl)
    (Sum.elim (fun p => (((ε p : ℤ) : ℝ) * c p) • !₂[(0 : ℝ), 0, 1]) (fun _ => 0))
  refine ⟨fun t => ψ t 2, contDiff_euclidean.1 hψ 2, fun t => by simp [hper t],
    fun p s t hs ht hne => ?_⟩
  have hva : ∀ x : ℝ, (x : UnitAddCircle) = a p → ψ x 2 = ((ε p : ℤ) : ℝ) * c p :=
    fun x hx => by simp [hval (Sum.inl p) x hx]
  have hvb : ∀ x : ℝ, (x : UnitAddCircle) = b p → ψ x 2 = 0 :=
    fun x hx => by simp [hval (Sum.inr p) x hx]
  have hloc : ∀ x, S.toFun x = p →
      (x : UnitAddCircle) = a p ∨ (x : UnitAddCircle) = b p := fun x hx => by
    rcases S.eq_or_eq x (a p) (b p) (hx.trans (ha p).symm) (hx.trans (hb p).symm) with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd h (hab p)
  have hsq : ((ε p : ℤ) : ℝ) * ((ε p : ℤ) : ℝ) = 1 := by
    rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]
    simp
  have hpos : 0 < ((ε p : ℤ) : ℝ) * (((ε p : ℤ) : ℝ) * c p * c p) := by
    rw [show ((ε p : ℤ) : ℝ) * (((ε p : ℤ) : ℝ) * c p * c p) =
      ((ε p : ℤ) : ℝ) * ((ε p : ℤ) : ℝ) * (c p * c p) by ring, hsq, one_mul]
    exact mul_self_pos.2 (hc p)
  show 0 < ((ε p : ℤ) : ℝ) * ((ψ s 2 - ψ t 2) * _)
  rcases hloc s hs with h | h <;> rcases hloc t ht with h' | h'
  · exact absurd (h.trans h'.symm) hne
  · rw [hva s h, hvb t h', sub_zero, S.deriv_eq_of_coe_eq h, S.deriv_eq_of_coe_eq h']
    exact hpos
  · rw [hvb s h, hva t h', zero_sub, S.deriv_eq_of_coe_eq h, S.deriv_eq_of_coe_eq h',
      show Link.planeCross (tilt v (deriv S.toFun (b p))) (tilt v (deriv S.toFun (a p))) = -c p by
        simp only [c, Link.planeCross]; ring, neg_mul_neg]
    exact hpos
  · exact absurd (h.trans h'.symm) hne

/-- Small lifts are embedded. -/
lemma eventually_embedded_lift {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hper : Periodic φ 1)
    (hsep : ∀ s t : ℝ, S.toFun s = S.toFun t → (s : UnitAddCircle) ≠ t →
      (φ s - φ t) * Link.planeCross (tilt v (deriv S.toFun s)) (tilt v (deriv S.toFun t)) ≠ 0) :
    ∀ᶠ u in 𝓝 (0 : ℝ), u ∈ Ioc (0 : ℝ) 1 →
      (∀ s t, S.lift v φ u s = S.lift v φ u t → (s : UnitAddCircle) = t) ∧
        ∀ t, deriv (S.lift v φ u) t ≠ 0 := by
  set G : ℝ × ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := fun x => S.lift v φ x.2.1 x.2.2 with hG
  have hGs : ContDiff ℝ ∞ G := (S.smooth.comp (contDiff_snd.comp contDiff_snd)).add
    (((contDiff_fst.comp contDiff_snd).mul (hφ.comp (contDiff_snd.comp contDiff_snd))).smul
      contDiff_const)
  have hGper : ∀ l ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, Periodic (fun t => G (l, s, t)) 1 :=
    fun l _ s _ t => by simp [hG, lift, S.periodic t, hper t]
  have hd : ∀ t, HasDerivAt (fun u : ℝ => S.lift v φ u t) (φ t • projectionDirection v) 0 :=
    fun t => by
      simpa [lift] using ((((hasDerivAt_id (0 : ℝ)).mul_const (φ t)).smul_const
        (projectionDirection v)).const_add (S.toFun t))
  have hev := eventually_embedded_of_separating hGs (γ := S.toFun)
    (fun l t => by simp [hG, lift]) hGper S.deriv_ne_zero (fun l _ t t' he hne => by
      refine linearIndependent_of_tripleProduct_ne_zero ?_
      rw [show deriv (fun s => G (l, s, t) - G (l, s, t')) 0 =
        (φ t - φ t') • projectionDirection v from
          (((hd t).sub (hd t')).deriv).trans (sub_smul _ _ _).symm,
        tripleProduct_projectionDirection]
      exact hsep t t' he hne)
  exact hev.mono fun u hu h => hu h 0 (by simp)

/-- One shadow carries all the resolutions: at each double point it has a crossing, positive for
the first branch over the second, and the heights of a resolution are ordered by its sign there
and like the first ones elsewhere. -/
theorem exists_heights (S : SingularKnot) :
    ∃ (L : Link) (hL : L.IsGeneric) (z : Fin L.numComponents) (a b : S.doublePoints → ℝ),
      (∀ i, i = z) ∧
      (∀ p : S.doublePoints, S.toFun (a p) = p ∧ S.toFun (b p) = p) ∧
      (∀ p, L.shadow z (a p) = L.shadow z (b p) ∧ L.curve z (b p) 2 < L.curve z (a p) 2 ∧
        0 < Link.planeCross (deriv (L.shadow z) (a p)) (deriv (L.shadow z) (b p))) ∧
      (∀ p q, L.shadow z (a p) = L.shadow z (a q) → p = q) ∧
      ∀ ε k, S.IsResolution ε k →
        ∃ (f : Fin L.numComponents → ℝ → ℝ) (hf : ∀ i, ContDiff ℝ ∞ (f i))
          (hp : ∀ i, Periodic (f i) 1) (hsep : L.SeparatesDoublePoints f)
          (h₁ : (L.withHeight hL f hf hp hsep).numComponents = 1),
          Knot.type ⟨L.withHeight hL f hf hp hsep, h₁⟩ = k ∧
          (∀ p, f z (b p) < f z (a p) ↔ ε p = 1) ∧
          ∀ s t, L.shadow z s = L.shadow z t → (s : UnitAddCircle) ≠ t →
            (∀ p, L.shadow z s ≠ L.shadow z (a p)) →
              (f z t < f z s ↔ L.curve z t 2 < L.curve z s 2) := by
  obtain ⟨v, himm, htrans, htriple⟩ := S.exists_generic_direction
  have hcr : ∀ s t : ℝ, S.toFun s = S.toFun t → (s : UnitAddCircle) ≠ t →
      Link.planeCross (tilt v (deriv S.toFun s)) (tilt v (deriv S.toFun t)) ≠ 0 :=
    fun s t h hne => htrans s t (congrArg (tilt v) h) hne
  choose φ hφ hφp hsign using fun ε => S.exists_lifting hcr ε
  let dp : ∀ s t : ℝ, S.toFun s = S.toFun t → (s : UnitAddCircle) ≠ t → S.doublePoints :=
    fun s t h hne => ⟨S.toFun s, mem_doublePoints.mpr ⟨s, t, hne, rfl, h.symm⟩⟩
  have hsep : ∀ ε s t, S.toFun s = S.toFun t → (s : UnitAddCircle) ≠ t →
      (φ ε s - φ ε t) * Link.planeCross (tilt v (deriv S.toFun s)) (tilt v (deriv S.toFun t))
        ≠ 0 := fun ε s t h hne h0 => by
    have := hsign ε (dp s t h hne) s t rfl h.symm hne
    rw [h0, mul_zero] at this
    exact lt_irrefl _ this
  obtain ⟨δ₀, hδ₀, hemb⟩ : ∃ δ₀ ∈ Ioc (0 : ℝ) 1, ∀ u ∈ Ioc (0 : ℝ) δ₀, ∀ ε,
      (∀ s t, S.lift v (φ ε) u s = S.lift v (φ ε) u t → (s : UnitAddCircle) = t) ∧
        ∀ t, deriv (S.lift v (φ ε) u) t ≠ 0 := by
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp (eventually_all.2 fun ε =>
      S.eventually_embedded_lift (hφ ε) (hφp ε) (hsep ε))
    refine ⟨min (r / 2) 1, ⟨lt_min (half_pos hr) one_pos, min_le_right _ _⟩,
      fun u hu ε => hball ?_ ε ⟨hu.1, hu.2.trans (min_le_right _ _)⟩⟩
    rw [dist_zero_right, Real.norm_eq_abs, abs_of_pos hu.1]
    linarith [hu.2.trans (min_le_left (r / 2) 1)]
  have hlifts : ∀ ε u, ContDiff ℝ ∞ (S.lift v (φ ε) u) ∧ Periodic (S.lift v (φ ε) u) 1 :=
    fun ε u => ⟨S.smooth.add ((contDiff_const.mul (hφ ε)).smul contDiff_const),
      fun t => by simp [lift, S.periodic t, hφp ε t]⟩
  -- the sheared lift for all signs positive
  let one : S.doublePoints → ℤˣ := fun _ => 1
  let mkL : ∀ u ∈ Ioc (0 : ℝ) δ₀, Link := fun u hu => shearLink (Knot.ofCurve
    (S.lift v (φ one) u) (hlifts one u).1 (hlifts one u).2 (hemb u hu one).2 (hemb u hu one).1).1 v
  have hshadow : ∀ u hu i t, (mkL u hu).shadow i t = tilt v (S.toFun t) := fun u hu i t => by
    rw [← tilt_add_smul_projectionDirection v (S.toFun t) (u * φ one t)]
    simp [mkL, Link.shadow, shearLink, shearBy, Knot.ofCurve, lift, tilt]
  have hderiv : ∀ u hu i t, deriv ((mkL u hu).shadow i) t = tilt v (deriv S.toFun t) :=
    fun u hu i t => by
      have hd := ((S.smooth.differentiable (by simp)) t).hasDerivAt
      have hc : ∀ j : Fin 3, HasDerivAt (fun r => S.toFun r j) (deriv S.toFun t j) t :=
        fun j => (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp_hasDerivAt t hd
      rw [funext (hshadow u hu i)]
      exact (((hc 0).add ((hc 2).const_mul v.1)).prodMk
        ((hc 1).add ((hc 2).const_mul v.2))).deriv
  have hheight : ∀ u hu i t, (mkL u hu).curve i t 2 = S.toFun t 2 + u * φ one t :=
    fun u hu i t => by simp [mkL, shearLink, shearBy, Knot.ofCurve, lift, projectionDirection]
  have hgen : ∀ u hu, (mkL u hu).IsGeneric := fun u hu => by
    refine ⟨fun i t => by rw [hderiv u hu]; exact himm t, fun p q r hp hq hr h₁ h₂ => ?_,
      fun p q hp hq hne h => ?_⟩
    · simp only [hshadow] at h₁ h₂
      have key : ∀ x y : Fin (mkL u hu).numComponents × ℝ, x.2 ∈ Ico (0 : ℝ) 1 →
          y.2 ∈ Ico (0 : ℝ) 1 → (x.2 : UnitAddCircle) = y.2 → x = y := fun x y hx hy h =>
        Prod.ext (Subsingleton.elim (α := Fin 1) _ _)
          ((AddCircle.coe_eq_coe_iff_of_mem_Ico (a := (0 : ℝ)) (by simpa using hx)
            (by simpa using hy)).1 h)
      rcases htriple _ _ _ h₁ h₂ with e | e | e
      exacts [Or.inl (key p q hp hq e), Or.inr (Or.inl (key p r hp hr e)),
        Or.inr (Or.inr (key q r hq hr e))]
    · simp only [hshadow] at h
      rw [hderiv u hu, hderiv u hu]
      exact htrans _ _ h fun e => hne (Prod.ext (Subsingleton.elim (α := Fin 1) _ _)
        ((AddCircle.coe_eq_coe_iff_of_mem_Ico (a := (0 : ℝ)) (by simpa using hp)
          (by simpa using hq)).1 e))
  -- the heights at the other crossings bound the size of the lifts
  obtain ⟨C, _, P, hP⟩ := (hgen δ₀ ⟨hδ₀.1, le_rfl⟩).exists_finite_crossingList
  obtain ⟨δ, hδ, hsmall⟩ : ∃ δ ∈ Ioc (0 : ℝ) δ₀, ∀ (ε) (x : C),
      S.toFun (P (x, true)).2 2 ≠ S.toFun (P (x, false)).2 2 →
        |δ * (φ ε (P (x, true)).2 - φ ε (P (x, false)).2)| <
          |S.toFun (P (x, true)).2 2 - S.toFun (P (x, false)).2 2| := by
    have hev : ∀ᶠ u in 𝓝 (0 : ℝ), ∀ (ε) (x : C),
        S.toFun (P (x, true)).2 2 ≠ S.toFun (P (x, false)).2 2 →
          |u * (φ ε (P (x, true)).2 - φ ε (P (x, false)).2)| <
            |S.toFun (P (x, true)).2 2 - S.toFun (P (x, false)).2 2| := by
      refine eventually_all.2 fun ε => eventually_all.2 fun x => ?_
      by_cases h : S.toFun (P (x, true)).2 2 = S.toFun (P (x, false)).2 2
      · exact Filter.Eventually.of_forall fun _ h' => absurd h h'
      · refine (Filter.Tendsto.eventually_lt_const (v := (0 : ℝ)) (abs_pos.2 (sub_ne_zero.2 h))
          ?_).mono fun _ hu _ => hu
        exact ((continuous_id.mul continuous_const).abs.tendsto' 0 0 (by simp))
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp hev
    refine ⟨min (r / 2) δ₀, ⟨lt_min (half_pos hr) hδ₀.1, min_le_right _ _⟩, hball ?_⟩
    rw [dist_zero_right, Real.norm_eq_abs, abs_of_pos (lt_min (half_pos hr) hδ₀.1)]
    linarith [min_le_left (r / 2) δ₀]
  have hord : ∀ ε s t, tilt v (S.toFun s) = tilt v (S.toFun t) → S.toFun s ≠ S.toFun t →
      S.toFun s 2 ≠ S.toFun t 2 ∧
        (S.toFun t 2 + δ * φ ε t < S.toFun s 2 + δ * φ ε s ↔ S.toFun t 2 < S.toFun s 2) := by
    intro ε s t h hne
    have hz : S.toFun s 2 ≠ S.toFun t 2 := fun hz => by
      simp only [tilt, hz, Prod.mk.injEq, add_left_inj] at h
      exact hne (by ext j; fin_cases j <;> [exact h.1; exact h.2; exact hz])
    obtain ⟨x, hx⟩ : ∃ x : C,
        (((P (x, true)).2 : UnitAddCircle) = s ∧ ((P (x, false)).2 : UnitAddCircle) = t) ∨
        (((P (x, true)).2 : UnitAddCircle) = t ∧ ((P (x, false)).2 : UnitAddCircle) = s) := by
      have hst : (s : UnitAddCircle) ≠ t := fun e => hne (S.toFun_eq_of_coe_eq e)
      let z : Fin (mkL δ₀ ⟨hδ₀.1, le_rfl⟩).numComponents := ⟨0, Nat.one_pos⟩
      have hsh := hshadow δ₀ ⟨hδ₀.1, le_rfl⟩ z
      have hht := hheight δ₀ ⟨hδ₀.1, le_rfl⟩ z
      rcases lt_trichotomy (S.toFun t 2 + δ₀ * φ one t) (S.toFun s 2 + δ₀ * φ one s) with
        hl | hl | hl
      · obtain ⟨x, h₁, h₂⟩ := hP.exists_of_meet (z, s) (z, t)
          ((hsh s).trans (h.trans (hsh t).symm))
          (((hht t).trans_lt hl).trans_eq (hht s).symm)
        exact ⟨x, Or.inl ⟨coe_eq_of_sameParam h₁, coe_eq_of_sameParam h₂⟩⟩
      · refine absurd ((mkL δ₀ ⟨hδ₀.1, le_rfl⟩).eq_imp z z t s ?_) fun ⟨_, k, hk⟩ => hst ?_
        · have h₁ := congrArg Prod.fst ((hsh t).trans
            (h.symm.trans (hsh s).symm))
          have h₂ := congrArg Prod.snd ((hsh t).trans
            (h.symm.trans (hsh s).symm))
          ext j
          fin_cases j
          exacts [h₁, h₂, ((hht t).trans hl).trans
            (hht s).symm]
        · exact (coe_eq_of_sameParam (p := (0, t)) (q := (0, s)) ⟨rfl, k, hk⟩).symm
      · obtain ⟨x, h₁, h₂⟩ := hP.exists_of_meet (z, t) (z, s)
          ((hsh t).trans (h.symm.trans (hsh s).symm))
          (((hht s).trans_lt hl).trans_eq (hht t).symm)
        exact ⟨x, Or.inr ⟨coe_eq_of_sameParam h₁, coe_eq_of_sameParam h₂⟩⟩
    have hb : |δ * (φ ε s - φ ε t)| < |S.toFun s 2 - S.toFun t 2| := by
      rcases hx with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · have := hsmall ε x (by rwa [S.toFun_eq_of_coe_eq h₁, S.toFun_eq_of_coe_eq h₂])
        rwa [S.toFun_eq_of_coe_eq h₁, S.toFun_eq_of_coe_eq h₂, CircleParam.eq_of_coe_eq (hφp ε) h₁,
          CircleParam.eq_of_coe_eq (hφp ε) h₂] at this
      · have := hsmall ε x (by rw [S.toFun_eq_of_coe_eq h₁, S.toFun_eq_of_coe_eq h₂]; exact hz.symm)
        rwa [S.toFun_eq_of_coe_eq h₁, S.toFun_eq_of_coe_eq h₂, CircleParam.eq_of_coe_eq (hφp ε) h₁,
          CircleParam.eq_of_coe_eq (hφp ε) h₂, abs_sub_comm, ← neg_sub, mul_neg, abs_neg] at this
    refine ⟨hz, ?_⟩
    have := abs_le.1 (le_refl |δ * (φ ε s - φ ε t)|)
    rcases lt_or_gt_of_ne hz with hlt | hlt
    · rw [abs_of_neg (sub_neg.2 hlt)] at hb
      exact iff_of_false (by nlinarith) (not_lt.2 hlt.le)
    · rw [abs_of_pos (sub_pos.2 hlt)] at hb
      exact iff_of_true (by nlinarith) hlt
  -- at a double point the first branch is over the second for positive sign
  have hpair : ∀ p : S.doublePoints, ∃ a b : ℝ, (a : UnitAddCircle) ≠ b ∧ S.toFun a = p ∧
      S.toFun b = p ∧
        0 < Link.planeCross (tilt v (deriv S.toFun a)) (tilt v (deriv S.toFun b)) := fun p => by
    obtain ⟨s, t, hne, hs, ht⟩ := mem_doublePoints.mp p.2
    have h := hcr s t (hs.trans ht.symm) hne
    rcases lt_or_gt_of_ne h with hlt | hlt
    · refine ⟨t, s, hne.symm, ht, hs, ?_⟩
      simp only [Link.planeCross] at hlt ⊢
      linarith
    · exact ⟨s, t, hne, hs, ht, hlt⟩
  choose a b hab ha hb hpos using hpair
  set L := mkL δ hδ
  let z : Fin L.numComponents := ⟨0, Nat.one_pos⟩
  have hsgn : ∀ ε p, φ ε (b p) < φ ε (a p) ↔ ε p = 1 := fun ε p => by
    have h := hsign ε p _ _ (ha p) (hb p) (hab p)
    have hc := hpos p
    rcases Int.units_eq_one_or (ε p) with e | e <;> rw [e] at h <;>
      simp only [Units.val_one, Int.cast_one, one_mul, Units.val_neg, Int.cast_neg, neg_mul,
        Left.neg_pos_iff] at h
    · exact iff_of_true (by linarith [pos_of_mul_pos_left h hc.le]) e
    · exact iff_of_false (fun hl => absurd h (not_lt.2 (mul_nonneg (by linarith) hc.le)))
        (by rw [e]; decide)
  refine ⟨L, hgen δ hδ, z, a, b, fun _ => Subsingleton.elim (α := Fin 1) _ _,
    fun p => ⟨ha p, hb p⟩,
    fun p => ⟨?_, ?_, ?_⟩, fun p q h => ?_, fun ε k hk => ?_⟩
  · simp only [L, hshadow, ha, hb]
  · simp only [L, hheight, ha, hb]
    exact (add_lt_add_iff_left _).2 (mul_lt_mul_of_pos_left ((hsgn one p).2 rfl) hδ.1)
  · simp only [L, hderiv]; exact hpos p
  · simp only [L, hshadow, ha] at h
    rcases htriple (a p) (b p) (a q) (by rw [ha, hb]) (by rw [ha, ha, h]) with e | e | e
    · exact absurd e (hab p)
    · exact Subtype.ext ((ha p).symm.trans ((S.toFun_eq_of_coe_eq e).trans (ha q)))
    · exact Subtype.ext ((hb p).symm.trans ((S.toFun_eq_of_coe_eq e).trans (ha q)))
  set f : Fin L.numComponents → ℝ → ℝ := fun _ t => S.toFun t 2 + δ * φ ε t with hf
  have hfsep : L.SeparatesDoublePoints f := fun p q hp hq hsh hfq => by
    simp only [L, hshadow] at hsh
    refine Prod.ext (Subsingleton.elim (α := Fin 1) _ _)
      ((AddCircle.coe_eq_coe_iff_of_mem_Ico (a := (0 : ℝ)) (by simpa using hp)
        (by simpa using hq)).1 ?_)
    by_contra hne
    simp only [hf] at hfq
    by_cases he : S.toFun p.2 = S.toFun q.2
    · refine hsep ε _ _ he hne ?_
      rw [he] at hfq
      rw [mul_left_cancel₀ hδ.1.ne' (add_left_cancel hfq), sub_self, zero_mul]
    · obtain ⟨hz, hiff⟩ := hord ε _ _ hsh he
      obtain ⟨-, hiff'⟩ := hord ε _ _ hsh.symm (Ne.symm he)
      rcases lt_or_gt_of_ne hz with hl | hl
      · exact absurd (hiff'.2 hl) (by rw [hfq]; exact lt_irrefl _)
      · exact absurd (hiff.2 hl) (by rw [hfq]; exact lt_irrefl _)
  have hfs : ∀ i, ContDiff ℝ ∞ (f i) := fun _ =>
    (contDiff_euclidean.1 S.smooth 2).add (contDiff_const.mul (hφ ε))
  have hfp : ∀ i, Periodic (f i) 1 := fun _ t => by simp [hf, S.periodic t, hφp ε t]
  refine ⟨f, hfs, hfp, hfsep, rfl, IsResolution.unique ?_ hk, fun p => ?_, fun s t h hne hnm => ?_⟩
  · refine ⟨fun u t => S.lift v (φ ε) (δ * u) t,
      ⟨?_, funext fun t => by simp [lift], fun u hu => ?_,
      fun p s t hs ht hne => ?_⟩, Knot.ofCurve (S.lift v (φ ε) δ) (hlifts ε δ).1 (hlifts ε δ).2
        (hemb δ hδ ε).2 (hemb δ hδ ε).1, funext fun t => by simp [Knot.curve, Knot.ofCurve], ?_⟩
    · exact (S.smooth.comp contDiff_snd).add
        (((contDiff_const.mul contDiff_fst).mul ((hφ ε).comp contDiff_snd)).smul contDiff_const)
    · have hu' : δ * u ∈ Ioc (0 : ℝ) δ₀ :=
        ⟨mul_pos hδ.1 hu.1, (mul_le_of_le_one_right hδ.1.le hu.2).trans hδ.2⟩
      exact ⟨Knot.ofCurve _ (hlifts ε _).1 (hlifts ε _).2 (hemb _ hu' ε).2 (hemb _ hu' ε).1, rfl⟩
    · have hd : ∀ t, HasDerivAt (fun u => S.lift v (φ ε) (δ * u) t)
          ((δ * φ ε t) • projectionDirection v) 0 := fun t => by
        simpa [lift] using ((((hasDerivAt_id (0 : ℝ)).const_mul δ).mul_const (φ ε t)).smul_const
          (projectionDirection v)).const_add (S.toFun t)
      rw [show deriv (fun u => S.lift v (φ ε) (δ * u) s - S.lift v (φ ε) (δ * u) t) 0 =
        (δ * (φ ε s - φ ε t)) • projectionDirection v from
          ((hd s).sub (hd t)).deriv.trans (by rw [mul_sub, sub_smul]),
        tripleProduct_projectionDirection, mul_assoc δ, mul_left_comm]
      exact mul_pos hδ.1 (hsign ε p s t hs ht hne)
    · refine Knot.type_eq_of_ambientIsotopy (shearIsotopy v) .id fun t => ?_
      show shearBy ((1 : ℝ) • v) _ = _
      rw [one_smul]
      ext j
      fin_cases j <;>
        simp [L, mkL, shearBy, Knot.curve, Knot.ofCurve, Link.withHeight, shearLink, lift,
          CircleReparam.id, hf, projectionDirection] <;> ring
  · simp only [hf, ha, hb]
    rw [add_lt_add_iff_left, mul_lt_mul_iff_right₀ hδ.1]
    exact hsgn ε p
  · simp only [L, hshadow] at h hnm
    have hne' : S.toFun s ≠ S.toFun t := fun he =>
      hnm (dp s t he hne) (congrArg (tilt v) (ha (dp s t he hne)).symm)
    simp only [hf, L, hheight]
    rw [(hord ε s t h hne').2, (hord one s t h hne').2]

open scoped Classical in
open CircleParam in
/-- The diagram of all resolutions with the parameters of its visits: they follow one another
round the circle as the code says, and those at the crossing of a double point map to it. -/
theorem exists_diagram_visits (S : SingularKnot) :
    ∃ (D : LinkDiagram) (c : S.doublePoints → Fin D.numCrossings)
      (π : Fin D.numCrossings × Bool → ℝ),
      Injective c ∧ D.IsPlanar ∧ (∀ p, D.isPositive (c p) = true) ∧
      (Injective π ∧ (∀ w, π w ∈ Set.Ico (0 : ℝ) 1) ∧
        (∀ w z, circleGap (π w) (π (D.visitPerm w)) ≤ circleGap (π w) (π z)) ∧
        (∀ (p : S.doublePoints) β, S.toFun (π (c p, β)) = p) ∧
        (S.doublePoints.Nonempty → D.numFreeCircles = 0)) ∧
      ∀ (ε : S.doublePoints → ℤˣ) (k : KnotType), S.IsResolution ε k → ∃ K : Knot, K.type = k ∧
        (D.switchSet ((Finset.univ.filter fun p => ε p = -1).image c)).Represents K.1 := by
  obtain ⟨L, hL, z, a, b, hz, hS, hab, hinj', hres⟩ := S.exists_heights
  obtain ⟨D, hD⟩ := hL.exists_isProjectionOf
  obtain ⟨hg, strand, hinj, hrange, hcross, hedge, hfree⟩ := hD
  have hzs : ∀ x, (strand x).1 = z := fun x => hz _
  have hne2 : ∀ x y, x ≠ y → ((strand x).2 : UnitAddCircle) ≠ (strand y).2 := fun x y hxy e =>
    hxy (hinj (Prod.ext ((hzs x).trans (hzs y).symm) (eq_of_coe_eq_of_mem
      ((hrange _).1 ⟨x, rfl⟩).1 ((hrange _).1 ⟨y, rfl⟩).1 e)))
  have hover : ∀ d, L.shadow z (strand (d, true)).2 = L.shadow z (strand (d, false)).2 ∧
      L.curve z (strand (d, false)).2 2 < L.curve z (strand (d, true)).2 2 := fun d => by
    have h₁ := (hcross d).1
    have h₂ := (hcross d).2.1
    rw [hzs, hzs] at h₁ h₂
    exact ⟨h₁, h₂⟩
  have hval : ∀ {x y : ℝ}, (x : UnitAddCircle) = y →
      L.shadow z x = L.shadow z y ∧ L.curve z x 2 = L.curve z y 2 ∧
        deriv (L.shadow z) x = deriv (L.shadow z) y := fun {x y} e =>
    ⟨eq_of_coe_eq (L.shadow_periodic z) e,
      eq_of_coe_eq (g := fun t => L.curve z t 2) (fun t => by simp [L.periodic z t]) e,
      eq_of_coe_eq (fun t => by simpa using L.deriv_shadow_add_int z t 1) e⟩
  have hcoe : ∀ p, (a p : UnitAddCircle) ≠ b p := fun p e => (hab p).2.1.ne' (hval e).2.1
  -- the crossing of a double point
  have hvisit : ∀ p, ∃ d, ((strand (d, true)).2 : UnitAddCircle) = a p ∧
      ((strand (d, false)).2 : UnitAddCircle) = b p := by
    intro p
    obtain ⟨⟨d, x⟩, hx⟩ := (hrange (z, Int.fract (a p))).2
      ⟨⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, L.isDoublePoint_of_eq (q := (z, b p))
        (by rw [(hval (coe_fract (a p))).1, (hab p).1]) fun ⟨_, k, hk⟩ => hcoe p (by
          rw [← coe_fract (a p), show Int.fract (a p) = b p + k from hk, coe_add_int])⟩
    have hxa : ((strand (d, x)).2 : UnitAddCircle) = a p := by rw [hx]; exact coe_fract _
    have hy : ((strand (d, !x)).2 : UnitAddCircle) = b p := by
      have hd : L.shadow z (a p) = L.shadow z (strand (d, !x)).2 := by
        rw [← (hval hxa).1]
        cases x <;> simp [(hover d).1]
      rcases hL.coe_eq_or (hab p).1 hd with e | e | e
      · exact absurd e (hcoe p)
      · exact absurd (hxa.trans e) (hne2 _ _ (by simp))
      · exact e.symm
    cases x
    · refine absurd (hover d).2 (not_lt.2 ?_)
      rw [(hval hxa).2.1, (hval (show ((strand (d, true)).2 : UnitAddCircle) = b p from hy)).2.1]
      exact (hab p).2.1.le
    · exact ⟨d, hxa, hy⟩
  choose c hc using hvisit
  have hcinj : Injective c := fun p q h => hinj' p q (by
    rw [← (hval (hc p).1).1, ← (hval (hc q).1).1, h])
  let σ : Fin D.numCrossings × Bool → Fin D.numCrossings × Bool := fun w =>
    (w.1, xor w.2 (D.isPositive w.1))
  have hσ : Injective σ := fun w w' h => by
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
    exact Prod.ext h₁ (by rw [h₁] at h₂; exact Bool.xor_left_inj.1 h₂ : w.2 = w'.2)
  have hmem : ∀ x, (strand x).2 ∈ Set.Ico (0 : ℝ) 1 := fun x => ((hrange _).1 ⟨x, rfl⟩).1
  refine ⟨D, c, fun w => (strand (σ w)).2, hcinj,
    LinkDiagram.IsProjectionOf.isPlanar ⟨hg, strand, hinj, hrange, hcross, hedge, hfree⟩,
    fun p => ?_, ⟨fun w w' h => hσ (hinj (Prod.ext ((hzs _).trans (hzs _).symm) h)),
      fun w => hmem _, fun w y => ?_, fun p β => ?_, fun hne => ?_⟩, fun ε k hk => ?_⟩
  · refine (hcross (c p)).2.2.2 ?_
    rw [hzs, hzs, (hval (hc p).1).2.2, (hval (hc p).2).2.2]
    exact (hab p).2.2
  · obtain ⟨d', x', he, hc', δ, hδ, hδ1, hk, hgap⟩ := hedge (σ w).1 (σ w).2
    have hnext : σ (D.visitPerm w) = (d', x') := by
      have h₁ : D.visitIn (D.visitPerm w) = D.visitIn (σ (d', x')) := by
        rw [LinkDiagram.visitIn_visitPerm]
        refine (show D.edge (D.visitOut w) = _ from he).trans ?_
        simp [LinkDiagram.visitIn, σ]
      have h₂ := congrArg D.slotVisit h₁
      rw [LinkDiagram.slotVisit_visitIn, LinkDiagram.slotVisit_visitIn] at h₂
      rw [h₂]
      simp [σ]
    show circleGap (strand (σ w)).2 (strand (σ (D.visitPerm w))).2 ≤ _
    rw [hnext, circleGap_eq hδ hδ1 hk]
    refine le_of_not_gt fun hlt => ?_
    obtain ⟨m, hm⟩ := exists_add_circleGap (strand (σ w)).2 (strand (σ y)).2
    refine hgap ((strand (σ w)).2 + circleGap (strand (σ w)).2 (strand (σ y)).2)
      ⟨lt_add_of_pos_right _ (circleGap_pos _ _), by linarith⟩ ?_
    rw [hm]
    refine (L.isDoublePoint_iff_of_eq_add_int _ _ m).2 ?_
    have hd := ((hrange _).1 ⟨σ y, rfl⟩).2
    rwa [show strand (σ y) = ((strand ((σ w).1, (σ w).2)).1, (strand (σ y)).2) from
      Prod.ext ((hzs _).trans (hzs _).symm) rfl] at hd
  · show S.toFun (strand (c p, xor β (D.isPositive (c p)))).2 = p
    cases xor β (D.isPositive (c p))
    · exact (S.toFun_eq_of_coe_eq (hc p).2).trans (hS p).2
    · exact (S.toFun_eq_of_coe_eq (hc p).1).trans (hS p).1
  · obtain ⟨p, hp⟩ := hne
    rw [hfree, Nat.card_eq_zero]
    exact .inl ⟨fun i => i.2 (c ⟨p, hp⟩, true) ((hzs _).trans (hz i.1).symm)⟩
  · obtain ⟨f, hf, hp, hsep, h₁, htype, hmark, hrest⟩ := hres ε k hk
    refine ⟨_, htype, (LinkDiagram.isProjectionOf_withHeight (hf := hf) (hp := hp) (hsep := hsep)
      hg hinj hrange hcross hedge hfree _ fun d => ?_).represents⟩
    have hfv : ∀ {x y : ℝ}, (x : UnitAddCircle) = y → f z x = f z y := eq_of_coe_eq (hp z)
    have hne : f z (strand (d, true)).2 ≠ f z (strand (d, false)).2 := fun e => by
      have h := congrArg Prod.snd (hsep (z, _) (z, _) ((hrange _).1 ⟨_, rfl⟩).1
        ((hrange _).1 ⟨_, rfl⟩).1 (hover d).1 e)
      exact hne2 (d, true) (d, false) (by simp) (congrArg _ h)
    simp only [LinkDiagram.switchVisits, hzs]
    by_cases h : ∃ p, c p = d
    · obtain ⟨p, rfl⟩ := h
      have hT : c p ∈ (Finset.univ.filter fun p => ε p = -1).image c ↔ ε p = -1 := by
        simp [hcinj.eq_iff]
      have hiff := hmark p
      rw [← hfv (hc p).1, ← hfv (hc p).2] at hiff
      rcases Int.units_eq_one_or (ε p) with e | e
      · rw [if_neg (fun h => absurd (e.symm.trans (hT.1 h)) (by decide)),
          if_neg (fun h => absurd (e.symm.trans (hT.1 h)) (by decide))]
        exact hiff.2 e
      · rw [if_pos (hT.2 e), if_pos (hT.2 e)]
        exact lt_of_le_of_ne (not_lt.1 fun h => absurd (e.symm.trans (hiff.1 h)) (by decide)) hne
    · rw [if_neg (fun hm => h (by simpa using Finset.mem_image.1 hm |>.imp fun _ h => h.2)),
        if_neg (fun hm => h (by simpa using Finset.mem_image.1 hm |>.imp fun _ h => h.2))]
      refine (hrest _ _ (hover d).1 (hne2 _ _ (by simp)) fun p hp => ?_).2 (hover d).2
      rcases hL.coe_eq_or (hab p).1 hp.symm with e | e | e
      · exact hcoe p e
      · exact h ⟨p, (congrArg Prod.fst (a₁ := (c p, true)) (a₂ := (d, true)) (by_contra fun hne' =>
          hne2 _ _ hne' ((hc p).1.trans e)))⟩
      · exact h ⟨p, (congrArg Prod.fst (a₁ := (c p, false)) (a₂ := (d, true)) (by_contra fun hne' =>
          hne2 _ _ hne' ((hc p).2.trans e)))⟩

open scoped Classical in
/-- One diagram shows all the resolutions: it has a positive crossing at each double point, and
switching those at the double points of negative sign gives a diagram of the resolution. -/
theorem exists_diagram (S : SingularKnot) :
    ∃ (D : LinkDiagram) (c : S.doublePoints → Fin D.numCrossings),
      Injective c ∧ D.IsPlanar ∧ (∀ p, D.isPositive (c p) = true) ∧
      ∀ (ε : S.doublePoints → ℤˣ) (k : KnotType), S.IsResolution ε k → ∃ K : Knot, K.type = k ∧
        (D.switchSet ((Finset.univ.filter fun p => ε p = -1).image c)).Represents K.1 :=
  let ⟨D, c, _, hc, hD, hpos, _, hres⟩ := S.exists_diagram_visits
  ⟨D, c, hc, hD, hpos, hres⟩

end Canon.SingularKnot
