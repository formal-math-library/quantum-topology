import Canon.Other.Proofs.Lemmas.Knot.GenericProjection
import Canon.Other.Proofs.Lemmas.Knot.Reidemeister.Labels

/-!
# The code of a link in general position

A link in general position has finitely many double points, so its crossings form a finite list
and the link is the projection of a code: every link has a diagram.
-/

noncomputable section

open Set Filter Topology

namespace Canon

namespace Link

variable {L : Link}

/-- Parameters of one point of the circle, reduced to `[0, 1)`, are equal. -/
lemma sub_eq_zero_of_mem_Ico {s t : ℝ} {k : ℤ} (hs : s ∈ Ico (0 : ℝ) 1) (ht : t ∈ Ico (0 : ℝ) 1)
    (h : t = s + k) : k = 0 := by
  obtain ⟨hs₀, hs₁⟩ := hs
  obtain ⟨ht₀, ht₁⟩ := ht
  have h₁ := Int.cast_lt.1 (show (k : ℝ) < ((1 : ℤ) : ℝ) by push_cast; linarith)
  have h₂ := Int.cast_lt.1 (show ((-1 : ℤ) : ℝ) < k by push_cast; linarith)
  omega

/-- Reduced parameters of double points are isolated. -/
lemma IsGeneric.eventually_no_other (hL : L.IsGeneric) (i j : Fin L.numComponents)
    (x : ℝ × ℝ) :
    ∀ᶠ y in 𝓝[≠] x, ¬(y.1 ∈ Ico (0 : ℝ) 1 ∧ y.2 ∈ Ico (0 : ℝ) 1 ∧ (i, y.1) ≠ (j, y.2) ∧
      L.shadow i y.1 = L.shadow j y.2) := by
  rcases ne_or_eq (L.shadow i x.1) (L.shadow j x.2) with hne | heq
  · have hc : ContinuousAt (fun y : ℝ × ℝ => L.shadow i y.1 - L.shadow j y.2) x := by
      have := (L.contDiff_shadow i).continuous; have := (L.contDiff_shadow j).continuous
      fun_prop
    filter_upwards [(hc.eventually_ne (sub_ne_zero.2 hne)).filter_mono nhdsWithin_le_nhds]
      with y hy h using hy (sub_eq_zero.2 h.2.2.2)
  have hd : ∀ (i : Fin L.numComponents) (t : ℝ), HasStrictDerivAt (L.shadow i)
      (deriv (L.shadow i) t) t := fun i t =>
    (L.contDiff_shadow i).contDiffAt.hasStrictDerivAt (by simp)
  by_cases hsame : i = j ∧ ∃ k : ℤ, x.2 = x.1 + k
  · -- near a point of the diagonal the shadow is injective
    obtain ⟨rfl, k, hk⟩ := hsame
    set v := deriv (L.shadow i) x.1
    have hv : 0 < ‖v‖ := norm_pos_iff.2 (hL.immersed i x.1)
    have hloc := (hd i x.1).isLittleO.def (half_pos hv)
    have htend : Tendsto (fun y : ℝ × ℝ => (y.1, y.2 - (k : ℝ))) (𝓝 x) (𝓝 (x.1, x.1)) := by
      have : ContinuousAt (fun y : ℝ × ℝ => (y.1, y.2 - (k : ℝ))) x := by fun_prop
      simpa [hk] using this.tendsto
    filter_upwards [(htend.eventually hloc).filter_mono nhdsWithin_le_nhds] with y hy h
    have hsh : L.shadow i (y.2 - k) = L.shadow i y.2 := by
      have := L.shadow_add_int i (y.2 - k) k
      simpa using this.symm
    simp only [ContinuousLinearMap.toSpanSingleton_apply, hsh, h.2.2.2,
      sub_self, zero_sub, norm_neg, norm_smul, Real.norm_eq_abs] at hy
    have h0 : |y.1 - (y.2 - k)| = 0 := by nlinarith [abs_nonneg (y.1 - (y.2 - k))]
    have hy₂ : y.2 = y.1 + k := by linarith [abs_eq_zero.1 h0]
    refine h.2.2.1 (Prod.ext rfl ?_)
    have := sub_eq_zero_of_mem_Ico h.1 h.2.1 hy₂
    subst this
    simpa using hy₂.symm
  · -- elsewhere the crossing is transversal
    have hfloor : ∀ (i : Fin L.numComponents) (t : ℝ), L.shadow i (Int.fract t) = L.shadow i t ∧
        deriv (L.shadow i) (Int.fract t) = deriv (L.shadow i) t := fun i t => by
      rw [show Int.fract t = t + ((-⌊t⌋ : ℤ) : ℝ) by push_cast; simp [Int.fract, sub_eq_add_neg]]
      exact ⟨L.shadow_add_int i t _, L.deriv_shadow_add_int i t _⟩
    have hne : (i, Int.fract x.1) ≠ (j, Int.fract x.2) := fun e => by
      obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
      obtain ⟨k, hk⟩ := Int.fract_eq_fract.1 e₂.symm
      exact hsame ⟨e₁, k, by linarith⟩
    have hcross := hL.transverse (i, Int.fract x.1) (j, Int.fract x.2)
      ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩ ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩ hne
      (by rw [(hfloor i x.1).1, (hfloor j x.2).1, heq])
    simp only [(hfloor i x.1).2, (hfloor j x.2).2] at hcross
    set a := deriv (L.shadow i) x.1 with ha
    set b := deriv (L.shadow j) x.2 with hb
    set f : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
      (ContinuousLinearMap.toSpanSingleton ℝ a).comp (ContinuousLinearMap.fst ℝ ℝ ℝ) -
        (ContinuousLinearMap.toSpanSingleton ℝ b).comp (ContinuousLinearMap.snd ℝ ℝ ℝ) with hf
    have hF : HasFDerivAt (fun y : ℝ × ℝ => L.shadow i y.1 - L.shadow j y.2) f x :=
      ((hd i x.1).hasDerivAt.hasFDerivAt.comp x
        (hasFDerivAt_fst : HasFDerivAt (fun y : ℝ × ℝ => y.1) _ x)).sub
        ((hd j x.2).hasDerivAt.hasFDerivAt.comp x
        (hasFDerivAt_snd : HasFDerivAt (fun y : ℝ × ℝ => y.2) _ x))
    obtain ⟨C, -, hC⟩ := LinearMap.exists_antilipschitzWith f.toLinearMap
      (LinearMap.ker_eq_bot'.2 fun h hh => by
        simp [hf] at hh
        obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 hh
        simp at e₁ e₂
        have k₁ : h.1 * planeCross a b = 0 := by
          simp only [planeCross]; linear_combination b.2 * e₁ - b.1 * e₂
        have k₂ : h.2 * planeCross a b = 0 := by
          simp only [planeCross]; linear_combination a.2 * e₁ - a.1 * e₂
        simp [hcross] at k₁ k₂
        exact Prod.ext k₁ k₂)
    filter_upwards [hF.eventually_ne (c := (0 : ℝ × ℝ)) ⟨C, hC⟩] with y hy h
      using hy (sub_eq_zero.2 h.2.2.2)

/-- A link in general position has finitely many double points. -/
lemma IsGeneric.finite_doublePoints (hL : L.IsGeneric) :
    {p : Fin L.numComponents × ℝ | p.2 ∈ Ico (0 : ℝ) 1 ∧ L.IsDoublePoint p}.Finite := by
  let S (i j : Fin L.numComponents) : Set (ℝ × ℝ) := {y | y.1 ∈ Ico (0 : ℝ) 1 ∧
    y.2 ∈ Ico (0 : ℝ) 1 ∧ (i, y.1) ≠ (j, y.2) ∧ L.shadow i y.1 = L.shadow j y.2}
  have hS : ∀ i j, (S i j).Finite := by
    intro i j
    have hfin := (isCompact_Icc.prod isCompact_Icc).induction_on
      (p := fun K : Set (ℝ × ℝ) => (K ∩ S i j).Finite) (by simp)
      (fun K K' hKK' h => h.subset (inter_subset_inter_left _ hKK'))
      (fun K K' h h' => by rw [union_inter_distrib_right]; exact h.union h')
      (s := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) fun x hx => ?_
    · exact hfin.subset fun y hy => ⟨⟨Ico_subset_Icc_self hy.1, Ico_subset_Icc_self hy.2.1⟩, hy⟩
    · obtain ⟨U, hU, hUx⟩ := (eventually_nhdsWithin_iff.1
        (hL.eventually_no_other i j x)).exists_mem
      refine ⟨U, mem_nhdsWithin_of_mem_nhds hU, (finite_singleton x).subset fun y hy => ?_⟩
      by_contra hyx
      exact hUx y hy.1 hyx hy.2
  refine ((finite_iUnion fun i : Fin L.numComponents => finite_iUnion fun j =>
    (hS i j).image fun y : ℝ × ℝ => (i, y.1))).subset ?_
  rintro ⟨i, s⟩ ⟨hs, ⟨j, t⟩, ht, hne, h⟩
  refine mem_iUnion.2 ⟨i, mem_iUnion.2 ⟨j, (s, t), ⟨hs, ht, fun e => hne ?_, h.symm⟩, rfl⟩⟩
  obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
  exact ⟨e₁.symm, 0, by simpa using e₂⟩

/-- The crossings of a link in general position can be listed by a finite type. -/
lemma IsGeneric.exists_finite_crossingList (hL : L.IsGeneric) :
    ∃ (C : Type) (_ : Fintype C) (P : C × Bool → Fin L.numComponents × ℝ), L.IsCrossingList P := by
  classical
  let V := {p : Fin L.numComponents × ℝ // p.2 ∈ Ico (0 : ℝ) 1 ∧ L.IsDoublePoint p}
  have : Finite V := hL.finite_doublePoints.to_subtype
  let z : V → ℝ := fun p => L.curve p.1.1 p.1.2 2
  let C := {x : V × V // L.shadow x.1.1.1 x.1.1.2 = L.shadow x.2.1.1 x.2.1.2 ∧ z x.2 < z x.1}
  have : Finite C := Subtype.finite
  have hz : ∀ {a b : V}, z b < z a → a.1 ≠ b.1 := fun h e => h.ne' (by simp only [z, e])
  refine ⟨C, Fintype.ofFinite C, fun x => if x.2 then x.1.1.1.1 else x.1.1.2.1,
    ⟨fun c => c.2.1, fun c => c.2.2, ?_, ?_⟩⟩
  · rintro ⟨⟨⟨a, b⟩, hab, hlt⟩, o⟩ ⟨⟨⟨a', b'⟩, hab', hlt'⟩, o'⟩ h
    have e := L.eq_of_sameParam_of_mem (by cases o <;> simp [a.2.1, b.2.1])
      (by cases o' <;> simp [a'.2.1, b'.2.1]) h
    cases o <;> cases o' <;> simp only [Bool.false_eq_true, if_false, if_true] at e
    · obtain rfl := Subtype.ext e
      rcases hL.double b.1 a.1 a'.1 b.2.1 a.2.1 a'.2.1 hab.symm hab'.symm with e | e | e
      · exact absurd e.symm (hz hlt)
      · exact absurd e.symm (hz hlt')
      · obtain rfl := Subtype.ext e
        rfl
    · obtain rfl := Subtype.ext e
      rcases hL.double b.1 a.1 b'.1 b.2.1 a.2.1 b'.2.1 hab.symm hab' with e | e | e
      · exact absurd e.symm (hz hlt)
      · exact absurd e (hz hlt')
      · exact absurd e (hz (hlt'.trans hlt))
    · obtain rfl := Subtype.ext e
      rcases hL.double a.1 b.1 a'.1 a.2.1 b.2.1 a'.2.1 hab hab'.symm with e | e | e
      · exact absurd e (hz hlt)
      · exact absurd e.symm (hz hlt')
      · exact absurd e.symm (hz (hlt.trans hlt'))
    · obtain rfl := Subtype.ext e
      rcases hL.double a.1 b.1 b'.1 a.2.1 b.2.1 b'.2.1 hab hab' with e | e | e
      · exact absurd e (hz hlt)
      · exact absurd e (hz hlt')
      · obtain rfl := Subtype.ext e
        rfl
  · intro p q hpq hlt
    have hp := L.sameParam_fract' p
    have hq := L.sameParam_fract' q
    have hne : ¬ SameParam p q := fun h => hlt.ne (by rw [L.curve_eq_of_sameParam h])
    have hp' := L.shadow_eq_of_sameParam hp
    have hq' := L.shadow_eq_of_sameParam hq
    let a : V := ⟨_, ⟨Int.fract_nonneg p.2, Int.fract_lt_one p.2⟩, L.isDoublePoint_of_eq
      (hpq.symm.trans hp') fun h => hne (hp.symm.trans (SameParam.symm h))⟩
    let b : V := ⟨_, ⟨Int.fract_nonneg q.2, Int.fract_lt_one q.2⟩, L.isDoublePoint_of_eq
      (hpq.trans hq') fun h => hne (SameParam.trans h hq)⟩
    refine ⟨⟨(a, b), ?_, ?_⟩, hp, hq⟩
    · exact hp'.symm.trans (hpq.trans hq')
    · simpa only [z, a, b, ← L.curve_eq_of_sameParam hp, ← L.curve_eq_of_sameParam hq] using hlt

end Link

/-- A link in general position is the projection of some code. -/
theorem Link.IsGeneric.exists_isProjectionOf {L : Link} (hL : L.IsGeneric) :
    ∃ D : LinkDiagram, D.IsProjectionOf L := by
  obtain ⟨C, _, P, hP⟩ := hL.exists_finite_crossingList
  exact LinkDiagram.exists_isProjectionOf hL hP

/-- The code of a link in general position is unique up to isomorphism. -/
theorem LinkDiagram.IsProjectionOf.isIso {D D' : LinkDiagram} {L : Link}
    (hD : D.IsProjectionOf L) (hD' : D'.IsProjectionOf L) : D.IsIso D' := by
  obtain ⟨C, _, P, hP⟩ := hD.1.exists_finite_crossingList
  exact isIso_of_crossingLists hD hD' rfl hP hP (fun _ _ => Iff.rfl) (fun _ _ _ _ _ h => h)
    fun _ => Iff.rfl

/-- Every link has a diagram. -/
theorem Link.exists_represents (L : Link) : ∃ D : LinkDiagram, D.Represents L := by
  obtain ⟨L', h, hL'⟩ := L.exists_isIsotopic_isGeneric
  obtain ⟨D, hD⟩ := hL'.exists_isProjectionOf
  exact ⟨D, L', h, hD⟩

end Canon
