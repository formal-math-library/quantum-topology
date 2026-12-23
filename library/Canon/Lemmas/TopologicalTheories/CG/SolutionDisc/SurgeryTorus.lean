/-
The new solid torus of a zero surgery, extended over a collar in the exterior.
-/
import Canon.Lemmas.CassonGordon.ZeroSurgery.LiftedKnot
import Canon.Lemmas.Knot.Solvable.CapSurgery
import Canon.Lemmas.TopManifold.SolidTorusGluing

/-!
# The new solid torus with a collar

In the zero surgery along a tube of a knot the new solid torus `D² × S¹` and the part of the
exterior inside the tube of radius two make up an open copy of `S¹ × ℂ`: the point `(u, w)` with
`1 ≤ ‖w‖` goes to the point of the tube over the direction of `w` with disc coordinate
`(2 - ‖w‖⁻¹) u`.

## Main results

* `FarTopology.CG.exists_surgeryTorus`: the embedding of `S¹ × ℂ`.
-/

open Set Metric Topology Function
open scoped Manifold

noncomputable section

namespace FarTopology.CG

open Knot
open Knot.CappedTube (Sphere₃)

variable {L : Link (𝓡 3) Sphere₃ 1} (T : Tube L)

/-- The direction and the modulus of a complex number outside the open disc, read in the tube. -/
theorem exists_outerPoint :
    ∃ f : C({q : Circle × ℂ // 1 ≤ ‖q.2‖}, T.exterior), ∀ (u : Circle) (t r : ℝ)
      (h : 1 ≤ ‖((u, r * Complex.exp (t * Complex.I)) : Circle × ℂ).2‖), 0 ≤ r →
      (f ⟨(u, r * Complex.exp (t * Complex.I)), h⟩ : Sphere₃) = T 0 (t, (2 - r⁻¹) * (u : ℂ)) := by
  have hn : ∀ q : {q : Circle × ℂ // 1 ≤ ‖q.2‖}, 0 < ‖q.1.2‖ := fun q =>
    zero_lt_one.trans_le q.2
  have hdm : ∀ q : {q : Circle × ℂ // 1 ≤ ‖q.2‖},
      ((‖q.1.2‖⁻¹ : ℝ)) • q.1.2 ∈ Submonoid.unitSphere ℂ := fun q => by
    simp [Submonoid.unitSphere, (hn q).ne']
  let d : C({q : Circle × ℂ // 1 ≤ ‖q.2‖}, Circle) :=
    ⟨fun q => ⟨_, hdm q⟩,
      (((by fun_prop : Continuous fun q : {q : Circle × ℂ // 1 ≤ ‖q.2‖} => ‖q.1.2‖).inv₀
        fun q => (hn q).ne').smul (by fun_prop)).subtype_mk hdm⟩
  have hs : Continuous fun q : {q : Circle × ℂ // 1 ≤ ‖q.2‖} => 2 - ‖q.1.2‖⁻¹ :=
    continuous_const.sub ((by fun_prop : Continuous fun q : {q : Circle × ℂ // 1 ≤ ‖q.2‖} =>
      ‖q.1.2‖).inv₀ fun q => (hn q).ne')
  have hext : ∀ q : {q : Circle × ℂ // 1 ≤ ‖q.2‖},
      T.circleTubeMap (d q, ((2 - ‖q.1.2‖⁻¹ : ℝ) : ℂ) * (q.1.1 : ℂ)) ∈ T.exterior := by
    intro q
    rw [← Circle.exp_arg (d q), T.circleTubeMap_exp, T.apply_mem_exterior_iff, norm_mul,
      Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs]
    exact le_abs.2 (Or.inl (by linarith [inv_le_one_of_one_le₀ q.2]))
  refine ⟨⟨fun q => ⟨_, hext q⟩, (T.circleTubeMap.continuous.comp (d.continuous.prodMk
    ((Complex.continuous_ofReal.comp hs).mul (by fun_prop)))).subtype_mk hext⟩,
    fun u t r h hr => ?_⟩
  have hnr : ‖(r : ℂ) * Complex.exp (t * Complex.I)‖ = r := by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hr]
  have hr1 : 1 ≤ r := hnr ▸ h
  have hd : d ⟨(u, r * Complex.exp (t * Complex.I)), h⟩ = Circle.exp t := Circle.ext (by
    show ((‖(r : ℂ) * Complex.exp (t * Complex.I)‖⁻¹ : ℝ)) • ((r : ℂ) * _) = _
    rw [hnr, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul,
      inv_mul_cancel₀ (zero_lt_one.trans_le hr1).ne', Circle.coe_exp, Complex.ofReal_one,
      one_mul])
  show T.circleTubeMap (d _, _) = _
  rw [hd, T.circleTubeMap_exp]
  simp only [hnr]
  push_cast
  rfl

/-- **The extended solid torus.**  In the zero surgery, a manifold, the new solid torus and a
collar in the exterior form an open copy of `S¹ × ℂ`; the exterior is what is outside the open
solid torus. -/
theorem exists_surgeryTorus
    (hN : ∀ y : T.ZeroSurgerySpace, ∃ φ : OpenPartialHomeomorph T.ZeroSurgerySpace
      (EuclideanSpace ℝ (Fin 3)), y ∈ φ.source) :
    ∃ z : C(Circle × ℂ, T.ZeroSurgerySpace), IsOpenEmbedding z ∧
      (∀ (u : Circle) (w : closedBall (0 : ℂ) 1), z (u, (w : ℂ)) = T.newTorus (w, u)) ∧
      range T.toSurgery = (z '' {q | ‖q.2‖ < 1})ᶜ := by
  classical
  obtain ⟨f, hf⟩ := exists_outerPoint T
  let F : Circle × ℂ → T.ZeroSurgerySpace := fun q =>
    if h : ‖q.2‖ ≤ 1 then T.newTorus (⟨q.2, mem_closedBall_zero_iff.2 h⟩, q.1)
    else T.toSurgery (f ⟨q, (not_le.1 h).le⟩)
  have hout : ∀ q (h : 1 ≤ ‖q.2‖), F q = T.toSurgery (f ⟨q, h⟩) := by
    intro q h
    by_cases h' : ‖q.2‖ ≤ 1
    · simp only [F, dif_pos h']
      refine (T.toSurgery_eq_newTorus_iff.2 ⟨Complex.arg q.2, ?_, ?_⟩).symm
      · obtain ⟨u, w⟩ := q
        have hw : ‖w‖ = 1 := le_antisymm h' h
        have hpol : w = (1 : ℝ) * Complex.exp ((Complex.arg w : ℝ) * Complex.I) := by
          conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I w, hw]
        have h₁ : 1 ≤ ‖((u, (1 : ℝ) * Complex.exp ((Complex.arg w : ℝ) * Complex.I)) :
            Circle × ℂ).2‖ := hpol ▸ h
        rw [show (⟨(u, w), h⟩ : {q : Circle × ℂ // 1 ≤ ‖q.2‖}) = ⟨(u, _), h₁⟩ from
          Subtype.ext (Prod.ext rfl hpol), hf u _ 1 h₁ zero_le_one]
        norm_num
      · show q.2 = _
        conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I q.2, le_antisymm h' h,
          Complex.ofReal_one, one_mul]
    · simp only [F, dif_neg h']
  have hin : ∀ q (h : ‖q.2‖ ≤ 1), F q = T.newTorus (⟨q.2, mem_closedBall_zero_iff.2 h⟩, q.1) :=
    fun q h => dif_pos h
  have hpolar : ∀ q : Circle × ℂ, ∃ t : ℝ, q.2 = ‖q.2‖ * Complex.exp (t * Complex.I) := fun q =>
    ⟨Complex.arg q.2, (Complex.norm_mul_exp_arg_mul_I q.2).symm⟩
  -- the values off the disc, in the tube
  have hval : ∀ q (h : 1 ≤ ‖q.2‖), ∃ t : ℝ, q.2 = ‖q.2‖ * Complex.exp (t * Complex.I) ∧
      (f ⟨q, h⟩ : Sphere₃) = T 0 (t, (2 - ‖q.2‖⁻¹ : ℝ) * (q.1 : ℂ)) := by
    intro q h
    obtain ⟨t, ht⟩ := hpolar q
    have h₁ : 1 ≤ ‖((q.1, ‖q.2‖ * Complex.exp (t * Complex.I)) : Circle × ℂ).2‖ := ht ▸ h
    refine ⟨t, ht, ?_⟩
    rw [show (⟨q, h⟩ : {q : Circle × ℂ // 1 ≤ ‖q.2‖}) = ⟨(q.1, _), h₁⟩ from
      Subtype.ext (Prod.ext rfl ht), hf q.1 t _ h₁ (norm_nonneg _)]
    push_cast
    rfl
  have hcont : Continuous F := by
    have h₁ : IsClosed {q : Circle × ℂ | ‖q.2‖ ≤ 1} := isClosed_le (by fun_prop) continuous_const
    have h₂ : IsClosed {q : Circle × ℂ | 1 ≤ ‖q.2‖} := isClosed_le continuous_const (by fun_prop)
    have c₁ : ContinuousOn F {q | ‖q.2‖ ≤ 1} := by
      rw [continuousOn_iff_continuous_domRestrict]
      have : Continuous fun q : {q : Circle × ℂ | ‖q.2‖ ≤ 1} =>
          T.newTorus (⟨q.1.2, mem_closedBall_zero_iff.2 q.2⟩, q.1.1) :=
        T.newTorus.continuous.comp (((by fun_prop : Continuous fun q :
          {q : Circle × ℂ | ‖q.2‖ ≤ 1} => q.1.2).subtype_mk _).prodMk (by fun_prop))
      exact this.congr fun q => (hin q.1 q.2).symm
    have c₂ : ContinuousOn F {q | 1 ≤ ‖q.2‖} := by
      rw [continuousOn_iff_continuous_domRestrict]
      exact (T.toSurgery.continuous.comp f.continuous).congr fun q => (hout q.1 q.2).symm
    rw [← continuousOn_univ]
    exact (c₁.union_of_isClosed c₂ h₁ h₂).mono fun q _ => (le_total ‖q.2‖ 1)
  have hinj : Injective F := by
    have hti : Injective T.toSurgery := T.isClosedEmbedding_toSurgery.injective
    have hmix : ∀ a b, ‖a.2‖ ≤ 1 → 1 < ‖b.2‖ → F a ≠ F b := by
      intro a b ha hb he
      rw [hin a ha, hout b hb.le] at he
      obtain ⟨t, hx, -⟩ := T.toSurgery_eq_newTorus_iff.1 he.symm
      obtain ⟨s, -, hs⟩ := hval b hb.le
      have hw := T.disc_eq_of_apply_eq (hs.symm.trans hx)
      have hn := congrArg norm hw
      rw [norm_mul, Circle.norm_coe, Circle.norm_coe, mul_one, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (by linarith [inv_lt_one_of_one_lt₀ hb])] at hn
      linarith [inv_lt_one_of_one_lt₀ hb]
    intro a b he
    rcases le_or_gt ‖a.2‖ 1 with ha | ha <;> rcases le_or_gt ‖b.2‖ 1 with hb | hb
    · rw [hin a ha, hin b hb] at he
      have := T.isClosedEmbedding_newTorus.injective he
      exact Prod.ext (Prod.ext_iff.1 this).2 (congrArg Subtype.val (Prod.ext_iff.1 this).1)
    · exact absurd he (hmix a b ha hb)
    · exact absurd he.symm (hmix b a hb ha)
    · rw [hout a ha.le, hout b hb.le] at he
      obtain ⟨t, hta, hfa⟩ := hval a ha.le
      obtain ⟨s, hsb, hfb⟩ := hval b hb.le
      have h := (hfa.symm.trans (congrArg Subtype.val (hti he))).trans hfb
      obtain ⟨-, hw, k, hk⟩ := T.injective h
      have hexp : Complex.exp (t * Complex.I) = Complex.exp (s * Complex.I) := by
        rw [Complex.exp_eq_exp_iff_exists_int]
        refine ⟨k, ?_⟩
        have : (t : ℂ) = s + k * (2 * Real.pi) := by
          exact_mod_cast (by linarith : t = s + k * (2 * Real.pi))
        rw [this]
        ring
      have hna := congrArg norm hw
      rw [norm_mul, norm_mul, Circle.norm_coe, Circle.norm_coe, mul_one, mul_one,
        Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos (by linarith [inv_lt_one_of_one_lt₀ ha]),
        abs_of_pos (by linarith [inv_lt_one_of_one_lt₀ hb]), sub_right_inj, inv_inj] at hna
      rw [hna] at hw
      refine Prod.ext (Circle.ext (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 ?_) hw)) ?_
      · linarith [inv_lt_one_of_one_lt₀ hb]
      · rw [hta, hsb, hna, hexp]
  refine ⟨⟨F, hcont⟩, .of_continuous_injective_isOpenMap hcont hinj
    (Brouwer.isOpenMap_of_continuous_of_injective rfl (ι := id) continuous_id injective_id
      TopManifold.SolidTorusGluing.exists_chart_circle_prod_complex hN hcont hinj),
    fun u w => hin (u, w) (mem_closedBall_zero_iff.1 w.2), ?_⟩
  ext y
  constructor
  · rintro ⟨x, rfl⟩ ⟨q, hq, he⟩
    have hq : ‖q.2‖ < 1 := hq
    change F q = _ at he
    rw [hin q hq.le] at he
    obtain ⟨t, -, hp⟩ := T.toSurgery_eq_newTorus_iff.1 he.symm
    have hn := congrArg norm (show q.2 = _ from hp)
    rw [Complex.norm_exp_ofReal_mul_I] at hn
    exact hq.ne hn
  · intro hy
    rcases T.surgery_cases y with h | ⟨⟨w, u⟩, hp⟩
    · exact h
    · rcases (mem_closedBall_zero_iff.1 w.2).lt_or_eq with hw | hw
      · exact absurd ⟨(u, w), hw, (hin (u, w) hw.le).trans hp⟩ hy
      · exact ⟨f ⟨(u, w), hw.ge⟩, (hout (u, w) hw.ge).symm.trans
          ((hin (u, w) hw.le).trans hp)⟩

end FarTopology.CG
