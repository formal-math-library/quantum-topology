/-
Normal parts of fields along closed curves, and families of framed knots.
-/
import Canon.Lemmas.Topology.SelfLinkingOrder.Embedded
import Canon.Lemmas.Topology.FramedKnotLinking
import Canon.Topology.Knot.FiniteType.SingularKnot

/-!
# Families of knots with nowhere tangent fields

* `SelfLinkingOrder.normalPart c φ`: the part of a field `φ` along a closed curve `c` that is
  normal to the curve.
* `SelfLinkingOrder.limPushLinking_eq_of_segment`: along a smooth family of injective closed curves
  with nowhere tangent fields, the limiting linking integral of the curve with its push-off along
  the normal part of the field does not change.
* `SelfLinkingOrder.exists_pos_forall_mix`: two displacements of a singular framed knot with the
  same signs at the double points and at the zeros of the framing: all small multiples of their
  convex combinations give injective curves with nowhere tangent fields.
-/

open Set Function Filter
open scoped ContDiff InnerProductSpace Topology

noncomputable section

namespace SelfLinkingOrder

/-! ### Functions on the circle -/

/-- The velocity of a closed curve at a point of the circle does not depend on the angle chosen
for the point. -/
theorem deriv_exp_congr (c : Circle → EuclideanSpace ℝ (Fin 3)) {t t' : ℝ}
    (h : Circle.exp t = Circle.exp t') :
    deriv (fun t => c (Circle.exp t)) t = deriv (fun t => c (Circle.exp t)) t' := by
  obtain ⟨m, rfl⟩ := Circle.exp_eq_exp.1 h
  have hf : (fun x => c (Circle.exp (x + m * (2 * Real.pi)))) = fun x => c (Circle.exp x) :=
    funext fun x => by rw [(Circle.periodic_exp.int_mul m) x]
  rw [← deriv_comp_add_const, hf]

/-- Every point of the circle has an angle in `[-π, π]`. -/
theorem exists_mem_Icc_exp_eq (z : Circle) : ∃ t ∈ Icc (-Real.pi) Real.pi, Circle.exp t = z :=
  ⟨Complex.arg z, Ioc_subset_Icc_self (Complex.arg_mem_Ioc z), Circle.exp_arg z⟩

/-- The velocity in the second variable of a smooth function of two variables is smooth. -/
theorem contDiff_deriv_family {C : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} (hC : ContDiff ℝ ∞ C) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => deriv (fun t => C (p.1, t)) p.2 := by
  have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ => fderiv ℝ C p ((0 : ℝ), (1 : ℝ)) :=
    (hC.fderiv_right (m := ∞) le_rfl).clm_apply contDiff_const
  have h2 : (fun p : ℝ × ℝ => deriv (fun t => C (p.1, t)) p.2) =
      fun p => fderiv ℝ C p ((0 : ℝ), (1 : ℝ)) := by
    funext p
    have hd : HasFDerivAt C (fderiv ℝ C p) (p.1, p.2) :=
      (hC.differentiable (by simp) p).hasFDerivAt
    have hl : HasDerivAt (fun t : ℝ => (p.1, t)) ((0 : ℝ), (1 : ℝ)) p.2 :=
      (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
    exact (hd.comp_hasDerivAt p.2 hl).deriv
  rw [h2]
  exact h1

/-! ### The normal part of a field along a closed curve -/

/-- The part of a field `φ` along a closed curve `c` that is normal to the curve. -/
def normalPart (c φ : Circle → EuclideanSpace ℝ (Fin 3)) (z : Circle) : EuclideanSpace ℝ (Fin 3) :=
  φ z - (⟪φ z, deriv (fun t => c (Circle.exp t)) (Complex.arg z)⟫_ℝ /
    ⟪deriv (fun t => c (Circle.exp t)) (Complex.arg z),
      deriv (fun t => c (Circle.exp t)) (Complex.arg z)⟫_ℝ) •
    deriv (fun t => c (Circle.exp t)) (Complex.arg z)

/-- The normal part at the point of angle `t`, in terms of the velocity at `t`. -/
theorem normalPart_exp (c φ : Circle → EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    normalPart c φ (Circle.exp t) = φ (Circle.exp t) -
      (⟪φ (Circle.exp t), deriv (fun t => c (Circle.exp t)) t⟫_ℝ /
        ⟪deriv (fun t => c (Circle.exp t)) t, deriv (fun t => c (Circle.exp t)) t⟫_ℝ) •
      deriv (fun t => c (Circle.exp t)) t := by
  rw [normalPart, deriv_exp_congr c (Circle.exp_arg (Circle.exp t))]

/-- The normal part is normal to the curve. -/
theorem inner_normalPart (c φ : Circle → EuclideanSpace ℝ (Fin 3)) {t : ℝ}
    (h : deriv (fun t => c (Circle.exp t)) t ≠ 0) :
    ⟪normalPart c φ (Circle.exp t), deriv (fun t => c (Circle.exp t)) t⟫_ℝ = 0 := by
  rw [normalPart_exp, inner_sub_left, real_inner_smul_left,
    div_mul_cancel₀ _ (inner_self_ne_zero.2 h), sub_self]

/-- The normal part of a field that is nowhere tangent to the curve is nowhere zero. -/
theorem normalPart_ne_zero {c φ : Circle → EuclideanSpace ℝ (Fin 3)}
    (h : ∀ t, LinearIndependent ℝ ![deriv (fun t => c (Circle.exp t)) t, φ (Circle.exp t)])
    (z : Circle) : normalPart c φ z ≠ 0 := by
  intro hz
  have hli := h (Complex.arg z)
  rw [Circle.exp_arg, LinearIndependent.pair_iff] at hli
  refine one_ne_zero (hli (-(⟪φ z, deriv (fun t => c (Circle.exp t)) (Complex.arg z)⟫_ℝ /
    ⟪deriv (fun t => c (Circle.exp t)) (Complex.arg z),
      deriv (fun t => c (Circle.exp t)) (Complex.arg z)⟫_ℝ)) 1 ?_).2
  rw [neg_smul, one_smul, neg_add_eq_sub]
  exact hz

/-- A field normal to the curve is its own normal part. -/
theorem normalPart_eq_self {c φ : Circle → EuclideanSpace ℝ (Fin 3)}
    (h : ∀ t, ⟪φ (Circle.exp t), deriv (fun t => c (Circle.exp t)) t⟫_ℝ = 0) :
    normalPart c φ = φ := by
  funext z
  obtain ⟨t, rfl⟩ := Circle.exp_surjective z
  rw [normalPart_exp, h t, zero_div, zero_smul, sub_zero]

/-- The normal part of a smooth field along a smooth curve with non-zero velocity is smooth. -/
theorem contDiff_normalPart {c φ : Circle → EuclideanSpace ℝ (Fin 3)}
    (hc : ContDiff ℝ ∞ fun t => c (Circle.exp t))
    (hφ : ContDiff ℝ ∞ fun t => φ (Circle.exp t))
    (h0 : ∀ t, deriv (fun t => c (Circle.exp t)) t ≠ 0) :
    ContDiff ℝ ∞ fun t => normalPart c φ (Circle.exp t) := by
  have hT : ContDiff ℝ ∞ (deriv fun t => c (Circle.exp t)) := (contDiff_infty_iff_deriv.1 hc).2
  simp only [normalPart_exp]
  exact hφ.sub (((hφ.inner ℝ hT).div (hT.inner ℝ hT) fun t => inner_self_ne_zero.2 (h0 t)).smul hT)

/-- Knots with the same curve are equal. -/
theorem parametrizedKnot_ext {K L : ParametrizedKnot} (h : ∀ z, K.toFun z = L.toFun z) : K = L := by
  rcases K with ⟨f, _, _, _⟩
  rcases L with ⟨g, _, _, _⟩
  have : f = g := funext h
  subst this
  rfl

/-! ### Families -/

/-- Along a smooth family `c u`, `u ∈ I`, of injective closed curves with smooth fields `φ u` that
are nowhere tangent to them, the limiting linking integral of the curve with its push-off along
the normal part of the field is the same at any two parameters of `I`. -/
theorem limPushLinking_eq_of_segment {c φ : ℝ → Circle → EuclideanSpace ℝ (Fin 3)} {I : Set ℝ}
    (hI : I.OrdConnected)
    (hc : ContDiff ℝ ∞ fun p : ℝ × ℝ => c p.1 (Circle.exp p.2))
    (hφ : ContDiff ℝ ∞ fun p : ℝ × ℝ => φ p.1 (Circle.exp p.2))
    (hinj : ∀ u ∈ I, Injective (c u))
    (hli : ∀ u ∈ I, ∀ t,
      LinearIndependent ℝ ![deriv (fun t => c u (Circle.exp t)) t, φ u (Circle.exp t)])
    {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I) {Ka Kb : ParametrizedKnot}
    {νa νb : Circle → EuclideanSpace ℝ (Fin 3)}
    (hKa : ∀ z, Ka.toFun z = c a z) (hKb : ∀ z, Kb.toFun z = c b z)
    (hνa : ∀ z, νa z = φ a z) (hνb : ∀ z, νb z = φ b z) :
    Ka.limPushLinking (normalPart Ka.toFun νa) = Kb.limPushLinking (normalPart Kb.toFun νb) := by
  classical
  have hcu : ∀ u, ContDiff ℝ ∞ fun t => c u (Circle.exp t) := fun u =>
    hc.comp (contDiff_const.prodMk contDiff_id)
  have hmem : ∀ u, (if u ∈ I then u else a) ∈ I := fun u => by
    split_ifs with h
    exacts [h, ha]
  set F : ℝ → ParametrizedKnot := fun u => ⟨c (if u ∈ I then u else a), hinj _ (hmem u), hcu _,
    fun t => (hli _ (hmem u) t).ne_zero 0⟩ with hF
  set ν : ℝ → Circle → EuclideanSpace ℝ (Fin 3) := fun u =>
    normalPart (c (if u ∈ I then u else a)) (φ (if u ∈ I then u else a)) with hν
  have hT : ContDiff ℝ ∞ fun p : ℝ × ℝ => deriv (fun t => c p.1 (Circle.exp t)) p.2 :=
    contDiff_deriv_family hc
  have key := ParametrizedKnot.limPushLinking_eq_of_family (F := F) (φ := ν) (I := I)
    ⟨hI, hc.contDiffOn.congr fun p hp => by simp only [hF, if_pos hp.1]⟩
    ⟨hI, ContDiffOn.congr (hφ.contDiffOn.sub (((hφ.inner ℝ hT).contDiffOn.div
      (hT.inner ℝ hT).contDiffOn fun p hp =>
        inner_self_ne_zero.2 ((hli p.1 hp.1 p.2).ne_zero 0)).smul hT.contDiffOn))
      fun p hp => by
        simp only [hν, if_pos hp.1, normalPart_exp]
        rfl⟩
    (fun u t => inner_normalPart _ _ ((hli _ (hmem u) t).ne_zero 0))
    (fun u z => normalPart_ne_zero (hli _ (hmem u)) z) ha hb
  have e1 : F a = Ka := parametrizedKnot_ext fun z => by simp only [hF, if_pos ha, hKa]
  have e2 : F b = Kb := parametrizedKnot_ext fun z => by simp only [hF, if_pos hb, hKb]
  have e3 : ν a = normalPart Ka.toFun νa := by
    simp only [hν, if_pos ha]
    rw [show Ka.toFun = c a from funext hKa, show νa = φ a from funext hνa]
  have e4 : ν b = normalPart Kb.toFun νb := by
    simp only [hν, if_pos hb]
    rw [show Kb.toFun = c b from funext hKb, show νb = φ b from funext hνb]
  rw [e1, e2, e3, e4] at key
  exact key

end SelfLinkingOrder
