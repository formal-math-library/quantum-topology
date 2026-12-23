/-
Small displacements of a singular framed knot.
-/
import Canon.Lemmas.Topology.SelfLinkingOrder.Determinant
import Canon.Lemmas.Topology.SelfLinkingOrder.Family

/-!
# Small displacements of a singular framed knot

A displacement of a singular framed knot `K` is a pair of smooth fields `d`, `g` along the circle:
the curve is moved to `K + s • d` and the framing to `σ + s • g`.  The signs of
`det (κ'(a), κ'(b), d(a) - d(b))` at the double points `κ(a) = κ(b)` and of
`det (κ'(t), σ'(t), g(t))` at the zeros of the framing say how the displacement resolves the
singularities.  `SelfLinkingOrder.exists_pos_forall_mix`: if two displacements have the same signs,
then all small positive multiples of all their convex combinations give injective curves with
nowhere tangent fields.
-/

open Set Function Filter
open scoped ContDiff InnerProductSpace Topology

noncomputable section

namespace SelfLinkingOrder

/-- Two displacements `(d₀, g₀)`, `(d₁, g₁)` of a singular framed knot with the same signs at the
double points and at the zeros of the framing: for all small `s > 0` and all `u ∈ [0, 1]`, the
curve `K + s • ((1 - u) • d₀ + u • d₁)` is injective and the field
`σ + s • ((1 - u) • g₀ + u • g₁)` is nowhere tangent to it. -/
theorem exists_pos_forall_mix (K : SingularFramedKnot)
    {d₀ d₁ g₀ g₁ : Circle → EuclideanSpace ℝ (Fin 3)}
    (hd₀ : ContDiff ℝ ∞ fun t => d₀ (Circle.exp t))
    (hd₁ : ContDiff ℝ ∞ fun t => d₁ (Circle.exp t))
    (hg₀ : ContDiff ℝ ∞ fun t => g₀ (Circle.exp t))
    (hg₁ : ContDiff ℝ ∞ fun t => g₁ (Circle.exp t))
    (hdbl : ∀ a b, Circle.exp a ≠ Circle.exp b → K.toFun (Circle.exp a) = K.toFun (Circle.exp b) →
      0 < det3E (deriv (fun t => K.toFun (Circle.exp t)) a)
          (deriv (fun t => K.toFun (Circle.exp t)) b) (d₀ (Circle.exp a) - d₀ (Circle.exp b)) *
        det3E (deriv (fun t => K.toFun (Circle.exp t)) a)
          (deriv (fun t => K.toFun (Circle.exp t)) b) (d₁ (Circle.exp a) - d₁ (Circle.exp b)))
    (hzero : ∀ t, K.frame.toFun (Circle.exp t) = 0 →
      0 < det3E (deriv (fun t => K.toFun (Circle.exp t)) t)
          (deriv (fun t => K.frame.toFun (Circle.exp t)) t) (g₀ (Circle.exp t)) *
        det3E (deriv (fun t => K.toFun (Circle.exp t)) t)
          (deriv (fun t => K.frame.toFun (Circle.exp t)) t) (g₁ (Circle.exp t))) :
    ∃ s₀ > 0, ∀ s ∈ Ioc (0 : ℝ) s₀, ∀ u ∈ Icc (0 : ℝ) 1,
      Injective (fun z => K.toFun z + s • ((1 - u) • d₀ z + u • d₁ z)) ∧
      ∀ t, LinearIndependent ℝ
        ![deriv (fun t => K.toFun (Circle.exp t) +
            s • ((1 - u) • d₀ (Circle.exp t) + u • d₁ (Circle.exp t))) t,
          K.frame.toFun (Circle.exp t) +
            s • ((1 - u) • g₀ (Circle.exp t) + u • g₁ (Circle.exp t))] := by
  have hκ := K.contDiff'
  have hσ := K.frame.contDiff'
  have h1le : (1 : WithTop ℕ∞) ≤ ∞ := by norm_cast
  have hκ' : ContDiff ℝ ∞ (deriv fun t => K.toFun (Circle.exp t)) :=
    (contDiff_infty_iff_deriv.1 hκ).2
  have hd₀' : ContDiff ℝ ∞ (deriv fun t => d₀ (Circle.exp t)) := (contDiff_infty_iff_deriv.1 hd₀).2
  have hd₁' : ContDiff ℝ ∞ (deriv fun t => d₁ (Circle.exp t)) := (contDiff_infty_iff_deriv.1 hd₁).2
  have hmix : ∀ {f₀ f₁ : ℝ → EuclideanSpace ℝ (Fin 3)}, ContDiff ℝ ∞ f₀ → ContDiff ℝ ∞ f₁ →
      ContDiff ℝ 1 fun p : ℝ × ℝ => (1 - p.1) • f₀ p.2 + p.1 • f₁ p.2 := fun h0 h1 =>
    (((contDiff_const.sub contDiff_fst).smul (h0.comp contDiff_snd)).add
      (contDiff_fst.smul (h1.comp contDiff_snd))).of_le h1le
  obtain ⟨s₁, hs₁, h1⟩ := exists_pos_forall_exp_eq (κ := fun t => K.toFun (Circle.exp t))
    (E := fun p => (1 - p.1) • d₀ (Circle.exp p.2) + p.1 • d₁ (Circle.exp p.2))
    (hκ.of_le h1le) (fun t => by simp only [Circle.periodic_exp t]) K.deriv_ne_zero'
    (hmix hd₀ hd₁) (fun u t => by simp only [Circle.periodic_exp t])
    (fun u hu a b hne heq x y c h0 => eq_zero_of_det3E_ne_zero
      (det3E_combo_ne_zero (hdbl a b hne heq) hu) (by
        rw [← h0]
        module))
  obtain ⟨s₂, hs₂, h2⟩ := exists_pos_forall_linearIndependent
    (τ := deriv fun t => K.toFun (Circle.exp t)) (σ := fun t => K.frame.toFun (Circle.exp t))
    (E' := fun p => (1 - p.1) • deriv (fun t => d₀ (Circle.exp t)) p.2 +
      p.1 • deriv (fun t => d₁ (Circle.exp t)) p.2)
    (G := fun p => (1 - p.1) • g₀ (Circle.exp p.2) + p.1 • g₁ (Circle.exp p.2))
    (hκ'.of_le h1le) (hσ.of_le h1le) K.deriv_ne_zero' K.frame.normal' (hmix hd₀' hd₁')
    (hmix hg₀ hg₁)
    (fun u hu t ht x y c h0 => eq_zero_of_det3E_ne_zero
      (det3E_combo_ne_zero (hzero t ht) hu) h0)
  refine ⟨min s₁ s₂, lt_min hs₁ hs₂, fun s hs u hu => ⟨?_, fun t => ?_⟩⟩
  · intro z w h
    obtain ⟨t, ht, rfl⟩ := exists_mem_Icc_exp_eq z
    obtain ⟨t', ht', rfl⟩ := exists_mem_Icc_exp_eq w
    exact h1 s ⟨hs.1, hs.2.trans (min_le_left _ _)⟩ u hu t ht t' ht' h
  · have hder : ∀ t, deriv (fun t => K.toFun (Circle.exp t) +
        s • ((1 - u) • d₀ (Circle.exp t) + u • d₁ (Circle.exp t))) t =
        deriv (fun t => K.toFun (Circle.exp t)) t +
          s • ((1 - u) • deriv (fun t => d₀ (Circle.exp t)) t +
            u • deriv (fun t => d₁ (Circle.exp t)) t) := fun t => by
      have e1 := ((contDiff_infty_iff_deriv.1 hκ).1 t).hasDerivAt
      have e2 := ((contDiff_infty_iff_deriv.1 hd₀).1 t).hasDerivAt
      have e3 := ((contDiff_infty_iff_deriv.1 hd₁).1 t).hasDerivAt
      exact (e1.add (((e2.const_smul (1 - u)).add (e3.const_smul u)).const_smul s)).deriv
    obtain ⟨t₁, ht₁, he⟩ := exists_mem_Icc_exp_eq (Circle.exp t)
    have key := h2 s ⟨hs.1, hs.2.trans (min_le_right _ _)⟩ u hu t₁ ht₁
    have e5 : deriv (fun t => K.toFun (Circle.exp t) +
        s • ((1 - u) • d₀ (Circle.exp t) + u • d₁ (Circle.exp t))) t₁ =
        deriv (fun t => K.toFun (Circle.exp t) +
          s • ((1 - u) • d₀ (Circle.exp t) + u • d₁ (Circle.exp t))) t :=
      deriv_exp_congr (fun z => K.toFun z + s • ((1 - u) • d₀ z + u • d₁ z)) he
    rw [← he, ← e5, hder]
    exact key

end SelfLinkingOrder
