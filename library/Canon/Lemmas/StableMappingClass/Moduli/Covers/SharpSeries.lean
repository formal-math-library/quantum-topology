/-
Sharp orders are attained in high degree.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Covers.SharpSeries.Forms

/-!
# Sharp orders in high degree

Let `g` be the dimension of the space of holomorphic forms.  A divisor of degree at least
`2 g + 1` on a component allows a function of exactly the order allowed at any given point of it:
multiply by a function `h` allowed by the divisor lowered at the point, so that the divisor becomes
effective; were no function sharp for the effective one, some form would vanish so much that its
products with the quotients by `h` would be more than `g` independent forms.

## Main results

* `StableMappingClass.Moduli.hasSharpSeries`: sharp orders are attained.
-/

open Filter Set
open scoped Manifold ContDiff Topology

namespace StableMappingClass.Moduli

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [CompactSpace X]

/-- **Sharp orders are attained** in degree at least `2 g + 1`. -/
theorem hasSharpSeries :
    HasSharpSeries X (2 * Module.finrank ℂ (RiemannSurface.holomorphicOneForms X) + 1) := by
  classical
  intro x D hdeg
  set K := connectedComponent x
  have := ChartedSpace.locallyConnectedSpace ℂ X
  have hK : IsClopen K := isClopen_connectedComponent
  have hxK : x ∈ K := mem_connectedComponent
  obtain ⟨ψ, hψ⟩ := exists_isIndependentFamily x (D - Finsupp.single x 1)
    (Module.finrank ℂ (RiemannSurface.holomorphicOneForms X) + 1) (by
      have : componentDegree x (Finsupp.single x (1 : ℤ)) = 1 := by
        simp [componentDegree, mem_connectedComponent]
      rw [map_sub, this]
      push_cast
      omega)
  set h := ψ 0 with hh
  have hhm : RiemannSurface.MeromorphicOn h univ := hψ.meromorphicOn 0
  have hhx : RiemannSurface.order h x ≠ ⊤ := by
    have h1 := hψ.order_combination (Pi.single 0 1) (Pi.single_eq_zero_iff.not.2 one_ne_zero)
    have h2 : (fun z => ∑ l, (Pi.single 0 1 : Fin _ → ℂ) l * ψ l z) = h := by
      funext z
      simp [h, Pi.single_apply]
    rwa [h2] at h1
  set N : X → ℤ := fun y => (RiemannSurface.order h y).untop₀
  have hN : ∀ y ∈ K, RiemannSurface.order h y = (N y : WithTop ℤ) := fun y hy =>
    (WithTop.coe_untop₀_of_ne_top fun htop => hhx (order_eq_top_of_mem_connectedComponent hhm htop
      (connectedComponent_eq hy ▸ mem_connectedComponent))).symm
  have hlow : ∀ y ∈ K, (if y = x then 1 else 0) ≤ D y + N y := fun y hy => by
    have := hψ.le_order 0 y
    rw [← hh, hN y hy, WithTop.coe_le_coe, Finsupp.sub_apply, Finsupp.single_apply] at this
    by_cases hyx : y = x
    · rw [if_pos hyx.symm] at this
      rw [if_pos hyx]
      omega
    · rw [if_neg (Ne.symm hyx)] at this
      rw [if_neg hyx]
      omega
  set A : X → ℕ := fun y => (D y + N y).toNat
  have hA : ∀ y ∈ K, (A y : ℤ) = D y + N y := fun y hy =>
    Int.toNat_of_nonneg (le_trans (by split_ifs <;> simp) (hlow y hy))
  have hfin : ((D.support : Set X) ∩ K ∪ {y ∈ K | N y ≠ 0} ∪ {x}).Finite := by
    refine ((D.support.finite_toSet.inter_of_left K).union ?_).union (finite_singleton x)
    refine (finite_order_ne_zero hhm hhx).subset fun y hy => ⟨hy.1, fun h0 => hy.2 ?_⟩
    rw [hN y hy.1] at h0
    exact WithTop.coe_injective h0
  set s := hfin.toFinset
  have hsK : ∀ y ∈ s, y ∈ K := fun y hy => by
    rcases hfin.mem_toFinset.1 hy with (h' | h') | h' <;> [exact h'.2; exact h'.1; exact h' ▸ hxK]
  have hs0 : ∀ y ∈ K, y ∉ s → D y = 0 ∧ N y = 0 ∧ y ≠ x := fun y hy hys => by
    simp only [s, hfin.mem_toFinset, mem_union, mem_inter_iff, Finset.mem_coe,
      Finsupp.mem_support_iff, mem_ofPred_eq, mem_singleton_iff, not_or, not_and, not_not] at hys
    exact ⟨by_contra fun hD => hys.1.1 hD hy, hys.1.2 hy, hys.2⟩
  have hxs : x ∈ s := hfin.mem_toFinset.2 (Or.inr rfl)
  have hAx : A x - 1 + 1 = A x := by
    have h1 := hlow x hxK
    have h2 := hA x hxK
    rw [if_pos rfl] at h1
    omega
  rcases exists_sharp_or_exists_form (A := A) ⟨x, hxs⟩ (⟨A x - 1, by omega⟩ : Fin (A x)) hAx with
    ⟨v, hv, hvx⟩ | ⟨θ, hθy, hθx⟩
  · obtain ⟨f, hf, hfo, hfp⟩ := exists_of_principalPairing_eq_zero hv
    have hfh : RiemannSurface.MeromorphicOn (f * h) univ := fun y _ =>
      MeromorphicAt.mul (hf y trivial) (hhm y trivial)
    have hord : ∀ y, RiemannSurface.order (f * h) y =
        RiemannSurface.order f y + RiemannSurface.order h y := fun y =>
      meromorphicOrderAt_mul (hf y trivial) (hhm y trivial)
    refine ⟨K.indicator (f * h), fun y _ => (meromorphicAt_indicator hK (hfh y trivial)).1,
      fun y => ?_, ?_⟩
    · obtain ⟨-, hon, hoff⟩ := meromorphicAt_indicator hK (hfh y trivial)
      by_cases hy : y ∈ K
      · rw [hon hy, hord, hN y hy]
        have hfy : ((-(A y : ℤ) : ℤ) : WithTop ℤ) ≤ RiemannSurface.order f y := by
          by_cases hys : y ∈ s
          · obtain ⟨g, hg, heq⟩ := hfp ⟨y, hys⟩
            change _ ≤ meromorphicOrderAt _ _
            rw [meromorphicOrderAt_congr heq]
            refine le_trans (le_min (le_meromorphicOrderAt_polarPart _ _) ?_)
              (meromorphicOrderAt_add (meromorphicAt_polarPart _ _ _) hg.meromorphicAt)
            exact le_trans (WithTop.coe_le_coe.2 (by simp : (-(A y : ℤ) : ℤ) ≤ 0))
              hg.meromorphicOrderAt_nonneg
          · exact le_trans (WithTop.coe_le_coe.2 (by simp : (-(A y : ℤ) : ℤ) ≤ 0)) (hfo y hys)
        refine le_trans (le_of_eq ?_) (add_le_add hfy le_rfl)
        rw [← WithTop.coe_add, hA y hy]
        congr 1
        ring
      · rw [hoff hy]
        exact le_top
    · rw [(meromorphicAt_indicator hK (hfh x trivial)).2.1 hxK, hord, hN x hxK]
      obtain ⟨g, hg, heq⟩ := hfp ⟨x, hxs⟩
      have hfx : RiemannSurface.order f x = ((-(A x : ℤ) : ℤ) : WithTop ℤ) := by
        have hp := meromorphicOrderAt_polarPart (fun j => v ⟨⟨x, hxs⟩, j⟩) (chartAt ℂ x x) hAx hvx
        refine (meromorphicOrderAt_congr heq).trans
          ((meromorphicOrderAt_add_eq_left_of_lt hg.meromorphicAt ?_).trans hp)
        rw [hp]
        exact lt_of_lt_of_le (WithTop.coe_lt_coe.2 (by omega : (-(A x : ℤ) : ℤ) < 0))
          hg.meromorphicOrderAt_nonneg
      rw [hfx, ← WithTop.coe_add, hA x hxK]
      congr 1
      ring
  · exfalso
    set q : Fin _ → X → ℂ := fun l => K.indicator (ψ l * h⁻¹)
    have hhi : ∀ y, RiemannSurface.MeromorphicAt h⁻¹ y := fun y => (hhm y trivial).inv
    have hqm : ∀ l y, RiemannSurface.MeromorphicAt (q l) y := fun l y =>
      (meromorphicAt_indicator hK
        (f := ψ l * h⁻¹) ((hψ.meromorphicOn l y trivial).mul (hhi y))).1
    have hmul : ∀ (u : X → ℂ) y, RiemannSurface.MeromorphicAt u y →
        RiemannSurface.order (u * h⁻¹) y =
          RiemannSurface.order u y + -RiemannSurface.order h y := fun u y hu =>
      (meromorphicOrderAt_mul hu (hhi y)).trans (congrArg _ meromorphicOrderAt_inv)
    have hprod : ∀ l y, 0 ≤ RiemannSurface.order (q l) y +
        meromorphicOrderAt (θ.1 ⟨chartAt ℂ y, chart_mem_atlas ℂ y⟩) (chartAt ℂ y y) := by
      intro l y
      have hθ0 := (analyticAt_coefficient θ.2 ⟨chartAt ℂ y, chart_mem_atlas ℂ y⟩
        (mem_chart_target ℂ y)).meromorphicOrderAt_nonneg
      obtain ⟨-, hon, hoff⟩ := meromorphicAt_indicator hK (f := ψ l * h⁻¹)
        ((hψ.meromorphicOn l y trivial).mul (hhi y))
      by_cases hy : y ∈ K
      · have hl : ((-((D - Finsupp.single x 1 : X →₀ ℤ) y) + -N y : ℤ) : WithTop ℤ) ≤
            RiemannSurface.order (q l) y := by
          rw [hon hy, hmul _ _ (hψ.meromorphicOn l y trivial), hN y hy, WithTop.coe_add]
          exact add_le_add (hψ.le_order l y) le_rfl
        refine le_trans ?_ (add_le_add hl le_rfl)
        by_cases hys : y ∈ s
        · have hlo : (((A y : ℤ) - if y = x then 1 else 0 : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt
              (θ.1 ⟨chartAt ℂ y, chart_mem_atlas ℂ y⟩) (chartAt ℂ y y) := by
            by_cases hyx : y = x
            · subst hyx
              refine le_trans (le_of_eq ?_) hθx.symm.le
              rw [if_pos rfl]
              congr 1
              simp only
              omega
            · simpa [hyx] using hθy ⟨y, hys⟩ (fun h => hyx (congrArg Subtype.val h))
          refine le_trans ?_ (add_le_add le_rfl hlo)
          rw [← WithTop.coe_add, hA y hy, Finsupp.sub_apply, Finsupp.single_apply]
          refine WithTop.coe_le_coe.2 (le_of_eq ?_)
          by_cases hyx : y = x
          · subst hyx
            simp
            ring
          · simp [hyx, Ne.symm hyx]
            ring
        · obtain ⟨hD0, hN0, hyx⟩ := hs0 y hy hys
          refine add_nonneg (WithTop.coe_le_coe.2 ?_) hθ0
          simp [hD0, hN0, Ne.symm hyx]
      · rw [hoff hy]
        exact le_trans le_top (le_of_eq (top_add _).symm)
    choose Ω hΩ hΩq using fun l =>
      exists_form_eventuallyEq_mul (fun y _ => hqm l y) θ.2 (hprod l)
    have hind : LinearIndependent ℂ (fun l => (⟨Ω l, hΩ l⟩ :
        RiemannSurface.holomorphicOneForms X)) := by
      refine Fintype.linearIndependent_iff.2 fun a ha => ?_
      by_contra hne
      push Not at hne
      have ha0 : a ≠ 0 := fun h0 => by simp [h0] at hne
      have hcm := (le_order_combination hψ.meromorphicOn a).1 x trivial
      have hcq : (fun z => ∑ l, a l * q l z) =
          K.indicator ((fun z => ∑ l, a l * ψ l z) * h⁻¹) := by
        funext z
        by_cases hz : z ∈ K <;> simp [q, hz, Finset.sum_mul, mul_assoc]
      have hQ : RiemannSurface.order (fun z => ∑ l, a l * q l z) x ≠ ⊤ := by
        rw [hcq, (meromorphicAt_indicator hK
          (f := (fun z => ∑ l, a l * ψ l z) * h⁻¹) (hcm.mul (hhi x))).2.1 hxK,
          hmul _ _ hcm, hN x hxK]
        exact WithTop.add_ne_top.2 ⟨hψ.order_combination a ha0, WithTop.coe_ne_top⟩
      have hzero : meromorphicOrderAt (((fun z => ∑ l, a l * q l z) ∘ (chartAt ℂ x).symm) *
          θ.1 ⟨chartAt ℂ x, chart_mem_atlas ℂ x⟩) (chartAt ℂ x x) = ⊤ := by
        rw [meromorphicOrderAt_eq_top_iff]
        filter_upwards [eventually_all.2 fun l =>
          hΩq l ⟨chartAt ℂ x, chart_mem_atlas ℂ x⟩ _ (mem_chart_target ℂ x)] with w hw
        have := congrFun (congrFun (congrArg Subtype.val ha) ⟨chartAt ℂ x, chart_mem_atlas ℂ x⟩) w
        simp only [Submodule.coe_sum, SetLike.val_smul, Finset.sum_apply, Pi.smul_apply,
          smul_eq_mul, hw, ZeroMemClass.coe_zero, Pi.zero_apply] at this
        simp only [Pi.mul_apply, Function.comp_apply, Finset.sum_mul, mul_assoc]
        exact this
      rw [meromorphicOrderAt_mul ((le_order_combination (fun l y _ => hqm l y) a).1 x trivial)
        (analyticAt_coefficient θ.2 _ (mem_chart_target ℂ x)).meromorphicAt] at hzero
      exact WithTop.add_ne_top.2 ⟨hQ, hθx ▸ WithTop.coe_ne_top⟩ hzero
    simpa using hind.fintype_card_le_finrank

end StableMappingClass.Moduli
