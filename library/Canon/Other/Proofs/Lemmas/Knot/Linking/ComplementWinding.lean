import Canon.Other.Proofs.Lemmas.Knot.Wirtinger.AbelianHom
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.WallTube

/-!
# Windings of functions on the complement of a link

A nowhere zero function on the complement of a link winds along a closed curve as many times as a
fixed combination of the linking numbers of the curve with the components says.

## Main results

* `Canon.Link.exists_forall_hasLogShift`
-/

noncomputable section

open Set Complex
open scoped Real

namespace Canon.Link

/-- The winding along loops of a nowhere zero function on the complement of a link is a linear
combination of the linking numbers with the components. -/
theorem exists_forall_hasLogShift (L : Link) {h : EuclideanSpace ℝ (Fin 3) → ℂ}
    (hc : ContinuousOn h L.complement) (h0 : ∀ x ∈ L.complement, h x ≠ 0) :
    ∃ k : Fin L.numComponents → ℤ, ∀ (γ : ℝ → EuclideanSpace ℝ (Fin 3)), Continuous γ →
      Function.Periodic γ 1 → ∀ hγ : ∀ i, AreDisjointLoops γ (L.curve i),
      HasLogShift (fun t => h (γ t)) (∑ i, k i * Canon.linkingNumber (hγ i)) := by
  let f : C(↥L.complement, AddCircle (1 : ℝ)) :=
    ⟨fun x => ((arg (h x) / (2 * π) : ℝ) : AddCircle (1 : ℝ)), continuousOn_univ.1
      (WallTube.continuousOn_comp_arg
        (G := fun p : ℝ × Unit => ((p.1 / (2 * π) : ℝ) : AddCircle (1 : ℝ)))
        ((AddCircle.continuous_mk' (1 : ℝ)).comp (continuous_fst.div_const _))
        (fun _ θ => by
          simp only [add_div, div_self (by positivity : (2 * π : ℝ) ≠ 0)]
          exact AddCircle.coe_add_period 1 _)
        (a := fun x : ↥L.complement => h x) (b := fun _ => ())
        (continuousOn_univ.2 (hc.domRestrict)) continuousOn_const fun x _ => h0 x x.2)⟩
  obtain ⟨x⟩ : Nonempty ↥L.complement :=
    (isPathConnected_iff_pathConnectedSpace.1 L.isPathConnected_complement).nonempty
  have lift : ∀ y, ∃ e, e ∈ ((↑) : ℝ → AddCircle (1 : ℝ)) ⁻¹' {f y} := fun y => ⟨_, rfl⟩
  choose e he using lift
  obtain ⟨k, hk⟩ := L.exists_eq_prod_zpow_angleHom x
    ((turns ⟨e x, he x⟩).comp (FundamentalGroup.map f x))
  refine ⟨fun i => (k i).toAdd, fun γ hcont hper hγ => ?_⟩
  have hmem : ∀ t, γ t ∈ L.complement := fun t ht => by
    obtain ⟨i, s, hs⟩ := mem_iUnion.1 ht
    exact (hγ i).apply_ne t s hs.symm
  obtain ⟨m, hm⟩ := exists_hasLogShift (f := fun t => h (γ t))
    (hc.comp_continuous hcont hmem)
    (fun t => congrArg h (hper t)) fun t => h0 _ (hmem t)
  have hlog := hm
  obtain ⟨Λ, hΛ, eΛ, pΛ⟩ := hlog
  set y : ↥L.complement := ⟨γ 0, hmem 0⟩ with hy
  let p : Path y y :=
    { toFun := fun t => ⟨γ t, hmem t⟩
      continuous_toFun := (hcont.comp continuous_subtype_val).subtype_mk _
      source' := rfl
      target' := Subtype.ext (by simpa using hper 0) }
  set g := FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p)
  -- the turns of the phase along the loop are the winding
  have hturn : ∀ e₀, (turns e₀ (FundamentalGroup.map f y g)).toAdd = m := by
    intro e₀
    have hcoe : ∀ t, (((Λ t).im / (2 * π) : ℝ) : AddCircle (1 : ℝ)) = f ⟨γ t, hmem t⟩ := by
      intro t
      have h1 : exp (((Λ t).im : ℂ) * I) = exp ((arg (h (γ t)) : ℂ) * I) := by
        have e2 : exp (Λ t) = h (γ t) := eΛ t
        have e1 := norm_mul_exp_arg_mul_I (exp (Λ t))
        rw [e2] at e1
        refine mul_left_cancel₀ (b := exp (((Λ t).im : ℂ) * I))
          (show ((‖h (γ t)‖ : ℝ) : ℂ) ≠ 0 by simp [h0 _ (hmem t)]) ?_
        rw [e1, ← e2, norm_exp, ofReal_exp, ← exp_add, re_add_im]
      obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 h1
      have h2 : (Λ t).im = arg (h (γ t)) + n * (2 * π) := by
        simpa using congrArg Complex.im hn
      show _ = ((arg (h (γ t)) / (2 * π) : ℝ) : AddCircle (1 : ℝ))
      rw [h2, add_div, mul_div_assoc, div_self (by positivity : (2 * π : ℝ) ≠ 0), mul_one,
        AddCircle.coe_add]
      simp
    set c : ℝ := e₀.1 - (Λ 0).im / (2 * π)
    have hc0 : ((c : ℝ) : AddCircle (1 : ℝ)) = 0 := by
      rw [AddCircle.coe_sub, hcoe, show ((e₀.1 : ℝ) : AddCircle (1 : ℝ)) = f y from e₀.2,
        sub_self]
    have := turns_eq e₀ (p.map f.continuous)
      ⟨fun t => (Λ t).im / (2 * π) + c, by fun_prop⟩
      (fun t => by
        rw [ContinuousMap.coe_mk, AddCircle.coe_add, hc0, add_zero, hcoe]
        rfl)
      (by simp [c])
    have h1 : (Λ 1).im = (Λ 0).im + m * (2 * π) := by
      have := congrArg Complex.im (pΛ 0)
      simpa using this
    simp only [ContinuousMap.coe_mk, Set.Icc.coe_one, Set.Icc.coe_zero, h1, add_div, mul_div_assoc,
      div_self (by positivity : (2 * π : ℝ) ≠ 0)] at this
    exact_mod_cast (this.trans (by ring) : _ = (m : ℝ))
  -- move the base point
  have := (isPathConnected_iff_pathConnectedSpace.1 L.isPathConnected_complement)
  let a : Path x y := PathConnectedSpace.somePath x y
  obtain ⟨g₀, hg₀⟩ := (FundamentalGroup.fundamentalGroupMulEquivOfPath a).surjective g
  have key := congrArg Multiplicative.toAdd (hk g₀)
  rw [MonoidHom.comp_apply, ← turns_map_conj f a ⟨e x, he x⟩ ⟨e y, he y⟩ g₀, hg₀, hturn,
    toAdd_prod] at key
  convert hm using 1
  rw [key]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [toAdd_zpow, smul_eq_mul, mul_comm]
  congr 1
  rw [← L.angleHom_conj (a.map L.complementMap.continuous), ← L.map_complementMap_conj, hg₀]
  exact (L.isLinkingHom_angleHom y γ hγ p (fun _ => rfl) i).symm

end Canon.Link

end
