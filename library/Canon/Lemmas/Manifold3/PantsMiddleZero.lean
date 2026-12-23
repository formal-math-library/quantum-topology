/-
The annulus with one hole times the circle filled along three tori, the slope on the inner one
being zero.
-/
import Canon.Lemmas.Manifold3.DehnFillingAnnulus
import Canon.Lemmas.Manifold3.DehnFillingSlope
import Canon.Lemmas.Manifold3.PantsFilling

/-!
# A zero slope on the inner circle of the annulus with one hole

Let `P` be the annulus `1/4 ≤ |x| ≤ 2` with the open disc of radius `1/4` about `3/4` removed.
Filling the torus of `P × S¹` over the inner circle with the slope `0` gives the product of the
disc with one hole and the circle, and the slide of the plane carries this onto the annulus times
the circle, the circle of the hole going onto the inner circle by a translation. So the fillings
of `P × S¹` along the three tori, the slope over the inner circle being `0`, are fillings of the
annulus times the circle along two.

* `Manifold3.PantsFilling.isDehnFilling_zero_inner_of_annulus`: a filling of the annulus times
  the circle gives a filling of `P × S¹`.
* `Manifold3.PantsFilling.isDehnFilling_zero_inner_iff`: with existence, the two are equivalent.
* `Manifold3.PantsFilling.isDehnFilling_zero_inner_sphere_iff`: the case of the three-sphere.
-/

namespace Manifold3.PantsFilling

open Set Metric Topology AnnulusOuterFilling

variable {α₁ β₁ α₂ β₂ : ℤ} {T : Fin 3 → Set (Pants × Circle)}
  {γ : Fin 3 → Circle → Pants × Circle} {c : Fin 2 → Circle → Ann × Circle}

/-- A filling of the annulus times the circle along the slopes `t ↦ (2 t ^ β₁, t ^ α₁)` and
`t ↦ (t ^ β₂ / 4, t ^ α₂)` is a filling of the annulus with one hole times the circle along the
same slope on the outer circle, the slope `0` on the inner circle and the slope with the same
exponents over the circle of the hole about `3/4`. -/
theorem isDehnFilling_zero_inner_of_annulus
    (hT₀ : T 0 = {x | ‖(x.1 : ℂ)‖ = 2}) (hT₁ : T 1 = {x | ‖(x.1 : ℂ)‖ = 1 / 4})
    (hT₂ : T 2 = {x | ‖(x.1 : ℂ) - 3 / 4‖ = 1 / 4})
    (hγ₀ : ∀ t, ((γ 0 t).1 : ℂ) = 2 * ((t ^ β₁ : Circle) : ℂ) ∧ (γ 0 t).2 = t ^ α₁)
    (hγ₁ : ∀ t, ((γ 1 t).1 : ℂ) = 1 / 4 * ((t⁻¹ : Circle) : ℂ) ∧ (γ 1 t).2 = 1)
    (hγ₂ : ∀ t, ((γ 2 t).1 : ℂ) = 3 / 4 + 1 / 4 * ((t ^ β₂ : Circle) : ℂ) ∧ (γ 2 t).2 = t ^ α₂)
    (hc₀ : ∀ t, ((c 0 t).1 : ℂ) = 2 * ((t ^ β₁ : Circle) : ℂ) ∧ (c 0 t).2 = t ^ α₁)
    (hc₁ : ∀ t, ((c 1 t).1 : ℂ) = 1 / 4 * ((t ^ β₂ : Circle) : ℂ) ∧ (c 1 t).2 = t ^ α₂)
    {X : Type*} [TopologicalSpace X]
    (h : IsDehnFilling (Ann × Circle) ![{x | ‖(x.1 : ℂ)‖ = 2}, {x | ‖(x.1 : ℂ)‖ = 1 / 4}] c X) :
    IsDehnFilling (Pants × Circle) T γ X := by
  -- the first stage, with the inner curve run counterclockwise
  have hA1 := isDehnFillingGluing_inner 0 (fun t => γ 1 t⁻¹) (fun t => by
    obtain ⟨h1, h2⟩ := hγ₁ t⁻¹
    exact ⟨by rw [h1, inv_inv], by rw [h2, zpow_zero]⟩)
  -- the second stage, carried back by the slide
  let e : OffAnn × Circle ≃ₜ Ann × Circle := slideHomeomorph.prodCongr (Homeomorph.refl Circle)
  obtain ⟨hN, hcomp, j', g', hg'⟩ := IsDehnFilling.of_homeomorph e.symm h
  have hj : ∀ x : Pants × Circle, tw incl (hA 0) x = (incl x.1, x.2) := fun x =>
    Prod.ext rfl (by
      show x.2 * dir (x.1 : ℂ) ^ (-(0 : ℤ)) = x.2
      rw [neg_zero, zpow_zero, mul_one])
  have he : ∀ x : Pants × Circle, ((e (tw incl (hA 0) x)).1 : ℂ) = slide (x.1 : ℂ) ∧
      (e (tw incl (hA 0) x)).2 = x.2 := fun x => by
    rw [hj x]
    exact ⟨coe_slideHomeomorph (incl x.1), rfl⟩
  have hcirc : ∀ {r : ℝ} (u : Circle), 0 ≤ r → ‖(r : ℂ) * (u : ℂ)‖ = r := fun u hr => by
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg hr]
  have hhole : ∀ x : ℂ, ‖x - 3 / 4‖ = 1 / 4 → ‖x‖ ≤ 1 ∧ 1 / 4 ≤ ‖x‖ := by
    intro x hx
    have h1 := norm_sub_norm_le x (3 / 4 : ℂ)
    have h2 := norm_sub_norm_le (3 / 4 : ℂ) x
    have h3 : ‖(3 / 4 : ℂ)‖ = 3 / 4 := by norm_num
    rw [hx, h3] at h1
    rw [norm_sub_rev, hx, h3] at h2
    exact ⟨by linarith, by linarith⟩
  -- the tori and the curves of the second stage
  have hT : (fun k : Fin 2 => e.symm ''
      (![{x : Ann × Circle | ‖(x.1 : ℂ)‖ = 2}, {x | ‖(x.1 : ℂ)‖ = 1 / 4}] k)) =
      fun k => tw incl (hA 0) '' (![T 0, T 2] k) := by
    funext k
    ext y
    rw [e.symm.image_eq_preimage_symm, mem_preimage]
    fin_cases k
    · show ‖((e y).1 : ℂ)‖ = 2 ↔ y ∈ tw incl (hA 0) '' T 0
      rw [hT₀]
      constructor
      · intro hy
        have hy' : ‖slide (y.1 : ℂ)‖ = 2 := by rw [← coe_slideHomeomorph]; exact hy
        have hy2 : ‖(y.1 : ℂ)‖ = 2 := by
          refine le_antisymm (mem_offAnn.1 y.1.2).1 ?_
          rcases le_total ‖(y.1 : ℂ)‖ 1 with h1 | h1
          · rw [slide_of_norm_le_one h1] at hy'
            have h2 := norm_sub_le (y.1 : ℂ) (3 / 4)
            have h3 : ‖(3 / 4 : ℂ)‖ = 3 / 4 := by norm_num
            rw [h3] at h2
            linarith
          · rcases le_total ‖(y.1 : ℂ)‖ 2 with h2 | h2
            · have hr := ramp_of_mem h1 h2
              have e1 : slide (y.1 : ℂ) =
                  (y.1 : ℂ) - ((3 / 4 * (2 - ‖(y.1 : ℂ)‖) : ℝ) : ℂ) := by rw [slide, hr]
              have h3 := norm_sub_le (y.1 : ℂ) ((3 / 4 * (2 - ‖(y.1 : ℂ)‖) : ℝ) : ℂ)
              rw [← e1, hy', Complex.norm_real, Real.norm_of_nonneg (by nlinarith)] at h3
              linarith
            · exact h2
        refine ⟨(⟨y.1, mem_pants.2 ⟨hy2.le, by rw [hy2]; norm_num, (mem_offAnn.1 y.1.2).2⟩⟩, y.2),
          hy2, ?_⟩
        rw [hj]
        rfl
      · rintro ⟨x, hx, rfl⟩
        have hx' : ‖(x.1 : ℂ)‖ = 2 := hx
        rw [(he x).1, slide_of_two_le_norm hx'.ge]
        exact hx'
    · show ‖((e y).1 : ℂ)‖ = 1 / 4 ↔ y ∈ tw incl (hA 0) '' T 2
      rw [hT₂]
      constructor
      · intro hy
        have hy' : ‖slide (y.1 : ℂ)‖ = 1 / 4 := by rw [← coe_slideHomeomorph]; exact hy
        have hy1 : ‖(y.1 : ℂ)‖ ≤ 1 := by
          rcases le_total ‖(y.1 : ℂ)‖ 1 with h1 | h1
          · exact h1
          · rcases le_total ‖(y.1 : ℂ)‖ 2 with h2 | h2
            · have hr := ramp_of_mem h1 h2
              have e1 : slide (y.1 : ℂ) =
                  (y.1 : ℂ) - ((3 / 4 * (2 - ‖(y.1 : ℂ)‖) : ℝ) : ℂ) := by rw [slide, hr]
              have h3 := norm_sub_norm_le (y.1 : ℂ) ((3 / 4 * (2 - ‖(y.1 : ℂ)‖) : ℝ) : ℂ)
              rw [← e1, hy', Complex.norm_real, Real.norm_of_nonneg (by nlinarith)] at h3
              linarith
            · rw [slide_of_two_le_norm h2] at hy'
              linarith
        have hy3 : ‖(y.1 : ℂ) - 3 / 4‖ = 1 / 4 := by rw [← slide_of_norm_le_one hy1]; exact hy'
        refine ⟨(⟨y.1, mem_pants.2 ⟨(mem_offAnn.1 y.1.2).1, (hhole _ hy3).2, hy3.ge⟩⟩, y.2),
          hy3, ?_⟩
        rw [hj]
        rfl
      · rintro ⟨x, hx, rfl⟩
        have hx' : ‖(x.1 : ℂ) - 3 / 4‖ = 1 / 4 := hx
        rw [(he x).1, slide_of_norm_le_one (hhole _ hx').1]
        exact hx'
  have hc : (fun k u => e.symm (c k u)) = fun k u => tw incl (hA 0) (![γ 0, γ 2] k u) := by
    funext k u
    rw [e.symm_apply_eq]
    fin_cases k
    · obtain ⟨h1, h2⟩ := hγ₀ u
      refine Prod.ext (Subtype.ext ?_) ?_
      · show ((c 0 u).1 : ℂ) = ((e (tw incl (hA 0) (γ 0 u))).1 : ℂ)
        have h3 : ‖((γ 0 u).1 : ℂ)‖ = 2 := by
          rw [h1]
          simpa using hcirc (r := 2) (u ^ β₁) (by norm_num)
        rw [(hc₀ u).1, (he _).1, slide_of_two_le_norm h3.ge, h1]
      · show (c 0 u).2 = (e (tw incl (hA 0) (γ 0 u))).2
        rw [(hc₀ u).2, (he _).2, h2]
    · obtain ⟨h1, h2⟩ := hγ₂ u
      refine Prod.ext (Subtype.ext ?_) ?_
      · show ((c 1 u).1 : ℂ) = ((e (tw incl (hA 0) (γ 2 u))).1 : ℂ)
        have h3 : ‖((γ 2 u).1 : ℂ) - 3 / 4‖ = 1 / 4 := by
          rw [h1, add_sub_cancel_left]
          simpa using hcirc (r := 1 / 4) (u ^ β₂) (by norm_num)
        rw [(hc₁ u).1, (he _).1, slide_of_norm_le_one (hhole _ h3).1, h1, add_sub_cancel_left]
      · show (c 1 u).2 = (e (tw incl (hA 0) (γ 2 u))).2
        rw [(hc₁ u).2, (he _).2, h2]
  rw [hT, hc] at hg'
  have hd : ∀ (i : Fin 1) (k : Fin 2), Disjoint {x : Pants × Circle | ‖(x.1 : ℂ)‖ = 1 / 4}
      (![T 0, T 2] k) := by
    intro _ k
    rw [Set.disjoint_left]
    intro x hx hx'
    have h1 : ‖(x.1 : ℂ)‖ = 1 / 4 := hx
    fin_cases k
    · have h2 : x ∈ T 0 := hx'
      rw [hT₀] at h2
      have h3 : ‖(x.1 : ℂ)‖ = 2 := h2
      linarith
    · have h2 : x ∈ T 2 := hx'
      rw [hT₂] at h2
      have h3 : ‖(x.1 : ℂ) - 3 / 4‖ = 1 / 4 := h2
      have h4 := norm_sub_norm_le (3 / 4 : ℂ) (x.1 : ℂ)
      have h5 : ‖(3 / 4 : ℂ)‖ = 3 / 4 := by norm_num
      rw [norm_sub_rev, h3, h5, h1] at h4
      norm_num at h4
  let σ : Fin 3 ≃ Fin 1 ⊕ Fin 2 :=
    (Equiv.swap (0 : Fin 3) 1).trans (finSumFinEquiv (m := 1) (n := 2)).symm
  have h2 := (hA1.stage hg' hd).comp_equiv σ
  have hT' : T = fun k => Sum.elim (fun _ : Fin 1 => {x : Pants × Circle | ‖(x.1 : ℂ)‖ = 1 / 4})
      (fun k : Fin 2 => ![T 0, T 2] k) (σ k) := by
    funext k
    fin_cases k
    · rfl
    · exact hT₁
    · rfl
  have hγ' : (fun k => Sum.elim (fun _ : Fin 1 => fun t => γ 1 t⁻¹) (fun k : Fin 2 => ![γ 0, γ 2] k)
      (σ k)) = fun k => if k = 1 then (fun t => γ 1 t⁻¹) else γ k := by
    funext k
    fin_cases k <;> rfl
  rw [← hT'] at h2
  have h3 : IsDehnFillingVia (j' ∘ tw incl (hA 0)) T
      (fun k => if k = 1 then (fun t => γ 1 t⁻¹) else γ k) := by
    rw [← hγ']
    exact ⟨_, h2⟩
  refine (h3.isDehnFilling_of_subset_boundary isTopologicalManifold_pants_prod_circle
    (fun i x hx => ?_)).of_inv_curve fun k => ?_
  · rw [boundary_pants_prod_circle]
    fin_cases i
    · have hx' : x ∈ T 0 := hx
      rw [hT₀] at hx'
      exact Or.inl hx'
    · have hx' : x ∈ T 1 := hx
      rw [hT₁] at hx'
      exact Or.inr (Or.inl hx')
    · have hx' : x ∈ T 2 := hx
      rw [hT₂] at hx'
      exact Or.inr (Or.inr hx')
  · by_cases hk : k = 1
    · subst hk
      right
      funext u
      simp
    · left
      rw [if_neg hk]

/-- The fillings of the annulus with one hole times the circle with the slope `0` on the inner
circle are the fillings of the annulus times the circle along the other two slopes, as soon as
one filling of the latter kind exists. -/
theorem isDehnFilling_zero_inner_iff
    (hT₀ : T 0 = {x | ‖(x.1 : ℂ)‖ = 2}) (hT₁ : T 1 = {x | ‖(x.1 : ℂ)‖ = 1 / 4})
    (hT₂ : T 2 = {x | ‖(x.1 : ℂ) - 3 / 4‖ = 1 / 4})
    (hγ₀ : ∀ t, ((γ 0 t).1 : ℂ) = 2 * ((t ^ β₁ : Circle) : ℂ) ∧ (γ 0 t).2 = t ^ α₁)
    (hγ₁ : ∀ t, ((γ 1 t).1 : ℂ) = 1 / 4 * ((t⁻¹ : Circle) : ℂ) ∧ (γ 1 t).2 = 1)
    (hγ₂ : ∀ t, ((γ 2 t).1 : ℂ) = 3 / 4 + 1 / 4 * ((t ^ β₂ : Circle) : ℂ) ∧ (γ 2 t).2 = t ^ α₂)
    (hc₀ : ∀ t, ((c 0 t).1 : ℂ) = 2 * ((t ^ β₁ : Circle) : ℂ) ∧ (c 0 t).2 = t ^ α₁)
    (hc₁ : ∀ t, ((c 1 t).1 : ℂ) = 1 / 4 * ((t ^ β₂ : Circle) : ℂ) ∧ (c 1 t).2 = t ^ α₂)
    {Y : Type*} [TopologicalSpace Y]
    (hY : IsDehnFilling (Ann × Circle) ![{x | ‖(x.1 : ℂ)‖ = 2}, {x | ‖(x.1 : ℂ)‖ = 1 / 4}] c Y)
    (X : Type*) [TopologicalSpace X] :
    IsDehnFilling (Pants × Circle) T γ X ↔
      IsDehnFilling (Ann × Circle) ![{x | ‖(x.1 : ℂ)‖ = 2}, {x | ‖(x.1 : ℂ)‖ = 1 / 4}] c X := by
  have key : IsDehnFilling (Pants × Circle) T γ Y :=
    isDehnFilling_zero_inner_of_annulus hT₀ hT₁ hT₂ hγ₀ hγ₁ hγ₂ hc₀ hc₁ hY
  exact ⟨fun h => by
    obtain ⟨f⟩ := key.nonempty_homeomorph h
    exact hY.of_homeomorph_right f,
    isDehnFilling_zero_inner_of_annulus hT₀ hT₁ hT₂ hγ₀ hγ₁ hγ₂ hc₀ hc₁⟩

/-- With the slope `0` on the inner circle and the slopes `t ↦ (2 t ^ β₁, t ^ α₁)` and
`t ↦ (3/4 + t ^ β₂ / 4, t ^ α₂)` on the two others, where `α_i` and `β_i` are coprime, the filled
space is the three-sphere exactly when `α₁ β₂ - α₂ β₁ = ± 1`. -/
theorem isDehnFilling_zero_inner_sphere_iff
    (hT₀ : T 0 = {x | ‖(x.1 : ℂ)‖ = 2}) (hT₁ : T 1 = {x | ‖(x.1 : ℂ)‖ = 1 / 4})
    (hT₂ : T 2 = {x | ‖(x.1 : ℂ) - 3 / 4‖ = 1 / 4})
    (hγ₀ : ∀ t, ((γ 0 t).1 : ℂ) = 2 * ((t ^ β₁ : Circle) : ℂ) ∧ (γ 0 t).2 = t ^ α₁)
    (hγ₁ : ∀ t, ((γ 1 t).1 : ℂ) = 1 / 4 * ((t⁻¹ : Circle) : ℂ) ∧ (γ 1 t).2 = 1)
    (hγ₂ : ∀ t, ((γ 2 t).1 : ℂ) = 3 / 4 + 1 / 4 * ((t ^ β₂ : Circle) : ℂ) ∧ (γ 2 t).2 = t ^ α₂)
    (h₁ : IsCoprime β₁ α₁) (h₂ : IsCoprime β₂ α₂) :
    IsDehnFilling (Pants × Circle) T γ (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ↔
      α₁ * β₂ - α₂ * β₁ = 1 ∨ α₁ * β₂ - α₂ * β₁ = -1 := by
  have hm : ∀ (r : ℝ) (u : Circle), 1 / 4 ≤ r → r ≤ 2 → (r : ℂ) * (u : ℂ) ∈ Ann := fun r u h h' => by
    rw [mem_ann, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (by linarith)]
    exact ⟨h', h⟩
  let c : Fin 2 → Circle → Ann × Circle :=
    ![fun t => (⟨((2 : ℝ) : ℂ) * ((t ^ β₁ : Circle) : ℂ), hm 2 _ (by norm_num) le_rfl⟩, t ^ α₁),
      fun t => (⟨((1 / 4 : ℝ) : ℂ) * ((t ^ β₂ : Circle) : ℂ), hm _ _ le_rfl (by norm_num)⟩,
        t ^ α₂)]
  have hc₀ : ∀ t, ((c 0 t).1 : ℂ) = 2 * ((t ^ β₁ : Circle) : ℂ) ∧ (c 0 t).2 = t ^ α₁ := fun t =>
    ⟨by simp [c], rfl⟩
  have hc₁ : ∀ t, ((c 1 t).1 : ℂ) = 1 / 4 * ((t ^ β₂ : Circle) : ℂ) ∧ (c 1 t).2 = t ^ α₂ :=
    fun t => ⟨by simp [c], rfl⟩
  obtain ⟨a, b, hab⟩ := h₂
  obtain ⟨x, y, hxy⟩ := h₁
  have hqp : IsCoprime (a * β₁ + b * α₁) (α₁ * β₂ - α₂ * β₁) :=
    ⟨x * β₂ + y * α₂, y * a - x * b, by linear_combination hxy + (x * β₁ + y * α₁) * hab⟩
  obtain ⟨Y, tY, hY⟩ := AnnulusFilling.exists_isDehnFilling_solidTorus hqp
  have hY' := AnnulusFilling.isDehnFilling_of_solidTorus (Homeomorph.refl (Ann × Circle))
    (T := ![{x | ‖(x.1 : ℂ)‖ = 2}, {x | ‖(x.1 : ℂ)‖ = 1 / 4}]) (c := c) hab rfl rfl hc₀ hc₁ hY
  rw [isDehnFilling_zero_inner_iff hT₀ hT₁ hT₂ hγ₀ hγ₁ hγ₂ hc₀ hc₁ hY']
  exact isDehnFilling_annulus_pair_sphere_iff (Homeomorph.refl (Ann × Circle)) α₁ β₁ α₂ β₂
    rfl rfl hc₀ hc₁

end Manifold3.PantsFilling
