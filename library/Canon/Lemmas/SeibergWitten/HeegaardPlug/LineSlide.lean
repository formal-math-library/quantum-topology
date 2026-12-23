/-
Line forms in the pages come from the layers near their edges.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PageSlide
import Canon.Lemmas.SeibergWitten.MovingPath.LineForm
import Canon.Lemmas.Manifold.Propagator.FormsOn

/-!
# Line forms slide along the lines

A function that falls along an exact field and a primitive that is small where it falls slowly are
pulled back by maps that move points along the lines of the field. So it is enough to know them
behind the pages and in thin layers near their edges.

## Main results

* `SeibergWitten.HeegaardPlug.ExactField.isLineForm_slide`: for any slide.
* `SeibergWitten.HeegaardPlug.AlignedField.IsBarrier.isLineForm_slide`: from the pages to the layers
  near their edges.
-/

open Manifold Set SeibergWitten.MovingPath SeibergWitten.VortexSurface Topology
open scoped ContDiff

noncomputable section

namespace SeibergWitten.HeegaardPlug

namespace ExactField

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

variable {N : ExactField o} {V : Set M} {g : M → M}

/-- The pull-back of a smooth one-form by a map that is smooth on an open set. -/
theorem contMDiffOn_formField_pullback {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
    (hα : IsSmoothForm (𝓡 3) α) (hV : IsOpen V) (hg : ContMDiffOn (𝓡 3) (𝓡 3) ∞ g V) :
    ContMDiffOn (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (formField N.frame (pullback (𝓡 3) (𝓡 3) g α)) V := by
  refine contMDiffOn_pi_space.2 fun k x hx => ContMDiffAt.contMDiffWithinAt ?_
  have h1 := hg.contMDiffOn_tangentMapWithin (m := ∞) (by simp) hV.uniqueMDiffOn
  have h2 := contMDiffOn_univ.1 (N.isFrame.contMDiffOn k)
  have h3 : ContMDiffAt (𝓡 3) (𝓡 3).tangent ∞ (fun y => (⟨g y, mfderiv (𝓡 3) (𝓡 3) g y
      (N.frame k y)⟩ : TangentBundle (𝓡 3) M)) x := by
    refine (h1.comp h2.contMDiffOn fun y hy => hy).contMDiffAt (hV.mem_nhds hx)
      |>.congr_of_eventuallyEq ?_
    filter_upwards [hV.mem_nhds hx] with y hy
    exact congrArg (fun L : TangentSpace (𝓡 3) y →L[ℝ] TangentSpace (𝓡 3) (g y) =>
      (⟨g y, L (N.frame k y)⟩ : TangentBundle (𝓡 3) M)) (mfderivWithin_of_isOpen hV hy).symm
  exact hα.contMDiffAt_along (v := fun y _ => mfderiv (𝓡 3) (𝓡 3) g y (N.frame k y))
    (hg.contMDiffAt (hV.mem_nhds hx)) fun _ => h3

/-- Covectors do not become longer if they are pulled back along a map that makes no vector
longer. -/
private theorem dotProduct_self_le {a b : Fin 3 → ℝ} {A : (Fin 3 → ℝ) → Fin 3 → ℝ}
    (h : ∀ u, a ⬝ᵥ u = b ⬝ᵥ A u) (hA : ∀ u, A u ⬝ᵥ A u ≤ u ⬝ᵥ u) : a ⬝ᵥ a ≤ b ⬝ᵥ b := by
  have h0 (u : Fin 3 → ℝ) : 0 ≤ u ⬝ᵥ u := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have h1 : (b ⬝ᵥ A a) ^ 2 ≤ (b ⬝ᵥ b) * (A a ⬝ᵥ A a) := by
    simpa [dotProduct, sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ b (A a)
  rw [← h] at h1
  have h2 := h1.trans (mul_le_mul_of_nonneg_left (hA a) (h0 b))
  rcases (h0 a).eq_or_lt with h3 | h3
  · exact h3 ▸ h0 b
  · exact le_of_mul_le_mul_right (by rwa [← sq]) h3

/-- The derivatives of functions along slides. -/
theorem IsSlideAt.gradient_eq {c : ℝ} {x : M} (h : N.IsSlideAt g c x)
    (hg : MDifferentiableAt (𝓡 3) (𝓡 3) g x) {f : M → ℝ}
    (hf : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) f (g x)) :
    N.gradient (f ∘ g) x ⬝ᵥ N.field x = c * (N.gradient f (g x) ⬝ᵥ N.field (g x)) ∧
      N.gradient (f ∘ g) x ⬝ᵥ N.gradient (f ∘ g) x ≤
        N.gradient f (g x) ⬝ᵥ N.gradient f (g x) := by
  have h1 (u : Fin 3 → ℝ) : N.gradient (f ∘ g) x ⬝ᵥ u = N.gradient f (g x) ⬝ᵥ
      N.coord (g x) (mfderiv (𝓡 3) (𝓡 3) g x (N.vector u x)) := by
    rw [← dirDeriv_eq_dotProduct, ← dirDeriv_eq_dotProduct, dirDeriv, dirDeriv, N.vector_coord]
    exact DFunLike.congr_fun (mfderiv_comp x hf hg) _
  refine ⟨?_, dotProduct_self_le h1 h.dotProduct_le⟩
  rw [h1, h.coord_field, dotProduct_smul, smul_eq_mul]

/-- One-forms pulled back along slides. -/
theorem IsSlideAt.formField_eq {c : ℝ} {x : M} (h : N.IsSlideAt g c x)
    (α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ) :
    let a := formField N.frame (pullback (𝓡 3) (𝓡 3) g α) x
    a ⬝ᵥ N.field x = c * (formField N.frame α (g x) ⬝ᵥ N.field (g x)) ∧
      a ⬝ᵥ a ≤ formField N.frame α (g x) ⬝ᵥ formField N.frame α (g x) := by
  intro a
  have h0 (β : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ) (x : M) (u : Fin 3 → ℝ) :
      formField N.frame β x ⬝ᵥ u = β x fun _ => N.vector u x :=
    (VortexSurface.oneForm_sum_smul (E := EuclideanSpace ℝ (Fin 3)) (β x)
      (fun k => N.frame k x) u).symm
  have h1 (u : Fin 3 → ℝ) : a ⬝ᵥ u = formField N.frame α (g x) ⬝ᵥ
      N.coord (g x) (mfderiv (𝓡 3) (𝓡 3) g x (N.vector u x)) := by
    rw [h0, h0, N.vector_coord]
    rfl
  refine ⟨?_, dotProduct_self_le h1 h.dotProduct_le⟩
  rw [h1, h.coord_field, dotProduct_smul, smul_eq_mul]

/-- **Line forms slide along the lines** -/
theorem isLineForm_slide (N : ExactField o) {X B : Set M} {C c₀ : ℝ} {f : M → ℝ}
    {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f)
    (hα : IsSmoothForm (𝓡 3) α) (hd : ∀ x, extDeriv (𝓡 3) α x = extDeriv (𝓡 3) N.form x)
    (hC : 0 < C)
    (hB : ∀ x ∈ B, |f x| + ‖formField N.frame α x‖ ≤ C * (N.field x ⬝ᵥ N.field x) ∧
      N.gradient f x ⬝ᵥ N.gradient f x + formField N.frame α x ⬝ᵥ formField N.frame α x +
        |formField N.frame α x ⬝ᵥ N.field x| ≤ -(C * (N.gradient f x ⬝ᵥ N.field x)) ∧
      (x ∉ X → N.gradient f x ⬝ᵥ N.field x < 0)) (hV : IsOpen V)
    (hg : ContMDiffOn (𝓡 3) (𝓡 3) ∞ g V) (hc₀ : c₀ ∈ Ioc 0 1)
    (hgV : ∀ x ∈ V, g x ∈ B ∧ (g x ∈ X → x ∈ X) ∧
      N.field (g x) ⬝ᵥ N.field (g x) ≤ N.field x ⬝ᵥ N.field x ∧ ∃ c ∈ Icc c₀ 1, N.IsSlideAt g c x) :
    (∀ x ∈ V, extDeriv (𝓡 3) (pullback (𝓡 3) (𝓡 3) g α) x = extDeriv (𝓡 3) N.form x) ∧
      ContMDiffOn (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (formField N.frame (pullback (𝓡 3) (𝓡 3) g α)) V ∧
      IsLineForm N.frame V X (2 * C / c₀) (f ∘ g) (pullback (𝓡 3) (𝓡 3) g α) := by
  have hgx (x : M) (hx : x ∈ V) := hg.contMDiffAt (hV.mem_nhds hx)
  have h1 (x : M) (hx : x ∈ V) :
      extDeriv (𝓡 3) (pullback (𝓡 3) (𝓡 3) g α) x = extDeriv (𝓡 3) N.form x := by
    obtain ⟨-, -, -, c, -, h1⟩ := hgV x hx
    rw [extDeriv_pullback_apply_of_contMDiffAt (hgx x hx) (hα.differentiableWithinAt (g x)),
      ← h1.pullback_eq, funext hd]
  have h2 (x : M) (hx : x ∈ V) :
      VortexSurface.curlField N.frame (pullback (𝓡 3) (𝓡 3) g α) x = N.field x := by
    funext k
    rw [N.field_apply, VortexSurface.curlField, h1 x hx]
  have h3 {C r s : ℝ} (hC : 0 < C) (hr : 0 ≤ r) (h : r ≤ -(C * s)) : 0 ≤ -s :=
    nonneg_of_mul_nonneg_right (by linarith) hC
  have h0 (u : Fin 3 → ℝ) : 0 ≤ u ⬝ᵥ u := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  refine ⟨h1, contMDiffOn_formField_pullback hα hV hg, hV,
    hf.comp_contMDiffOn hg, contMDiffOn_formField_pullback hα hV hg, fun x hx => ?_, fun x hx => ?_,
    fun x hx hX => ?_⟩
  · obtain ⟨h4, -, h5, c, hc, h6⟩ := hgV x hx
    obtain ⟨h7, -⟩ := hB _ h4
    rw [h2 x hx]
    have h8 := (h6.formField_eq α).2
    set a := formField N.frame (pullback (𝓡 3) (𝓡 3) g α) x
    set b := formField N.frame α (g x)
    have h9 : ‖a‖ ≤ 2 * ‖b‖ := by
      refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
      refine abs_le_of_sq_le_sq ?_ (by positivity)
      have h9 : a i ^ 2 ≤ a ⬝ᵥ a := by
        rw [sq]
        exact Finset.single_le_sum (f := fun i => a i * a i) (fun i _ => mul_self_nonneg _)
          (Finset.mem_univ i)
      have h10 : b ⬝ᵥ b ≤ 3 * ‖b‖ ^ 2 := by
        rw [dotProduct, Fin.sum_univ_three]
        have h11 (i : Fin 3) : b i * b i ≤ ‖b‖ ^ 2 := by
          rw [← sq]
          exact sq_le_sq' (abs_le.1 (norm_le_pi_norm b i)).1 (abs_le.1 (norm_le_pi_norm b i)).2
        linarith [h11 0, h11 1, h11 2]
      nlinarith [sq_nonneg ‖b‖]
    have h10 := mul_le_mul_of_nonneg_left h5 hC.le
    have h11 : 2 * C ≤ 2 * C / c₀ :=
      (le_div_iff₀ hc₀.1).2 (mul_le_of_le_one_right (by positivity) hc₀.2)
    have h12 := mul_le_mul_of_nonneg_right h11 (h0 (N.field x))
    change |f (g x)| + ‖a‖ ≤ _
    linarith [abs_nonneg (f (g x))]
  · obtain ⟨h4, -, -, c, hc, h5⟩ := hgV x hx
    obtain ⟨-, h6, -⟩ := hB _ h4
    intro a
    rw [h2 x hx]
    obtain ⟨h7, h8⟩ := h5.gradient_eq ((hgx x hx).mdifferentiableAt (by simp))
      (hf.mdifferentiableAt (by simp))
    obtain ⟨h9, h10⟩ := h5.formField_eq α
    change N.gradient (f ∘ g) x ⬝ᵥ N.gradient (f ∘ g) x + _ + _ ≤
      -(2 * C / c₀ * (N.gradient (f ∘ g) x ⬝ᵥ N.field x))
    rw [h7, h9, abs_mul, abs_of_nonneg (hc₀.1.le.trans hc.1)]
    have h11 := h3 hC (add_nonneg (add_nonneg (h0 _) (h0 _)) (abs_nonneg _)) h6
    have h12 := mul_le_of_le_one_left (abs_nonneg (formField N.frame α (g x) ⬝ᵥ N.field (g x))) hc.2
    have h13 : C ≤ 2 * C / c₀ * c := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hc₀.1]
      nlinarith [mul_le_mul_of_nonneg_left hc.1 hC.le, mul_pos hC (hc₀.1.trans_le hc.1)]
    have h14 := mul_le_mul_of_nonneg_right h13 h11
    linarith
  · obtain ⟨h4, h5, -, c, hc, h6⟩ := hgV x hx
    have h7 := (h6.gradient_eq ((hgx x hx).mdifferentiableAt (by simp))
      (hf.mdifferentiableAt (by simp))).1
    rw [h2 x hx]
    exact h7.trans_lt (mul_neg_of_pos_of_neg (hc₀.1.trans_le hc.1) ((hB _ h4).2.2 (mt h5 hX)))

/-- Near a point that does not move. -/
theorem isSlideAt_of_eventuallyEq {x : M} (hg : ∀ᶠ y in 𝓝 x, g y = y) : N.IsSlideAt g 1 x := by
  have h1 : g x = x := hg.self_of_nhds
  let Y (x : M) : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] (Fin 3 → ℝ) := (N.coord x).toLinearMap
  let Z (x : M) (u : Fin 3 → ℝ) : EuclideanSpace ℝ (Fin 3) := N.vector u x
  let D : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) := mfderiv (𝓡 3) (𝓡 3) g x
  have h2 : D = .id ℝ _ := (Filter.EventuallyEq.mfderiv_eq hg).trans mfderiv_id
  have h3 (u : Fin 3 → ℝ) : Y (g x) (D (Z x u)) = u := by
    rw [h1, h2]
    exact N.coord_vector x u
  refine ⟨?_, fun u => ?_, ?_⟩
  · change Y (g x) (D (Z x (N.field x))) = _
    rw [h3, one_smul, h1]
  · change Y (g x) (D (Z x u)) ⬝ᵥ Y (g x) (D (Z x u)) ≤ _
    rw [h3]
  · ext u
    let W (x : M) (u : Fin 2 → EuclideanSpace ℝ (Fin 3)) : ℝ := extDeriv (𝓡 3) N.form x u
    change W (g x) (fun i => D (u i)) = W x u
    rw [h1, h2]
    rfl

end ExactField

namespace AlignedField

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) ∞ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d}
  {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ}
  {N : AlignedField F A H P ν ε δ μ B} {r δ₀ δ₁ ℓ₁ κ K C : ℝ}
  {φ : Fin g ⊕ Fin g → OpenPartialHomeomorph (ℂ × ℝ) M} {e : ℝ → ℝ} {m : Fin g ⊕ Fin g → ℝ → ℝ}
  {h : M → ℝ} {β : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} {ℓ' : ℝ}

variable (hb : N.IsBarrier r δ₁ ℓ₁ φ κ K C e m h β) (hδ₁ : δ₁ ≤ δ₀)
  (hP : ∀ j, IsCollar (range (Sum.elim a b j)) w δ₀ (P j) ∧ IsSqueeze w δ₀ (P j) (ν j))
  (hμ : 0 < μ) (hε : 0 < ε) (hℓ' : 0 < ℓ') (hεℓ : ε + 2 * ℓ' < 1 / 2) (hℓ₁ : ℓ' ≤ ℓ₁)
  (hF : ∀ q ∈ F.page.source, q.2 ∈ Ioo (1 + ε) (2 - ε) →
    F.page q ∉ A ∧ F.toExactField.IsProductAt F.height F.page q)
  (hh : ∀ j, ∀ z : ℂ, |z.im| < δ₁ → F.height (P j z) = 0) (hB : H.radius 0 < B)
  {G : ExactField o} (hG : G.frame = N.frame) (hGA : ∀ y ∉ A, G.form y = N.form y) {c₀ : ℝ}
  (hc₀ : c₀ ∈ Ioc 0 1) {ϑ : ℝ → ℝ} (hϑ : ContDiff ℝ ∞ ϑ) (hϑ' : ∀ t, deriv ϑ t ∈ Icc c₀ 1)

include hb hδ₁ hP hμ hε hℓ' hεℓ hℓ₁ hF hh hB hG hGA hc₀ hϑ hϑ'

/-- **Slides to the layers near the edges of the pages.** -/
theorem IsBarrier.isSlideAt {s : M → M} {j : Fin g ⊕ Fin g} {z : ℂ} (hz : |z.im| < δ₁) {t : ℝ}
    (ht : t ∈ Ioo (-(1 - 2 * ε)) 0) (ht' : ϑ t ∈ Ioo (-ℓ') 0)
    (hs : ∀ᶠ u in 𝓝 t, ∀ p, N.edgePoint j p u ∈ F.page.source →
      s (F.page (N.edgePoint j p u)) = F.page (N.edgePoint j p (ϑ u))) :
    let n := N.pageLine j
    ContMDiffAt (𝓡 3) (𝓡 3) ∞ s (n (z, t)) ∧ s (n (z, t)) = n (z, ϑ t) ∧
      G.field (n (z, t)) ⬝ᵥ G.field (n (z, t)) = 1 ∧
      G.field (n (z, ϑ t)) ⬝ᵥ G.field (n (z, ϑ t)) = 1 ∧ G.IsSlideAt s (deriv ϑ t) (n (z, t)) ∧
      ∀ v : ℂ × ℝ, (show EuclideanSpace ℝ (Fin 3) from mfderiv (𝓡 3) (𝓡 3) s (n (z, t))
        (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) n (z, t) v)) =
          mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) n (z, ϑ t) (v.1, deriv ϑ t * v.2) := by
  have ht₀ : -ℓ' / 2 ∈ Ioo (-ℓ') 0 := ⟨by linarith, by linarith⟩
  have hsub {u : ℝ} (hu : u ∈ Ioo (-ℓ') 0) : u ∈ Ioo (-(1 - 2 * ε)) 0 :=
    ⟨by linarith [hu.1], hu.2⟩
  have hPz : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (P j) z := (hP j).1.contMDiffOn.contMDiffAt
    ((isOpen_lt (by fun_prop) continuous_const).mem_nhds (hz.trans_le hδ₁))
  have hhz : ∀ᶠ y in 𝓝 z, F.height (P j y) = 0 := by
    filter_upwards [(isOpen_lt (f := fun z : ℂ => |z.im|) (by fun_prop)
      continuous_const).mem_nhds hz] with y hy using hh j y hy
  have h1 := hb.isLineMap_pageLine (j := j) hδ₁ hP hμ hεℓ hℓ₁ hF hh hB hz ht₀
  have h2 := (hb.page_mem_back j z hz (-ℓ' / 2) ⟨by linarith, by linarith⟩).1
  have h3 := (hP j).2.mfderiv_apply z 0 (hz.trans_le hδ₁) (by norm_num)
  obtain ⟨h4, h5⟩ := N.isLineMap_pageLine hG hGA hB hε hF hhz hPz (hsub ht₀) ht h2 h3 h1
  have h6 := (N.isLineMap_pageLine hG hGA hB hε hF hhz hPz (hsub ht₀) (hsub ht') h2 h3 h1).2
  obtain ⟨h7, h8, h9⟩ := N.isSlideAt_pageLine hG hGA hB hε hF hhz hPz (hsub ht₀) ht h2 h3 h1 hϑ
    (hsub ht') (abs_le.2 ⟨by linarith [hc₀.1, (hϑ' t).1], (hϑ' t).2⟩) hs
  exact ⟨h7, hs.self_of_nhds _ h4, h5.dotProduct_self, h6.dotProduct_self, h8, h9⟩

/-- **Line forms in the pages** come from the layers near their edges. -/
theorem IsBarrier.isLineForm_slide {X : Set M} {C₁ : ℝ} {f : M → ℝ}
    {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f)
    (hα : IsSmoothForm (𝓡 3) α) (hd : ∀ x, extDeriv (𝓡 3) α x = extDeriv (𝓡 3) G.form x)
    (hC₁ : 0 < C₁) (hfα : ∀ x ∈ N.back r ℓ' φ,
      |f x| + ‖formField G.frame α x‖ ≤ C₁ * (G.field x ⬝ᵥ G.field x) ∧
      G.gradient f x ⬝ᵥ G.gradient f x + formField G.frame α x ⬝ᵥ formField G.frame α x +
        |formField G.frame α x ⬝ᵥ G.field x| ≤ -(C₁ * (G.gradient f x ⬝ᵥ G.field x)) ∧
      (x ∉ X → G.gradient f x ⬝ᵥ G.field x < 0))
    (hX : ∀ j z, |z.im| < δ₁ → ∀ t ∈ Ioo (-(1 - 2 * ε)) 0, ∀ t' ∈ Ioo (-(1 - 2 * ε)) 0,
      N.pageLine j (z, t) ∈ X → N.pageLine j (z, t') ∈ X) {V : Set M} (hV : IsOpen V) {s : M → M}
    (hs : ∀ x ∈ V, (x ∈ N.back r ℓ' φ ∧ ∀ᶠ y in 𝓝 x, s y = y) ∨
      ∃ j z t, |z.im| < δ₁ ∧ t ∈ Ioo (-(1 - 2 * ε)) 0 ∧ ϑ t ∈ Ioo (-ℓ') 0 ∧
        N.pageLine j (z, t) = x ∧ ∀ᶠ u in 𝓝 t, ∀ p, N.edgePoint j p u ∈ F.page.source →
          s (F.page (N.edgePoint j p u)) = F.page (N.edgePoint j p (ϑ u))) :
    (∀ x ∈ V, extDeriv (𝓡 3) (pullback (𝓡 3) (𝓡 3) s α) x = extDeriv (𝓡 3) G.form x) ∧
      ContMDiffOn (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (formField G.frame (pullback (𝓡 3) (𝓡 3) s α)) V ∧
      IsLineForm G.frame V X (2 * C₁ / c₀) (f ∘ s) (pullback (𝓡 3) (𝓡 3) s α) := by
  have key (x : M) (hx : x ∈ V) : ContMDiffAt (𝓡 3) (𝓡 3) ∞ s x ∧ s x ∈ N.back r ℓ' φ ∧
      (s x ∈ X → x ∈ X) ∧ G.field (s x) ⬝ᵥ G.field (s x) ≤ G.field x ⬝ᵥ G.field x ∧
        ∃ c ∈ Icc c₀ 1, G.IsSlideAt s c x := by
    rcases hs x hx with ⟨h1, h2⟩ | ⟨j, z, t, hz, ht, ht', rfl, h1⟩
    · have h3 := h2.self_of_nhds
      exact ⟨contMDiffAt_id.congr_of_eventuallyEq h2, h3.symm ▸ h1, by rw [h3]; exact id,
        by rw [h3], 1, ⟨hc₀.2, le_rfl⟩, ExactField.isSlideAt_of_eventuallyEq h2⟩
    · obtain ⟨h2, h3, h4, h5, h6, -⟩ :=
        hb.isSlideAt hδ₁ hP hμ hε hℓ' hεℓ hℓ₁ hF hh hB hG hGA hc₀ hϑ hϑ' hz ht ht' h1
      refine ⟨h2, ?_, ?_, ?_, _, hϑ' t, h6⟩
      · rw [h3]
        exact (hb.pageLine_mem hμ hℓ₁ hz ht').1
      · rw [h3]
        exact hX j z hz _ ⟨by linarith [ht'.1], ht'.2⟩ _ ht
      · rw [h3, h5, h4]
  exact ExactField.isLineForm_slide G hf hα hd hC₁ hfα hV
    (fun x hx => (key x hx).1.contMDiffWithinAt) hc₀ fun x hx => (key x hx).2

end AlignedField

end SeibergWitten.HeegaardPlug
