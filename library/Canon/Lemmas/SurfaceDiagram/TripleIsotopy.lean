/-
Link diagrams on a surface: three graphs crossing pairwise once, with the crossings in the same
order, are isotopic.
-/
import Canon.Lemmas.SurfaceDiagram.GraphPictureReparam
import Canon.Lemmas.SurfaceDiagram.TripleCrossing
import Canon.Lemmas.Analysis.PointPush

/-!
# Isotopy of three graphs which cross pairwise once

A link diagram which in a chart window is the graph picture of three graphs crossing pairwise
once is isotopic to one which is the graph picture of any three other graphs crossing pairwise
once, equal to the first near the sides of the window, whose three crossings come in the same
order along the first coordinate:
`Skein.SurfaceDiagram.IsGraphPicture.exists_isotopic_of_isTripleCrossing`.  The crossings are
first moved to the abscissae of the new crossings along the first coordinate, then the graphs
are moved vertically.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Skein

namespace SurfaceDiagram

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F] {B : Set F}
  {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}
  {z₀ : EuclideanSpace ℝ (Fin 2)} {r₁ r₂ : ℝ}

/-- Three increasing reals form a strictly increasing family. -/
theorem strictMono_vecCons₃ {a b c : ℝ} (hab : a < b) (hbc : b < c) :
    StrictMono ![a, b, c] := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> linarith

/-- **Three graphs crossing pairwise once, with the crossings in the same order, are
isotopic.**  Let `D` be a graph picture of three graphs `f i` which cross pairwise once, and
let `g i` be three functions which agree with the `f i` near the two sides of the window and
cross pairwise once, the three crossings being distinct and in the same order along the first
coordinate as those of the `f i`.  Then there is a link diagram isotopic to `D` which is the
graph picture of the `g i` with the same signs and agrees with `D` outside the open window. -/
theorem IsGraphPicture.exists_isotopic_of_isTripleCrossing [IsManifold (𝓡∂ 2) ∞ F] [T2Space F]
    (hB : B ⊆ (𝓡∂ 2).boundary F) (he : IsSmoothChart (𝓡 2) e)
    (hW : {z | |z 0 - z₀ 0| ≤ r₁ ∧ |z 1 - z₀ 1| ≤ r₂} ⊆ e.target)
    {f g : Fin 3 → ℝ → ℝ} {δ : Fin 3 → Fin 3 → ℝ} {D : SurfaceDiagram B}
    (hD : IsGraphPicture e z₀ r₁ r₂ f (fun i j _ => δ i j) D) (hg : ∀ i, ContDiff ℝ ∞ (g i))
    (hgW : ∀ i x, |x - z₀ 0| ≤ r₁ → |g i x - z₀ 1| < r₂) {r : ℝ} (hr : r < r₁)
    (hside : ∀ i x, r ≤ |x - z₀ 0| → |x - z₀ 0| ≤ r₁ → f i x = g i x)
    {a₀₁ a₀₂ a₁₂ b₀₁ b₀₂ b₁₂ : ℝ} (hf : IsTripleCrossing (z₀ 0) r r₁ f a₀₁ a₀₂ a₁₂)
    (hg' : IsTripleCrossing (z₀ 0) r r₁ g b₀₁ b₀₂ b₁₂)
    (hord : (a₀₁ < a₀₂ ∧ b₀₁ < b₀₂) ∨ (a₀₂ < a₀₁ ∧ b₀₂ < b₀₁)) :
    ∃ D' : SurfaceDiagram B, D.IsotopicB D' ∧
      IsGraphPicture e z₀ r₁ r₂ g (fun i j _ => δ i j) D' ∧ AgreeOff e z₀ r₁ r₂ D D' := by
  have hfc : ∀ i, Continuous (f i) := fun i => (hD.contDiff i).continuous
  have hgc : ∀ i, Continuous (g i) := fun i => (hg i).continuous
  have A01 := abs_lt.1 hf.abs_lt₀₁
  have A02 := abs_lt.1 hf.abs_lt₀₂
  have A12 := abs_lt.1 hf.abs_lt₁₂
  have B01 := abs_lt.1 hg'.abs_lt₀₁
  have B02 := abs_lt.1 hg'.abs_lt₀₂
  have B12 := abs_lt.1 hg'.abs_lt₁₂
  -- an increasing diffeomorphism of the line which carries the crossings to the crossings
  obtain ⟨θ, hθ, hθd, hθa, hθb, hθ01, hθ02, hθ12⟩ : ∃ θ : ℝ → ℝ, ContDiff ℝ ∞ θ ∧
      (∀ x, 0 < deriv θ x) ∧ (∀ x, x ≤ z₀ 0 - r → θ x = x) ∧ (∀ x, z₀ 0 + r ≤ x → θ x = x) ∧
      θ a₀₁ = b₀₁ ∧ θ a₀₂ = b₀₂ ∧ θ a₁₂ = b₁₂ := by
    rcases hord with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · have ha' := hf.lt_of_lt hfc hr.le ha
      have hb' := hg'.lt_of_lt hgc hr.le hb
      obtain ⟨θ, h1, h2, h3, h4, h5⟩ := SmoothReparam.exists_contDiff_deriv_pos_apply_eq
        (a := z₀ 0 - r) (b := z₀ 0 + r) (strictMono_vecCons₃ ha ha') (strictMono_vecCons₃ hb hb')
        (fun i => by fin_cases i <;> simp <;> linarith)
        (fun i => by fin_cases i <;> simp <;> linarith)
        (fun i => by fin_cases i <;> simp <;> linarith)
        (fun i => by fin_cases i <;> simp <;> linarith)
      exact ⟨θ, h1, h2, h3, h4, h5 0, h5 1, h5 2⟩
    · have ha' := hf.lt_of_gt hfc hr.le ha
      have hb' := hg'.lt_of_gt hgc hr.le hb
      obtain ⟨θ, h1, h2, h3, h4, h5⟩ := SmoothReparam.exists_contDiff_deriv_pos_apply_eq
        (a := z₀ 0 - r) (b := z₀ 0 + r) (strictMono_vecCons₃ ha' ha) (strictMono_vecCons₃ hb' hb)
        (fun i => by fin_cases i <;> simp <;> linarith)
        (fun i => by fin_cases i <;> simp <;> linarith)
        (fun i => by fin_cases i <;> simp <;> linarith)
        (fun i => by fin_cases i <;> simp <;> linarith)
      exact ⟨θ, h1, h2, h3, h4, h5 2, h5 1, h5 0⟩
  have htop : Filter.Tendsto θ Filter.atTop Filter.atTop :=
    SmoothReparam.tendsto_atTop_of_eq_affine (b := z₀ 0 + r) (α := 1) (β := 0) one_pos
      fun t ht => by rw [hθb t ht]; ring
  have hbot : Filter.Tendsto θ Filter.atBot Filter.atBot :=
    SmoothReparam.tendsto_atBot_of_eq_affine (a := z₀ 0 - r) (α := 1) (β := 0) one_pos
      fun t ht => by rw [hθa t ht]; ring
  have hψs : ContDiff ℝ ∞ (SmoothReparam.homeomorph θ hθ hθd htop hbot).symm :=
    SmoothReparam.contDiff_homeomorph_symm hθ hθd htop hbot
  obtain ⟨ψ, hψ⟩ : ∃ ψ : ℝ → ℝ, ψ = (SmoothReparam.homeomorph θ hθ hθd htop hbot).symm :=
    ⟨_, rfl⟩
  rw [← hψ] at hψs
  have hθψ : ∀ x, θ (ψ x) = x := fun x => by
    rw [hψ]
    exact (SmoothReparam.homeomorph θ hθ hθd htop hbot).apply_symm_apply x
  have hψθ : ∀ x, ψ (θ x) = x := fun x => by
    rw [hψ]
    exact (SmoothReparam.homeomorph θ hθ hθd htop hbot).symm_apply_apply x
  have hmono : StrictMono θ := strictMono_of_deriv_pos hθd
  have hψd : ∀ x, 0 < deriv ψ x := by
    intro x
    have h1 : HasDerivAt θ (deriv θ (ψ x)) (ψ x) := (hθ.differentiable (by simp) _).hasDerivAt
    have h2 : HasDerivAt ψ (deriv ψ x) x := (hψs.differentiable (by simp) _).hasDerivAt
    have h3 := h1.comp x h2
    have h4 : θ ∘ ψ = id := funext hθψ
    rw [h4] at h3
    have h5 := h3.unique (hasDerivAt_id x)
    have h6 := hθd (ψ x)
    by_contra hcon
    have := mul_nonpos_of_nonneg_of_nonpos h6.le (not_lt.1 hcon)
    linarith
  have hθr : ∀ x, r ≤ |x - z₀ 0| → θ x = x := by
    intro x hx
    rcases le_abs'.1 hx with h | h
    · exact hθa x (by linarith)
    · exact hθb x (by linarith)
  have hψr : ∀ x, r ≤ |x - z₀ 0| → ψ x = x := fun x hx => by
    have h1 := hψθ x
    rwa [hθr x hx] at h1
  have hψW : ∀ x, |x - z₀ 0| ≤ r₁ → |ψ x - z₀ 0| ≤ r₁ := by
    intro x hx
    by_cases h : r ≤ |ψ x - z₀ 0|
    · have h1 := hθr (ψ x) h
      rw [hθψ] at h1
      rw [← h1]
      exact hx
    · exact (not_le.1 h).le.trans hr.le
  -- the graphs moved by the diffeomorphism
  have hfψ : IsTripleCrossing (z₀ 0) r r₁ (fun i x => f i (ψ x)) b₀₁ b₀₂ b₁₂ := by
    have h1 := hf.comp hD.contDiff hmono hθψ hψθ (hψs.differentiable (by simp)) hψd hψW
      (by rw [hθ01]; exact hg'.abs_lt₀₁) (by rw [hθ02]; exact hg'.abs_lt₀₂)
      (by rw [hθ12]; exact hg'.abs_lt₁₂)
    rwa [hθ01, hθ02, hθ12] at h1
  have hfψc : ∀ i, Continuous fun x => f i (ψ x) := fun i => (hfc i).comp hψs.continuous
  obtain ⟨D₁, hiso₁, hpic₁, hoff₁⟩ := hD.exists_isotopic_of_reparam hB he hW
    (g := fun i x => f i (ψ x)) (fun i => (hD.contDiff i).comp hψs) hθ hθd hr hθr
    (fun i x => by simp only [hψθ]) (δ' := fun i j _ => δ i j) (fun _ _ _ _ _ _ => rfl)
  have hb : b₀₁ ≠ b₀₂ ∧ b₀₂ ≠ b₁₂ ∧ b₀₁ ≠ b₁₂ := by
    rcases hord with ⟨-, hb⟩ | ⟨-, hb⟩
    · have h1 := hg'.lt_of_lt hgc hr.le hb
      exact ⟨hb.ne, h1.ne, (hb.trans h1).ne⟩
    · have h1 := hg'.lt_of_gt hgc hr.le hb
      exact ⟨hb.ne', h1.ne', (h1.trans hb).ne'⟩
  obtain ⟨D₂, hiso₂, hpic₂, hoff₂⟩ := hpic₁.exists_isotopic_of_sign_eq hB he hW hg hgW hr
    (fun i x hx hx' => by
      show f i (ψ x) = g i x
      rw [hψr x hx]
      exact hside i x hx hx')
    (fun i j x hx => hfψ.sign_sub_eq hg' hfψc hgc hr.le i j hx)
    (fun i j x hx hij hxe => ⟨hfψ.deriv_ne hij hx hxe, hg'.deriv_ne hij hx (by
      have h0 := hfψ.sign_sub_eq hg' hfψc hgc hr.le i j hx
      rw [sub_eq_zero.2 hxe, sign_zero] at h0
      exact sub_eq_zero.1 (sign_eq_zero_iff.1 h0.symm))⟩)
    (fun i j i' j' x hx hij hij' hxe hxe' => hfψ.pair_eq hb.1 hb.2.1 hb.2.2 hij hij' hx hxe hxe')
  exact ⟨D₂, hiso₁.trans hiso₂, hpic₂, hoff₁.trans hoff₂⟩

end SurfaceDiagram

end Skein
