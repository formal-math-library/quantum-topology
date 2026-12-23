/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Supplements.GraphHQFT.Unique.CouponMoves
import Canon.Lemmas.Supplements.GraphHQFT.Unique.Elements
import Canon.Lemmas.Supplements.GraphHQFT.Unique.PartsMatch
import Canon.Lemmas.Supplements.GraphHQFT.Unique.StraightParts

/-!
# Diffeomorphisms between the ends of isotopies

A diffeomorphism that matches a part of two manifolds up to an isotopy still does so when isotopies
of both manifolds correct the framing.

## Main definitions

* `Supplements.GraphHQFT.between`: the corrected diffeomorphism.

## Main results

* `Supplements.GraphHQFT.IsMove.trans`: one homotopy after another.
* `Supplements.GraphHQFT.exists_isMove_between`: the homotopy on the part.
* `Supplements.GraphHQFT.carriesAt_between`: the framing is carried.
-/

open Set Topology Filter Function Manifold HQFT Clasper
open FurtherTheory.GraphHQFT
open scoped unitInterval Manifold ContDiff

noncomputable section

namespace Supplements.GraphHQFT

/-- One homotopy after another. -/
theorem IsMove.trans {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z] {A : Set Y} {B : Set Z}
    {F : Set Y} {f g l : Y → Z} {T T' : C(I × Y, Z)} (h : IsMove A B F f g T)
    (h' : IsMove A B F g l T') : ∃ T'', IsMove A B F f l T'' := by
  let H : ContinuousMap.Homotopy (T.comp ⟨fun y => (0, y), by fun_prop⟩)
      (T.comp ⟨fun y => (1, y), by fun_prop⟩) := ⟨T, fun _ => rfl, fun _ => rfl⟩
  let H' : ContinuousMap.Homotopy (T.comp ⟨fun y => (1, y), by fun_prop⟩)
      (T'.comp ⟨fun y => (1, y), by fun_prop⟩) :=
    ⟨T', fun y => (h'.zero y).trans (h.one y).symm, fun _ => rfl⟩
  have key (p : Z → Prop) (y : Y) (h₁ : ∀ t, p (T (t, y))) (h₂ : ∀ t, p (T' (t, y))) (t : I) :
      p (H.trans H' (t, y)) := by
    rw [ContinuousMap.Homotopy.trans_apply]
    split_ifs
    exacts [h₁ _, h₂ _]
  refine ⟨(H.trans H').toContinuousMap, fun y => ((H.trans H').apply_zero y).trans (h.zero y),
    fun y => ((H.trans H').apply_one y).trans (h'.one y), fun t y hy => ?_, fun t y hy => ?_⟩
  · exact key (· ∉ B) y (fun t => h.off t y hy) (fun t => h'.off t y hy) t
  · exact key (· = f y) y (fun t => h.fixed t y hy) (fun t => (h'.fixed t y hy).trans
      ((h.one y).symm.trans (h.fixed 1 y hy))) t

variable {V W W' : HQFT.Cobordism.{0} 2}

/-- The diffeomorphism `Ψ`, between the ends of two isotopies. -/
def between (D : SupportedIsotopy (𝓡∂ (2 + 1)) W.W) (Ψ : W.W ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ W'.W)
    (D' : SupportedIsotopy (𝓡∂ (2 + 1)) W'.W) : W.W ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ W'.W :=
  (D.diffeo 1).trans (Ψ.trans (D'.diffeo 1).symm)

theorem isPreserving_between {D : SupportedIsotopy (𝓡∂ (2 + 1)) W.W}
    {Ψ : W.W ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ W'.W} {D' : SupportedIsotopy (𝓡∂ (2 + 1)) W'.W}
    (h : W.orientation.IsPreserving W'.orientation Ψ) :
    W.orientation.IsPreserving W'.orientation (between D Ψ D') :=
  (((isPreserving_diffeo D' 1).symm (by simp) (D'.diffeo 1)).comp h
    ((D'.diffeo 1).symm.mdifferentiable (by simp)) (Ψ.mdifferentiable (by simp))).comp
      (isPreserving_diffeo D 1) ((Ψ.trans (D'.diffeo 1).symm).mdifferentiable (by simp))
        ((D.diffeo 1).mdifferentiable (by simp))

variable {Γ : RibbonGraph V} {j : V.W → W.W} {j' : V.W → W'.W} {A : Set V.W} {T : C(I × V.W, V.W)}
  {Ψ : W.W ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ W'.W} {D : SupportedIsotopy (𝓡∂ (2 + 1)) W.W}
  {D' : SupportedIsotopy (𝓡∂ (2 + 1)) W'.W}

/-- An isotopy that keeps the arcs and the coupons keeps the points off the graph. -/
theorem KeepsGraph.notMem_support (hT : KeepsGraph Γ A T)
    (hA : ∀ c, Γ.coupon c '' (Icc 0 1 ×ˢ Icc 0 1 ×ˢ {0}) ⊆ A) (t : I) {w : V.W}
    (hw : w ∉ Γ.support) : T (t, w) ∉ Γ.support := by
  rintro (h | h) <;> obtain ⟨i, p, hp, h⟩ := mem_iUnion.1 h
  · have h₁ := hT.fixed t _ (hA i (mem_image_of_mem _ hp))
    exact hw (.inl (mem_iUnion.2 ⟨i, p, hp, hT.injective t (h₁.trans h)⟩))
  · obtain ⟨s, u, z⟩ := p
    obtain ⟨rfl : s = 1 / 2, hu, rfl : z = 0⟩ := hp
    have h₁ : framing Γ (T (t, w)) = ∅ := Eq.trans (Eq.symm (hT.carries t w))
      ((congrArg _ (framing_eq_empty hw)).trans (image_empty _))
    exact (h ▸ framing_nonempty hu : (framing Γ (T (t, w))).Nonempty).ne_empty h₁

/-- The matched part under the corrected diffeomorphism. -/
theorem exists_isMove_between (hj : Continuous j) (hj' : Continuous j') (hT : KeepsGraph Γ A T)
    (hΨ : ∀ w, Ψ (j w) = j' (T (1, w))) (hTs : ∀ t, ∀ w ∉ Γ.support, T (t, w) ∉ Γ.support)
    {B : Set W.W} {B' : Set W'.W} (hB : ∀ w, j w ∈ B → w ∈ Γ.support)
    (hB' : ∀ w, j' w ∈ B' → w ∈ Γ.support) (hΨB : ∀ x, Ψ x ∈ B' → x ∈ B)
    (hD : ∀ u, ∀ x ∈ B, D.toFun u x = x) (hD' : ∀ u, ∀ x ∈ B', D'.toFun u x = x) {F : Set V.W}
    (hF : F ⊆ A) (hFD : ∀ u, ∀ w ∈ F, D.toFun u (j w) = j w)
    (hFD' : ∀ u, ∀ w ∈ F, D'.toFun u (j' w) = j' w) :
    ∃ T', IsMove Γ.support B' F j' (between D Ψ D' ∘ j) T' := by
  have h₁ : IsMove Γ.support B' F j' (Ψ ∘ j) ⟨fun p => j' (T p), by fun_prop⟩ :=
    ⟨fun w => congrArg j' (hT.zero w), fun w => (hΨ w).symm, fun t w hw h => hTs t w hw (hB' _ h),
      fun t w hw => congrArg j' (hT.fixed t w (hF hw))⟩
  have hc : Continuous fun p : I × V.W => D'.invFun p.1 (Ψ (D.toFun p.1 (j p.2))) :=
    D'.contMDiff_invFun.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk
      (Ψ.continuous.comp (D.contMDiff_toFun.continuous.comp
        ((continuous_subtype_val.comp continuous_fst).prodMk (hj.comp continuous_snd)))))
  refine h₁.trans (T' := ⟨_, hc⟩) ⟨fun w => ?_, fun w => rfl, fun t w hw h => ?_, fun t w hw => ?_⟩
  · exact (D'.invFun_zero _).trans (congrArg Ψ (D.map_zero _))
  · have h : D'.invFun t (Ψ (D.toFun t (j w))) ∈ B' := h
    have h₂ := (D'.right_inv t _).symm.trans (hD' t _ h)
    have h₃ := hΨB _ (mem_of_eq_of_mem h₂ h)
    exact hw (hB w (mem_of_eq_of_mem ((D.left_inv t _).symm.trans
      ((congrArg (D.invFun t) (hD t _ h₃).symm).trans (D.left_inv t _))) h₃))
  · have h₂ : Ψ (j w) = j' w := (hΨ w).trans (congrArg j' (hT.fixed 1 w (hF hw)))
    refine (congrArg (fun x => D'.invFun t (Ψ x)) (hFD t w hw)).trans ?_
    refine ((congrArg (D'.invFun t) (h₂.trans (hFD' t w hw).symm)).trans (D'.left_inv t _)).trans ?_
    exact h₂.symm

/-- **The framing** is carried by the corrected diffeomorphism. -/
theorem carriesAt_between {Λ : W.W → Set (EuclideanSpace ℝ (Fin (2 + 1)))}
    {Λ' : W'.W → Set (EuclideanSpace ℝ (Fin (2 + 1)))} (hT : KeepsGraph Γ A T)
    (hj : MDifferentiable (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j)
    (hj' : MDifferentiable (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j')
    (hΨ : ∀ w, Ψ (j w) = j' (T (1, w)))
    (h : ∀ w, CarriesAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) (framing Γ) Λ ((D.diffeo 1).symm ∘ j) w)
    (h' : ∀ w, CarriesAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) (framing Γ) Λ' ((D'.diffeo 1).symm ∘ j') w)
    {x : W.W} (hx : D.toFun 1 x ∈ range j) :
    CarriesAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) Λ Λ' (between D Ψ D') x := by
  obtain ⟨w, hw⟩ := hx
  obtain rfl : (D.diffeo 1).symm (j w) = x := (congrArg (D.invFun 1) hw).trans (D.left_inv 1 x)
  have hs : ∀ x, MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) (D.diffeo 1).symm x :=
    (D.diffeo 1).symm.mdifferentiable (by simp)
  have hs' : ∀ x, MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) (D'.diffeo 1).symm x :=
    (D'.diffeo 1).symm.mdifferentiable (by simp)
  refine CarriesAt.of_comp_left (f := (D.diffeo 1).symm ∘ j) (h := between D Ψ D') (p := w)
    ((CarriesAt.comp (f := fun w => T (1, w)) (h := (D'.diffeo 1).symm ∘ j') (h' _)
      (hT.carries 1 w) (hT.mdifferentiable w) ((hs' _).comp _ (hj' _))).congr
        (.of_forall fun v => ?_)) (h w) ((hs _).comp _ (hj _))
          ((between D Ψ D').mdifferentiable (by simp) _)
  exact congrArg (D'.invFun 1) ((congrArg Ψ (D.right_inv 1 _)).trans (hΨ v))

/-- A curve that the diffeomorphism matches keeps its direction, if the isotopies keep that of both
curves. -/
theorem sameRay_between {a : ℝ → W.W} {a' : ℝ → W'.W} (h : Ψ ∘ a =ᶠ[𝓝 0] a')
    (ha : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) a 0)
    (ha' : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) a' 0) (hv : velocity a' ≠ 0)
    (hD₀ : D.toFun 1 (a 0) = a 0) (hD₀' : D'.toFun 1 (a' 0) = a' 0)
    (hD : SameRay ℝ (velocity a) (velocity fun z => D.toFun 1 (a z)))
    (hD' : SameRay ℝ (velocity a') (velocity fun z => D'.toFun 1 (a' z))) :
    SameRay ℝ (velocity fun z => between D Ψ D' (a z)) (velocity a') := by
  have h₁ : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun z => D.toFun 1 (a z)) 0 :=
    MDifferentiableAt.comp (0 : ℝ) (g := D.diffeo 1) ((D.diffeo 1).mdifferentiable (by simp) _) ha
  have h₂ : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun z => D'.toFun 1 (a' z)) 0 :=
    MDifferentiableAt.comp (0 : ℝ) (g := D'.diffeo 1)
      ((D'.diffeo 1).mdifferentiable (by simp) _) ha'
  have h₃ := sameRay_velocity_comp (Ψ.trans (D'.diffeo 1).symm) ha h₁ hD₀.symm hD
  have h₄ := sameRay_velocity_comp (D'.diffeo 1).symm ha' h₂ hD₀'.symm hD'
  have h₅ : (fun z => (D'.diffeo 1).symm (D'.toFun 1 (a' z))) = a' :=
    funext fun z => D'.left_inv 1 (a' z)
  have h₆ : (fun z => Ψ.trans (D'.diffeo 1).symm (a z)) =ᶠ[𝓝 0]
      fun z => (D'.diffeo 1).symm (a' z) := h.fun_comp (D'.diffeo 1).symm
  have h₇ : (velocity fun z => Ψ.trans (D'.diffeo 1).symm (a z)) =
      velocity fun z => (D'.diffeo 1).symm (a' z) :=
    congrArg (fun D : ℝ →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) => D 1) h₆.mfderiv_eq
  rw [h₅] at h₄
  rw [h₇] at h₃
  exact h₃.symm.trans h₄ fun h => (velocity_comp_ne_zero (D'.diffeo 1).symm ha' hv h).elim

end Supplements.GraphHQFT
