/-
Events of the shadows of a family of core systems, read off a generic closed picture.
-/
import Canon.Lemmas.Skein.Fibred.ShadowEvents
import Canon.Lemmas.Skein.Fibred.LocalFamily
import Canon.Lemmas.Skein.Fibred.ClosedPictureRegular
import Canon.Lemmas.Reidemeister.Smooth.Generic
import Canon.Lemmas.Reidemeister.Smooth.EventIsolated

/-!
# Events of the cores, read off a closed picture

Let `p : M → F` be a fibred map and `C u` a family of core systems of `M` with a closed picture
`K` of radius `ρ` in the base chart `e` of a fibre chart (`Skein.Fibred.IsClosedPicture`): closed
plane curves of period `2π` which are the shadows of the cores over the disc of radius `ρ`, with
the parameter multiplied by `2π`, and lie outside this disc otherwise.  Let `r < ρ`, let the
shadows be regular over the complement of the disc of radius `r` and the closed picture in
general position outside this disc.  This file is the dictionary between the closed picture and
the shadows: general position of `K u` is regularity of the shadows of `C u`, and a cusp, a
tangency or a triple point of the family `K` at one time is the same event of the shadows.  With
the theory of generic families of closed plane curves it gives the subdivision of the time
interval into pieces with at most one event each.

## Main results

* `Skein.Fibred.injective_fderiv_tangency_of_eventually`,
  `Skein.Fibred.injective_fderiv_triple_of_eventually`: the nondegeneracy of a tangency and of a
  triple point does not depend on the scale of the parameters.
* `Skein.Fibred.exists_subdivision_of_finset`: a subdivision of an interval with at most one
  point of a finite set strictly inside each piece.
* `Skein.Fibred.IsClosedPicture.deriv_shadow`, `Skein.Fibred.IsClosedPicture.iteratedDeriv_shadow`,
  `Skein.Fibred.IsClosedPicture.deriv_time_deriv_shadow`: the derivatives of the shadows, read in
  the chart, are those of the closed picture up to powers of `2π`.
* `Skein.Fibred.IsClosedPicture.isRegularOver_of_isGenericOn`,
  `Skein.Fibred.IsClosedPicture.isGeneric_of_isRegularOver`: regular shadows and closed pictures
  in general position.
* `Skein.Fibred.IsClosedPicture.isCuspEvent`, `Skein.Fibred.IsClosedPicture.isTangencyEvent`,
  `Skein.Fibred.IsClosedPicture.isTripleEvent`: the three events.
* `Skein.Fibred.IsClosedPicture.exists_events`: the subdivision of `[0, 1]` for a family with a
  generic closed picture.
* `Skein.Fibred.IsClosedPicture.isGenericOn_of_local`: the closed picture of a family which
  moves only over a disc stays in general position outside the disc.
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

namespace Skein.Fibred

open Diagram

/-! ## Two tools: changes of scale and subdivisions -/

section Rescale

/-- **The tangency system after a change of scale of the parameters.**  If near the point
`(c, s₁)` the curves `γ₁ u` are the curves `k₁ u` with the parameter multiplied by `a ≠ 0`, to
first order, and likewise `γ₂ u` and `k₂ u` near `(c, s₂)`, then the system of equations for a
common point with parallel velocities of the families `γ₁`, `γ₂` has injective derivative at
`(c, s₁, s₂)` as soon as that of the families `k₁`, `k₂` has injective derivative at
`(c, a s₁, a s₂)`. -/
theorem injective_fderiv_tangency_of_eventually
    {γ₁ γ₂ k₁ k₂ : ℝ → ℝ → EuclideanSpace ℝ (Fin 2)} {a : ℝ} (ha : a ≠ 0) {c s₁ s₂ : ℝ}
    (hk₁ : ContDiff ℝ ∞ (Function.uncurry k₁)) (hk₂ : ContDiff ℝ ∞ (Function.uncurry k₂))
    (h₁ : ∀ᶠ q in 𝓝 (c, s₁), γ₁ q.1 q.2 = k₁ q.1 (a * q.2) ∧
      deriv (γ₁ q.1) q.2 = a • deriv (k₁ q.1) (a * q.2))
    (h₂ : ∀ᶠ q in 𝓝 (c, s₂), γ₂ q.1 q.2 = k₂ q.1 (a * q.2) ∧
      deriv (γ₂ q.1) q.2 = a • deriv (k₂ q.1) (a * q.2))
    (hinj : Function.Injective (fderiv ℝ (fun x : ℝ × ℝ × ℝ =>
      (k₁ x.1 x.2.1 - k₂ x.1 x.2.2, planeDet (deriv (k₁ x.1) x.2.1) (deriv (k₂ x.1) x.2.2)))
      (c, a * s₁, a * s₂))) :
    Function.Injective (fderiv ℝ (fun x : ℝ × ℝ × ℝ =>
      (γ₁ x.1 x.2.1 - γ₂ x.1 x.2.2, planeDet (deriv (γ₁ x.1) x.2.1) (deriv (γ₂ x.1) x.2.2)))
      (c, s₁, s₂)) := by
  set Fk : ℝ × ℝ × ℝ → EuclideanSpace ℝ (Fin 2) × ℝ := fun x =>
    (k₁ x.1 x.2.1 - k₂ x.1 x.2.2, planeDet (deriv (k₁ x.1) x.2.1) (deriv (k₂ x.1) x.2.2))
    with hFk
  let A : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ := (ContinuousLinearMap.id ℝ ℝ).prodMap
    ((a • ContinuousLinearMap.id ℝ ℝ).prodMap (a • ContinuousLinearMap.id ℝ ℝ))
  let D : EuclideanSpace ℝ (Fin 2) × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) × ℝ :=
    (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))).prodMap
      ((a * a) • ContinuousLinearMap.id ℝ ℝ)
  have hA : ∀ x : ℝ × ℝ × ℝ, A x = (x.1, a * x.2.1, a * x.2.2) := fun x => rfl
  have hD : ∀ y : EuclideanSpace ℝ (Fin 2) × ℝ, D y = (y.1, a * a * y.2) := fun y => rfl
  have hAinj : Function.Injective A := by
    intro x y hxy
    rw [hA, hA] at hxy
    have h1 := (Prod.mk.inj hxy).1
    have h2 := (Prod.mk.inj (Prod.mk.inj hxy).2).1
    have h3 := (Prod.mk.inj (Prod.mk.inj hxy).2).2
    exact Prod.ext h1 (Prod.ext (mul_left_cancel₀ ha h2) (mul_left_cancel₀ ha h3))
  have hDinj : Function.Injective D := by
    intro x y hxy
    rw [hD, hD] at hxy
    exact Prod.ext (Prod.mk.inj hxy).1 (mul_left_cancel₀ (mul_ne_zero ha ha) (Prod.mk.inj hxy).2)
  have hdiff : DifferentiableAt ℝ Fk (A (c, s₁, s₂)) :=
    (((Reidemeister.Smooth.contDiff_sub_families hk₁ hk₂).prodMk
      (Reidemeister.Smooth.contDiff_planeDet_deriv hk₁ hk₂)).differentiable (by simp)) _
  have e₁ : Tendsto (fun x : ℝ × ℝ × ℝ => (x.1, x.2.1)) (𝓝 (c, s₁, s₂)) (𝓝 (c, s₁)) :=
    (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).tendsto _
  have e₂ : Tendsto (fun x : ℝ × ℝ × ℝ => (x.1, x.2.2)) (𝓝 (c, s₁, s₂)) (𝓝 (c, s₂)) :=
    (continuous_fst.prodMk (continuous_snd.comp continuous_snd)).tendsto _
  have hev : (fun x : ℝ × ℝ × ℝ => (γ₁ x.1 x.2.1 - γ₂ x.1 x.2.2,
      planeDet (deriv (γ₁ x.1) x.2.1) (deriv (γ₂ x.1) x.2.2))) =ᶠ[𝓝 (c, s₁, s₂)]
      fun z => D (Fk (A z)) := by
    filter_upwards [e₁.eventually h₁, e₂.eventually h₂] with x hx₁ hx₂
    rw [hD, hFk, hA]
    simp only
    rw [hx₁.1, hx₁.2, hx₂.1, hx₂.2, Reidemeister.planeDet_smul_left,
      Reidemeister.planeDet_smul_right, mul_assoc]
  rw [hev.fderiv_eq]
  exact Reidemeister.Smooth.injective_fderiv_of_forall_eq D A hDinj hAinj (c, s₁, s₂) hdiff
    (fun z => rfl) hinj

/-- **The triple point system after a change of scale of the parameters.**  If near the points
`(c, s₁)`, `(c, s₂)`, `(c, s₃)` the curves `γ₁ u`, `γ₂ u`, `γ₃ u` are the curves `k₁ u`, `k₂ u`,
`k₃ u` with the parameter multiplied by `a ≠ 0`, then the system of equations for a common
point of the families `γ` has injective derivative at `(c, s₁, s₂, s₃)` as soon as that of the
families `k` has injective derivative at `(c, a s₁, a s₂, a s₃)`. -/
theorem injective_fderiv_triple_of_eventually
    {γ₁ γ₂ γ₃ k₁ k₂ k₃ : ℝ → ℝ → EuclideanSpace ℝ (Fin 2)} {a : ℝ} (ha : a ≠ 0)
    {c s₁ s₂ s₃ : ℝ} (hk₁ : ContDiff ℝ ∞ (Function.uncurry k₁))
    (hk₂ : ContDiff ℝ ∞ (Function.uncurry k₂)) (hk₃ : ContDiff ℝ ∞ (Function.uncurry k₃))
    (h₁ : ∀ᶠ q in 𝓝 (c, s₁), γ₁ q.1 q.2 = k₁ q.1 (a * q.2))
    (h₂ : ∀ᶠ q in 𝓝 (c, s₂), γ₂ q.1 q.2 = k₂ q.1 (a * q.2))
    (h₃ : ∀ᶠ q in 𝓝 (c, s₃), γ₃ q.1 q.2 = k₃ q.1 (a * q.2))
    (hinj : Function.Injective (fderiv ℝ (fun x : ℝ × ℝ × ℝ × ℝ =>
      (k₁ x.1 x.2.1 - k₂ x.1 x.2.2.1, k₂ x.1 x.2.2.1 - k₃ x.1 x.2.2.2))
      (c, a * s₁, a * s₂, a * s₃))) :
    Function.Injective (fderiv ℝ (fun x : ℝ × ℝ × ℝ × ℝ =>
      (γ₁ x.1 x.2.1 - γ₂ x.1 x.2.2.1, γ₂ x.1 x.2.2.1 - γ₃ x.1 x.2.2.2)) (c, s₁, s₂, s₃)) := by
  set Fk : ℝ × ℝ × ℝ × ℝ → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) := fun x =>
    (k₁ x.1 x.2.1 - k₂ x.1 x.2.2.1, k₂ x.1 x.2.2.1 - k₃ x.1 x.2.2.2) with hFk
  let A : ℝ × ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ × ℝ := (ContinuousLinearMap.id ℝ ℝ).prodMap
    ((a • ContinuousLinearMap.id ℝ ℝ).prodMap
      ((a • ContinuousLinearMap.id ℝ ℝ).prodMap (a • ContinuousLinearMap.id ℝ ℝ)))
  have hA : ∀ x : ℝ × ℝ × ℝ × ℝ, A x = (x.1, a * x.2.1, a * x.2.2.1, a * x.2.2.2) :=
    fun x => rfl
  have hAinj : Function.Injective A := by
    intro x y hxy
    rw [hA, hA] at hxy
    have h1 := (Prod.mk.inj hxy).1
    have h2 := (Prod.mk.inj (Prod.mk.inj hxy).2).1
    have h3 := (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj hxy).2).2).1
    have h4 := (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj hxy).2).2).2
    exact Prod.ext h1 (Prod.ext (mul_left_cancel₀ ha h2)
      (Prod.ext (mul_left_cancel₀ ha h3) (mul_left_cancel₀ ha h4)))
  have c₁ : ContDiff ℝ ∞ fun x : ℝ × ℝ × ℝ × ℝ => k₁ x.1 x.2.1 :=
    hk₁.comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd))
  have c₂ : ContDiff ℝ ∞ fun x : ℝ × ℝ × ℝ × ℝ => k₂ x.1 x.2.2.1 :=
    hk₂.comp (contDiff_fst.prodMk (contDiff_fst.comp (contDiff_snd.comp contDiff_snd)))
  have c₃ : ContDiff ℝ ∞ fun x : ℝ × ℝ × ℝ × ℝ => k₃ x.1 x.2.2.2 :=
    hk₃.comp (contDiff_fst.prodMk (contDiff_snd.comp (contDiff_snd.comp contDiff_snd)))
  have hdiff : DifferentiableAt ℝ Fk (A (c, s₁, s₂, s₃)) :=
    (((c₁.sub c₂).prodMk (c₂.sub c₃)).differentiable (by simp)) _
  have e₁ : Tendsto (fun x : ℝ × ℝ × ℝ × ℝ => (x.1, x.2.1)) (𝓝 (c, s₁, s₂, s₃))
      (𝓝 (c, s₁)) :=
    (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).tendsto _
  have e₂ : Tendsto (fun x : ℝ × ℝ × ℝ × ℝ => (x.1, x.2.2.1)) (𝓝 (c, s₁, s₂, s₃))
      (𝓝 (c, s₂)) :=
    (continuous_fst.prodMk (continuous_fst.comp (continuous_snd.comp continuous_snd))).tendsto _
  have e₃ : Tendsto (fun x : ℝ × ℝ × ℝ × ℝ => (x.1, x.2.2.2)) (𝓝 (c, s₁, s₂, s₃))
      (𝓝 (c, s₃)) :=
    (continuous_fst.prodMk (continuous_snd.comp (continuous_snd.comp continuous_snd))).tendsto _
  have hev : (fun x : ℝ × ℝ × ℝ × ℝ => (γ₁ x.1 x.2.1 - γ₂ x.1 x.2.2.1,
      γ₂ x.1 x.2.2.1 - γ₃ x.1 x.2.2.2)) =ᶠ[𝓝 (c, s₁, s₂, s₃)] fun z => Fk (A z) := by
    filter_upwards [e₁.eventually h₁, e₂.eventually h₂, e₃.eventually h₃] with x hx₁ hx₂ hx₃
    rw [hFk, hA]
    simp only
    rw [hx₁, hx₂, hx₃]
  rw [hev.fderiv_eq]
  exact Reidemeister.Smooth.injective_fderiv_of_forall_eq
    (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))) A
    Function.injective_id hAinj (c, s₁, s₂, s₃) hdiff (fun z => rfl) hinj

end Rescale

section Subdivision

/-- **A subdivision with at most one exceptional point in each piece.**  Let `T` be a finite set
of points strictly inside the interval `[a, b]`, let `Reg` hold at the points of the interval
outside `T` and `Ev` at the points of `T`.  Then there are points `a = τ 0 < τ 1 < ⋯ < τ m = b`
at which `Reg` holds, such that between two consecutive ones either `Reg` holds throughout, or
it holds except at one point strictly in between, at which `Ev` holds. -/
theorem exists_subdivision_of_finset {Reg Ev : ℝ → Prop} (T : Finset ℝ) :
    ∀ {a b : ℝ}, a < b → (∀ c ∈ T, c ∈ Ioo a b) → (∀ u ∈ Icc a b, u ∉ T → Reg u) →
      (∀ c ∈ T, Ev c) →
      ∃ (m : ℕ) (τ : ℕ → ℝ), τ 0 = a ∧ τ m = b ∧ (∀ j < m, τ j < τ (j + 1)) ∧
        (∀ j ≤ m, Reg (τ j)) ∧
        ∀ j < m, (∀ u ∈ Icc (τ j) (τ (j + 1)), Reg u) ∨
          ∃ c ∈ Ioo (τ j) (τ (j + 1)), (∀ u ∈ Icc (τ j) (τ (j + 1)), u ≠ c → Reg u) ∧ Ev c := by
  induction hN : T.card generalizing T with
  | zero =>
    intro a b hab _ hreg _
    have hT : T = ∅ := Finset.card_eq_zero.1 hN
    subst hT
    refine ⟨1, fun j => if j = 0 then a else b, by simp, by simp, fun j hj => ?_, fun j hj => ?_,
      fun j hj => ?_⟩
    · have hj0 : j = 0 := by omega
      subst hj0
      simpa using hab
    · by_cases hj0 : j = 0
      · simpa [hj0] using hreg a (left_mem_Icc.2 hab.le) (Finset.notMem_empty a)
      · simpa [hj0] using hreg b (right_mem_Icc.2 hab.le) (Finset.notMem_empty b)
    · have hj0 : j = 0 := by omega
      subst hj0
      exact Or.inl fun u hu => hreg u (by simpa using hu) (Finset.notMem_empty u)
  | succ N ih =>
    intro a b hab hT hreg hev
    have hne : T.Nonempty := Finset.card_pos.1 (by omega)
    set c := T.min' hne with hc
    have hcT : c ∈ T := T.min'_mem hne
    have hcard : (T.erase c).card = N := by rw [Finset.card_erase_of_mem hcT, hN]; rfl
    set c' := (insert b (T.erase c)).min' (Finset.insert_nonempty b _) with hc'
    have hc'le : ∀ x ∈ T.erase c, c' ≤ x := fun x hx =>
      Finset.min'_le _ x (Finset.mem_insert_of_mem hx)
    have hc'b : c' ≤ b := Finset.min'_le _ b (Finset.mem_insert_self b _)
    have hcc' : c < c' := by
      have hmem := Finset.min'_mem (insert b (T.erase c)) (Finset.insert_nonempty b _)
      rw [← hc'] at hmem
      rcases Finset.mem_insert.1 hmem with h | h
      · rw [h]
        exact (hT c hcT).2
      · exact lt_of_le_of_ne (T.min'_le c' (Finset.mem_of_mem_erase h))
          (Finset.ne_of_mem_erase h).symm
    have hac : a < c := (hT c hcT).1
    set d := (c + c') / 2 with hd
    have hcd : c < d := by rw [hd]; linarith
    have hdc' : d < c' := by rw [hd]; linarith
    obtain ⟨m, τ, hτ0, hτm, hτmono, hτreg, hτev⟩ := ih (T.erase c) hcard
      (a := d) (b := b) (lt_of_lt_of_le hdc' hc'b)
      (fun x hx => ⟨lt_of_lt_of_le hdc' (hc'le x hx), (hT x (Finset.mem_of_mem_erase hx)).2⟩)
      (fun u hu huT => hreg u ⟨by linarith [hu.1], hu.2⟩ fun huT' => by
        by_cases huc : u = c
        · rw [huc] at hu
          exact absurd hu.1 (not_le.2 hcd)
        · exact huT (Finset.mem_erase.2 ⟨huc, huT'⟩))
      (fun x hx => hev x (Finset.mem_of_mem_erase hx))
    refine ⟨m + 1, fun j => Nat.casesOn j a τ, rfl, hτm, fun j hj => ?_, fun j hj => ?_,
      fun j hj => ?_⟩
    · cases j with
      | zero =>
        show a < τ 0
        rw [hτ0]
        linarith
      | succ j => exact hτmono j (by omega)
    · cases j with
      | zero => exact hreg a (left_mem_Icc.2 hab.le) fun haT => lt_irrefl a (hT a haT).1
      | succ j => exact hτreg j (by omega)
    · cases j with
      | zero =>
        refine Or.inr ⟨c, ⟨hac, ?_⟩, fun u hu huc => ?_, hev c hcT⟩
        · show c < τ 0
          rw [hτ0]
          exact hcd
        · have hu' : u ∈ Icc a d := by
            have h2 : τ 0 = d := hτ0
            exact ⟨hu.1, by rw [← h2]; exact hu.2⟩
          refine hreg u ⟨hu'.1, by linarith [hu'.2]⟩ fun huT => ?_
          have h3 := hc'le u (Finset.mem_erase.2 ⟨huc, huT⟩)
          linarith [hu'.2]
      | succ j => exact hτev j (by omega)

end Subdivision

/-! ## The dictionary between a closed picture and the shadows -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {F : Type*} [TopologicalSpace F]

namespace IsClosedPicture

variable {o : Manifold.Orientation I M} {p : M → F}
  {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {ψ : EuclideanSpace ℝ (Fin 3) → M}
  {r ρ : ℝ} {n : ℕ} {C : ℝ → Fin n → ℝ → M} {K : ℝ → Fin n → ℝ → EuclideanSpace ℝ (Fin 2)}

omit [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] in
/-- The curves of a closed picture are smooth. -/
theorem contDiff_curve (hK : IsClosedPicture p e C K ρ) (u : ℝ) (i : Fin n) :
    ContDiff ℝ ∞ (K u i) :=
  Reidemeister.Smooth.contDiff_of_contDiff_uncurry (f := fun u t => K u i t) (hK.contDiff i) u

omit [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] in
/-- The curves of a closed picture depend continuously on the time and the rescaled
parameter. -/
theorem continuous_rescaled (hK : IsClosedPicture p e C K ρ) (i : Fin n) :
    Continuous fun q : ℝ × ℝ => K q.1 i (2 * Real.pi * q.2) :=
  (hK.contDiff i).continuous.comp (continuous_fst.prodMk (continuous_const.mul continuous_snd))

/-- A parameter whose point of the closed picture lies in the disc of radius `ρ` has its shadow
in the domain of the chart, and the point is the shadow read in the chart. -/
theorem mem_source_and_eq (hK : IsClosedPicture p e C K ρ) (hψ : IsFibreChart o p e ψ) {u : ℝ}
    {i : Fin n} {s : ℝ} (h : ‖K u i (2 * Real.pi * s)‖ ≤ ρ) :
    p (C u i s) ∈ e.source ∧ e (p (C u i s)) = K u i (2 * Real.pi * s) := by
  have h1 := hK.mem_of_norm_le h
  exact ⟨(hψ.mem_symm_image_iff.1 h1).1, (hK.eq_of_mem u i s h1).symm⟩

/-- A parameter has its shadow over the disc of radius `r ≤ ρ` exactly if its point of the
closed picture lies in this disc. -/
theorem mem_iff_norm_le (hK : IsClosedPicture p e C K ρ) (hψ : IsFibreChart o p e ψ)
    (hr : r ≤ ρ) (u : ℝ) (i : Fin n) (s : ℝ) :
    p (C u i s) ∈ e.symm '' Metric.closedBall 0 r ↔ ‖K u i (2 * Real.pi * s)‖ ≤ r := by
  constructor
  · intro h
    have h1 : p (C u i s) ∈ e.symm '' Metric.closedBall 0 ρ :=
      image_mono (Metric.closedBall_subset_closedBall hr) h
    rw [hK.eq_of_mem u i s h1]
    exact mem_closedBall_zero_iff.1 (hψ.mem_symm_image_iff.1 h).2
  · intro h
    obtain ⟨h1, h2⟩ := hK.mem_source_and_eq hψ (h.trans hr)
    exact hψ.mem_symm_image_iff.2 ⟨h1, mem_closedBall_zero_iff.2 (h2 ▸ h)⟩

/-- Near a parameter at which a curve of the closed picture is inside the open disc of radius
`ρ`, the curve is the shadow read in the chart. -/
theorem eventually_eq (hK : IsClosedPicture p e C K ρ) (hψ : IsFibreChart o p e ψ) {u : ℝ}
    {i : Fin n} {s : ℝ} (h : ‖K u i (2 * Real.pi * s)‖ < ρ) :
    ∀ᶠ s' in 𝓝 s, e (p (C u i s')) = K u i (2 * Real.pi * s') := by
  have hopen : IsOpen {s' | ‖K u i (2 * Real.pi * s')‖ < ρ} :=
    isOpen_lt ((hK.contDiff_curve u i).continuous.comp
      (continuous_const.mul continuous_id)).norm continuous_const
  filter_upwards [hopen.mem_nhds h] with s' hs'
  exact (hK.mem_source_and_eq hψ (le_of_lt hs')).2

/-- The velocity of the shadow, read in the chart, at a parameter at which the curve of the
closed picture is inside the open disc of radius `ρ`. -/
theorem deriv_shadow (hK : IsClosedPicture p e C K ρ) (hψ : IsFibreChart o p e ψ) {u : ℝ}
    {i : Fin n} {s : ℝ} (h : ‖K u i (2 * Real.pi * s)‖ < ρ) :
    deriv (fun s => e (p (C u i s))) s = (2 * Real.pi) • deriv (K u i) (2 * Real.pi * s) :=
  deriv_shadow_eq_of_eventually_eq (f := fun s => e (p (C u i s)))
    ((hK.eventually_eq hψ h).mono fun _ hs' => hs'.symm)

/-- The higher derivatives of the shadow, read in the chart, at a parameter at which the curve
of the closed picture is inside the open disc of radius `ρ`. -/
theorem iteratedDeriv_shadow (hK : IsClosedPicture p e C K ρ) (hψ : IsFibreChart o p e ψ)
    {u : ℝ} {i : Fin n} {s : ℝ} (h : ‖K u i (2 * Real.pi * s)‖ < ρ) (m : ℕ) :
    iteratedDeriv m (fun s => e (p (C u i s))) s =
      (2 * Real.pi) ^ m • iteratedDeriv m (K u i) (2 * Real.pi * s) := by
  have h1 : (fun s => e (p (C u i s))) =ᶠ[𝓝 s] fun s => K u i (2 * Real.pi * s) :=
    hK.eventually_eq hψ h
  rw [h1.iteratedDeriv_eq m,
    iteratedDeriv_comp_const_smul ((hK.contDiff_curve u i).of_le (by exact_mod_cast le_top))
      (2 * Real.pi)]

/-- Near a time and a parameter at which the curve of the closed picture is inside the open
disc of radius `ρ`, the shadows and their velocities, read in the chart, are those of the closed
picture. -/
theorem eventually_eq_and_deriv (hK : IsClosedPicture p e C K ρ) (hψ : IsFibreChart o p e ψ)
    {u : ℝ} {i : Fin n} {s : ℝ} (h : ‖K u i (2 * Real.pi * s)‖ < ρ) :
    ∀ᶠ q in 𝓝 (u, s), e (p (C q.1 i q.2)) = K q.1 i (2 * Real.pi * q.2) ∧
      deriv (fun s => e (p (C q.1 i s))) q.2 =
        (2 * Real.pi) • deriv (K q.1 i) (2 * Real.pi * q.2) := by
  have hopen : IsOpen {q : ℝ × ℝ | ‖K q.1 i (2 * Real.pi * q.2)‖ < ρ} :=
    isOpen_lt (hK.continuous_rescaled i).norm continuous_const
  filter_upwards [hopen.mem_nhds h] with q hq
  exact ⟨(hK.mem_source_and_eq hψ (le_of_lt hq)).2, hK.deriv_shadow hψ hq⟩

/-- The derivative in the time of the velocity of the shadow, read in the chart, at a time and
a parameter at which the curve of the closed picture is inside the open disc of radius `ρ`. -/
theorem deriv_time_deriv_shadow (hK : IsClosedPicture p e C K ρ) (hψ : IsFibreChart o p e ψ)
    {u : ℝ} {i : Fin n} {s : ℝ} (h : ‖K u i (2 * Real.pi * s)‖ < ρ) :
    deriv (fun v => deriv (fun s => e (p (C v i s))) s) u =
      (2 * Real.pi) • deriv (fun v => deriv (K v i) (2 * Real.pi * s)) u := by
  have h1 : (fun v => deriv (fun s => e (p (C v i s))) s) =ᶠ[𝓝 u]
      fun v => (2 * Real.pi) • deriv (K v i) (2 * Real.pi * s) := by
    have h2 := (hK.eventually_eq_and_deriv hψ h).curry_nhds
    filter_upwards [h2] with v hv
    exact hv.self_of_nhds.2
  rw [h1.deriv_eq, deriv_fun_const_smul_field]

/-- The shadow at the parameter `t / 2π` of a point `t` of the circles at which the curve of the
closed picture is inside the open disc of radius `ρ`. -/
theorem shadow_div (hK : IsClosedPicture p e C K ρ) (hψ : IsFibreChart o p e ψ) {u : ℝ}
    {i : Fin n} {t : ℝ} (h : ‖K u i t‖ < ρ) :
    p (C u i (t / (2 * Real.pi))) ∈ e.source ∧ e (p (C u i (t / (2 * Real.pi)))) = K u i t ∧
      deriv (fun s => e (p (C u i s))) (t / (2 * Real.pi)) = (2 * Real.pi) • deriv (K u i) t := by
  have hs : 2 * Real.pi * (t / (2 * Real.pi)) = t := by field_simp
  have h' : ‖K u i (2 * Real.pi * (t / (2 * Real.pi)))‖ < ρ := by rwa [hs]
  obtain ⟨h1, h2⟩ := hK.mem_source_and_eq hψ h'.le
  have h3 := hK.deriv_shadow hψ h'
  rw [hs] at h2 h3
  exact ⟨h1, h2, h3⟩

/-- **Regularity read off the closed picture.**  Let the shadows at the time `u` be regular over
the complement of the disc of radius `r < ρ`, and let the curves of the closed picture be in
general position at the parameters at which they are in this disc and in a set `X` of the plane.
Then the shadows are regular over every set `Q` of the surface whose points over the disc are
read into `X` by the chart. -/
theorem isRegularOver_of_isGenericOn (hK : IsClosedPicture p e C K ρ)
    (hψ : IsFibreChart o p e ψ) (hp : IsFibred o p) (hr : r < ρ) {u : ℝ}
    (hCu : IsCoreSystem I (C u))
    (hreg : IsRegularOver o p (C u) (e.symm '' Metric.closedBall 0 r)ᶜ)
    {X : Set (EuclideanSpace ℝ (Fin 2))}
    (hgen : Reidemeister.IsGenericOn (2 * Real.pi) (K u)
      fun i => {t | ‖K u i t‖ ≤ r ∧ K u i t ∈ X})
    {Q : Set F} (hQ : ∀ y ∈ Q, y ∈ e.source → ‖e y‖ ≤ r → e y ∈ X) :
    IsRegularOver o p (C u) Q := by
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  have hin : ∀ i s, p (C u i s) ∈ Q → ‖K u i (2 * Real.pi * s)‖ ≤ r →
      p (C u i s) ∈ e.source ∧ e (p (C u i s)) = K u i (2 * Real.pi * s) ∧
        (2 * Real.pi * s) ∈ {t | ‖K u i t‖ ≤ r ∧ K u i t ∈ X} ∧
        deriv (fun s => e (p (C u i s))) s = (2 * Real.pi) • deriv (K u i) (2 * Real.pi * s) := by
    intro i s hQs hle
    obtain ⟨hsrc, heq⟩ := hK.mem_source_and_eq hψ (hle.trans hr.le)
    exact ⟨hsrc, heq, ⟨hle, heq ▸ hQ _ hQs hsrc (heq ▸ hle)⟩,
      hK.deriv_shadow hψ (lt_of_le_of_lt hle hr)⟩
  have hout : ∀ i s, ¬ ‖K u i (2 * Real.pi * s)‖ ≤ r →
      p (C u i s) ∈ (e.symm '' Metric.closedBall 0 r)ᶜ := fun i s hle hmem =>
    hle ((hK.mem_iff_norm_le hψ hr.le u i s).1 hmem)
  have hsame : ∀ i j s s', p (C u i s) = p (C u j s') → ‖K u i (2 * Real.pi * s)‖ ≤ r →
      ‖K u j (2 * Real.pi * s')‖ ≤ r := by
    intro i j s s' heq hle
    have h1 := (hK.mem_iff_norm_le hψ hr.le u i s).2 hle
    rw [heq] at h1
    exact (hK.mem_iff_norm_le hψ hr.le u j s').1 h1
  refine isRegularOver_of_exists_isFibreChart hCu (fun i s hQs => ?_)
    (fun i j s s' hQs heq hne => ?_) (fun i j k s s' s'' hQs h12 h23 => ?_)
  · by_cases hle : ‖K u i (2 * Real.pi * s)‖ ≤ r
    · obtain ⟨hsrc, -, hmem, hd⟩ := hin i s hQs hle
      refine ⟨e, ψ, hψ, hsrc, ?_⟩
      rw [hd]
      exact smul_ne_zero hpi (hgen.deriv_ne_zero i _ hmem)
    · obtain ⟨e', ψ', h', hsrc'⟩ := hp (C u i s) (hCu.2.2.2.2 i s)
      exact ⟨e', ψ', h', hsrc', hreg.1 e' ψ' h' i s (hout i s hle) hsrc'⟩
  · by_cases hle : ‖K u i (2 * Real.pi * s)‖ ≤ r
    · obtain ⟨hsrc, heq1, hmem, hd⟩ := hin i s hQs hle
      obtain ⟨-, heq2, hmem', hd'⟩ := hin j s' (heq ▸ hQs) (hsame i j s s' heq hle)
      refine ⟨e, ψ, hψ, hsrc, ?_⟩
      rw [hd, hd']
      apply Diagram.linearIndependent_of_planeDet_ne_zero
      have h1 := hgen.transversal i j _ hmem _ hmem' (by rw [← heq1, ← heq2, heq])
        (fun hsp => hne (sameParam_two_pi_mul_iff.1 hsp))
      rw [Reidemeister.planeDet_smul_left, Reidemeister.planeDet_smul_right]
      exact mul_ne_zero hpi (mul_ne_zero hpi h1)
    · obtain ⟨e', ψ', h', hsrc'⟩ := hp (C u i s) (hCu.2.2.2.2 i s)
      exact ⟨e', ψ', h', hsrc', hreg.2.1 e' ψ' h' i j s s' (hout i s hle) hsrc' heq hne⟩
  · by_cases hle : ‖K u i (2 * Real.pi * s)‖ ≤ r
    · obtain ⟨-, heq1, hmem, -⟩ := hin i s hQs hle
      obtain ⟨-, heq2, hmem', -⟩ := hin j s' (h12 ▸ hQs) (hsame i j s s' h12 hle)
      obtain ⟨-, heq3, hmem'', -⟩ := hin k s'' (h23 ▸ h12 ▸ hQs)
        (hsame i k s s'' (h12.trans h23) hle)
      rcases hgen.no_triple i j k _ hmem _ hmem' _ hmem'' (by rw [← heq1, ← heq2, h12])
        (by rw [← heq2, ← heq3, h23]) with h | h | h
      · exact Or.inl (sameParam_two_pi_mul_iff.1 h)
      · exact Or.inr (Or.inl (sameParam_two_pi_mul_iff.1 h))
      · exact Or.inr (Or.inr (sameParam_two_pi_mul_iff.1 h))
    · exact hreg.2.2 i j k s s' s'' (hout i s hle) h12 h23

/-- **Regular shadows have a closed picture in general position.**  If the shadows of the
curves `C u i` are regular and the closed picture `K` of radius `ρ` is in general position
outside the closed disc of radius `r < ρ` at the time `u`, then the curves `K u i` are in
general position. -/
theorem isGeneric_of_isRegularOver (hK : IsClosedPicture p e C K ρ) (hψ : IsFibreChart o p e ψ)
    (hr : r < ρ) {u : ℝ}
    (hKout : Reidemeister.IsGenericOn (2 * Real.pi) (K u) fun i => {t | r < ‖K u i t‖})
    (hreg : IsRegularOver o p (C u) univ) : Reidemeister.IsGeneric (2 * Real.pi) (K u) := by
  have hs : ∀ t : ℝ, 2 * Real.pi * (t / (2 * Real.pi)) = t := fun t => by field_simp
  have hne : ∀ {i j : Fin n} {s t : ℝ}, ¬ Reidemeister.SameParam (2 * Real.pi) i j s t →
      ¬ (i = j ∧ ∃ k : ℤ, t / (2 * Real.pi) = s / (2 * Real.pi) + k) := by
    intro i j s t h hcon
    have h1 := sameParam_two_pi_mul_iff.2 hcon
    rw [hs, hs] at h1
    exact h h1
  refine ⟨Real.two_pi_pos, fun i => (hK.contDiff_curve u i).of_le (by exact_mod_cast le_top),
    hK.periodic u, fun i t => ?_, fun i j s t hcr => ?_, fun i j k s t v h12 h23 => ?_⟩
  · by_cases hle : ‖K u i t‖ ≤ r
    · obtain ⟨hsrc, -, hd⟩ := hK.shadow_div hψ (lt_of_le_of_lt hle hr)
      have h1 := hreg.1 e ψ hψ i _ (mem_univ _) hsrc
      rw [hd] at h1
      exact fun h0 => h1 (by rw [h0, smul_zero])
    · exact hKout.deriv_ne_zero i t (not_le.1 hle)
  · by_cases hle : ‖K u i s‖ ≤ r
    · have hle' : ‖K u j t‖ ≤ r := hcr.1 ▸ hle
      obtain ⟨hsrc, heq, hd⟩ := hK.shadow_div hψ (lt_of_le_of_lt hle hr)
      obtain ⟨hsrc', heq', hd'⟩ := hK.shadow_div hψ (lt_of_le_of_lt hle' hr)
      have hpp : p (C u i (s / (2 * Real.pi))) = p (C u j (t / (2 * Real.pi))) :=
        e.injOn hsrc hsrc' (by rw [heq, heq', hcr.1])
      have h1 := planeDet_ne_zero_of_linearIndependent
        (hreg.2.1 e ψ hψ i j _ _ (mem_univ _) hsrc hpp (hne hcr.2))
      rw [hd, hd', Reidemeister.planeDet_smul_left, Reidemeister.planeDet_smul_right] at h1
      exact fun h0 => h1 (by rw [h0, mul_zero, mul_zero])
    · have hlt := not_le.1 hle
      exact hKout.transversal i j s hlt t (show r < ‖K u j t‖ from hcr.1 ▸ hlt) hcr.1 hcr.2
  · by_cases hle : ‖K u i s‖ ≤ r
    · have hle' : ‖K u j t‖ ≤ r := h12 ▸ hle
      have hle'' : ‖K u k v‖ ≤ r := h23 ▸ hle'
      obtain ⟨hsrc, heq, -⟩ := hK.shadow_div hψ (lt_of_le_of_lt hle hr)
      obtain ⟨hsrc', heq', -⟩ := hK.shadow_div hψ (lt_of_le_of_lt hle' hr)
      obtain ⟨hsrc'', heq'', -⟩ := hK.shadow_div hψ (lt_of_le_of_lt hle'' hr)
      have hpp : p (C u i (s / (2 * Real.pi))) = p (C u j (t / (2 * Real.pi))) :=
        e.injOn hsrc hsrc' (by rw [heq, heq', h12])
      have hpp' : p (C u j (t / (2 * Real.pi))) = p (C u k (v / (2 * Real.pi))) :=
        e.injOn hsrc' hsrc'' (by rw [heq', heq'', h23])
      by_contra hcon
      push Not at hcon
      rcases hreg.2.2 i j k _ _ _ (mem_univ _) hpp hpp' with h | h | h
      · exact hne hcon.1 h
      · exact hne hcon.2.1 h
      · exact hne hcon.2.2 h
    · have hlt := not_le.1 hle
      have hlt' : r < ‖K u j t‖ := h12 ▸ hlt
      exact hKout.no_triple i j k s hlt t hlt' v (show r < ‖K u k v‖ from h23 ▸ hlt') h12 h23

/-- **Immersed shadows read off the closed picture.**  If the shadows at the time `u` are
regular over the complement of the disc of radius `r < ρ` and the curves of the closed picture
have nonzero velocity where they are in this disc, then the shadows have nonzero velocity in
every fibre chart. -/
theorem deriv_ne_zero_of_forall (hK : IsClosedPicture p e C K ρ) (hψ : IsFibreChart o p e ψ)
    (hr : r < ρ) {u : ℝ} (hCu : IsCoreSystem I (C u))
    (hreg : IsRegularOver o p (C u) (e.symm '' Metric.closedBall 0 r)ᶜ)
    (himm : ∀ l t, ‖K u l t‖ ≤ r → deriv (K u l) t ≠ 0)
    {e' : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}
    {ψ' : EuclideanSpace ℝ (Fin 3) → M} (h' : IsFibreChart o p e' ψ') (l : Fin n) (s : ℝ)
    (hsrc' : p (C u l s) ∈ e'.source) : deriv (fun s => e' (p (C u l s))) s ≠ 0 := by
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  by_cases hle : ‖K u l (2 * Real.pi * s)‖ ≤ r
  · obtain ⟨hsrc, -⟩ := hK.mem_source_and_eq hψ (hle.trans hr.le)
    obtain ⟨L, hL⟩ := hψ.exists_linearEquiv_deriv h' hsrc hsrc'
    rw [hL (C u l) s (hCu.1 l).contMDiffAt (hCu.2.2.2.2 l s) rfl,
      hK.deriv_shadow hψ (lt_of_le_of_lt hle hr)]
    intro h0
    exact himm l _ hle ((smul_eq_zero.1 (L.map_eq_zero_iff.1 h0)).resolve_left hpi)
  · exact hreg.1 e' ψ' h' l s (fun hmem => hle ((hK.mem_iff_norm_le hψ hr.le u l s).1 hmem))
      hsrc'

/-- **A cusp of the closed picture is a cusp of the shadows.**  At a time at which the closed
picture, in general position outside the disc of radius `r < ρ`, has a nondegenerate cusp and
is regular otherwise, the shadows have a nondegenerate cusp, at the corresponding parameter,
and are regular otherwise. -/
theorem isCuspEvent (hK : IsClosedPicture p e C K ρ) (hψ : IsFibreChart o p e ψ)
    (hp : IsFibred o p) (hr : r < ρ) {c : ℝ} (hCc : IsCoreSystem I (C c))
    (hreg : IsRegularOver o p (C c) (e.symm '' Metric.closedBall 0 r)ᶜ)
    (hKout : Reidemeister.IsGenericOn (2 * Real.pi) (K c) fun i => {t | r < ‖K c i t‖})
    {i : Fin n} {t₀ : ℝ} (h : Diagram.IsCuspTime K c i t₀) :
    IsCuspEvent o p e C c i (t₀ / (2 * Real.pi)) := by
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  have hs : 2 * Real.pi * (t₀ / (2 * Real.pi)) = t₀ := by field_simp
  have hle : ‖K c i t₀‖ ≤ r := by
    by_contra hcon
    exact hKout.deriv_ne_zero i t₀ (not_le.1 hcon) h.deriv_eq_zero
  have hlt : ‖K c i (2 * Real.pi * (t₀ / (2 * Real.pi)))‖ < ρ := by
    rw [hs]
    exact lt_of_le_of_lt hle hr
  obtain ⟨hsrc, heq, hd⟩ := hK.shadow_div hψ (lt_of_le_of_lt hle hr)
  refine ⟨hsrc, ?_, ?_, ?_, fun j s hpe => ?_, ?_⟩
  · rw [hd, h.deriv_eq_zero, smul_zero]
  · rw [hK.deriv_time_deriv_shadow hψ hlt, hK.iteratedDeriv_shadow hψ hlt 2, hs,
      Reidemeister.planeDet_smul_left, Reidemeister.planeDet_smul_right]
    exact mul_ne_zero hpi (mul_ne_zero (pow_ne_zero 2 hpi) h.planeDet_time)
  · rw [hK.iteratedDeriv_shadow hψ hlt 2, hK.iteratedDeriv_shadow hψ hlt 3, hs,
      Reidemeister.planeDet_smul_left, Reidemeister.planeDet_smul_right]
    exact mul_ne_zero (pow_ne_zero 2 hpi) (mul_ne_zero (pow_ne_zero 3 hpi) h.planeDet_cusp)
  · have hle' : ‖K c j (2 * Real.pi * s)‖ ≤ r := by
      have h1 : p (C c i (t₀ / (2 * Real.pi))) ∈ e.symm '' Metric.closedBall 0 r :=
        (hK.mem_iff_norm_le hψ hr.le c i _).2 (by rw [hs]; exact hle)
      rw [← hpe] at h1
      exact (hK.mem_iff_norm_le hψ hr.le c j s).1 h1
    obtain ⟨-, heq'⟩ := hK.mem_source_and_eq hψ (hle'.trans hr.le)
    have h2 : K c j (2 * Real.pi * s) = K c i t₀ := by rw [← heq', ← heq, hpe]
    have h3 : Reidemeister.SameParam (2 * Real.pi) j i (2 * Real.pi * s)
        (2 * Real.pi * (t₀ / (2 * Real.pi))) := by
      rw [hs]
      by_contra hcon
      refine h.transversal j i _ _ h2 hcon ?_
      rw [h.deriv_eq_zero]
      simp [planeDet]
    obtain ⟨hji, k, hk⟩ := sameParam_two_pi_mul_iff.1 h3
    exact ⟨hji, -k, by rw [hk]; push_cast; ring⟩
  · refine hK.isRegularOver_of_isGenericOn hψ hp hr hCc hreg (X := {K c i t₀}ᶜ)
      ⟨fun l t ht h0 => ?_, fun l m s _ t _ hst hne => h.transversal l m s t hst hne,
        fun l m q s _ t _ v _ h12 h23 => h.no_triple l m q s t v h12 h23⟩ ?_
    · exact ht.2 (Reidemeister.Smooth.SamePt.eq_of_periodic (γ := K c) (hK.periodic c)
        (a := (i, t₀)) (b := (l, t)) (h.sameParam_of_deriv_eq_zero l t h0)).symm
    · intro y hy hysrc _ hey
      exact hy (e.injOn hysrc hsrc (hey.trans heq.symm))

/-- **A tangency of the closed picture is a tangency of the shadows.**  At a time at which the
closed picture, in general position outside the disc of radius `r < ρ`, has a nondegenerate
tangency and is regular otherwise, the shadows have a nondegenerate tangency, at the
corresponding parameters, and are regular otherwise. -/
theorem isTangencyEvent (hK : IsClosedPicture p e C K ρ) (hψ : IsFibreChart o p e ψ)
    (hp : IsFibred o p) (hr : r < ρ) {c : ℝ} (hCc : IsCoreSystem I (C c))
    (hreg : IsRegularOver o p (C c) (e.symm '' Metric.closedBall 0 r)ᶜ)
    (hKout : Reidemeister.IsGenericOn (2 * Real.pi) (K c) fun i => {t | r < ‖K c i t‖})
    {i j : Fin n} {t₁ t₂ : ℝ} (h : Diagram.IsTangencyTime K c i j t₁ t₂) :
    IsTangencyEvent o p e C c i j (t₁ / (2 * Real.pi)) (t₂ / (2 * Real.pi)) := by
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  have hs : ∀ t : ℝ, 2 * Real.pi * (t / (2 * Real.pi)) = t := fun t => by field_simp
  have hle : ‖K c i t₁‖ ≤ r := by
    by_contra hcon
    have hlt := not_le.1 hcon
    exact hKout.transversal i j t₁ hlt t₂ (show r < ‖K c j t₂‖ from h.eq ▸ hlt) h.eq
      h.not_sameParam h.planeDet_eq_zero
  have hle' : ‖K c j t₂‖ ≤ r := h.eq ▸ hle
  have hlt : ‖K c i (2 * Real.pi * (t₁ / (2 * Real.pi)))‖ < ρ := by
    rw [hs]
    exact lt_of_le_of_lt hle hr
  have hlt' : ‖K c j (2 * Real.pi * (t₂ / (2 * Real.pi)))‖ < ρ := by
    rw [hs]
    exact lt_of_le_of_lt hle' hr
  obtain ⟨hsrc, heq, hd⟩ := hK.shadow_div hψ (lt_of_le_of_lt hle hr)
  obtain ⟨hsrc', heq', hd'⟩ := hK.shadow_div hψ (lt_of_le_of_lt hle' hr)
  have hpp : p (C c i (t₁ / (2 * Real.pi))) = p (C c j (t₂ / (2 * Real.pi))) :=
    e.injOn hsrc hsrc' (by rw [heq, heq', h.eq])
  refine ⟨hsrc, fun hcon => ?_, hpp, ?_, ?_, fun k s hpe => ?_,
    fun e' ψ' h' k s hsrc'' => hK.deriv_ne_zero_of_forall hψ hr hCc hreg
      (fun l t _ => h.deriv_ne_zero l t) h' k s hsrc'', ?_⟩
  · have h1 := sameParam_two_pi_mul_iff.2 hcon
    rw [hs, hs] at h1
    exact h.not_sameParam h1
  · rw [hd, hd', Reidemeister.planeDet_smul_left, Reidemeister.planeDet_smul_right,
      h.planeDet_eq_zero, mul_zero, mul_zero]
  · refine injective_fderiv_tangency_of_eventually (γ₁ := fun u s => e (p (C u i s)))
      (γ₂ := fun u s => e (p (C u j s))) (k₁ := fun u t => K u i t) (k₂ := fun u t => K u j t)
      hpi (hK.contDiff i) (hK.contDiff j) (hK.eventually_eq_and_deriv hψ hlt)
      (hK.eventually_eq_and_deriv hψ hlt') ?_
    rw [hs, hs]
    exact h.injective_fderiv
  · have hle'' : ‖K c k (2 * Real.pi * s)‖ ≤ r := by
      have h1 : p (C c i (t₁ / (2 * Real.pi))) ∈ e.symm '' Metric.closedBall 0 r :=
        (hK.mem_iff_norm_le hψ hr.le c i _).2 (by rw [hs]; exact hle)
      rw [← hpe] at h1
      exact (hK.mem_iff_norm_le hψ hr.le c k s).1 h1
    obtain ⟨-, heq''⟩ := hK.mem_source_and_eq hψ (hle''.trans hr.le)
    have h2 : K c k (2 * Real.pi * s) = K c i t₁ := by rw [← heq'', ← heq, hpe]
    rcases h.no_triple k i j _ _ _ h2 h.eq with h3 | h3 | h3
    · have h4 : Reidemeister.SameParam (2 * Real.pi) k i (2 * Real.pi * s)
          (2 * Real.pi * (t₁ / (2 * Real.pi))) := by rw [hs]; exact h3
      obtain ⟨hki, m, hm⟩ := sameParam_two_pi_mul_iff.1 h4
      exact Or.inl ⟨hki, -m, by rw [hm]; push_cast; ring⟩
    · exact absurd h3 h.not_sameParam
    · have h4 : Reidemeister.SameParam (2 * Real.pi) k j (2 * Real.pi * s)
          (2 * Real.pi * (t₂ / (2 * Real.pi))) := by rw [hs]; exact h3
      obtain ⟨hkj, m, hm⟩ := sameParam_two_pi_mul_iff.1 h4
      exact Or.inr ⟨hkj, -m, by rw [hm]; push_cast; ring⟩
  · refine hK.isRegularOver_of_isGenericOn hψ hp hr hCc hreg (X := {K c i t₁}ᶜ)
      ⟨fun l t _ => h.deriv_ne_zero l t, fun l m s hs' t ht hst hne hdet => ?_,
        fun l m q s _ t _ v _ h12 h23 => h.no_triple l m q s t v h12 h23⟩ ?_
    · rcases h.sameParam_of_planeDet_eq_zero l m s t hst hne hdet with ⟨h1, -⟩ | ⟨-, h1⟩
      · exact hs'.2 (Reidemeister.Smooth.SamePt.eq_of_periodic (γ := K c) (hK.periodic c)
          (a := (i, t₁)) (b := (l, s)) h1).symm
      · exact ht.2 (Reidemeister.Smooth.SamePt.eq_of_periodic (γ := K c) (hK.periodic c)
          (a := (i, t₁)) (b := (m, t)) h1).symm
    · intro y hy hysrc _ hey
      exact hy (e.injOn hysrc hsrc (hey.trans heq.symm))

/-- **A triple point of the closed picture is a triple point of the shadows.**  At a time at
which the closed picture, in general position outside the disc of radius `r < ρ`, has a
nondegenerate triple point and is regular otherwise, the shadows have a nondegenerate triple
point, at the corresponding parameters, and are regular otherwise. -/
theorem isTripleEvent (hK : IsClosedPicture p e C K ρ) (hψ : IsFibreChart o p e ψ)
    (hp : IsFibred o p) (hr : r < ρ) {c : ℝ} (hCc : IsCoreSystem I (C c))
    (hreg : IsRegularOver o p (C c) (e.symm '' Metric.closedBall 0 r)ᶜ)
    (hKout : Reidemeister.IsGenericOn (2 * Real.pi) (K c) fun i => {t | r < ‖K c i t‖})
    {i j k : Fin n} {t₁ t₂ t₃ : ℝ} (h : Diagram.IsTripleTime K c i j k t₁ t₂ t₃) :
    IsTripleEvent o p e C c i j k (t₁ / (2 * Real.pi)) (t₂ / (2 * Real.pi))
      (t₃ / (2 * Real.pi)) := by
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  have hs : ∀ t : ℝ, 2 * Real.pi * (t / (2 * Real.pi)) = t := fun t => by field_simp
  have hle : ‖K c i t₁‖ ≤ r := by
    by_contra hcon
    have hlt := not_le.1 hcon
    have hlt' : r < ‖K c j t₂‖ := h.eq₁₂ ▸ hlt
    rcases hKout.no_triple i j k t₁ hlt t₂ hlt' t₃ (show r < ‖K c k t₃‖ from h.eq₂₃ ▸ hlt')
      h.eq₁₂ h.eq₂₃ with h1 | h1 | h1
    · exact h.not_sameParam₁₂ h1
    · exact h.not_sameParam₂₃ h1
    · exact h.not_sameParam₁₃ h1
  have hle' : ‖K c j t₂‖ ≤ r := h.eq₁₂ ▸ hle
  have hle'' : ‖K c k t₃‖ ≤ r := h.eq₂₃ ▸ hle'
  have hlt : ‖K c i (2 * Real.pi * (t₁ / (2 * Real.pi)))‖ < ρ := by
    rw [hs]
    exact lt_of_le_of_lt hle hr
  have hlt' : ‖K c j (2 * Real.pi * (t₂ / (2 * Real.pi)))‖ < ρ := by
    rw [hs]
    exact lt_of_le_of_lt hle' hr
  have hlt'' : ‖K c k (2 * Real.pi * (t₃ / (2 * Real.pi)))‖ < ρ := by
    rw [hs]
    exact lt_of_le_of_lt hle'' hr
  obtain ⟨hsrc, heq, hd⟩ := hK.shadow_div hψ (lt_of_le_of_lt hle hr)
  obtain ⟨hsrc', heq', hd'⟩ := hK.shadow_div hψ (lt_of_le_of_lt hle' hr)
  obtain ⟨hsrc'', heq'', hd''⟩ := hK.shadow_div hψ (lt_of_le_of_lt hle'' hr)
  have hpp : p (C c i (t₁ / (2 * Real.pi))) = p (C c j (t₂ / (2 * Real.pi))) :=
    e.injOn hsrc hsrc' (by rw [heq, heq', h.eq₁₂])
  have hpp' : p (C c j (t₂ / (2 * Real.pi))) = p (C c k (t₃ / (2 * Real.pi))) :=
    e.injOn hsrc' hsrc'' (by rw [heq', heq'', h.eq₂₃])
  have hne : ∀ {l m : Fin n} {s t : ℝ}, ¬ Diagram.SameParam l m s t →
      ¬ (l = m ∧ ∃ q : ℤ, t / (2 * Real.pi) = s / (2 * Real.pi) + q) := by
    intro l m s t h1 hcon
    have h2 := sameParam_two_pi_mul_iff.2 hcon
    rw [hs, hs] at h2
    exact h1 h2
  refine ⟨hsrc, hne h.not_sameParam₁₂, hne h.not_sameParam₁₃, hne h.not_sameParam₂₃, hpp, hpp',
    ?_, ?_, ?_, ?_, fun l s hpe => ?_,
    fun e' ψ' h' l s hsrc₀ => hK.deriv_ne_zero_of_forall hψ hr hCc hreg
      (fun l t _ => h.deriv_ne_zero l t) h' l s hsrc₀, ?_⟩
  · rw [hd, hd', Reidemeister.planeDet_smul_left, Reidemeister.planeDet_smul_right]
    exact mul_ne_zero hpi (mul_ne_zero hpi (h.transversal i j t₁ t₂ h.eq₁₂ h.not_sameParam₁₂))
  · rw [hd, hd'', Reidemeister.planeDet_smul_left, Reidemeister.planeDet_smul_right]
    exact mul_ne_zero hpi (mul_ne_zero hpi
      (h.transversal i k t₁ t₃ (h.eq₁₂.trans h.eq₂₃) h.not_sameParam₁₃))
  · rw [hd', hd'', Reidemeister.planeDet_smul_left, Reidemeister.planeDet_smul_right]
    exact mul_ne_zero hpi (mul_ne_zero hpi (h.transversal j k t₂ t₃ h.eq₂₃ h.not_sameParam₂₃))
  · refine injective_fderiv_triple_of_eventually (γ₁ := fun u s => e (p (C u i s)))
      (γ₂ := fun u s => e (p (C u j s))) (γ₃ := fun u s => e (p (C u k s)))
      (k₁ := fun u t => K u i t) (k₂ := fun u t => K u j t) (k₃ := fun u t => K u k t)
      hpi (hK.contDiff i) (hK.contDiff j) (hK.contDiff k)
      ((hK.eventually_eq_and_deriv hψ hlt).mono fun q hq => hq.1)
      ((hK.eventually_eq_and_deriv hψ hlt').mono fun q hq => hq.1)
      ((hK.eventually_eq_and_deriv hψ hlt'').mono fun q hq => hq.1) ?_
    rw [hs, hs, hs]
    exact h.injective_fderiv
  · have hle₀ : ‖K c l (2 * Real.pi * s)‖ ≤ r := by
      have h1 : p (C c i (t₁ / (2 * Real.pi))) ∈ e.symm '' Metric.closedBall 0 r :=
        (hK.mem_iff_norm_le hψ hr.le c i _).2 (by rw [hs]; exact hle)
      rw [← hpe] at h1
      exact (hK.mem_iff_norm_le hψ hr.le c l s).1 h1
    obtain ⟨-, heq₀⟩ := hK.mem_source_and_eq hψ (hle₀.trans hr.le)
    have h2 : K c l (2 * Real.pi * s) = K c i t₁ := by rw [← heq₀, ← heq, hpe]
    rcases h.sameParam_of_eq l _ h2 with h3 | h3 | h3
    · have h4 : Reidemeister.SameParam (2 * Real.pi) i l (2 * Real.pi * (t₁ / (2 * Real.pi)))
          (2 * Real.pi * s) := by rw [hs]; exact h3
      obtain ⟨hil, m, hm⟩ := sameParam_two_pi_mul_iff.1 h4
      exact Or.inl ⟨hil.symm, m, hm⟩
    · have h4 : Reidemeister.SameParam (2 * Real.pi) j l (2 * Real.pi * (t₂ / (2 * Real.pi)))
          (2 * Real.pi * s) := by rw [hs]; exact h3
      obtain ⟨hjl, m, hm⟩ := sameParam_two_pi_mul_iff.1 h4
      exact Or.inr (Or.inl ⟨hjl.symm, m, hm⟩)
    · have h4 : Reidemeister.SameParam (2 * Real.pi) k l (2 * Real.pi * (t₃ / (2 * Real.pi)))
          (2 * Real.pi * s) := by rw [hs]; exact h3
      obtain ⟨hkl, m, hm⟩ := sameParam_two_pi_mul_iff.1 h4
      exact Or.inr (Or.inr ⟨hkl.symm, m, hm⟩)
  · refine hK.isRegularOver_of_isGenericOn hψ hp hr hCc hreg (X := {K c i t₁}ᶜ)
      ⟨fun l t _ => h.deriv_ne_zero l t,
        fun l m s _ t _ hst hne' => h.transversal l m s t hst hne',
        fun l m q s hs' t _ v _ h12 h23 => ?_⟩ ?_
    · by_contra hcon
      push Not at hcon
      exact hs'.2 (h.eq_of_triple l m q s t v h12 h23 hcon.1 hcon.2.1 hcon.2.2)
    · intro y hy hysrc _ hey
      exact hy (e.injOn hysrc hsrc (hey.trans heq.symm))

/-- **The events of a family of core systems with a generic closed picture.**  Let `C u` be core
systems for all times `u`, with regular shadows over the complement of the closed disc of radius
`r` of the base chart of a fibre chart, and let `K` be a closed picture of radius `ρ > r` of `C`
which is in general position outside the closed disc of radius `r` at all times, has the generic
properties at the times of `(0, 1)`, and is in general position at the times `0` and `1`.  Then
there are times `0 = τ 0 < τ 1 < ⋯ < τ m = 1` at which the shadows of `C` are regular, such that
between two consecutive times either the shadows are regular throughout, or they are regular
except at one time strictly in between, at which they have one nondegenerate cusp, one
nondegenerate tangency or one nondegenerate triple point. -/
theorem exists_events (hK : IsClosedPicture p e C K ρ) (hp : IsFibred o p)
    (hψ : IsFibreChart o p e ψ) (hC : ∀ u, IsCoreSystem I (C u)) (hr : r < ρ)
    (hout : ∀ u, IsRegularOver o p (C u) (e.symm '' Metric.closedBall 0 r)ᶜ)
    (hKout : ∀ u, Reidemeister.IsGenericOn (2 * Real.pi) (K u) fun i => {t | r < ‖K u i t‖})
    (hgen : Reidemeister.Smooth.GenericJets K (Ioo 0 1))
    (h0 : Reidemeister.IsGeneric (2 * Real.pi) (K 0))
    (h1 : Reidemeister.IsGeneric (2 * Real.pi) (K 1)) :
    ∃ (m : ℕ) (τ : ℕ → ℝ), τ 0 = 0 ∧ τ m = 1 ∧ (∀ j < m, τ j < τ (j + 1)) ∧
      (∀ j ≤ m, IsRegularOver o p (C (τ j)) univ) ∧
      ∀ j < m,
        (∀ u ∈ Icc (τ j) (τ (j + 1)), IsRegularOver o p (C u) univ) ∨
        ∃ c ∈ Ioo (τ j) (τ (j + 1)),
          (∀ u ∈ Icc (τ j) (τ (j + 1)), u ≠ c → IsRegularOver o p (C u) univ) ∧
          ((∃ i s₀, IsCuspEvent o p e C c i s₀) ∨
            (∃ i j s₁ s₂, IsTangencyEvent o p e C c i j s₁ s₂) ∨
            ∃ i j k s₁ s₂ s₃, IsTripleEvent o p e C c i j k s₁ s₂ s₃) := by
  have hall : ∀ u ∈ Icc (0 : ℝ) 1, Reidemeister.IsGeneric (2 * Real.pi) (K u) ∨
      ∃ x, Diagram.IsEventTimeAt K u x := by
    intro u hu
    rcases eq_or_lt_of_le hu.1 with h | h
    · exact Or.inl (h ▸ h0)
    · rcases eq_or_lt_of_le hu.2 with h' | h'
      · exact Or.inl (h' ▸ h1)
      · exact hgen.isGeneric_or_isEventTimeAt hK.contDiff hK.periodic ⟨h, h'⟩
  obtain ⟨T, hTfin, hTsub, hTgen, hTev⟩ :=
    Diagram.exists_finite_event_times hK.contDiff hK.periodic h0 h1 hall
  refine exists_subdivision_of_finset (Reg := fun u => IsRegularOver o p (C u) univ)
    (Ev := fun c => (∃ i s₀, IsCuspEvent o p e C c i s₀) ∨
      (∃ i j s₁ s₂, IsTangencyEvent o p e C c i j s₁ s₂) ∨
      ∃ i j k s₁ s₂ s₃, IsTripleEvent o p e C c i j k s₁ s₂ s₃) hTfin.toFinset zero_lt_one
    (fun c hc => hTsub (hTfin.mem_toFinset.1 hc)) (fun u hu huT => ?_) (fun c hc => ?_)
  · have hg := hTgen u hu fun h => huT (hTfin.mem_toFinset.2 h)
    exact hK.isRegularOver_of_isGenericOn hψ hp hr (hC u) (hout u) (X := univ)
      ((hg.isGenericOn _).mono fun i t _ => mem_univ t) fun y _ _ _ => mem_univ _
  · obtain ⟨x, hx⟩ := hTev c (hTfin.mem_toFinset.1 hc)
    rcases hx with ⟨i, t₀, h, -⟩ | ⟨i, j, s, t, h, -⟩ | ⟨i, j, k, s, t, v, h, -⟩
    · exact Or.inl ⟨i, _, hK.isCuspEvent hψ hp hr (hC c) (hout c) (hKout c) h⟩
    · exact Or.inr (Or.inl ⟨i, j, _, _,
        hK.isTangencyEvent hψ hp hr (hC c) (hout c) (hKout c) h⟩)
    · exact Or.inr (Or.inr ⟨i, j, k, _, _, _,
        hK.isTripleEvent hψ hp hr (hC c) (hout c) (hKout c) h⟩)

/-- **A closed picture of a family which moves only over a disc is in general position outside
the disc at all times, if it is so at the time `0`.**  Let `K` be a closed picture of radius `ρ`
of a family `C` of systems of curves, every parameter of which is stationary or has its point
over the closed disc of radius `r < ρ` at all times; let `K` not depend on the time at the
stationary parameters, and let the curves `K 0 i` be in general position at the parameters where
they are outside the closed disc of radius `r`.  Then the same holds for the curves `K u i` at
every time `u`. -/
theorem isGenericOn_of_local (hK : IsClosedPicture p e C K ρ) (hψ : IsFibreChart o p e ψ)
    (hr : r < ρ)
    (hloc : ∀ i s, (∀ u, C u i s = C 0 i s) ∨ ∀ u, p (C u i s) ∈ e.symm '' Metric.closedBall 0 r)
    (hstat : ∀ i s, (∀ u, C u i s = C 0 i s) → ∀ u, K u i (2 * Real.pi * s) =
      K 0 i (2 * Real.pi * s))
    (hgen : Reidemeister.IsGenericOn (2 * Real.pi) (K 0) fun i => {t | r < ‖K 0 i t‖}) (u : ℝ) :
    Reidemeister.IsGenericOn (2 * Real.pi) (K u) fun i => {t | r < ‖K u i t‖} := by
  have hstation : ∀ i s, r < ‖K u i (2 * Real.pi * s)‖ → ∀ v, C v i s = C 0 i s := by
    intro i s h
    rcases hloc i s with h1 | h1
    · exact h1
    · exact absurd ((hK.mem_iff_norm_le hψ hr.le u i s).1 (h1 u)) (not_le.2 h)
  have key : ∀ i t, r < ‖K u i t‖ →
      K u i t = K 0 i t ∧ deriv (K u i) t = deriv (K 0 i) t ∧ r < ‖K 0 i t‖ := by
    intro i t ht
    have hopen : IsOpen {t' | r < ‖K u i t'‖} :=
      isOpen_lt continuous_const (hK.contDiff_curve u i).continuous.norm
    have h1 : K u i =ᶠ[𝓝 t] K 0 i := by
      filter_upwards [hopen.mem_nhds ht] with t' ht'
      have h2 : 2 * Real.pi * (t' / (2 * Real.pi)) = t' := by field_simp
      have h3 := hstat i (t' / (2 * Real.pi)) (hstation i _ (by rw [h2]; exact ht')) u
      rwa [h2] at h3
    have h2 : K u i t = K 0 i t := h1.self_of_nhds
    exact ⟨h2, h1.deriv_eq, h2 ▸ ht⟩
  refine ⟨fun i t ht => ?_, fun i j s hs t ht hst hne => ?_, fun i j k s hs t ht v hv h1 h2 => ?_⟩
  · rw [(key i t ht).2.1]
    exact hgen.deriv_ne_zero i t (key i t ht).2.2
  · rw [(key i s hs).2.1, (key j t ht).2.1]
    exact hgen.transversal i j s (key i s hs).2.2 t (key j t ht).2.2
      ((key i s hs).1.symm.trans (hst.trans (key j t ht).1)) hne
  · exact hgen.no_triple i j k s (key i s hs).2.2 t (key j t ht).2.2 v
      (key k v hv).2.2 ((key i s hs).1.symm.trans (h1.trans (key j t ht).1))
      ((key j t ht).1.symm.trans (h2.trans (key k v hv).1))

end IsClosedPicture

end Skein.Fibred
