/-
Families of diffeomorphisms of a vector space supported in an open set.
-/
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Order.IntermediateValue

/-!
# Families of diffeomorphisms with compact support

`Manifold.IsSupportedFamily O Θ` says that `Θ t`, `t ∈ ℝ`, is a smooth family of diffeomorphisms
of the vector space `E` which starts at the identity and moves points inside one compact subset
of the set `O` only.  Such families compose, can be reversed and reparametrised; their stages have
positive Jacobian determinant.

## Main results

* `Manifold.IsSupportedFamily.det_fderiv_pos`: the stages preserve orientation.
-/

open Set Function Filter
open scoped ContDiff Topology

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A smooth family `Θ t`, `t ∈ ℝ`, of diffeomorphisms of `E`, with `Θ 0` the identity, all of
which fix the points outside one compact subset of `O`. -/
def IsSupportedFamily (O : Set E) (Θ : ℝ → E → E) : Prop :=
  ContDiff ℝ ∞ (uncurry Θ) ∧ (∀ x, Θ 0 x = x) ∧
    (∃ Θ' : ℝ → E → E, ContDiff ℝ ∞ (uncurry Θ') ∧
      ∀ t x, Θ' t (Θ t x) = x ∧ Θ t (Θ' t x) = x) ∧
    ∃ C, IsCompact C ∧ C ⊆ O ∧ ∀ t, ∀ x ∉ C, Θ t x = x

namespace IsSupportedFamily

variable {O O' : Set E} {Θ Θ₁ Θ₂ : ℝ → E → E}

/-- The constant family at the identity is supported in every set. -/
theorem refl (O : Set E) : IsSupportedFamily O fun _ x => x :=
  ⟨contDiff_snd, fun _ => rfl, ⟨fun _ x => x, contDiff_snd, fun _ _ => ⟨rfl, rfl⟩⟩, ∅,
    isCompact_empty, empty_subset _, fun _ _ _ => rfl⟩

/-- A family supported in a set is supported in every larger set. -/
theorem mono (h : IsSupportedFamily O Θ) (hO : O ⊆ O') : IsSupportedFamily O' Θ := by
  obtain ⟨h1, h2, h3, C, hC, hCO, hid⟩ := h
  exact ⟨h1, h2, h3, C, hC, hCO.trans hO, hid⟩

/-- Supported families compose stage by stage. -/
theorem comp (h₂ : IsSupportedFamily O Θ₂) (h₁ : IsSupportedFamily O Θ₁) :
    IsSupportedFamily O fun t x => Θ₂ t (Θ₁ t x) := by
  obtain ⟨a₁, b₁, ⟨Θ₁', c₁, d₁⟩, C₁, hC₁, hC₁O, e₁⟩ := h₁
  obtain ⟨a₂, b₂, ⟨Θ₂', c₂, d₂⟩, C₂, hC₂, hC₂O, e₂⟩ := h₂
  refine ⟨a₂.comp (contDiff_fst.prodMk a₁), fun x => by simp only [b₁, b₂],
    ⟨fun t x => Θ₁' t (Θ₂' t x), c₁.comp (contDiff_fst.prodMk c₂), fun t x => ?_⟩,
    C₁ ∪ C₂, hC₁.union hC₂, union_subset hC₁O hC₂O, fun t x hx => ?_⟩
  · simp only [(d₂ t _).1, (d₁ t x).1, (d₁ t _).2, (d₂ t x).2, and_self]
  · simp only [e₁ t x fun h => hx (Or.inl h), e₂ t x fun h => hx (Or.inr h)]

/-- A supported family may be run along a smooth time change which starts at `0`. -/
theorem reparam (h : IsSupportedFamily O Θ) {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (ha0 : a 0 = 0) :
    IsSupportedFamily O fun t x => Θ (a t) x := by
  obtain ⟨h1, h2, ⟨Θ', h3, h4⟩, C, hC, hCO, hid⟩ := h
  exact ⟨h1.comp ((ha.comp contDiff_fst).prodMk contDiff_snd), fun x => by simp only [ha0, h2],
    ⟨fun t x => Θ' (a t) x, h3.comp ((ha.comp contDiff_fst).prodMk contDiff_snd),
      fun t x => h4 (a t) x⟩, C, hC, hCO, fun t => hid (a t)⟩

/-- Every stage is smooth. -/
theorem contDiff (h : IsSupportedFamily O Θ) (t : ℝ) : ContDiff ℝ ∞ (Θ t) :=
  h.1.comp (contDiff_const.prodMk contDiff_id)

/-- Every stage is bijective. -/
theorem bijective (h : IsSupportedFamily O Θ) (t : ℝ) : Bijective (Θ t) := by
  obtain ⟨-, -, ⟨Θ', -, h4⟩, -⟩ := h
  exact bijective_iff_has_inverse.2 ⟨Θ' t, fun x => (h4 t x).1, fun x => (h4 t x).2⟩

/-- A point outside the set is fixed. -/
theorem eq_of_notMem (h : IsSupportedFamily O Θ) (t : ℝ) {x : E} (hx : x ∉ O) : Θ t x = x := by
  obtain ⟨-, -, -, C, -, hCO, hid⟩ := h
  exact hid t x fun hC => hx (hCO hC)

/-- Every stage maps the set into itself. -/
theorem mapsTo (h : IsSupportedFamily O Θ) (t : ℝ) : MapsTo (Θ t) O O := by
  intro x hx
  by_contra hne
  have e : Θ t x = x := (h.bijective t).1 (h.eq_of_notMem t hne)
  exact hne (by rwa [e])

/-- Every stage maps the complement of the set, and so the set, onto itself. -/
theorem mem_iff (h : IsSupportedFamily O Θ) (t : ℝ) (x : E) : Θ t x ∈ O ↔ x ∈ O := by
  refine ⟨fun hx => ?_, fun hx => h.mapsTo t hx⟩
  by_contra hne
  rw [h.eq_of_notMem t hne] at hx
  exact hne hx

/-- The inverse family is supported in the same set. -/
theorem exists_inverse (h : IsSupportedFamily O Θ) :
    ∃ Θ' : ℝ → E → E, IsSupportedFamily O Θ' ∧ ∀ t x, Θ' t (Θ t x) = x ∧ Θ t (Θ' t x) = x := by
  obtain ⟨h1, h2, ⟨Θ', h3, h4⟩, C, hC, hCO, hid⟩ := h
  refine ⟨Θ', ⟨h3, fun x => ?_, ⟨Θ, h1, fun t x => ⟨(h4 t x).2, (h4 t x).1⟩⟩, C, hC, hCO,
    fun t x hx => ?_⟩, h4⟩
  · simpa [h2] using (h4 0 x).1
  · simpa [hid t x hx] using (h4 t x).1

/-- The differential of every stage is bijective. -/
theorem bijective_fderiv (h : IsSupportedFamily O Θ) (t : ℝ) (x : E) :
    Bijective (fderiv ℝ (Θ t) x) := by
  obtain ⟨Θ', hΘ', hinv⟩ := h.exists_inverse
  have d1 := (h.contDiff t).differentiable (by simp)
  have d2 := (hΘ'.contDiff t).differentiable (by simp)
  have e1 : (fderiv ℝ (Θ' t) (Θ t x)).comp (fderiv ℝ (Θ t) x) = ContinuousLinearMap.id ℝ E := by
    rw [← fderiv_comp x (d2 _) (d1 x)]
    have : Θ' t ∘ Θ t = id := funext fun y => (hinv t y).1
    rw [this, fderiv_id]
  have e2 : (fderiv ℝ (Θ t) (Θ' t (Θ t x))).comp (fderiv ℝ (Θ' t) (Θ t x)) =
      ContinuousLinearMap.id ℝ E := by
    rw [← fderiv_comp _ (d1 _) (d2 _)]
    have : Θ t ∘ Θ' t = id := funext fun y => (hinv t y).2
    rw [this, fderiv_id]
  rw [(hinv t x).1] at e2
  exact bijective_iff_has_inverse.2 ⟨fderiv ℝ (Θ' t) (Θ t x), fun v => congrArg (· v) e1,
    fun v => congrArg (· v) e2⟩

/-- Every stage has positive Jacobian determinant: it starts at the identity. -/
theorem det_fderiv_pos (h : IsSupportedFamily O Θ) (t : ℝ) (x : E) :
    0 < (fderiv ℝ (Θ t) x).det := by
  have hne : ∀ s, (fderiv ℝ (Θ s) x).det ≠ 0 := fun s => by
    intro h0
    have hb := h.bijective_fderiv s x
    let A : E ≃ₗ[ℝ] E := LinearEquiv.ofBijective (fderiv ℝ (Θ s) x : E →ₗ[ℝ] E) hb
    exact (LinearEquiv.isUnit_det' A).ne_zero h0
  have hcd : ContDiff ℝ 0 fun s => fderiv ℝ (Θ s) x :=
    ContDiff.fderiv (f := Θ) (g := fun _ : ℝ => x) (n := 0) (m := 1) (h.1.of_le (by simp))
      contDiff_const (by norm_num)
  have hc : Continuous fun s => (fderiv ℝ (Θ s) x).det :=
    ContinuousLinearMap.continuous_det.comp hcd.continuous
  by_contra hle
  have h0 : (fderiv ℝ (Θ 0) x).det = 1 := by
    have : Θ 0 = id := funext h.2.1
    rw [this, fderiv_id]
    simp [ContinuousLinearMap.det]
  rcases le_total 0 t with ht | ht
  · obtain ⟨s, -, hs⟩ := intermediate_value_Icc' ht hc.continuousOn
      ⟨not_lt.1 hle, by rw [h0]; exact zero_le_one⟩
    exact hne s hs
  · obtain ⟨s, -, hs⟩ := intermediate_value_Icc ht hc.continuousOn
      ⟨not_lt.1 hle, by rw [h0]; exact zero_le_one⟩
    exact hne s hs

end IsSupportedFamily

end Manifold
