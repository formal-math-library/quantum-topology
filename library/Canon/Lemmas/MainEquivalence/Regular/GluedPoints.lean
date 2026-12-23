import Canon.Lemmas.MainEquivalence.Covectors.GluedFrames
import Canon.Lemmas.FurtherProofs.SemistableCriterion.ExtendedCurve
import Canon.MainEquivalence.RationalPoint

/-!
# Rational points and frames

A point of a torsor on a curve over the field of functions is a frame over the overlap of two charts
that extends to the first chart if it is regular at the places of this chart.

## Main results

* `ClassicalLanglands.BunG.TwoChartTorsor.RationalPoint.exists_isGluedFrame`
* `ClassicalLanglands.BunG.TwoChartTorsor.IsGluedFrame.isRegularAt`
-/

noncomputable section

universe u

open AlgebraicSet CurveField HopfAlgebra TensorProduct
open ClassicalLanglands.Picard (TwoChartCurve)

/-- Maps with values in a subalgebra. -/
theorem AlgHom.exists_comp_eq {k A B P : Type*} [CommSemiring k] [Semiring A] [Algebra k A]
    [Semiring B] [Algebra k B] [Semiring P] [Algebra k P] {j : B →ₐ[k] A}
    (hj : Function.Injective j) (f : P →ₐ[k] A) (h : ∀ a, f a ∈ Set.range j) :
    ∃ s : P →ₐ[k] B, j.comp s = f :=
  ⟨(AlgEquiv.ofInjective j hj).symm.toAlgHom.comp (f.codRestrict j.range h), AlgHom.ext fun _ ↦
    congrArg Subtype.val ((AlgEquiv.ofInjective j hj).apply_symm_apply _)⟩

namespace ClassicalLanglands.BunG.TwoChartTorsor

variable {k H F : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H] [Field F]
  [Algebra k F] {C : TwoChartCurve k} [IsDedekindDomain (k ⊗[k] C.A₀)]
  [IsDedekindDomain (k ⊗[k] C.A₁)] {ψ : k ⊗[k] C.A →ₐ[k] F} {T : TwoChartTorsor H C k}

/-- **A rational point as a frame**: it is regular at the places of the first chart, and after a
translation at those of the second. -/
theorem RationalPoint.exists_isGluedFrame (hψ : TwoChartCurve.IsFunctionField ψ)
    (s : T.RationalPoint ψ) {g : Points k H (k ⊗[k] C.A)}
    (h₀ : ∀ x : Place k F, ψ (C.coord k) ∈ x.ring → s.IsRegularAt x)
    (h₁ : ∀ x : Place k F, (ψ (C.coord k))⁻¹ ∈ x.ring →
      (s.act (pointsMap k H ψ g)).IsRegularAt x) :
    ∃ σ : T.P →ₐ[k] k ⊗[k] C.A, ψ.comp σ = s.eval ∧ T.IsGluedFrame σ g := by
  have hi₀ : Function.Injective (ψ.comp (C.res₀ k)) := hψ.injective.comp (C.res₀_injective k)
  have hi₁ : Function.Injective (ψ.comp (C.res₁ k)) := hψ.injective.comp (C.res₁_injective k)
  obtain ⟨s₀, hs₀⟩ := AlgHom.exists_comp_eq hi₀ (s.eval.comp T.ι₀.toAlgHom) fun a ↦
    (hψ.mem_range_iff₀ _).2 fun x hx ↦ (h₀ x hx).1 hx a
  obtain ⟨s₁, hs₁⟩ := AlgHom.exists_comp_eq hi₁
    ((s.act (pointsMap k H ψ g)).eval.comp T.ι₁.toAlgHom) fun a ↦
      (hψ.mem_range_iff₁ _).2 fun x hx ↦ (h₁ x hx).2 hx a
  have hb₀ (b) : s₀ (algebraMap _ T.P₀ b) = b := hi₀ <| (DFunLike.congr_fun hs₀ _).trans <| by
    rw [AlgHom.comp_apply, T.ι₀.map_algebraMap, s.eval_algebraMap]
    rfl
  have hb₁ (b) : s₁ (algebraMap _ T.P₁ b) = b := hi₁ <| (DFunLike.congr_fun hs₁ _).trans <| by
    rw [AlgHom.comp_apply, T.ι₁.map_algebraMap, RationalPoint.eval_algebraMap]
    rfl
  obtain ⟨σ, ⟨hσ, hσb⟩, -⟩ := T.ι₀.existsUnique_algHom (((C.res₀ k).restrictScalars k).comp s₀)
    (AlgHom.id k _) fun b ↦ by rw [AlgHom.comp_apply, hb₀]; rfl
  have hσs : ψ.comp σ = s.eval := T.ι₀.algHom_ext
    (fun a ↦ (congrArg ψ (DFunLike.congr_fun hσ a)).trans (DFunLike.congr_fun hs₀ a))
    fun b ↦ (congrArg ψ (DFunLike.congr_fun hσb b)).trans (s.eval_algebraMap b).symm
  refine ⟨σ, hσs, DFunLike.congr_fun hσb, ⟨s₀, hb₀, hσ⟩, s₁, hb₁, AlgHom.ext fun a ↦
    hψ.injective ?_⟩
  refine Eq.trans ?_ (DFunLike.congr_fun hs₁ a).symm
  have h := T.P.comp_act ψ σ g
  rw [hσs] at h
  exact DFunLike.congr_fun h _

variable {σ : T.P →ₐ[k] k ⊗[k] C.A} {g : Points k H (k ⊗[k] C.A)} {s : T.RationalPoint ψ}
  {x : Place k F}

/-- A frame is regular at the places of the first chart. -/
theorem IsGluedFrame.isRegularAt (h : T.IsGluedFrame σ g) (hψ : TwoChartCurve.IsFunctionField ψ)
    (hs : ψ.comp σ = s.eval) (hx : ψ (C.coord k) ∈ x.ring) : s.IsRegularAt x := by
  obtain ⟨s₀, -, hs₀⟩ := h.exists_extension₀
  refine ⟨fun _ a ↦ ?_, fun hx' a ↦ hs ▸ (hψ.mem_range_iff _).1 ⟨_, rfl⟩ x hx hx'⟩
  exact (hψ.mem_range_iff₀ _).1 ⟨s₀ a, (congrArg ψ (DFunLike.congr_fun hs₀ a)).symm.trans
    (DFunLike.congr_fun hs _)⟩ x hx

/-- Its translate is regular at the places of the second chart. -/
theorem IsGluedFrame.isRegularAt_act (h : T.IsGluedFrame σ g)
    (hψ : TwoChartCurve.IsFunctionField ψ) (hs : ψ.comp σ = s.eval)
    (hx : (ψ (C.coord k))⁻¹ ∈ x.ring) : (s.act (pointsMap k H ψ g)).IsRegularAt x := by
  obtain ⟨s₁, -, hs₁⟩ := h.exists_extension₁
  have h' : (s.act (pointsMap k H ψ g)).eval = ψ.comp (T.P.act σ g) := by
    rw [T.P.comp_act, hs]
    rfl
  refine ⟨fun hx' a ↦ h' ▸ (hψ.mem_range_iff _).1 ⟨_, rfl⟩ x hx' hx, fun _ a ↦ ?_⟩
  exact (hψ.mem_range_iff₁ _).1 ⟨s₁ a, (congrArg ψ (DFunLike.congr_fun hs₁ a)).symm.trans
    (DFunLike.congr_fun h' _).symm⟩ x hx

end ClassicalLanglands.BunG.TwoChartTorsor
