import Canon.Lemmas.MainEquivalence.Covectors.FormCovectors
import Canon.Lemmas.MainEquivalence.Covectors.GluedFrames
import Canon.Lemmas.MainEquivalence.Regular.AdjointValue

/-!
# Linear forms in frames

A point of a torsor is a frame, in which vertical derivations are tangent vectors of the group. For
a family of torsors on two charts with a frame over the overlap with transition `g`, the linear
forms on the vertical derivations that kill those which extend to a chart are linear forms on the
tangent vectors of the group.

## Main definitions

* `HopfAlgebra.AffineTorsor.verticalValue`: the value of a vertical derivation in a frame.
* `ClassicalLanglands.BunG.TwoChartTorsor.IsTransitionForm`: linear forms on tangent vectors.
* `ClassicalLanglands.BunG.TwoChartTorsor.IsTransitionForm.adjointForm`: on vertical derivations.
* `ClassicalLanglands.BunG.TwoChartTorsor.AdjointForm.IsMap`: forms over other constants.

## Main results

* `HopfAlgebra.AffineTorsor.verticalValue_act`: change of frames.
* `HopfAlgebra.AffineTorsor.bijective_verticalValue`: frames over the base.
* `ClassicalLanglands.BunG.TwoChartTorsor.AdjointForm.isTransitionForm`: all forms arise.
-/

noncomputable section

open HopfAlgebra TensorProduct RightComodule WithConv
open ClassicalLanglands.Picard (TwoChartCurve)

universe u

namespace HopfAlgebra.AffineTorsor

variable {k H B B' L L' : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing B]
  [Algebra k B] [CommRing B'] [Algebra k B'] [CommRing L] [Algebra k L] [CommRing L'] [Algebra k L']
  {P : AffineTorsor k H B} {P' : AffineTorsor k H B'} {ψ : B →ₐ[k] B'}

section Value

variable [Algebra.FiniteType k H]

/-- The value of a vertical derivation in a frame, a point of the torsor. -/
def verticalValue (s : P →ₐ[k] L) : P.vertical →+ tangentSpace k H L :=
  (adjointValue (Module.finBasis k (adjointComodule k H)) s).comp
    (rowsEquivVertical (Module.finBasis k (adjointComodule k H)) P).symm.toAddMonoidHom

/-- Values in larger algebras. -/
theorem verticalValue_comp (φ : L →ₐ[k] L') (s : P →ₐ[k] L) (κ : P.vertical) :
    verticalValue (φ.comp s) κ = tangentBaseChange φ (verticalValue s κ) :=
  rfl

/-- The value is linear over the base. -/
theorem verticalValue_smul (s : P →ₐ[k] L) (b : B) (κ : P.vertical) :
    verticalValue s (b • κ) = s (algebraMap B P b) • verticalValue s κ := by
  refine Eq.trans ?_ (adjointValue_smul _ s b _)
  exact congrArg (adjointValue _ s) (map_smul (rowsEquivVertical _ P).symm b κ)

/-- **Change of frames.** -/
theorem verticalValue_act (s : P →ₐ[k] L) (g : Points k H L) (κ : P.vertical) :
    tangentAdjoint g (verticalValue (P.act s g) κ) = verticalValue s κ :=
  adjointValue_act _ s g _

/-- Values on a base change. -/
theorem verticalValue_hom (g : Hom ψ P P') (s : P' →ₐ[k] L) {κ : P.vertical} {κ' : P'.vertical}
    (h : ∀ a, κ'.1 (g.toAlgHom a) = g.toAlgHom (κ.1 a)) :
    verticalValue s κ' = verticalValue (s.comp g.toAlgHom) κ := by
  let e := Module.finBasis k (adjointComodule k H)
  obtain ⟨v, rfl⟩ := (rowsEquivVertical e P).surjective κ
  obtain rfl : rowsEquivVertical e P' (g.mapRows v) = κ' := by
    refine Subtype.ext (Derivation.ext fun a ↦ ?_)
    induction a using g.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | mul b a =>
      rw [Derivation.leibniz, Derivation.leibniz, h, g.rowsEquivVertical_mapRows]
      simp
  refine (congrArg (adjointValue e s) ((rowsEquivVertical e P').symm_apply_apply _)).trans ?_
  refine (adjointValue_mapRows e g s v).trans ?_
  exact congrArg (adjointValue e _) ((rowsEquivVertical e P).symm_apply_apply v).symm

/-- **Frames over the base** are coordinates for the vertical derivations. -/
theorem bijective_verticalValue {s : P →ₐ[k] B} (hs : ∀ b, s (algebraMap B P b) = b) :
    Function.Bijective (verticalValue s) :=
  (bijective_adjointValue _ hs).comp (rowsEquivVertical _ P).symm.bijective

end Value

end HopfAlgebra.AffineTorsor

namespace ClassicalLanglands.BunG.TwoChartTorsor

open AffineTorsor

variable {k H R : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {C : TwoChartCurve k}
  [CommRing R] [Algebra k R]

/-- A linear form on the tangent vectors over the overlap that kills those which extend to the first
chart, and those which extend to the second after a change of frames by `g`. -/
structure IsTransitionForm (g : Points k H (R ⊗[k] C.A))
    (θ : tangentSpace k H (R ⊗[k] C.A) →+ R) : Prop where
  map_smul (r : R) (v : tangentSpace k H (R ⊗[k] C.A)) : θ ((r ⊗ₜ[k] (1 : C.A)) • v) = r * θ v
  eq_zero₀ (v : tangentSpace k H (R ⊗[k] C.A₀)) :
    θ (tangentBaseChange ((C.res₀ R).restrictScalars k) v) = 0
  eq_zero₁ (v : tangentSpace k H (R ⊗[k] C.A₁)) :
    θ (tangentAdjoint g (tangentBaseChange ((C.res₁ R).restrictScalars k) v)) = 0

variable [Algebra.FiniteType k H] {T : TwoChartTorsor H C R} {s : T.P →ₐ[k] R ⊗[k] C.A}
  {g : Points k H (R ⊗[k] C.A)} {θ : tangentSpace k H (R ⊗[k] C.A) →+ R}

/-- The linear form on the vertical derivations of a family with a frame. -/
def IsTransitionForm.adjointForm (hθ : IsTransitionForm g θ) (h : T.IsGluedFrame s g) :
    T.AdjointForm where
  toFun := θ.comp (verticalValue s)
  map_smul r κ := by
    refine (congrArg θ ((verticalValue_smul s _ κ).trans ?_)).trans (hθ.map_smul r _)
    rw [h.apply_algebraMap]
  eq_zero₀ {κ κ₀} hκ := by
    obtain ⟨s₀, -, hs₀⟩ := h.exists_extension₀
    refine Eq.trans (congrArg θ ?_) (hθ.eq_zero₀ (verticalValue s₀ κ₀))
    rw [verticalValue_hom T.ι₀ s hκ, hs₀, verticalValue_comp]
  eq_zero₁ {κ κ₁} hκ := by
    obtain ⟨s₁, -, hs₁⟩ := h.exists_extension₁
    refine Eq.trans (congrArg θ ?_) (hθ.eq_zero₁ (verticalValue s₁ κ₁))
    rw [← verticalValue_comp, ← hs₁, ← verticalValue_hom T.ι₁ _ hκ, verticalValue_act]

/-- A linear form over other constants has the images of the values. -/
def AdjointForm.IsMap {R' : Type u} [CommRing R'] [Algebra k R'] {f : R →ₐ[k] R'}
    {T' : TwoChartTorsor H C R'} (l : T.AdjointForm) (φ : Hom f T T') (l' : T'.AdjointForm) :
    Prop :=
  ∀ (κ : T.P.vertical) (κ' : T'.P.vertical), (∀ a, κ'.1 (φ.map a) = φ.map (κ.1 a)) →
    l'.toFun κ' = f (l.toFun κ)

/-- **All linear forms in frames.** -/
theorem AdjointForm.isTransitionForm {l : T.AdjointForm} (h : T.IsGluedFrame s g)
    (hl : ∀ κ, l.toFun κ = θ (verticalValue s κ)) : IsTransitionForm g θ := by
  have hs := bijective_verticalValue h.apply_algebraMap
  refine ⟨fun r v ↦ ?_, fun v ↦ ?_, fun v ↦ ?_⟩
  · obtain ⟨κ, rfl⟩ := hs.2 v
    rw [← hl, ← l.map_smul, hl, verticalValue_smul, h.apply_algebraMap]
  · obtain ⟨s₀, h₀, hs₀⟩ := h.exists_extension₀
    obtain ⟨κ₀, rfl⟩ := (bijective_verticalValue h₀).2 v
    obtain ⟨κ, hκ⟩ := T.ι₀.exists_vertical_extend κ₀
    rw [← verticalValue_comp, ← hs₀, ← verticalValue_hom T.ι₀ s hκ, ← hl, l.eq_zero₀ hκ]
  · obtain ⟨s₁, h₁, hs₁⟩ := h.exists_extension₁
    obtain ⟨κ₁, rfl⟩ := (bijective_verticalValue h₁).2 v
    obtain ⟨κ, hκ⟩ := T.ι₁.exists_vertical_extend κ₁
    rw [← verticalValue_comp, ← hs₁, ← verticalValue_hom T.ι₁ _ hκ, verticalValue_act, ← hl,
      l.eq_zero₁ hκ]

end ClassicalLanglands.BunG.TwoChartTorsor
