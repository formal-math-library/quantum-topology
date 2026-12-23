import Canon.Lemmas.SatakeTheory.VacuumChart.Frames

/-!
# Maps of families of torsors with sections

A map of families of torsors with sections on the two charts of a curve moves the sections by points
of the group. On the overlap these points compare the transitions.

## Main result

* `ClassicalLanglands.BunG.TwoChartTorsor.Frame.exists_points`
-/

noncomputable section

open TensorProduct RightComodule WithConv
open HopfAlgebra (AffineTorsor)
open ClassicalLanglands.Picard (TwoChartCurve)

universe u

/-- The point that a map of torsors moves a section by is compatible with restrictions. -/
theorem HopfAlgebra.AffineTorsor.Hom.act_restriction {k H B B' B₀ B₀' : Type u} [Field k]
    [CommRing H] [HopfAlgebra k H] [CommRing B] [Algebra k B] [CommRing B'] [Algebra k B']
    [CommRing B₀] [Algebra k B₀] [CommRing B₀'] [Algebra k B₀'] {T : AffineTorsor k H B}
    {T' : AffineTorsor k H B'} {T₀ : AffineTorsor k H B₀} {T₀' : AffineTorsor k H B₀'}
    {ψ : B →ₐ[k] B'} {ψ₀ : B₀ →ₐ[k] B₀'} {r : B₀ →ₐ[k] B} {r' : B₀' →ₐ[k] B'} (h : Hom ψ T T')
    {h₀ : Hom ψ₀ T₀ T₀'} (ι : Hom r T₀ T) {ι' : Hom r' T₀' T'}
    (hι : h.toAlgHom.comp ι.toAlgHom = ι'.toAlgHom.comp h₀.toAlgHom)
    (hr : ∀ b, ψ (r b) = r' (ψ₀ b)) {s : T.A →ₐ[B] B} {s₀ : T₀.A →ₐ[B₀] B₀} {s' : T'.A →ₐ[B'] B'}
    {s₀' : T₀'.A →ₐ[B₀'] B₀'} (hs : ∀ a, s (ι.toAlgHom a) = r (s₀ a))
    (hs' : ∀ a, s' (ι'.toAlgHom a) = r' (s₀' a)) {p : WithConv (H →ₐ[k] B₀')}
    (hp : T₀.isAlgebraCoaction.act (ψ₀.comp (s₀.restrictScalars k)) p =
      (s₀'.restrictScalars k).comp h₀.toAlgHom) :
    T.isAlgebraCoaction.act (ψ.comp (s.restrictScalars k)) (toConv (r'.comp p.ofConv)) =
      (s'.restrictScalars k).comp h.toAlgHom := by
  refine ι.algHom_ext (fun a ↦ ?_) fun b ↦ ?_
  · have h1 := T₀.isAlgebraCoaction.act_comp_of_isEquivariant T.isAlgebraCoaction ι.isEquivariant
      (ψ.comp (s.restrictScalars k)) (toConv (r'.comp p.ofConv))
    have h2 : (ψ.comp (s.restrictScalars k)).comp ι.toAlgHom =
        r'.comp (ψ₀.comp (s₀.restrictScalars k)) :=
      AlgHom.ext fun a ↦ (congrArg ψ (hs a)).trans (hr _)
    rw [h2, ← T₀.isAlgebraCoaction.comp_act, hp] at h1
    exact (DFunLike.congr_fun h1 a).trans ((hs' _).symm.trans
      (congrArg s' (DFunLike.congr_fun hι a)).symm)
  · exact (T.isAlgebraCoaction.act_algebraMap T.isTorsor.isInvariantOver _ _ b).trans
      ((congrArg ψ (s.commutes b)).trans ((s'.commutes (ψ b)).symm.trans
        (congrArg s' (h.map_algebraMap b)).symm))

namespace ClassicalLanglands.BunG.TwoChartTorsor.Frame

/-- **Maps of families with sections are pairs of points of the group** on the charts. -/
theorem exists_points {k H R R' : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
    {C : TwoChartCurve k} [CommRing R] [Algebra k R] [CommRing R'] [Algebra k R']
    {T : TwoChartTorsor H C R} {T' : TwoChartTorsor H C R'} {φ : R →ₐ[k] R'}
    {γ : H →ₐ[k] R ⊗[k] C.A} {γ' : H →ₐ[k] R' ⊗[k] C.A} (F : T.Frame γ) (F' : T'.Frame γ')
    (h : TwoChartTorsor.Hom φ T T') :
    ∃ (p₀ : H →ₐ[k] R' ⊗[k] C.A₀) (p₁ : H →ₐ[k] R' ⊗[k] C.A₁),
      (∀ a, F'.sect₀ (h.map₀ a) = T.P₀.isAlgebraCoaction.act
        ((Algebra.TensorProduct.map φ (.id k C.A₀)).comp (F.sect₀.restrictScalars k))
          (toConv p₀) a) ∧
      (∀ a, F'.sect₁ (h.map₁ a) = T.P₁.isAlgebraCoaction.act
        ((Algebra.TensorProduct.map φ (.id k C.A₁)).comp (F.sect₁.restrictScalars k))
          (toConv p₁) a) ∧
      toConv (((C.res₀ R').restrictScalars k).comp p₀) * toConv γ' =
        toConv ((Algebra.TensorProduct.map φ (.id k C.A)).comp γ) *
          toConv (((C.res₁ R').restrictScalars k).comp p₁) := by
  have key {B B' : Type u} [CommRing B] [Algebra k B] [CommRing B'] [Algebra k B'] {ψ : B →ₐ[k] B'}
      {T : AffineTorsor k H B} {T' : AffineTorsor k H B'} (s : T.A →ₐ[B] B) (s' : T'.A →ₐ[B'] B')
      (h : AffineTorsor.Hom ψ T T') : ∃! p : WithConv (H →ₐ[k] B'), T.isAlgebraCoaction.act
        (ψ.comp (s.restrictScalars k)) p = (s'.restrictScalars k).comp h.toAlgHom :=
    T.isTorsor.existsUnique_act_eq _ _ fun b ↦ (congrArg ψ (s.commutes b)).trans
      ((s'.commutes (ψ b)).symm.trans (congrArg s' (h.map_algebraMap b)).symm)
  obtain ⟨p₀, e₀, -⟩ := key F.sect₀ F'.sect₀ h.hom₀
  obtain ⟨p₁, e₁, -⟩ := key F.sect₁ F'.sect₁ h.hom₁
  refine ⟨p₀.ofConv, p₁.ofConv, fun a ↦ (DFunLike.congr_fun e₀ a).symm,
    fun a ↦ (DFunLike.congr_fun e₁ a).symm, (key F.over₀ F'.over₁ h.homOverlap).unique ?_ ?_⟩
  · have h1 := h.homOverlap.act_restriction T.ι₀ (h₀ := h.hom₀) (ι' := T'.ι₀) h.comm₀
      (map_res C.i₀ φ) F.over₀_ι₀ F'.over₀_ι₀ e₀
    have h2 := T.P.isAlgebraCoaction.act_comp_of_isEquivariant T'.P.isAlgebraCoaction
      h.isEquivariant (F'.over₀.restrictScalars k) (toConv γ')
    rw [← T.P.isAlgebraCoaction.act_act]
    exact (congrArg (T.P.isAlgebraCoaction.act · _) h1).trans
      (h2.symm.trans (congrArg (·.comp h.map) F'.act_over₀))
  · have h1 := h.homOverlap.act_restriction T.ι₁ (h₀ := h.hom₁) (ι' := T'.ι₁) h.comm₁
      (map_res C.i₁ φ) F.over₁_ι₁ F'.over₁_ι₁ e₁
    have h2 := T.P.isAlgebraCoaction.comp_act (Algebra.TensorProduct.map φ (.id k C.A))
      (F.over₀.restrictScalars k) (toConv γ)
    rw [F.act_over₀] at h2
    rw [← T.P.isAlgebraCoaction.act_act]
    exact (congrArg (T.P.isAlgebraCoaction.act · _) h2.symm).trans h1

end ClassicalLanglands.BunG.TwoChartTorsor.Frame
