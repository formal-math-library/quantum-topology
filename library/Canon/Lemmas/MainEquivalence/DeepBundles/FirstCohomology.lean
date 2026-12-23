import Canon.Lemmas.MainEquivalence.DeepBundles.CokernelFrame

/-!
# The first cohomology of a bundle without global sections

Let a torsor on a curve with two charts and a representation give a family of vector bundles without
global sections at a point of the parameters. Then the first cohomology of the bundles is free near
the point, and its frames are carried to frames by every change of the parameters.

## Main definitions

* `MainEquivalence.IsCohomologyFrame`: a family of sections over the overlap is a basis of the first
  cohomology of a bundle without global sections.

## Main results

* `MainEquivalence.IsCohomologyFrame.mapRows`: frames after a change of the parameters.
* `MainEquivalence.exists_isCohomologyFrame`: frames near a point.
-/

noncomputable section

open TensorProduct
open HopfAlgebra (AffineTorsor)
open ClassicalLanglands.BunG (TwoChartTorsor)
open ClassicalLanglands.Picard (TwoChartCurve)

universe u

namespace MainEquivalence

attribute [local instance] AffineTorsor.rowsModule

variable {k H R R' : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing R] [Algebra k R]
  [CommRing R'] [Algebra k R'] {C : TwoChartCurve k} {T : TwoChartTorsor H C R}
  {T' : TwoChartTorsor H C R'} {n : ℕ} {c : Fin n → Fin n → H} {a : ℕ}

/-- A family of sections over the overlap is a frame of the first cohomology of a bundle without
global sections: every section over the overlap is uniquely a difference of sections over the charts
plus a combination of the family. -/
def IsCohomologyFrame (T : TwoChartTorsor H C R) (c : Fin n → Fin n → H) (b : Fin a → T.P.rows c) :
    Prop :=
  Function.Bijective ((T.cechBase c 0).coprod (Fintype.linearCombination R b))

/-- The map of sections over the overlap is semilinear over the parameters. -/
theorem mapRows_baseSMul {f : R →ₐ[k] R'} (h : TwoChartTorsor.Hom f T T') (r : R) (v : T.P.rows c) :
    h.homOverlap.mapRows (r • v) = f r • h.homOverlap.mapRows v := by
  refine (h.homOverlap.mapRows_smul _ _).trans (congrArg (· • h.homOverlap.mapRows v) ?_)
  change Algebra.TensorProduct.map f (AlgHom.id k C.A) (r ⊗ₜ[k] 1) = f r ⊗ₜ[k] 1
  rw [Algebra.TensorProduct.map_tmul, map_one]

/-- The Čech map of an associated bundle without a twist. -/
theorem cechBase_zero_apply (x : T.P₀.rows c × T.P₁.rows c) :
    T.cechBase c 0 x = T.ι₀.mapRows x.1 - T.ι₁.mapRows x.2 := by
  simp [TwoChartTorsor.cechBase_apply, TwoChartTorsor.cech]

/-- Frames of the first cohomology in terms of sections. -/
theorem isCohomologyFrame_iff {b : Fin a → T.P.rows c} : IsCohomologyFrame T c b ↔
    Function.Bijective fun p : (T.P₀.rows c × T.P₁.rows c) × (Fin a → R) ↦
      T.ι₀.mapRows p.1.1 - T.ι₁.mapRows p.1.2 + ∑ j, p.2 j • b j := by
  refine (congrArg Function.Bijective (funext fun p ↦ ?_)).to_iff
  rw [LinearMap.coprod_apply, cechBase_zero_apply, Fintype.linearCombination_apply]

/-- Frames of the first cohomology of a base change. -/
theorem isCohomologyFrame_mapRows_iff [Algebra R R'] [IsScalarTower k R R']
    (h : TwoChartTorsor.Hom (IsScalarTower.toAlgHom k R R') T T')
    (hc : FDComod.IsComatrix (k := k) c) {b : Fin a → T.P.rows c} :
    IsCohomologyFrame T' c (fun i ↦ h.homOverlap.mapRows (b i)) ↔ Function.Bijective
      (((T.cechBase c 0).coprod (Fintype.linearCombination R b)).baseChange R') := by
  obtain ⟨e₀, he₀⟩ := h.hom₀.exists_rowsEquiv hc
  obtain ⟨e₁, he₁⟩ := h.hom₁.exists_rowsEquiv hc
  obtain ⟨e', he'⟩ := h.homOverlap.exists_rowsEquiv hc
  let e := TensorProduct.prodRight R R' R' _ _ ≪≫ₗ e₀.prodCongr e₁
  have he (z) : T'.cechBase c 0 (e z) = e' ((T.cechBase c 0).baseChange R' z) := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul s x =>
      rw [show e (s ⊗ₜ x) = T'.baseSMul c s (h.mapPair x) by
        simp [e, he₀, he₁, TwoChartTorsor.baseSMul, TwoChartTorsor.Hom.mapPair],
        LinearMap.baseChange_tmul, he', T.cechBase_apply, ← h.cech_mapPair,
        TwoChartTorsor.cechBase_apply, TwoChartTorsor.cech_baseSMul]
  rw [LinearMap.bijective_baseChange_coprod_iff e e' he]
  exact (congrArg (IsCohomologyFrame T' c)
    (funext fun i ↦ (he' 1 _).trans (one_smul _ _))).to_iff.symm

/-- A change of the parameters carries frames of the first cohomology to frames. -/
theorem IsCohomologyFrame.mapRows {b : Fin a → T.P.rows c} (hb : IsCohomologyFrame T c b)
    (hc : FDComod.IsComatrix (k := k) c) {f : R →ₐ[k] R'} (h : TwoChartTorsor.Hom f T T') :
    IsCohomologyFrame T' c fun i ↦ h.homOverlap.mapRows (b i) := by
  let : Algebra R R' := f.toRingHom.toAlgebra
  have : IsScalarTower k R R' := IsScalarTower.of_algHom f
  exact (isCohomologyFrame_mapRows_iff (h : TwoChartTorsor.Hom (IsScalarTower.toAlgHom k R R') T T')
    hc).2 ((LinearEquiv.ofBijective _ hb).baseChange R R' _ _).bijective

/-- **The first cohomology of a bundle is a bundle near every point without global sections.** -/
theorem exists_isCohomologyFrame (hc : FDComod.IsComatrix (k := k) c) {κ : Type u} [Field κ]
    [Algebra k κ] {f₀ : R →ₐ[k] κ} {T₀ : TwoChartTorsor H C κ} (h₀ : TwoChartTorsor.Hom f₀ T T₀)
    (hT₀ : T₀.sections c 0 = ⊥) :
    ∃ g, f₀ g ≠ 0 ∧ ∃ (a : ℕ) (b : Fin a → T.P.rows c),
      ∀ {R' : Type u} [CommRing R'] [Algebra k R'] {f : R →ₐ[k] R'} {T' : TwoChartTorsor H C R'}
        (h : TwoChartTorsor.Hom f T T'), IsUnit (f g) →
          IsCohomologyFrame T' c fun i ↦ h.homOverlap.mapRows (b i) := by
  have := T.projective_overlap hc
  obtain ⟨a, ψ, hψ⟩ := T.exists_surjective_coprod hc 0
  obtain ⟨i, hi, hfin, hproj, h₁⟩ := T.chart₀ hc
  obtain ⟨i', hi', hfin', hproj', h₂⟩ := T.chartTwist hc 0
  have : Module.Finite R (LinearMap.ker ((T.cechBase c 0).coprod ψ)) :=
    (ClassicalLanglands.DetCohomology.Lattice.finite_projective_ker h₁ h₂ ψ hψ).1
  let : Algebra R κ := f₀.toRingHom.toAlgebra
  have : IsScalarTower k R κ := IsScalarTower.of_algHom f₀
  obtain ⟨g, hg, m, b, hb, hb'⟩ := LinearMap.exists_cokernelFrame (κ := κ) hψ (by
    obtain ⟨e, e', -, he⟩ := TwoChartTorsor.Hom.exists_cechEquiv (m := 0)
      (h₀ : TwoChartTorsor.Hom (IsScalarTower.toAlgHom k R κ) T T₀) hc
    refine fun z w hzw ↦ e.injective (LinearMap.ker_eq_bot.1 hT₀ ?_)
    rw [← TwoChartTorsor.cechBase_apply, ← TwoChartTorsor.cechBase_apply, he, he, hzw])
  refine ⟨g, hg, m, b, fun {R'} _ _ f T' h hu ↦ ?_⟩
  let : Algebra R R' := f.toRingHom.toAlgebra
  have : IsScalarTower k R R' := IsScalarTower.of_algHom f
  exact (isCohomologyFrame_mapRows_iff (h : TwoChartTorsor.Hom (IsScalarTower.toAlgHom k R R') T T')
    hc).2 (LinearMap.bijective_baseChange_of_isUnit hb hb' hu)

end MainEquivalence
