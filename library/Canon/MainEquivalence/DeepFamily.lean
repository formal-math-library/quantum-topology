import Canon.Lemmas.ClassicalLanglands.BunG.Frames.Sections
import Canon.Lemmas.LanglandsSpectral.LS.ParabolicChart.Along
import Canon.Lemmas.MainEquivalence.Parabolic.NormalMatrix

/-!
# Deep bundles under a Levi subgroup

Let `P` be the attractor of a one-parameter group `l` of a group `G` and `M` its Levi subgroup. A
bundle for `M` on a curve is deep if its degrees along the nilpotent radical of `Lie P` are so small
that this part of its adjoint bundle has no sections and the opposite part no first cohomology. The
bundles for `P` with this bundle for `M` then form an affine space, smooth over the stack of bundles
for `G`. A family of bundles is deep if all its members are. So the base changes of a deep family
are deep, and a family over a field is deep if its one bundle is.

## Main definitions

* `MainEquivalence.IsDeepBundle`: deep bundles on two charts.
* `MainEquivalence.IsDeepFamily`: families of deep bundles.

## Main results

* `MainEquivalence.IsDeepFamily.of_hom`: base changes of deep families.
* `MainEquivalence.isDeepFamily_iff`: families over a field.
-/

noncomputable section

universe u

open ClassicalLanglands.BunG HopfAlgebra LanglandsSpectral PositiveGradedBialgebra
open SatakeTheory.Parabolic TensorProduct
open ClassicalLanglands.Picard (TwoChartCurve)

variable {k H Y R R' : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing R] [Algebra k R]
  [CommRing R'] [Algebra k R'] {C : TwoChartCurve k} {f : R →ₐ[k] R'}

attribute [local instance] AffineTorsor.rowsModule in
/-- If a family of bundles has no sections, it has none over a flat algebra. -/
theorem ClassicalLanglands.BunG.TwoChartTorsor.Hom.injective_cech {T : TwoChartTorsor H C R}
    {T' : TwoChartTorsor H C R'} (h : Hom f T T') (hf : f.toRingHom.Flat) {n : ℕ}
    {c : Fin n → Fin n → H} (hc : FDComod.IsComatrix (k := k) c) {m : ℤ}
    (hT : Function.Injective (T.cech c m)) : Function.Injective (T'.cech c m) := by
  let : Algebra R R' := f.toRingHom.toAlgebra
  have : IsScalarTower k R R' := .of_algHom f
  have : Module.Flat R R' := hf
  obtain ⟨e, e', -, he⟩ := exists_cechEquiv (m := m)
    (h : Hom (IsScalarTower.toAlgHom k R R') T T') hc
  rw [← show ⇑(T.cechBase c m) = T.cech c m from funext T.cechBase_apply] at hT
  rw [← show ⇑(T'.cechBase c m) = T'.cech c m from funext T'.cechBase_apply]
  refine .of_comp_right (g := e) ?_ e.surjective
  rw [show ⇑(T'.cechBase c m) ∘ e = e' ∘ (T.cechBase c m).baseChange R' from funext he]
  exact e'.injective.comp (Module.Flat.lTensor_preserves_injective_linearMap (M := R') _ hT)

namespace MainEquivalence

variable [Algebra.FiniteType k H] [AddCommGroup Y]

/-- A bundle under the fixed points of `l` over a field `R` is *deep* if the bundle of
`Lie G / Lie P` has no first cohomology and that of the nilpotent radical of `Lie P` has no
sections, where `P` is the attractor of `l`. -/
def IsDeepBundle (T : CharacterAction k H Y) (l : Y →+ ℤ)
    (W : TwoChartTorsor (H ⧸ fixedIdeal T l) C R) : Prop :=
  ∀ {n m : ℕ} {b : Module.Basis (Fin n) k (PointDerivation k H)} {y : Fin n → Y}
    (_ : ∀ j, IsHomogeneous T (b j) (y j)) {c : Fin n → Fin n → H}
    (_ : ∀ j, adjointCoact k H (b j) = ∑ i, b i ⊗ₜ c i j) (s : Fin m → Fin n),
    Function.Injective s →
      ((∀ i, i ∈ Set.range s ↔ l (y i) < 0) → Function.Surjective (W.cech (fun i j ↦
        inclusionHom (k := k) (attractorIdeal_le_fixedIdeal T l) (normalComatrix T l c s i j)) 0)) ∧
      ((∀ i, i ∈ Set.range s ↔ 0 < l (y i)) → W.sections (fun i j ↦
        inclusionHom (k := k) (attractorIdeal_le_fixedIdeal T l)
          (normalComatrix T l c s i j)) 0 = ⊥)

/-- A family of bundles under the fixed points of `l` is *deep* if its members are: the bundles at
the points of the base with values in fields. -/
def IsDeepFamily (T : CharacterAction k H Y) (l : Y →+ ℤ)
    (W : TwoChartTorsor (H ⧸ fixedIdeal T l) C R) : Prop :=
  ∀ ⦃K : Type u⦄ [Field K] [Algebra k K] (f : R →ₐ[k] K) (V : TwoChartTorsor _ C K),
    TwoChartTorsor.Hom f W V → IsDeepBundle T l V

variable {T : CharacterAction k H Y} {l : Y →+ ℤ} {W : TwoChartTorsor (H ⧸ fixedIdeal T l) C R}
  {W' : TwoChartTorsor (H ⧸ fixedIdeal T l) C R'}

/-- **Base changes** of deep families are deep. -/
theorem IsDeepFamily.of_hom (w : TwoChartTorsor.Hom f W W') (h : IsDeepFamily T l W) :
    IsDeepFamily T l W' :=
  fun _ _ _ g V v ↦ h (g.comp f) V (v.comp w)

/-- A deep bundle stays deep over a flat algebra, so over a larger field. -/
theorem IsDeepBundle.of_hom (hf : f.toRingHom.Flat) (w : TwoChartTorsor.Hom f W W')
    (h : IsDeepBundle T l W) : IsDeepBundle T l W' := by
  intro n m b y hb c hc s hs
  have hcoeff (M : FDComod k H) (B : Module.Basis (Fin n) k M)
      (hB : ∀ j, M.coact (B j) = ∑ i, B i ⊗ₜ c i j) : FDComod.coeff M B = c := by
    ext i j
    simpa only [map_sum, FDComod.coordTensor_basis_tmul, Finset.sum_ite_eq, Finset.mem_univ,
      if_true] using congrArg (FDComod.coordTensor B H i)
        ((FDComod.coact_basis M B j).symm.trans (hB j))
  have hcm := hcoeff (adjointComodule k H) b hc ▸ FDComod.isComatrix_coeff (adjointComodule k H) b
  have hl : attractorIdeal T (-l) ≤ fixedIdeal T l :=
    (attractorIdeal_le_fixedIdeal T (-l)).trans_eq (by simp [fixedIdeal])
  refine ⟨fun h' ↦ w.surjective_cech (isComatrix_comp _
    (isNormalMatrix_normalComatrix l hb hc hcm hs h').isComatrix_normal) ((h hb hc s hs).1 h'),
      fun h' ↦ LinearMap.ker_eq_bot.2 (w.injective_cech hf ?_
        (LinearMap.ker_eq_bot.1 ((h hb hc s hs).2 h')))⟩
  have e (a : H) : inclusionHom (k := k) (attractorIdeal_le_fixedIdeal T l)
      (Ideal.Quotient.mk _ a) = inclusionHom (k := k) hl (Ideal.Quotient.mk _ a) :=
    (inclusionHom_mk _ a).trans (inclusionHom_mk hl a).symm
  simp only [normalComatrix, e]
  exact isComatrix_comp (inclusionHom (k := k) hl)
    (isNormalMatrix_normalComatrix (-l) hb hc hcm hs (by simpa using h')).isComatrix_normal

/-- **A family over a field** is deep if its bundle is. -/
theorem isDeepFamily_iff (hR : IsField R) : IsDeepFamily T l W ↔ IsDeepBundle T l W :=
  ⟨fun h ↦ @h R hR.toField _ (AlgHom.id k R) W (.id W),
    fun h _ _ _ _ _ v ↦ h.of_hom (.of_isField hR _) v⟩

end MainEquivalence

end
