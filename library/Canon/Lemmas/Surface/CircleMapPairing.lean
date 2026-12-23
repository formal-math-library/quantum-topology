/-
Maps to the circle detect the first homology of a closed surface.
-/
import Canon.Lemmas.SingularHomology.CycleClass
import Canon.Lemmas.SingularHomology.HurewiczCovering
import Canon.Lemmas.Surface.ClosedHomology

/-!
# The pairing with the maps to the circle

The first homology of a closed surface of genus `g` is free of rank `2 g`, and the classes of maps
to the circle form a group of the same rank that pairs with it.  Hence a homology class on which all
maps to the circle vanish is zero.

## Main results

* `AddCommGroup.eq_zero_of_forall_pairing_eq_zero`: a pairing of two groups of the same finite
  rank, the second free, with no left kernel has no right kernel.
* `Surface.IsOfType.eq_zero_of_forall_map_eq_zero`: the maps to the circle detect the classes.
-/

open Set AlgebraicTopology

/-- A pairing `H × A → ℤ` without left kernel, where `A` is free of rank `r` and `H` has rank at
least `r`, has no right kernel either. -/
theorem AddCommGroup.eq_zero_of_forall_pairing_eq_zero {A H : Type*} [AddCommGroup A]
    [AddCommGroup H] {r : ℕ} (e : A ≃+ (Fin r → ℤ)) (B : H →+ A →+ ℤ)
    (hB : ∀ h, (∀ a, B h a = 0) → h = 0) (hr : r ≤ Module.finrank ℤ H) {a : A}
    (ha : ∀ h, B h a = 0) : a = 0 := by
  classical
  let Ψ : H →ₗ[ℤ] (Fin r → ℤ) := LinearMap.pi fun j =>
    ((AddMonoidHom.eval (e.symm (Pi.single j 1))).comp B).toIntLinearMap
  have key : ∀ h c, B h (e.symm c) = ∑ j, c j * Ψ h j := fun h c => by
    conv_lhs => rw [pi_eq_sum_univ' c]
    simp only [map_sum, map_zsmul, smul_eq_mul]
    rfl
  have hΨ : Function.Injective Ψ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro h hh
    refine hB h fun x => ?_
    rw [← e.symm_apply_apply x, key, hh]
    simp
  let L : (Fin r → ℤ) →ₗ[ℤ] ℤ := Fintype.linearCombination ℤ (e a)
  have hle : LinearMap.range Ψ ≤ LinearMap.ker L := by
    rintro _ ⟨h, rfl⟩
    have h1 := key h (e a)
    rw [e.symm_apply_apply, ha h] at h1
    rw [LinearMap.mem_ker, Fintype.linearCombination_apply, h1]
    exact Finset.sum_congr rfl fun j _ => by rw [smul_eq_mul, mul_comm]
  have h1 : r ≤ Module.finrank ℤ (LinearMap.ker L) :=
    (hr.trans (LinearMap.finrank_range_of_inj hΨ).ge).trans (Submodule.finrank_mono hle)
  have h2 := (LinearMap.ker L).finrank_quotient_add_finrank
  rw [Module.finrank_pi, Fintype.card_fin, L.quotKerEquivRange.finrank_eq] at h2
  have h3 : LinearMap.range L = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
  apply e.injective
  rw [map_zero]
  funext j
  have h4 : L (Pi.single j 1) ∈ LinearMap.range L := ⟨_, rfl⟩
  rw [h3, Submodule.mem_bot, Fintype.linearCombination_apply_single, one_smul] at h4
  exact h4

namespace Surface

/-- **The maps to the circle detect the first homology of a closed surface.**  A class of degree
one which every map to the circle sends to zero is zero. -/
theorem IsOfType.eq_zero_of_forall_map_eq_zero {X : Type} [TopologicalSpace X] {g : ℕ}
    (hX : IsOfType X g 0 0) (c : (singularChainComplexB ℤ X).homology 1)
    (h : ∀ u : C(X, Circle),
      (HomologicalComplex.homologyMap (singularChainMap ℤ u) 1).hom c = 0) : c = 0 := by
  have := hX.pathConnectedSpace
  have := hX.locallyPathConnectedSpace
  obtain ⟨x⟩ := hX.nonempty
  obtain ⟨p, hp⟩ := Hurewicz.loopClass_surjective (coeffEquiv.{0} ℤ) x c
  have hu : ∀ u : C(X, Circle), Bruschlinsky.loopDegree x u p.toMul = 1 := by
    intro u
    have h1 : Hurewicz.loopClass (coeffEquiv.{0} ℤ) (u x)
        (Additive.ofMul (FundamentalGroup.map u x p.toMul)) = 0 := by
      rw [← Hurewicz.loopClass_map, hp]
      exact h u
    rw [Hurewicz.loopClass_eq_zero_iff] at h1
    rw [Bruschlinsky.loopDegree_apply]
    exact Abelianization.commutator_subset_ker
      (Circle.fundamentalGroupEquiv (u x)).toMonoidHom h1
  obtain ⟨e⟩ := hX.nonempty_addEquiv_abelianization_of_closed x
  have h0 : Additive.ofMul (Abelianization.of p.toMul) =
      (0 : Additive (Abelianization (FundamentalGroup X x))) := by
    refine AddCommGroup.eq_zero_of_forall_pairing_eq_zero e (Bruschlinsky.loopPairing x)
      (Bruschlinsky.eq_zero_of_loopPairing_eq_zero x)
        hX.finite_and_finrank_H1_of_closed.2.ge fun a => ?_
    obtain ⟨u, rfl⟩ := Bruschlinsky.cls_surjective a
    rw [Bruschlinsky.loopPairing_cls, ← Bruschlinsky.loopDegree_apply, hu u]
    rfl
  rw [← hp]
  have h2 := (Hurewicz.hurewiczAddEquiv_apply (coeffEquiv.{0} ℤ) x p.toMul).symm
  rw [h0, map_zero] at h2
  exact h2

end Surface
