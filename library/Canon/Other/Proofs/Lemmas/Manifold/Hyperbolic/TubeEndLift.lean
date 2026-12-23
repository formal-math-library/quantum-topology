import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.CompactCentre
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.PeripheralInjective
import Canon.Other.Proofs.Manifold.FirstHomology

/-!
# The lifted end of a torus end

A torus end of a quotient of hyperbolic space lifts to a map of the plane times an interval, with a
homomorphism of the periods into the group. A simply connected piece of hyperbolic space over the
end lies in one translate of the lifted end.

## Main results

* `Canon.exists_endLift`
* `Canon.mem_range_of_smul_endLift`
* `Canon.exists_forall_eq_smul_endLift`
* `Canon.fundamentalGroupToMulOpposite_curveClass`
-/

noncomputable section

open Set Topology
open scoped MatrixGroups

namespace Canon

open UpperHalfSpace3

variable {X : Type*} [TopologicalSpace X] {Γ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)}
  {q : UpperHalfSpace3 → X}

/-- A map of a torus end into an orbit space lifts, equivariantly for a homomorphism of the
periods. -/
theorem exists_endLift (hq : IsQuotientCoveringMap q Γ) (e : C(Torus × Ioc (0 : ℝ) 1, X))
    {w₀ : EndCover} {p : UpperHalfSpace3} (hp : q p = e (endExp w₀)) :
    ∃ (L : C(EndCover, UpperHalfSpace3)) (δ : Multiplicative (ℤ × ℤ) →* Γ), L w₀ = p ∧
      (∀ w, q (L w) = e (endExp w)) ∧
      ∀ n w, L (endShift n w) = δ (Multiplicative.ofAdd n) • L w := by
  obtain ⟨L, ⟨hL0, hL'⟩, -⟩ :=
    hq.isCoveringMap.existsUnique_continuousMap_lifts (e.comp endExp) w₀ p hp
  have hL : ∀ w, q (L w) = e (endExp w) := fun w => congrFun hL' w
  have hdeck : ∀ n, ∃ γ : Γ, ∀ w, L (endShift n w) = γ • L w := fun n => by
    obtain ⟨γ, hγ⟩ := hq.apply_eq_iff_mem_orbit.1
      (show q (L (endShift n w₀)) = q (L w₀) by rw [hL, hL, endExp_endShift])
    refine ⟨γ, congrFun (hq.isCoveringMap.eq_of_comp_eq (g₁ := fun w => L (endShift n w))
      (g₂ := fun w => γ • L w) (L.continuous.comp (continuous_endShift n))
      (γ.1.continuous.comp L.continuous) (funext fun w => ?_) w₀ hγ.symm)⟩
    simp only [Function.comp_apply]
    rw [hq.map_smul, hL, hL, endExp_endShift]
  choose δ hδ using hdeck
  refine ⟨L, MonoidHom.mk' (fun a => δ a.toAdd) fun a b =>
    hq.isCancelSMul.right_cancel _ _ (L w₀) ?_, hL0, hL, fun n w => hδ n w⟩
  rw [mul_smul, ← hδ, ← hδ, ← hδ]
  congr 1
  simp only [endShift, toAdd_mul, Prod.fst_add, Prod.snd_add]
  push_cast
  ext <;> simp <;> ring

variable {e : C(Torus × Ioc (0 : ℝ) 1, X)} {L : C(EndCover, UpperHalfSpace3)}
  {δ : Multiplicative (ℤ × ℤ) →* Γ}

/-- Only periods carry a point of the lifted end to the lifted end. -/
theorem mem_range_of_smul_endLift (hq : IsQuotientCoveringMap q Γ) (he : Function.Injective e)
    (hL : ∀ w, q (L w) = e (endExp w))
    (hδ : ∀ n w, L (endShift n w) = δ (Multiplicative.ofAdd n) • L w)
    {γ : Γ} {w w' : EndCover} (h : γ • L w = L w') : γ ∈ δ.range := by
  obtain ⟨n, rfl⟩ := exists_eq_endShift (w := w) (w' := w') (he (by
    rw [← hL, ← hL, ← h, hq.map_smul]))
  exact ⟨_, hq.isCancelSMul.right_cancel _ _ (L w) ((hδ n w).symm.trans h.symm)⟩

/-- A simply connected piece of hyperbolic space over an end lies in one translate of the lifted
end. -/
theorem exists_forall_eq_smul_endLift (hq : IsQuotientCoveringMap q Γ) (he : IsEmbedding e)
    (hL : ∀ w, q (L w) = e (endExp w)) {Y : Type*} [TopologicalSpace Y] [SimplyConnectedSpace Y]
    [LocallyPathConnectedSpace Y] (f : C(Y, UpperHalfSpace3)) (hf : ∀ y, q (f y) ∈ range e) :
    ∃ γ : Γ, ∀ y, ∃ w, f y = γ • L w := by
  obtain ⟨y₀⟩ : Nonempty Y := inferInstance
  let g : C(Y, Torus × Ioc (0 : ℝ) 1) :=
    ⟨fun y => he.toHomeomorph.symm ⟨q (f y), hf y⟩, he.toHomeomorph.symm.continuous.comp
      ((hq.isCoveringMap.continuous.comp f.continuous).subtype_mk _)⟩
  have hg : ∀ y, e (g y) = q (f y) := fun y =>
    congrArg Subtype.val (he.toHomeomorph.apply_symm_apply ⟨q (f y), hf y⟩)
  obtain ⟨s, hs⟩ := Circle.exp_surjective (g y₀).1.1
  obtain ⟨t, ht⟩ := Circle.exp_surjective (g y₀).1.2
  obtain ⟨S, ⟨-, hS⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
    ⟨fun y => (g y).1.1, by fun_prop⟩ y₀ s hs
  obtain ⟨T, ⟨-, hT⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
    ⟨fun y => (g y).1.2, by fun_prop⟩ y₀ t ht
  let G : C(Y, EndCover) := ⟨fun y => ((S y, T y), (g y).2), by fun_prop⟩
  have hG : ∀ y, endExp (G y) = g y := fun y =>
    Prod.ext (Prod.ext (congrFun hS y) (congrFun hT y)) rfl
  obtain ⟨γ, hγ⟩ := hq.apply_eq_iff_mem_orbit.1
    (show q (f y₀) = q (L (G y₀)) by rw [hL, hG, hg])
  refine ⟨γ, fun y => ⟨G y, congrFun (hq.isCoveringMap.eq_of_comp_eq (g₁ := f)
    (g₂ := fun y => γ • L (G y)) f.continuous
    (γ.1.continuous.comp (L.continuous.comp G.continuous)) (funext fun y => ?_) y₀ hγ.symm) y⟩⟩
  simp only [Function.comp_apply]
  rw [hq.map_smul, hL, hG, hg]

/-- A closed curve whose lift moves the base point by `g` gives `g` in the group of the covering. -/
theorem fundamentalGroupToMulOpposite_curveClass (hq : IsQuotientCoveringMap q Γ)
    (c : C(Circle, X)) (e₀ : q ⁻¹' {c 1}) {g : Γ} (l : C(ℝ, UpperHalfSpace3))
    (h0 : l 0 = e₀.1) (h1 : l 1 = g • e₀.1)
    (hl : ∀ t, q (l t) = c (Circle.exp (2 * Real.pi * t))) :
    hq.fundamentalGroupToMulOpposite e₀ (curveClass c) = MulOpposite.op g := by
  rw [IsQuotientCoveringMap.fundamentalGroupToMulOpposite_apply_eq_Iff]
  let e₁ : q ⁻¹' {c 1} := ⟨g • e₀.1, (hq.map_smul g).trans e₀.2⟩
  let P : Path e₀.1 (g • e₀.1) :=
    { toFun := fun t => l t
      continuous_toFun := l.continuous.comp continuous_subtype_val
      source' := by simpa using h0
      target' := by simpa using h1 }
  refine (congrArg Subtype.val (hq.isCoveringMap.monodromy_eq_of_map_eq (ey := e₁)
    (Path.Homotopic.Quotient.mk P) ?_)).symm
  refine congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t => ?_))
  exact hl t

end Canon

end
