/-
Moving the double section off the image of the section.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Compact.Connected
import Canon.Lemmas.StableMappingClass.Moduli.Maps.GluingLaws
import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.Topology.Homotopy.Basic

/-!
# Moving the double section off the image of the section

Gluing two three-pointed spheres at the marked point in turn is gluing a nodal four-pointed sphere
there.  Moving that sphere to a smooth one gives a homotopy to a map whose curves have the marks
`0` and `1` on one component, while in the image of the section at the second point they lie on
different components.

## Main results

* `glueSepMap_ne_glueSepMap`: the separation.
* `exists_homotopic_notMem_range`: the homotopy.
-/

open Set Function Topology

noncomputable section

namespace StableMappingClass.Moduli

variable {g : ℕ}

/-- Gluing a smooth four-pointed sphere at the marked point never gives a curve with a sphere
glued at the second point. -/
theorem glueSepMap_ne_glueSepMap (x : StableNodalCurve.Moduli g 1) {C₄ : StableNodalCurve 0 4}
    (h₄ : C₄.nodes = 0) (y : StableNodalCurve.Moduli g 2) (pt : StableNodalCurve.Moduli 0 3) :
    glueSepMap (g₁ := g) (n₁ := 0) (g₂ := 0) (n₂ := 3) (Nat.add_zero g) rfl (x, .mk C₄) ≠
      glueSepMap (g₁ := g) (n₁ := 1) (g₂ := 0) (n₂ := 2) (Nat.add_zero g) rfl (y, pt) := by
  obtain ⟨C, rfl⟩ := exists_mk_eq x
  obtain ⟨A, rfl⟩ := exists_mk_eq y
  obtain ⟨B, rfl⟩ := exists_mk_eq pt
  obtain ⟨D, hD, e, -, hme⟩ := exists_presented_glueSepMap (g := g) (n := 3) (n₁ := 0) (n₂ := 3)
    (isPresented_self C) (isPresented_self C₄) (Nat.add_zero g) rfl
  obtain ⟨D', hD', e', -, hme'⟩ := exists_presented_glueSepMap (g := g) (n := 3) (n₁ := 1)
    (n₂ := 2) (isPresented_self A) (isPresented_self B) (Nat.add_zero g) rfl
  rw [hD, hD']
  intro h
  obtain ⟨a, ha⟩ := mk_eq_mk_iff.1 h
  have hcomm : ∀ (k : Fin 3) (i : Fin 3),
      (finSumFinEquiv : Fin 0 ⊕ Fin 3 ≃ Fin (0 + 3)).symm (Fin.cast rfl k) = Sum.inr i →
      D.mark k = e.toEquiv (Sum.inr (C₄.mark i.castSucc)) := fun k i hk => by
    rw [hme]
    exact congrArg e.toEquiv (congrArg (Sum.elim _ _) hk)
  have h₀ := hcomm 0 0 ((Equiv.symm_apply_eq _).2 rfl)
  have h₁ := hcomm 1 1 ((Equiv.symm_apply_eq _).2 rfl)
  have h₀' : D'.mark 0 = e'.toEquiv (Sum.inl (A.mark 0)) := by
    rw [hme']
    exact congrArg e'.toEquiv (congrArg (Sum.elim _ _)
      ((Equiv.symm_apply_eq _).2 (rfl : _ = finSumFinEquiv (Sum.inl (0 : Fin 1)))))
  have h₁' : D'.mark 1 = e'.toEquiv (Sum.inr (B.mark 0)) := by
    rw [hme']
    exact congrArg e'.toEquiv (congrArg (Sum.elim _ _)
      ((Equiv.symm_apply_eq _).2 (rfl : _ = finSumFinEquiv (Sum.inr (0 : Fin 2)))))
  -- the four-pointed sphere maps into one side
  have := connectedSpace_carrier_of_nodes_eq_zero C₄ h₄
  let φ : C₄.carrier → A.carrier ⊕ B.carrier := fun z =>
    e'.toEquiv.symm (a.toEquiv (e.toEquiv (Sum.inr z)))
  have hφ : Continuous φ :=
    (biholHomeomorph e').symm.continuous.comp (a.mdifferentiable_toFun.continuous.comp
      (e.mdifferentiable_toFun.continuous.comp continuous_inr))
  have key : Continuous (Sum.isLeft ∘ φ) :=
    (continuous_sum_dom.2 ⟨continuous_const, continuous_const⟩ : Continuous Sum.isLeft).comp hφ
  have hval : ∀ (k : Fin 3) (z : C₄.carrier), D.mark k = e.toEquiv (Sum.inr z) →
      φ z = e'.toEquiv.symm (D'.mark k) := fun k z hz => by
    simp only [φ, ← hz, ← ha.2 k]
  have h := PreconnectedSpace.constant (inferInstance : PreconnectedSpace C₄.carrier) key
    (x := C₄.mark (0 : Fin 3).castSucc) (y := C₄.mark (1 : Fin 3).castSucc)
  simp only [comp_apply, hval 0 _ h₀, hval 1 _ h₁, h₀', h₁', Equiv.symm_apply_apply] at h
  exact absurd h (by simp)

/-- **Moving the double section**: the composite of the sections at the point and at the second
point is homotopic to a map that misses the image of the latter. -/
theorem exists_homotopic_notMem_range [LocallyPathConnectedSpace (StableNodalCurve.Moduli 0 4)]
    (hd : Dense {x : StableNodalCurve.Moduli 0 4 |
      ∃ C : StableNodalCurve 0 4, C.nodes = 0 ∧ StableNodalCurve.Moduli.mk C = x})
    (pt : StableNodalCurve.Moduli 0 3)
    (s₁ : C(StableNodalCurve.Moduli g 1, StableNodalCurve.Moduli g 2))
    (hs₁ : ∀ x, s₁ x =
      glueSepMap (g₁ := g) (n₁ := 0) (g₂ := 0) (n₂ := 2) (Nat.add_zero g) rfl (x, pt))
    (s₂ : C(StableNodalCurve.Moduli g 2, StableNodalCurve.Moduli g 3))
    (hs₂ : ∀ y, s₂ y =
      glueSepMap (g₁ := g) (n₁ := 1) (g₂ := 0) (n₂ := 2) (Nat.add_zero g) rfl (y, pt)) :
    ∃ f : C(StableNodalCurve.Moduli g 1, StableNodalCurve.Moduli g 3),
      ContinuousMap.Homotopic (s₂.comp s₁) f ∧ ∀ x, f x ∉ range s₂ := by
  set tail := glueSepMap (g := g) (n := 3) (g₁ := g) (n₁ := 0) (g₂ := 0) (n₂ := 3)
    (Nat.add_zero g) rfl with htail
  obtain ⟨y₀, hy₀⟩ : ∃ y₀, ∀ x, s₂ (s₁ x) = tail (x, y₀) :=
    ⟨_, fun x => by
      rw [hs₂, hs₁]
      exact glueSepMap_assoc (g₁ := g) (n₁ := 0) (g₂ := 0) (n₂ := 1) (g₃ := 0) (n₃ := 2)
        (g₁₂ := g) (m₁₂ := 1) (g₂₃ := 0) (m₂₃ := 3) (Nat.add_zero g) rfl (Nat.add_zero g) rfl
        rfl rfl (Nat.add_zero g) rfl x pt pt⟩
  obtain ⟨y₁, hγ, C₄, h₄, rfl⟩ :=
    hd.inter_open_nonempty _ (IsOpen.pathComponent y₀) ⟨y₀, mem_pathComponent_self y₀⟩
  obtain ⟨γ⟩ := (hγ : Joined y₀ (.mk C₄))
  refine ⟨tail.comp ((ContinuousMap.id _).prodMk (ContinuousMap.const _ (.mk C₄))), ⟨{
      toFun := fun p => tail (p.2, γ p.1)
      continuous_toFun := (map_continuous tail).comp
        (continuous_snd.prodMk (γ.continuous.comp continuous_fst))
      map_zero_left := fun x => ?_
      map_one_left := fun x => ?_ }⟩, fun x ⟨y, hy⟩ => ?_⟩
  · simp [hy₀]
  · simp
  · rw [hs₂] at hy
    exact glueSepMap_ne_glueSepMap x h₄ y pt hy.symm

end StableMappingClass.Moduli
