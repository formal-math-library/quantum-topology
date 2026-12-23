/-
Classes of closed curves, linking numbers of classes, and curves for a basis of a Seifert surface.
-/
import Canon.Lemmas.Knot.Blanchfield.SurfaceValues
import Canon.Lemmas.StandardForms.Blanchfield.Linking
import Canon.Lemmas.StandardForms.Blanchfield.SurfaceLoop
import Canon.Lemmas.Surface.KernelCovering
import Canon.StandardForms.Blanchfield

/-!
# Classes of closed curves in the sphere

The class of a closed curve is natural, is the Hurewicz class of the curve and depends only on
its homotopy class.  The linking number of two classes of disjoint subsets of the sphere is
unique, and every basis of the first homology of a surface with boundary is given by smooth
closed curves.

## Main results

* `StandardForms.Blanchfield.homologyMap_curveClass`: naturality.
* `StandardForms.Blanchfield.IsLinkingNumber.unique`: uniqueness of linking numbers of classes.
* `StandardForms.Blanchfield.exists_basis_curves`: smooth curves for a basis.
-/

open CategoryTheory AlgebraicTopology Metric Set Knot Topology
open scoped Manifold ContDiff

noncomputable section

namespace StandardForms.Blanchfield

variable {X Z : Type} [TopologicalSpace X] [TopologicalSpace Z]

/-- The class of a closed curve is that of its chain. -/
theorem curveClass_eq (c : C(Circle, X)) :
    curveClass c = cycleClass ℤ (singularChainComplexB ℤ X) 1
      ((singularChainLinearEquivFinsupp ℤ X 1).symm (loopChain c)) := by
  rw [symm_loopChain]
  rfl

/-- **Naturality.** -/
theorem homologyMap_curveClass (f : C(X, Z)) (c : C(Circle, X)) :
    (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).map
        (TopCat.ofHom f)).hom (curveClass c) = curveClass (f.comp c) := by
  rw [curveClass_eq, curveClass_eq]
  exact homologyMap_loopChain f c

/-- Homotopic curves have one class. -/
theorem curveClass_eq_of_homotopic {c c' : C(Circle, X)} (h : c.Homotopic c') :
    curveClass c = curveClass c' :=
  Circle.cycleClass_comp_loopSimplex_eq_of_homotopic ℤ h

/-- The class of a closed curve is the Hurewicz class of each loop that represents it. -/
theorem curveClass_eq_hurewicz [PathConnectedSpace X] {x : X} {γ : FundamentalGroup X x}
    {c : C(Circle, X)} (hc : FundamentalGroup.RepresentsLoop γ c) :
    curveClass c = Hurewicz.hurewiczAddEquiv (coeffEquiv.{0} ℤ) x
      (Additive.ofMul (Abelianization.of γ)) := by
  rw [Hurewicz.hurewiczAddEquiv_apply, curveClass_eq]
  exact cycleClass_loopChain hc

variable {A B : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}

/-- A pair of smooth curves with classes `a` and `b` gives them a linking number. -/
theorem IsLinkingNumber.of_curves (hAB : Disjoint A B)
    {a : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
      (TopCat.of A)}
    {b : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
      (TopCat.of B)} {n : ℤ}
    (R : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4))
    (x y : ℝ → EuclideanSpace ℝ (Fin 3)) (α : C(Circle, A)) (β : C(Circle, B))
    (hR : LinearMap.det (R.toLinearEquiv :
      EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) = 1)
    (hx : ContDiff ℝ ∞ x) (hy : ContDiff ℝ ∞ y)
    (hα : ∀ s, ((α (Circle.exp s) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
      EuclideanSpace ℝ (Fin 4)) = R (stereoInv (x s)))
    (hβ : ∀ s, ((β (Circle.exp s) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
      EuclideanSpace ℝ (Fin 4)) = R (stereoInv (y s)))
    (ha : curveClass α = a) (hb : curveClass β = b) (hn : n = curveLinkingNumber x y) :
    IsLinkingNumber a b n :=
  ⟨hAB, 1, 1, fun _ => α, fun _ => β, fun _ _ => n, by simpa using ha, by simpa using hb,
    fun _ _ => ⟨R, x, y, hR, hx, hy, hα, hβ, hn⟩, by simp⟩

/-- Sums of curve classes are the classes of the sums of their chains. -/
theorem sum_curveClass {p : ℕ} (α : Fin p → C(Circle, A)) :
    ∑ i, curveClass (α i) = chainClass (Homeomorph.refl A) (∑ i, loopChain (α i)) := by
  rw [chainClass_sum _ _ fun i _ => singularChainBoundary_loopChain (α i)]
  exact Finset.sum_congr rfl fun i _ => curveClass_eq (α i)

/-- A sum of loops has no boundary. -/
theorem boundary_sum_loopChain {p : ℕ} (α : Fin p → C(Circle, A)) :
    singularChainBoundary A 1 (∑ i, loopChain (α i)) = 0 := by
  rw [map_sum]
  exact Finset.sum_eq_zero fun i _ => singularChainBoundary_loopChain (α i)

/-- The intersection number with a chain of a finite sum of chains in `A`. -/
theorem crossingIndex_sum_left {ι : Type*} (s : Finset ι) (hAB : Disjoint A B)
    (z : ι → singularChain (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (hz : ∀ i ∈ s, z i ∈ singularChainsIn _ A 1)
    (hz0 : ∀ i ∈ s, singularChainBoundary _ 1 (z i) = 0)
    {σ : singularChain (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2}
    (hσ : singularChainBoundary _ 2 σ ∈ singularChainsIn _ B 1) :
    crossingIndex (ContinuousMap.id _)
        (fun p => ⟨univ, isOpen_univ, mem_univ p, Function.injective_id.injOn⟩) (∑ i ∈ s, z i) σ =
      ∑ i ∈ s, crossingIndex (ContinuousMap.id _)
        (fun p => ⟨univ, isOpen_univ, mem_univ p, Function.injective_id.injOn⟩) (z i) σ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using crossingIndex_eq_zero_of_disjoint _ _ (ChainsDisjoint.zero_left (c := σ))
  | insert a s ha ih =>
    have hza := hz a (Finset.mem_insert_self a s)
    have hza0 := hz0 a (Finset.mem_insert_self a s)
    have hz' := fun i (hi : i ∈ s) => hz i (Finset.mem_insert_of_mem hi)
    have hz0' := fun i (hi : i ∈ s) => hz0 i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih hz' hz0']
    refine crossingIndex_add_left _ _ ?_ (ChainsDisjoint.of_mem hza hσ hAB) ?_
      (ChainsDisjoint.of_mem (sum_mem hz') hσ hAB)
    · rw [hza0]
      exact ChainsDisjoint.zero_left
    · rw [map_sum, Finset.sum_eq_zero hz0']
      exact ChainsDisjoint.zero_left

/-- The intersection number of a cycle in `A` with a finite sum of chains bounded in `B`. -/
theorem crossingIndex_sum_right {ι : Type*} (s : Finset ι) (hAB : Disjoint A B)
    {z : singularChain (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hz : z ∈ singularChainsIn _ A 1) (hz0 : singularChainBoundary _ 1 z = 0)
    (σ : ι → singularChain (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2)
    (hσ : ∀ i ∈ s, singularChainBoundary _ 2 (σ i) ∈ singularChainsIn _ B 1) :
    crossingIndex (ContinuousMap.id _)
        (fun p => ⟨univ, isOpen_univ, mem_univ p, Function.injective_id.injOn⟩) z (∑ i ∈ s, σ i) =
      ∑ i ∈ s, crossingIndex (ContinuousMap.id _)
        (fun p => ⟨univ, isOpen_univ, mem_univ p, Function.injective_id.injOn⟩) z (σ i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using crossingIndex_eq_zero_of_disjoint _ _
      (ChainsDisjoint.zero_left (c := z) (p := 2)).symm
  | insert a s ha ih =>
    have hσa := hσ a (Finset.mem_insert_self a s)
    have hσ' := fun i (hi : i ∈ s) => hσ i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih hσ']
    refine crossingIndex_add_right _ _ ?_ (ChainsDisjoint.of_mem hz hσa hAB) ?_ ?_
    · rw [hz0]
      exact ChainsDisjoint.zero_left
    · rw [hz0]
      exact ChainsDisjoint.zero_left
    · rw [map_sum]
      exact ChainsDisjoint.of_mem hz (sum_mem hσ') hAB

/-- The sum of the linking numbers of two non-empty families of curves is the intersection number
of the sum of the first with a chain bounded by the sum of the second. -/
theorem exists_chains_of_pairs (hAB : Disjoint A B) {p q : ℕ} (α : Fin p → C(Circle, A))
    (β : Fin q → C(Circle, B)) (m : Fin p → Fin q → ℤ)
    (hm : ∀ i j, ∃ (R : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4))
      (x y : ℝ → EuclideanSpace ℝ (Fin 3)),
      LinearMap.det (R.toLinearEquiv : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4))
        = 1 ∧
      ContDiff ℝ ∞ x ∧ ContDiff ℝ ∞ y ∧
      (∀ s, ((α i (Circle.exp s) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
        EuclideanSpace ℝ (Fin 4)) = R (stereoInv (x s))) ∧
      (∀ s, ((β j (Circle.exp s) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
        EuclideanSpace ℝ (Fin 4)) = R (stereoInv (y s))) ∧
      m i j = curveLinkingNumber x y) (hp : 0 < p) (hq : 0 < q) :
    ∃ Γ σ : singularChain (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2,
      singularChainBoundary _ 2 Γ = singularChainPush 1 ⟨Subtype.val, continuous_subtype_val⟩
          (∑ i, loopChain (α i)) ∧
      singularChainBoundary _ 2 σ = singularChainPush 1 ⟨Subtype.val, continuous_subtype_val⟩
          (∑ j, loopChain (β j)) ∧
      ∑ i, ∑ j, m i j = crossingIndex (ContinuousMap.id _)
          (fun p => ⟨univ, isOpen_univ, mem_univ p, Function.injective_id.injOn⟩)
          (singularChainPush 1 ⟨Subtype.val, continuous_subtype_val⟩ (∑ i, loopChain (α i))) σ := by
  have hpair : ∀ i j, ∃ Γ σ : singularChain (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2,
      singularChainBoundary _ 2 Γ = singularChainPush 1 ⟨Subtype.val, continuous_subtype_val⟩
          (loopChain (α i)) ∧
      singularChainBoundary _ 2 σ = singularChainPush 1 ⟨Subtype.val, continuous_subtype_val⟩
          (loopChain (β j)) ∧
      m i j = crossingIndex (ContinuousMap.id _)
          (fun p => ⟨univ, isOpen_univ, mem_univ p, Function.injective_id.injOn⟩)
          (singularChainPush 1 ⟨Subtype.val, continuous_subtype_val⟩ (loopChain (α i))) σ := by
    intro i j
    obtain ⟨R, x, y, hR, hx, hy, hα, hβ, hmij⟩ := hm i j
    rw [hmij]
    exact exists_chains_of_exhibition hAB R hR hx hy (α i) (β j) hα hβ
  choose Γ σ hΓ hσ hI using hpair
  refine ⟨∑ i, Γ i ⟨0, hq⟩, ∑ j, σ ⟨0, hp⟩ j, ?_, ?_, ?_⟩
  · rw [map_sum, map_sum]
    exact Finset.sum_congr rfl fun i _ => hΓ i _
  · rw [map_sum, map_sum]
    exact Finset.sum_congr rfl fun j _ => hσ _ j
  · have hσB : ∀ i j, singularChainBoundary _ 2 (σ i j) ∈ singularChainsIn _ B 1 := fun i j => by
      rw [hσ]
      exact LinearMap.mem_range_self _ (loopChain (β j))
    have hcyc : ∀ i, singularChainBoundary (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1
        (singularChainPush 1 ⟨Subtype.val, continuous_subtype_val⟩ (loopChain (α i))) = 0 :=
      fun i => by
        rw [singularChainBoundary_singularChainPush, singularChainBoundary_loopChain, map_zero]
    have hleft := crossingIndex_sum_left (A := A) (B := B) Finset.univ hAB
      (fun i => singularChainPush 1 ⟨Subtype.val, continuous_subtype_val⟩ (loopChain (α i)))
      (fun i _ => LinearMap.mem_range_self _ (loopChain (α i))) (fun i _ => hcyc i)
      (σ := ∑ j, σ ⟨0, hp⟩ j) (by rw [map_sum]; exact sum_mem fun j _ => hσB _ j)
    rw [map_sum]
    refine Eq.trans ?_ hleft.symm
    refine Finset.sum_congr rfl fun i _ => ?_
    refine Eq.trans ?_ (crossingIndex_sum_right (A := A) (B := B) Finset.univ hAB
      (z := singularChainPush 1 ⟨Subtype.val, continuous_subtype_val⟩ (loopChain (α i)))
      (LinearMap.mem_range_self _ (loopChain (α i))) (hcyc i) (fun j => σ ⟨0, hp⟩ j)
      fun j _ => hσB _ j).symm
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hI i j]
    refine crossingIndex_eq_of_homologous _ _ hAB (LinearMap.mem_range_self _ (loopChain (α i)))
      (hσB i j) (hσB _ j) (w := 0) (v := 0) (zero_mem _) (zero_mem _) ?_ ?_ (hΓ i j)
    · rw [map_zero, sub_self]
    · rw [map_zero, hσ, hσ, sub_self]

/-- **Uniqueness of the linking number** of two classes. -/
theorem IsLinkingNumber.unique
    {a : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
      (TopCat.of A)}
    {b : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
      (TopCat.of B)}
    {n n' : ℤ} (h : IsLinkingNumber a b n) (h' : IsLinkingNumber a b n') : n = n' := by
  obtain ⟨hAB, p, q, α, β, m, ha, hb, hm, rfl⟩ := h
  obtain ⟨-, p', q', α', β', m', ha', hb', hm', rfl⟩ := h'
  -- a cycle of `A` that bounds there, or a cycle of `B` that does, links nothing
  have hvanish : ∀ {p q : ℕ} (α : Fin p → C(Circle, A)) (β : Fin q → C(Circle, B))
      (m : Fin p → Fin q → ℤ), ∑ i, curveClass (α i) = a → ∑ j, curveClass (β j) = b →
      (∀ i j, ∃ (R : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4))
        (x y : ℝ → EuclideanSpace ℝ (Fin 3)),
        LinearMap.det (R.toLinearEquiv : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4))
          = 1 ∧
        ContDiff ℝ ∞ x ∧ ContDiff ℝ ∞ y ∧
        (∀ s, ((α i (Circle.exp s) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
          EuclideanSpace ℝ (Fin 4)) = R (stereoInv (x s))) ∧
        (∀ s, ((β j (Circle.exp s) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
          EuclideanSpace ℝ (Fin 4)) = R (stereoInv (y s))) ∧
        m i j = curveLinkingNumber x y) →
      a = 0 ∨ b = 0 → ∑ i, ∑ j, m i j = 0 := by
    intro p q α β m ha hb hm hzero
    rcases Nat.eq_zero_or_pos p with rfl | hp
    · simp
    rcases Nat.eq_zero_or_pos q with rfl | hq
    · simp
    obtain ⟨Γ, σ, hΓ, hσ, hI⟩ := exists_chains_of_pairs hAB α β m hm hp hq
    have hσB : singularChainBoundary _ 2 σ ∈ singularChainsIn _ B 1 := by
      rw [hσ]; exact LinearMap.mem_range_self _ _
    rw [hI]
    have h0 : ∀ {Z : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} {r : ℕ}
        (γ : Fin r → C(Circle, Z)), ∑ i, curveClass (γ i) = 0 →
        ∃ w, singularChainBoundary Z 2 w = ∑ i, loopChain (γ i) := by
      intro Z r γ hγ
      obtain ⟨w, hw⟩ := exists_boundary_eq_sub (t := Homeomorph.refl Z) (α := 0)
        (α' := ∑ i, loopChain (γ i)) (map_zero _) (boundary_sum_loopChain γ) (by
          rw [← sum_curveClass, hγ, ← map_zero (singularChainBoundary Z 2), chainClass_boundary]
          rfl)
      exact ⟨w, hw.trans (sub_zero _)⟩
    rcases hzero with rfl | rfl
    · obtain ⟨w, hw⟩ := h0 α ha
      refine (crossingIndex_eq_of_homologous _ _ hAB (α' := 0) (σ' := σ) (zero_mem _) hσB hσB
        (w := singularChainPush 2 ⟨Subtype.val, continuous_subtype_val⟩ w) (v := 0)
        (LinearMap.mem_range_self _ w) (zero_mem _) ?_
        (by rw [map_zero, sub_self]) (Γ := 0) (map_zero _)).trans
        (crossingIndex_eq_zero_of_disjoint _ _ ChainsDisjoint.zero_left)
      rw [singularChainBoundary_singularChainPush, hw, sub_zero]
    · obtain ⟨v, hv⟩ := h0 β hb
      refine (crossingIndex_eq_of_homologous _ _ hAB (σ' := 0) (LinearMap.mem_range_self _ _) hσB
        ?_ (w := 0) (v := singularChainPush 2 ⟨Subtype.val, continuous_subtype_val⟩ v) (zero_mem _)
        (LinearMap.mem_range_self _ v) ((map_zero _).trans (sub_self _).symm) ?_ hΓ).trans
        (crossingIndex_eq_zero_of_disjoint _ _ ChainsDisjoint.zero_left.symm)
      · rw [map_zero]
        exact zero_mem _
      · rw [singularChainBoundary_singularChainPush, hv, map_zero, sub_zero, hσ]
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · rw [hvanish α' β' m' ha' hb' hm' (Or.inl (ha.symm.trans (by simp)))]
    simp
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · rw [hvanish α' β' m' ha' hb' hm' (Or.inr (hb.symm.trans (by simp)))]
    simp
  rcases Nat.eq_zero_or_pos p' with rfl | hp'
  · rw [hvanish α β m ha hb hm (Or.inl (ha'.symm.trans (by simp)))]
    simp
  rcases Nat.eq_zero_or_pos q' with rfl | hq'
  · rw [hvanish α β m ha hb hm (Or.inr (hb'.symm.trans (by simp)))]
    simp
  obtain ⟨Γ, σ, -, hσ, hI⟩ := exists_chains_of_pairs hAB α β m hm hp hq
  obtain ⟨Γ', σ', hΓ', hσ', hI'⟩ := exists_chains_of_pairs hAB α' β' m' hm' hp' hq'
  obtain ⟨w, hw⟩ := exists_boundary_eq_sub (t := Homeomorph.refl A) (boundary_sum_loopChain α')
    (boundary_sum_loopChain α)
    ((sum_curveClass α).symm.trans ((ha.trans ha'.symm).trans (sum_curveClass α')))
  obtain ⟨v, hv⟩ := exists_boundary_eq_sub (t := Homeomorph.refl B) (boundary_sum_loopChain β')
    (boundary_sum_loopChain β)
    ((sum_curveClass β).symm.trans ((hb.trans hb'.symm).trans (sum_curveClass β')))
  rw [hI, hI']
  refine crossingIndex_eq_of_homologous _ _ hAB (LinearMap.mem_range_self _ _) ?_ ?_
    (w := singularChainPush 2 ⟨Subtype.val, continuous_subtype_val⟩ w)
    (v := singularChainPush 2 ⟨Subtype.val, continuous_subtype_val⟩ v)
    (LinearMap.mem_range_self _ w) (LinearMap.mem_range_self _ v) ?_ ?_ hΓ'
  · rw [hσ]; exact LinearMap.mem_range_self _ _
  · rw [hσ']; exact LinearMap.mem_range_self _ _
  · rw [singularChainBoundary_singularChainPush, hw, map_sub]
  · rw [singularChainBoundary_singularChainPush, hv, map_sub, hσ, hσ']

/-- **Curves for a basis.**  Every basis of the first homology of a copy `X` of a compact surface
of `ℝ³` with boundary is given by smooth closed curves of the surface, whose classes are also a
basis of the abelianised fundamental group. -/
theorem exists_basis_curves {F C : Set (EuclideanSpace ℝ (Fin 3))} (hC : IsClosed C)
    (hint : ∀ p ∈ F \ C, IsSurfaceAt F p) {g n : ℕ} (hType : Surface.IsOfType F g n 0)
    (hplanar : ∀ p : F, Surface.IsPlanarAt p → (p : EuclideanSpace ℝ (Fin 3)) ∉ C) (h : F ≃ₜ X)
    {r : ℕ} (d : Module.Basis (Fin r) ℤ
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
        (TopCat.of X))) :
    ∃ (x₀ : F) (a : Fin r → C(Circle, F))
      (b : Module.Basis (Fin r) ℤ (Additive (Abelianization (FundamentalGroup F x₀)))),
      (∀ i, ContDiff ℝ ∞ fun s : ℝ => (a i (Circle.exp s) : EuclideanSpace ℝ (Fin 3))) ∧
      (∀ i, ∃ γ : FundamentalGroup F x₀, FundamentalGroup.RepresentsLoop γ (a i) ∧
        b i = Additive.ofMul (Abelianization.of γ)) ∧
      ∀ i, curveClass ((h : C(F, X)).comp (a i)) = d i := by
  have : PathConnectedSpace F := hType.pathConnectedSpace
  obtain ⟨x₀⟩ := (inferInstance : Nonempty F)
  let H := (singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))
  let j : H.obj (TopCat.of F) ≅ H.obj (TopCat.of X) := H.mapIso (TopCat.isoOfHomeo h)
  let η := Hurewicz.hurewiczAddEquiv (coeffEquiv.{0} ℤ) x₀
  let e : H.obj (TopCat.of X) ≃+ Additive (Abelianization (FundamentalGroup F x₀)) :=
    j.toLinearEquiv.symm.toAddEquiv.trans η.symm
  let b := d.map e.toIntLinearEquiv
  have hrep : ∀ i, ∃ γ : FundamentalGroup F x₀, b i = Additive.ofMul (Abelianization.of γ) := by
    intro i
    obtain ⟨γ, hγ⟩ := QuotientGroup.mk_surjective (b i).toMul
    exact ⟨γ, congrArg Additive.ofMul hγ.symm⟩
  choose γ hγ using hrep
  choose a hsm ha using fun i =>
    exists_smooth_representsLoop_surface hC hint hType hplanar (γ i)
  refine ⟨x₀, a, b, hsm, fun i => ⟨γ i, ha i, hγ i⟩, fun i => ?_⟩
  have h1 : curveClass (a i) = j.toLinearEquiv.symm (d i) := by
    rw [curveClass_eq_hurewicz (ha i), ← hγ i]
    exact η.apply_symm_apply _
  rw [← homologyMap_curveClass, h1]
  exact j.toLinearEquiv.apply_symm_apply (d i)

end StandardForms.Blanchfield
