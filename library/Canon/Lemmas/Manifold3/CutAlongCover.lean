/-
Cutting a covering space along the preimage of a surface.
-/
import Mathlib.Topology.Homotopy.Lifting

/-!
# Cutting a covering space along a preimage

A product neighbourhood of a set `S` lifts to a covering space: the lines over the points of `S`
lift from every point above, and components over a subset map onto its components.

## Main results

* `IsCoveringMap.exists_collar_preimage`: the lifted product neighbourhood.
* `IsCoveringMap.collar_equivariant`: it commutes with the deck transformations.
* `IsCoveringMap.image_connectedComponentIn_preimage`: a component over a set maps onto one.
-/

open Set Topology
open scoped unitInterval

namespace IsCoveringMap

variable {E M : Type*} [TopologicalSpace E] [TopologicalSpace M] {p : E → M}

/-- **A product neighbourhood lifts to a covering space**: there is one of the preimage that
covers it line by line, and it contains every point over the given one. -/
theorem exists_collar_preimage (hp : IsCoveringMap p) {S : Set M} {c : S × ℝ → M}
    (hc : IsOpenEmbedding c) (hc0 : ∀ s : S, c (s, 0) = s) :
    ∃ b : ↥(p ⁻¹' S) × ℝ → E, IsOpenEmbedding b ∧ (∀ x, b (x, 0) = x) ∧
      (∀ x t, p (b (x, t)) = c (⟨p x, x.2⟩, t)) ∧
      ∀ A : Set ℝ, b '' {q | q.2 ∈ A} = p ⁻¹' (c '' {q | q.2 ∈ A}) := by
  let φ : C(↥(p ⁻¹' S), S) := ⟨fun x => ⟨p x, x.2⟩, by
    have := hp.continuous
    fun_prop⟩
  let H : C(I × (↥(p ⁻¹' S) × ℝ), M) := ⟨fun u => c (φ u.2.1, (u.1 : ℝ) * u.2.2), by
    have := hc.continuous
    fun_prop⟩
  let f : C(↥(p ⁻¹' S) × ℝ, E) := ⟨fun u => (u.1 : E), by fun_prop⟩
  have H0 : ∀ u, H (0, u) = p (f u) := fun u => by simp [H, f, φ, hc0]
  let L := hp.liftHomotopy H f H0
  have hL : ∀ u, p (L u) = H u := congrFun (hp.liftHomotopy_lifts H f H0)
  have hL0 : ∀ u, L (0, u) = u.1 := hp.liftHomotopy_zero H f H0
  let b : ↥(p ⁻¹' S) × ℝ → E := fun u => L (1, u)
  have hb : Continuous b := L.continuous.comp (by fun_prop)
  have hpb : ∀ u, p (b u) = c (φ u.1, u.2) := fun u => by simp [b, hL, H]
  have hb0 : ∀ x, b (x, 0) = x := fun x => by
    have h := hp.const_of_comp (g := fun r : I => L (r, x, (0 : ℝ))) (by fun_prop)
      (fun r r' => by simp [hL, H]) 1 0
    exact h.trans (hL0 _)
  have hinj : Function.Injective b := fun u v huv => by
    have hpe : c (φ u.1, u.2) = c (φ v.1, v.2) := by rw [← hpb, ← hpb, huv]
    obtain ⟨hφ, ht⟩ : φ u.1 = φ v.1 ∧ u.2 = v.2 := Prod.ext_iff.1 (hc.injective hpe)
    have hpath := hp.eq_of_comp_eq (g₁ := fun r : I => L (r, u)) (g₂ := fun r : I => L (r, v))
      (by fun_prop) (by fun_prop) (funext fun r => by simp [hL, H, hφ, ht]) 1 huv
    exact Prod.ext (Subtype.ext ((hL0 u).symm.trans ((congrFun hpath 0).trans (hL0 v)))) ht
  -- the point over which a given point of the preimage of the neighbourhood lies
  have hsurj : ∀ y q, p y = c q → ∃ x, b (x, q.2) = y := by
    rintro y ⟨s, t⟩ hy
    have hγ : Continuous fun r : I => c (s, (1 - (r : ℝ)) * t) :=
      hc.continuous.comp (by fun_prop)
    let Γ := hp.liftPath ⟨_, hγ⟩ y (by simp [hy])
    have hΓ : ∀ r, p (Γ r) = c (s, (1 - (r : ℝ)) * t) :=
      congrFun (hp.liftPath_lifts ⟨_, hγ⟩ y _)
    have h1 : p (Γ 1) = s := by simp [hΓ, hc0]
    refine ⟨⟨Γ 1, by rw [mem_preimage, h1]; exact s.2⟩, ?_⟩
    have hs : φ ⟨Γ 1, by rw [mem_preimage, h1]; exact s.2⟩ = s := Subtype.ext h1
    have hpath := hp.eq_of_comp_eq
      (g₁ := fun r : I => L (σ r, (⟨Γ 1, by rw [mem_preimage, h1]; exact s.2⟩, t))) (g₂ := Γ)
      (by fun_prop) Γ.continuous (funext fun r => by simp [hL, H, hΓ, hs]) 1
      (by rw [unitInterval.symm_one]; exact hL0 _)
    have h := congrFun hpath 0
    rwa [unitInterval.symm_zero, hp.liftPath_zero] at h
  have hφ : IsLocalHomeomorph φ :=
    (hp.restrictPreimage S).isLocalHomeomorph
  have hloc : IsLocalHomeomorph b := by
    refine IsLocalHomeomorph.of_comp ?_ hp.isLocalHomeomorph hb
    rw [show p ∘ b = c ∘ Prod.map φ id from funext hpb]
    refine hc.isLocalHomeomorph.comp
      (IsLocalHomeomorph.mk _ fun u => ?_)
    obtain ⟨e, he, hφe⟩ := hφ u.1
    exact ⟨e.prod (OpenPartialHomeomorph.refl ℝ), ⟨he, mem_univ _⟩, fun v _ => by simp [hφe, Prod.map]⟩
  refine ⟨b, hloc.isOpenEmbedding_of_injective hinj, hb0, fun x t => hpb (x, t), fun A => ?_⟩
  refine Subset.antisymm (fun y ⟨u, hu, huy⟩ => ⟨(φ u.1, u.2), hu, ?_⟩)
    fun y ⟨q, hq, hqy⟩ => ?_
  · rw [← huy, hpb]
  · obtain ⟨x, hx⟩ := hsurj y q hqy.symm
    exact ⟨(x, q.2), hq, hx⟩

/-- The lifted product neighbourhood commutes with the deck transformations. -/
theorem collar_equivariant (hp : IsCoveringMap p) {S : Set M} {c : S × ℝ → M}
    {b : ↥(p ⁻¹' S) × ℝ → E} (hb : Continuous b) (hb0 : ∀ x, b (x, 0) = x)
    (hpb : ∀ x t, p (b (x, t)) = c (⟨p x, x.2⟩, t)) {g : E → E} (hg : Continuous g)
    (hpg : ∀ e, p (g e) = p e) {x y : ↥(p ⁻¹' S)} (hy : (y : E) = g x) (t : ℝ) :
    g (b (x, t)) = b (y, t) := by
  refine congrFun (hp.eq_of_comp_eq (g₁ := fun t => g (b (x, t))) (g₂ := fun t => b (y, t))
    (by fun_prop) (by fun_prop) (funext fun t => ?_) 0 (by simp [hb0, hy])) t
  simp only [Function.comp_apply, hpg, hpb]
  exact congrArg (fun s => c (s, t)) (Subtype.ext (by simp [hy, hpg]))

/-- A component of the preimage of a locally path connected set maps onto a component of it. -/
theorem image_connectedComponentIn_preimage (hp : IsCoveringMap p) {A : Set M}
    [LocallyPathConnectedSpace A] {e : E} (he : p e ∈ A) :
    p '' connectedComponentIn (p ⁻¹' A) e = connectedComponentIn A (p e) := by
  refine Subset.antisymm ((isPreconnected_connectedComponentIn.image p
    hp.continuous.continuousOn).subset_connectedComponentIn
    ⟨e, mem_connectedComponentIn he, rfl⟩ ?_) fun y hy => ?_
  · exact (image_mono (connectedComponentIn_subset _ _)).trans (image_preimage_subset p A)
  rw [connectedComponentIn_eq_image he] at hy
  obtain ⟨y, hy, rfl⟩ := hy
  rw [← pathComponent_eq_connectedComponent] at hy
  obtain ⟨γ⟩ := hy
  let γ' : C(I, M) := ⟨fun r => (γ r : M), by fun_prop⟩
  let Γ := hp.liftPath γ' e (congrArg Subtype.val γ.source)
  have hΓ : ∀ r, p (Γ r) = γ r := congrFun (hp.liftPath_lifts γ' e _)
  exact ⟨Γ 1, (isPreconnected_range Γ.continuous).subset_connectedComponentIn
    ⟨0, hp.liftPath_zero γ' e _⟩
    (range_subset_iff.2 fun r => by rw [mem_preimage, hΓ]; exact (γ r).2) ⟨1, rfl⟩,
    by rw [hΓ, γ.target]⟩

end IsCoveringMap
