/-
Spaces on which every local cocycle has a potential.
-/
import Canon.Lemmas.Covering.LocalCocycle
import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.Topology.Covering.Quotient
import Mathlib.Topology.Homotopy.Lifting

/-!
# Spaces without coverings of a given group

A space has potentials for a group `G` when every local cocycle with values in `G` is the
difference of a function.  This says that every regular covering with the group `G` has a section.
It holds for simply connected spaces, passes to open and closed subspaces and fails for a base of
a covering with connected total space and nontrivial group.

## Main definitions and results

* `NormalSurfaces.IsPotential`, `NormalSurfaces.HasPotentials`.
* `NormalSurfaces.hasPotentials_of_simplyConnectedSpace`,
  `NormalSurfaces.hasPotentials_of_forall_component`, `NormalSurfaces.HasPotentials.of_clopen`.
* `NormalSurfaces.hasPotentials_of_forall_exists_section`,
  `NormalSurfaces.HasPotentials.exists_section`, `NormalSurfaces.not_hasPotentials_of_covering`.

This file contains lemmas and auxiliary definitions only.
-/

open Filter Topology Set IsLocalCocycle

namespace NormalSurfaces

variable {X : Type*} [TopologicalSpace X] {G : Type*} [Group G]

/-- `k` is a potential of the cocycle `φ`. -/
def IsPotential (φ : X → X → G) (k : X → G) : Prop :=
  ∀ x, ∀ᶠ y in 𝓝 x, k y = k x * φ x y

/-- Every local cocycle with values in `G` has a potential. -/
def HasPotentials (G : Type*) [Group G] (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ φ : X → X → G, IsLocalCocycle φ → ∃ k, IsPotential φ k

/-- The values of a continuous section of the covering of a cocycle form a potential. -/
theorem isPotential_of_section {φ : X → X → G} (hφ : IsLocalCocycle φ) (s : C(X, Total φ))
    (hs : ∀ x, (s x).point = x) : IsPotential φ fun x => (s x).value := fun x => by
  obtain ⟨U, hU, hUo, hxU⟩ := eventually_nhds_iff.1 (hφ.trans x)
  let O : Set (Total φ) := {e | e.point ∈ U ∧ e.value = (s x).value * φ x e.point}
  have hO : IsOpen O := by
    rintro ⟨y, h⟩ ⟨hy : y ∈ U, rfl : h = (s x).value * φ x y⟩
    filter_upwards [hUo.mem_nhds hy, hU y hy] with z hz hz'
    exact ⟨hz, by simp only [hz', mul_assoc]⟩
  have hmem : s x ∈ O := ⟨by rw [hs]; exact hxU, by rw [hs, hφ.self, mul_one]⟩
  filter_upwards [s.continuous.continuousAt.preimage_mem_nhds (hO.mem_nhds hmem)] with y hy
  have h2 := hy.2
  rwa [hs] at h2

/-- **A simply connected space has potentials.** -/
theorem hasPotentials_of_simplyConnectedSpace [SimplyConnectedSpace X]
    [LocallyPathConnectedSpace X] : HasPotentials G X := fun φ hφ => by
  obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
  obtain ⟨s, ⟨-, hs⟩, -⟩ := hφ.isCoveringMap.existsUnique_continuousMap_lifts
    (ContinuousMap.id X) x₀ (⟨x₀, 1⟩ : Total φ) rfl
  exact ⟨_, isPotential_of_section hφ s (congrFun hs)⟩

/-- A cocycle restricts along an open embedding. -/
theorem isLocalCocycle_comp {Y : Type*} [TopologicalSpace Y] {i : Y → X} (hi : IsOpenEmbedding i)
    {φ : X → X → G} (hφ : IsLocalCocycle φ) : IsLocalCocycle fun a b => φ (i a) (i b) := by
  refine ⟨fun a => hφ.self _, fun a => ?_⟩
  filter_upwards [hi.continuous.continuousAt.eventually (hφ.trans (i a))] with b hb
  exact hi.continuous.continuousAt.eventually hb

/-- Potentials on the components give a potential. -/
theorem hasPotentials_of_forall_component [LocallyPathConnectedSpace X]
    (h : ∀ x : X, HasPotentials G (connectedComponent x)) : HasPotentials G X := by
  intro φ hφ
  have ho : ∀ x : X, IsOpen (connectedComponent x) := fun x => isOpen_connectedComponent
  choose k hk using fun C : ConnectedComponents X =>
    h C.out (fun a b => φ a.1 b.1) (isLocalCocycle_comp (ho C.out).isOpenEmbedding_subtypeVal hφ)
  have hmem : ∀ {x : X} {C : ConnectedComponents X}, ConnectedComponents.mk x = C →
      x ∈ connectedComponent C.out := fun {x C} hC =>
    ConnectedComponents.coe_eq_coe'.1 (hC.trans (Quotient.out_eq C).symm)
  refine ⟨fun x => k (ConnectedComponents.mk x) ⟨x, hmem rfl⟩, fun x => ?_⟩
  have hx := hk (ConnectedComponents.mk x) ⟨x, hmem rfl⟩
  rw [Filter.Eventually, nhds_subtype_eq_comap, mem_comap] at hx
  obtain ⟨N, hN, hsub⟩ := hx
  filter_upwards [hN, (ho x).mem_nhds mem_connectedComponent] with y hy hy'
  have hC : ConnectedComponents.mk y = ConnectedComponents.mk x :=
    ConnectedComponents.coe_eq_coe'.2 hy'
  have key : ∀ C (hC : ConnectedComponents.mk y = C),
      k (ConnectedComponents.mk y) ⟨y, hmem rfl⟩ = k C ⟨y, hmem hC⟩ := by
    rintro C rfl
    rfl
  rw [key _ hC]
  exact hsub (show (⟨y, hmem hC⟩ : connectedComponent _) ∈ _ from hy)

/-- **Open and closed subspaces inherit potentials.** -/
theorem HasPotentials.of_clopen {Y : Type*} [TopologicalSpace Y] (h : HasPotentials G X)
    {i : Y → X} (hi : IsOpenEmbedding i) (hc : IsClosed (range i)) : HasPotentials G Y := by
  classical
  intro φ hφ
  rcases isEmpty_or_nonempty Y with hY | hY
  · exact ⟨fun _ => 1, isEmptyElim⟩
  let ψ : X → X → G := fun a b =>
    if a ∈ range i ∧ b ∈ range i then φ (Function.invFun i a) (Function.invFun i b) else 1
  have hinv : ∀ a, Function.invFun i (i a) = a := Function.leftInverse_invFun hi.injective
  have hψi : ∀ a b, ψ (i a) (i b) = φ a b := fun a b => by simp [ψ, hinv]
  have hψ : IsLocalCocycle ψ := by
    refine ⟨fun a => ?_, fun a => ?_⟩
    · by_cases ha : a ∈ range i <;> simp [ψ, hφ.self]
    by_cases ha : a ∈ range i
    · obtain ⟨a, rfl⟩ := ha
      rw [← hi.map_nhds_eq, eventually_map]
      filter_upwards [hφ.trans a] with b hb
      rw [← hi.map_nhds_eq, eventually_map]
      filter_upwards [hb] with c hc'
      simp only [hψi, hc']
    · filter_upwards [hc.isOpen_compl.mem_nhds ha] with b hb
      filter_upwards [hc.isOpen_compl.mem_nhds hb] with c hc'
      have hb' : b ∉ range i := hb
      simp only [ψ, if_neg (fun h : a ∈ range i ∧ _ => ha h.1),
        if_neg (fun h : b ∈ range i ∧ _ => hb' h.1), mul_one]
  obtain ⟨k, hk⟩ := h ψ hψ
  refine ⟨k ∘ i, fun a => ?_⟩
  filter_upwards [hi.continuous.continuousAt.eventually (hk (i a))] with b hb
  simpa [hψi] using hb

/-- A space homeomorphic to one with potentials has potentials. -/
theorem HasPotentials.of_homeomorph {Y : Type*} [TopologicalSpace Y] (h : HasPotentials G X)
    (e : Y ≃ₜ X) : HasPotentials G Y :=
  h.of_clopen e.isOpenEmbedding (by simp [e.surjective.range_eq])

/-- Left multiplication makes the total space of a cocycle a covering with the group. -/
theorem isQuotientCoveringMap_point {φ : X → X → G} (hφ : IsLocalCocycle φ) :
    letI : MulAction G (Total φ) :=
      { smul := fun g e => ⟨e.point, g * e.value⟩
        one_smul := fun _ => Total.ext rfl (one_mul _)
        mul_smul := fun _ _ _ => Total.ext rfl (mul_assoc _ _ _) }
    IsQuotientCoveringMap (Total.point : Total φ → X) G := by
  let : MulAction G (Total φ) :=
    { smul := fun g e => ⟨e.point, g * e.value⟩
      one_smul := fun _ => Total.ext rfl (one_mul _)
      mul_smul := fun _ _ _ => Total.ext rfl (mul_assoc _ _ _) }
  refine (isQuotientCoveringMap_iff_isCoveringMap_and _ _).2
    ⟨hφ.isCoveringMap, fun x => ⟨⟨x, 1⟩, rfl⟩, ⟨fun g => continuous_mul_left g⟩,
      isCancelSMul_iff_eq_one_of_smul_eq.2 fun g e h => mul_eq_right.1 (congrArg Total.value h),
      fun {e₁ e₂} => ⟨fun h => ⟨e₁.value * e₂.value⁻¹, ?_⟩, ?_⟩⟩
  · exact Total.ext h.symm (inv_mul_cancel_right _ _)
  · rintro ⟨g, hg⟩
    exact (congrArg Total.point hg).symm

universe u v w

/-- **A space over which the coverings with the group have sections has potentials.** -/
theorem hasPotentials_of_forall_exists_section {X : Type u} [TopologicalSpace X] {G : Type v}
    [Group G]
    (h : ∀ (E : Type (max u v)) [TopologicalSpace E] [MulAction G E] (p : E → X),
      IsQuotientCoveringMap p G → ∃ s : C(X, E), ∀ x, p (s x) = x) :
    HasPotentials G X := fun φ hφ => by
  let _ : MulAction G (Total φ) :=
    { smul := fun g e => ⟨e.point, g * e.value⟩
      one_smul := fun _ => Total.ext rfl (one_mul _)
      mul_smul := fun _ _ _ => Total.ext rfl (mul_assoc _ _ _) }
  obtain ⟨s, hs⟩ := h (Total φ) _ (isQuotientCoveringMap_point hφ)
  exact ⟨_, isPotential_of_section hφ s hs⟩

/-- **Over a space with potentials a covering with the group has a section.** -/
theorem HasPotentials.exists_section (h : HasPotentials G X) {E : Type*} [TopologicalSpace E]
    [MulAction G E] {p : E → X} (hp : IsQuotientCoveringMap p G) :
    ∃ s : C(X, E), ∀ x, p (s x) = x := by
  classical
  have := hp.toContinuousConstSMul
  have hcancel := hp.isCancelSMul
  have hloc := hp.isCoveringMap.isLocalHomeomorph
  choose f hf hpf using hloc
  set σ := Function.surjInv hp.surjective with hσdef
  have hσ : ∀ x, p (σ x) = x := Function.surjInv_eq hp.surjective
  have hT : ∀ x, x ∈ (f (σ x)).target := fun x => by
    have := (f (σ x)).map_source (hf (σ x))
    rwa [← hpf, hσ] at this
  have hsec : ∀ x, ∀ y ∈ (f (σ x)).target, p ((f (σ x)).symm y) = y := fun x y hy =>
    (congrFun (hpf (σ x)) _).trans ((f (σ x)).right_inv hy)
  have hsx : ∀ x, (f (σ x)).symm x = σ x := fun x => by
    have := (f (σ x)).left_inv (hf (σ x))
    rwa [← hpf, hσ] at this
  choose a ha using fun x y => show ∃ a : G, y ∈ (f (σ x)).target →
      a • σ y = (f (σ x)).symm y from by
    by_cases hy : y ∈ (f (σ x)).target
    · obtain ⟨a, ha⟩ := hp.apply_eq_iff_mem_orbit.1 ((hsec x y hy).trans (hσ y).symm)
      exact ⟨a, fun _ => ha⟩
    · exact ⟨1, fun h => absurd h hy⟩
  have hφ : IsLocalCocycle a := by
    refine ⟨fun x => hcancel.right_cancel _ _ (σ x) ((ha x x (hT x)).trans
      ((hsx x).trans (one_smul G _).symm)), fun x => ?_⟩
    filter_upwards [(f (σ x)).open_target.mem_nhds (hT x)] with y hy
    set e := (f (σ x)).symm y with he
    have h1 : ContinuousAt (f (σ x)).symm y := (f (σ x)).continuousAt_symm hy
    have h2 : ContinuousAt (fun z => a x y • (f (σ y)).symm z) y :=
      ((f (σ y)).continuousAt_symm (hT y)).const_smul (a x y)
    filter_upwards [(f (σ x)).open_target.mem_nhds hy, (f (σ y)).open_target.mem_nhds (hT y),
      h1.preimage_mem_nhds ((f e).open_source.mem_nhds (hf e)),
      h2.preimage_mem_nhds ((f e).open_source.mem_nhds (by
        show a x y • (f (σ y)).symm y ∈ (f e).source
        rw [hsx y, ha x y hy]
        exact hf e))] with z hz hz' hze hze'
    refine hcancel.right_cancel _ _ (σ z) ?_
    rw [ha x z hz, mul_smul, ha y z hz']
    refine (f e).injOn hze hze' ?_
    rw [← hpf, hp.map_smul, hsec x z hz, hsec y z hz']
  obtain ⟨k, hk⟩ := h a hφ
  refine ⟨⟨fun y => k y • σ y, continuous_iff_continuousAt.2 fun x => ?_⟩, fun x => by
    simp [hp.map_smul, hσ]⟩
  refine (((f (σ x)).continuousAt_symm (hT x)).const_smul (k x)).congr ?_
  filter_upwards [hk x, (f (σ x)).open_target.mem_nhds (hT x)] with y hy hy'
  simp only [Pi.smul_apply]
  rw [hy, mul_smul, ha x y hy']

/-- **No potentials under a covering with connected total space and nontrivial group.** -/
theorem not_hasPotentials_of_covering {E : Type*} [TopologicalSpace E] [MulAction G E]
    [PreconnectedSpace E] [Nonempty E] [Nontrivial G] {p : E → X}
    (hp : IsQuotientCoveringMap p G) : ¬HasPotentials G X := by
  intro h
  have := hp.toContinuousConstSMul
  obtain ⟨s, hs⟩ := h.exists_section hp
  obtain ⟨e₀⟩ := (inferInstance : Nonempty E)
  obtain ⟨b, hb⟩ := hp.apply_eq_iff_mem_orbit.1 (hs (p e₀)).symm
  have key := hp.isCoveringMap.eq_of_comp_eq (g₁ := id) (g₂ := fun e => b • s (p e))
    continuous_id ((s.continuous.comp hp.continuous).const_smul b)
    (funext fun e => by simp [hp.map_smul, hs]) e₀ hb.symm
  obtain ⟨a, ha⟩ := exists_ne (1 : G)
  refine ha (hp.isCancelSMul.right_cancel _ _ e₀ ?_)
  have h1 : a • e₀ = b • s (p (a • e₀)) := congrFun key (a • e₀)
  rw [hp.map_smul] at h1
  rw [one_smul, h1]
  exact hb

end NormalSurfaces
