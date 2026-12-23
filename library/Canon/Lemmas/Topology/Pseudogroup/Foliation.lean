/-
Atlases and charts of manifolds modelled on a pseudogroup, and of foliations.
-/
import Canon.Topology.Pseudogroup.Foliation
import Mathlib.Topology.Algebra.ConstMulAction

/-!
# Atlases and charts of foliations

* `Topology.Pseudogroup.Atlas.compatible_equivalence`: compatibility of atlases is an
  equivalence relation.
* `Topology.Pseudogroup.Manifold.symm_trans_mem`: the transition map between two charts of a
  structure belongs to the pseudogroup.
* `Topology.Pseudogroup.Foliation.product`: the product foliation of `E × N`, with some of its
  charts.
* `Topology.Pseudogroup.Foliation.exists_eventually_snd_eq_smul`: for the pseudogroup of the
  restrictions of a group, the transverse maps of two charts of a foliation differ near each
  point by an element of the group.
* `Topology.Pseudogroup.Foliation.exists_eventually_eq_smul_of_mem_charts_toManifold`: a map
  that near each point is the transverse map of each chart of an atlas followed by an element
  of the group is so for every chart of the foliation.
-/

namespace Topology.Pseudogroup

open Topology Set Filter OpenPartialHomeomorph

section Atlas

variable {H : Type*} [TopologicalSpace H] {X : Type*} [TopologicalSpace X] {G : Pseudogroup H}

/-- Locality in pointwise form: a homeomorphism between open subsets belongs to a pseudogroup as
soon as every point of its domain has an open neighbourhood to which its restriction belongs. -/
theorem mem_of_forall_exists_restr_mem (G : Pseudogroup H) (g : OpenPartialHomeomorph H H)
    (h : ∀ x ∈ g.source, ∃ s : Set H, IsOpen s ∧ x ∈ s ∧ g.restr s ∈ G) : g ∈ G := by
  refine G.locality g {U | IsOpen U ∧ U ⊆ g.source ∧ g.restr U ∈ G} (fun U hU => hU.1)
    (Subset.antisymm (fun x hx => ?_) (sUnion_subset fun U hU => hU.2.1)) fun U hU => hU.2.2
  obtain ⟨s, hs, hxs, hgs⟩ := h x hx
  exact ⟨g.source ∩ s, ⟨g.open_source.inter hs, inter_subset_left,
    by rwa [g.restr_source_inter]⟩, hx, hxs⟩

/-- If the atlas `B` is compatible with the atlases `A` and `C`, the transition map from a chart
of `A` to a chart of `C` belongs to the pseudogroup: near each point it passes through a chart
of `B`. -/
theorem Atlas.Compatible.symm_trans_mem {A B C : G.Atlas X} (hAB : A.Compatible B)
    (hBC : B.Compatible C) {φ ψ : OpenPartialHomeomorph X H} (hφ : φ ∈ A.charts)
    (hψ : ψ ∈ C.charts) : φ.symm.trans ψ ∈ G := by
  refine mem_of_forall_exists_restr_mem G _ fun x hx => ?_
  obtain ⟨f, hf, hxf⟩ := B.2.1 (φ.symm x)
  have hs : IsOpen (φ.target ∩ φ.symm ⁻¹' f.source) :=
    φ.isOpen_inter_preimage_symm f.open_source
  refine ⟨_, hs, ⟨hx.1, hxf⟩, G.eqOnSource _
    (G.comp _ (hBC f (Or.inl hf) ψ (Or.inr hψ)) _ (hAB φ (Or.inl hφ) f (Or.inr hf))) _
    (show EqOnSource _ _ from ⟨?_, fun y hy => ?_⟩)⟩
  · ext y
    rw [restr_source' _ _ hs]
    simp only [trans_source, symm_source, mem_inter_iff, mem_preimage, coe_trans,
      Function.comp_apply]
    constructor
    · rintro ⟨⟨hy1, hy2⟩, -, hy3⟩
      exact ⟨⟨hy1, hy3⟩, f.map_source hy3, by rwa [f.left_inv hy3]⟩
    · rintro ⟨⟨hy1, hy3⟩, -, hy2⟩
      exact ⟨⟨hy1, by rwa [f.left_inv hy3] at hy2⟩, hy1, hy3⟩
  · rw [restr_source' _ _ hs] at hy
    simp only [restr_apply, coe_trans, Function.comp_apply, f.left_inv hy.2.2]

/-- Compatibility is an equivalence relation on the atlases of a space. -/
theorem Atlas.compatible_equivalence (G : Pseudogroup H) (X : Type*) [TopologicalSpace X] :
    Equivalence (Atlas.Compatible (G := G) (X := X)) where
  refl A := fun φ hφ ψ hψ =>
    A.2.2 φ (show φ ∈ A.charts by simpa using hφ) ψ (show ψ ∈ A.charts by simpa using hψ)
  symm h := fun φ hφ ψ hψ => h φ (Or.symm hφ) ψ (Or.symm hψ)
  trans {A B C} hAB hBC := by
    rintro φ (hφ | hφ) ψ (hψ | hψ)
    · exact A.2.2 φ hφ ψ hψ
    · exact hAB.symm_trans_mem hBC hφ hψ
    · exact G.eqOnSource _ (G.symm _ (hAB.symm_trans_mem hBC hψ hφ)) _ (Setoid.refl _)
    · exact C.2.2 φ hφ ψ hψ

/-- Every point lies in the domain of a chart of the structure. -/
theorem Manifold.exists_mem_charts (F : G.Manifold X) (x : X) : ∃ φ ∈ F.charts, x ∈ φ.source := by
  obtain ⟨A, hA⟩ := Quot.exists_rep F.atlasClass
  obtain ⟨φ, hφ, hx⟩ := A.2.1 x
  exact ⟨φ, ⟨A, hA, hφ⟩, hx⟩

/-- The transition map between two charts of a structure, which may belong to different atlases
of its class, belongs to the pseudogroup. -/
theorem Manifold.symm_trans_mem (F : G.Manifold X) {φ ψ : OpenPartialHomeomorph X H}
    (hφ : φ ∈ F.charts) (hψ : ψ ∈ F.charts) : φ.symm.trans ψ ∈ G := by
  obtain ⟨A, hA, hφ⟩ := hφ
  obtain ⟨B, hB, hψ⟩ := hψ
  have h : A.Compatible B :=
    (Atlas.compatible_equivalence G X).eqvGen_iff.1 (Quot.eqvGen_exact (hA.trans hB.symm))
  exact h φ (Or.inl hφ) ψ (Or.inr hψ)

/-- The charts of an atlas are charts of the structure that the atlas defines. -/
theorem Atlas.charts_subset_charts_toManifold [T2Space X] [SecondCountableTopology X]
    (A : G.Atlas X) : A.charts ⊆ A.toManifold.charts :=
  fun _ hφ => ⟨A, rfl, hφ⟩

/-- The charts of the structure that an atlas defines are the charts of the atlases that are
compatible with it. -/
theorem Atlas.mem_charts_toManifold_iff [T2Space X] [SecondCountableTopology X] (A : G.Atlas X)
    (φ : OpenPartialHomeomorph X H) :
    φ ∈ A.toManifold.charts ↔ ∃ B : G.Atlas X, B.Compatible A ∧ φ ∈ B.charts :=
  exists_congr fun _ => and_congr_left fun _ =>
    ⟨fun h => (Atlas.compatible_equivalence G X).eqvGen_iff.1 (Quot.eqvGen_exact h),
      fun h => Quot.sound h⟩

end Atlas

section Product

variable {N : Type*} [TopologicalSpace N] {E : Type*} [TopologicalSpace E]

/-- The identity of `E × N` belongs to the pseudogroup on the product when the identity of `N`
belongs to `H`. -/
theorem refl_mem_foliated {H : Pseudogroup N} (h : OpenPartialHomeomorph.refl N ∈ H) :
    OpenPartialHomeomorph.refl (E × N) ∈ foliated E H :=
  fun _ _ => ⟨_, h, mem_univ _, Eventually.of_forall fun _ => rfl⟩

/-- The product foliation of `E × N` by the slices `E × {y}`, for a pseudogroup on `N` that
contains the identity of `N`: its atlas has the identity as its one chart. -/
def Foliation.product (E : Type*) [TopologicalSpace E] (H : Pseudogroup N)
    (h : OpenPartialHomeomorph.refl N ∈ H) [T2Space (E × N)]
    [SecondCountableTopology (E × N)] : Foliation E H (E × N) :=
  Atlas.toManifold ⟨{OpenPartialHomeomorph.refl (E × N)}, fun x => ⟨_, rfl, mem_univ x⟩, by
    rintro _ rfl _ rfl
    rw [refl_symm, refl_trans]
    exact refl_mem_foliated h⟩

/-- A set of homeomorphisms between open subsets of `E × N` that contains the identity, and
whose transition maps belong to the pseudogroup on the product, consists of charts of the
product foliation. -/
theorem Foliation.mem_charts_product (H : Pseudogroup N) (h : OpenPartialHomeomorph.refl N ∈ H)
    [T2Space (E × N)] [SecondCountableTopology (E × N)]
    {S : Set (OpenPartialHomeomorph (E × N) (E × N))}
    (hrefl : OpenPartialHomeomorph.refl (E × N) ∈ S)
    (hS : ∀ φ ∈ S, ∀ ψ ∈ S, φ.symm.trans ψ ∈ foliated E H)
    {φ : OpenPartialHomeomorph (E × N) (E × N)} (hφ : φ ∈ S) :
    φ ∈ (Foliation.product E H h).charts := by
  refine (Atlas.mem_charts_toManifold_iff _ _).2
    ⟨⟨S, fun x => ⟨_, hrefl, mem_univ x⟩, hS⟩, ?_, hφ⟩
  rintro χ (hχ | rfl) ψ (hψ | rfl)
  · exact hS χ hχ ψ hψ
  · exact hS χ hχ _ hrefl
  · exact hS _ hrefl ψ hψ
  · exact hS _ hrefl _ hrefl

/-- The identity is a chart of the product foliation. -/
theorem Foliation.refl_mem_charts_product (H : Pseudogroup N)
    (h : OpenPartialHomeomorph.refl N ∈ H) [T2Space (E × N)]
    [SecondCountableTopology (E × N)] :
    OpenPartialHomeomorph.refl (E × N) ∈ (Foliation.product E H h).charts :=
  Atlas.charts_subset_charts_toManifold _ rfl

/-- The identity restricted to an open set is a chart of the product foliation. -/
theorem Foliation.restrOpen_refl_mem_charts_product (H : Pseudogroup N)
    (h : OpenPartialHomeomorph.refl N ∈ H) [T2Space (E × N)]
    [SecondCountableTopology (E × N)] {W : Set (E × N)} (hW : IsOpen W) :
    (OpenPartialHomeomorph.refl (E × N)).restrOpen W hW ∈ (Foliation.product E H h).charts := by
  refine Foliation.mem_charts_product H h
    (S := {OpenPartialHomeomorph.refl (E × N), (OpenPartialHomeomorph.refl (E × N)).restrOpen W hW})
    (Or.inl rfl) ?_ (Or.inr rfl)
  rintro φ (rfl | rfl) ψ (rfl | rfl) <;>
    exact fun _ _ => ⟨_, h, mem_univ _, Eventually.of_forall fun _ => rfl⟩

end Product

section Restrictions

variable {J N E M M' : Type*} [Group J] [TopologicalSpace N] [MulAction J N] [TopologicalSpace E]
  [TopologicalSpace M] [TopologicalSpace M']

/-- The identity of `N` is the restriction of the unit of the group to the whole space. -/
theorem refl_mem_restrictions : OpenPartialHomeomorph.refl N ∈ restrictions J N :=
  fun _ _ => ⟨1, Eventually.of_forall fun y' => (one_smul J y').symm⟩

/-- When the group acts by homeomorphisms, the map `(x, y) ↦ (x, g • y)` is a chart of the
product foliation of `E × N`, for each element `g` of the group. -/
theorem Foliation.prodCongr_smul_mem_charts_product [ContinuousConstSMul J N] [T2Space (E × N)]
    [SecondCountableTopology (E × N)] (g : J) :
    ((Homeomorph.refl E).prodCongr (Homeomorph.smul g)).toOpenPartialHomeomorph ∈
      (Foliation.product E (restrictions J N) refl_mem_restrictions).charts := by
  have hmem : ∀ k : J, (Homeomorph.smul k).toOpenPartialHomeomorph ∈ restrictions J N :=
    fun k _ _ => ⟨k, Eventually.of_forall fun _ => rfl⟩
  refine Foliation.mem_charts_product _ _ (S := {OpenPartialHomeomorph.refl (E × N),
    ((Homeomorph.refl E).prodCongr (Homeomorph.smul g)).toOpenPartialHomeomorph})
    (Or.inl rfl) ?_ (Or.inr rfl)
  rintro φ (rfl | rfl) ψ (rfl | rfl)
  · exact fun _ _ => ⟨_, hmem 1, mem_univ _, Eventually.of_forall fun q => (one_smul J q.2).symm⟩
  · exact fun _ _ => ⟨_, hmem g, mem_univ _, Eventually.of_forall fun _ => rfl⟩
  · exact fun _ _ => ⟨_, hmem g⁻¹, mem_univ _, Eventually.of_forall fun _ => rfl⟩
  · exact fun _ _ => ⟨_, hmem 1, mem_univ _, Eventually.of_forall fun q =>
      (smul_inv_smul g q.2).trans (one_smul J q.2).symm⟩

/-- Where two charts of a foliation whose transverse pseudogroup is that of the restrictions of
a group overlap, their transverse maps differ near each point by an element of the group. -/
theorem Foliation.exists_eventually_snd_eq_smul (F : Foliation E (restrictions J N) M)
    {φ ψ : OpenPartialHomeomorph M (E × N)} (hφ : φ ∈ F.charts) (hψ : ψ ∈ F.charts) {x : M}
    (hx : x ∈ φ.source ∩ ψ.source) : ∃ g : J, ∀ᶠ y in 𝓝 x, (ψ y).2 = g • (φ y).2 := by
  have hz : φ x ∈ (φ.symm.trans ψ).source := by
    rw [trans_source, symm_source]
    exact ⟨φ.map_source hx.1, by rw [mem_preimage, φ.left_inv hx.1]; exact hx.2⟩
  obtain ⟨h, hh, hzh, e⟩ := F.symm_trans_mem hφ hψ (φ x) hz
  obtain ⟨g, eg⟩ := hh (φ x).2 hzh
  refine ⟨g, ?_⟩
  filter_upwards [(φ.continuousAt hx.1).eventually e,
    (continuous_snd.continuousAt.comp (φ.continuousAt hx.1)).eventually eg,
    φ.open_source.mem_nhds hx.1] with y hy hy' hy''
  have h1 : h (φ y).2 = g • (φ y).2 := hy'
  rw [← h1, ← hy, coe_trans, Function.comp_apply, φ.left_inv hy'']

/-- A map that, near each point, is the transverse map of each chart of an atlas followed by an
element of the group is so for every chart of the foliation that the atlas defines. -/
theorem Foliation.exists_eventually_eq_smul_of_mem_charts_toManifold [T2Space M]
    [SecondCountableTopology M] (A : (foliated E (restrictions J N)).Atlas M) {p : M' → M}
    (hp : Continuous p) {D : M' → N}
    (h : ∀ e : M', ∀ φ ∈ A.charts, p e ∈ φ.source →
      ∃ g : J, ∀ᶠ e' in 𝓝 e, D e' = g • (φ (p e')).2)
    (e : M') {χ : OpenPartialHomeomorph M (E × N)}
    (hχ : χ ∈ Manifold.charts (Atlas.toManifold A)) (he : p e ∈ χ.source) :
    ∃ g : J, ∀ᶠ e' in 𝓝 e, D e' = g • (χ (p e')).2 := by
  obtain ⟨φ, hφ, heφ⟩ := A.2.1 (p e)
  obtain ⟨g, hg⟩ := h e φ hφ heφ
  obtain ⟨k, hk⟩ := Foliation.exists_eventually_snd_eq_smul (Atlas.toManifold A)
    (A.charts_subset_charts_toManifold hφ) hχ ⟨heφ, he⟩
  refine ⟨g * k⁻¹, ?_⟩
  filter_upwards [hg, hp.continuousAt.eventually hk] with e' he' he''
  rw [he', he'', mul_smul, inv_smul_smul]

/-- For the product foliation of `E × N`, a map that near each point is the second coordinate
of a continuous map `p` followed by an element of the group is, near each point, the transverse
map of each chart after `p`, followed by an element of the group. -/
theorem Foliation.exists_eventually_eq_smul_of_mem_charts_product [T2Space (E × N)]
    [SecondCountableTopology (E × N)] {p : M' → E × N} (hp : Continuous p) {D : M' → N}
    (h : ∀ e : M', ∃ g : J, ∀ᶠ e' in 𝓝 e, D e' = g • (p e').2) (e : M')
    {χ : OpenPartialHomeomorph (E × N) (E × N)}
    (hχ : χ ∈ (Foliation.product E (restrictions J N) refl_mem_restrictions).charts)
    (he : p e ∈ χ.source) : ∃ g : J, ∀ᶠ e' in 𝓝 e, D e' = g • (χ (p e')).2 :=
  Foliation.exists_eventually_eq_smul_of_mem_charts_toManifold _ hp
    (fun e φ hφ _ => by
      rw [mem_singleton_iff.1 hφ]
      exact h e) e hχ he

end Restrictions

end Topology.Pseudogroup
