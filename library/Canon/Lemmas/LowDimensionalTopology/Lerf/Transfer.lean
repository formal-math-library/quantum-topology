/-
The dichotomy between quasiconvex and fibre subgroups in commensurable groups.
-/
import Canon.Lemmas.LowDimensionalTopology.Lerf.CoreFinite
import Canon.Lemmas.GroupTheory.Quasiconvex.MalnormalCore
import Canon.Lemmas.GroupTheory.Quasiconvex.Separable
import Canon.Lemmas.Hyperbolic.VirtualProperties.WordHyperbolic.SvarcMilnor
import Mathlib.GroupTheory.Schreier

/-!
# Passing the dichotomy along subgroups of finite index

Let a group act properly and coboundedly on a hyperbolic geodesic space.  The statement that every
finitely generated subgroup is quasiconvex or contains with finite index the kernel of a character
of a subgroup of finite index passes between the group and its subgroups of finite index, for in
both groups quasiconvexity means that segments between points of the orbit of the subgroup stay
near that orbit.

## Main definitions

* `LowDimensionalTopology.HasKernelDichotomy`

## Main results

* `LowDimensionalTopology.isQuasiconvex_of_finiteIndex`
* `LowDimensionalTopology.HasKernelDichotomy.of_finiteIndex_range`
* `LowDimensionalTopology.HasKernelDichotomy.comap_finiteIndex_range`
-/

open Set

namespace LowDimensionalTopology

/-- Every finitely generated subgroup that is not quasiconvex for a finite generating set
contains with finite index the kernel of a character of a subgroup of finite index. -/
def HasKernelDichotomy (G : Type*) [Group G] : Prop :=
  ∀ (T : Set G) (H : Subgroup G), T.Finite → Subgroup.closure T = ⊤ → H.FG →
    ¬ H.IsQuasiconvex T →
    ∃ (K : Subgroup G) (f : K →* Multiplicative ℤ), K.FiniteIndex ∧
      f.ker.map K.subtype ≤ H ∧ (f.ker.map K.subtype).IsFiniteRelIndex H

variable {G B X : Type*} [Group G] [Group B] [PseudoMetricSpace X] {φ : G →* (X ≃ᵢ X)} {o : X}
  {δ : ℝ} {ι : B →* G}

/-- A subgroup of finite index acts coboundedly when the group does. -/
theorem exists_dist_le_of_finiteIndex_range (hι : ι.range.FiniteIndex) {D₀ : ℝ}
    (hD₀ : ∀ x : X, ∃ g : G, dist x (φ g o) ≤ D₀) :
    ∃ D : ℝ, ∀ x : X, ∃ b : B, dist x (φ (ι b) o) ≤ D := by
  have : Finite (G ⧸ ι.range) := Subgroup.finite_quotient_of_finiteIndex
  obtain ⟨E, hE⟩ := (finite_range fun q : G ⧸ ι.range => dist o (φ q.out o)).bddAbove
  refine ⟨D₀ + E, fun x => ?_⟩
  obtain ⟨g, hg⟩ := hD₀ x
  obtain ⟨⟨_, b, rfl⟩, hh⟩ := QuotientGroup.mk_out_eq_mul ι.range g⁻¹
  refine ⟨b, (dist_triangle _ (φ g o) _).trans (add_le_add hg ?_)⟩
  have hr : ι b = g * ((g⁻¹ : G) : G ⧸ ι.range).out := by rw [hh, mul_inv_cancel_left]
  rw [hr, map_mul, IsometryEquiv.mul_apply, IsometryEquiv.dist_eq]
  exact hE ⟨_, rfl⟩

variable
  (hδ : ∀ x y z w : X, dist x z + dist y w ≤
    max (dist x y + dist z w) (dist x w + dist y z) + δ)
  (hδ0 : 0 ≤ δ)
  (hseg : ∀ a b : X, ∃ g : ℝ → X, g 0 = a ∧ g (dist a b) = b ∧
    ∀ s ∈ Icc 0 (dist a b), ∀ t ∈ Icc 0 (dist a b), dist (g s) (g t) = |s - t|)
  {D₀ : ℝ} (hD₀ : ∀ x : X, ∃ g : G, dist x (φ g o) ≤ D₀)
  (hfin : ∀ r : ℝ, {g : G | dist o (φ g o) ≤ r}.Finite)
  (hι : Function.Injective ι) (hB : ι.range.FiniteIndex)

include hδ hδ0 hseg hD₀ hfin hι hB in
/-- The image of a quasiconvex subgroup of a subgroup of finite index is quasiconvex. -/
theorem isQuasiconvex_map_iff {S : Set B} (hS : S.Finite) (hSgen : Subgroup.closure S = ⊤)
    {T : Set G} (hT : T.Finite) (hTgen : Subgroup.closure T = ⊤) {H : Subgroup B} :
    (H.map ι).IsQuasiconvex T ↔ H.IsQuasiconvex S := by
  obtain ⟨D, hD⟩ := exists_dist_le_of_finiteIndex_range hB hD₀
  have hfinB : ∀ r : ℝ, {b : B | dist o ((φ.comp ι) b o) ≤ r}.Finite := fun r =>
    (hfin r).preimage hι.injOn
  constructor
  · intro hq
    obtain ⟨R, hR⟩ := exists_segment_near_orbit hδ hδ0 hseg hD₀ hfin hT hTgen hq
    refine Subgroup.isQuasiconvex_of_orbit (φ.comp ι) hδ hδ0 hseg hD hfinB hS hSgen (K := R) ?_
    intro a ha b hb f h0 h1 hf t ht
    obtain ⟨_, ⟨c, hc, rfl⟩, hcd⟩ := hR (ι a) ⟨a, ha, rfl⟩ (ι b) ⟨b, hb, rfl⟩ f h0 h1 hf t ht
    exact ⟨c, hc, hcd⟩
  · intro hq
    obtain ⟨R, hR⟩ := exists_segment_near_orbit (φ := φ.comp ι) hδ hδ0 hseg hD hfinB hS hSgen hq
    refine Subgroup.isQuasiconvex_of_orbit φ hδ hδ0 hseg hD₀ hfin hT hTgen (K := R) ?_
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ f h0 h1 hf t ht
    obtain ⟨c, hc, hcd⟩ := hR a ha b hb f h0 h1 hf t ht
    exact ⟨ι c, ⟨c, hc, rfl⟩, hcd⟩

include hδ hδ0 hseg hD₀ hfin in
/-- A subgroup of finite index is quasiconvex. -/
theorem isQuasiconvex_of_finiteIndex {T : Set G} (hT : T.Finite)
    (hTgen : Subgroup.closure T = ⊤) (H : Subgroup G) [hH : H.FiniteIndex] :
    H.IsQuasiconvex T := by
  obtain ⟨D, hD⟩ := exists_dist_le_of_finiteIndex_range (ι := H.subtype)
    (by rwa [Subgroup.range_subtype]) hD₀
  refine Subgroup.isQuasiconvex_of_orbit φ hδ hδ0 hseg hD₀ hfin hT hTgen (K := D) ?_
  intro a _ b _ f _ _ _ t _
  obtain ⟨c, hc⟩ := hD (f t)
  exact ⟨c, c.2, hc⟩

include hδ hδ0 hseg hD₀ hfin hι hB in
/-- The dichotomy passes up from a subgroup of finite index. -/
theorem HasKernelDichotomy.of_finiteIndex_range (h : HasKernelDichotomy B) :
    HasKernelDichotomy G := by
  intro T H hT hTgen hH hq
  have : Group.FG G := Group.fg_iff.2 ⟨T, hTgen, hT⟩
  have : Group.FG ι.range := Subgroup.fg_of_index_ne_zero _
  have : Group.FG B :=
    Group.fg_of_surjective (f := (MonoidHom.ofInjective hι).symm.toMonoidHom)
      (MonoidHom.ofInjective hι).symm.surjective
  obtain ⟨S, hSgen, hS⟩ := Group.fg_iff.1 ‹Group.FG B›
  have hidx : (ι.range ⊓ H).relIndex H ≠ 0 := by
    rw [Subgroup.inf_relIndex_right]
    exact (Subgroup.isFiniteRelIndex_of_finiteIndex (H := ι.range) (K := H)).relIndex_ne_zero
  have hmap : (H.comap ι).map ι = ι.range ⊓ H := Subgroup.map_comap_eq ι H
  have hHfg : (H.comap ι).FG := by
    have : Group.FG H := (Group.fg_iff_subgroup_fg H).2 hH
    have : ((ι.range ⊓ H).subgroupOf H).FiniteIndex := ⟨hidx⟩
    have hfg : Group.FG ((ι.range ⊓ H).subgroupOf H) := Subgroup.fg_of_index_ne_zero _
    refine (Group.fg_iff_subgroup_fg _).1 ?_
    let e := ((Subgroup.equivMapOfInjective (H.comap ι) ι hι).trans
      (MulEquiv.subgroupCongr hmap)).trans
        (Subgroup.subgroupOfEquivOfLe inf_le_right).symm
    exact Group.fg_of_surjective (f := e.symm.toMonoidHom) e.symm.surjective
  have hnq : ¬ (H.comap ι).IsQuasiconvex S := fun h' => hq <| by
    obtain ⟨k, hk⟩ := Subgroup.exists_isCentredHyperbolic_mulCayley
      (Group.isWordHyperbolic_of_orbit φ hδ hδ0 hseg hD₀ hfin) hT hTgen
    have h'' := (isQuasiconvex_map_iff hδ hδ0 hseg hD₀ hfin hι hB hS hSgen hT hTgen).2 h'
    rw [hmap] at h''
    exact h''.of_le_of_relIndex_ne_zero hTgen hk inf_le_right hidx
  obtain ⟨K, f, hK, hle, hrel⟩ := h S (H.comap ι) hS hSgen hHfg hnq
  let e := K.equivMapOfInjective ι hι
  have hker : (f.comp e.symm.toMonoidHom).ker.map (K.map ι).subtype =
      (f.ker.map K.subtype).map ι := by
    rw [← MonoidHom.comap_ker, ← Subgroup.map_equiv_eq_comap_symm' e, Subgroup.map_map,
      Subgroup.map_map]
    congr 1
  refine ⟨K.map ι, f.comp e.symm.toMonoidHom, ⟨?_⟩, ?_, ⟨?_⟩⟩
  · rw [Subgroup.index_map_of_injective (H := K) hι]
    exact mul_ne_zero hK.index_ne_zero hB.index_ne_zero
  · rw [hker, Subgroup.map_le_iff_le_comap]
    exact hle
  · rw [hker]
    refine Subgroup.relIndex_ne_zero_trans ?_ hidx
    rw [← hmap, Subgroup.relIndex_map_map_of_injective _ _ hι]
    exact hrel.relIndex_ne_zero

include hδ hδ0 hseg hD₀ hfin hι hB in
/-- The dichotomy passes down to a subgroup of finite index. -/
theorem HasKernelDichotomy.comap_finiteIndex_range (h : HasKernelDichotomy G) :
    HasKernelDichotomy B := by
  intro S H hS hSgen hH hq
  obtain ⟨T, hT, hTgen⟩ := Group.exists_finite_closure_eq_top_of_orbit φ hseg hD₀ hfin
  have hHfg : (H.map ι).FG := by
    classical
    obtain ⟨s, hs⟩ := hH
    exact ⟨s.image ι, by rw [Finset.coe_image, ← MonoidHom.map_closure, hs]⟩
  obtain ⟨K, f, hK, hle, hrel⟩ := h T (H.map ι) hT hTgen hHfg fun h' =>
    hq ((isQuasiconvex_map_iff hδ hδ0 hseg hD₀ hfin hι hB hS hSgen hT hTgen).1 h')
  let j : K.comap ι →* K := ι.subgroupComap K
  have hker : ((f.comp j).ker.map (K.comap ι).subtype).map ι = f.ker.map K.subtype := by
    refine le_antisymm ?_ fun x hx => ?_
    · rintro _ ⟨_, ⟨b, hb, rfl⟩, rfl⟩
      exact ⟨j b, hb, rfl⟩
    · obtain ⟨b, -, rfl⟩ := hle hx
      obtain ⟨k, hk, hkb⟩ := hx
      have hkb' : (k : G) = ι b := hkb
      have hbK : b ∈ K.comap ι := Subgroup.mem_comap.2 (hkb' ▸ k.2)
      have hjk : j ⟨b, hbK⟩ = k := Subtype.ext hkb'.symm
      exact ⟨b, ⟨⟨b, hbK⟩, show f (j ⟨b, hbK⟩) = 1 by rw [hjk]; exact hk, rfl⟩, rfl⟩
  refine ⟨K.comap ι, f.comp j, ⟨?_⟩, ?_, ⟨?_⟩⟩
  · rw [Subgroup.index_comap]
    exact (Subgroup.isFiniteRelIndex_of_finiteIndex (H := K) (K := ι.range)).relIndex_ne_zero
  · rw [← Subgroup.map_le_map_iff_of_injective hι, hker]
    exact hle
  · rw [← Subgroup.relIndex_map_map_of_injective _ _ hι, hker]
    exact hrel.relIndex_ne_zero

end LowDimensionalTopology
