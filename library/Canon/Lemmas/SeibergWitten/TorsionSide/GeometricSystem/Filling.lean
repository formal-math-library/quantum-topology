/-
Fillings of one end of a manifold with torus ends by an open solid torus.
-/
import Canon.Lemmas.SeibergWitten.TorsionSide.GeometricSystem.Basic
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Fillings

A filling puts an open solid torus at one end: the two open pieces meet exactly in the end, which
is the solid torus less its core.

## Main definitions

* `SeibergWitten.TorsionSide.TorusFilling`
* `SeibergWitten.TorsionSide.TorusFilling.core`: the class of the core.

## Main results

* `SeibergWitten.TorsionSide.TorusFilling.isAdmissible_comp_iff`: admissible before filling if and
  only if admissible after and non-zero on the core.
* `SeibergWitten.TorsionSide.TorusFilling.surjective_inclH`: filling a connected piece is onto on
  homology modulo torsion.
* `SeibergWitten.TorsionSide.TorusFilling.exists_homeomorph_overlap`: the overlap is a thickened
  torus.
-/

open scoped Manifold ContDiff
open Set SingularHomology

noncomputable section

namespace SeibergWitten.TorsionSide

/-- A way in which `M` is `E` with one end filled by an open solid torus. -/
structure TorusFilling (E M : TorusManifold) where
  /-- The embedding of the unfilled manifold. -/
  incl : C(E.carrier, M.carrier)
  /-- It is open. -/
  isOpenEmbedding_incl : Topology.IsOpenEmbedding incl
  /-- It is smooth, as is its inverse. -/
  isLocalDiffeomorph_incl : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ incl
  /-- It preserves orientation. -/
  preserves_incl : E.orientation.Preserves M.orientation incl
  /-- The filled end. -/
  slot : Fin E.numEnds
  /-- The other ends are those of `M`. -/
  endEquiv : {i // i ≠ slot} ≃ Fin M.numEnds
  /-- They go to the ends of `M`. -/
  incl_torusEnd : ∀ i p, incl (E.torusEnd i.1 p) = M.torusEnd (endEquiv i) p
  /-- The solid torus. -/
  solidTorus : C(Circle × ℂ, M.carrier)
  /-- It is open and embedded. -/
  isOpenEmbedding_solidTorus : Topology.IsOpenEmbedding solidTorus
  /-- It is smooth, as is its inverse. -/
  isLocalDiffeomorph_solidTorus :
    IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ solidTorus
  /-- The two pieces cover. -/
  range_union : range incl ∪ range solidTorus = univ
  /-- They meet in the filled end. -/
  range_inter : range incl ∩ range solidTorus = incl '' range (E.torusEnd slot)
  /-- That is the solid torus less its core. -/
  image_compl_core : solidTorus '' {p | p.2 ≠ 0} = range incl ∩ range solidTorus

namespace TorusFilling

variable {E M : TorusManifold} (f : TorusFilling E M)

/-- The map on homology. -/
abbrev inclH : E.H →+ M.H :=
  TorusManifold.mapH f.incl

/-- The class of the core. -/
def core : M.H :=
  TorusManifold.coreClass f.solidTorus

theorem inclH_torus (i : {i // i ≠ f.slot}) :
    f.incl.comp (E.torus i.1) = M.torus (f.endEquiv i) :=
  ContinuousMap.ext fun _ => f.incl_torusEnd i _

/-- The filled torus lies in the solid torus. -/
theorem exists_comp_solidTorus_eq :
    ∃ g : C(Torus, Circle × ℂ), f.solidTorus.comp g = f.incl.comp (E.torus f.slot) := by
  have h : ∀ q, f.incl (E.torus f.slot q) ∈ range f.solidTorus := fun q =>
    (f.range_inter.ge ⟨_, mem_range_self (q, (0 : ℝ)), rfl⟩).2
  refine ⟨⟨fun q => f.isOpenEmbedding_solidTorus.isEmbedding.toHomeomorph.symm ⟨_, h q⟩,
    f.isOpenEmbedding_solidTorus.isEmbedding.toHomeomorph.symm.continuous.comp
      ((f.incl.comp (E.torus f.slot)).continuous.subtype_mk h)⟩, ContinuousMap.ext fun q => ?_⟩
  exact congrArg Subtype.val
    (f.isOpenEmbedding_solidTorus.isEmbedding.toHomeomorph.apply_symm_apply ⟨_, h q⟩)

/-- The image of the filled torus consists of multiples of the core. -/
theorem inclH_slot_mem_zmultiples (c : integralH1 Torus) :
    f.inclH (E.classMap (integralH1.map (E.torus f.slot) c)) ∈
      AddSubgroup.zmultiples f.core := by
  obtain ⟨g, hg⟩ := f.exists_comp_solidTorus_eq
  rw [inclH, TorusManifold.mapH_classMap, ← integralH1.map_comp_apply, ← hg]
  exact TorusManifold.map_mem_zmultiples_core _ g c

/-- The core comes from the filled torus. -/
theorem exists_inclH_slot_eq_core :
    ∃ c : integralH1 Torus,
      f.inclH (E.classMap (integralH1.map (E.torus f.slot) c)) = f.core := by
  let push : C(Circle, Circle × ℂ) := ⟨fun s => (s, 1), by fun_prop⟩
  have hpush : ∀ s, f.solidTorus (push s) ∈ range (f.incl.comp (E.torusEnd f.slot)) := fun s => by
    have := f.range_inter.le (f.image_compl_core.le ⟨push s, one_ne_zero, rfl⟩)
    obtain ⟨_, ⟨p, rfl⟩, hp⟩ := this
    exact ⟨p, hp⟩
  have hemb := f.isOpenEmbedding_incl.comp (E.isOpenEmbedding_torusEnd f.slot)
  let σ : C(Circle, Torus × ℝ) :=
    ⟨fun s => hemb.isEmbedding.toHomeomorph.symm ⟨_, hpush s⟩,
      hemb.isEmbedding.toHomeomorph.symm.continuous.comp
        ((f.solidTorus.comp push).continuous.subtype_mk hpush)⟩
  have hσ : (f.incl.comp (E.torusEnd f.slot)).comp σ = f.solidTorus.comp push :=
    ContinuousMap.ext fun s =>
      congrArg Subtype.val (hemb.isEmbedding.toHomeomorph.apply_symm_apply ⟨_, hpush s⟩)
  refine ⟨integralH1.map (ContinuousMap.fst.comp σ) integralH1.circleGenerator, ?_⟩
  rw [inclH, TorusManifold.mapH_classMap, core, TorusManifold.coreClass,
    ← integralH1.map_comp_apply, ← integralH1.map_comp_apply]
  have e₁ : (f.solidTorus.comp push).Homotopic (f.solidTorus.comp (zeroSection Circle ℂ)) :=
    (ContinuousMap.Homotopic.refl _).comp (homotopic_zeroSection push)
  have e₂ : (f.solidTorus.comp push).Homotopic
      ((f.incl.comp (E.torus f.slot)).comp (ContinuousMap.fst.comp σ)) := by
    rw [← hσ]
    exact (ContinuousMap.Homotopic.refl (f.incl.comp (E.torusEnd f.slot))).comp
      (homotopic_zeroSection σ)
  rw [integralH1.map_eq_of_homotopic (e₁.symm.trans e₂)]

/-- **Admissibility and filling.** -/
theorem isAdmissible_comp_iff (α : M.H →+ ℤ) :
    E.IsAdmissible (α.comp f.inclH) ↔ M.IsAdmissible α ∧ α f.core ≠ 0 := by
  constructor
  · rintro ⟨hne, h⟩
    refine ⟨⟨fun h0 => hne (by rw [h0, AddMonoidHom.zero_comp]), fun j => ?_⟩, fun h0 => ?_⟩
    · obtain ⟨c, hc⟩ := h (f.endEquiv.symm j).1
      refine ⟨c, ?_⟩
      rwa [AddMonoidHom.comp_apply, inclH, TorusManifold.mapH_classMap,
        ← integralH1.map_comp_apply, f.inclH_torus, Equiv.apply_symm_apply] at hc
    · obtain ⟨c, hc⟩ := h f.slot
      obtain ⟨k, hk⟩ := f.inclH_slot_mem_zmultiples c
      refine hc ?_
      rw [AddMonoidHom.comp_apply, ← hk]
      simp [h0]
  · rintro ⟨⟨-, h⟩, hcore⟩
    refine ⟨fun h0 => ?_, fun i => ?_⟩
    · obtain ⟨c, hc⟩ := f.exists_inclH_slot_eq_core
      refine hcore ?_
      rw [← hc, ← AddMonoidHom.comp_apply, h0, AddMonoidHom.zero_apply]
    by_cases hi : i = f.slot
    · subst hi
      obtain ⟨c, hc⟩ := f.exists_inclH_slot_eq_core
      exact ⟨c, by rwa [AddMonoidHom.comp_apply, hc]⟩
    · obtain ⟨c, hc⟩ := h (f.endEquiv ⟨i, hi⟩)
      refine ⟨c, ?_⟩
      rwa [AddMonoidHom.comp_apply, inclH, TorusManifold.mapH_classMap,
        ← integralH1.map_comp_apply, f.inclH_torus ⟨i, hi⟩]

include f in
/-- A filling of a connected piece is connected. -/
theorem pathConnectedSpace [PathConnectedSpace E.carrier] : PathConnectedSpace M.carrier := by
  rw [pathConnectedSpace_iff_univ, ← f.range_union]
  refine (isPathConnected_range f.incl.continuous).union
    (isPathConnected_range f.solidTorus.continuous) ?_
  rw [f.range_inter]
  exact (range_nonempty _).image _

/-- Filling a connected piece is onto on homology modulo torsion. -/
theorem surjective_inclH [PathConnectedSpace E.carrier] : Function.Surjective f.inclH := by
  have hW : IsPathConnected (range f.incl ∩ range f.solidTorus) := by
    rw [f.range_inter, ← range_comp]
    exact isPathConnected_range
      (f.incl.continuous.comp (E.torusEnd f.slot).continuous)
  have htop := integralH1.range_map_sup_range_map_eq_top f.isOpenEmbedding_incl
    f.isOpenEmbedding_solidTorus f.range_union hW
  intro x
  obtain ⟨y, rfl⟩ := M.surjective_classMap x
  obtain ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, rfl⟩ :=
    Submodule.mem_sup.1 (htop.ge (Submodule.mem_top (x := y)))
  obtain ⟨k, hk⟩ : M.classMap (integralH1.map f.solidTorus b) ∈
      AddSubgroup.zmultiples f.core := by
    simpa [core] using TorusManifold.map_mem_zmultiples_core f.solidTorus (ContinuousMap.id _) b
  obtain ⟨c, hc⟩ := f.exists_inclH_slot_eq_core
  refine ⟨E.classMap a + k • E.classMap (integralH1.map (E.torus f.slot) c), ?_⟩
  rw [map_add, map_zsmul, hc, inclH, TorusManifold.mapH_classMap, map_add]
  exact congrArg _ hk

/-- The overlap of the two open pieces is a thickened torus, through the filled end. -/
theorem exists_homeomorph_overlap :
    ∃ e : Torus × ℝ ≃ₜ ↥(range f.incl ∩ range f.solidTorus),
      ∀ p, (e p : M.carrier) = f.incl (E.torusEnd f.slot p) := by
  refine ⟨(f.isOpenEmbedding_incl.comp
    (E.isOpenEmbedding_torusEnd f.slot)).isEmbedding.toHomeomorph.trans
      (Homeomorph.setCongr (by rw [range_comp, f.range_inter])), fun p => ?_⟩
  rfl

end TorusFilling

end SeibergWitten.TorsionSide

end
