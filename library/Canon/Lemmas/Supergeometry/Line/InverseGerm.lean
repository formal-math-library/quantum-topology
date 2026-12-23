import Canon.Lemmas.Supergeometry.Line.IsometryOn
import Canon.Lemmas.Supergeometry.Line.LocalInverse
import Canon.Lemmas.Supergeometry.ReducedManifold
import Canon.Lemmas.Topology.ProperNeighbourhood

/-!
# Germs of isometries over one parameter space are invertible

## Main results

* `Supermanifold.LineFamily.IsIsometricGerm.exists_inverse`
-/

open TopologicalSpace Set Topology

noncomputable section

namespace Supermanifold.LineFamily

variable {S : Supermanifold.{0}} {Y' Y : LineFamily S}

/-- An inverse of an isometry on an open subset is an isometry. -/
def Isometry.inverse (s : Isometry (.id S) Y' Y) {U : Opens Y.total.space}
    {σ : Hom (Y.total.sub U) Y'.total} (h : s.map.comp σ = Y.total.incl U) :
    Isometry (.id S) (Y.sub U) Y' where
  map := σ
  proj_comp := (congrArg (Hom.comp · σ) s.proj_comp).symm.trans (congrArg Y.proj.comp h)
  isometricAt := by
    rintro _ ⟨c, hc, rfl⟩ c' hc' y hy hy'
    have hp : Y'.proj.comp σ = Y.proj.comp (Y.total.incl U) :=
      (congrArg (Hom.comp · σ) s.proj_comp).symm.trans (congrArg Y.proj.comp h)
    have hy₁ : s.map (σ y) ∈ c.domain :=
      (congrArg (fun f : Hom (Y.total.sub U) Y.total => f y ∈ c.domain) h).mpr hy
    have h₁ := (s.isometricAt c' hc' c hc (σ y) hy' hy₁).map (p' := (Y.sub U).proj) (f := .id S) hp
    exact ((congrArg (fun f => (c'.pullback σ).IsometricAt (Y.sub U).proj (c.pullback f) y) h).mp
      h₁).symm

/-- The germ of an isometry over the identity of the parameters is invertible if it is bijective on
a set that is proper over the parameters. -/
theorem IsIsometricGerm.exists_inverse {A : Set Y'.total.space} {B : Set Y.total.space}
    {φ : Germ A B} (h : IsIsometricGerm (.id S) Y' Y φ)
    (hA : IsProperMap fun x : A => Y'.proj x.1) (hφ : Function.Bijective φ.toFun) :
    ∃ ψ : Germ B A, IsIsometricGerm (.id S) Y Y' ψ ∧ φ.comp ψ = .id B ∧ ψ.comp φ = .id A := by
  obtain ⟨⟨κ, hAD, hAB⟩, rfl, hκ⟩ := h
  let t := hκ.restrict (le_refl κ.domain)
  have : LocallyCompactSpace κ.domain := κ.domain.2.locallyCompactSpace
  let e : (Subtype.val ⁻¹' A : Set κ.domain) ≃ₜ A :=
    { toFun := fun x => ⟨x.1.1, x.2⟩
      invFun := fun x => ⟨⟨x.1, hAD x.2⟩, x.2⟩
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  obtain ⟨N, hN, hKN, -, hi⟩ := exists_isOpen_isProperMap_closure
    (p := fun y : κ.domain => Y'.proj y)
    (Y'.proj.toContinuousMap.continuous.comp continuous_subtype_val) (hA.comp e.isProperMap)
    t.map.toContinuousMap.continuous (q := Y.proj) t.proj_apply
    (isLocallyInjective_iff_nhds.1 t.isLocalHomeomorph.isLocallyInjective)
    fun x hx y hy e => Subtype.ext (congrArg (fun z : A => z.1)
      (hφ.1 (a₁ := ⟨x.1, hx⟩) (a₂ := ⟨y.1, hy⟩) (Subtype.ext e)))
  let N' : Opens Y'.total.space := ⟨Subtype.val '' N, κ.domain.2.isOpenMap_subtype_val _ hN⟩
  have hN' : N' ≤ κ.domain := by
    rintro _ ⟨y, -, rfl⟩
    exact y.2
  have hAN : A ⊆ N' := fun y hy => ⟨⟨y, hAD hy⟩, hKN hy, rfl⟩
  let s := hκ.restrict hN'
  have hs : Function.Injective s.map := by
    rintro ⟨_, y, hy, rfl⟩ ⟨_, y', hy', rfl⟩ e
    exact Subtype.ext (congrArg (fun z : κ.domain => z.1) (hi hy hy' e))
  have hemb := s.isOpenEmbeddingOn hs
  let U : Opens Y.total.space := ⟨range s.map, hemb.isOpenEmbedding.isOpen_range⟩
  obtain ⟨σ, hσ, -⟩ := hemb.existsUnique (Y.total.incl U) fun t => t.2
  have hBU : B ⊆ U := fun b hb => by
    obtain ⟨a, ha⟩ := hφ.2 ⟨b, hb⟩
    exact ⟨⟨a, hAN a.2⟩, congrArg Subtype.val ha⟩
  have hσA {b : U} (hb : b.1 ∈ B) : (σ b).1 ∈ A := by
    obtain ⟨a, ha⟩ := hφ.2 ⟨b, hb⟩
    have : s.map (σ b) = s.map ⟨a, hAN a.2⟩ :=
      (congrArg (fun f : Hom (Y.total.sub U) Y.total => f b) hσ).trans (congrArg Subtype.val ha).symm
    exact (hs this) ▸ a.2
  have hσU (y : U) : (σ y).1 ∈ κ.domain := hN' (σ y).2
  have hsU (y : N') : s.map y ∈ U := ⟨y, rfl⟩
  have hσs : σ.comp (s.map.lift hsU) = .id _ := hemb.cancel
    ((congrArg (Hom.comp · (s.map.lift hsU)) hσ).trans (incl_comp_lift _ _))
  refine ⟨Quot.mk _ ⟨⟨U, (Y'.total.incl N').comp σ⟩, hBU, ?_⟩, ⟨_, rfl, ?_⟩, Quot.sound ⟨U,
    fun y hy => LocalHom.mem_domain_comp.2 ⟨hy, hσU ⟨y, hy⟩⟩, le_top, hBU, ?_⟩, Quot.sound ⟨N',
      fun y hy => LocalHom.mem_domain_comp.2 ⟨hN' hy, hsU ⟨y, hy⟩⟩, le_top, hAN, ?_⟩⟩
  · rintro _ ⟨b, hb, rfl⟩
    exact hσA hb
  · exact ((Y'.subIncl N').comp (s.inverse hσ)).isIsometry_sub
  · refine (LocalHom.comp_map_comp_inclusion κ ⟨U, (Y'.total.incl N').comp σ⟩ _ le_rfl hσU).trans ?_
    have e : (((Y'.total.incl N').comp σ).comp (Y.total.inclusion le_rfl)).lift hσU =
        (Y'.total.inclusion hN').comp (σ.comp (Y.total.inclusion le_rfl)) := incl_comp_injective
      ((incl_comp_lift _ _).trans (congrArg (Hom.comp · (σ.comp (Y.total.inclusion le_rfl)))
        (incl_comp_inclusion hN')).symm)
    exact (congrArg κ.map.comp e).trans ((congrArg (Hom.comp · (Y.total.inclusion le_rfl)) hσ).trans
      ((incl_comp_inclusion le_rfl).trans (incl_comp_inclusion le_top).symm))
  · refine (LocalHom.comp_map_comp_inclusion ⟨U, (Y'.total.incl N').comp σ⟩ κ _ hN' hsU).trans ?_
    exact (congrArg (Y'.total.incl N').comp hσs).trans (incl_comp_inclusion le_top).symm

end Supermanifold.LineFamily

end
