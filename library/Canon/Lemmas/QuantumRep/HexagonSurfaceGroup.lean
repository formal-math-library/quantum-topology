/-
Fuchsian representations in `SL(2, ℝ)` of the groups of closed surfaces.
-/
import Canon.FockGoncharov.HigherTeichmuller.Hitchin
import Canon.Lemmas.FurtherTheory.Faithful.Teichmuller.FiniteCover
import Canon.Lemmas.LowDimensionalTopology.TwistedHodge.Surface
import Canon.Lemmas.QuantumRep.RightAngledHexagon

/-!
# Fuchsian representations in `SL(2, ℝ)`

The group of a closed surface of genus `g ≥ 2` is a subgroup of index `g - 1` of the group of the
right-angled hexagon, a discrete subgroup of `SL(2, ℝ)` of genus two.

## Main statements

* `QuantumRep.SUn.Hexagon.exists_isDiscreteFaithful_mk_comp`
-/

open FlatConnection FockGoncharov
open scoped MatrixGroups

namespace QuantumRep.SUn.Hexagon

/-- The representation of the hexagon group has trivial kernel. -/
theorem injective_surfaceRep : Function.Injective surfaceRep := by
  refine (injective_iff_map_eq_one _).2 fun x hx =>
    eq_one_of_surfaceRep_smul_mem_interior fun i => ?_
  rw [hx, one_smul]
  exact side_centrePoint i

theorem surjective_toSurfaceGroup_two :
    Function.Surjective (SurfaceGroupExtension.toSurfaceGroup 2) := by
  rw [← MonoidHom.range_eq_top, eq_top_iff, ← PresentedGroup.closure_range_of,
    Subgroup.closure_le]
  rintro _ ⟨x, rfl⟩
  exact ⟨PresentedGroup.of (some x), by simp [SurfaceGroupExtension.toSurfaceGroup]⟩

/-- The image of the hexagon group is discrete. -/
theorem discreteTopology_range_surfaceRep : DiscreteTopology surfaceRep.range := by
  have h := discreteTopology_range_extensionRep
  rwa [extensionRep, MonoidHom.range_comp,
    MonoidHom.range_eq_top.2 surjective_toSurfaceGroup_two, ← MonoidHom.range_eq_map] at h

/-- **Every closed surface group of genus above one has a representation in `SL(2, ℝ)` that is
discrete and faithful in `PSL(2, ℝ)`.** -/
theorem exists_isDiscreteFaithful_mk_comp {g : ℕ} (hg : 2 ≤ g) :
    ∃ r : Surface.surfaceGroup g →* SL(2, ℝ),
      IsDiscreteFaithful ((QuotientGroup.mk' (Subgroup.center SL(2, ℝ))).comp r) := by
  obtain ⟨m, rfl⟩ : ∃ m, g = m + 2 := ⟨g - 2, by omega⟩
  have hS : Surface.IsOfType (Surface.standard 2) 2 0 0 :=
    Surface.isOfType_of_homeomorph_standard (Homeomorph.refl _)
  have := hS.connectedSpace
  obtain ⟨x⟩ : Nonempty (Surface.standard 2) := inferInstance
  obtain ⟨e⟩ :=
    GarsideBaxter.HigherTeichmuller.nonempty_fundamentalGroup_mulEquiv_surfaceGroup hS x
  obtain ⟨e'⟩ := FurtherTheory.Faithful.nonempty_surfaceGroup_mulEquiv 2
  let β₀ : Surface.surfaceGroup 2 →* Multiplicative (ZMod (m + 1)) :=
    Surface.surfaceGroup.ofHandles (fun _ => Multiplicative.ofAdd 1) (fun _ => 1) (by simp)
  let β := β₀.comp e.toMonoidHom
  have hβ : Function.Surjective β := fun q =>
    ⟨e.symm (Surface.surfaceGroup.genA 0 ^ (Multiplicative.toAdd q).val), by
      simp [β, β₀, ← ofAdd_nsmul, nsmul_eq_mul]⟩
  obtain ⟨k, hk, ⟨f⟩⟩ := FurtherTheory.Faithful.exists_surfaceGroup_mulEquiv_ker hS x β hβ
  rw [(Nat.card_congr Multiplicative.toAdd).trans (Nat.card_zmod _)] at hk
  obtain rfl : k = m + 2 := by omega
  let ι : Surface.surfaceGroup (m + 2) →* SurfaceTwo :=
    (e.trans e').toMonoidHom.comp (β.ker.subtype.comp f.toMonoidHom)
  have hι : Function.Injective ι :=
    (e.trans e').injective.comp (Subtype.val_injective.comp f.injective)
  have hc : ∀ γ, surfaceRep γ ∈ Subgroup.center SL(2, ℝ) → γ = 1 := fun γ hγ => by
    obtain ⟨y, rfl⟩ := surjective_toSurfaceGroup_two γ
    exact toSurfaceGroup_eq_one hγ
  have := discreteTopology_range_surfaceRep
  have hle : (surfaceRep.comp ι).range ≤ surfaceRep.range := by
    rintro _ ⟨u, rfl⟩
    exact ⟨_, rfl⟩
  have : DiscreteTopology (surfaceRep.comp ι).range :=
    DiscreteTopology.of_continuous_injective (f := Subgroup.inclusion hle)
      (continuous_inclusion hle) (Subgroup.inclusion_injective hle)
  refine ⟨surfaceRep.comp ι, (injective_iff_map_eq_one _).2 fun γ hγ =>
    (map_eq_one_iff ι hι).1 (hc _ ((QuotientGroup.eq_one_iff _).1 hγ)), ?_⟩
  rw [MonoidHom.range_comp]
  refine LowDimensionalTopology.TwistedHodge.discreteTopology_map_mk _ ?_
  rintro ⟨γ, hγ⟩
  have h1 : ι γ = 1 := hc _ <| by
    rw [← MonoidHom.comp_apply, hγ, Matrix.SpecialLinearGroup.mem_center_iff]
    exact ⟨-1, by simp, by ext i j; fin_cases i <;> fin_cases j <;> simp⟩
  rw [MonoidHom.comp_apply, h1, map_one] at hγ
  have h2 := congrArg (fun a : SL(2, ℝ) => a.1 0 0) hγ
  norm_num at h2

end QuantumRep.SUn.Hexagon
