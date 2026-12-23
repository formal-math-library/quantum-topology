import Canon.Lemmas.MicrolocalSheaf.Strata.Sheaves

/-!
# Sheaves that are locally constant on a closed set and its complement

A sheaf is locally constant along a closed set and along its complement if and only if it is an
extension of a sheaf on the closed set by a sheaf on the complement.

## Main results

* `MicrolocalSheaf.isLocallyConstantOn_compl_and_iff`
-/

universe u

open CategoryTheory TopologicalSpace TopCat.Sheaf TopCat.Sheaf.Microlocal

noncomputable section

namespace MicrolocalSheaf

variable {k : Type u} [Field k] {X : TopCat.{u}}

/-- Whether a sheaf is locally constant along a subset only depends on its stalks there. -/
theorem isLocallyConstantOn_congr {S : Set X} {F G : TopCat.Sheaf (ModuleCat.{u} k) X} (f : F ⟶ G)
    (hf : ∀ x ∈ S, IsIso ((moduleStalk k x).map f)) :
    IsLocallyConstantOn S F ↔ IsLocallyConstantOn S G := by
  have : IsIso ((pullback (ModuleCat.{u} k) (subspaceInclusion S)).map f) :=
    isIso_of_moduleStalk _ fun x ↦
      (NatIso.isIso_map_iff (pullbackStalkIso (R := k) (subspaceInclusion S) x) f).2 (hf x x.2)
  exact (locallyConstant _ k).prop_iff_of_iso
    (asIso ((pullback (ModuleCat.{u} k) (subspaceInclusion S)).map f))

/-- A sheaf is locally constant along a closed set and its complement if and only if it is an
extension of a sheaf on the closed set by a sheaf on the complement. -/
theorem isLocallyConstantOn_compl_and_iff {Z : Set X} (hZ : IsClosed Z)
    (F : TopCat.Sheaf (ModuleCat.{u} k) X) :
    IsLocallyConstantOn Zᶜ F ∧ IsLocallyConstantOn Z F ↔
      ∃ S : ShortComplex (TopCat.Sheaf (ModuleCat.{u} k) X), S.ShortExact ∧
        stratumSheaves k Zᶜ S.X₁ ∧ stratumSheaves k Z S.X₃ ∧ Nonempty (S.X₂ ≅ F) := by
  constructor
  · rintro ⟨h₁, h₂⟩
    let U : Opens X := ⟨Zᶜ, hZ.isOpen_compl⟩
    let C : Closeds X := ⟨Z, hZ⟩
    refine ⟨cutShortComplex (U := U) (C := C) (fun x ↦ Iff.rfl) F, cutShortComplex_shortExact _ F,
      ⟨isSupportedIn_cutOpen U F, ?_⟩, ⟨isSupportedIn_cutClosed C F, ?_⟩, ⟨Iso.refl _⟩⟩
    · exact (isLocallyConstantOn_congr ((cutOpenMap k U).app F) fun x hx ↦
        isIso_stalk_cutOpenMap U hx F).2 h₁
    · exact (isLocallyConstantOn_congr ((cutClosedMap k C).app F) fun x hx ↦
        isIso_stalk_cutClosedMap C hx F).1 h₂
  · rintro ⟨S, hS, h₁, h₃, ⟨e⟩⟩
    have hx (x : X) : (S.map (moduleStalk k x)).ShortExact := hS.map_of_exact _
    constructor
    · refine (isLocallyConstantOn_congr (S.f ≫ e.hom) fun x hxZ ↦ ?_).1 h₁.2
      have : IsIso ((moduleStalk k x).map S.f) := (hx x).isIso_f_iff.2 (h₃.1 x hxZ)
      rw [Functor.map_comp]
      infer_instance
    · refine (isLocallyConstantOn_congr (e.inv ≫ S.g) fun x hxZ ↦ ?_).2 h₃.2
      have : IsIso ((moduleStalk k x).map S.g) := (hx x).isIso_g_iff.2 (h₁.1 x (not_not.2 hxZ))
      rw [Functor.map_comp]
      infer_instance

end MicrolocalSheaf
