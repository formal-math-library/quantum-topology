import Canon.Lemmas.Links3.Proofs.QuantumGroup.FormalModuleMonoidal
import Canon.Published3.Hadic.ModuleHom

/-!
# Morphisms of topologically free modules of the quantum group

A morphism of the modules `V[[ℏ]]` and `W[[ℏ]]` of `Canon.FormalQuantumGroup` is a series of linear
maps which commutes with the operators of the symbols `H i`, `E i`, `F i`.  It then commutes with
the whole quantum group, so the morphisms are the official ones, and as maps of `V[[ℏ]]` to
`W[[ℏ]]` they are the official homomorphisms.

## Main definitions and results

* `homEquiv`: the morphisms are those of the official category.
* `moduleHomEquiv`: the morphisms are the official homomorphisms.
-/

noncomputable section

namespace Published3.Links.FormalQuantumGroup

open CategoryTheory PowerSeries Canon Canon.FormalQuantumGroup
  Canon.FormalQuantumGroup.TopologicallyFreeModule

open FiniteType (LinearSeries.Intertwines)

universe u

/-- The linear map of a series is an official homomorphism when the series commutes with the
actions. -/
theorem ofHom_mem_moduleHoms_iff {k : Type u} [CommRing k] {A : Type*} [Ring A] [Algebra k⟦X⟧ A]
    {M N : Hadic.TopologicallyFreeModule k A} {f : ℕ → M.V →ₗ[k] N.V} :
    FormalHom.Series.ofHom f ∈ moduleHoms M N ↔ ∀ x, Hadic.Intertwines f (M.ρ x) (N.ρ x) := by
  refine forall_congr' fun x => ?_
  rw [Hadic.Intertwines, ← FormalHom.Series.ofHom_injective.eq_iff, FormalHom.Series.ofHom_comp,
    FormalHom.Series.ofHom_comp, LinearMap.ext_iff]
  rfl

variable {I : Type} {k : Type u} [CommRing k] [Algebra ℚ k] {a : I → I → ℤ} {d : I → kˣ}
  {V W : TopologicallyFreeModule a d}

/-- A series of linear maps which commutes with the quantum group commutes with the symbols. -/
theorem intertwines_actionSeries {f : ℕ → V.space →ₗ[k] W.space}
    (h : ∀ x, Hadic.Intertwines f (moduleAction V x) (moduleAction W x)) (x : Free I k) :
    LinearSeries.Intertwines (V.actionSeries x) (W.actionSeries x) f := by
  have h := h (mk a d (PowerSeries.C x))
  rw [Hadic.Intertwines, moduleAction_mk, moduleAction_mk, HAdic.extend_apply_C,
    HAdic.extend_apply_C] at h
  exact h

variable (V W) [Module.Free k V.space] [Module.Free k W.space]

/-- **Morphisms.**  They are those of the official category of topologically free modules. -/
def homEquiv : (V ⟶ W) ≃ (toHadic V ⟶ toHadic W) where
  toFun := toHadicHom
  invFun g := ⟨g.1, intertwines_actionSeries g.2⟩

/-- **Homomorphisms.**  The linear maps `V[[ℏ]] → W[[ℏ]]` of the morphisms are the official
homomorphisms. -/
def moduleHomEquiv : (V ⟶ W) ≃ moduleHoms (toHadic V) (toHadic W) :=
  Equiv.ofBijective (fun f => ⟨FormalHom.Series.ofHom f.series,
      ofHom_mem_moduleHoms_iff.2 (toHadicHom f).2⟩)
    ⟨fun _ _ h => Hom.ext (FormalHom.Series.ofHom_injective (congrArg Subtype.val h)),
      fun ⟨g, hg⟩ => by
        obtain ⟨f, rfl⟩ := FormalHom.Series.ofHom_surjective g
        exact ⟨⟨f, intertwines_actionSeries (ofHom_mem_moduleHoms_iff.1 hg)⟩, rfl⟩⟩

/-- The linear map of a morphism. -/
theorem coe_moduleHomEquiv (f : V ⟶ W) :
    (moduleHomEquiv V W f).1 = FormalHom.Series.ofHom f.series :=
  rfl

end Published3.Links.FormalQuantumGroup
