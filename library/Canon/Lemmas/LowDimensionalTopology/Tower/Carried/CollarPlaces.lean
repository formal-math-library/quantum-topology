/-
Places in a thickened torus.
-/
import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.Lemmas.LowDimensionalTopology.Tower.Carried.BasedClass
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Places in a thickened torus

A map of a thickened torus into a path connected space gives each point of the thickened torus a
place, so that the class of the image of a path moves the place inside the image of the fundamental
group of the core.

## Main results

* `LowDimensionalTopology.Tower.exists_collarPlaces`.
-/

open Path.Homotopic.Quotient renaming mk → qmk

noncomputable section

namespace LowDimensionalTopology.Tower

variable {X : Type} [TopologicalSpace X] [PathConnectedSpace X] (x₀ : X)

/-- The reversed path has the inverse class. -/
theorem basedClass_symm {x y : X} (γ : Path x y) :
    basedClass x₀ γ.symm = (basedClass x₀ γ)⁻¹ := by
  refine eq_inv_of_mul_eq_one_right ?_
  rw [← basedClass_trans, ← basedClass_refl x₀ x]
  exact basedClass_homotopic _ ⟨(Path.Homotopy.reflTransSymm γ).symm⟩

/-- A loop in a product with the line is homotopic to its first coordinate at a fixed height. -/
theorem homotopic_prod_refl {A : Type*} [TopologicalSpace A] {a : A} {t : ℝ}
    (M : Path (a, t) (a, t)) :
    M.Homotopic ((M.map continuous_fst).prod (Path.refl t)) := by
  obtain ⟨H⟩ := SimplyConnectedSpace.paths_homotopic (M.map continuous_snd) (Path.refl t)
  have h : M = (M.map continuous_fst).prod (M.map continuous_snd) := Path.ext (funext fun s => rfl)
  exact ⟨(Path.Homotopic.prodHomotopy (Path.Homotopy.refl (M.map continuous_fst)) H).cast
    h.symm rfl⟩

/-- **The points of a thickened torus have places that paths move in the group of the core.** -/
theorem exists_collarPlaces (chat : C((Circle × Circle) × ℝ, X)) (core : C(Circle × Circle, X))
    (hcore : ∀ p, core p = chat (p, 0)) (p₁ : Path (core (1, 1)) x₀) :
    ∃ d : (Circle × Circle) × ℝ → FundamentalGroup X x₀, ∀ q q' (δ : Path q q'),
      (d q)⁻¹ * basedClass x₀ (δ.map chat.continuous) * d q' ∈
        (FundamentalGroup.map core (1, 1)).range.map
          (FundamentalGroup.fundamentalGroupMulEquivOfPath p₁).toMonoidHom := by
  obtain rfl : core = chat.comp ⟨fun p => (p, 0), by fun_prop⟩ := ContinuousMap.ext hcore
  let o : (Circle × Circle) × ℝ := ((1, 1), 0)
  let η : ∀ q, Path q o := fun q => PathConnectedSpace.somePath q o
  let p₀ : Path (chat o) x₀ := p₁
  let c₀ : FundamentalGroup X x₀ :=
    FundamentalGroup.fromPath (qmk (PathConnectedSpace.somePath x₀ x₀))
  refine ⟨fun q => basedClass x₀ ((η q).map chat.continuous) * basedClass x₀ p₀ * c₀⁻¹,
    fun q q' δ => ?_⟩
  let M : Path o o := (η q).symm.trans (δ.trans (η q'))
  let ℓ : Path ((1, 1) : Circle × Circle) (1, 1) := M.map continuous_fst
  let L : Path (chat o) (chat o) := (ℓ.prod (Path.refl (0 : ℝ))).map chat.continuous
  let L' : Path x₀ x₀ := p₀.symm.trans (L.trans p₀)
  have h0 : basedClass x₀ L = (basedClass x₀ ((η q).map chat.continuous))⁻¹ *
      (basedClass x₀ (δ.map chat.continuous) * basedClass x₀ ((η q').map chat.continuous)) := by
    rw [← basedClass_symm, ← basedClass_trans, ← basedClass_trans]
    refine (basedClass_homotopic x₀ ((homotopic_prod_refl M).map chat)).symm.trans ?_
    exact congrArg (basedClass x₀) (by simp only [M, Path.map_trans, Path.map_symm])
  have h1 : basedClass x₀ L' = (basedClass x₀ p₀)⁻¹ * (basedClass x₀ L * basedClass x₀ p₀) := by
    rw [← basedClass_symm, ← basedClass_trans, ← basedClass_trans]
  have h2 : basedClass x₀ L' = c₀⁻¹ * FundamentalGroup.fromPath (qmk L'.symm) * c₀ := by
    simp only [basedClass, c₀, FundamentalGroup.mul_def, FundamentalGroup.inv_def,
      FundamentalGroup.fromPath, FundamentalGroup.fromArrow, Path.Homotopic.Quotient.mk_trans,
      Path.Homotopic.Quotient.mk_symm]
  have hkey : (basedClass x₀ ((η q).map chat.continuous) * basedClass x₀ p₀ * c₀⁻¹)⁻¹ *
      basedClass x₀ (δ.map chat.continuous) *
        (basedClass x₀ ((η q').map chat.continuous) * basedClass x₀ p₀ * c₀⁻¹) =
      c₀ * basedClass x₀ L' * c₀⁻¹ := by
    rw [h1, h0]
    group
  rw [hkey, h2, show c₀ * (c₀⁻¹ * FundamentalGroup.fromPath (qmk L'.symm) * c₀) * c₀⁻¹ =
    FundamentalGroup.fromPath (qmk L'.symm) by group]
  rw [show FundamentalGroup.fromPath (qmk L'.symm) =
      (FundamentalGroup.fromPath (qmk L'))⁻¹ from rfl]
  refine inv_mem ⟨_, ⟨FundamentalGroup.fromPath (qmk ℓ), rfl⟩, ?_⟩
  refine (FundamentalGroup.fundamentalGroupMulEquivOfPath_apply p₁ _).trans ?_
  simp only [L', L, FundamentalGroup.fromPath, FundamentalGroup.fromArrow,
    Path.Homotopic.Quotient.mk_trans]
  rfl

end LowDimensionalTopology.Tower
