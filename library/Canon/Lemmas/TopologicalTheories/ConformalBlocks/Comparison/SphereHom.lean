/-
The morphisms of labelled standard spheres given by diffeomorphisms and integers.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.SphereMoves

/-!
# Morphisms of labelled standard spheres

A diffeomorphism of the standard sphere with `n` points which permutes the points by `σ`, with an
integer, is a morphism between the labelled standard spheres whose labels correspond under `σ`.
The first cohomology of the sphere vanishes, so the integers of composed morphisms add and every
such morphism is invertible.

## Main definitions and results

* `BordismB.MarkedSurface.standardHom`: the morphism;
  `BordismB.MarkedSurface.standardHom_comp`: composition;
  `BordismB.MarkedSurface.isIso_standardHom`: it is invertible.
* `BordismB.MarkedSurface.rigidStepHom`, `BordismB.MarkedSurface.pointTurnHom`,
  `BordismB.MarkedSurface.halfTurnHom`: the three moves as morphisms.
-/

open CategoryTheory
open scoped Manifold ContDiff
open AlgebraicTopology

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

noncomputable section

namespace BordismB

namespace MarkedSurface

/-- On a marked surface without first cohomology the integers of composed morphisms add. -/
theorem Morphism.comp_weight_of_subsingleton {S₁ S₂ S₃ : MarkedSurface}
    [Subsingleton (singularCohomologyB ℤ S₃.surface.carrier ℤ 1)] (g : Morphism S₂ S₃)
    (f : Morphism S₁ S₂) : (g.comp f).weight = g.weight + f.weight :=
  Morphism.comp_weight_of_push_eq g f
    (Submodule.ext fun x => by
      rw [Subsingleton.elim (α := singularCohomologyB ℤ S₃.surface.carrier ℤ 1) x 0]
      simp)

variable {Λ : Type*} {n : ℕ}

/-- The first cohomology of a standard sphere vanishes. -/
instance subsingleton_cohomology_standardSphere (n : ℕ) :
    Subsingleton (singularCohomologyB ℤ (standardSphere n).surface.carrier ℤ 1) :=
  subsingleton_singularCohomology_one_sphere ℤ ℤ le_rfl

/-- The label of the `j`-th point of a labelled standard sphere. -/
theorem standardLabeled_label (l : Fin n → Λ) (j : Fin n) :
    (standardLabeled l).label (standardNumbering n j) = l j := by
  show l ((standardNumbering n).symm (standardNumbering n j)) = l j
  rw [Equiv.symm_apply_apply]

/-- **The morphism of labelled standard spheres** given by a diffeomorphism `φ` which permutes the
points by `σ` and by an integer `s`, between labellings which correspond under `σ`. -/
def standardHom (φ : Morphism.MarkedDiffeo (standardSphere n) (standardSphere n))
    (σ : Equiv.Perm (Fin n)) (hσ : ∀ j, φ.1 (standardPoint n j) = standardPoint n (σ j))
    {l l' : Fin n → Λ} (h : ∀ j, l' (σ j) = l j) (s : ℤ) :
    standardLabeled l ⟶ standardLabeled l' :=
  ⟨⟨Quot.mk _ φ, s⟩, Morphism.preservesLabels_of_mk φ rfl fun p => by
    obtain ⟨j, rfl⟩ := (standardNumbering n).surjective p
    refine Eq.trans (congrArg (standardLabeled l').label (Subtype.ext ?_ :
      _ = standardNumbering n (σ j))) ?_
    · exact hσ j
    · rw [standardLabeled_label, h]
      exact (standardLabeled_label l j).symm⟩

/-- The isotopy class and the integer of such a morphism. -/
theorem standardHom_toMorphism (φ : Morphism.MarkedDiffeo (standardSphere n) (standardSphere n))
    (σ : Equiv.Perm (Fin n)) (hσ : ∀ j, φ.1 (standardPoint n j) = standardPoint n (σ j))
    {l l' : Fin n → Λ} (h : ∀ j, l' (σ j) = l j) (s : ℤ) :
    Labeled.Hom.toMorphism (standardHom φ σ hσ h s) = ⟨Quot.mk _ φ, s⟩ :=
  rfl

/-- The morphisms depend on the isotopy class and the integer alone. -/
theorem standardHom_congr {φ ψ : Morphism.MarkedDiffeo (standardSphere n) (standardSphere n)}
    (H : Morphism.Isotopic φ ψ) {σ τ : Equiv.Perm (Fin n)}
    (hσ : ∀ j, φ.1 (standardPoint n j) = standardPoint n (σ j))
    (hτ : ∀ j, ψ.1 (standardPoint n j) = standardPoint n (τ j))
    {l l' : Fin n → Λ} (h : ∀ j, l' (σ j) = l j) (h' : ∀ j, l' (τ j) = l j) (s : ℤ) :
    standardHom φ σ hσ h s = standardHom ψ τ hτ h' s :=
  Labeled.Hom.ext (Morphism.ext (Quot.sound H) rfl)

/-- **The composite**: the diffeomorphisms compose and the integers add. -/
theorem standardHom_comp (φ ψ : Morphism.MarkedDiffeo (standardSphere n) (standardSphere n))
    (σ τ : Equiv.Perm (Fin n)) (hσ : ∀ j, φ.1 (standardPoint n j) = standardPoint n (σ j))
    (hτ : ∀ j, ψ.1 (standardPoint n j) = standardPoint n (τ j))
    {l l' l'' : Fin n → Λ} (h : ∀ j, l' (σ j) = l j) (h' : ∀ j, l'' (τ j) = l' j) (s t : ℤ) :
    standardHom φ σ hσ h s ≫ standardHom ψ τ hτ h' t =
      standardHom (φ.trans ψ) (σ.trans τ)
        (fun j => (congrArg ψ.1 (hσ j)).trans (hτ (σ j)))
        (fun j => (h' (σ j)).trans (h j)) (s + t) :=
  Labeled.Hom.ext (Morphism.ext rfl
    ((@Morphism.comp_weight_of_subsingleton _ _ _ (subsingleton_cohomology_standardSphere n) _
      _).trans (add_comm t s)))

/-- A morphism of labelled marked surfaces is invertible. -/
theorem isIso_labeledHom {X Y : Labeled Λ} (f : X ⟶ Y) : IsIso f := by
  refine ⟨⟨⟨(Labeled.Hom.toMorphism f).inv, ?_⟩,
    Labeled.Hom.ext (Morphism.inv_comp _), Labeled.Hom.ext (Morphism.comp_inv _)⟩⟩
  obtain ⟨⟨c, s⟩, hf⟩ := f
  induction c using Quot.ind with | mk φ => ?_
  refine Morphism.preservesLabels_of_mk ⟨φ.1.symm, φ.2.symm⟩ rfl fun q => ?_
  rw [← hf φ rfl ⟨φ.1.symm q, (φ.2.symm.apply_mem_points_iff q).2 q.2⟩]
  exact congrArg Y.label (Subtype.ext (φ.1.apply_symm_apply q))

/-- The morphisms of standard spheres given by diffeomorphisms are invertible. -/
theorem isIso_standardHom (φ : Morphism.MarkedDiffeo (standardSphere n) (standardSphere n))
    (σ : Equiv.Perm (Fin n)) (hσ : ∀ j, φ.1 (standardPoint n j) = standardPoint n (σ j))
    {l l' : Fin n → Λ} (h : ∀ j, l' (σ j) = l j) (s : ℤ) : IsIso (standardHom φ σ hσ h s) :=
  isIso_labeledHom _

/-- The rotation by one step as a morphism, with the integer `s`. -/
def rigidStepHom [NeZero n] {l l' : Fin n → Λ} (h : ∀ j, l' (j + 1) = l j) (s : ℤ) :
    standardLabeled l ⟶ standardLabeled l' :=
  standardHom (rigidStep n) (_root_.Equiv.addRight 1) (rigidStep_apply n) h s

/-- The twist by `k` turns at the `j`-th point as a morphism, with the integer `s`. -/
def pointTurnHom [NeZero n] (l : Fin n → Λ) (j : Fin n) (k s : ℤ) :
    standardLabeled l ⟶ standardLabeled l :=
  standardHom (pointTurn n j k) (_root_.Equiv.refl (Fin n)) (fun i => pointTurn_apply n j i k)
    (fun _ => rfl) s

/-- The half twist of the `j`-th and the next point as a morphism, with the integer `s`. -/
def halfTurnHom [NeZero n] (hn : 2 ≤ n) (l : Fin n → Λ) (j : Fin n) (s : ℤ) :
    standardLabeled l ⟶ standardLabeled (l ∘ _root_.Equiv.swap j (j + 1)) :=
  standardHom (halfTurn n hn j) (_root_.Equiv.swap j (j + 1)) (halfTurn_apply n hn j)
    (fun i => congrArg l (_root_.Equiv.swap_apply_self j (j + 1) i)) s

end MarkedSurface

end BordismB
