import Canon.Lemmas.Port.Notions.Manifold.SolidTorus
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Tubes

A tube in a space `X` is a closed tubular neighbourhood of a knot, given as an embedded solid
torus.
-/

noncomputable section

namespace Port

open Topology

variable {X : Type*} [TopologicalSpace X] {ι : Type*}

/-- A tube: an embedded solid torus `S¹ × D²` which is the restriction of an open embedding of
`S¹ × ℂ`, so that it is a closed tubular neighbourhood of its core.

-/
def IsTube (τ : SolidTorus → X) : Prop :=
  ∃ f : Circle × ℂ → X, IsOpenEmbedding f ∧ ∀ p : SolidTorus, τ p = f (p.1, p.2)

/-- The core `τ(S¹ × {0})` of a tube.
-/
def tubeCore (τ : SolidTorus → X) : Set X := Set.range (τ ∘ SolidTorus.core)

/-- A family of tubes with pairwise disjoint images, as for the components of
a link.
-/
structure IsTubeFamily (τ : ι → SolidTorus → X) : Prop where
  isTube : ∀ i, IsTube (τ i)
  disjoint : Pairwise fun i j => Disjoint (Set.range (τ i)) (Set.range (τ j))

/-- The exterior of a family of tubes: what is left when the open solid tori are removed.

-/
def tubeExterior (τ : ι → SolidTorus → X) : Set X := (⋃ i, τ i '' SolidTorus.openPart)ᶜ

/-- The exterior of a single tube: the complement of its open solid torus, which stands for the
open regular neighbourhood of the knot `tubeCore τ`.

-/
abbrev knotExterior (τ : SolidTorus → X) : Set X := tubeExterior fun _ : Unit => τ

lemma IsTube.isEmbedding {τ : SolidTorus → X} (h : IsTube τ) : IsEmbedding τ := by
  obtain ⟨f, hf, hτ⟩ := h
  rw [show τ = f ∘ Prod.map id (fun w : ClosedDisc => (w : ℂ)) from funext hτ]
  exact hf.isEmbedding.comp (IsEmbedding.id.prodMap IsEmbedding.subtypeVal)

lemma IsTubeFamily.boundary_mem {τ : ι → SolidTorus → X} (h : IsTubeFamily τ) (i : ι) (p : Torus) :
    τ i (SolidTorus.boundaryMap p) ∈ tubeExterior τ := by
  simp only [tubeExterior, Set.mem_compl_iff, Set.mem_iUnion, not_exists]
  rintro j ⟨q, hq, e⟩
  rcases eq_or_ne j i with rfl | hne
  · exact SolidTorus.boundaryMap_notMem_openPart p ((h.isTube j).isEmbedding.injective e ▸ hq)
  · exact Set.disjoint_left.1 (h.disjoint hne) ⟨q, rfl⟩ ⟨_, e.symm⟩

/-- The boundary torus of the `i`-th tube, parametrised into the exterior of the family. -/
def IsTubeFamily.boundaryTorus {τ : ι → SolidTorus → X} (h : IsTubeFamily τ) (i : ι) (p : Torus) :
    tubeExterior τ :=
  ⟨τ i (SolidTorus.boundaryMap p), h.boundary_mem i p⟩

lemma IsTube.isTubeFamily {τ : SolidTorus → X} (h : IsTube τ) :
    IsTubeFamily fun _ : Unit => τ :=
  ⟨fun _ => h, fun i j hij => absurd (Subsingleton.elim i j) hij⟩

end Port
