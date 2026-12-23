/-
Systems of arcs that cut a surface into discs.
-/
import Canon.Lemmas.Manifold.TangentSection
import Canon.Lemmas.StatementNotions.OpenModuli.ArcClass
import Canon.Lemmas.StatementNotions.OpenModuli.SurfaceFamily
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Cutting a surface into discs

A *strip* of a surface is an embedded half-annulus; its middle half-circle is an arc between two
points of the boundary. Finitely many strips form a *cut system* if their middle arcs are disjoint
and cut the surface into simply connected pieces. The classes of these arcs, with those of the
constant paths and those of the arcs that cut off the ends of the surface, form a *filling system*.

## Main definitions

* `StatementNotions.OpenModuli.Strip`, `StatementNotions.OpenModuli.Strip.arc`: strips and their arcs.
* `StatementNotions.OpenModuli.IsCutSystem`: the arcs cut the surface into discs.
* `StatementNotions.OpenModuli.IsFillingSystem`: the sets of classes of the arcs of cut systems.
-/

open Set TopologicalSpace Manifold
open scoped ContDiff unitInterval

noncomputable section

namespace StatementNotions.OpenModuli

theorem norm_middlePoint (t : ℝ) : ‖!₂[3 * Real.sin t, 3 * Real.cos t]‖ = 3 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.sqrt_eq_iff_mul_self_eq] <;>
    simp [mul_pow] <;> nlinarith [Real.sin_sq_add_cos_sq t]

/-- The half-circle of radius `3`. -/
def middlePoint (t : I) : halfAnnulus :=
  ⟨⟨!₂[3 * Real.sin (Real.pi * t), 3 * Real.cos (Real.pi * t)], by
      simpa using Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le t.2.1)
        (mul_le_of_le_one_right Real.pi_pos.le t.2.2)⟩, by
    show 1 < ‖_‖ ∧ ‖_‖ < 8
    rw [norm_middlePoint]
    norm_num⟩

/-- The half-circle of radius `3` as an arc between boundary points. -/
def middleArc : Arcs ((𝓡∂ 2).boundary halfAnnulus) :=
  ⟨⟨middlePoint, by
      unfold middlePoint
      fun_prop⟩, by
    simp only [ModelWithCorners.boundary_open, mem_preimage, euclideanHalfSpace_mem_boundary_iff]
    simp [middlePoint]⟩

variable (S : Type*) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]

/-- A strip of a surface: an embedded half-annulus. -/
@[ext]
structure Strip where
  /-- The embedding. -/
  toFun : halfAnnulus → S
  isLocalDiffeomorph : IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ toFun
  injective : Function.Injective toFun

variable {S}

/-- The middle arc of a strip. -/
def Strip.arc (κ : Strip S) : Arcs ((𝓡∂ 2).boundary S) :=
  ⟨.comp ⟨κ.toFun, κ.isLocalDiffeomorph.contMDiff.continuous⟩ middleArc.1, by
    have h := κ.isLocalDiffeomorph.preimage_boundary (by simp)
    exact ⟨h.ge middleArc.2.1, h.ge middleArc.2.2⟩⟩

variable {ι : Type*}

/-- The middle arcs of the strips are disjoint and cut the surface into simply connected pieces. -/
structure IsCutSystem (κ : ι → Strip S) : Prop where
  disjoint : Pairwise fun i j => Disjoint (range (κ i).arc.1) (range (κ j).arc.1)
  simplyConnected : ∀ x ∉ ⋃ i, range (κ i).arc.1,
    SimplyConnectedSpace (connectedComponentIn (⋃ i, range (κ i).arc.1)ᶜ x)

/-- The classes of the arcs of a family of strips, in both directions. -/
def arcClasses (κ : ι → Strip S) : Set (ArcClass ((𝓡∂ 2).boundary S)) :=
  ⋃ i, {.mk (κ i).arc, .reverse (.mk (κ i).arc)}

/-- A *filling system* of a surface with the ends `c`: the classes of the constant paths, of the
arcs that cut off the ends, and of the arcs of a finite cut system. -/
def IsFillingSystem (c : ι → Strip S) (A : Set (ArcClass ((𝓡∂ 2).boundary S))) : Prop :=
  ∃ (n : ℕ) (κ : Fin n → Strip S), IsCutSystem κ ∧
    A = constantArcs ((𝓡∂ 2).boundary S) ∪ arcClasses c ∪ arcClasses κ

section Map

variable {T : Type*} [TopologicalSpace T] [ChartedSpace (EuclideanHalfSpace 2) T] {f : S → T}

/-- The image of a class of arcs under a local diffeomorphism. -/
def mapArcs (hf : IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ f) :
    ArcClass ((𝓡∂ 2).boundary S) → ArcClass ((𝓡∂ 2).boundary T) :=
  .map ⟨f, hf.contMDiff.continuous⟩ (hf.preimage_boundary (by simp)).ge

theorem mapArcs_comp {U : Type*} [TopologicalSpace U] [ChartedSpace (EuclideanHalfSpace 2) U]
    {g : T → U} (hg : IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ g)
    (hf : IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ f) (h : IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ (g ∘ f))
    (A : ArcClass ((𝓡∂ 2).boundary S)) : mapArcs h A = mapArcs hg (mapArcs hf A) := by
  obtain ⟨γ, rfl⟩ := ZerothHomotopy.mk_surjective A
  rfl

/-- The image of a strip under an injective local diffeomorphism. -/
def Strip.map (hf : IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ f) (hinj : Function.Injective f)
    (κ : Strip S) : Strip T where
  toFun := f ∘ κ.toFun
  isLocalDiffeomorph x := IsLocalDiffeomorphAt.comp (hf := κ.isLocalDiffeomorph x) (hg := hf _)
  injective := hinj.comp κ.injective

theorem mapArcs_arc (hf : IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ f) (hinj : Function.Injective f)
    (κ : Strip S) : mapArcs hf (.mk κ.arc) = .mk (κ.map hf hinj).arc := rfl

end Map

end StatementNotions.OpenModuli
