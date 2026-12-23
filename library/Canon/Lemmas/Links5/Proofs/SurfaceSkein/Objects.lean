/-
The objects of the two skein categories of a surface correspond to each other.
-/
import Canon.Other.Proofs.Skein.SkeinCategory
import Canon.Lemmas.RibbonGraph.Surface.Diagram
import Canon.RibbonGraph.Skein

/-!
# The objects of the two skein categories of a surface

`Canon.SkeinCategory` and `RibbonGraphB.SkeinCat` are both the skein category of an oriented
surface. An object of either is a finite set of framed, coloured and directed points of the surface.
There are two differences.

* The points of a `Canon.SkeinObject` are numbered, those of a `RibbonGraphB.SurfaceBoundary` are
  not.
* The framing vector of a point of a `Canon.SkeinObject` lies in the band of a vertical ribbon over
  the point, that of a `RibbonGraphB.SurfaceBoundary` is normal to the band. The two vectors are
  related by a quarter turn: direction, band vector and normal form a positive frame.

So the second objects are the first ones up to numbering: `Links5.SurfaceSkein.boundaryOf` is
surjective, and two objects have the same image exactly when they differ by a renumbering. This
file contains auxiliary definitions and lemmas only.
-/

open Set Bundle TopologicalSpace
open scoped Manifold

universe u w

noncomputable section

namespace Links5.SurfaceSkein

open Canon (SkeinObject)
open RibbonGraphB (SurfaceBoundary outward)

/-- The normal of the vertical ribbon with a given horizontal band vector, for a ribbon directed
upwards or downwards: the band vector turned to the left or to the right. -/
def normalOf (up : Bool) : (ℝ × ℝ) ≃ₗ[ℝ] ℝ × ℝ where
  toFun f := (-(outward up * f.2), outward up * f.1)
  map_add' f g := by ext <;> simp <;> ring
  map_smul' a f := by ext <;> simp <;> ring
  invFun f := (outward up * f.2, -(outward up * f.1))
  left_inv f := by cases up <;> ext <;> simp [outward]
  right_inv f := by cases up <;> ext <;> simp [outward]

variable {V : Type u} {M : Type w} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M]

/-- A point of an object with its colour and its direction, framed by the normal of the vertical
ribbon over it. -/
def framedPoint (X : SkeinObject V 𝓘(ℝ, ℝ × ℝ) M) (i : Fin X.size) :
    TangentBundle 𝓘(ℝ, ℝ × ℝ) M × V × Bool :=
  (⟨(X.point i).proj, normalOf (X.upward i) (X.point i).2⟩, X.colour i, X.upward i)

/-- The set of the points of an object, framed by normals. -/
def boundaryOf (X : SkeinObject V 𝓘(ℝ, ℝ × ℝ) M) :
    SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) (⊤ : Opens M) V where
  pts := range (framedPoint X)
  finite := finite_range _
  mem_surface _ _ := trivial
  framing_ne_zero := by
    rintro _ ⟨i, rfl⟩
    exact (map_ne_zero_iff _ (normalOf _).injective).2 (X.framing_ne_zero i)
  position_injective := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ h
    rw [X.injective_proj h]

/-- The normal determines the point of an object with its band vector, colour and direction. -/
theorem framedPoint_eq_iff {X Y : SkeinObject V 𝓘(ℝ, ℝ × ℝ) M} {i : Fin X.size}
    {j : Fin Y.size} : framedPoint X i = framedPoint Y j ↔
      X.point i = Y.point j ∧ X.colour i = Y.colour j ∧ X.upward i = Y.upward j := by
  obtain ⟨n, p, hp, hf, c, u⟩ := X
  obtain ⟨m, q, hq, hg, d, v⟩ := Y
  simp only [framedPoint, Prod.mk.injEq]
  constructor
  · rintro ⟨h, h₁, h₂⟩
    rw [h₂] at h
    obtain ⟨h₃, h₄⟩ := (TotalSpace.mk.injEq ..).mp h
    exact ⟨TotalSpace.ext h₃ (heq_of_eq ((normalOf (v j)).injective (eq_of_heq h₄))), h₁, h₂⟩
  · rintro ⟨h, h₁, h₂⟩
    rw [h, h₂]
    exact ⟨rfl, h₁, rfl⟩

/-- **Two objects have the same set of points framed by normals exactly when they differ by a
renumbering.** -/
theorem boundaryOf_eq_iff {X Y : SkeinObject V 𝓘(ℝ, ℝ × ℝ) M} :
    boundaryOf X = boundaryOf Y ↔ ∃ σ : Fin X.size ≃ Fin Y.size, ∀ i,
      X.point i = Y.point (σ i) ∧ X.colour i = Y.colour (σ i) ∧ X.upward i = Y.upward (σ i) := by
  have hX : Function.Injective (framedPoint X) := fun i j h =>
    X.injective_proj (congrArg (fun a => a.1.proj) h)
  have hY : Function.Injective (framedPoint Y) := fun i j h =>
    Y.injective_proj (congrArg (fun a => a.1.proj) h)
  simp only [← framedPoint_eq_iff]
  constructor
  · intro h
    have h' : range (framedPoint X) = range (framedPoint Y) := congrArg SurfaceBoundary.pts h
    let σ := (Equiv.ofInjective _ hX).trans
      ((Equiv.setCongr h').trans (Equiv.ofInjective _ hY).symm)
    refine ⟨σ, fun i => ?_⟩
    simp [σ, Equiv.apply_ofInjective_symm]
  · rintro ⟨σ, hσ⟩
    refine RibbonGraphB.SurfaceBoundary.ext_pts ?_
    show range (framedPoint X) = range (framedPoint Y)
    rw [← σ.surjective.range_comp]
    exact congrArg range (funext hσ)

/-- **Every finite set of framed, coloured and directed points is that of an object.** -/
theorem boundaryOf_surjective :
    Function.Surjective (boundaryOf : SkeinObject V 𝓘(ℝ, ℝ × ℝ) M → _) := fun A => by
  have := A.finite.to_subtype
  let e : A.pts ≃ Fin (Nat.card A.pts) := Finite.equivFin A.pts
  let X : SkeinObject V 𝓘(ℝ, ℝ × ℝ) M :=
    { size := Nat.card A.pts
      point := fun i => ⟨(e.symm i).1.1.proj, (normalOf (e.symm i).1.2.2).symm (e.symm i).1.1.2⟩
      injective_proj := fun i j h => e.symm.injective
        (Subtype.ext (A.position_injective _ (e.symm i).2 _ (e.symm j).2 h))
      framing_ne_zero := fun i => (map_ne_zero_iff _ (normalOf _).symm.injective).2
        (A.framing_ne_zero _ (e.symm i).2)
      colour := fun i => (e.symm i).1.2.1
      upward := fun i => (e.symm i).1.2.2 }
  refine ⟨X, RibbonGraphB.SurfaceBoundary.ext_pts ?_⟩
  have h : framedPoint X = fun i => (e.symm i).1 := funext fun i =>
    Prod.ext (TotalSpace.ext rfl (heq_of_eq ((normalOf _).apply_symm_apply _))) rfl
  show range (framedPoint X) = A.pts
  rw [h]
  exact (e.symm.surjective.range_comp _).trans Subtype.range_coe

end Links5.SurfaceSkein

end
