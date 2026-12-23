/-
The points of a tensor product of objects over a cylinder.
-/
import Canon.RibbonGraph.Cylinder

/-!
# The points of a tensor product over a cylinder

Over a cylinder a tensor product of objects has as many points as its two factors together: the
two moves along the fibres are injective and their images lie in different halves of the
cylinder. The tensor product of an object with the empty object has the points of the object,
moved into one half of the cylinder. If the object has a point this is another object: the point
with the largest coordinate of `[0, 1]` is moved to a smaller one, and the point with the
smallest coordinate to a larger one.
-/

open Set Bundle TopologicalSpace

open scoped ContDiff Manifold

universe u

namespace RibbonGraphB

variable {C : Type u} {N : Type*} [TopologicalSpace N] [ChartedSpace (ℝ × ℝ) (N × ℝ)]
  {J : Opens N}

/-- A move along the fibres by a non-constant affine map is injective on framed points. -/
theorem fibreMove_injective (a : ℝ) {b : ℝ} (hb : b ≠ 0) :
    Function.Injective (fibreMove (N := N) a b) := by
  rintro ⟨p, v⟩ ⟨p', v'⟩ h
  have h1 : (p.1, a + b * p.2) = (p'.1, a + b * p'.2) :=
    congrArg (fun ξ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (N × ℝ) => ξ.proj) h
  have h2 : ((v : ℝ × ℝ).1, b * (v : ℝ × ℝ).2) = ((v' : ℝ × ℝ).1, b * (v' : ℝ × ℝ).2) :=
    congrArg (fun ξ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (N × ℝ) => (ξ.snd : ℝ × ℝ)) h
  rw [Prod.mk.injEq] at h1 h2
  have hp : p = p' := Prod.ext h1.1 (mul_left_cancel₀ hb (add_left_cancel h1.2))
  subst hp
  have hv : (v : ℝ × ℝ) = v' := Prod.ext h2.1 (mul_left_cancel₀ hb h2.2)
  exact congrArg (Bundle.TotalSpace.mk p) hv

/-- A tensor product has as many points as its two factors together. -/
theorem SurfaceBoundary.ncard_tensor_pts
    (A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) (cylinderOpens J) C) :
    (A.tensor B).pts.ncard = A.pts.ncard + B.pts.ncard := by
  have hinj : ∀ (a : ℝ) {b : ℝ}, b ≠ 0 → Function.Injective
      (fun z : TangentBundle 𝓘(ℝ, ℝ × ℝ) (N × ℝ) × C × Bool => (fibreMove a b z.1, z.2)) := by
    intro a b hb z z' h
    rw [Prod.mk.injEq] at h
    exact Prod.ext (fibreMove_injective a hb h.1) h.2
  have hd : Disjoint ((fun z : TangentBundle 𝓘(ℝ, ℝ × ℝ) (N × ℝ) × C × Bool =>
      (fibreMove 0 (1 / 2) z.1, z.2)) '' A.pts) ((fun z : TangentBundle 𝓘(ℝ, ℝ × ℝ) (N × ℝ) ×
        C × Bool => (fibreMove (1 / 2) (1 / 2) z.1, z.2)) '' B.pts) := by
    rw [Set.disjoint_left]
    rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, e⟩
    have h1 : a.1.proj.2 < 1 := (A.mem_surface a ha).2.2
    have h2 : 0 < b.1.proj.2 := (B.mem_surface b hb).2.1
    have h3 : 1 / 2 + 1 / 2 * b.1.proj.2 = 0 + 1 / 2 * a.1.proj.2 :=
      congrArg (fun z : TangentBundle 𝓘(ℝ, ℝ × ℝ) (N × ℝ) × C × Bool => z.1.proj.2) e
    linarith
  show (_ ∪ _ : Set _).ncard = _
  rw [Set.ncard_union_eq hd (A.finite.image _) (B.finite.image _),
    Set.ncard_image_of_injective _ (hinj 0 (by norm_num)),
    Set.ncard_image_of_injective _ (hinj (1 / 2) (by norm_num))]

/-- The tensor product with the empty object on the left has the points of the object, moved
into the half `s > 1 / 2`, and on the right the points moved into the half `s < 1 / 2`. -/
theorem SurfaceBoundary.tensor_empty_pts
    (A : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) (cylinderOpens J) C) :
    ((SurfaceBoundary.empty (cylinderOpens J) C).tensor A).pts =
        (fun a => (fibreMove (1 / 2) (1 / 2) a.1, a.2)) '' A.pts ∧
      (A.tensor (SurfaceBoundary.empty (cylinderOpens J) C)).pts =
        (fun a => (fibreMove 0 (1 / 2) a.1, a.2)) '' A.pts := by
  constructor
  · show _ '' (∅ : Set _) ∪ _ = _
    rw [image_empty, empty_union]
  · show _ ∪ _ '' (∅ : Set _) = _
    rw [image_empty, union_empty]

/-- The tensor product of an object with a point and of the empty object, on either side, is
another object. -/
theorem SurfaceBoundary.tensor_empty_ne (A : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) (cylinderOpens J) C)
    (hA : A.pts.Nonempty) :
    (SurfaceBoundary.empty (cylinderOpens J) C).tensor A ≠ A ∧
      A.tensor (SurfaceBoundary.empty (cylinderOpens J) C) ≠ A := by
  constructor
  · intro e
    obtain ⟨a, ha, hmax⟩ := Set.exists_max_image A.pts (fun z => z.1.proj.2) A.finite hA
    have hmem : (fibreMove (1 / 2) (1 / 2) a.1, a.2) ∈ A.pts := by
      have h := A.tensor_empty_pts.1
      rw [e] at h
      rw [h]
      exact ⟨a, ha, rfl⟩
    have h1 := hmax _ hmem
    have h2 : a.1.proj.2 < 1 := (A.mem_surface a ha).2.2
    have h3 : (fibreMove (1 / 2) (1 / 2) a.1).proj.2 = 1 / 2 + 1 / 2 * a.1.proj.2 := rfl
    have h4 : (fibreMove (1 / 2) (1 / 2) a.1).proj.2 ≤ a.1.proj.2 := h1
    rw [h3] at h4
    linarith
  · intro e
    obtain ⟨a, ha, hmin⟩ := Set.exists_min_image A.pts (fun z => z.1.proj.2) A.finite hA
    have hmem : (fibreMove 0 (1 / 2) a.1, a.2) ∈ A.pts := by
      have h := A.tensor_empty_pts.2
      rw [e] at h
      rw [h]
      exact ⟨a, ha, rfl⟩
    have h1 := hmin _ hmem
    have h2 : 0 < a.1.proj.2 := (A.mem_surface a ha).2.1
    have h3 : (fibreMove 0 (1 / 2) a.1).proj.2 = 0 + 1 / 2 * a.1.proj.2 := rfl
    have h4 : a.1.proj.2 ≤ (fibreMove 0 (1 / 2) a.1).proj.2 := h1
    rw [h3] at h4
    linarith

end RibbonGraphB
