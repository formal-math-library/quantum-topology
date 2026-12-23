/-
The absolute signs of triangles under biholomorphisms of the surface.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.AbsoluteSigns.Proofs.HolomorphicMaps
import Canon.Lemmas.RefinedNotions.SignedNaturality.AbsoluteSigns.Proofs.TriangleSigns
import Canon.Lemmas.RefinedNotions.SignedNaturality.AbsoluteSigns.PushedGauges
import Canon.Lemmas.RefinedNotions.SignedNaturality.Persistence.PulledSigns

/-!
# Absolute signs of triangles and biholomorphisms

A biholomorphism of two surfaces carries the rigid frames of three families of circles to rigid
frames of their images.  So the triangles have the same absolute signs as their images.

## Main results

* `RefinedNotions.SignedNaturality.sign_triangleOrientation_comp`,
  `RefinedNotions.SignedNaturality.triangleSign_triangleOrientation_comp`: the absolute orientations
  and the signs of triangles.
-/

open Set HeegaardFloer HeegaardFloer.CurveFamily HeegaardFloer.ModuliTransport
open FarFloer.Signs FarFloer.Sutured FloerAnalysis FloerAnalysis.Orientation
open FarFloer.ContactIndependence (IsOverTriangle)
open scoped Manifold ContDiff

noncomputable section

namespace RefinedNotions.SignedNaturality

variable {S S' : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S'] [Nonempty S'] {d n : ℕ}
  (τ : S ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ S') {C : Fin n → Fin d → Circle → S}

/-- **The images of crossing families** are crossing families. -/
theorem AreCrossing.image (h : AreCrossing C) : AreCrossing fun i k => τ ∘ C i k where
  isSmoothFamily i := isSmoothFamily_comp τ (h.isSmoothFamily i)
  crosses i j hij :=
    crosses_comp τ (h.isSmoothFamily i).1 (h.isSmoothFamily j).1 (h.crosses i j hij)
  disjoint i j l hij hjl := by
    have hi := (realDiffeomorph (Transport.symMap (d := d) τ)).injective
    rw [← image_torus_comp, ← image_torus_comp, ← image_torus_comp]
    exact (congrArg (· ∩ _) (image_inter hi).symm).trans ((image_inter hi).symm.trans
      ((congrArg _ (h.disjoint i j l hij hjl)).trans (image_empty _)))

section Frames

variable (h : AreCrossing C) {i j l : Fin n} (hij : i < j) (hjl : j < l)

/-- The matrices of the rigid frames make rigid frames for the images. -/
def AreCrossing.imageFrame (i : Fin n) : RigidFrame (fun k => τ ∘ C i k)
    ((fun a k => τ ∘ a k) '' (C '' {j | j < i})) ((fun a k => τ ∘ a k) '' (C '' {j | i < j})) :=
  (h.frame i).comp τ (h.isSmoothFamily i).1
    (by
      rintro _ ⟨j, -, rfl⟩
      exact (h.isSmoothFamily j).1)
    (by
      rintro _ ⟨j, -, rfl⟩
      exact (h.isSmoothFamily j).1)

/-- **The frames of three families** are carried to those of the images. -/
theorem carriesTriple_triple :
    CarriesTriple (realDiffeomorph (Transport.symMap τ)) (h.triple hij hjl)
      ((h.imageFrame τ i).field.triple (h.imageFrame τ j).field (h.imageFrame τ l).field
        (isSmoothFamily_comp τ (h.isSmoothFamily i)) (isSmoothFamily_comp τ (h.isSmoothFamily j))
        (isSmoothFamily_comp τ (h.isSmoothFamily l)) ((h.image τ).crosses i j hij)
        ((h.image τ).crosses j l hjl) ((h.image τ).crosses i l (hij.trans hjl))
        (mem_image_of_mem _ ⟨j, hij, rfl⟩) (mem_image_of_mem _ ⟨l, hij.trans hjl, rfl⟩)
        (mem_image_of_mem _ ⟨i, hij, rfl⟩) (mem_image_of_mem _ ⟨l, hjl, rfl⟩)
        (mem_image_of_mem _ ⟨i, hij.trans hjl, rfl⟩) (mem_image_of_mem _ ⟨j, hjl, rfl⟩)) where
  smul z c w := by
    have e : Conjugation.diffeoDeriv (realDiffeomorph (Transport.symMap (d := d) τ)) z =
        (mfderiv 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) (symPart τ) z :
          (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)).restrictScalars ℝ :=
      mfderiv_real_eq ((mdifferentiable_symPart τ).mdifferentiableAt (mem_univ z))
    rw [e]
    exact ContinuousLinearMap.map_smul _ c w
  lower _ hz w := pushDeriv_frame τ (h.isSmoothFamily i).1 rfl hz w
  middle _ hz w := pushDeriv_frame τ (h.isSmoothFamily j).1 rfl hz w
  upper _ hz w := pushDeriv_frame τ (h.isSmoothFamily l).1 rfl hz w
  angle_ab _ hz := congrArg Prod.fst
    (crossingFrame_comp τ (h.isSmoothFamily i).1 (h.isSmoothFamily j).1 hz)
  angle_bc _ hz := congrArg Prod.fst
    (crossingFrame_comp τ (h.isSmoothFamily j).1 (h.isSmoothFamily l).1 hz)
  angle_ac _ hz := congrArg Prod.fst
    (crossingFrame_comp τ (h.isSmoothFamily i).1 (h.isSmoothFamily l).1 hz)

end Frames

variable {a b c : Fin d → Circle → S}

/-- The images of three crossing families cross. -/
theorem AreCrossing.image_three (h : AreCrossing ![a, b, c]) :
    AreCrossing ![fun k => τ ∘ a k, fun k => τ ∘ b k, fun k => τ ∘ c k] :=
  (h.image τ).three (i := 0) (j := 1) (l := 2) (by decide) (by decide)

variable (h : AreCrossing ![a, b, c])
  {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
  (hJab : IsTamedPath (torus (range ∘ a)) (torus (range ∘ b)) Jab)
  {Jab' Jbc' Jac' : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S' d)}
  (hJab' : IsTamedPath (torus (range ∘ fun k => τ ∘ a k)) (torus (range ∘ fun k => τ ∘ b k)) Jab')
  {x : ↥(torus (range ∘ a) ∩ torus (range ∘ b))} {y : ↥(torus (range ∘ b) ∩ torus (range ∘ c))}
  {v : ↥(torus (range ∘ a) ∩ torus (range ∘ c))}
  {ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c))
    (x : SymmetricProductSpace S d) y v}
  {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
  {K' : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S' d)}
  (hK : IsTamedTriangleFamily (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) K)
  (hK' : IsTamedTriangleFamily (torus (range ∘ fun k => τ ∘ a k))
    (torus (range ∘ fun k => τ ∘ b k)) (torus (range ∘ fun k => τ ∘ c k)) K')
  (hi : ∀ z, Intertwines (realDiffeomorph (Transport.symMap τ)) (fun _ => K z) fun _ => K' z)
include hK hK' hi

/-- **The absolute orientations of triangles are carried.** -/
theorem sign_triangleOrientation_comp {r : StripRep d (SymmetricProductSpace S d)}
    (hr : IsOverTriangle r K ψ) (β : StripBorder d) :
    (triangleOrientation (h.image_three τ) hJab' Jbc' Jac').sign
        (x := intersectionImage (image_torus_comp τ a) (image_torus_comp τ b) x)
        (y := intersectionImage (image_torus_comp τ b) (image_torus_comp τ c) y)
        (v := intersectionImage (image_torus_comp τ a) (image_torus_comp τ c) v)
        (triangleImage (realDiffeomorph (Transport.symMap τ)).toHomeomorph (image_torus_comp τ a)
          (image_torus_comp τ b) (image_torus_comp τ c) rfl rfl rfl ψ) K'
        (pushRep (realDiffeomorph (Transport.symMap τ)) r) β =
      (triangleOrientation h hJab Jbc Jac).sign ψ K r β := by
  have hr' := isOverTriangle_pushRep hi (image_torus_comp τ a) (image_torus_comp τ b)
    (image_torus_comp τ c) rfl rfl rfl hr
  have hc := carriesTriple_triple τ h (i := 0) (j := 1) (l := 2) (by decide) (by decide)
  have key := triangleOrientationSign_pushRep hi hK hc (image_torus_comp τ a)
    (image_torus_comp τ b) (image_torus_comp τ c) hr hK'
    (h.extendsLocally_triple (i := 0) (j := 1) (l := 2) (by decide) (by decide))
    (CrossingField.extendsLocally_triple ..) (isTriangleSignSystem_triangleSigns d).isModelSign β
  exact (sign_triangleOrientation
    (x := intersectionImage (image_torus_comp τ a) (image_torus_comp τ b) x)
    (y := intersectionImage (image_torus_comp τ b) (image_torus_comp τ c) y)
    (v := intersectionImage (image_torus_comp τ a) (image_torus_comp τ c) v) (h.image_three τ)
    hJab' Jbc' Jac' (h.imageFrame τ 0) (h.imageFrame τ 1) (h.imageFrame τ 2) _ _ _ _ _ _ hr' hK'
    β).trans (key.trans (sign_triangleOrientation h hJab Jbc Jac (h.frame 0) (h.frame 1)
      (h.frame 2) _ _ _ _ _ _ hr hK β).symm)

/-- **Triangles and their images have the same absolute signs.** -/
theorem triangleSign_triangleOrientation_comp
    (u : C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace S d)) :
    (triangleOrientation (h.image_three τ) hJab' Jbc' Jac').triangleSign
        (x := intersectionImage (image_torus_comp τ a) (image_torus_comp τ b) x)
        (y := intersectionImage (image_torus_comp τ b) (image_torus_comp τ c) y)
        (v := intersectionImage (image_torus_comp τ a) (image_torus_comp τ c) v) K'
        (triangleImage (realDiffeomorph (Transport.symMap τ)).toHomeomorph (image_torus_comp τ a)
          (image_torus_comp τ b) (image_torus_comp τ c) rfl rfl rfl ψ)
        (compEquiv (realDiffeomorph (Transport.symMap τ)) u) =
      (triangleOrientation h hJab Jbc Jac).triangleSign K ψ u :=
  triangleSign_comp _ _ _ hi _ _ hK hK' rfl rfl rfl hK hK'
    (fun _ hr β _ => sign_triangleOrientation_comp τ h hJab hJab' hK hK' hi hr β) u

end RefinedNotions.SignedNaturality

end
