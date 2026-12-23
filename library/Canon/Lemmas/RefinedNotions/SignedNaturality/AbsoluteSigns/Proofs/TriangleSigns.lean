/-
Orientations of triangles that depend on the circles alone.
-/
import Canon.Lemmas.FloerApplications.ContactIndependence.TriangleSignUnique
import Canon.Lemmas.FloerApplications.Signs.Triangle.Twist
import Canon.Lemmas.FloerTheory.InfinityPrime.Proofs.QuadrupleSystems
import Canon.Lemmas.RefinedNotions.SignedNaturality.AbsoluteSigns.CrossingFamilies
import Canon.Lemmas.RefinedNotions.SignedNaturality.AbsoluteSigns.DiscSigns

/-!
# Absolute orientations of triangles

The system of signs on the triangle over the steady system on the strip orients, in rigid frames,
the triangles of three families of circles.  These orientations are coherent with those of the discs
of the three pairs, and like them they depend on the parametrised circles alone.

## Main definitions

* `RefinedNotions.SignedNaturality.triangleOrientation`: the orientations of triangles.

## Main results

* `RefinedNotions.SignedNaturality.sign_triangleOrientation`,
  `RefinedNotions.SignedNaturality.triangleSign_triangleOrientation`: the signs in any rigid frames.
-/

open Set HeegaardFloer HeegaardFloer.CurveFamily FarFloer.Signs FloerAnalysis
open FarFloer.ContactIndependence FloerTheory.InfinityPrime FloerAnalysis.Orientation
open scoped Manifold ContDiff

noncomputable section

namespace RefinedNotions.SignedNaturality

section Congr

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Ta Tb Tc : Set X}
  {𝒥₁ 𝒥₂ 𝒥₃ 𝒥₁' 𝒥₂' 𝒥₃' : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)}
  {o₁ : CoherentOrientation 𝒥₁ Ta Tb} {o₂ : CoherentOrientation 𝒥₂ Tb Tc}
  {o₃ : CoherentOrientation 𝒥₃ Ta Tc} {o₁' : CoherentOrientation 𝒥₁' Ta Tb}
  {o₂' : CoherentOrientation 𝒥₂' Tb Tc} {o₃' : CoherentOrientation 𝒥₃' Ta Tc}
  {J₁ J₂ J₃ J₁' J₂' J₃' : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
  {𝒦 𝒦' : Set (EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X)} {G G' : Set ↥(Ta ∩ Tb)}

variable (o : TriangleOrientation o₁ o₂ o₃ J₁ J₂ J₃ 𝒦 G)
  (o' : TriangleOrientation o₁' o₂' o₃' J₁' J₂' J₃' 𝒦' G')
  {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X} (hK : K ∈ 𝒦) (hK' : K ∈ 𝒦') {x : ↥(Ta ∩ Tb)}
  {y : ↥(Tb ∩ Tc)} {v : ↥(Ta ∩ Tc)} {ψ : TriangleClass Ta Tb Tc (x : X) y v}
include hK hK'

/-- Systems whose signs at the families of both have one ratio give the triangles that ratio. -/
theorem triangleSign_eq_mul_of_sign_eq {c : ℤ}
    (h : ∀ (r : StripRep d X) (β : StripBorder d), IsOverTriangle r K ψ →
      o'.sign ψ K r β = c * o.sign ψ K r β) (u : C(Metric.closedBall (0 : ℂ) 1, X)) :
    o'.triangleSign K ψ u = c * o.triangleSign K ψ u := by
  by_cases hs : ∃ ε, o.HasTriangleSign K ψ u ε
  · obtain ⟨_, hs⟩ := hs
    obtain ⟨-, hu, r, β, hr, hmap, hlin, hm, hn, hβ, rfl⟩ := id hs
    rw [o.triangleSign_eq hs, o'.triangleSign_eq ⟨hK', hu, r, β, hr, hmap, hlin, hm, hn, hβ,
      h r β hr⟩]
  · rw [o.triangleSign_eq_zero (not_exists.1 hs), mul_zero, o'.triangleSign_eq_zero]
    rintro _ ⟨-, hu, r, β, hr, hmap, hlin, hm, hn, hβ, -⟩
    exact hs ⟨_, hK, hu, r, β, hr, hmap, hlin, hm, hn, hβ, rfl⟩

/-- Systems whose signs agree at the families of both give every triangle one sign. -/
theorem triangleSign_eq_of_sign_eq (h : ∀ (r : StripRep d X) (β : StripBorder d),
      IsOverTriangle r K ψ → o'.sign ψ K r β = o.sign ψ K r β)
    (u : C(Metric.closedBall (0 : ℂ) 1, X)) : o'.triangleSign K ψ u = o.triangleSign K ψ u := by
  simpa using triangleSign_eq_mul_of_sign_eq o o' hK hK' (c := 1) (by simpa using h) u

end Congr

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b c : Fin d → Circle → S} {L L' L'' U U' U'' : Set (Fin d → Circle → S)}
  (h : AreCrossing ![a, b, c])

/-- The frames of some families give the absolute orientations. -/
theorem hasSignRatio_discOrientation {n : ℕ} {C : Fin n → Fin d → Circle → S} (h : AreCrossing C)
    {i j : Fin n} (hij : i < j) {x y : ↥(torus (range ∘ C i) ∩ torus (range ∘ C j))}
    (φ : WhitneyClass (torus (range ∘ C i)) (torus (range ∘ C j))
      (x : SymmetricProductSpace S d) y) :
    HasSignRatio (orientationOfSigns (P := {J | IsTamedPath _ _ J}) (isSignSystem_stripSigns d)
        (isNormalised_stripSigns d) (h.extendsLocally_tori hij) fun _ hJ => hJ)
      (discOrientation (h.isSmoothFamily i) (h.isSmoothFamily j) (h.crosses i j hij)) φ 1 :=
  fun J r hJ hr β _ => by
    rw [Units.val_one, one_mul]
    exact sign_discOrientation _ _ _ (h.frame i) (h.frame j) _ _ hr hJ β

variable {Jab : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
  (hJab : IsTamedPath (torus (range ∘ a)) (torus (range ∘ b)) Jab)
  (Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))

include hJab in
/-- The frames of three families orient their triangles. -/
theorem exists_triangleOrientation : ∃ O : TriangleOrientation
    (discOrientation (a := a) (b := b) (h.isSmoothFamily 0) (h.isSmoothFamily 1)
      (h.crosses 0 1 (by decide)))
    (discOrientation (a := b) (b := c) (h.isSmoothFamily 1) (h.isSmoothFamily 2)
      (h.crosses 1 2 (by decide)))
    (discOrientation (a := a) (b := c) (h.isSmoothFamily 0) (h.isSmoothFamily 2)
      (h.crosses 0 2 (by decide))) Jab Jbc Jac
    {K | IsTamedTriangleFamily (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) K} ∅,
    ∀ ⦃x : ↥(torus (range ∘ a) ∩ torus (range ∘ b))⦄ ⦃y : ↥(torus (range ∘ b) ∩ torus (range ∘ c))⦄
      ⦃v : ↥(torus (range ∘ a) ∩ torus (range ∘ c))⦄ (ψ : TriangleClass (torus (range ∘ a))
        (torus (range ∘ b)) (torus (range ∘ c)) (x : SymmetricProductSpace S d) y v) K r β,
      O.sign ψ K r β = triangleOrientationSign (triangleSigns d)
        (h.triple (i := 0) (j := 1) (l := 2) (by decide) (by decide)) (x : _) y v K r β := by
  obtain ⟨O, hO⟩ := exists_triangleOrientation_sign
    (h.extendsLocally_triple (i := 0) (j := 1) (l := 2) (by decide) (by decide))
    (isSignSystem_stripSigns d) (isNormalised_stripSigns d) (isTriangleSignSystem_triangleSigns d)
    (P₁ := {J | IsTamedPath _ _ J}) (P₂ := {J | IsTamedPath _ _ J}) (P₃ := {J | IsTamedPath _ _ J})
    (fun _ h => h) (fun _ h => h) (fun _ h => h) hJab Jbc Jac
  exact ⟨twistTriangle O (fun _ _ _ _ => 1)
    (fun _ _ φ => hasSignRatio_discOrientation h (i := 0) (j := 1) (by decide) φ)
    (fun _ _ φ => hasSignRatio_discOrientation h (i := 1) (j := 2) (by decide) φ)
    (fun _ _ φ => hasSignRatio_discOrientation h (i := 0) (j := 2) (by decide) φ)
    (fun _ _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ => rfl),
    fun _ _ _ ψ K r β => (one_mul _).trans (hO ψ K r β)⟩

/-- The *absolute orientations* of the triangles of three families of circles. -/
def triangleOrientation : TriangleOrientation
    (discOrientation (a := a) (b := b) (h.isSmoothFamily 0) (h.isSmoothFamily 1)
      (h.crosses 0 1 (by decide)))
    (discOrientation (a := b) (b := c) (h.isSmoothFamily 1) (h.isSmoothFamily 2)
      (h.crosses 1 2 (by decide)))
    (discOrientation (a := a) (b := c) (h.isSmoothFamily 0) (h.isSmoothFamily 2)
      (h.crosses 0 2 (by decide))) Jab Jbc Jac
    {K | IsTamedTriangleFamily (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) K} ∅ :=
  (exists_triangleOrientation h hJab Jbc Jac).choose

variable (A : RigidFrame a L U) (B : RigidFrame b L' U') (C : RigidFrame c L'' U'') (hUb : b ∈ U)
  (hUc : c ∈ U) (hLa : a ∈ L') (hUc' : c ∈ U') (hLa' : a ∈ L'') (hLb : b ∈ L'')
  {x : ↥(torus (range ∘ a) ∩ torus (range ∘ b))} {y : ↥(torus (range ∘ b) ∩ torus (range ∘ c))}
  {v : ↥(torus (range ∘ a) ∩ torus (range ∘ c))}
  {ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c))
    (x : SymmetricProductSpace S d) y v}
  {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}

/-- **The absolute orientations of triangles** in any rigid frames. -/
theorem sign_triangleOrientation {r : StripRep d (SymmetricProductSpace S d)}
    (hr : IsOverTriangle r K ψ) (hK : IsTamedTriangleFamily (torus (range ∘ a)) (torus (range ∘ b))
      (torus (range ∘ c)) K) (β : StripBorder d) :
    (triangleOrientation h hJab Jbc Jac).sign ψ K r β =
      triangleOrientationSign (triangleSigns d) (A.field.triple B.field C.field (h.isSmoothFamily 0)
        (h.isSmoothFamily 1) (h.isSmoothFamily 2) (h.crosses 0 1 (by decide))
        (h.crosses 1 2 (by decide)) (h.crosses 0 2 (by decide)) hUb hUc hLa hUc' hLa' hLb)
        (x : _) y v K r β :=
  ((exists_triangleOrientation h hJab Jbc Jac).choose_spec ψ K r β).trans
    (triangleOrientationSign_eq_of_rigid _ _ _ _ _ _
      (isTriangleSignSystem_triangleSigns d).isModelSign A B C hUb hUc hLa hUc' hLa' hLb (h.frame 0)
      (h.frame 1) (h.frame 2) _ _ _ _ _ _ hr hK β)

/-- **The absolute signs of triangles** in the frames of some families that contain the three. -/
theorem triangleSign_triangleOrientation {n : ℕ} {C : Fin n → Fin d → Circle → S}
    (h : AreCrossing C) {i j l : Fin n} (hij : i < j) (hjl : j < l)
    {𝒥₁ 𝒥₂ 𝒥₃ : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))}
    {o₁ : CoherentOrientation 𝒥₁ (torus (range ∘ C i)) (torus (range ∘ C j))}
    {o₂ : CoherentOrientation 𝒥₂ (torus (range ∘ C j)) (torus (range ∘ C l))}
    {o₃ : CoherentOrientation 𝒥₃ (torus (range ∘ C i)) (torus (range ∘ C l))}
    {J₁ J₂ J₃ J Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
    {𝒦 : Set (EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))}
    {G : Set ↥(torus (range ∘ C i) ∩ torus (range ∘ C j))}
    (O : TriangleOrientation o₁ o₂ o₃ J₁ J₂ J₃ 𝒦 G)
    (hJ : IsTamedPath (torus (range ∘ C i)) (torus (range ∘ C j)) J)
    {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)} (hK : K ∈ 𝒦)
    (hK' : IsTamedTriangleFamily (torus (range ∘ C i)) (torus (range ∘ C j))
      (torus (range ∘ C l)) K)
    {x : ↥(torus (range ∘ C i) ∩ torus (range ∘ C j))}
    {y : ↥(torus (range ∘ C j) ∩ torus (range ∘ C l))}
    {v : ↥(torus (range ∘ C i) ∩ torus (range ∘ C l))}
    {ψ : TriangleClass (torus (range ∘ C i)) (torus (range ∘ C j)) (torus (range ∘ C l))
      (x : SymmetricProductSpace S d) y v}
    (hO : ∀ r β, O.sign ψ K r β =
      triangleOrientationSign (triangleSigns d) (h.triple hij hjl) (x : _) y v K r β)
    (u : C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace S d)) :
    O.triangleSign K ψ u =
      (triangleOrientation (h.three hij hjl) hJ Jbc Jac).triangleSign K ψ u :=
  triangleSign_eq_of_sign_eq _ _ hK' hK (fun r β hr => (hO r β).trans
    (sign_triangleOrientation (h.three hij hjl) hJ Jbc Jac (h.frame i) (h.frame j) (h.frame l)
      _ _ _ _ _ _ hr hK' β).symm) u

end RefinedNotions.SignedNaturality

end
