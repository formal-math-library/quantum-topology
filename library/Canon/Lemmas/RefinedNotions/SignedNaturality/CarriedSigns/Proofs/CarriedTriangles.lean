/-
Signed numbers of triangles of families of circles and of their images.
-/
import Canon.Lemmas.HeegaardFloer.Conjugation.SymmetricProduct
import Canon.Lemmas.RefinedNotions.SignedNaturality.AbsoluteSigns.Proofs.HolomorphicTriangles
import Canon.Lemmas.RefinedNotions.SignedNaturality.CarriedSigns.ImageTriangles
import Canon.Lemmas.RefinedNotions.SignedNaturality.HatCounts.ClassTwist
import Canon.Lemmas.RefinedNotions.SignedNaturality.HatCounts.Proofs.AbsoluteRule
import Canon.Lemmas.RefinedNotions.SignedNaturality.Persistence.CorrespondingCounts

/-!
# Carried numbers of triangles

A biholomorphism of surfaces carries three families of circles and a family of almost complex
structures to others.  With the absolute signs, twisted by maps of the surfaces to the circle that
correspond, the numbers of triangles are the same.

## Main results

* `RefinedNotions.SignedNaturality.levelCount_triangle_comp`: the numbers of triangles.
-/

open Set HeegaardFloer HeegaardFloer.CurveFamily HeegaardFloer.ModuliTransport
open FarFloer.Signs FarFloer.Sutured FloerAnalysis FloerAnalysis.Orientation
open FloerTheory.SignedRectangles (levelCount)
open FloerAnalysis.Degeneration (Gen)
open scoped Manifold ContDiff

noncomputable section

namespace RefinedNotions.SignedNaturality

variable {S S' : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S'] [Nonempty S'] {d : ℕ}
  (τ : S ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ S')

/-- The product of the values at the points of a carried tuple. -/
theorem productMap_symMap (W : C(S', Circle)) (q : SymmetricProductSpace S d) :
    ClassExistence.productMap W (Transport.symMap τ q) =
      ClassExistence.productMap (W.comp ⟨τ, τ.continuous⟩) q := by
  obtain ⟨p, rfl⟩ := SymmetricProductSpace.mk_surjective q
  exact (congrArg (ClassExistence.productMap W) (Transport.symMap_mk τ p)).trans
    ((ClassExistence.productMap_mk _ _).trans
      (ClassExistence.productMap_mk (W.comp ⟨τ, τ.continuous⟩) p).symm)

variable {τ} {a b c : Fin d → Circle → S} (h : AreCrossing ![a, b, c])
  {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
  {K' : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S' d)}
  (hK : IsTamedTriangleFamily (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) K)
  (hK' : IsTamedTriangleFamily (torus (range ∘ fun k => τ ∘ a k))
    (torus (range ∘ fun k => τ ∘ b k)) (torus (range ∘ fun k => τ ∘ c k)) K')
  (hi : ∀ z, IntertwinesPaths τ (fun _ => K z) fun _ => K' z)
include h hK hK' hi

/-- **The numbers of triangles are carried** by biholomorphisms. -/
theorem levelCount_triangle_comp {W : C(S, Circle)} {W' : C(S', Circle)}
    (hW : ∀ p, W' (τ p) = W p) {A : Set (Fin d → Circle → S)} {A' : Set (Fin d → Circle → S')}
    (ha : a ∈ A ↔ (fun k => τ ∘ a k) ∈ A') (hb : b ∈ A ↔ (fun k => τ ∘ b k) ∈ A')
    (hc : c ∈ A ↔ (fun k => τ ∘ c k) ∈ A') {x : Gen a b} {y : Gen b c} {v : Gen a c}
    {x' : Gen (fun k => τ ∘ a k) fun k => τ ∘ b k}
    {y' : Gen (fun k => τ ∘ b k) fun k => τ ∘ c k} {v' : Gen (fun k => τ ∘ a k) fun k => τ ∘ c k}
    (hx : Carries τ x.1 x'.1) (hy : Carries τ y.1 y'.1) (hv : Carries τ v.1 v'.1) (w : S) :
    levelCount (fun t : Weighted.Triangle (fun k => τ ∘ a k) (fun k => τ ∘ b k) (fun k => τ ∘ c k)
        K' x' y' v' => ((absoluteRule S' d).twist (classTwist W' A')).triangle t)
        (fun t => IsTriangleMultiplicity (τ w) t.1.1) 0 =
      levelCount (fun t : Weighted.Triangle a b c K x y v =>
        ((absoluteRule S d).twist (classTwist W A)).triangle t)
        (fun t => IsTriangleMultiplicity w t.1.1) 0 := by
  obtain rfl : W'.comp ⟨τ, τ.continuous⟩ = W := ContinuousMap.ext hW
  have hcar : ∀ {q q'}, Carries τ q q' → realDiffeomorph (Transport.symMap (d := d) τ) q = q' :=
    fun {q q'} hq => (Conjugation.carries_iff_eq τ.toHomeomorph q q').1 hq
  obtain rfl : intersectionImage (image_torus_comp τ a) (image_torus_comp τ b) x = x' :=
    Subtype.ext (hcar hx)
  obtain rfl : intersectionImage (image_torus_comp τ b) (image_torus_comp τ c) y = y' :=
    Subtype.ext (hcar hy)
  obtain rfl : intersectionImage (image_torus_comp τ a) (image_torus_comp τ c) v = v' :=
    Subtype.ext (hcar hv)
  replace hi : ∀ z, Intertwines (realDiffeomorph (Transport.symMap τ)) (fun _ => K z)
      fun _ => K' z := fun z _ u v => by
    obtain ⟨F, hF, hFK⟩ := hi z
    obtain rfl : F = Transport.symMap (d := d) τ := funext fun u => (hcar (hF u)).symm
    exact hFK 0 ⟨le_rfl, zero_le_one⟩ u v
  have hr : ∀ (a : Fin d → Circle → S) k, (range ∘ fun k => τ ∘ a k) k = τ '' (range ∘ a) k :=
    fun a k => range_comp τ (a k)
  have hp : ((1 : ℝ), (0 : ℝ)) ∈ triangleStrip :=
    ⟨⟨⟨zero_le_one, le_rfl⟩, mem_univ _⟩, fun h => by simp at h⟩
  have hJ := hK.isTamedPath_comp (γ := fun _ => (1, 0)) contDiffOn_const
    (fun _ _ => hp) (mem_insert _ _) (mem_insert_of_mem _ (mem_insert _ _))
  have hJ' := hK'.isTamedPath_comp (γ := fun _ => (1, 0)) contDiffOn_const
    (fun _ _ => hp) (mem_insert _ _) (mem_insert_of_mem _ (mem_insert _ _))
  have hex : ∃ J, IsTamedPath (torus (range ∘ a)) (torus (range ∘ b)) J := ⟨_, hJ⟩
  have hex' : ∃ J, IsTamedPath (torus (range ∘ fun k => τ ∘ a k))
    (torus (range ∘ fun k => τ ∘ b k)) J := ⟨_, hJ'⟩
  refine levelCount_triangle_eq _ _ (triangleImage
    (realDiffeomorph (Transport.symMap (d := d) τ)).toHomeomorph (image_torus_comp τ a)
    (image_torus_comp τ b) (image_torus_comp τ c) rfl rfl rfl)
    (fun ψ _ => ⟨isTriangleIndex_symMap_iff (hr a) (hr b) (hr c) _ _ _ rfl rfl rfl ψ 0,
      isTriangleMultiplicity_symMap_iff _ _ _ rfl rfl rfl ψ w 0⟩) fun ψ h₀ h₁ hm =>
    ⟨_, bijOn_comp_triangleModuli _ _ _ hi rfl rfl rfl ψ, fun u hu hu' => ?_⟩
  have e₁ : (absoluteRule S d).triangle (x := x) (y := y) (v := v) ⟨⟨ψ, h₀⟩, u, hu⟩ = _ :=
    dif_pos ⟨h, hex⟩
  have e₂ : (absoluteRule S' d).triangle
    (x := intersectionImage (image_torus_comp τ a) (image_torus_comp τ b) x)
    (y := intersectionImage (image_torus_comp τ b) (image_torus_comp τ c) y)
    (v := intersectionImage (image_torus_comp τ a) (image_torus_comp τ c) v)
    ⟨⟨_, h₁⟩, _, hu'⟩ = _ := dif_pos ⟨h.image_three τ, hex'⟩
  have e₃ := triangleSign_triangleOrientation_comp τ h hex.choose_spec hex'.choose_spec
    (Jbc := hex.choose) (Jac := hex.choose) (Jbc' := hex'.choose) (Jac' := hex'.choose) hK hK' hi
    (ψ := ψ) u
  refine congrArg₂ (fun (ε : ℤˣ) (z : ℤ) => (ε : ℤ) * z) ?_ (e₂.trans (e₃.trans e₁.symm))
  obtain ⟨⟨w, hw⟩, rfl⟩ := Quot.exists_rep ψ
  exact triangle_classTwist_comp (F := ⟨Transport.symMap τ, (Transport.symMap τ).continuous⟩)
    (productMap_symMap τ W') ha hb hc hw _

end RefinedNotions.SignedNaturality
