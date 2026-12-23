/-
The signed triangle maps for systems of orientations with other signs at the generators.
-/
import Canon.Lemmas.HeegaardFloer.Conjugation.Matching
import Canon.Lemmas.StatementNotions.SignedTriangleMap.GeneratorSigns
import Canon.Lemmas.StatementNotions.SignedTriangleMap.InducedMaps
import Canon.Lemmas.StatementNotions.SignedTriangleMap.SignMatching

/-!
# Signed triangle maps and signs at the generators

Where the systems of orientations of two diagrams differ from given ones by signs at the generators,
each triangle counts with the product of its old sign and those of its corners.  So the maps of a
change of the circles differ by the signs.

## Main results

* `StatementNotions.hasCoefficients_iff`: maps with given coefficients as induced maps.
* `StatementNotions.IsSignedUpperMap.ofTriple.signs`: the maps of a triple.
* `StatementNotions.IsSignedUpperMap.signs`: the maps for the upper circles.
* `StatementNotions.IsSignedLowerMap.signs`: the maps for the lower circles.
-/

open scoped Manifold ContDiff Polynomial
open FarFloer.ContactIndependence FloerAnalysis FloerAnalysis.Orientation HeegaardFloer Set

noncomputable section

namespace StatementNotions

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b c : Fin d → Set S}
  {𝒥ab 𝒥bc 𝒥ac : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))}
  {oab oab' : CoherentOrientation 𝒥ab (torus a) (torus b)}
  {obc obc' : CoherentOrientation 𝒥bc (torus b) (torus c)}
  {oac oac' : CoherentOrientation 𝒥ac (torus a) (torus c)}
  {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
  {𝒦 : Set (EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))}
  {P : Set ↥(torus a ∩ torus b)} {τ : TriangleOrientation oab obc oac Jab Jbc Jac 𝒦 P}
  {τ' : TriangleOrientation oab' obc' oac' Jab Jbc Jac 𝒦 P}

/-- Signs that depend on the corners alone multiply the counts. -/
theorem levelCount_signs {x : ↥(torus a ∩ torus b)} {y : ↥(torus b ∩ torus c)}
    {v : ↥(torus a ∩ torus c)} {σ : ℤˣ}
    {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
    (h : ∀ (ψ : TriangleClass (torus a) (torus b) (torus c) (x : SymmetricProductSpace S d) y v) u,
      τ'.triangleSign K ψ u = σ * τ.triangleSign K ψ u) (z : S) (n : ℤ) :
    τ'.levelCount z K x y v n = σ * τ.levelCount z K x y v n := by
  unfold TriangleOrientation.levelCount TriangleOrientation.signedCount
  rw [mul_finsum]
  refine finsum_congr fun ψ => ?_
  split_ifs
  · rw [mul_finsum_mem]
    exact finsum_congr fun u => finsum_congr fun _ => h ψ u
  · rw [mul_zero]

section Coefficients

variable {S' : Type*} [TopologicalSpace S'] {d' : ℕ} {h : S → S'}
  {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
  {w : SymmetricProductSpace S' d'} {σ : ℤˣ} {z : S} {n : ℤ}

/-- Signs multiply the coefficients of `x ↦ f(x ⊗ θ)`. -/
theorem middleCoefficient_signs {x : ↥(torus a ∩ torus b)}
    (hs : ∀ (y : ↥(torus b ∩ torus c)) (v : ↥(torus a ∩ torus c)), Carries h v.1 w →
      ∀ (ψ : TriangleClass (torus a) (torus b) (torus c) (x : SymmetricProductSpace S d) y v) u,
        τ'.triangleSign K ψ u = σ * τ.triangleSign K ψ u)
    (θ : ↥(torus b ∩ torus c) × ↥(Iic (0 : ℤ)) →₀ ℤ) :
    middleCoefficient τ' z K h θ 1 x w n = σ * middleCoefficient τ z K h θ 1 x w n := by
  unfold middleCoefficient
  rw [mul_finsum]
  refine finsum_congr fun v => ?_
  split_ifs with hv
  · simp only [Finsupp.sum, Pi.one_apply, Units.val_one, one_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [levelCount_signs (hs q.1 v hv), mul_left_comm]
  · rw [mul_zero]

/-- Signs multiply the coefficients of `x ↦ f(θ ⊗ x)`. -/
theorem firstCoefficient_signs {y : ↥(torus b ∩ torus c)}
    (hs : ∀ (x : ↥(torus a ∩ torus b)) (v : ↥(torus a ∩ torus c)), Carries h v.1 w →
      ∀ (ψ : TriangleClass (torus a) (torus b) (torus c) (x : SymmetricProductSpace S d) y v) u,
        τ'.triangleSign K ψ u = σ * τ.triangleSign K ψ u)
    (θ : ↥(torus a ∩ torus b) × ↥(Iic (0 : ℤ)) →₀ ℤ) :
    firstCoefficient τ' z K h θ 1 y w n = σ * firstCoefficient τ z K h θ 1 y w n := by
  unfold firstCoefficient
  rw [mul_finsum]
  refine finsum_congr fun v => ?_
  split_ifs with hv
  · simp only [Finsupp.sum, Pi.one_apply, Units.val_one, one_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [levelCount_signs (hs q.1 v hv), mul_left_comm]
  · rw [mul_zero]

end Coefficients

section Maps

variable {X X' : BasedThreeManifold} {D : AnalyticDiagram X.orientation}
  {D' : AnalyticDiagram X'.orientation} {J : D.StructurePath} {J' : D'.StructurePath} {f : Flavour}
  {o o₁ : D.Orientations} {o' o₁' : D'.Orientations} {ε : D.Generator → ℤˣ}
  {ε' : D'.Generator → ℤˣ}

/-- The maps with the coefficients `F` are those induced by the map of chains that `F` gives. -/
theorem hasCoefficients_iff {G : Set D.Generator} {G' : Set D'.Generator} {F : G → G' → ℤ → ℤ}
    {e : D.integralHomology o J f G →ₗ[ℤ[X]] D'.integralHomology o' J' f G'} :
    HasCoefficients F e ↔ InducesOnHomology (levelMap F f.levels) e :=
  Iff.rfl

/-- Signs at the generators on the two sides of a map multiply its coefficients. -/
theorem HasCoefficients.signs {G : Set D.Generator} {G' : Set D'.Generator} {F : G → G' → ℤ → ℤ}
    {e : D.integralHomology o J f G →ₗ[ℤ[X]] D'.integralHomology o' J' f G'}
    (he : HasCoefficients F e)
    {e₀ : D.integralHomology o₁ J f G →ₗ[ℤ[X]] D.integralHomology o J f G}
    (h₀ : HasCoefficients (signedPointCoefficient Eq fun x _ => ε x.1) e₀)
    {e₁ : D'.integralHomology o' J' f G' →ₗ[ℤ[X]] D'.integralHomology o₁' J' f G'}
    (h₁ : HasCoefficients (signedPointCoefficient Eq fun y _ => ε' y.1) e₁) :
    HasCoefficients (fun x y n => (ε x.1 * ε' y.1 : ℤˣ) * F x y n) (e₁ ∘ₗ e ∘ₗ e₀) := by
  have h := (hasCoefficients_iff.1 h₁).comp ((hasCoefficients_iff.1 he).comp
    (hasCoefficients_iff.1 h₀))
  rwa [levelMap_comp_signs] at h

/-- **Signs at the generators**: where systems of orientations differ from given ones by signs at
the generators, the maps of a triple with the new circles in the upper place differ by these
signs. -/
theorem IsSignedUpperMap.ofTriple.signs {σ : TripleData D} {out : D.StructurePath}
    {h : D.Surface ≃ₜ D'.Surface} {G : Set D.Generator} {G' : Set D'.Generator}
    {e : D.integralHomology o J f G →ₗ[ℤ[X]] D'.integralHomology o' J' f G'}
    (he : IsSignedUpperMap.ofTriple σ out h o o' e)
    (hε : ∀ (x y : D.Generator) (φ : WhitneyClass (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) (x : D.SymProduct) y), HasSignRatio o o₁ φ (ε x * ε y))
    (hε' : ∀ (x y : D'.Generator) (φ : WhitneyClass (torus (range ∘ D'.lower))
      (torus (range ∘ D'.upper)) (x : D'.SymProduct) y), HasSignRatio o' o₁' φ (ε' x * ε' y))
    {e₀ : D.integralHomology o₁ J f G →ₗ[ℤ[X]] D.integralHomology o J f G}
    (h₀ : HasCoefficients (signedPointCoefficient Eq fun x _ => ε x.1) e₀)
    {e₁ : D'.integralHomology o' J' f G' →ₗ[ℤ[X]] D'.integralHomology o₁' J' f G'}
    (h₁ : HasCoefficients (signedPointCoefficient Eq fun y _ => ε' y.1) e₁) :
    IsSignedUpperMap.ofTriple σ out h o₁ o₁' (e₁ ∘ₗ e ∘ₗ e₀) := by
  obtain ⟨J₂, oβ, oγ, θ, τ, K, F, hθ, hK, hreg, hF, ho, hc⟩ := he
  obtain ⟨δ, oγ', hδ, hr, ho'⟩ := exists_isImageOrientation_signs ho hε'
  obtain ⟨τ', hτ'⟩ := exists_triangleOrientation_signs τ (obc' := oβ) (q := 1) hε
    (fun _ _ _ _ _ _ _ _ _ => by simp) hr
  refine ⟨J₂, oβ, oγ', θ, τ', K, F, hθ, hK, hreg, hF, ho', ?_⟩
  refine (congrArg (fun c => HasCoefficients c (e₁ ∘ₗ e ∘ₗ e₀))
    (funext₃ fun x y n => middleCoefficient_signs (fun q v hv ψ u => ?_) θ)).mpr (hc.signs h₀ h₁)
  rw [(hτ' x.1 q v ψ K u).2, hδ v y.1 ((hF _).unique hv), Pi.one_apply, mul_one]

end Maps

section Steps

variable {X : BasedThreeManifold} {f : Flavour} {s : Manifold.VectorFieldClass (𝓡 3) X.carrier}
  {D D' : AnalyticDiagram X.orientation} {J : D.StructurePath} {J' : D'.StructurePath}
  {o o₁ : D.Orientations} {o' o₁' : D'.Orientations} {ε : D.Generator → ℤˣ}
  {ε' : D'.Generator → ℤˣ}

/-- **Signs at the generators**, for a change of the upper circles. -/
theorem IsSignedUpperMap.signs {σ : UpperTriangleStep f s D J D' J'}
    {e : D.integralHomology o J f (D.spinGenerators s) →ₗ[ℤ[X]]
      D'.integralHomology o' J' f (D'.spinGenerators s)} (he : IsSignedUpperMap σ o o' e)
    (hε : ∀ (x y : D.Generator) (φ : WhitneyClass (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) (x : D.SymProduct) y), HasSignRatio o o₁ φ (ε x * ε y))
    (hε' : ∀ (x y : D'.Generator) (φ : WhitneyClass (torus (range ∘ D'.lower))
      (torus (range ∘ D'.upper)) (x : D'.SymProduct) y), HasSignRatio o' o₁' φ (ε' x * ε' y))
    {e₀ : D.integralHomology o₁ J f (D.spinGenerators s) →ₗ[ℤ[X]]
      D.integralHomology o J f (D.spinGenerators s)}
    (h₀ : HasCoefficients (signedPointCoefficient Eq fun x _ => ε x.1) e₀)
    {e₁ : D'.integralHomology o' J' f (D'.spinGenerators s) →ₗ[ℤ[X]]
      D'.integralHomology o₁' J' f (D'.spinGenerators s)}
    (h₁ : HasCoefficients (signedPointCoefficient Eq fun y _ => ε' y.1) e₁) :
    IsSignedUpperMap σ o₁ o₁' (e₁ ∘ₗ e ∘ₗ e₀) :=
  IsSignedUpperMap.ofTriple.signs he hε hε' h₀ h₁

/-- **Signs at the generators**, for a change of the lower circles. -/
theorem IsSignedLowerMap.signs {σ : LowerTriangleStep f s D J D' J'}
    {e : D.integralHomology o J f (D.spinGenerators s) →ₗ[ℤ[X]]
      D'.integralHomology o' J' f (D'.spinGenerators s)} (he : IsSignedLowerMap σ o o' e)
    (hε : ∀ (x y : D.Generator) (φ : WhitneyClass (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) (x : D.SymProduct) y), HasSignRatio o o₁ φ (ε x * ε y))
    (hε' : ∀ (x y : D'.Generator) (φ : WhitneyClass (torus (range ∘ D'.lower))
      (torus (range ∘ D'.upper)) (x : D'.SymProduct) y), HasSignRatio o' o₁' φ (ε' x * ε' y))
    {e₀ : D.integralHomology o₁ J f (D.spinGenerators s) →ₗ[ℤ[X]]
      D.integralHomology o J f (D.spinGenerators s)}
    (h₀ : HasCoefficients (signedPointCoefficient Eq fun x _ => ε x.1) e₀)
    {e₁ : D'.integralHomology o' J' f (D'.spinGenerators s) →ₗ[ℤ[X]]
      D'.integralHomology o₁' J' f (D'.spinGenerators s)}
    (h₁ : HasCoefficients (signedPointCoefficient Eq fun y _ => ε' y.1) e₁) :
    IsSignedLowerMap σ o₁ o₁' (e₁ ∘ₗ e ∘ₗ e₀) := by
  obtain ⟨J₂, oα, oγ, θ, τ, K, F, hθ, hK, hreg, hF, ho, hc⟩ := he
  obtain ⟨δ, oγ', hδ, hr, ho'⟩ := exists_isImageOrientation_signs ho hε'
  obtain ⟨τ', hτ'⟩ := exists_triangleOrientation_signs τ (oab' := oα) (p := 1)
    (fun _ _ _ _ _ _ _ _ _ => by simp) hε hr
  refine ⟨J₂, oα, oγ', θ, τ', K, F, hθ, hK, hreg, hF, ho', ?_⟩
  refine (congrArg (fun c => HasCoefficients c (e₁ ∘ₗ e ∘ₗ e₀))
    (funext₃ fun x y n => firstCoefficient_signs (fun q v hv ψ u => ?_) θ)).mpr (hc.signs h₀ h₁)
  rw [(hτ' q x.1 v ψ K u).2, hδ v y.1 ((hF _).unique hv), Pi.one_apply, one_mul]

end Steps

end StatementNotions

end
