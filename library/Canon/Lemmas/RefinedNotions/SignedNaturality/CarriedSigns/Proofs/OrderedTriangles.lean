/-
Signed numbers of triangles of any three families of circles and of their images.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.CarriedSigns.Proofs.CarriedTriangles
import Canon.Lemmas.RefinedNotions.SignedNaturality.CircleGroups.Proofs.FixedCircles

/-!
# Numbers of triangles for circles carried in their order

A biholomorphism of surfaces carries three families of circles with their order and parameters.  Two
maps of the surfaces to the circle may have equal windings modulo two along the loops that the first
family has in common with the two others.  Then the numbers of triangles, twisted by these maps, are
carried up to signs of the corners and one sign for the classes of the corners.

## Main results

* `RefinedNotions.SignedNaturality.exists_levelCount_triangle_image`: the numbers of triangles.
-/

open Set HeegaardFloer HeegaardFloer.CurveFamily HeegaardFloer.ModuliTransport
open FarFloer.Signs FarFloer.Sutured FloerAnalysis FloerAnalysis.Orientation Bruschlinsky
open FloerTheory.SignedRectangles (levelCount)
open FloerAnalysis.Degeneration (Gen Cls)
open scoped Manifold ContDiff

noncomputable section

namespace RefinedNotions.SignedNaturality

variable {S S' : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S'] [Nonempty S'] {d : ℕ}
  {a b c : Fin d → Circle → S} {W : C(S, Circle)} {W' : C(S', Circle)}
  {A : Set (Fin d → Circle → S)}

/-- For circles carried with their parameters the signs of the ends are those of the characters. -/
theorem HasCarriedSigns.disc_classTwist_comp {τ : S ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ S'}
    {A' : Set (Fin d → Circle → S')} {ε : Gen a b → ℤˣ}
    (H : HasCarriedSigns τ a b (classTwist W A) ε (fun k => τ ∘ a k) (fun k => τ ∘ b k)
      (classTwist W' A')) (h : IsSmoothFamily a ∧ IsSmoothFamily b ∧ Crosses a b)
    (ha : a ∈ A ↔ (fun k => τ ∘ a k) ∈ A') (hb : b ∈ A ↔ (fun k => τ ∘ b k) ∈ A')
    {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S' d)}
    (hJ : IsTamedPath (torus (range ∘ fun k => τ ∘ a k)) (torus (range ∘ fun k => τ ∘ b k)) J)
    {x y : Gen a b} (φ : Cls a b x y) : (classTwist (W'.comp ⟨τ, τ.continuous⟩) A).disc φ =
      ε x * ε y * (classTwist W A).disc φ := by
  have := H.disc_eq (hasCarriedSigns_one h (fun _ _ => rfl) (fun _ _ => rfl) ha hb
    (W := W'.comp ⟨τ, τ.continuous⟩) (fun _ _ _ => rfl) fun _ _ _ => rfl) hJ φ
  simpa using this

variable {d' : ℕ} {a' b' c' : Fin d' → Circle → S'} {A' : Set (Fin d' → Circle → S')} {g : C(S, S')}
  (hd : d' = d) (ea : ∀ k, a' k = g ∘ a (Fin.cast hd k)) (eb : ∀ k, b' k = g ∘ b (Fin.cast hd k))
  (ec : ∀ k, c' k = g ∘ c (Fin.cast hd k)) (h : AreCrossing ![a, b, c])
  {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
  {K' : EndomorphismFamily 𝓘(ℝ, Fin d' → ℂ) (SymmetricProductSpace S' d')}
  (hK : IsTamedTriangleFamily (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) K)
  (hK' : IsTamedTriangleFamily (torus (range ∘ a')) (torus (range ∘ b')) (torus (range ∘ c')) K')
  (hi : ∀ z, IntertwinesPaths g (fun _ => K z) fun _ => K' z) {p : Gen a b → ℤˣ}
  {q : Gen b c → ℤˣ} {r : Gen a c → ℤˣ}
  (H₁ : HasCarriedSigns g a b (classTwist W A) p a' b' (classTwist W' A'))
  (H₂ : HasCarriedSigns g b c (classTwist W A) q b' c' (classTwist W' A'))
  (H₃ : HasCarriedSigns g a c (classTwist W A) r a' c' (classTwist W' A'))
include hd ea eb ec h hK hK' hi H₁ H₂ H₃

/-- **The numbers of triangles** of any three families are carried with the signs of the corners. -/
theorem exists_levelCount_triangle_image
    (hW : ∀ l ∈ windingSpan (range (range ∘ a)) ⊓
      (windingSpan (range (range ∘ b)) ⊔ windingSpan (range (range ∘ c))),
      l (cls (W'.comp g)) ≡ l (cls W) [ZMOD 2])
    (ha : a ∈ A) (hb : b ∉ A) (hc : c ∉ A) (ha' : a' ∈ A') (hb' : b' ∉ A') (hc' : c' ∉ A')
    {X : Set (Gen a b)} {Y : Set (Gen b c)} {V : Set (Gen a c)}
    (hX : ∀ x ∈ X, ∀ x' ∈ X, joinedPoints a b x x') (hY : ∀ y ∈ Y, ∀ y' ∈ Y, joinedPoints b c y y')
    (hV : ∀ v ∈ V, ∀ v' ∈ V, joinedPoints a c v v') :
    ∃ κ : ℤˣ, ∀ x ∈ X, ∀ y ∈ Y, ∀ v ∈ V, ∀ ⦃x' : Gen a' b'⦄ ⦃y' : Gen b' c'⦄ ⦃v' : Gen a' c'⦄,
      Carries g x.1 x'.1 → Carries g y.1 y'.1 → Carries g v.1 v'.1 → ∀ w w', g w = w' →
      levelCount (fun t : Weighted.Triangle a' b' c' K' x' y' v' =>
          ((absoluteRule S' d').twist (classTwist W' A')).triangle t)
          (fun t => IsTriangleMultiplicity w' t.1.1) 0 = (κ * (p x * q y * r v) : ℤˣ) *
        levelCount (fun t : Weighted.Triangle a b c K x y v =>
          ((absoluteRule S d).twist (classTwist W A)).triangle t)
          (fun t => IsTriangleMultiplicity w t.1.1) 0 := by
  subst hd
  obtain ⟨τ, hτ⟩ : ∃ τ : S ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ S', ⇑τ = g := by
    obtain ⟨τ, hτ, -⟩ := H₁
    exact ⟨τ, hτ⟩
  obtain rfl : ⟨τ, τ.continuous⟩ = g := ContinuousMap.ext (congrFun hτ)
  obtain rfl : a' = fun k => τ ∘ a k := funext ea
  obtain rfl : b' = fun k => τ ∘ b k := funext eb
  obtain rfl : c' = fun k => τ ∘ c k := funext ec
  have hab := iff_of_true ha ha'
  have hbb := iff_of_false hb hb'
  have hcc := iff_of_false hc hc'
  have hp : ((1 : ℝ), (0 : ℝ)) ∈ triangleStrip :=
    ⟨⟨⟨zero_le_one, le_rfl⟩, mem_univ _⟩, fun h => by simp at h⟩
  have hJ {T T' : Set (SymmetricProductSpace S' d')} := hK'.isTamedPath_comp (T := T) (T' := T')
    (γ := fun _ => (1, 0)) contDiffOn_const (fun _ _ => hp)
  have s := h.isSmoothFamily
  have d₁ := fun {x x'} => HasCarriedSigns.disc_classTwist_comp (x := x) (y := x') H₁
    ⟨s 0, s 1, h.crosses 0 1 (by decide)⟩ hab hbb (hJ (by simp) (by simp))
  have d₂ := fun {x x'} => HasCarriedSigns.disc_classTwist_comp (x := x) (y := x') H₂
    ⟨s 1, s 2, h.crosses 1 2 (by decide)⟩ hbb hcc (hJ (by simp) (by simp))
  have d₃ := fun {x x'} => HasCarriedSigns.disc_classTwist_comp (x := x) (y := x') H₃
    ⟨s 0, s 2, h.crosses 0 2 (by decide)⟩ hab hcc (hJ (by simp) (by simp))
  let χ := classTwist W A
  let χ₁ := classTwist (W'.comp ⟨τ, τ.continuous⟩) A
  obtain ⟨κ, hκ⟩ : ∃ κ : ℤˣ, ∀ x ∈ X, ∀ y ∈ Y, ∀ v ∈ V,
      ∀ ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x.1 y.1 v.1,
        χ₁.triangle (x := x) (y := y) (v := v) ψ =
          κ * (p x * q y * r v) * χ.triangle (x := x) (y := y) (v := v) ψ := by
    by_cases hex : ∃ x ∈ X, ∃ y ∈ Y, ∃ v ∈ V, Nonempty (TriangleClass (torus (range ∘ a))
      (torus (range ∘ b)) (torus (range ∘ c)) x.1 y.1 v.1)
    · obtain ⟨x₀, hx₀, y₀, hy₀, v₀, hv₀, ⟨ψ₀⟩⟩ := hex
      refine ⟨χ₁.triangle (x := x₀) (y := y₀) (v := v₀) ψ₀ * χ.triangle (x := x₀) (y := y₀)
        (v := v₀) ψ₀ * (p x₀ * q y₀ * r v₀), fun x hx y hy v hv ψ => ?_⟩
      have key := χ₁.triangle_eq_of_joined χ d₁ d₂ d₃ (triangle_classTwist_mul_eq_upper (s 0).1
        (s 1).1 (s 2).1 hW ha hb hc) (hX x hx x₀ hx₀).some (hY y hy y₀ hy₀).some
          (hV v₀ hv₀ v hv).some ψ ψ₀
      rw [← key]
      exact (by decide : ∀ p q r : ℤˣ, p = p * q * r * r * q) _ _ _
    · exact ⟨1, fun x hx y hy v hv ψ => (hex ⟨x, hx, y, hy, v, hv, ⟨ψ⟩⟩).elim⟩
  refine ⟨κ, fun x hx y hy v hv x' y' v' hx' hy' hv' w w' hw => ?_⟩
  subst hw
  refine (levelCount_triangle_comp h hK hK' hi (W := W'.comp ⟨τ, τ.continuous⟩) (fun _ => rfl) hab
    hbb hcc hx' hy' hv' w).trans (levelCount_eq_mul (.refl _) _ (fun t _ => ?_) fun _ => .rfl)
  rw [SignRule.twist_triangle, SignRule.twist_triangle, ← mul_assoc, ← Units.val_mul]
  exact congrArg (fun ε : ℤˣ => (ε * _ : ℤ)) (hκ x hx y hy v hv t.1.1)

end RefinedNotions.SignedNaturality
