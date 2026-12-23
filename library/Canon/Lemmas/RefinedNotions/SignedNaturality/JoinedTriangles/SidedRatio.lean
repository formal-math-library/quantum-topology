/-
Two orientations of the triangles of a sided triple differ by signs at the corners.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.JoinedTriangles.ClassRatio
import Canon.Lemmas.RefinedNotions.SignedNaturality.JoinedTriangles.SidedTriples
import Canon.Lemmas.RefinedNotions.SignedNaturality.JoinedTriangles.TripleCharacters

/-!
# Orientations of sided triples

In a triple of families of circles let the windings of the third family that are sums of windings of
the first two be windings of the second one, as when two neighbouring families span the same
windings.  Then any two classes of triangles with the same corners differ by discs at the first two
corners.  So two orientations of triangles are compared by the ratios of the orientations of discs
at these corners, up to signs at the last corner.

When the orientations of discs have known ratios at all corners, discs may be glued at all of them,
and it is enough that the windings of the third family that are sums of windings of the first two
are sums of windings that it shares with the first and of windings of the second.

## Main results

* `RefinedNotions.SignedNaturality.exists_isClassRatio_of_sided`: the ratio is that of the first two
  corners and a sign of the last corner.
* `RefinedNotions.SignedNaturality.exists_isClassRatio_of_split`: the ratio is that of the corners.
* `RefinedNotions.SignedNaturality.exists_sign_eq_of_split`: the signs of the classes.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer FloerAnalysis FloerAnalysis.Orientation
open FarFloer.ContactIndependence Supplements.TriangleRatio

noncomputable section

namespace RefinedNotions.SignedNaturality

variable {n : ℕ} {D : MultiDiagram n} {Δ : MultiAnalyticData D} {i j l : Fin n}
  {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {o o' : TriangleDeterminantOrientation (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
    (torus (range ∘ D.curve l)) (families Δ i j l Jab Jbc Jac)}
  (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)
  (hab : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jab)
  (hbc : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jbc)
  (hac : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jac)
  {𝒥ab 𝒥bc 𝒥ac 𝒥ab' 𝒥bc' 𝒥ac' :
    Set (EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))}
  (hJab : Jab ∈ 𝒥ab) (hJbc : Jbc ∈ 𝒥bc) (hJab' : Jab ∈ 𝒥ab') (hJbc' : Jbc ∈ 𝒥bc')
  {oab : CoherentOrientation 𝒥ab (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))}
  {obc : CoherentOrientation 𝒥bc (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l))}
  {oac : CoherentOrientation 𝒥ac (torus (range ∘ D.curve i)) (torus (range ∘ D.curve l))}
  {oab' : CoherentOrientation 𝒥ab' (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))}
  {obc' : CoherentOrientation 𝒥bc' (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l))}
  {oac' : CoherentOrientation 𝒥ac' (torus (range ∘ D.curve i)) (torus (range ∘ D.curve l))}
  {a : D.Generator i j → ZMod 2} {e : ZMod 2} (hk : D.k = 1)
  {A : Set (D.Generator i j)} {B : Set (D.Generator j l)} {C : Set (D.Generator i l)}
  (hA : ∀ x ∈ A, ∀ x' ∈ A, Nonempty (D.DiscClass x x'))
  (hB : ∀ y ∈ B, ∀ y' ∈ B, Nonempty (D.DiscClass y y'))
  (hC : ∀ v ∈ C, ∀ v' ∈ C, Nonempty (D.DiscClass v v'))
  (χ : TripleCharacter (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
    (torus (range ∘ D.curve l)))
  (h₁ : ∀ x' ∈ A, ∀ x ∈ A, ∀ φ : D.DiscClass x' x,
    HasPathRatio (x := x') (y := x) Jab oab oab' φ (χ.ab φ))
  (h₂ : ∀ y' ∈ B, ∀ y ∈ B, ∀ φ : D.DiscClass y' y,
    HasPathRatio (x := y') (y := y) Jbc obc obc' φ (χ.bc φ))
  {g : D.Generator j l → ℤˣ} (hg : FloerTheory.TriangleSystems.IsIndexParity
    (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l)) Jbc g)

include hij hab hA in
/-- On joined corners two degrees differ by a constant. -/
theorem exists_eq_add_of_isTriangleDegree {a' : D.Generator i j → ZMod 2}
    (ho : IsTriangleDegree o oab obc oac Jab Jbc Jac a)
    (ho' : IsTriangleDegree o' oab' obc' oac' Jab Jbc Jac a') : ∃ e, ∀ x ∈ A, a' x = a x + e := by
  rcases A.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact ⟨0, fun x hx => hx.elim⟩
  refine ⟨a' x₀ - a x₀, fun x hx => ?_⟩
  obtain ⟨φ⟩ := hA x hx x₀ hx₀
  have hi := D.isCurveFamily_curve i
  have hj := D.isCurveFamily_curve j
  have hx' := D.transverse i j hij
  obtain ⟨F, hF⟩ := exists_framedTori hi hj hx' (contMDiff_curve_exp D i) (contMDiff_curve_exp D j)
  obtain ⟨-, -, r, -, hr, -⟩ := exists_isOver_static (hasFlatCharts_tori hi hj hx'
    (contMDiff_curve_exp D i) (contMDiff_curve_exp D j)) hF x.2 x₀.2 φ 0
  obtain ⟨b, hb⟩ := (StatementNotions.isTamedPath_of_mem Δ hij hab).exists_framing hF hr
  rw [ho'.of_framing φ r b hr hb, ho.of_framing φ r b hr hb]
  ring

include hij hjl hil hab hbc hac

/-- **The discs at the last corner** have the ratio that the triangles give them. -/
theorem eq_mul_of_sided (hJac : Jac ∈ 𝒥ac) (hJac' : Jac ∈ 𝒥ac')
    (ho : o.HasOutgoingLaw oac Jab Jbc Jac) (ho' : o'.HasOutgoingLaw oac' Jab Jbc Jac)
    {r : D.Generator i l → ℤˣ}
    (hr : ∀ x ∈ A, ∀ y ∈ B, ∀ v ∈ C, ∀ ψ : D.TriClass x y v,
      IsClassRatio Δ o o' ψ (χ.triangle ψ * g y ^ e.val * r v))
    {x : D.Generator i j} (hx : x ∈ A) {y : D.Generator j l} (hy : y ∈ B) {v v' : D.Generator i l}
    (hv : v ∈ C) (hv' : v' ∈ C) (ψ : D.TriClass x y v) {φ : D.DiscClass v v'} {δ : ℤˣ}
    (hδ : HasPathRatio (x := v) (y := v') Jac oac oac' φ δ)
    {K : EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hK : K ∈ families Δ i j l Jab Jbc Jac) : δ = χ.ac φ * (r v * r v') := by
  have h := ((hr x hx y hy v hv ψ).spliceThird hij hjl hil hab hbc hac hJac hJac' ho ho' hδ).unique
    hij hjl hil (hr x hx y hy v' hv' (spliceThird ψ φ)) hK
  rw [χ.third] at h
  have alg : ∀ δ t g r c r' : ℤˣ, δ * (t * g * r) = t * c * g * r' → δ = c * (r * r') := by decide
  exact alg _ _ _ _ _ _ h

section Splices

variable {x x' : D.Generator i j} {y y' : D.Generator j l} {v v' : D.Generator i l}
  {ψ : D.TriClass x y v} {r : ℤˣ}

include hJab hJab' h₁ in
/-- A disc at the first corner changes the ratio by the character. -/
theorem isClassRatio_spliceFirst (ho : o.HasIncomingLaw oab Jab Jbc Jac)
    (ho' : o'.HasIncomingLaw oab' Jab Jbc Jac) (hx : x ∈ A) (hx' : x' ∈ A) (φ : D.DiscClass x' x)
    (h : IsClassRatio Δ o o' ψ (χ.triangle ψ * g y ^ e.val * r)) :
    IsClassRatio (x := x') (y := y) (v := v) Δ o o' (spliceFirst φ ψ)
      (χ.triangle (x := x') (y := y) (v := v) (spliceFirst φ ψ) * g y ^ e.val * r) := by
  have := h.spliceFirst hij hjl hil hab hbc hac hJab hJab' ho ho' (h₁ x' hx' x hx φ)
  rwa [χ.first, mul_assoc, mul_assoc, ← mul_assoc (χ.triangle ψ)]

include hJbc hJbc' h₂ hg in
/-- So does a disc at the second corner, if the degrees of the first corner differ by `e`. -/
theorem isClassRatio_spliceSecond {a : ZMod 2} (ho : o.HasCornerLaw obc Jab Jbc Jac x a)
    (ho' : o'.HasCornerLaw obc' Jab Jbc Jac x (a + e)) (hy : y ∈ B) (hy' : y' ∈ B)
    (φ : D.DiscClass y' y) (h : IsClassRatio Δ o o' ψ (χ.triangle ψ * g y ^ e.val * r)) :
    IsClassRatio (x := x) (y := y') (v := v) Δ o o' (spliceSecond φ ψ)
      (χ.triangle (x := x) (y := y') (v := v) (spliceSecond φ ψ) * g y' ^ e.val * r) := by
  have := h.spliceSecond hij hjl hil hab hbc hac hJbc hJbc' ho ho' hg (h₂ y' hy' y hy φ)
  have alg : ∀ s t u v r : ℤˣ, s * t * (u * (v * t * r)) = u * v * s * r := by decide
  rwa [mul_pow, alg, ← χ.second] at this

/-- So does a disc at the last corner. -/
theorem isClassRatio_spliceThird (hJ : Jac ∈ 𝒥ac) (hJ' : Jac ∈ 𝒥ac')
    (ho : o.HasOutgoingLaw oac Jab Jbc Jac) (ho' : o'.HasOutgoingLaw oac' Jab Jbc Jac)
    {φ : D.DiscClass v v'} (hφ : HasPathRatio (x := v) (y := v') Jac oac oac' φ (χ.ac φ))
    (h : IsClassRatio Δ o o' ψ (χ.triangle ψ * g y ^ e.val * r)) :
    IsClassRatio (x := x) (y := y) (v := v') Δ o o' (spliceThird ψ φ)
      (χ.triangle (x := x) (y := y) (v := v') (spliceThird ψ φ) * g y ^ e.val * r) := by
  have := h.spliceThird hij hjl hil hab hbc hac hJ hJ' ho ho' hφ
  rwa [χ.third, mul_comm (χ.triangle ψ), mul_assoc, mul_assoc, ← mul_assoc (χ.triangle ψ)]

end Splices

include hJab hJbc hJab' hJbc' hk hA hB hC h₁ h₂ hg

/-- **The ratio of two orientations** of the triangles of a sided triple with joined corners is that
of the discs at the first two corners, times a sign of the last corner. -/
theorem exists_isClassRatio_of_sided
    (hs : windingSpan (range (range ∘ D.curve l)) ⊓ (windingSpan (range (range ∘ D.curve i)) ⊔
      windingSpan (range (range ∘ D.curve j))) ≤ windingSpan (range (range ∘ D.curve j)))
    (ho : o.HasIncomingLaw oab Jab Jbc Jac) (ho' : o'.HasIncomingLaw oab' Jab Jbc Jac)
    (ha : ∀ x ∈ A, o.HasCornerLaw obc Jab Jbc Jac x (a x))
    (ha' : ∀ x ∈ A, o'.HasCornerLaw obc' Jab Jbc Jac x (a x + e)) :
    ∃ r : D.Generator i l → ℤˣ, ∀ x ∈ A, ∀ y ∈ B, ∀ v ∈ C, ∀ ψ : D.TriClass x y v,
      IsClassRatio Δ o o' ψ (χ.triangle ψ * g y ^ e.val * r v) := by
  by_cases h : ∃ x₀ ∈ A, ∃ y₀ ∈ B, ∃ v₀ ∈ C, Nonempty (D.TriClass x₀ y₀ v₀)
  swap
  · exact ⟨1, fun x hx y hy v hv ψ => (h ⟨x, hx, y, hy, v, hv, ⟨ψ⟩⟩).elim⟩
  obtain ⟨x₀, hx₀, y₀, hy₀, v₀, hv₀, ⟨ψ₀⟩⟩ := h
  have first := fun {x x' y v ψ r} => isClassRatio_spliceFirst (x := x) (x' := x') (y := y) (v := v)
    (ψ := ψ) (r := r) (g := g) (e := e) hij hjl hil hab hbc hac hJab hJab' χ h₁ ho ho'
  have second := fun {x y y' v ψ r} (hx : x ∈ A) => isClassRatio_spliceSecond (x := x) (y := y)
    (y' := y') (v := v) (ψ := ψ) (r := r) hij hjl hil hab hbc hac hJbc hJbc' χ h₂ hg (ha x hx)
    (ha' x hx)
  have ratio : ∀ v ∈ C, ∃ r : ℤˣ, ∃ ψ : D.TriClass x₀ y₀ v,
      IsClassRatio Δ o o' ψ (χ.triangle ψ * g y₀ ^ e.val * r) := fun v hv => by
    obtain ⟨φ⟩ := hC v₀ hv₀ v hv
    let ψ : D.TriClass x₀ y₀ v := spliceThird ψ₀ φ
    obtain ⟨κ, h⟩ := exists_isRatioAt_forall Δ hij hjl hil hab hbc hac
      (⟨o.eq_one_or ψ, o.eq_mul ψ⟩ : IsClassOrientation _ ψ _) ⟨o'.eq_one_or ψ, o'.eq_mul ψ⟩
    exact ⟨χ.triangle ψ * g y₀ ^ e.val * κ, ψ, by rwa [← mul_assoc, Int.units_mul_self, one_mul]⟩
  classical
  refine ⟨fun v => if hv : v ∈ C then (ratio v hv).choose else 1, fun x hx y hy v hv ψ => ?_⟩
  obtain ⟨φ₁⟩ := hA x hx x₀ hx₀
  obtain ⟨φ₂⟩ := hB y hy y₀ hy₀
  obtain ⟨ψ', h'⟩ := (ratio v hv).choose_spec
  simp only [dif_pos hv]
  obtain ⟨χ₁, χ₂, rfl⟩ := exists_eq_spliceFirst_spliceSecond (x := x) (y := y) (v := v) hk hij hjl
    hil (spliceSecond φ₂ (spliceFirst φ₁ ψ')) ψ hs
  exact first hx hx χ₁ (second hx hy hy χ₂ (second hx hy₀ hy φ₂ (first hx₀ hx φ₁ h')))

/-- **The ratio of two orientations** of triangles with joined corners is that of the discs at the
corners. -/
theorem exists_isClassRatio_of_split
    (hs : windingSpan (range (range ∘ D.curve l)) ⊓ (windingSpan (range (range ∘ D.curve i)) ⊔
      windingSpan (range (range ∘ D.curve j))) ≤ windingSpan (range (range ∘ D.curve l)) ⊓
        windingSpan (range (range ∘ D.curve i)) ⊔ windingSpan (range (range ∘ D.curve j)))
    (ho : o.HasIncomingLaw oab Jab Jbc Jac) (ho' : o'.HasIncomingLaw oab' Jab Jbc Jac)
    (ha : ∀ x ∈ A, o.HasCornerLaw obc Jab Jbc Jac x (a x))
    (ha' : ∀ x ∈ A, o'.HasCornerLaw obc' Jab Jbc Jac x (a x + e)) (hJac : Jac ∈ 𝒥ac)
    (hJac' : Jac ∈ 𝒥ac') (hl : o.HasOutgoingLaw oac Jab Jbc Jac)
    (hl' : o'.HasOutgoingLaw oac' Jab Jbc Jac) (h₃ : ∀ v ∈ C, ∀ v' ∈ C, ∀ φ : D.DiscClass v v',
      HasPathRatio (x := v) (y := v') Jac oac oac' φ (χ.ac φ)) :
    ∃ κ : ℤˣ, ∀ x ∈ A, ∀ y ∈ B, ∀ v ∈ C, ∀ ψ : D.TriClass x y v,
      IsClassRatio Δ o o' ψ (χ.triangle ψ * g y ^ e.val * κ) := by
  by_cases h : ∃ x₀ ∈ A, ∃ y₀ ∈ B, ∃ v₀ ∈ C, Nonempty (D.TriClass x₀ y₀ v₀)
  swap
  · exact ⟨1, fun x hx y hy v hv ψ => (h ⟨x, hx, y, hy, v, hv, ⟨ψ⟩⟩).elim⟩
  obtain ⟨x₀, hx₀, y₀, hy₀, v₀, hv₀, ⟨ψ₀⟩⟩ := h
  have first := fun {x x' y v ψ r} => isClassRatio_spliceFirst (x := x) (x' := x') (y := y) (v := v)
    (ψ := ψ) (r := r) (g := g) (e := e) hij hjl hil hab hbc hac hJab hJab' χ h₁ ho ho'
  have second := fun {x y y' v ψ r} (hx : x ∈ A) => isClassRatio_spliceSecond (x := x) (y := y)
    (y' := y') (v := v) (ψ := ψ) (r := r) hij hjl hil hab hbc hac hJbc hJbc' χ h₂ hg (ha x hx)
    (ha' x hx)
  have third := fun {x y v v' ψ r φ} => isClassRatio_spliceThird (x := x) (y := y) (v := v)
    (v' := v') (ψ := ψ) (r := r) (φ := φ) (g := g) (e := e) hij hjl hil hab hbc hac χ hJac hJac' hl
    hl'
  obtain ⟨κ, h⟩ := exists_isRatioAt_forall Δ hij hjl hil hab hbc hac
    (⟨o.eq_one_or ψ₀, o.eq_mul ψ₀⟩ : IsClassOrientation _ ψ₀ _) ⟨o'.eq_one_or ψ₀, o'.eq_mul ψ₀⟩
  refine ⟨χ.triangle ψ₀ * g y₀ ^ e.val * κ, fun x hx y hy v hv ψ => ?_⟩
  obtain ⟨φ₁⟩ := hA x hx x₀ hx₀
  obtain ⟨φ₂⟩ := hB y hy y₀ hy₀
  obtain ⟨φ₃⟩ := hC v₀ hv₀ v hv
  obtain ⟨χ₁, χ₂, χ₃, rfl⟩ := exists_eq_spliceFirst_spliceSecond_spliceThird (x := x) (y := y)
    (v := v) hk hij hjl hil (spliceThird (spliceSecond φ₂ (spliceFirst φ₁ ψ₀)) φ₃) ψ hs
  exact first hx hx χ₁ (second hx hy hy χ₂ (third (h₃ v hv v hv χ₃) (third (h₃ v₀ hv₀ v hv φ₃)
    (second hx hy₀ hy φ₂ (first hx₀ hx φ₁ (by rwa [← mul_assoc, Int.units_mul_self, one_mul]))))))

/-- **The signs of the classes.**  If the orientations of discs differ by a character, with any two
degrees, then the orientations of triangles differ by this character, by the change of the degree at
the first corner if the middle one is odd, and by one sign. -/
theorem exists_sign_eq_of_split
    (hs : windingSpan (range (range ∘ D.curve l)) ⊓ (windingSpan (range (range ∘ D.curve i)) ⊔
      windingSpan (range (range ∘ D.curve j))) ≤ windingSpan (range (range ∘ D.curve l)) ⊓
        windingSpan (range (range ∘ D.curve i)) ⊔ windingSpan (range (range ∘ D.curve j)))
    {a' : D.Generator i j → ZMod 2} (ho : IsTriangleDegree o oab obc oac Jab Jbc Jac a)
    (ho' : IsTriangleDegree o' oab' obc' oac' Jab Jbc Jac a') (hJac : Jac ∈ 𝒥ac)
    (hJac' : Jac ∈ 𝒥ac') (h₃ : ∀ v ∈ C, ∀ v' ∈ C, ∀ φ : D.DiscClass v v',
      HasPathRatio (x := v) (y := v') Jac oac oac' φ (χ.ac φ)) :
    ∃ κ : ℤˣ, ∀ x ∈ A, ∀ y ∈ B, ∀ v ∈ C, ∀ ψ : D.TriClass x y v,
      IsClassRatio Δ o o' ψ (χ.triangle ψ * g y ^ (a' x - a x).val * κ) := by
  obtain ⟨e, he⟩ := exists_eq_add_of_isTriangleDegree hij hab hA ho ho'
  obtain ⟨κ, h⟩ := exists_isClassRatio_of_split hij hjl hil hab hbc hac hJab hJbc hJab' hJbc' hk hA
    hB hC χ h₁ h₂ hg hs ho.incoming ho'.incoming (fun x _ => ho.corner x)
    (fun x hx => he x hx ▸ ho'.corner x) hJac hJac' ho.outgoing ho'.outgoing h₃
  exact ⟨κ, fun x hx y hy v hv ψ => by
    rw [he x hx, add_sub_cancel_left]
    exact h x hx y hy v hv ψ⟩

end RefinedNotions.SignedNaturality

end
