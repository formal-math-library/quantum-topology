/-
Detecting octagonal almost normal spheres by a bounded search, from facts about coordinates.
-/
import Canon.Lemmas.NormalSurface.Gluing.MinimalSphere
import Canon.Lemmas.NormalSurface.Gluing.SphereSearch
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The weight bound

An octagonal sphere, if there is one, can be replaced by one with indecomposable coordinates
(`TetrahedralGluing.exists_indecomposable_sphereCoordinates`), so of weight at most
`12 * NormalSurface.solutionBound 1 (16 * t)`, and the search over those coordinates decides
whether there is one.

`TetrahedralGluing.IsCellDictionary` collects what is used about the surfaces and the cells of
given coordinates: realisation, normal isotopy, the sphere criterion and facts on connected cells.
-/

open Metric

namespace TetrahedralGluing

open NormalSurface

variable {n : ℕ} (g : TetrahedralGluing (Fin n))

/-- The facts on surfaces and cells of coordinates that the weight bound uses. -/
structure IsCellDictionary : Prop where
  /-- Admissible coordinates are realised. -/
  exists_surface : ∀ x : Fin n × Fin 10 → ℕ, SolvesAll g.matchingEquations x → IsCompatible x →
    octagonCount x ≤ 1 → ∃ S, g.HasPieceCoordinates S x
  /-- Surfaces with equal admissible coordinates are normally isotopic. -/
  isotopic : ∀ (x : Fin n × Fin 10 → ℕ) (S S' : Set g.space), octagonCount x ≤ 1 →
    g.HasPieceCoordinates S x → g.HasPieceCoordinates S' x → g.IsNormallyIsotopic S S'
  /-- Without an octagon they give normal surfaces. -/
  isNormal : ∀ (x : Fin n × Fin 10 → ℕ) (S : Set g.space), octagonCount x = 0 →
    g.HasPieceCoordinates S x → g.IsNormalSurface S
  /-- With one octagon they give octagonal almost normal surfaces. -/
  isOctagonal : ∀ (x : Fin n × Fin 10 → ℕ) (S : Set g.space), octagonCount x = 1 →
    g.HasPieceCoordinates S x → g.IsOctagonalAlmostNormalSurface S
  /-- A surface is a sphere exactly when its cells are connected with Euler characteristic two. -/
  sphere_iff : ∀ (x : Fin n × Fin 10 → ℕ) (S : Set g.space), octagonCount x ≤ 1 → x ≠ 0 →
    g.HasPieceCoordinates S x →
      (Nonempty (S ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ↔
        g.IsConnectedCoordinates x ∧ g.HasEulerCharacteristic x 2)
  /-- Disconnected coordinates split. -/
  split : ∀ x : Fin n × Fin 10 → ℕ, SolvesAll g.matchingEquations x → IsCompatible x →
    octagonCount x ≤ 1 → x ≠ 0 → ¬ g.IsConnectedCoordinates x →
      ∃ y z, y ≠ 0 ∧ z ≠ 0 ∧ SolvesAll g.matchingEquations y ∧
        SolvesAll g.matchingEquations z ∧ y + z = x
  /-- Connected cells have Euler characteristic at most two. -/
  euler_le_two : ∀ (c : Fin n × Fin 10 → ℕ) (χ : ℤ), SolvesAll g.matchingEquations c →
    IsCompatible c → octagonCount c ≤ 1 → g.IsConnectedCoordinates c →
      g.HasEulerCharacteristic c χ → χ ≤ 2
  /-- A vertex link below connected coordinates is all of them. -/
  eq_of_link_le : ∀ (x : Fin n × Fin 10 → ℕ) (v : g.space), SolvesAll g.matchingEquations x →
    g.IsConnectedCoordinates x → g.linkCoordinates v ≠ 0 → g.linkCoordinates v ≤ x →
      g.linkCoordinates v = x
  /-- When normal spheres are vertex links, the coordinates of an octagonal sphere have no
  connected summand without octagon of Euler characteristic one. -/
  euler_ne_one : (∀ d : Fin n × Fin 10 → ℕ, SolvesAll g.matchingEquations d → IsCompatible d →
      octagonCount d = 0 → g.IsConnectedCoordinates d → g.HasEulerCharacteristic d 2 →
        ∃ v, d = g.linkCoordinates v) →
    ∀ x c : Fin n × Fin 10 → ℕ, g.IsSphereCandidate x → g.IsConnectedCoordinates x →
      SolvesAll g.matchingEquations c → g.IsConnectedCoordinates c → octagonCount c = 0 → c ≤ x →
        ¬ g.HasEulerCharacteristic c 1

variable {g}

/-- When normal spheres are vertex links, normal sphere coordinates are link coordinates. -/
theorem IsCellDictionary.exists_eq_linkCoordinates (D : g.IsCellDictionary)
    (hN : ∀ S : Set g.space, g.IsNormalSurface S →
      Nonempty (S ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) → ∃ v, g.IsVertexLink v S)
    {c : Fin n × Fin 10 → ℕ} (hc : SolvesAll g.matchingEquations c) (hcc : IsCompatible c)
    (hco : octagonCount c = 0) (hcon : g.IsConnectedCoordinates c)
    (hχ : g.HasEulerCharacteristic c 2) : ∃ v, c = g.linkCoordinates v := by
  obtain ⟨S, hS⟩ := D.exists_surface c hc hcc (by omega)
  have hne : c ≠ 0 := fun e => by
    obtain ⟨p, hp⟩ := hcon.1
    simp [e] at hp
  obtain ⟨v, hv⟩ := hN S (D.isNormal c S hco hS)
    ((D.sphere_iff c S (by omega) hne hS).2 ⟨hcon, hχ⟩)
  exact ⟨v, HasPieceCoordinates.unique g hS (IsVertexLink.hasPieceCoordinates g hv)⟩

/-- The coordinates of an octagonal surface. -/
theorem IsOctagonalAlmostNormalSurface.exists_coordinates {S : Set g.space}
    (hS : g.IsOctagonalAlmostNormalSurface S) :
    ∃ x, g.HasPieceCoordinates S x ∧ SolvesAll g.matchingEquations x ∧ IsCompatible x ∧
      octagonCount x = 1 := by
  obtain ⟨x, hx, hoct⟩ := IsOctagonalAlmostNormalSurface.exists_hasPieceCoordinates g hS
  have ho : octagonCount x = 1 := by
    simp only [Fin.sum_univ_three] at hoct
    exact hoct
  exact ⟨x, hx, g.solvesAll_of_hasPieceCoordinates hx, hx.isCompatible_of_octagon g ho, ho⟩

/-- An octagonal sphere can be taken with indecomposable coordinates. -/
theorem IsCellDictionary.exists_indecomposable_of_sphere (D : g.IsCellDictionary)
    (hrev : g.HasNoReversedEdge)
    (hN : ∀ S : Set g.space, g.IsNormalSurface S →
      Nonempty (S ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) → ∃ v, g.IsVertexLink v S)
    (h : ∃ S : Set g.space, g.IsOctagonalAlmostNormalSurface S ∧
      Nonempty (S ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :
    ∃ x, g.IsSphereCandidate x ∧ IsIndecomposableSolution g.matchingEquations x := by
  obtain ⟨S, hS, hsphere⟩ := h
  obtain ⟨x, hx, hsol, hcomp, hoct⟩ := hS.exists_coordinates
  have hne : x ≠ 0 := fun e => by simp [e, octagonCount] at hoct
  obtain ⟨hcon, hχ⟩ := (D.sphere_iff x S hoct.le hne hx).1 hsphere
  have hlink := fun c h1 h2 h3 h4 h5 => D.exists_eq_linkCoordinates hN (c := c) h1 h2 h3 h4 h5
  obtain ⟨y, hy, -, hyi⟩ := g.exists_indecomposable_sphereCoordinates D.split hrev D.euler_le_two
    hlink D.eq_of_link_le (D.euler_ne_one hlink)
    ⟨x, ⟨hsol, hcomp, hoct, hχ⟩, hcon⟩
  exact ⟨y, hy, hyi⟩

/-- Indecomposable candidates give an octagonal sphere within the bound. -/
theorem IsCellDictionary.exists_sphere_of_indecomposable (D : g.IsCellDictionary)
    {x : Fin n × Fin 10 → ℕ} (hx : g.IsSphereCandidate x)
    (hi : IsIndecomposableSolution g.matchingEquations x) :
    ∃ S : Set g.space, g.IsOctagonalAlmostNormalSurface S ∧
      Nonempty (S ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∧
        g.surfaceWeight S ≤ ((12 * solutionBound 1 (16 * n) : ℕ) : ℕ∞) := by
  obtain ⟨S, hS⟩ := D.exists_surface x hx.1 hx.2.1 hx.2.2.1.le
  refine ⟨S, D.isOctagonal x S hx.2.2.1 hS, (D.sphere_iff x S hx.2.2.1.le hi.1 hS).2
    ⟨IsSphereCandidate.isConnectedCoordinates g D.split hx hi, hx.2.2.2⟩, ?_⟩
  refine (g.surfaceWeight_le_of_hasPieceCoordinates hS).trans ?_
  exact_mod_cast Nat.mul_le_mul_left 12 (g.sum_le_of_indecomposable hi)

/-- A computable weight bound for octagonal spheres. -/
theorem computable_weightBound :
    Computable fun t : ℕ => 12 * solutionBound 1 (16 * t) :=
  Primrec.nat_mul.to_comp.comp (Computable.const 12)
    ((computable_solutionBound 1).comp (Primrec.nat_mul.to_comp.comp (Computable.const 16)
      Computable.id))

/-- **The search decides whether there is an octagonal sphere.** -/
theorem IsCellDictionary.sphereSearch_eq_true_iff (D : g.IsCellDictionary)
    (hrev : g.HasNoReversedEdge)
    (hN : ∀ S : Set g.space, g.IsNormalSurface S →
      Nonempty (S ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) → ∃ v, g.IsVertexLink v S) :
    sphereSearch g.numberList = true ↔ ∃ S : Set g.space, g.IsOctagonalAlmostNormalSurface S ∧
      Nonempty (S ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  rw [g.sphereSearch_iff]
  constructor
  · rintro ⟨x, hi, hc, ho, hχ⟩
    obtain ⟨S, h1, h2, -⟩ := D.exists_sphere_of_indecomposable ⟨hi.2.1, hc, ho, hχ⟩ hi
    exact ⟨S, h1, h2⟩
  · intro h
    obtain ⟨x, ⟨-, hc, ho, hχ⟩, hi⟩ := D.exists_indecomposable_of_sphere hrev hN h
    exact ⟨x, hi, hc, ho, hχ⟩

/-- **The listed coordinates are those of the octagonal surfaces of a weight.** -/
theorem IsCellDictionary.coordinateSearch_spec (D : g.IsCellDictionary)
    (hM : TopManifold.IsClosedManifold 3 g.space) (w : ℕ) :
    (∀ S : Set g.space, g.IsOctagonalAlmostNormalSurface S → g.surfaceWeight S = w →
      ∃ x, coordinateList x ∈ coordinateSearch (g.numberList, w) ∧ g.HasPieceCoordinates S x ∧
        ∀ S' : Set g.space, g.IsOctagonalAlmostNormalSurface S' →
          g.HasPieceCoordinates S' x → g.IsNormallyIsotopic S S') ∧
    ∀ l ∈ coordinateSearch (g.numberList, w), ∃ (x : Fin n × Fin 10 → ℕ) (S : Set g.space),
      coordinateList x = l ∧ g.IsOctagonalAlmostNormalSurface S ∧ g.surfaceWeight S = w ∧
        g.HasPieceCoordinates S x := by
  constructor
  · intro S hS hw
    obtain ⟨x, hl, hx⟩ := IsOctagonalAlmostNormalSurface.exists_mem_coordinateSearch g hS hM hw
    obtain ⟨y, hy, -, -, hoct⟩ := hS.exists_coordinates
    obtain rfl := HasPieceCoordinates.unique g hx hy
    exact ⟨x, hl, hx, fun S' _ hS' => D.isotopic x S S' hoct.le hx hS'⟩
  · intro l hl
    obtain ⟨x, rfl, hsol, hoct, hc, -, hw⟩ := (g.mem_coordinateSearch_iff w l).1 hl
    obtain ⟨S, hS⟩ := D.exists_surface x hsol hc hoct.le
    refine ⟨x, S, rfl, D.isOctagonal x S hoct hS, ?_, hS⟩
    have h := hS.two_mul_surfaceWeight_eq_list g (g.hasNoReversedEdge_of_isClosedManifold hM)
    rw [hw, Nat.cast_mul] at h
    obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 (ne_top_of_le_ne_top (ENat.natCast_ne_top _)
      (g.surfaceWeight_le_of_hasPieceCoordinates hS))
    rw [← hm] at h ⊢
    norm_cast at h ⊢
    omega

end TetrahedralGluing
