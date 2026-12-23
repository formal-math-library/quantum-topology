import Canon.Lemmas.Links3.NormalSurface.FundamentalSphere
import Canon.Lemmas.NormalSurface.Gluing.MinimalSphere
import Canon.Published3.NormalSurface.SphereSearch

/-!
# Matching equations and candidates for octagonal spheres

The proof that the 3-sphere can be recognised lists the matching equations of a gluing of
tetrahedra, one for each pair of a face and a vertex of its tetrahedron. If the vertex is a corner
of the face, this is a row of the official matrix; if it is the vertex opposite to the face, the
equation is trivial. The solutions are the same. In a gluing in which no edge is glued to itself
with its ends exchanged, the connected candidates for octagonal spheres are the coordinates of the
almost normal spheres.

## Main results

* `matchingRow_eq`: one equation.
* `mem_matchingEquations_iff`, `solvesAll_iff`: the system of all equations and its solutions.
* `isSphereCandidate_iff`, `isAlmostNormalSphere_iff`: the candidates.
-/

open Matrix

namespace Published3.Links.SphereCandidate

variable {τ : Type} [DecidableEq τ] (g : TetrahedralGluing τ)

/-- The number of arcs of a single piece. -/
theorem arcCount_single (i : τ × Fin 10) (t : τ) {a b : Fin 4} (h : b ≠ a) :
    NormalSurface.arcCount (Pi.single i (1 : ℤ)) t a b =
      if i.1 = t then (_root_.NormalSurface.arcNumber i.2 a b : ℤ) else 0 := by
  have key : ∀ (a b : Fin 4) (k : Fin 10), b ≠ a → _root_.NormalSurface.arcNumber k a b =
      if k ∈ NormalSurface.arcTypes a b then 1 else 0 := by
    decide +kernel
  obtain ⟨s, k⟩ := i
  rw [key _ _ _ h, NormalSurface.arcCount]
  by_cases hs : s = t
  · simp [hs, Pi.single_apply, Finset.sum_ite_eq']
  · simp [hs, Ne.symm hs]

/-- **One matching equation.** The coefficients of the equation of a face at one of its corners are
the official ones. -/
theorem matchingRow_eq (f : τ × Fin 4) {b : Fin 4} (h : b ≠ f.2) :
    g.matchingRow f b = NormalSurface.matchingEquations g ⟨(f, b), h⟩ := by
  funext i
  have h' : g.vertexMap f b ≠ (g.partner f).2 := fun e =>
    h ((g.vertexMap f).injective (e.trans (g.vertexMap_self f).symm))
  exact (congrArg₂ (· - ·) (arcCount_single i f.1 h) (arcCount_single i (g.partner f).1 h')).symm

/-- The equation of a face at the opposite vertex is trivial. -/
theorem matchingRow_self (f : τ × Fin 4) : g.matchingRow f f.2 = 0 := by
  funext i
  have h : g.vertexMap f f.2 = (g.partner f).2 := g.vertexMap_self f
  simp [TetrahedralGluing.matchingRow, h, _root_.NormalSurface.arcNumber]

variable {n : ℕ} (g : TetrahedralGluing (Fin n))

/-- **The matching equations.** Apart from the trivial equation, those of the list are the rows of
the official matrix. -/
theorem mem_matchingEquations_iff {r : Fin n × Fin 10 → ℤ} (hr : r ≠ 0) :
    r ∈ g.matchingEquations ↔ r ∈ Set.range (NormalSurface.matchingEquations g) := by
  have h : r ∈ g.matchingEquations ↔ ∃ f b, g.matchingRow f b = r := by
    simp [TetrahedralGluing.matchingEquations, List.mem_flatMap, Prod.exists]
  rw [h]
  constructor
  · rintro ⟨f, b, rfl⟩
    have hb : b ≠ f.2 := by rintro rfl; exact hr (matchingRow_self g f)
    exact ⟨⟨(f, b), hb⟩, (matchingRow_eq g f hb).symm⟩
  · rintro ⟨⟨⟨f, b⟩, hb⟩, rfl⟩
    exact ⟨f, b, matchingRow_eq g f hb⟩

/-- The solutions of the list are those of the official matrix. -/
theorem solvesAll_iff (x : Fin n × Fin 10 → ℕ) :
    _root_.NormalSurface.SolvesAll g.matchingEquations x ↔
      NormalSurface.matchingEquations g *ᵥ (fun k => (x k : ℤ)) = 0 := by
  rw [_root_.NormalSurface.SolvesAll, funext_iff]
  constructor
  · rintro h c
    by_cases hc : NormalSurface.matchingEquations g c = 0
    · simp [mulVec, hc]
    · exact h _ ((mem_matchingEquations_iff g hc).2 ⟨c, rfl⟩)
  · intro h r hr
    by_cases h0 : r = 0
    · simp [h0]
    · obtain ⟨c, rfl⟩ := (mem_matchingEquations_iff g h0).1 hr
      exact h c

/-- One octagon, and one type of square or octagon in each tetrahedron. -/
theorem isOctagonal_iff (x : Fin n × Fin 10 → ℕ) : NormalSurface.IsOctagonal x ↔
    TetrahedralGluing.IsCompatible x ∧ TetrahedralGluing.octagonCount x = 1 := by
  have h : ({k | 7 ≤ k} : Finset (Fin 10)) = {7, 8, 9} := by decide
  have hc : (∑ t, ∑ k with 7 ≤ k, x (t, k)) = TetrahedralGluing.octagonCount x := by
    simp [h, TetrahedralGluing.octagonCount, add_assoc]
  rw [NormalSurface.IsOctagonal, hc, and_comm]
  refine and_congr_left fun _ => forall_congr' fun t => forall₂_congr fun k l => ?_
  change _ ↔ (4 ≤ k → 4 ≤ l → k ≠ l → x (t, k) = 0 ∨ x (t, l) = 0)
  refine forall₂_congr fun _ _ => ?_
  tauto

/-- **Candidates for octagonal spheres** are the coordinates of the almost normal surfaces with an
octagon and the Euler characteristic two, in a gluing in which no edge is glued to itself with its
ends exchanged. -/
theorem isSphereCandidate_iff (hrev : g.HasNoReversedEdge) (x : Fin n × Fin 10 → ℕ) :
    g.IsSphereCandidate x ↔ NormalSurface.eulerCharacteristic g x = 2 ∧
      ∃ S, g.IsOctagonalAlmostNormalSurface S ∧ g.HasPieceCoordinates S x := by
  rw [TetrahedralGluing.IsSphereCandidate, ← and_assoc (b := _ = 1), ← isOctagonal_iff]
  constructor
  · rintro ⟨hx, ho, hχ⟩
    obtain ⟨S, hS, hS'⟩ := FundamentalSphere.exists_surface ((solvesAll_iff g x).1 hx) ho
    rw [PieceCounts.hasEulerCharacteristic_iff hrev (g.arcSum_eq_of_hasPieceCoordinates hS)] at hχ
    exact ⟨mod_cast hχ, S, hS', hS⟩
  · rintro ⟨hχ, S, ho, hS⟩
    refine ⟨g.solvesAll_of_hasPieceCoordinates hS, (FundamentalSphere.isOctagonal_iff hS).2 ho, ?_⟩
    rw [PieceCounts.hasEulerCharacteristic_iff hrev (g.arcSum_eq_of_hasPieceCoordinates hS), hχ]
    norm_num

/-- The surfaces of the connected candidates are the **almost normal spheres**. -/
theorem isAlmostNormalSphere_iff (hrev : g.HasNoReversedEdge) {S : Set g.space}
    {x : Fin n × Fin 10 → ℕ} (h : g.HasPieceCoordinates S x) :
    NormalSurface.IsAlmostNormalSphere g S ↔
      g.IsSphereCandidate x ∧ g.IsConnectedCoordinates x := by
  rw [TetrahedralGluing.IsSphereCandidate, ← and_assoc (b := _ = 1), ← isOctagonal_iff,
    NormalSurface.IsAlmostNormalSphere, ← FundamentalSphere.isOctagonal_iff h]
  have hS (ho : NormalSurface.IsOctagonal x) :=
    h.nonempty_homeomorph_sphere_iff hrev (FundamentalSphere.octagons_le_one ho)
  exact ⟨fun ⟨ho, h'⟩ => ⟨⟨g.solvesAll_of_hasPieceCoordinates h, ho, ((hS ho).1 h').2⟩,
    ((hS ho).1 h').1⟩, fun ⟨⟨_, ho, hχ⟩, hcon⟩ => ⟨ho, (hS ho).2 ⟨hcon, hχ⟩⟩⟩

end Published3.Links.SphereCandidate
