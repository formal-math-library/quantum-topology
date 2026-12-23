/-
The mirror double of a partial gluing of tetrahedra.
-/
import Canon.Topology.PiecewiseLinear.PartialGluing
import Canon.Lemmas.NormalSurface.Gluing.CellStructure
import Canon.Lemmas.NormalSurface.Gluing.MatchingEquations
import Canon.Lemmas.Topology.TetrahedralGluing.Hausdorff

/-!
# The mirror double of a partial gluing

Two copies of a partial gluing, every free face glued to the same face of the other copy by the
identity of the labels, make a gluing of all faces.  Forgetting the copy folds the space of the
double onto the space of the partial gluing, which therefore is a closed subspace of the double.

## Main definitions and results

* `NormalSurfaces.mirrorDouble`: the double.
* `NormalSurfaces.foldMap`, `NormalSurfaces.mirrorInclusion`: the fold and the first copy.
* `NormalSurfaces.isClosedEmbedding_mirrorInclusion`: the first copy is a closed subspace.
* `NormalSurfaces.t2Space_space`: the space of a partial gluing is Hausdorff.
-/

open Topology NormalSurface TetrahedralGluing

namespace NormalSurfaces

variable {n : ℕ} (G : PartialGluing n)

/-- The face to which a face of the double is glued, with the bijection of the labels. -/
def mirrorPair (f : (Fin n × Bool) × Fin 4) :
    ((Fin n × Bool) × Fin 4) × Equiv.Perm (Fin 4) :=
  match G.pairing (f.1.1, f.2) with
  | some (g, σ) => (((g.1, f.1.2), g.2), σ)
  | none => (((f.1.1, !f.1.2), f.2), 1)

/-- The mirror double: two copies of the tetrahedra, glued in each copy as given and with every
free face glued to its mirror image. -/
def mirrorDouble : TetrahedralGluing (Fin n × Bool) where
  partner f := (mirrorPair G f).1
  vertexMap f := (mirrorPair G f).2
  partner_partner := by
    rintro ⟨⟨t, s⟩, a⟩
    rcases h : G.pairing (t, a) with _ | ⟨g, σ⟩
    · simp [mirrorPair, h]
    · simp [mirrorPair, h, G.pairing_symm _ _ _ h]
  partner_ne := by
    rintro ⟨⟨t, s⟩, a⟩
    rcases h : G.pairing (t, a) with _ | ⟨g, σ⟩
    · simp [mirrorPair, h]
    · simp only [mirrorPair, h]
      intro e
      simp only [Prod.mk.injEq] at e
      exact G.pairing_ne _ _ _ h (Prod.ext e.1.1 e.2)
  vertexMap_self := by
    rintro ⟨⟨t, s⟩, a⟩
    rcases h : G.pairing (t, a) with _ | ⟨g, σ⟩
    · simp [mirrorPair, h]
    · simpa [mirrorPair, h] using G.pairing_opposite _ _ _ h
  vertexMap_partner := by
    rintro ⟨⟨t, s⟩, a⟩
    rcases h : G.pairing (t, a) with _ | ⟨g, σ⟩
    · simp [mirrorPair, h]
    · simp [mirrorPair, h, G.pairing_symm _ _ _ h]

/-- A matched face of a copy is glued inside this copy. -/
theorem mirrorPair_of_some {t : Fin n} {s : Bool} {a : Fin 4} {g : Fin n × Fin 4}
    {σ : Equiv.Perm (Fin 4)} (h : G.pairing (t, a) = some (g, σ)) :
    mirrorPair G ((t, s), a) = (((g.1, s), g.2), σ) := by
  simp [mirrorPair, h]

/-- A free face of a copy is glued to its mirror image. -/
theorem mirrorPair_of_none {t : Fin n} {s : Bool} {a : Fin 4} (h : G.pairing (t, a) = none) :
    mirrorPair G ((t, s), a) = (((t, !s), a), 1) := by
  simp [mirrorPair, h]

/-- Forgetting the copy. -/
def foldMap : (mirrorDouble G).space → G.space :=
  Quot.lift (fun p => Quot.mk G.Glued ⟨p.1.1, p.2⟩) <| by
    rintro ⟨⟨t, s⟩, y⟩ ⟨⟨t', s'⟩, y'⟩ ⟨a, hy, ht, hyy'⟩
    rcases h : G.pairing (t, a) with _ | ⟨g, σ⟩
    · simp only [mirrorDouble, mirrorPair_of_none G h, Prod.mk.injEq] at ht
      obtain ⟨rfl, -⟩ := ht
      have : y' = y := by
        ext c
        simpa [mirrorDouble, mirrorPair_of_none G h] using hyy' c
      rw [this]
    · simp only [mirrorDouble, mirrorPair_of_some G h, Prod.mk.injEq] at ht
      obtain ⟨rfl, -⟩ := ht
      exact Quot.sound ⟨a, g, σ, h, hy, rfl, fun c => by
        simpa [mirrorDouble, mirrorPair_of_some G h] using hyy' c⟩

/-- The copy `s` of the space in the double. -/
def mirrorInclusion (s : Bool) : G.space → (mirrorDouble G).space :=
  Quot.lift (fun p => Quot.mk (mirrorDouble G).Glued ⟨(p.1, s), p.2⟩) <| by
    rintro ⟨t, y⟩ ⟨t', y'⟩ ⟨a, g, σ, h, hy, rfl, hyy'⟩
    exact Quot.sound ⟨a, hy, by simp [mirrorDouble, mirrorPair_of_some G h],
      fun c => by simpa [mirrorDouble, mirrorPair_of_some G h] using hyy' c⟩

/-- The value of the fold at a point of a tetrahedron. -/
@[simp]
theorem foldMap_mk (p : Σ _ : Fin n × Bool, stdSimplex ℝ (Fin 4)) :
    foldMap G (Quot.mk _ p) = Quot.mk G.Glued ⟨p.1.1, p.2⟩ := rfl

/-- The value of the inclusion at a point of a tetrahedron. -/
@[simp]
theorem mirrorInclusion_mk (s : Bool) (p : Σ _ : Fin n, stdSimplex ℝ (Fin 4)) :
    mirrorInclusion G s (Quot.mk _ p) = Quot.mk (mirrorDouble G).Glued ⟨(p.1, s), p.2⟩ := rfl

/-- Each copy is a section of the fold. -/
theorem foldMap_mirrorInclusion (s : Bool) (z : G.space) :
    foldMap G (mirrorInclusion G s z) = z := by
  induction z using Quot.ind with
  | mk p => rfl

/-- The fold is continuous. -/
theorem continuous_foldMap : Continuous (foldMap G) :=
  isQuotientMap_quot_mk.continuous_iff.2
    (continuous_sigma fun p => continuous_quot_mk.comp
        (continuous_sigmaMk (σ := fun _ : Fin n => stdSimplex ℝ (Fin 4)) (i := p.1)))

/-- The inclusion of a copy is continuous. -/
theorem continuous_mirrorInclusion (s : Bool) : Continuous (mirrorInclusion G s) :=
  isQuotientMap_quot_mk.continuous_iff.2
    (continuous_sigma fun t => continuous_quot_mk.comp
        (continuous_sigmaMk (σ := fun _ : Fin n × Bool => stdSimplex ℝ (Fin 4)) (i := (t, s))))

/-- Each copy is a closed subspace of the double. -/
theorem isClosedEmbedding_mirrorInclusion (s : Bool) :
    IsClosedEmbedding (mirrorInclusion G s) := by
  have := (mirrorDouble G).t2Space_space
  exact Function.LeftInverse.isClosedEmbedding (foldMap_mirrorInclusion G s)
    (continuous_foldMap G) (continuous_mirrorInclusion G s)

/-- The space of a partial gluing is Hausdorff. -/
theorem t2Space_space : T2Space G.space := by
  have := (mirrorDouble G).t2Space_space
  exact (isClosedEmbedding_mirrorInclusion G false).isEmbedding.t2Space

/-- The coordinates of the double: those of both copies. -/
def mirrorCoordinates (x : Fin n × Fin 10 → ℕ) : (Fin n × Bool) × Fin 10 → ℕ :=
  fun p => x (p.1.1, p.2)

/-- The arcs of the double are those of the partial gluing. -/
theorem arcSum_mirrorCoordinates (x : Fin n × Fin 10 → ℕ) (f : (Fin n × Bool) × Fin 4)
    (b : Fin 4) : arcSum (mirrorCoordinates x) f b = arcSum x (f.1.1, f.2) b := rfl

/-- A set made of pieces lifts to the double with the doubled coordinates. -/
theorem hasPieceCoordinates_foldMap_preimage {S : Set G.space} {x : Fin n × Fin 10 → ℕ}
    (h : ∀ t, ∃ D : (Σ k : Fin 10, Fin (x (t, k))) → Set (stdSimplex ℝ (Fin 4)),
      (∀ p, IsPieceOfType p.1 (D p)) ∧ Pairwise (fun p q => Disjoint (D p) (D q)) ∧
        {y | Quot.mk G.Glued ⟨t, y⟩ ∈ S} = ⋃ p, D p) :
    (mirrorDouble G).HasPieceCoordinates (foldMap G ⁻¹' S) (mirrorCoordinates x) :=
  fun p => h p.1

/-- A set of the double with doubled coordinates restricts to a set made of pieces. -/
theorem exists_pieces_of_hasPieceCoordinates {S : Set (mirrorDouble G).space}
    {x : Fin n × Fin 10 → ℕ}
    (h : (mirrorDouble G).HasPieceCoordinates S (mirrorCoordinates x)) (t : Fin n) :
    ∃ D : (Σ k : Fin 10, Fin (x (t, k))) → Set (stdSimplex ℝ (Fin 4)),
      (∀ p, IsPieceOfType p.1 (D p)) ∧ Pairwise (fun p q => Disjoint (D p) (D q)) ∧
        {y | Quot.mk G.Glued ⟨t, y⟩ ∈ mirrorInclusion G false ⁻¹' S} = ⋃ p, D p :=
  h (t, false)

end NormalSurfaces
