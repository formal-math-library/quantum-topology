/-
The weight of a surface as a function of its piece coordinates.
-/
import Canon.Lemmas.NormalSurface.Gluing.CoordinatesUnique
import Canon.Lemmas.NormalSurface.Gluing.EdgeWeight

/-!
# Weight as a function of the coordinates

The crossing number of an edge is linear in the coordinates
(`TetrahedralGluing.edgeCount`), it is constant on the classes of oriented edges when the
coordinates solve the matching equations, and with it the weight depends on the coordinates alone
(`TetrahedralGluing.HasPieceCoordinates.two_mul_surfaceWeight`).
-/

open Set

namespace NormalSurface

/-- A corner different from two given ones. -/
def thirdCorner (a b : Fin 4) : Fin 4 :=
  if a ≠ 0 ∧ b ≠ 0 then 0 else if a ≠ 1 ∧ b ≠ 1 then 1 else 2

/-- The third corner is different from both. -/
theorem thirdCorner_ne : ∀ a b : Fin 4, thirdCorner a b ≠ a ∧ thirdCorner a b ≠ b := by decide

/-- The number of points of a piece on an edge does not depend on the face at the edge in which
the arcs are counted. -/
theorem arcNumber_add_eq : ∀ (k : Fin 10) (a b c c' : Fin 4), a ≠ b → c ≠ a → c ≠ b → c' ≠ a →
    c' ≠ b → arcNumber k c a + arcNumber k c b = arcNumber k c' a + arcNumber k c' b := by
  decide

end NormalSurface

namespace TetrahedralGluing

open NormalSurface

variable {τ : Type} (g : TetrahedralGluing τ)

/-- The number of points on an edge of pieces in the numbers `x`. -/
def edgeCount (x : τ × Fin 10 → ℕ) (o : OrientedEdge τ) : ℕ :=
  arcSum x (o.1.1, thirdCorner o.1.2.1 o.1.2.2) o.1.2.1 +
    arcSum x (o.1.1, thirdCorner o.1.2.1 o.1.2.2) o.1.2.2

/-- Either face at an edge gives its crossing number. -/
theorem edgeCount_eq (x : τ × Fin 10 → ℕ) (o : OrientedEdge τ) {c : Fin 4} (ha : c ≠ o.1.2.1)
    (hb : c ≠ o.1.2.2) :
    edgeCount x o = arcSum x (o.1.1, c) o.1.2.1 + arcSum x (o.1.1, c) o.1.2.2 := by
  simp only [edgeCount, arcSum, ← Finset.sum_add_distrib, ← add_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [arcNumber_add_eq k _ _ _ _ o.2 (thirdCorner_ne _ _).1 (thirdCorner_ne _ _).2 ha hb]

/-- The matching equations make the crossing number constant on classes of oriented edges. -/
theorem edgeCount_eq_of_pairGlued {x : τ × Fin 10 → ℕ}
    (hx : ∀ f b, arcSum x f b = arcSum x (g.partner f) (g.vertexMap f b))
    {o o' : OrientedEdge τ} (h : g.PairGlued o.1 o'.1) : edgeCount x o = edgeCount x o' := by
  obtain ⟨⟨t', a', b'⟩, hab⟩ := o'
  obtain ⟨c, hca, hcb, ho⟩ := h
  obtain ⟨rfl, rfl, rfl⟩ : t' = (g.partner (o.1.1, c)).1 ∧
      a' = g.vertexMap (o.1.1, c) o.1.2.1 ∧ b' = g.vertexMap (o.1.1, c) o.1.2.2 := by
    simpa [Prod.ext_iff] using ho.symm
  have hσ : g.vertexMap (o.1.1, c) c = (g.partner (o.1.1, c)).2 := g.vertexMap_self (o.1.1, c)
  rw [edgeCount_eq x o hca hcb,
    edgeCount_eq x _ (c := (g.partner (o.1.1, c)).2)
      (hσ ▸ (g.vertexMap (o.1.1, c)).injective.ne hca)
      (hσ ▸ (g.vertexMap (o.1.1, c)).injective.ne hcb), hx, hx (o.1.1, c) o.1.2.2]

variable {g}

/-- A surface with piece coordinates misses the vertices. -/
theorem HasPieceCoordinates.cornerPoint_notMem {S : Set g.space} {x : τ × Fin 10 → ℕ}
    (h : g.HasPieceCoordinates S x) (t : τ) (a : Fin 4) :
    cornerPoint a ∉ g.tetrahedronPart t S := by
  obtain ⟨D, hD, -, hpart⟩ := h t
  rw [hpart, mem_iUnion]
  rintro ⟨⟨k, i⟩, hp⟩
  have hk : IsPieceOfType k (D ⟨k, i⟩) := hD ⟨k, i⟩
  generalize D ⟨k, i⟩ = E at hk hp
  induction k using Fin.addCases (m := 7) (n := 3) with
  | left k =>
    rw [show Fin.castAdd 3 k = k.castLE (by norm_num) from rfl] at hk
    rw [isPieceOfType_disc] at hk
    exact (hk.isNormalDisc (by fin_cases k <;> simp [separatedCorners])
      (by fin_cases k <;> decide)).cornerPoint_notMem a hp
  | right k =>
    rw [isPieceOfType_octagon] at hk
    exact IsOctagon.cornerPoint_notMem ⟨_, hk⟩ a hp

/-- Twice the weight of a surface is a function of its piece coordinates. -/
theorem HasPieceCoordinates.two_mul_surfaceWeight [Fintype g.EdgeClass] [DecidableEq g.EdgeClass]
    {S : Set g.space} {x : τ × Fin 10 → ℕ} (h : g.HasPieceCoordinates S x)
    (m : g.EdgeClass → ℕ) (hm : ∀ o, m (g.edgeClass o) = edgeCount x o) :
    2 * g.surfaceWeight S =
      ((∑ C, (m C + if g.reverseClass C = C then m C % 2 else 0) : ℕ) : ℕ∞) :=
  g.two_mul_surfaceWeight (fun t a => h.cornerPoint_notMem t a) m fun o => by
    rw [g.encard_tetrahedronPart_inter_edgeOf h o.1.1 (thirdCorner_ne _ _).1
      (thirdCorner_ne _ _).2 o.2, hm]
    rfl

end TetrahedralGluing
