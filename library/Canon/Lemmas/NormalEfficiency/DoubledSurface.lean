/-
The double of a one-sided normal surface.
-/
import Canon.Lemmas.NormalEfficiency.RealisedSurface
import Canon.Lemmas.NormalSurface.Gluing.CellParity
import Canon.Lemmas.NormalSurfaces.Haken.Double

/-!
# The double of a one-sided normal surface

The boundary of a tubular neighbourhood of a normal surface is the normal surface with twice the
numbers of discs.  Its Euler characteristic is twice that of the surface, and it is connected when
the surface is connected and its discs have no sides that agree across arcs.  So a normal projective
plane or Klein bottle comes with a connected normal surface of Euler characteristic two or zero,
which is no vertex link.

## Main results

* `ComparisonTheorems.NormalEfficiency.double`: the double, with
  `ComparisonTheorems.NormalEfficiency.eulerChar_double`.
* `ComparisonTheorems.NormalEfficiency.isConnected_double`: when it is connected.
-/

open TuraevViro TuraevViro.GluedTetrahedra

namespace ComparisonTheorems.NormalEfficiency

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M} (N : T.NormalSurface)

/-- The normal surface with twice as many discs of each type. -/
def double : T.NormalSurface where
  tri t a := 2 * N.tri t a
  quad t j := 2 * N.quad t j
  admissible t i j hi hj := N.admissible t i j (right_ne_zero_of_mul hi) (right_ne_zero_of_mul hj)
  matching f c hc := by
    have h := N.matching f c hc
    simp only [faceArcs, ← mul_add] at h ⊢
    rw [h]

/-- The piece coordinates of the double are twice those of the surface. -/
theorem pieceCoordinates_double : (double N).pieceCoordinates = 2 • N.pieceCoordinates := by
  funext ⟨t, k⟩
  rw [Pi.smul_apply, smul_eq_mul]
  induction k using Fin.addCases (m := 7) (n := 3) with
  | left k =>
    induction k using Fin.addCases (m := 4) (n := 3) with
    | left a =>
      exact ((double N).pieceCoordinates_tri t a).trans
        (congrArg (2 * ·) (N.pieceCoordinates_tri t a).symm)
    | right j =>
      exact ((double N).pieceCoordinates_quad t j).trans
        (congrArg (2 * ·) (N.pieceCoordinates_quad t j).symm)
  | right o =>
    exact ((double N).pieceCoordinates_octagon t o).trans
      (congrArg (2 * ·) (N.pieceCoordinates_octagon t o).symm)

/-- The Euler characteristic doubles. -/
theorem eulerChar_double : (double N).eulerChar = 2 * N.eulerChar := by
  have hw : ∀ e, (double N).edgeWeight e = 2 * N.edgeWeight e := by
    rintro ⟨t, s⟩
    show (double N).weightAt t s = 2 * N.weightAt t s
    simp only [NormalSurface.weightAt, double, Finset.mul_sum, mul_add]
  simp only [NormalSurface.eulerChar, hw]
  simp only [double, faceArcs]
  push_cast
  simp only [← Finset.mul_sum, ← mul_add]
  ring

/-- The double is no vertex link. -/
theorem not_isVertexLink_double (h : T.Cusp) : ¬(double N).IsVertexLink h := by
  rintro ⟨htri, -⟩
  obtain ⟨⟨t, a⟩, rfl⟩ := Quot.exists_rep h
  have := htri t a
  rw [if_pos (by rfl)] at this
  simp only [double] at this
  omega

variable {N} {g : TetrahedralGluing T.Tet}

/-- **The double of a connected normal surface is connected** unless the discs have sides that agree
across the arcs. -/
theorem isConnected_double (hg : T.HasSamePairings g) (hN : N.IsConnected)
    (hco : ¬g.IsCoorientable N.pieceCoordinates) : (double N).IsConnected := by
  rw [← isConnectedCoordinates_iff _ hg, pieceCoordinates_double]
  refine (g.isConnectedCoordinates_two_nsmul_or ((isConnectedCoordinates_iff N hg).2 hN)
    fun t k hk => ?_).resolve_right hco
  obtain ⟨o, rfl⟩ : ∃ o : Fin 3, o.natAdd 7 = k := ⟨⟨k.val - 7, by omega⟩, Fin.ext (by simp; omega)⟩
  exact N.pieceCoordinates_octagon t o

/-- **The double of a connected normal surface of odd Euler characteristic is connected** when the
tetrahedra are oriented. -/
theorem isConnected_double_of_odd (hT : T.IsOrientedIdeal) (hN : N.IsConnected)
    (hodd : Odd N.eulerChar) : (double N).IsConnected := by
  obtain ⟨g, hg⟩ := T.exists_tetrahedralGluing
  obtain ⟨S, -, hS, -⟩ := N.exists_isNormalSurface hg
  have hrev := hasNoReversedEdge_of_not_hasReversedEdge hg hT.not_hasReversedEdge
  have ho : ∀ t (k : Fin 10), 7 ≤ k.val → N.pieceCoordinates (t, k) = 0 := fun t k hk => by
    obtain ⟨o, rfl⟩ : ∃ o : Fin 3, o.natAdd 7 = k :=
      ⟨⟨k.val - 7, by omega⟩, Fin.ext (by simp; omega)⟩
    exact N.pieceCoordinates_octagon t o
  have hsign : ∀ f, Equiv.Perm.sign (g.vertexMap f) = -1 := fun f => by
    obtain ⟨⟨f, _ | _⟩, rfl⟩ := T.side.surjective f
    · rw [(hg f).2, hT.2]
    · rw [← (hg f).1, g.vertexMap_partner, (hg f).2, Equiv.Perm.sign_inv, hT.2]
  have hχ := hasEulerCharacteristic_of_hasPieceCoordinates hS hrev (sum_octagons_le_one N)
  rw [eulerCharacteristic_eq_eulerChar hg hT.not_hasReversedEdge N hS] at hχ
  refine isConnected_double hg hN fun hco => Int.not_even_iff_odd.2 hodd ?_
  exact TetrahedralGluing.HasEulerCharacteristic.even g (g.arcSum_eq_of_hasPieceCoordinates hS)
    (hS.isCompatible g (sum_octagons_le_one N)) hrev hχ ((isConnectedCoordinates_iff N hg).2 hN) ho
    hco (μ := 0) fun p q a b i _ _ _ _ => by simp [hsign]

end ComparisonTheorems.NormalEfficiency
