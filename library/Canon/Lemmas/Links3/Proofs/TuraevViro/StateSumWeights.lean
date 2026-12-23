import Canon.Bridge.Proofs.TuraevViro.OfOther
import Canon.Bridge.Proofs.TuraevViro.StateSum
import Canon.Bridge.Proofs.TuraevViro.VertexLink
import Canon.Topology.ThreeManifold.TuraevViro.Coloring
import Canon.TuraevViro.HalfIntegerAdmissible
import Canon.TuraevViro.InvariantSO3

/-!
# The state sums of Turaev and Viro

Some proofs about Turaev–Viro invariants use their own admissible six-tuples of integer colours,
their own quantum `6j`-symbols and their own triangulations by glued tetrahedra. This file compares
these notions with the official ones.

## Main results

* `Published3.Links.isAdmissibleSixTuple_iff`: admissible six-tuples; the official colours are half
  of the integer colours.
* `Published3.Links.quantumSixJ_sq_eq_sixJ`, `Published3.Links.map_quantumSixJ`: the quantum
  `6j`-symbol.
* `Published3.Links.sixJTetrahedronWeight_plain`, `Published3.Links.tetrahedronWeight_plain`: the
  two weights of a tetrahedron of a coloured triangulation.
* `Published3.Links.invariantSO3_eq_so3TuraevViroSum`,
  `Published3.Links.exists_forall_invariantSO3_eq_so3TuraevViroSum`: the `SO(3)` state sum.
-/

noncomputable section

namespace Published3.Links

/-- A triple of halves of natural numbers is an admissible triple of half-integer colours exactly
when the level is at least two and the natural numbers are an admissible triple of integer
colours. -/
private theorem isAdmissibleTriple_half_iff (r i j k : ℕ) :
    TuraevViro.HalfInteger.IsAdmissibleTriple r (i / 2) (j / 2) (k / 2) ↔
      2 ≤ r ∧ Canon.IsAdmissibleTriple r i j k := by
  have cast : ∀ a b : ℕ, (a / 2 : ℚ) = b / 2 ↔ a = b := fun a b => by
    rw [div_left_inj' two_ne_zero, Nat.cast_inj]
  have hle : ∀ a b c : ℕ, (a / 2 : ℚ) ≤ b / 2 + c / 2 ↔ a ≤ b + c := fun a b c => by
    rw [← add_div, div_le_div_iff_of_pos_right two_pos]
    exact_mod_cast Iff.rfl
  have hint : (∃ s : ℤ, (i / 2 + j / 2 + k / 2 : ℚ) = s) ↔ Even (i + j + k) := by
    rw [← add_div, ← add_div]
    constructor
    · rintro ⟨s, hs⟩
      rw [div_eq_iff two_ne_zero] at hs
      have h : ((i + j + k : ℕ) : ℤ) = s * 2 := by exact_mod_cast hs
      exact (Int.even_coe_nat _).1 ⟨s, by rw [h]; ring⟩
    · rintro ⟨s, hs⟩
      refine ⟨s, ?_⟩
      rw [div_eq_iff two_ne_zero]
      exact_mod_cast hs.trans (by ring)
  have hsum : (i / 2 + j / 2 + k / 2 : ℚ) ≤ r - 2 ↔ i + j + k + 4 ≤ 2 * r := by
    rw [← add_div, ← add_div, div_le_iff₀ two_pos, sub_mul, le_sub_iff_add_le]
    constructor <;> intro h
    · have h' : ((i + j + k + 4 : ℕ) : ℚ) ≤ ((2 * r : ℕ) : ℚ) := by push_cast; linarith
      exact_mod_cast h'
    · have h' : ((i + j + k + 4 : ℕ) : ℚ) ≤ ((2 * r : ℕ) : ℚ) := by exact_mod_cast h
      push_cast at h'
      linarith
  rw [TuraevViro.HalfInteger.IsAdmissibleTriple, hle, hle, hle, hint, hsum,
    Canon.IsAdmissibleTriple]
  simp only [cast]
  constructor
  · rintro ⟨⟨a, b, c, h, rfl, rfl, rfl⟩, h₁, h₂, h₃⟩
    exact ⟨by omega, ⟨by omega, by omega, by omega⟩, h₁, h₂, by omega⟩
  · rintro ⟨hr, h, h₁, h₂, h₃⟩
    exact ⟨⟨i, j, k, ⟨by omega, by omega, by omega⟩, rfl, rfl, rfl⟩, h₁, h₂, by omega⟩

/-- **Admissible six-tuples.** Six rational numbers are an admissible six-tuple of half-integer
colours at the level `r` exactly when `r` is at least two and they are the halves of an admissible
six-tuple of integer colours at the level `r`. -/
theorem isAdmissibleSixTuple_iff (r : ℕ) (x y z u v w : ℚ) :
    TuraevViro.HalfInteger.IsAdmissibleSixTuple r x y z u v w ↔
      2 ≤ r ∧ ∃ i j k l m n : ℕ, Canon.IsAdmissibleSextuple r i j k l m n ∧
        x = i / 2 ∧ y = j / 2 ∧ z = k / 2 ∧ u = l / 2 ∧ v = m / 2 ∧ w = n / 2 := by
  constructor
  · rintro ⟨h₁, h₂, h₃, h₄⟩
    obtain ⟨i, j, k, -, rfl, rfl, rfl⟩ := h₁.1
    obtain ⟨-, l, n, -, -, rfl, rfl⟩ := h₂.1
    obtain ⟨-, m, -, -, -, rfl, -⟩ := h₃.1
    simp only [isAdmissibleTriple_half_iff] at h₁ h₂ h₃ h₄
    exact ⟨h₁.1, i, j, k, l, m, n, ⟨h₁.2, h₂.2, h₃.2, h₄.2⟩, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · rintro ⟨hr, i, j, k, l, m, n, ⟨h₁, h₂, h₃, h₄⟩, rfl, rfl, rfl, rfl, rfl, rfl⟩
    simp only [TuraevViro.HalfInteger.IsAdmissibleSixTuple, isAdmissibleTriple_half_iff]
    exact ⟨⟨hr, h₁⟩, ⟨hr, h₂⟩, ⟨hr, h₃⟩, ⟨hr, h₄⟩⟩

section SixJ

variable {K : Type*} [Field K]

/-- The supremum of four natural numbers as a maximum of maxima. -/
private theorem univ_sup_four (g : Fin 4 → ℕ) :
    Finset.univ.sup g = max (max (g 0) (g 1)) (max (g 2) (g 3)) :=
  le_antisymm (Finset.sup_le fun a _ => by fin_cases a <;> simp)
    (max_le (max_le (Finset.le_sup (Finset.mem_univ _)) (Finset.le_sup (Finset.mem_univ _)))
      (max_le (Finset.le_sup (Finset.mem_univ _)) (Finset.le_sup (Finset.mem_univ _))))

/-- The infimum of three natural numbers as a minimum of minima. -/
private theorem univ_inf'_three (g : Fin 3 → ℕ) :
    Finset.univ.inf' Finset.univ_nonempty g = min (min (g 0) (g 1)) (g 2) :=
  le_antisymm (le_min (le_min (Finset.inf'_le _ (Finset.mem_univ _))
    (Finset.inf'_le _ (Finset.mem_univ _))) (Finset.inf'_le _ (Finset.mem_univ _)))
    (Finset.le_inf' _ _ fun a _ => by fin_cases a <;> simp)

/-- **The quantum `6j`-symbol.** The symbol at the square of the Kauffman variable `A` is the
official one at `A`, for all six-tuples of colours. -/
theorem quantumSixJ_sq_eq_sixJ (A : Kˣ) (i j k l m n : ℕ) :
    Canon.quantumSixJ (A ^ 2) i j k l m n = TuraevViro.sixJ A i j k l m n := by
  simp only [TuraevViro.sixJ, Canon.quantumSixJ, TuraevViro.qFactorial_eq_other, univ_sup_four,
    univ_inf'_three]
  refine Finset.sum_congr rfl fun z _ => ?_
  simp only [Canon.faceSums, Canon.quadSums, Fin.prod_univ_four, Fin.prod_univ_three,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- The quantum `6j`-symbol at a unit `q` of a field that need not have a square root: in every
extension of the field in which `q` has a square root `A`, it is the official symbol at `A`. -/
theorem map_quantumSixJ {L : Type*} [Field L] (f : K →+* L) (q : Kˣ) (A : Lˣ)
    (hA : (A : L) ^ 2 = f q) (i j k l m n : ℕ) :
    f (Canon.quantumSixJ q i j k l m n) = TuraevViro.sixJ A i j k l m n := by
  have hq : Units.map (f : K →* L) q = A ^ 2 := Units.ext (by simp [hA])
  have hint : ∀ a : ℤ, f (Canon.qInt q a) = Canon.qInt (A ^ 2) a := fun a => by
    simp only [Canon.qInt, Canon.qNat, ← hq, ← map_zpow, Units.coe_map, apply_ite f, map_neg,
      map_sum, MonoidHom.coe_coe]
  have hfac : ∀ a : ℕ, f (Canon.qFactorial q a) = Canon.qFactorial (A ^ 2) a := fun a => by
    simp only [Canon.qFactorial, map_prod, hint]
  rw [← quantumSixJ_sq_eq_sixJ]
  simp only [Canon.quantumSixJ, map_sum, map_div₀, map_mul, map_pow, map_neg, map_one, map_prod,
    hfac]

end SixJ

section Weights

/-- Racah's sum over the balanced factorials is the quantum `6j`-symbol, for a complex `q`. -/
private theorem sixJSymbol_eq_quantumSixJ (q : ℂˣ) (i j k l m n : ℕ) :
    QuantumGroup.sixJSymbol q i j k l m n = Canon.quantumSixJ q i j k l m n := by
  simp only [QuantumGroup.sixJSymbol, QuantumGroup.racahSum, Canon.quantumSixJ, univ_sup_four,
    univ_inf'_three, ← QuantumGroup.qFactorial_eq_balanced, TuraevViro.qFactorial_eq_other]
  rw [← min_assoc]
  rfl

/-- The tetrahedral coefficients agree for a complex `q`. -/
private theorem tetrahedralCoefficient_eq (q : ℂˣ) (i j k l m n : ℕ) :
    QuantumGroup.tetrahedralCoefficient q i j k l m n =
      Canon.tetrahedralCoefficient q i j k l m n := by
  rw [QuantumGroup.tetrahedralCoefficient, Canon.tetrahedralCoefficient, sixJSymbol_eq_quantumSixJ,
    Finset.prod_comm]
  simp only [← QuantumGroup.qFactorial_eq_balanced, TuraevViro.qFactorial_eq_other]
  rfl

variable {M : Type*} [TopologicalSpace M] (T : Canon.GluedTriangulation M)

/-- The edges of a triangulation are the edges of its face pairing. -/
def plainEdgeEquiv : T.toTetrahedralGluing.plain.Edge ≃ T.Edge :=
  Quot.congr (Equiv.refl _) fun _ _ =>
    exists_congr fun _ => and_congr_right fun _ => and_congr_left fun _ => eq_comm

/-- The edge through two vertices of a tetrahedron corresponds to the edge through them. -/
theorem plainEdgeEquiv_edge (t : T.Tetrahedron) (a b : Fin 4) (h : a ≠ b) :
    plainEdgeEquiv T (T.toTetrahedralGluing.plain.edge t a b h) = T.edge t a b h :=
  rfl

/-- **The weight of a tetrahedron by quantum `6j`-symbols.** For a triangulation of a 3-manifold
with coloured edges and a complex `q` it is the official weight of the face pairing, with the same
colours. -/
theorem sixJTetrahedronWeight_plain (q : ℂˣ) (c : T.Edge → ℕ) (t : T.Tetrahedron) :
    T.toTetrahedralGluing.plain.sixJTetrahedronWeight q (c ∘ plainEdgeEquiv T) t =
      T.sixJTetrahedronWeight q c t :=
  sixJSymbol_eq_quantumSixJ q _ _ _ _ _ _

/-- **The tetrahedral weight of a tetrahedron.** For a triangulation of a 3-manifold with coloured
edges and a complex `q` it is the official weight of the face pairing, with the same colours. -/
theorem tetrahedronWeight_plain (q : ℂˣ) (c : T.Edge → ℕ) (t : T.Tetrahedron) :
    T.toTetrahedralGluing.plain.tetrahedronWeight q (c ∘ plainEdgeEquiv T) t =
      T.tetrahedralWeight q c t :=
  tetrahedralCoefficient_eq q _ _ _ _ _ _

end Weights

section StateSum

variable {M : Type*} [TopologicalSpace M]

/-- **The `SO(3)` state sum** of a triangulation of a 3-manifold by glued tetrahedra, at every level
`r ≥ 2`: the official one at the Kauffman variable `A` is the other one at `q = A²`. (At the levels
`0` and `1`, which have no meaning, the official sum has no colours and the other the colour
`0`.) -/
theorem invariantSO3_eq_so3TuraevViroSum (T : TuraevViro.GluedTetrahedra M)
    (hM : Canon.IsTopologicalManifoldWithBoundary 3 M) {r : ℕ} (hr : 2 ≤ r) (A : ℂˣ) :
    T.invariantSO3 r A = (T.toOtherTriangulation hM).so3TuraevViroSum r (A ^ 2) :=
  T.turaevViroSO3_eq_other hM hr A

/-- Every triangulation `S` of a 3-manifold in the sense of the proofs comes from an official one,
with the same tetrahedra and gluings, and all its `SO(3)` state sums at levels of at least two are
the official ones. -/
theorem exists_forall_invariantSO3_eq_so3TuraevViroSum (S : Canon.GluedTriangulation M) :
    ∃ T : TuraevViro.GluedTetrahedra M, T.toOtherGluing = S.toTetrahedralGluing ∧
      ∀ r : ℕ, 2 ≤ r → ∀ A : ℂˣ, S.so3TuraevViroSum r (A ^ 2) = T.invariantSO3 r A := by
  obtain ⟨T, hT⟩ := TuraevViro.GluedTetrahedra.exists_toOtherGluing_eq S.toTetrahedralGluing
    S.homeomorph
  refine ⟨T, hT, fun r hr A => ?_⟩
  rw [invariantSO3_eq_so3TuraevViroSum T S.boundaryHomeomorph.2.1 hr]
  obtain ⟨G, e⟩ := S
  obtain rfl : T.toOtherGluing = G := hT
  rfl

end StateSum

end Published3.Links
