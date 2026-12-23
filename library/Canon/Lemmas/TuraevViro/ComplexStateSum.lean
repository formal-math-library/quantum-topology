/-
Facts on the Turaev–Viro state sums over the complex numbers.
-/
import Canon.Lemmas.TuraevViro.Values
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# The Turaev–Viro state sums over the complex numbers

Facts on which the tests of the Turaev–Viro invariant of a pseudo 3-manifold rest, and which do
not mention that invariant.

* Units of the complex numbers: every unit has a square root (`TuraevViro.exists_sq_eq`), and
  for every `n ≠ 0` there is a unit whose square is a primitive `n`-th root of unity
  (`TuraevViro.exists_isPrimitiveRoot_sq`).
* A unit `q` whose square is a primitive cube root of unity: `q⁴ + q² + 1 = 0`, `q⁻¹ = q⁵`,
  `(q - q⁻¹)² = -3` and `[2]² = 1`.
* The weight of a colouring in the state sum of Kauffman and Lins depends on `A` through `A²`
  only (`TuraevViro.GluedTetrahedra.kauffmanLinsWeight_congr`).
* A space with a triangulation by glued tetrahedra is compact
  (`TuraevViro.GluedTetrahedra.compactSpace`); the sum of the weights of the admissible
  colourings of a triangulation of an empty space is `1`; the empty space has a triangulation
  (`TuraevViro.emptyTriangulation`).
* The sum of the weights of the admissible colourings of the doubled tetrahedron at the level `3`
  is `1 + 7 [2]²`.
-/

namespace TuraevViro

open QuantumGroup

/-- Every unit of the complex numbers has a square root. -/
theorem exists_sq_eq (q : ℂˣ) : ∃ A : ℂˣ, A ^ 2 = q := by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (q : ℂ) (n := 2) (by norm_num)
  have hz0 : z ≠ 0 := by
    rintro rfl
    exact q.ne_zero (by simpa using hz.symm)
  exact ⟨Units.mk0 z hz0, Units.ext (by simpa using hz)⟩

/-- For every `n ≠ 0` there is a unit of the complex numbers whose square is a primitive `n`-th
root of unity. -/
theorem exists_isPrimitiveRoot_sq {n : ℕ} (hn : n ≠ 0) : ∃ q : ℂˣ, IsPrimitiveRoot (q ^ 2) n := by
  have h : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / (2 * n : ℕ))) (2 * n) :=
    Complex.isPrimitiveRoot_exp (2 * n) (by omega)
  have h' : IsPrimitiveRoot
      (Units.mk0 (Complex.exp (2 * Real.pi * Complex.I / (2 * n : ℕ))) (Complex.exp_ne_zero _))
      (2 * n) :=
    IsPrimitiveRoot.coe_units_iff.1 h
  exact ⟨_, h'.pow (by omega) rfl⟩

/-- A complex unit `q` whose square is a primitive cube root of unity satisfies
`q⁴ + q² + 1 = 0`. -/
theorem val_pow_four_add_val_sq_add_one {q : ℂˣ} (hq : IsPrimitiveRoot (q ^ 2) 3) :
    (q : ℂ) ^ 4 + (q : ℂ) ^ 2 + 1 = 0 := by
  have h := (IsPrimitiveRoot.coe_units_iff.2 hq).geom_sum_eq_zero (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one, zero_add,
    Units.val_pow_eq_pow_val] at h
  linear_combination h

/-- The inverse of a complex unit `q` whose square is a primitive cube root of unity is `q⁵`. -/
theorem val_inv_eq_pow_five {q : ℂˣ} (hq : IsPrimitiveRoot (q ^ 2) 3) :
    ((q⁻¹ : ℂˣ) : ℂ) = (q : ℂ) ^ 5 := by
  rw [Units.val_inv_eq_inv_val]
  exact inv_eq_of_mul_eq_one_right
    (by linear_combination ((q : ℂ) ^ 2 - 1) * val_pow_four_add_val_sq_add_one hq)

/-- When `q²` is a primitive cube root of unity, `(q - q⁻¹)² = -3`. -/
theorem val_sub_val_inv_sq {q : ℂˣ} (hq : IsPrimitiveRoot (q ^ 2) 3) :
    ((q : ℂ) - ((q⁻¹ : ℂˣ) : ℂ)) ^ 2 = -3 := by
  rw [val_inv_eq_pow_five hq]
  linear_combination ((q : ℂ) ^ 6 - (q : ℂ) ^ 4 - 2 * (q : ℂ) ^ 2 + 3) *
    val_pow_four_add_val_sq_add_one hq

/-- When `q²` is a primitive cube root of unity, `[2]² = 1`. -/
theorem qInt_two_sq {q : ℂˣ} (hq : IsPrimitiveRoot (q ^ 2) 3) : qInt q 2 ^ 2 = (1 : ℂ) := by
  rw [qInt_two, val_inv_eq_pow_five hq]
  linear_combination ((q : ℂ) ^ 6 - (q : ℂ) ^ 4 + 2 * (q : ℂ) ^ 2 - 1) *
    val_pow_four_add_val_sq_add_one hq

namespace GluedTetrahedra

variable {M : Type*} [TopologicalSpace M]

/-- The weight of a colouring in the state sum of Kauffman and Lins depends on `A` through `A²`
only. -/
theorem kauffmanLinsWeight_congr {K : Type*} [Field K] (T : GluedTetrahedra M) {A B : Kˣ}
    (h : A ^ 2 = B ^ 2) (c : T.Edge → ℕ) : T.kauffmanLinsWeight A c = T.kauffmanLinsWeight B c := by
  simp only [kauffmanLinsWeight, tet, theta, h]

/-- A space with a triangulation by finitely many glued tetrahedra is compact. -/
theorem compactSpace (T : GluedTetrahedra M) : CompactSpace M := by
  have hc : ∀ t, IsClosed (truncatedTetrahedron (T.ideal t)) := fun t => by
    have : truncatedTetrahedron (T.ideal t) =
        stdSimplex ℝ (Fin 4) ∩ ⋂ a, ⋂ (_ : T.ideal t a), {x | x a ≤ 2 / 3} := by
      ext x
      simp [truncatedTetrahedron]
    rw [this]
    exact (isClosed_stdSimplex ℝ (Fin 4)).inter
      (isClosed_iInter fun a => isClosed_iInter fun _ => isClosed_le (continuous_apply a)
        continuous_const)
  have : ∀ t, CompactSpace (truncatedTetrahedron (T.ideal t)) := fun t =>
    isCompact_iff_compactSpace.1
      ((isCompact_stdSimplex ℝ (Fin 4)).of_isClosed_subset (hc t) fun _ hx => hx.1)
  have : CompactSpace (GluedSpace T.side T.perm T.ideal) :=
    inferInstanceAs (CompactSpace (Quot (GlueStep T.side T.perm T.ideal)))
  exact T.homeo.compactSpace

/-- A triangulation of an empty space has no tetrahedra, and the sum of the weights of its
admissible colourings is `1` at every level: the only colouring is the empty one, and all
products are empty. -/
theorem sum_kauffmanLinsWeight_of_isEmpty {K : Type*} [Field K] [IsEmpty M]
    (T : GluedTetrahedra M) (r : ℕ) (A : Kˣ) :
    ∑ c ∈ T.admissibleColourings r, T.kauffmanLinsWeight A c = 1 := by
  classical
  have hTet : IsEmpty T.Tet := ⟨fun t => isEmptyElim (T.homeo (Quot.mk _
    ⟨t, ⟨fun _ => 1 / 4, ⟨⟨fun _ => by norm_num, by simp⟩, fun a _ => by norm_num⟩⟩⟩))⟩
  have hEdge : IsEmpty T.Edge :=
    ⟨fun e => Quot.ind (β := fun _ => False) (fun x => isEmptyElim x.1) e⟩
  have hFace : IsEmpty T.Face := ⟨fun f => isEmptyElim (T.side (f, false)).1⟩
  have hc : T.admissibleColourings r = {fun e => isEmptyElim e} := by
    ext c
    simp only [admissibleColourings, Finset.mem_filter, Fintype.mem_piFinset,
      Finset.mem_singleton]
    exact ⟨fun _ => Subsingleton.elim _ _,
      fun _ => ⟨fun e => isEmptyElim e, fun x => isEmptyElim x.1⟩⟩
  rw [hc, Finset.sum_singleton, kauffmanLinsWeight]
  simp

end GluedTetrahedra

/-- The triangulation of the empty space: no tetrahedra. -/
def emptyTriangulation : GluedTetrahedra Empty where
  Tet := Empty
  Face := Empty
  side := Equiv.equivOfIsEmpty _ _
  perm f := f.elim
  perm_apex f := f.elim
  ideal t _ := t.elim
  ideal_perm f := f.elim
  homeo :=
    haveI : IsEmpty (GluedSpace (Equiv.equivOfIsEmpty (Empty × Bool) (Empty × Fin 4))
        (fun f => f.elim) fun t _ => t.elim) :=
      ⟨fun z => Quot.ind (β := fun _ => False) (fun p => p.1.elim) z⟩
    Homeomorph.empty

/-- The sum of the weights of the eight admissible colourings of the doubled tetrahedron at the
level `3`, with all four vertices ideal: the colouring zero has the weight `1` and the seven
others the weight `[2]²`, for every `A` with `[2] ≠ 0`. -/
theorem doubledTetrahedron.sum_kauffmanLinsWeight_three {K : Type*} [Field K] (A : Kˣ)
    (h : qInt (A ^ 2) 2 ≠ (0 : K)) :
    ∑ c ∈ (doubledTetrahedron fun _ => True).admissibleColourings 3,
        (doubledTetrahedron fun _ => True).kauffmanLinsWeight A c =
      1 + 7 * qInt (A ^ 2) 2 ^ 2 := by
  have h0 : Nat.card (doubledTetrahedron fun _ => True).Vertex = 0 := by
    rw [Nat.card_congr (doubledTetrahedron.vertexEquiv fun _ => True), Nat.card_eq_fintype_card]
    decide
  have h1 := doubledTetrahedron.turaevViro_level_three A h fun _ => True
  rw [GluedTetrahedra.turaevViro, h0, pow_zero, one_mul] at h1
  rw [h1]
  have : Nat.card {a : Fin 4 // ¬ True} = 0 := by
    rw [Nat.card_eq_fintype_card]
    decide
  rw [this, pow_zero, one_mul]

end TuraevViro
