import Canon.Export.TQFT.LevelConstants
import Canon.Lemmas.Links3.Proofs.TuraevViro.StateSumWeights
import Canon.Lemmas.QuantumGroup.SixJ.RootOfUnity
import Canon.Published3.TuraevViro.StateSum
import Canon.RepresentationTheory.QuantumGroup.TriangleCoefficient
import Canon.Topology.ThreeManifold.TuraevViro.ColourWeight

/-!
# Colourings, summands and constants of the Turaev–Viro state sums

Some proofs about Turaev–Viro invariants have their own sets of even colourings, their own summand
of a colouring and their own weights and constants. This file compares them with the official ones.

## Main results

* `Published3.Links.mem_so3AdmissibleColourings_iff`: the `SO(3)`-admissible colourings.
* `Published3.Links.stateSumTerm_eq_spinNetworkTerm`: the summand of a colouring.
* `Published3.Links.turaevViroEta_eq_levelEta`: the normalising constant.
* `Published3.Links.edgeWeight_plain`, `Published3.Links.colorWeight_eq_colourWeight`: the weights
  of edges and colours.
* `Published3.Links.faceSymbol_eq_triangleWeight`, `Published3.Links.triangleCoefficient_sq`: the
  weight of a triple of colours and its square root.
-/

noncomputable section

namespace Published3.Links

section Colourings

variable {M : Type*} [TopologicalSpace M] (T : TuraevViro.GluedTetrahedra M)
  (hM : Canon.IsTopologicalManifoldWithBoundary 3 M)

/-- **`SO(3)`-admissible colourings.** At every level `r ≥ 2` the `SO(3)`-admissible colourings of
an official triangulation are those of the same triangulation in the proofs, read through the
bijection of the edges. -/
theorem mem_so3AdmissibleColourings_iff {r : ℕ} (hr : 2 ≤ r) (c : T.toOtherGluing.Edge → ℕ) :
    c ∘ T.otherEdgeEquiv ∈ so3AdmissibleColourings T r ↔
      c ∈ (T.toOtherTriangulation hM).so3AdmissibleColorings r := by
  rw [so3AdmissibleColourings, Canon.GluedTriangulation.so3AdmissibleColorings, Finset.mem_filter,
    Finset.mem_filter, T.mem_admissibleColourings_iff_other hM hr]
  exact and_congr_right fun _ => T.otherEdgeEquiv.forall_congr fun _ => Iff.rfl

/-- **The summand of a colouring** in the state sum of an official triangulation at the Kauffman
variable `A` is that of the same triangulation in the proofs at `q = A²`. -/
theorem stateSumTerm_eq_spinNetworkTerm {K : Type*} [Field K] (A : Kˣ)
    (c : T.toOtherGluing.Edge → ℕ) :
    stateSumTerm T A (c ∘ T.otherEdgeEquiv) =
      (T.toOtherTriangulation hM).spinNetworkTerm (A ^ 2) c :=
  T.kauffmanLinsWeight_eq_other hM A c

end Colourings

/-- **The normalising constant** `η` of the proofs at the level `r` and `q = A²` is the official
constant at `A` with the index `p = 2r`. -/
theorem turaevViroEta_eq_levelEta (r : ℕ) (A : ℂˣ) :
    Canon.turaevViroEta r (A ^ 2) = Export.levelEta (2 * r) A := by
  simp [Canon.turaevViroEta, Export.levelEta, WRT.eta]

/-- The weights of a colour in the two parts of the library. -/
private theorem colorWeight_eq (q : ℂˣ) (i : ℕ) :
    QuantumGroup.colorWeight q i = Canon.colorWeight q i := by
  rw [QuantumGroup.colorWeight, Canon.colorWeight, ← TuraevViro.qInt_natCast_eq_other]
  push_cast
  rfl

/-- **The weight of an edge** of a coloured triangulation is the official weight of that edge in
the face pairing of the triangulation. -/
theorem edgeWeight_plain {M : Type*} [TopologicalSpace M] (T : Canon.GluedTriangulation M)
    (q : ℂˣ) (c : T.Edge → ℕ) (e : T.toTetrahedralGluing.plain.Edge) :
    T.toTetrahedralGluing.plain.edgeWeight q (c ∘ plainEdgeEquiv T) e =
      T.edgeWeight q c (plainEdgeEquiv T e) :=
  colorWeight_eq q _

/-- **The weight of a colour** at a complex unit `q` with `q² ≠ 1` is the official one. -/
theorem colorWeight_eq_colourWeight (q : ℂˣ) (hq : q ^ 2 ≠ 1) (i : ℕ) :
    Canon.colorWeight q i = TuraevViro.colourWeight q i := by
  have h0 : (q : ℂ) - (q : ℂ)⁻¹ ≠ 0 := fun h => hq (Units.ext (by
    rw [Units.val_pow_eq_pow_val, sq, Units.val_one]
    nth_rewrite 2 [sub_eq_zero.1 h]
    exact mul_inv_cancel₀ q.ne_zero))
  have h := QuantumGroup.sub_inv_mul_balancedInt_eq_zpow_sub q ((i : ℤ) + 1)
  rw [← colorWeight_eq, QuantumGroup.colorWeight, TuraevViro.colourWeight]
  congr 1
  rw [eq_div_iff h0, mul_comm, h, zpow_neg, inv_pow]
  norm_cast

/-- **The weight of a triple of colours** at `q = A²` is the official face symbol at `A`. -/
theorem faceSymbol_eq_triangleWeight {K : Type*} [Field K] (A : Kˣ) (i j k : ℕ) :
    TuraevViro.faceSymbol A i j k = Canon.triangleWeight (A ^ 2) i j k := by
  simp only [TuraevViro.faceSymbol, Canon.triangleWeight, TuraevViro.qFactorial_eq_other, mul_assoc]

/-- **The triangle coefficient** of three half-integer colours is a square root of the weight of
the triple of the doubled colours, up to the sign `(-1)^s` of that weight. -/
theorem triangleCoefficient_sq (q : ℂˣ) (i j k : ℕ) :
    QuantumGroup.triangleCoefficient q (i / 2) (j / 2) (k / 2) ^ 2 =
      (-1) ^ ((i + j + k) / 2) * Canon.triangleWeight q i j k := by
  have hfac : ∀ n : ℕ, ∏ a ∈ Finset.range n, ∑ b ∈ Finset.range (a + 1),
      (q : ℂ) ^ ((a : ℤ) - 2 * (b : ℤ)) = Canon.qFactorial q n := fun n => by
    refine Finset.prod_congr rfl fun a _ => ?_
    rw [Canon.qInt, if_pos (Int.natCast_nonneg _), Int.natAbs_natCast, Canon.qNat]
    refine Finset.sum_congr rfl fun b _ => ?_
    push_cast
    rw [add_sub_cancel_right]
  have hfloor : ∀ a b c : ℕ, ⌊(a / 2 + b / 2 - c / 2 : ℚ)⌋₊ = (a + b - c) / 2 := fun a b c => by
    rcases le_total c (a + b) with h | h
    · rw [show (a / 2 + b / 2 - c / 2 : ℚ) = ((a + b - c : ℕ) : ℚ) / (2 : ℕ) by
        push_cast [h]; ring]
      exact Nat.floor_div_eq_div _ _
    · rw [Nat.sub_eq_zero_of_le h, Nat.floor_of_nonpos]
      have : (a + b : ℚ) ≤ c := by exact_mod_cast h
      linarith
  have hsum : ⌊(i / 2 + j / 2 + k / 2 : ℚ)⌋₊ = (i + j + k) / 2 := by
    rw [show (i / 2 + j / 2 + k / 2 : ℚ) = ((i + j + k : ℕ) : ℚ) / (2 : ℕ) by push_cast; ring]
    exact Nat.floor_div_eq_div _ _
  simp only [QuantumGroup.triangleCoefficient, hfac, hfloor, hsum, QuantumGroup.cpow_half_sq,
    Canon.triangleWeight]
  rw [← mul_div_assoc, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul,
    add_comm k i, mul_right_comm]

end Published3.Links
