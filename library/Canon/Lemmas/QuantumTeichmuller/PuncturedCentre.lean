/-
The central exponents of the Chekhov–Fock algebra of a punctured surface at an odd root of unity.
-/
import Canon.Lemmas.QuantumTorus.RootOfUnity.CentralData
import Canon.Lemmas.Surface.EdgeForm
import Canon.Lemmas.Surface.PuncturedTriangulationCount

/-!
# Central exponents of the Chekhov–Fock algebra of a punctured surface

Let a closed surface of genus `g` be triangulated with vertices at `m + 1` punctures `v j`, and
let `K j` be the weight which gives to an edge the number of its ends at `v j`.  When `q ^ 2` is a
primitive `N`-th root of unity with `N` odd, the central exponents of the Chekhov–Fock algebra are
the weights congruent modulo `N` to a combination of the constant weight `1` and of the `K j`
with `j` not the last index, these are independent modulo `N`, and the index of the central
exponents is `(N ^ (3 g + m - 2)) ^ 2` (Bonahon–Liu, Lemma 9 and Proposition 15).  The kernel of
the edge form modulo `N` is taken from `Canon.Lemmas.Surface.PuncturedTriangulationCount`.

## Main results

* `Surface.PuncturedIdealTriangulation.mem_centralExponents_iff`: the central exponents.
* `Surface.PuncturedIdealTriangulation.dvd_of_forall_dvd_centreWeight`: independence modulo `N`.
* `Surface.PuncturedIdealTriangulation.index_centralExponents`: the index.
-/

namespace Surface

namespace PuncturedIdealTriangulation

variable {Sbar : Type*} [TopologicalSpace Sbar] {F E : Type*} {g : ℕ} [Fintype F]
  {R : Type*} [CommRing R] {q : Rˣ} {N : ℕ}

/-- A weight is a central exponent exactly when its edge form against all weights is divisible
by the order `N` of `q ^ 2`. -/
theorem mem_centralExponents_iff_dvd {side : F → Fin 3 → E} (hq : IsPrimitiveRoot (q ^ 2) N)
    (a : E → ℤ) : a ∈ Skein.QuantumTorus.centralExponents q (edgeForm side) ↔
      ∀ b, (N : ℤ) ∣ edgeForm side a b := by
  refine Skein.QuantumTorus.mem_centralExponents.trans (forall_congr' fun b => ?_)
  rw [edgeForm_antisymm side b a, sub_neg_eq_add, ← two_mul, zpow_mul, zpow_ofNat,
    hq.zpow_eq_one_iff_dvd]

/-- The weights which generate the central exponents modulo `N`: `none` is the constant weight
`1`, and `some j` the weight `K j` of the puncture `j`, the last one left out. -/
def centreWeight {m : ℕ} (K : Fin (m + 1) → E → ℤ) : Option (Fin m) → E → ℤ :=
  fun o => o.elim (fun _ => 1) fun j => K j.castSucc

omit [Fintype F] in
/-- A combination of the generating weights. -/
theorem sum_mul_centreWeight {m : ℕ} (K : Fin (m + 1) → E → ℤ) (c : Option (Fin m) → ℤ)
    (i : E) : ∑ o, c o * centreWeight K o i = c none + ∑ j, c (some j) * K j.castSucc i := by
  rw [Fintype.sum_option]
  simp [centreWeight]

variable {m : ℕ} {v : Fin (m + 1) → Sbar}
  (T : PuncturedIdealTriangulation Sbar (Set.range v) F E) (hS : IsOfType Sbar g 0 0)
  (hv : Function.Injective v) {K : Fin (m + 1) → E → ℤ}
  (hK : ∀ (j : Fin (m + 1)) (f : F) (k : Fin 3), K j (T.side f k) =
    (open Classical in
      (if T.toHomeomorph (ClosedRealization.mk T.side f (triangleCorner k)) = v j then 1 else 0) +
      if T.toHomeomorph (ClosedRealization.mk T.side f (triangleCorner (k + 1))) = v j
        then 1 else 0))

include hS hv hK

/-- **The central exponents.**  They are the weights congruent modulo `N` to a combination of
the constant weight `1` and of the weights of the punctures other than the last. -/
theorem mem_centralExponents_iff (hq : IsPrimitiveRoot (q ^ 2) N) (hN : Odd N) (a : E → ℤ) :
    a ∈ Skein.QuantumTorus.centralExponents q (edgeForm T.side) ↔
      ∃ c : Option (Fin m) → ℤ, ∀ i, (N : ℤ) ∣ a i - ∑ o, c o * centreWeight K o i := by
  rw [mem_centralExponents_iff_dvd hq, T.forall_dvd_edgeForm_iff hK hS hv hN (Fin.last m)]
  constructor
  · rintro ⟨c, r, hr, h⟩
    refine ⟨fun o => o.elim c fun j => r j.castSucc, fun i => ?_⟩
    convert h i using 2
    rw [sum_mul_centreWeight, Fin.sum_univ_castSucc]
    simp [hr]
  · rintro ⟨c, h⟩
    refine ⟨c none, Fin.lastCases (0 : ℤ) fun j => c (some j), by simp, fun i => ?_⟩
    convert h i using 2
    rw [sum_mul_centreWeight, Fin.sum_univ_castSucc]
    simp

omit [Fintype F] in
/-- **Independence modulo `N`.**  A combination of the generating weights vanishes modulo `N`
only when all its coefficients do. -/
theorem dvd_of_forall_dvd_centreWeight (hN : Odd N) (c : Option (Fin m) → ℤ)
    (h : ∀ i, (N : ℤ) ∣ ∑ o, c o * centreWeight K o i) (o : Option (Fin m)) :
    (N : ℤ) ∣ c o := by
  obtain ⟨h0, hr⟩ := T.dvd_of_forall_dvd hK hS hv hN (j₀ := Fin.last m) (c := c none)
    (r := Fin.lastCases (0 : ℤ) fun j => c (some j)) (by simp) fun i => by
      convert h i using 1
      rw [sum_mul_centreWeight, Fin.sum_univ_castSucc]
      simp
  cases o with
  | none => exact h0
  | some j => simpa using hr j.castSucc

/-- **The index of the central exponents** is `(N ^ (3 g + m - 2)) ^ 2`, written with
`m + 1` punctures. -/
theorem index_centralExponents [Fintype E] (hq : IsPrimitiveRoot (q ^ 2) N) (hN : Odd N)
    (hgp : 2 < 2 * g + (m + 1)) :
    (Skein.QuantumTorus.centralExponents q (edgeForm T.side)).index =
      (N ^ (3 * g + (m + 1) - 3)) ^ 2 :=
  T.index_eq_pow hK hS hv (Nat.le_add_left 1 m) hgp hN
    (Skein.QuantumTorus.centralExponents q (edgeForm T.side)) (mem_centralExponents_iff_dvd hq)

end PuncturedIdealTriangulation

end Surface
