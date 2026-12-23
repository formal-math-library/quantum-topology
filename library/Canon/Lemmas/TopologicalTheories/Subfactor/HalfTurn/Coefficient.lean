import Canon.Lemmas.TopologicalTheories.Subfactor.HalfTurn.ClickRotation
import Canon.Lemmas.TopologicalTheories.Subfactor.HalfTurn.TopPart
import Canon.Lemmas.TopologicalTheories.Subfactor.HalfTurn.CoefficientSupport

/-!
# The diagonal coefficients of a half turn

If the rotation fixes the projection of a vertex at the level `6` or `8`, its half turn is
self-adjoint, so its diagonal coefficients at walks are real. They are sums of products of cells
over the pairs of walks that the cells allow.

## Main definitions

* `FarTopology.Subfactor.vertexCoef`: two clicks of the projection of a vertex.

## Main results

* `FarTopology.Subfactor.conj_sum_single`: level `6`.
* `FarTopology.Subfactor.conj_sum_double`: level `8`.
-/

open scoped ComplexConjugate

noncomputable section

namespace FarTopology.Subfactor

open LambdaLattice SmallIndexSubfactors

section Sums

variable {G : GradedShape} {n : ℕ}

/-- A sum over pairs of walks with one end is a sum over any set that holds its support. -/
theorem sum_walks_pairs (f : List G.V → List G.V → ℂ) (T : Finset (List G.V × List G.V))
    (hT : ∀ x ∈ T, ∃ u, x.1 ∈ walks G n u ∧ x.2 ∈ walks G n u)
    (h0 : ∀ u, ∀ p ∈ walks G n u, ∀ q ∈ walks G n u, f p q ≠ 0 → (p, q) ∈ T) :
    ∑ u, ∑ p ∈ walks G n u, ∑ q ∈ walks G n u, f p q = ∑ x ∈ T, f x.1 x.2 := by
  have hd : ∀ u ∈ (Finset.univ : Finset G.V), ∀ w ∈ (Finset.univ : Finset G.V), u ≠ w →
      Disjoint (walks G n u ×ˢ walks G n u) (walks G n w ×ˢ walks G n w) := by
    intro u _ w _ huw
    rw [Finset.disjoint_left]
    exact fun x hx hx' => huw (eq_of_mem_walks (Finset.mem_product.1 hx).1
      (Finset.mem_product.1 hx').1)
  calc ∑ u, ∑ p ∈ walks G n u, ∑ q ∈ walks G n u, f p q
      = ∑ x ∈ Finset.univ.biUnion fun u => walks G n u ×ˢ walks G n u, f x.1 x.2 := by
        rw [Finset.sum_biUnion fun u hu w hw => hd u hu w hw]
        exact Finset.sum_congr rfl fun u _ => (Finset.sum_product' _ _ _).symm
    _ = ∑ x ∈ T, f x.1 x.2 := by
        refine (Finset.sum_subset (fun x hx => ?_) fun x hx hxT => ?_).symm
        · obtain ⟨u, h1, h2⟩ := hT x hx
          exact Finset.mem_biUnion.2 ⟨u, Finset.mem_univ _, Finset.mem_product.2 ⟨h1, h2⟩⟩
        · obtain ⟨u, -, hu⟩ := Finset.mem_biUnion.1 hx
          by_contra h
          exact hxT (h0 u _ (Finset.mem_product.1 hu).1 _ (Finset.mem_product.1 hu).2 h)

end Sums

variable {G H : GradedShape} (S : VertShape G H) (m : ℝ) (y₀ : G.V)

/-- Two clicks of the projection of a vertex, at a pair of walks. -/
def vertexCoef (cl : G.V → G.V → H.V → H.V → ℂ) (n : ℕ) (v : G.V) (p q : List G.V) : ℂ :=
  ∑ P ∈ walks G n v, doubleCoef S m y₀ cl n P p q

/-- The inverse trace of the end of a walk. -/
def endFactor (n : ℕ) (p : List G.V) : ℝ := m ^ n / G.weight (p.headD G.base)

/-- The factor at the end of a walk is positive. -/
theorem endFactor_pos (hm : 0 < m) (n : ℕ) (p : List G.V) : 0 < endFactor m n p := by
  have := G.weight_pos (p.headD G.base)
  simp only [endFactor]
  positivity

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
  {L : LambdaLattice 𝔄} {F : RowFrame L 0 G} {E : RowFrame L 1 H} {S : VertShape G H}
  (V : VertFrame F E S) {y₀ : G.V} (hy : ∀ b, G.adj G.base b ↔ b = y₀)
  (hv : S.vadj y₀ H.base)

/-- The trace against a self-adjoint element of a self-adjoint one is real. -/
theorem conj_tr_mul {x z : 𝔄} (hx : star x = x) (hz : star z = z) :
    conj (L.tr (x * z)) = L.tr (x * z) := by
  rw [← L.tr_star, star_mul, hx, hz, L.tr_mul_comm]

include hy hv in
/-- Two clicks of the projection of a vertex, read on two walks. -/
theorem tr_doubleClick_endProj {n : ℕ} (hn : 1 ≤ n) {v u : G.V} {p q : List G.V}
    (hp : p ∈ walks G n u) (hq : q ∈ walks G n u) :
    L.tr (click L 0 n (click L 1 n (L.shift (endProj F n v))) * (word F p * star (word F q))) =
      vertexCoef S L.modulus y₀ V.cell n v p q := by
  obtain ⟨-, t, ht⟩ := V.exists_vert_base_eq hv
  rw [show endProj F n v = ∑ P ∈ walks G n v, word F P * star (word F P) from rfl,
    show L.shift (∑ P ∈ walks G n v, word F P * star (word F P)) =
      L.shiftHom.toAlgHom (∑ P ∈ walks G n v, word F P * star (word F P)) from rfl,
    map_sum, map_sum, map_sum, Finset.sum_mul, map_sum, vertexCoef]
  exact Finset.sum_congr rfl fun P hP => tr_doubleClick_mul_word V hy hv ht hn hP hp hq

/-- The trace of a product as a sum over a set that holds the support of one factor. -/
private theorem tr_mul_eq_sum_pairs {n : ℕ} {x y : 𝔄} (hy : y ∈ L.alg 0 n)
    {f g : List G.V → List G.V → ℂ}
    (hf : ∀ u, ∀ p ∈ walks G n u, ∀ q ∈ walks G n u,
      L.tr (x * (word F p * star (word F q))) = f p q)
    (hg : ∀ u, ∀ p ∈ walks G n u, ∀ q ∈ walks G n u,
      L.tr (y * (word F p * star (word F q))) = g p q)
    (T : Finset (List G.V × List G.V))
    (hT : ∀ z ∈ T, ∃ u, z.1 ∈ walks G n u ∧ z.2 ∈ walks G n u)
    (h0 : ∀ u, ∀ p ∈ walks G n u, ∀ q ∈ walks G n u, f p q ≠ 0 → (p, q) ∈ T) :
    L.tr (x * y) = ∑ z ∈ T, (endFactor L.modulus n z.1 : ℂ) * (f z.1 z.2 * g z.2 z.1) := by
  rw [tr_mul_eq_sum_walks F x (by rwa [Nat.zero_add]),
    ← sum_walks_pairs (fun p q => (endFactor L.modulus n p : ℂ) * (f p q * g q p)) T hT
      fun u p hp q hq h => h0 u p hp q hq (left_ne_zero_of_mul (right_ne_zero_of_mul h))]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun p hp =>
    Finset.sum_congr rfl fun q hq => ?_
  obtain ⟨r, hr, -, hat, -⟩ := exists_tail_of_mem_walks hp
  rw [hf u p hp q hq, hg u q hq p hp, F.tr_proj u n hat, endFactor, hr, List.headD_cons,
    div_eq_mul_inv]
  push_cast
  rw [inv_div]
  ring

include hy hv in
/-- **Level six.** -/
theorem conj_sum_single (hst : L.IsStandard) {v : G.V} {c : H.V}
    (hrot : rotation L 6 (endProj F 6 v) = endProj F 6 v) {s : List H.V}
    (hs : s ∈ walks H 6 c) {nz : G.V → G.V → H.V → H.V → Bool}
    (hcl : ∀ a b c d, V.cell a b c d ≠ 0 → nz a b c d = true) :
    conj (∑ x ∈ singlePairs nz y₀ 6 s, (endFactor L.modulus 6 x.1 : ℂ) *
        (singleCoef S L.modulus y₀ V.cell 6 s x.1 x.2 *
          vertexCoef S L.modulus y₀ V.cell 6 v x.2 x.1)) =
      ∑ x ∈ singlePairs nz y₀ 6 s, (endFactor L.modulus 6 x.1 : ℂ) *
        (singleCoef S L.modulus y₀ V.cell 6 s x.1 x.2 *
          vertexCoef S L.modulus y₀ V.cell 6 v x.2 x.1) := by
  obtain ⟨-, t, ht⟩ := V.exists_vert_base_eq hv
  set X := click L 0 6 (click L 1 6 (L.shift (endProj F 6 v))) with hX
  set Z := word E s * star (word E s) with hZ'
  have hXm : X ∈ L.alg 0 6 := click_mem 0 6 _
  have hZ : Z ∈ L.alg 1 (1 + 6) := mul_mem (word_mem E hs).1 (star_mem (word_mem E hs).1)
  have h := star_turns_half hst (m := 3) (endProj_mem F 6 v) (star_endProj F 6 v) hrot
  rw [show turns L (2 * 3) (endProj F 6 v) 3 = click L 1 6 (L.shift X) from rfl] at h
  have key := conj_tr_mul (L := L) h (show star Z = Z by rw [hZ', star_mul, star_star])
  rwa [tr_click_shift_mul hXm hZ, tr_mul_eq_sum_pairs hXm
    (fun u p hp q hq => tr_click_mul_word V hy hv ht (by omega) hs hp hq)
    (fun u p hp q hq => tr_doubleClick_endProj V hy hv (by omega) hp hq) _
      (fun _ => exists_end_of_mem_singlePairs)
    fun u p hp q hq hne => mem_singlePairs hy hcl S _ (by omega) hs hp hq hne] at key

include hy hv in
/-- **Level eight.** -/
theorem conj_sum_double (hst : L.IsStandard) {v w : G.V}
    (hrot : rotation L 8 (endProj F 8 v) = endProj F 8 v) {s : List G.V}
    (hs : s ∈ walks G 8 w) {nz : G.V → G.V → H.V → H.V → Bool}
    (hcl : ∀ a b c d, V.cell a b c d ≠ 0 → nz a b c d = true) :
    conj (∑ x ∈ doublePairs nz y₀ 8 s, (endFactor L.modulus 8 x.1 : ℂ) *
        (doubleCoef S L.modulus y₀ V.cell 8 s x.1 x.2 *
          vertexCoef S L.modulus y₀ V.cell 8 v x.2 x.1)) =
      ∑ x ∈ doublePairs nz y₀ 8 s, (endFactor L.modulus 8 x.1 : ℂ) *
        (doubleCoef S L.modulus y₀ V.cell 8 s x.1 x.2 *
          vertexCoef S L.modulus y₀ V.cell 8 v x.2 x.1) := by
  obtain ⟨-, t, ht⟩ := V.exists_vert_base_eq hv
  set X := click L 0 8 (click L 1 8 (L.shift (endProj F 8 v))) with hX
  set Z := word F s * star (word F s) with hZ'
  have hXm : X ∈ L.alg 0 8 := click_mem 0 8 _
  have hZ : Z ∈ L.alg 0 8 := by
    have := (word_mem F hs).1
    rw [Nat.zero_add] at this
    exact mul_mem this (star_mem this)
  have hG : ∀ a : 𝔄, click L 1 8 (L.shift a) ∈ L.alg 1 (8 + 1) := fun a => click_mem 1 8 _
  have h := star_turns_half hst (m := 4) (endProj_mem F 8 v) (star_endProj F 8 v) hrot
  rw [show turns L (2 * 4) (endProj F 8 v) 4 = click L 0 8 (click L 1 8 (L.shift X)) from rfl] at h
  have key := conj_tr_mul (L := L) h (show star Z = Z by rw [hZ', star_mul, star_star])
  rwa [← tr_click_shift_mul hZ (hG X), L.tr_mul_comm, tr_click_shift_mul hXm (hG Z),
    tr_mul_eq_sum_pairs hXm
      (fun u p hp q hq => tr_doubleClick_mul_word V hy hv ht (by omega) hs hp hq)
      (fun u p hp q hq => tr_doubleClick_endProj V hy hv (by omega) hp hq) _
      (fun _ => exists_end_of_mem_doublePairs)
      fun u p hp q hq hne => mem_doublePairs hy hcl S _ (by omega) hs hp hq hne] at key

end FarTopology.Subfactor

end
