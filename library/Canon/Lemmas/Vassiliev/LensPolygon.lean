/-
One polygon inscribed in finitely many knots with the same projection.
-/
import Canon.Lemmas.PLAlexander.MapVertices
import Canon.Lemmas.Knot.Braided

/-!
# A polygon inscribed in a family of knots with one projection

Finitely many smooth knots in `ℝ³` whose points at every parameter lie on one vertical line have
a common inscribed polygon, up to the heights of its vertices.

* `Knot.listCycle_map`: the periodic sequence of the images of the members of a nonempty list.
* `PolyLink.mem_edges_iff_listCycle`: the edges of a polygonal knot are the pairs of consecutive
  terms of the periodic sequence of its vertices.
* `PolyLink.norm_sub_le_of_abs_le`, `PolyLink.abs_sub_apply_le_dist`: distances in 3-space and
  differences of coordinates.
* `Vassiliev.exists_polygon_of_sameProj`: for all large `N` and all small tolerances there is an
  embedded polygonal knot in general position with `N` vertices next to the points of one of the
  knots at the parameters `2πj/N`, such that moving its vertices vertically to the heights of
  any other knot of the family gives an embedded polygonal knot with a realisation in the
  isotopy class of that knot.
-/

open scoped Manifold

namespace Knot

/-- The periodic sequence of the images of the members of a nonempty list under a map consists
of the images of the terms of the periodic sequence of the list. -/
theorem listCycle_map {E : Type*} [Zero E] (S : E → E) (l : List E) (hl : 0 < l.length)
    (k : ℤ) : listCycle (l.map S) k = S (listCycle l k) := by
  have hl' : (0 : ℤ) < l.length := by exact_mod_cast hl
  have h1 : (k % (l.length : ℤ)).toNat < l.length := by
    have h0 := Int.emod_nonneg k hl'.ne'
    have h2 := Int.emod_lt_of_pos k hl'
    omega
  unfold listCycle
  rw [List.length_map, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_map, List.getElem?_eq_getElem h1]
  rfl

end Knot

namespace PolyLink

/-- The edges of a polygonal knot with at least one vertex are the pairs of consecutive terms of
the periodic sequence of its vertices. -/
theorem mem_edges_iff_listCycle (P : PolyLink 1) (hl : 0 < (P 0).length) (e : R3 × R3) :
    e ∈ P.edges ↔ ∃ j : ℤ, e = (Knot.listCycle (P 0) j, Knot.listCycle (P 0) (j + 1)) := by
  constructor
  · rintro ⟨i, hi⟩
    obtain rfl : i = 0 := Subsingleton.elim _ _
    obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.1 hi
    have hr' : r < (P 0).length := by rwa [length_edgeList] at hr
    refine ⟨r, ?_⟩
    rw [Knot.listCycle_natCast _ r hr', Knot.listCycle_natCast_add_one _ r hr']
    simp only [edgeList, List.getElem_zip, List.getElem_rotate]
  · rintro ⟨j, rfl⟩
    obtain ⟨r, hr, h2, h3, -⟩ := Knot.exists_listCycle_eq (P 0) hl j
    refine ⟨0, ?_⟩
    rw [h2, h3, List.mem_iff_getElem]
    refine ⟨r, by rwa [length_edgeList], ?_⟩
    simp only [edgeList, List.getElem_zip, List.getElem_rotate]

/-- Two points of 3-space at the same height whose horizontal coordinates differ by at most `δ`
are at distance at most `2δ`. -/
theorem norm_sub_le_of_abs_le {p q : R3} {δ : ℝ} (h0 : |p 0 - q 0| ≤ δ) (h1 : |p 1 - q 1| ≤ δ)
    (h2 : p 2 = q 2) : ‖p - q‖ ≤ 2 * δ := by
  have hδ : 0 ≤ δ := (abs_nonneg _).trans h0
  have h0' := abs_le.1 h0
  have h1' := abs_le.1 h1
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
  simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, h2, sub_self]
  rw [show (2 * δ) = √((2 * δ) ^ 2) from (Real.sqrt_sq (by linarith)).symm]
  apply Real.sqrt_le_sqrt
  nlinarith

/-- The coordinates of two points of 3-space differ by at most the distance of the points. -/
theorem abs_sub_apply_le_dist (p q : R3) (i : Fin 3) : |p i - q i| ≤ dist p q := by
  rw [dist_eq_norm]
  have h := PiLp.norm_apply_le (p - q) i
  simpa [Real.norm_eq_abs] using h

end PolyLink

namespace Vassiliev

open PolyLink Knot

/-- **One polygon inscribed in a finite family of knots with the same projection.**  Let
`L ε` be finitely many knots whose points at every parameter are on one vertical line, and `ε₀`
one of them. Then there are `N₀` and `ε₁ > 0` such that for all `N ≥ N₀` and `ε' ≤ ε₁` there is
a polygonal knot `P` in general position with `N` vertices, the `j`-th one horizontally within
`ε' / N` of the point `L ε₀ 0 (2πj/N)` and at the same height, such that `P` is embedded and its
edges are the segments between consecutive vertices, the polygon through its vertices is simple,
and for every `ε` and every map `S` that moves the `j`-th vertex vertically to the height of
`L ε 0 (2πj/N)` the polygonal knot `P.mapVertices S` is embedded and has a realisation in the
isotopy class of `L ε`. -/
theorem exists_polygon_of_sameProj {ι : Type*} [Finite ι] (L : ι → Link 𝓘(ℝ, R3) R3 1) (ε₀ : ι)
    (hL : ∀ ε t, SameProj (L ε 0 t) (L ε₀ 0 t)) :
    ∃ (N₀ : ℕ) (ε₁ : ℝ), 0 < ε₁ ∧ ∀ N : ℕ, N₀ ≤ N → ∀ ε' : ℝ, 0 < ε' → ε' ≤ ε₁ →
      ∃ P : PolyLink 1, P.Generic ∧ P.Embedded ∧ (P 0).length = N ∧ 3 ≤ N ∧
        (∀ j : ℤ, |listCycle (P 0) j 0 - L ε₀ 0 (2 * Real.pi * j / N) 0| ≤ ε' / N ∧
          |listCycle (P 0) j 1 - L ε₀ 0 (2 * Real.pi * j / N) 1| ≤ ε' / N ∧
          listCycle (P 0) j 2 = L ε₀ 0 (2 * Real.pi * j / N) 2) ∧
        (∀ e, e ∈ P.edges ↔ ∃ j : ℤ, e = (listCycle (P 0) j, listCycle (P 0) (j + 1))) ∧
        (∀ s t, polyPath N (listCycle (P 0)) s = polyPath N (listCycle (P 0)) t →
          ∃ m : ℤ, s - t = m * (2 * Real.pi)) ∧
        ∀ (ε : ι) (S : R3 → R3),
          (∀ j : ℤ, S (listCycle (P 0) j) =
            withHeight (listCycle (P 0) j) (L ε 0 (2 * Real.pi * j / N) 2)) →
          (P.mapVertices S).Embedded ∧ ∃ (B : Fin 1 → Set ℝ) (γ : ℝ) (q : Fin 1 → ℝ → R3),
            Realises (P.mapVertices S) B γ q ∧ NearIso q (L ε) := by
  have hne : Nonempty ι := ⟨ε₀⟩
  choose N₀f ε₁f hε₁f H using fun ε => (L ε).exists_nearIso_polyPath
  obtain ⟨a, ha⟩ := Finite.exists_max N₀f
  obtain ⟨b, hb⟩ := Finite.exists_min ε₁f
  refine ⟨max (N₀f a) 3, ε₁f b / 2, half_pos (hε₁f b), ?_⟩
  intro N hN ε' hε' hε'le
  have hN3 : 3 ≤ N := (le_max_right _ _).trans hN
  have hN0 : 0 < N := by omega
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN0
  have hNf : ∀ ε, N₀f ε ≤ N := fun ε => (ha ε).trans ((le_max_left _ _).trans hN)
  have hεf : ∀ ε, 2 * (ε' / N) ≤ ε₁f ε / N := by
    intro ε
    have h1 : 2 * ε' ≤ ε₁f ε := by linarith [hb ε]
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right h1 hN'.le
  -- the polygon: the points of `L ε₀` at the parameters `2πk/N`, moved to general position
  have hlen₀ : ∀ i : Fin 1,
      (List.ofFn fun k : Fin N => L ε₀ i (2 * Real.pi * ((k : ℕ) : ℝ) / N)).length = N :=
    fun i => List.length_ofFn
  obtain ⟨P, hPP₀, hgen⟩ := exists_generic_near
    (fun i : Fin 1 => List.ofFn fun k : Fin N => L ε₀ i (2 * Real.pi * ((k : ℕ) : ℝ) / N))
    (fun i => by rw [hlen₀ i]; exact hN3) (div_pos hε' hN')
  have hlen : ∀ i, (P i).length = N := fun i => (hPP₀ i).length_eq.trans (hlen₀ i)
  have hpos : 0 < (P 0).length := by rw [hlen 0]; exact hN0
  have hclose : ∀ k : ℤ, dist (listCycle (P 0) k) (L ε₀ 0 (2 * Real.pi * k / N)) < ε' / N ∧
      listCycle (P 0) k 2 = L ε₀ 0 (2 * Real.pi * k / N) 2 := by
    intro k
    obtain ⟨r, hr, h1, -, m, hm⟩ := exists_listCycle_eq (P 0) hpos k
    have hr₀ :
        r < (List.ofFn fun k : Fin N => L ε₀ 0 (2 * Real.pi * ((k : ℕ) : ℝ) / N)).length := by
      rw [hlen₀ 0, ← hlen 0]
      exact hr
    have h2 := (hPP₀ 0).get hr hr₀
    have h3 : (List.ofFn fun k : Fin N => L ε₀ 0 (2 * Real.pi * ((k : ℕ) : ℝ) / N)).get
        ⟨r, hr₀⟩ = L ε₀ 0 (2 * Real.pi * k / N) := by
      simp only [List.get_eq_getElem, List.getElem_ofFn]
      have hk : 2 * Real.pi * (k : ℝ) / N = 2 * Real.pi * (r : ℝ) / N + m * (2 * Real.pi) := by
        rw [hm, hlen 0]
        push_cast
        field_simp
      rw [hk, ((L ε₀).periodic 0).int_mul m]
    rw [h1, ← h3]
    exact h2
  have hper : ∀ k : ℤ, listCycle (P 0) (k + N) = listCycle (P 0) k := by
    intro k
    have h1 := listCycle_add_length (P 0) k
    rwa [hlen 0] at h1
  -- the polygons through the vertices moved to the heights of the knot `L ε`
  have key : ∀ (ε : ι) (S : R3 → R3), (∀ j : ℤ, S (listCycle (P 0) j) =
        withHeight (listCycle (P 0) j) (L ε 0 (2 * Real.pi * j / N) 2)) →
      NearIso (fun i => polyPath N (listCycle (P.mapVertices S i))) (L ε) ∧
        ∀ i j s t, polyPath N (listCycle (P.mapVertices S i)) s =
          polyPath N (listCycle (P.mapVertices S j)) t →
            i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
    intro ε S hS
    have hmap : ∀ (i : Fin 1) (k : ℤ),
        listCycle (P.mapVertices S i) k = S (listCycle (P 0) k) := by
      intro i k
      obtain rfl : i = 0 := Subsingleton.elim _ _
      exact listCycle_map S (P 0) hpos k
    refine H ε N (hNf ε) (fun i => listCycle (P.mapVertices S i)) (fun i k => ?_)
      (fun i k => ?_)
    · rw [hmap, hmap, hper]
    · obtain rfl : i = 0 := Subsingleton.elim _ _
      rw [hmap, hS]
      obtain ⟨h1, h2⟩ := hclose k
      refine (norm_sub_le_of_abs_le ?_ ?_ ?_).trans (hεf ε)
      · rw [withHeight_zero, (hL ε _).1]
        exact (abs_sub_apply_le_dist _ _ 0).trans h1.le
      · rw [withHeight_one, (hL ε _).2]
        exact (abs_sub_apply_le_dist _ _ 1).trans h1.le
      · rw [withHeight_two]
  -- the polygon itself is the case of the knot `L ε₀`
  have hid : P.mapVertices id = P := by
    funext i
    simp [PolyLink.mapVertices]
  have key₀ := key ε₀ id fun j => by
    rw [id, ← (hclose j).2]
    exact ext3 (by simp) (by simp) (by simp)
  rw [hid] at key₀
  have hinj₀ := key₀.2
  refine ⟨P, hgen, embedded_of_polyPath hN3 P hlen hinj₀, hlen 0, hN3, fun j => ?_,
    fun e => mem_edges_iff_listCycle P hpos e, fun s t hst => (hinj₀ 0 0 s t hst).2,
    fun ε S hS => ?_⟩
  · obtain ⟨h1, h2⟩ := hclose j
    exact ⟨(abs_sub_apply_le_dist _ _ 0).trans h1.le,
      (abs_sub_apply_le_dist _ _ 1).trans h1.le, h2⟩
  · obtain ⟨hnear, hinj⟩ := key ε S hS
    have hlenS : ∀ i, (P.mapVertices S i).length = N := fun i => by
      rw [PolyLink.mapVertices_apply, List.length_map, hlen i]
    exact ⟨embedded_of_polyPath hN3 _ hlenS hinj, _, _, _,
      realises_polyPath hN3 _ hlenS hinj, hnear⟩

end Vassiliev
