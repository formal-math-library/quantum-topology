/-
The base of the induction: right-angled balls with ideal vertices.
-/
import Canon.Lemmas.Geometry.CirclePattern.RightAngledWalls
import Canon.Lemmas.Manifold3.Pattern.CuspedBase

/-!
# Realisations of patterned balls

A ball whose faces form a triangulated sphere with diagonals at the four-valent ideal vertices and
without short cycles is realised by a right-angled polyhedron with ideal vertices, whose planes
form a cusped pattern; the mirror image supplies the other orientation.

## Main results

* `Manifold3.Pattern.tripleSign_eq_sign_planeDet`: the sign of three orthogonal planes.
* `Manifold3.Pattern.nonempty_realisation_ball`: the realisation.
-/

noncomputable section

namespace Manifold3.Pattern

open CirclePattern Hyperbolic

/-- Three pairwise orthogonal planes show the sign of their determinant. -/
theorem tripleSign_eq_sign_planeDet {u v w : Wall} (huv : u.inner v = 0) (hvw : v.inner w = 0)
    (hwu : w.inner u = 0) : tripleSign u v w = SignType.sign (Wall.planeDet u v w) := by
  have hdet : Matrix.det !![u.a, u.b.re, u.b.im, u.d; v.a, v.b.re, v.b.im, v.d;
      w.a, w.b.re, w.b.im, w.d; 1, 0, 0, 1] =
      Wall.planeDet u v w - Wall.planeDetCo u v w := by
    simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove, Wall.planeDet,
      Wall.planeDetCo]
    ring
  have h := Wall.planeDet_mul_planeDetCo huv hvw hwu
  rw [tripleSign, hdet]
  rcases lt_trichotomy (Wall.planeDet u v w) 0 with hp | hp | hp
  · rw [sign_neg hp, sign_neg (by nlinarith)]
  · rw [hp, zero_mul] at h
    linarith
  · rw [sign_pos hp, sign_pos (by nlinarith)]

/-- **The ball.** A right-angled pattern on a triangulated sphere seen from an ideal vertex
realises the piece with trivial group whose adjacent faces are the edges off the diagonals, with
any sign that is one nonzero constant on the positively oriented triangles without diagonal and
the opposite one on the others. -/
theorem nonempty_realisation_ball {G V F : Type} [Group G] [Subsingleton G] [MulAction G V]
    [Fintype V] [Fintype F] [DecidableEq V] [DecidableEq F] {S : Sphere V F} (Q : S.IdealQuad)
    {Z : Finset (Sym2 V)} (h : IsRightAngledPattern S.triangles Z Q.lines)
    (hcard : 6 ≤ Fintype.card V) (hdiag : s(S.tail Q.diag, S.head Q.diag) ∈ Z)
    (hone : ∀ d, s(S.tail d, S.head d) ∈ Z →
      s(S.tail (Sphere.next d), S.head (Sphere.next d)) ∉ Z)
    {D : SimpleGraph V}
    (hD : ∀ u v, D.Adj u v ↔ ∃ d, S.tail d = u ∧ S.head d = v ∧ s(u, v) ∉ Z)
    {σ : V → V → V → SignType} {ε : SignType} (hε : ε ≠ 0)
    (hσ : ∀ d, s(S.tail d, S.head d) ∉ Z → s(S.head d, S.third d) ∉ Z →
      s(S.third d, S.tail d) ∉ Z →
      σ (S.tail d) (S.head d) (S.third d) = ε ∧ σ (S.head d) (S.tail d) (S.third d) = -ε) :
    Nonempty (Realisation G D σ) := by
  obtain ⟨W, hedge, hother, hpos, hcusp⟩ := Q.exists_rightAngledWalls h hcard hdiag hone
  have hadj : ∀ u v, u ≠ v → (D.Adj u v ↔ (W.wall u).inner (W.wall v) = 0) := fun u v huv =>
    ⟨fun ha => by
      obtain ⟨d, rfl, rfl, hZ⟩ := (hD u v).1 ha
      rw [hedge d, if_neg hZ],
    fun h0 => by
      by_cases hd : ∃ d, S.tail d = u ∧ S.head d = v
      · obtain ⟨d, rfl, rfl⟩ := hd
        refine (hD _ _).2 ⟨d, rfl, rfl, fun hZ => ?_⟩
        rw [hedge d, if_pos hZ] at h0
        norm_num at h0
      · push Not at hd
        have := hother u v huv fun d hd' => hd d hd'.1 hd'.2
        linarith⟩
  have hD' : ∀ u v, D.Adj u v → s(u, v) ∈ edgeSet S.triangles ∧ s(u, v) ∉ Z := fun u v ha => by
    obtain ⟨d, h1, h2, hZ⟩ := (hD u v).1 ha
    exact ⟨S.mem_edgeSet.2 ⟨d, h1, h2⟩, hZ⟩
  have key : ∀ u v w, D.Adj u v → D.Adj v w → D.Adj w u →
      (0 < Wall.planeDet (W.wall u) (W.wall v) (W.wall w) ∧ σ u v w = ε) ∨
        (Wall.planeDet (W.wall u) (W.wall v) (W.wall w) < 0 ∧ σ u v w = -ε) := by
    intro u v w huv hvw hwu
    obtain ⟨eu, zu⟩ := hD' u v huv
    obtain ⟨ev, zv⟩ := hD' v w hvw
    obtain ⟨ew, zw⟩ := hD' w u hwu
    obtain ⟨t, ht, hvert⟩ := h.triangle u v w huv.ne hvw.ne hwu.ne
      (by simp [Finset.insert_subset_iff, eu, ev, ew])
      (le_of_eq_of_le (Finset.card_eq_zero.2 (Finset.disjoint_iff_inter_eq_empty.1
        (by simp [Finset.disjoint_left, zu, zv, zw]))) zero_le_one)
    obtain ⟨f, -, rfl⟩ := Finset.mem_image.1 ht
    obtain ⟨i, hi⟩ := S.mem_vertices_triangle.1 (hvert ▸ (by simp) :
      u ∈ vertices (S.triangle f))
    obtain ⟨j, hj⟩ := S.mem_vertices_triangle.1 (hvert ▸ (by simp) :
      v ∈ vertices (S.triangle f))
    obtain ⟨k, hk⟩ := S.mem_vertices_triangle.1 (hvert ▸ (by simp) :
      w ∈ vertices (S.triangle f))
    have hji : j ≠ i := fun e => huv.ne (by rw [← hi, ← hj, e])
    have hki : k ≠ i := fun e => hwu.ne (by rw [← hk, ← hi, e])
    have hkj : k ≠ j := fun e => hvw.ne (by rw [← hj, ← hk, e])
    have hcases : ∀ i j k : Fin 3, j ≠ i → k ≠ i → k ≠ j →
        (j = i + 1 ∧ k = i + 1 + 1) ∨ (i = j + 1 ∧ k = j + 1 + 1) := by decide
    rcases hcases i j k hji hki hkj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · obtain rfl : u = S.tail (f, i) := hi.symm
      obtain rfl : v = S.head (f, i) := hj.symm
      obtain rfl : w = S.third (f, i) := hk.symm
      exact Or.inl ⟨hpos _ zu zv zw, (hσ _ zu zv zw).1⟩
    · obtain rfl : v = S.tail (f, j) := hj.symm
      obtain rfl : u = S.head (f, j) := hi.symm
      obtain rfl : w = S.third (f, j) := hk.symm
      rw [Sym2.eq_swap] at zu zv zw
      refine Or.inr ⟨?_, (hσ _ zu zw zv).2⟩
      rw [Wall.planeDet_swap]
      exact neg_lt_zero.2 (hpos _ zu zw zv)
  have horth : ∀ (P : RightAngledWalls V), (∀ u v, u ≠ v → (D.Adj u v ↔
      (P.wall u).inner (P.wall v) = 0)) → ∀ u v w, D.Adj u v → D.Adj v w → D.Adj w u →
      tripleSign (P.wall u) (P.wall v) (P.wall w) =
        SignType.sign (Wall.planeDet (P.wall u) (P.wall v) (P.wall w)) :=
    fun P hP u v w h1 h2 h3 => tripleSign_eq_sign_planeDet ((hP u v h1.ne).1 h1)
      ((hP v w h2.ne).1 h2) ((hP w u h3.ne).1 h3)
  rcases ε with _ | _ | _
  · exact absurd rfl hε
  · have hadj' : ∀ u v, u ≠ v → (D.Adj u v ↔ (W.mirror.wall u).inner (W.mirror.wall v) = 0) :=
      fun u v huv => by
        show D.Adj u v ↔ (Wall.mirror _).inner (Wall.mirror _) = 0
        rw [Wall.inner_mirror]
        exact hadj u v huv
    refine ⟨Realisation.ofCuspedPattern W.mirror hadj' (fun u v w h1 h2 h3 => ?_) hcusp.mirror⟩
    rw [horth _ hadj' u v w h1 h2 h3]
    show SignType.sign (Wall.planeDet (Wall.mirror _) (Wall.mirror _) (Wall.mirror _)) = _
    rw [Wall.planeDet_mirror]
    rcases key u v w h1 h2 h3 with ⟨hp, hs⟩ | ⟨hp, hs⟩
    · rw [hs, sign_neg (neg_lt_zero.2 hp)]
      rfl
    · rw [hs, sign_pos (neg_pos.2 hp)]
      rfl
  · refine ⟨Realisation.ofCuspedPattern W hadj (fun u v w h1 h2 h3 => ?_) hcusp⟩
    rw [horth _ hadj u v w h1 h2 h3]
    rcases key u v w h1 h2 h3 with ⟨hp, hs⟩ | ⟨hp, hs⟩
    · rw [hs, sign_pos hp]
      rfl
    · rw [hs, sign_neg hp]
      rfl

end Manifold3.Pattern
