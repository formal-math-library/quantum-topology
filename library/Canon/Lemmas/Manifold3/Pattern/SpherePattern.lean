/-
Patterns on spheres with an isolated ideal vertex are realised.
-/
import Canon.Lemmas.Manifold3.Pattern.BallBase
import Canon.Lemmas.Manifold3.Pattern.SphereCount
import Canon.Lemmas.Manifold3.Pattern.SphereCycles
import Canon.Lemmas.Manifold3.Pattern.SphereOrientation

/-!
# The pattern of a ball

A finite connected surface pattern of Euler characteristic two with an ideal vertex none of whose
sides joins it to another ideal vertex is a right-angled pattern on a triangulated sphere: send
that vertex to infinity and halve every other square away from its four faces.  So it is realised
by a polyhedron with ideal vertices.

## Main results

* `Manifold3.Pattern.nonempty_realisation_of_spherePattern`: the realisation.
-/

noncomputable section

open Finset CirclePattern

namespace Manifold3.Pattern

variable {G F : Type} [Group G] [MulAction G F] {D : SimpleGraph F}
  (hS : IsSurfacePattern G D) {a b c d : F}

/-- Starting an isolated square at the next face. -/
theorem IsIsolated.rotate (h : IsIsolated D a b c d) : IsIsolated D b c d a :=
  ⟨h.1.rotate, h.2.2.1, h.2.2.2.1, h.2.2.2.2, h.2.1⟩

include hS in
/-- A square with a triangle at a side shares that side with no other square. -/
private theorem eq_of_side [DecidableEq F] (h : IsIsolated D a b c d) {s : Finset F}
    (hs : IsSquareSet D s) (has : a ∈ s) (hbs : b ∈ s) : s = {a, b, c, d} := by
  obtain ⟨c', d', hs', rfl⟩ := hs.exists_at h.1.1 has hbs
  have h2 := hS.two_cells a b h.1.1
  have h1 : 1 ≤ {w | D.Adj a w ∧ D.Adj b w}.encard := Set.one_le_encard_iff_nonempty.2 h.2.1
  by_contra hne
  have hne' : (c', d') ≠ (c, d) := fun e => hne (by cases e; rfl)
  have h3 : 2 ≤ {e : F × F | IsSquare D a b e.1 e.2}.encard := by
    rw [← Set.encard_pair hne']
    exact Set.encard_le_encard (Set.insert_subset hs' (Set.singleton_subset_iff.2 h.1))
  have h4 := add_le_add h1 h3
  rw [h2] at h4
  exact absurd h4 (by decide)

include hS in
/-- Another square meets an isolated one in one face at most. -/
private theorem eq_of_two_mem [DecidableEq F] (h : IsIsolated D a b c d) {s : Finset F}
    (hs : IsSquareSet D s) {u v : F} (huv : u ≠ v) (hus : u ∈ s) (hvs : v ∈ s)
    (hu : u ∈ ({a, b, c, d} : Finset F)) (hv : v ∈ ({a, b, c, d} : Finset F)) :
    s = {a, b, c, d} := by
  have rot : ∀ x y z w : F, ({y, z, w, x} : Finset F) = {x, y, z, w} := fun x y z w => by
    ext; simp only [mem_insert, mem_singleton]; tauto
  by_cases hadj : D.Adj u v
  · rcases h.1.adj_cases hu hv hadj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact eq_of_side hS h hs hus hvs
    · exact eq_of_side hS h hs hvs hus
    · exact (eq_of_side hS h.rotate hs hus hvs).trans (rot ..)
    · exact (eq_of_side hS h.rotate hs hvs hus).trans (rot ..)
    · exact (eq_of_side hS h.rotate.rotate hs hus hvs).trans ((rot ..).trans (rot ..))
    · exact (eq_of_side hS h.rotate.rotate hs hvs hus).trans ((rot ..).trans (rot ..))
    · exact (eq_of_side hS h.rotate.rotate.rotate hs hus hvs).trans
        ((rot ..).trans ((rot ..).trans (rot ..)))
    · exact (eq_of_side hS h.rotate.rotate.rotate hs hvs hus).trans
        ((rot ..).trans ((rot ..).trans (rot ..)))
  · exact hS.eq_of_opposite hs h.1.isSquareSet huv hadj hus hvs hu hv

include hS in
/-- Diagonals for all squares: `a c` in the isolated one and away from it in the others. -/
private theorem exists_halving [DecidableEq F] (h0 : IsIsolated D a b c d) :
    ∃ H : Halving D, (∀ s, s.1 = {a, b, c, d} → H.cycle s = (a, b, c, d)) ∧
      ∀ s, s.1 ≠ {a, b, c, d} → (H.cycle s).1 ∉ ({a, b, c, d} : Finset F) ∧
        (H.cycle s).2.2.1 ∉ ({a, b, c, d} : Finset F) := by
  have hcyc : ∀ s : {s // IsSquareSet D s}, ∃ q : F × F × F × F,
      IsSquare D q.1 q.2.1 q.2.2.1 q.2.2.2 ∧ s.1 = {q.1, q.2.1, q.2.2.1, q.2.2.2} ∧
        (s.1 = {a, b, c, d} → q = (a, b, c, d)) ∧ (s.1 ≠ {a, b, c, d} →
          q.1 ∉ ({a, b, c, d} : Finset F) ∧ q.2.2.1 ∉ ({a, b, c, d} : Finset F)) := by
    rintro ⟨s, hs⟩
    by_cases he : s = {a, b, c, d}
    · exact ⟨(a, b, c, d), h0.1, he, fun _ => rfl, fun h => absurd he h⟩
    obtain ⟨x, y, z, w, h, rfl⟩ := id hs
    by_cases hxz : x ∉ ({a, b, c, d} : Finset F) ∧ z ∉ ({a, b, c, d} : Finset F)
    · exact ⟨(x, y, z, w), h, rfl, fun e => absurd e he, fun _ => hxz⟩
    refine ⟨(y, z, w, x), h.rotate, by ext; simp only [mem_insert, mem_singleton]; tauto,
      fun e => absurd e he, fun _ => ?_⟩
    rcases not_and_or.1 hxz with hx | hz
    · exact ⟨fun hy => he (eq_of_two_mem hS h0 hs h.1.ne (by simp) (by simp) (not_not.1 hx) hy),
        fun hw => he (eq_of_two_mem hS h0 hs h.2.2.2.1.ne.symm (by simp) (by simp)
          (not_not.1 hx) hw)⟩
    · exact ⟨fun hy => he (eq_of_two_mem hS h0 hs h.2.1.ne (by simp) (by simp) hy (not_not.1 hz)),
        fun hw => he (eq_of_two_mem hS h0 hs h.2.2.1.ne.symm (by simp) (by simp) hw
          (not_not.1 hz))⟩
  choose q hq hqset hq₀ hqoff using hcyc
  exact ⟨⟨q, hq, hqset⟩, hq₀, hqoff⟩

include hS in
/-- An isolated square leaves two more faces. -/
private theorem six_le_card [Fintype F] (h0 : IsIsolated D a b c d) : 6 ≤ Fintype.card F := by
  classical
  obtain ⟨h, ⟨w₁, hw₁a, hw₁b⟩, ⟨w₂, hw₂b, hw₂c⟩, -⟩ := h0
  have n12 : w₁ ≠ w₂ := fun e => by
    rcases hS.eq_or_eq_of_adj _ _ _ _ h w₁ hw₁a (e ▸ hw₂c) with rfl | rfl
    exacts [hw₁b.ne rfl, h.2.2.2.2.2.2.2 hw₁b]
  have key : ∀ {x y z w v : F}, IsSquare D x y z w → D.Adj x v → D.Adj y v →
      x ≠ v ∧ y ≠ v ∧ z ≠ v ∧ w ≠ v := fun h hx hy =>
    ⟨hx.ne, hy.ne, fun e => h.2.2.2.2.2.2.1 (e ▸ hx), fun e => h.2.2.2.2.2.2.2 (e ▸ hy)⟩
  obtain ⟨k1, k2, k3, k4⟩ := key h hw₁a hw₁b
  obtain ⟨l1, l2, l3, l4⟩ := key h.rotate hw₂b hw₂c
  obtain ⟨q1, q2, q3, q4, q5, q6, -, -⟩ := h
  have hcard : ({w₁, w₂, a, b, c, d} : Finset F).card = 6 := by
    simp [n12, k1.symm, k2.symm, k3.symm, k4.symm, l1.symm, l2.symm, l3.symm, l4.symm, q1.ne,
      q2.ne, q3.ne, q4.ne.symm, q5, q6]
  exact hcard ▸ card_le_univ _

variable [DecidableEq F] [Fintype F]

/-- The third corners at the two sides of an edge are different. -/
private theorem third_mate_ne {T : Finset (Finset F)} {S : Sphere F T}
    (hcorner : ∀ t, univ.image (S.corner t) = t.1) (e : T × Fin 3) :
    S.third e ≠ S.third (S.mate e) := fun h => by
  have hset : ∀ e, e.1.1 = ({S.tail e, S.head e, S.third e} : Finset F) := fun e => by
    refine (hcorner e.1).symm.trans ?_
    ext x
    simp only [mem_image, mem_univ, true_and, mem_insert, mem_singleton]
    have hcases : ∀ l m : Fin 3, l = m ∨ l = m + 1 ∨ l = m + 1 + 1 := by decide
    constructor
    · rintro ⟨l, rfl⟩
      rcases hcases l e.2 with rfl | rfl | rfl
      exacts [Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)]
    · rintro (rfl | rfl | rfl) <;> exact ⟨_, rfl⟩
  refine S.face_mate_ne e (Subtype.ext ?_)
  rw [hset, hset, h, S.tail_mate, S.head_mate, insert_comm]

include hS in
/-- The isolated square is an ideal vertex of the sphere. -/
private theorem exists_idealQuad (h0 : IsIsolated D a b c d) (H : Halving D)
    (hcyc : ∀ s, s.1 = {a, b, c, d} → H.cycle s = (a, b, c, d))
    {S : Sphere F H.triangles} (hsimple : Function.Injective fun e => (S.tail e, S.head e))
    (hcorner : ∀ t, univ.image (S.corner t) = t.1) :
    ∃ Q : S.IdealQuad, s(S.tail Q.diag, S.head Q.diag) = s(a, c) ∧
      (∀ u, ¬Q.IsDisc u ↔ u ∈ ({a, b, c, d} : Finset F)) ∧
      ∀ e, s(S.tail e, S.head e) = s(a, c) → S.third e ∈ ({a, b, c, d} : Finset F) := by
  obtain ⟨-, -, -, -, hac, hbd, nac, nbd⟩ := h0.1
  let s₁ : {s // IsSquareSet D s} := ⟨_, h0.1.isSquareSet⟩
  have hq1 : H.cycle s₁ = (a, b, c, d) := hcyc s₁ rfl
  have hthird : ∀ e, s(S.tail e, S.head e) = s(a, c) → S.third e = b ∨ S.third e = d := by
    intro e he
    have hu := H.corner_mem hcorner e.1 e.2
    have hv := H.corner_mem hcorner e.1 (e.2 + 1)
    have hw : S.third e ∈ e.1.1 := H.corner_mem hcorner e.1 (e.2 + 1 + 1)
    have t1 := Sphere.third_ne_tail (S := S) e
    have t2 := Sphere.third_ne_head (S := S) e
    have hends : a ∈ e.1.1 ∧ c ∈ e.1.1 ∧ S.third e ≠ a ∧ S.third e ≠ c := by
      rcases Sym2.eq_iff.1 he with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [← h1, ← h2]
      exacts [⟨hu, hv, t1, t2⟩, ⟨hv, hu, t2, t1⟩]
    obtain ⟨ha, hc, n1, n2⟩ := hends
    rcases H.mem_triangles.1 e.1.2 with h | ⟨s, h⟩
    · exact absurd (h.1 ha hc hac) nac
    · have hs : s.1 = ({a, b, c, d} : Finset F) := hS.eq_of_opposite s.2 h0.1.isSquareSet hac nac
        (H.subset_of_isHalf h ha) (H.subset_of_isHalf h hc) (by simp) (by simp)
      have := hs ▸ H.subset_of_isHalf h hw
      simp only [mem_insert, mem_singleton] at this
      tauto
  obtain ⟨e₀, he₀t, he₀h⟩ := H.exists_dart hcorner
    (H.mem_triangles.2 (Or.inr ⟨s₁, Or.inl rfl⟩)) (H.diag_mem (Or.inl rfl)).1
    (H.diag_mem (Or.inl rfl)).2 (H.isSquare s₁).2.2.2.2.1
  rw [hq1] at he₀t he₀h
  change S.tail e₀ = a at he₀t
  change S.head e₀ = c at he₀h
  have hh1 := hthird e₀ (by rw [he₀t, he₀h])
  have hh2 := hthird (S.mate e₀) (by rw [S.tail_mate, S.head_mate, he₀t, he₀h, Sym2.eq_swap])
  have hne3 : S.third e₀ ≠ S.third (S.mate e₀) := third_mate_ne hcorner e₀
  have hna : ∀ e, ¬(S.tail e = S.third e₀ ∧ S.head e = S.third (S.mate e₀)) := fun e ⟨ht, hh⟩ => by
    have hp : s(S.tail e, S.head e) = s(b, d) := by
      rw [ht, hh]
      rcases hh1 with h1 | h1 <;> rcases hh2 with h2 | h2 <;> rw [h1, h2]
      · exact absurd (h1.trans h2.symm) hne3
      · exact Sym2.eq_swap
      · exact absurd (h1.trans h2.symm) hne3
    have hn : ¬D.Adj (S.tail e) (S.head e) := fun hadj => by
      rcases Sym2.eq_iff.1 hp with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] at hadj
      exacts [nbd hadj, nbd hadj.symm]
    obtain ⟨s, hs⟩ := H.mem_diags.1 ((H.dart_mem_diags hcorner e).2 hn)
    rw [hp] at hs
    have hbs : b ∈ s.1 ∧ d ∈ s.1 := by
      rw [H.set_eq s]
      rcases Sym2.eq_iff.1 hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> simp
    rw [show s = s₁ from Subtype.ext (hS.eq_of_opposite s.2 h0.1.isSquareSet hbd nbd hbs.1 hbs.2
      (by simp [s₁]) (by simp [s₁])), Halving.diag, hq1] at hs
    rcases Sym2.eq_iff.1 hs with ⟨h1, -⟩ | ⟨h1, -⟩
    exacts [h0.1.1.ne h1, h0.1.2.2.2.1.ne h1.symm]
  let Q : S.IdealQuad := ⟨e₀, hne3, hna, hsimple⟩
  refine ⟨Q, by rw [← he₀t, ← he₀h], fun u => ?_, fun e he => ?_⟩
  · simp only [Sphere.IdealQuad.IsDisc, not_forall, not_not, Fin.exists_fin_succ,
      IsEmpty.exists_iff, or_false, mem_insert, mem_singleton]
    show S.tail e₀ = u ∨ S.third e₀ = u ∨ S.head e₀ = u ∨ S.third (S.mate e₀) = u ↔ _
    rw [he₀t, he₀h]
    rcases hh1 with h1 | h1 <;> rcases hh2 with h2 | h2 <;> rw [h1, h2] at hne3 ⊢ <;>
      first | exact absurd rfl hne3 | grind
  · rcases hthird e he with h | h <;> rw [h] <;> simp

omit [DecidableEq F] [Fintype F] in
include hS in
/-- **A pattern on a sphere is realised** with any sign on its triangles that orients it, if one
ideal vertex shares no side with another. -/
theorem nonempty_realisation_of_spherePattern [Subsingleton G] [Finite F] (hconn : D.Connected)
    (heuler : patternEuler G D = 2) (h0 : IsIsolated D a b c d) {σ : F → F → F → SignType}
    (hσ : IsOrientation D σ) : Nonempty (Realisation G D σ) := by
  classical
  have : Fintype F := Fintype.ofFinite F
  have : Nontrivial F := ⟨a, b, h0.1.1.ne⟩
  obtain ⟨H, hcyc, hoff⟩ := exists_halving hS h0
  obtain ⟨S, hsimple, hcorner⟩ :=
    exists_sphere_of_closedSurface (H.isClosedSurface hS hconn) (H.card_triangles hS heuler)
  obtain ⟨Q, hdiag, hline, hth⟩ := exists_idealQuad hS h0 H hcyc hsimple hcorner
  have hs₁ : s(a, c) ∈ H.diags := H.mem_diags.2 ⟨⟨_, h0.1.isSquareSet⟩, by
    rw [Halving.diag, hcyc ⟨_, h0.1.isSquareSet⟩ rfl]⟩
  obtain ⟨ε, hε, hsign⟩ := H.exists_sign hS hcorner hσ
  refine nonempty_realisation_ball Q (Z := H.diags)
    (Q.isRightAngledPattern (H.triangle_cycle hS hcorner) (H.square_cycle hS hcorner) ?_)
    (six_le_card hS h0) (hdiag ▸ hs₁) (H.next_notMem_diags hcorner) (H.adj_iff hS hcorner) hε hsign
  intro e hsome hnot hZ
  obtain ⟨s, hs⟩ := H.mem_diags.1 hZ
  by_cases hss : s.1 = {a, b, c, d}
  · rw [Halving.diag, hcyc s hss] at hs
    have hends : S.tail e ∈ ({a, b, c, d} : Finset F) ∧ S.head e ∈ ({a, b, c, d} : Finset F) := by
      rcases Sym2.eq_iff.1 hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [← h1, ← h2] <;> simp
    rcases hsome with h | h | h
    exacts [(hline _).2 (hth e hs.symm) h, (hline _).2 hends.1 h, (hline _).2 hends.2 h]
  · obtain ⟨g1, g2⟩ := hoff s hss
    refine hnot ⟨?_, ?_⟩ <;> refine not_not.1 fun h => ?_
    · rcases Sym2.eq_iff.1 hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
      exacts [g1 (h1 ▸ (hline _).1 h), g2 (h2 ▸ (hline _).1 h)]
    · rcases Sym2.eq_iff.1 hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
      exacts [g2 (h2 ▸ (hline _).1 h), g1 (h1 ▸ (hline _).1 h)]

end Manifold3.Pattern
