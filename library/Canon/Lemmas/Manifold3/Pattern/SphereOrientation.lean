/-
Orientations of finite surface patterns on combinatorial spheres.
-/
import Canon.Lemmas.Manifold3.Pattern.SphereCycles

/-!
# Oriented patterns on spheres

On the combinatorial sphere of a halved pattern a sign that orients the pattern is one constant on
the triangles read in the order of the sphere and its opposite in the other order: the cell on the
other side of an edge, or the other half of a square, is oriented alike, and the sphere is
connected.

## Main results

* `Manifold3.Pattern.Halving.exists_sign`: the constant.
-/

noncomputable section

open Finset CirclePattern

namespace Manifold3.Pattern.Halving

variable {G F : Type} [Group G] [MulAction G F] {D : SimpleGraph F} [DecidableEq F] [Fintype F]
  (H : Halving D)

/-- The faces `u v b` are at the corner of a cell and `t` is the triangle with the side `u v` of
that cell. -/
private def CellAt (u v : F) (t : Finset F) (b : F) : Prop :=
  IsCorner D u v b ∧ (t = {u, v, b} ∨ ∃ x, IsSquare D u v x b ∧ t = {u, v, x})

/-- A triangle with two sides off the diagonals and the third on one is a half of a square. -/
private theorem exists_square {t : Finset F} (ht : t ∈ H.triangles) {p q r : F} (hp : p ∈ t)
    (hq : q ∈ t) (hr : r ∈ t) (hpr : p ≠ r) (hn : ¬D.Adj p r) (hpq : p ≠ q) (hqr : q ≠ r) :
    ∃ x, IsSquare D p q r x := by
  rcases H.mem_triangles.1 ht with h | ⟨s, h⟩
  · exact absurd (h.1 hp hr hpr) hn
  have hd := H.eq_diag h hp hr hpr hn
  have hs := H.isSquare s
  rw [Halving.diag] at hd
  rcases h with rfl | rfl <;> simp only [left, right, mem_insert, mem_singleton] at hq <;>
    rcases Sym2.eq_iff.1 hd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases hq with rfl | rfl | rfl <;>
    first
    | exact absurd rfl hpq
    | exact absurd rfl hqr
    | exact ⟨_, hs⟩
    | exact ⟨_, hs.reflect⟩
    | exact ⟨_, hs.rotate.rotate⟩
    | exact ⟨_, hs.reflect.rotate.rotate⟩

variable (hS : IsSurfacePattern G D)
include hS

/-- A corner at a side determines the triangle with that side. -/
private theorem cellAt_unique {u v b : F} {t t' : Finset F} (ht : t ∈ H.triangles)
    (ht' : t' ∈ H.triangles) (h : CellAt (D := D) u v t b) (h' : CellAt (D := D) u v t' b) :
    t = t' := by
  have huv := h.1.1
  -- two halves with the side `u v` of the square in which `v` and `b` are opposite agree
  have key : ∀ {x}, IsSquare D u v x b → ∀ {t}, t ∈ H.triangles →
      (t = {u, v, b} ∨ t = {u, v, x}) → ∃ s : {s // IsSquareSet D s},
        s.1 = {u, v, x, b} ∧ (t = H.left s ∨ t = H.right s) := by
    intro x hx t ht hcase
    rcases H.mem_triangles.1 ht with hc | ⟨s, hs⟩
    · rcases hcase with rfl | rfl
      · exact absurd (hc.1 (by simp) (by simp) hx.2.2.2.2.2.1) hx.2.2.2.2.2.2.2
      · exact absurd (hc.1 (by simp) (by simp) hx.2.2.2.2.1) hx.2.2.2.2.2.2.1
    refine ⟨s, ?_, hs⟩
    rcases hcase with rfl | rfl
    · exact hS.eq_of_opposite s.2 hx.isSquareSet hx.2.2.2.2.2.1 hx.2.2.2.2.2.2.2
        (H.subset_of_isHalf hs (by simp)) (H.subset_of_isHalf hs (by simp)) (by simp) (by simp)
    · exact hS.eq_of_opposite s.2 hx.isSquareSet hx.2.2.2.2.1 hx.2.2.2.2.2.2.1
        (H.subset_of_isHalf hs (by simp)) (H.subset_of_isHalf hs (by simp)) (by simp) (by simp)
  rcases h.2 with e | ⟨x, hx, e⟩
  · rcases h'.2 with e' | ⟨x', hx', e'⟩
    · exact e.trans e'.symm
    obtain ⟨s, hs, hh⟩ := key hx' ht (.inl e)
    obtain ⟨s', hs', hh'⟩ := key hx' ht' (.inr e')
    obtain rfl : s = s' := Subtype.ext (hs.trans hs'.symm)
    obtain ⟨t₀, -, -, -, huni⟩ := H.exists_half huv
      (show u ∈ s.1 by rw [hs]; simp) (show v ∈ s.1 by rw [hs]; simp)
    rw [huni t hh (by rw [e]; simp) (by rw [e]; simp),
      huni t' hh' (by rw [e']; simp) (by rw [e']; simp)]
  · obtain ⟨s, hs, hh⟩ := key hx ht (.inr e)
    rcases h'.2 with e' | ⟨x', hx', e'⟩
    · obtain ⟨s', hs', hh'⟩ := key hx ht' (.inl e')
      obtain rfl : s = s' := Subtype.ext (hs.trans hs'.symm)
      obtain ⟨t₀, -, -, -, huni⟩ := H.exists_half huv
        (show u ∈ s.1 by rw [hs]; simp) (show v ∈ s.1 by rw [hs]; simp)
      rw [huni t hh (by rw [e]; simp) (by rw [e]; simp),
        huni t' hh' (by rw [e']; simp) (by rw [e']; simp)]
    · rcases hS.eq_or_eq_of_adj v x b u hx.rotate x' hx'.2.1 hx'.2.2.1.symm with hxx | hxx
      · rw [e, e', hxx]
      · exact absurd hxx.symm hx'.2.2.2.2.1

variable {S : Sphere F H.triangles} (hS' : ∀ t, univ.image (S.corner t) = t.1)
include hS'

/-- **An orientation is one sign on the triangles of the sphere.** -/
theorem exists_sign {σ : F → F → F → SignType} (hσ : IsOrientation D σ) :
    ∃ ε : SignType, ε ≠ 0 ∧ ∀ d : H.triangles × Fin 3, s(S.tail d, S.head d) ∉ H.diags →
      s(S.head d, S.third d) ∉ H.diags → s(S.third d, S.tail d) ∉ H.diags →
      σ (S.tail d) (S.head d) (S.third d) = ε ∧ σ (S.head d) (S.tail d) (S.third d) = -ε := by
  obtain ⟨τ, hrev, hedge, htri, hsq⟩ := hσ
  let Good : H.triangles × Fin 3 → Prop := fun d =>
    D.Adj (S.tail d) (S.head d) ∧ D.Adj (S.tail d) (S.third d)
  have hset : ∀ d : H.triangles × Fin 3,
      d.1.1 = ({S.tail d, S.head d, S.third d} : Finset F) := fun d => by
    refine (hS' d.1).symm.trans ?_
    have hcases : ∀ l m : Fin 3, l = m ∨ l = m + 1 ∨ l = m + 1 + 1 := by decide
    ext x
    simp only [mem_image, mem_univ, true_and, mem_insert, mem_singleton]
    constructor
    · rintro ⟨l, rfl⟩
      rcases hcases l d.2 with rfl | rfl | rfl
      exacts [Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)]
    · rintro (rfl | rfl | rfl) <;> exact ⟨_, rfl⟩
  have hthree : ∀ j : Fin 3, j + 1 + 1 + 1 = j := by decide
  have hnth : ∀ d, S.third (Sphere.next d) = S.tail d := fun d =>
    congrArg (S.corner d.1) (hthree d.2)
  have hne : ∀ d, S.tail d ≠ S.head d ∧ S.head d ≠ S.third d ∧ S.tail d ≠ S.third d := fun d =>
    ⟨Sphere.tail_ne_head d, (Sphere.third_ne_head (S := S) d).symm,
      (Sphere.third_ne_tail (S := S) d).symm⟩
  -- a diagonal has the other two sides off the diagonals
  have hrest : ∀ d, ¬D.Adj (S.tail d) (S.head d) → D.Adj (S.head d) (S.third d) ∧
      D.Adj (S.third d) (S.tail d) := fun d hd => by
    have h1 := H.next_notMem_diags hS' d ((H.dart_mem_diags hS' d).2 hd)
    refine ⟨not_not.1 fun h => h1 ((H.dart_mem_diags hS' (Sphere.next d)).2 h),
      not_not.1 fun h => ?_⟩
    have h2 : s(S.tail (Sphere.next (Sphere.next d)), S.head (Sphere.next (Sphere.next d))) ∈
        H.diags := (H.dart_mem_diags hS' _).2 (by
      show ¬D.Adj (S.third d) (S.third (Sphere.next d))
      rw [hnth]; exact h)
    have h3 := H.next_notMem_diags hS' _ h2
    rw [show Sphere.next (Sphere.next (Sphere.next d)) = d from Prod.ext rfl (hthree d.2)] at h3
    exact h3 ((H.dart_mem_diags hS' d).2 hd)
  have hgood : ∀ t : H.triangles, ∃ d, d.1 = t ∧ Good d := fun t => by
    by_cases h0 : D.Adj (S.tail (t, 0)) (S.head (t, 0))
    · by_cases h2 : D.Adj (S.tail (t, 0)) (S.third (t, 0))
      · exact ⟨(t, 0), rfl, h0, h2⟩
      · have h := hrest (Sphere.next (Sphere.next (t, 0))) (fun h => h2 (by
          have h' : D.Adj (S.third (t, 0)) (S.third (Sphere.next (t, 0))) := h
          rw [hnth] at h'
          exact h'.symm))
        refine ⟨Sphere.next (t, 0), rfl, ?_, ?_⟩
        · show D.Adj (S.head (t, 0)) (S.third (t, 0))
          have h' : D.Adj (S.third (Sphere.next (Sphere.next (t, 0))))
            (S.tail (Sphere.next (Sphere.next (t, 0)))) := h.2
          rw [hnth] at h'
          exact h'
        · show D.Adj (S.head (t, 0)) (S.third (Sphere.next (t, 0)))
          rw [hnth]; exact h0.symm
    · have h := hrest _ h0
      refine ⟨Sphere.next (Sphere.next (t, 0)), rfl, ?_, ?_⟩
      · show D.Adj (S.third (t, 0)) (S.third (Sphere.next (t, 0)))
        rw [hnth]; exact h.2
      · rw [hnth]; exact h.1.symm
  choose dart hdart hdartGood using hgood
  let y : H.triangles → SignType := fun t =>
    τ (S.tail (dart t)) (S.head (dart t)) (S.third (dart t))
  -- every good dart reads the sign of its triangle
  have hy : ∀ d, Good d → y d.1 = τ (S.tail d) (S.head d) (S.third d) := by
    have step : ∀ d, Good d → Good (Sphere.next d) →
        τ (S.tail (Sphere.next d)) (S.head (Sphere.next d)) (S.third (Sphere.next d)) =
          τ (S.tail d) (S.head d) (S.third d) := fun d hd hd' => by
      rw [hnth]
      exact (htri _ _ _ hd.1 hd'.1 hd.2.symm).2
    intro d hd
    have e1 := hdart d.1
    have g1 := hdartGood d.1
    show τ (S.tail (dart d.1)) (S.head (dart d.1)) (S.third (dart d.1)) = _
    generalize dart d.1 = e at e1 g1
    have hcases : e = d ∨ e = Sphere.next d ∨ d = Sphere.next e := by
      have : ∀ i j : Fin 3, i = j ∨ i = j + 1 ∨ j = i + 1 := by decide
      rcases this e.2 d.2 with h | h | h
      exacts [.inl (Prod.ext e1 h), .inr (.inl (Prod.ext e1 h)), .inr (.inr (Prod.ext e1.symm h))]
    rcases hcases with rfl | rfl | rfl
    · rfl
    · exact step d hd g1
    · exact (step e g1 hd).symm
  -- the sign read at the corner of a cell at the tail of a side
  have hval : ∀ d, D.Adj (S.tail d) (S.head d) → ∃ b,
      CellAt (D := D) (S.tail d) (S.head d) d.1.1 b ∧
        y d.1 = τ (S.tail d) (S.head d) b := fun d had => by
    by_cases h : D.Adj (S.tail d) (S.third d)
    · refine ⟨S.third d, ⟨⟨had, h, ?_⟩, .inl (hset d)⟩, hy d ⟨had, h⟩⟩
      by_cases hv : D.Adj (S.head d) (S.third d)
      · exact .inl hv
      · exact .inr (H.exists_square d.1.2 (by rw [hset d]; simp) (by rw [hset d]; simp)
          (by rw [hset d]; simp) (hne d).2.1 hv had.symm.ne (hne d).2.2)
    · obtain ⟨x, hx⟩ := H.exists_square d.1.2 (p := S.tail d) (q := S.head d) (r := S.third d)
        (by rw [hset d]; simp) (by rw [hset d]; simp) (by rw [hset d]; simp) (hne d).2.2 h
        had.ne (hne d).2.1
      refine ⟨x, ⟨⟨had, hx.2.2.2.1.symm, .inr ⟨_, hx.reflect.rotate.rotate.rotate⟩⟩,
        .inr ⟨_, hx, hset d⟩⟩, ?_⟩
      have hg : Good (Sphere.next d) := ⟨hx.2.1, by rw [hnth]; exact had.symm⟩
      refine (hy _ hg).trans ?_
      rw [hnth]
      exact hsq _ _ _ _ hx
  have hmate : ∀ d, y (S.mate d).1 = y d.1 := fun d => by
    have hface : (S.mate d).1.1 ≠ d.1.1 := fun e => S.face_mate_ne d (Subtype.ext e)
    by_cases had : D.Adj (S.tail d) (S.head d)
    · obtain ⟨b, hb, hyb⟩ := hval d had
      obtain ⟨c, hc, hyc⟩ := hval (S.mate d) (by rw [S.tail_mate, S.head_mate]; exact had.symm)
      rw [S.tail_mate, S.head_mate] at hc hyc
      -- carry the corner of the other cell to the tail
      obtain ⟨b', hb', hyb'⟩ : ∃ b', CellAt (D := D) (S.tail d) (S.head d) (S.mate d).1.1 b' ∧
          τ (S.head d) (S.tail d) c = τ (S.tail d) b' (S.head d) := by
        obtain ⟨⟨h1, h2, h3⟩, e | ⟨x, hx, e⟩⟩ := hc
        · rcases h3 with h3 | ⟨x, hx⟩
          · exact ⟨c, ⟨⟨h1.symm, h3, .inl h2⟩, .inl (e.trans (insert_comm ..))⟩,
              ((htri _ _ _ h1 h3 h2.symm).2).symm⟩
          · refine ⟨x, ⟨⟨had, hx.2.2.2.1.symm, .inr ⟨_, hx.reflect.rotate.rotate.rotate⟩⟩,
              .inr ⟨_, hx, e.trans (insert_comm ..)⟩⟩, ?_⟩
            have hcor : IsCorner D (S.head d) c (S.tail d) := ⟨h2, h1, .inr ⟨_,
              hx.reflect.rotate.rotate⟩⟩
            have hcor' : IsCorner D (S.tail d) (S.head d) x := ⟨had, hx.2.2.2.1.symm,
              .inr ⟨_, hx.reflect.rotate.rotate.rotate⟩⟩
            rw [(hrev _ _ _ hcor).2, (hrev _ _ _ hcor').2, hsq _ _ _ _ hx]
        · exact ⟨x, ⟨⟨had, hx.2.1, .inr ⟨_, hx⟩⟩, .inl (e.trans (insert_comm ..))⟩,
            (hsq _ _ _ _ hx).symm⟩
      have hne' : b ≠ b' := fun e => hface (H.cellAt_unique hS (S.mate d).1.2 d.1.2 (e ▸ hb') hb)
      rw [hyc, hyb', (hrev _ _ _ hb'.1).2, hedge _ _ _ _ hb.1 hb'.1 hne', hyb, neg_neg]
    · obtain ⟨h1, h2⟩ := hrest d had
      obtain ⟨h1', h2'⟩ := hrest (S.mate d) (by
        rw [S.tail_mate, S.head_mate]; exact fun h => had h.symm)
      rw [S.tail_mate] at h2'
      rw [S.head_mate] at h1'
      have key : ∀ d : H.triangles × Fin 3, D.Adj (S.head d) (S.third d) →
          D.Adj (S.third d) (S.tail d) →
          y d.1 = τ (S.third d) (S.tail d) (S.head d) := fun d h1 h2 => by
        have e1 : S.head (Sphere.next (Sphere.next d)) = S.tail d := hnth d
        have e2 : S.third (Sphere.next (Sphere.next d)) = S.head d := hnth (Sphere.next d)
        have hg : Good (Sphere.next (Sphere.next d)) :=
          ⟨by rw [e1]; exact h2, by rw [e2]; exact h1.symm⟩
        refine (hy _ hg).trans ?_
        rw [e1, e2]
        rfl
      have hyd := key d h1 h2
      have hym := key (S.mate d) (by rw [S.head_mate]; exact h1') (by rw [S.tail_mate]; exact h2')
      rw [S.tail_mate, S.head_mate] at hym
      obtain ⟨x, hx⟩ := H.exists_square d.1.2 (p := S.tail d) (q := S.third d) (r := S.head d)
        (by rw [hset d]; simp) (by rw [hset d]; simp) (by rw [hset d]; simp) (hne d).1 had
        (hne d).2.2 (hne d).2.1.symm
      obtain rfl : S.third (S.mate d) = x := by
        rcases hS.eq_or_eq_of_adj _ _ _ _ hx (S.third (S.mate d)) h1' h2'.symm with e | e
        · refine absurd ?_ hface
          rw [hset, hset, e, S.tail_mate, S.head_mate, insert_comm]
        · exact e
      rw [hym, hyd]
      have hcor : IsCorner D (S.third d) (S.head d) (S.tail d) :=
        ⟨h1.symm, h2, .inr ⟨_, hx.reflect.rotate.rotate⟩⟩
      have hcor' : IsCorner D (S.third (S.mate d)) (S.tail d) (S.head d) :=
        ⟨hx.2.2.2.1, hx.2.2.1.symm, .inr ⟨_, hx.reflect⟩⟩
      rw [(hrev _ _ _ hcor).2, (hrev _ _ _ hcor').2, hsq _ _ _ _ hx.rotate.rotate,
        hsq _ _ _ _ hx.rotate]
  rcases isEmpty_or_nonempty H.triangles with he | ⟨⟨t₀⟩⟩
  · exact ⟨1, one_ne_zero, fun d => isEmptyElim d.1⟩
  refine ⟨y t₀, ?_, fun d z1 z2 z3 => ?_⟩
  · obtain ⟨h1, h2⟩ := hdartGood t₀
    have hc : IsCorner D (S.tail (dart t₀)) (S.head (dart t₀)) (S.third (dart t₀)) := by
      refine ⟨h1, h2, ?_⟩
      by_cases hv : D.Adj (S.head (dart t₀)) (S.third (dart t₀))
      · exact .inl hv
      · exact .inr (H.exists_square (dart t₀).1.2 (by rw [hset]; simp) (by rw [hset]; simp)
          (by rw [hset]; simp) (hne _).2.1 hv h1.symm.ne (hne _).2.2)
    exact (hrev _ _ _ hc).1
  · have a1 : D.Adj (S.tail d) (S.head d) :=
      not_not.1 fun h => z1 ((H.dart_mem_diags hS' d).2 h)
    have a2 : D.Adj (S.head d) (S.third d) :=
      not_not.1 fun h => z2 ((H.dart_mem_diags hS' (Sphere.next d)).2 h)
    have a3 : D.Adj (S.third d) (S.tail d) := not_not.1 fun h => z3 (by
      have := (H.dart_mem_diags hS' (Sphere.next (Sphere.next d))).2 (by
        show ¬D.Adj (S.third d) (S.third (Sphere.next d))
        rw [hnth]; exact h)
      change s(S.third d, S.third (Sphere.next d)) ∈ H.diags at this
      rwa [hnth] at this)
    have hconst : y t₀ = y d.1 := S.eq_of_forall_mate y hmate _ _
    have hu := htri _ _ _ a1 a2 a3
    refine ⟨?_, ?_⟩
    · rw [hconst, hy d ⟨a1, a3.symm⟩, hu.1]
    · rw [← (htri _ _ _ a1.symm a3.symm a2.symm).1, hconst, hy d ⟨a1, a3.symm⟩,
        (hrev _ (S.third d) _ ⟨a2, a1.symm, .inl a3⟩).2, hu.2]

end Manifold3.Pattern.Halving

end
