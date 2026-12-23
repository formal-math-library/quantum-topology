import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.RimLoop
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.SideEnds

/-!
# Arcs across a triangle next to its corners

Between two integers the periodic rim runs along a side. Of the arcs across the triangle that
join the sides before and after a corner, or on either side of a side that no arc meets, the
nearest has no end of an arc between its own ends. Where two sides lie on one edge, the points
nearest a common end of the edge agree, and so do the parts of the sides between them and it.

## Main results

* `Canon.IsFaceArc.exists_hug`: the arc nearest a corner.
* `Canon.IdealTriangulation.face_rim_eq_of_free`: the points nearest an end from both sides agree.
* `Canon.IdealTriangulation.image_face_rim_eq`: so do the parts of the sides up to the end.
-/

noncomputable section

open Set Function Topology Fin.CommRing

namespace Canon

/-- From the integer `z` on the rim runs along the side `z`. -/
lemma rimPeriodic_intCast_add (z : ℤ) {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) :
    rimPeriodic (z + θ) = sidePath (z : Fin 3) θ := by
  obtain ⟨k, m, rfl⟩ : ∃ (k : Fin 3) (m : ℤ), z = (k : ℕ) + 3 * m :=
    ⟨⟨(z % 3).toNat, by omega⟩, z / 3, by simp only; omega⟩
  have h3 : ((3 : ℤ) : Fin 3) = 0 := by decide
  rw [show ((((k : ℕ) : ℤ) + 3 * m : ℤ) : ℝ) + θ = (k : ℕ) + θ + 3 * m by push_cast; ring,
    rimPeriodic_add_period, Int.cast_add, Int.cast_mul, h3, zero_mul, add_zero, Int.cast_natCast,
    Fin.cast_val_eq_self]
  obtain ⟨h₀, h₁⟩ := hθ
  rcases h₀.eq_or_lt with rfl | h₀
  · fin_cases k <;> rw [rimPeriodic_eq_rimPath ⟨by positivity, by norm_num⟩] <;>
      norm_num [rimPath, sidePath, Fin.add_def]
    rfl
  · have hk : ((k : ℕ) : ℝ) ≤ 2 := by exact_mod_cast Nat.lt_succ_iff.1 k.isLt
    rw [rimPeriodic_eq_rimPath ⟨by positivity, by linarith⟩]
    unfold rimPath
    fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Nat.cast_zero,
      Nat.cast_one, Nat.cast_ofNat] at * <;>
      split_ifs <;> first | (exfalso; linarith) | simp

/-- At the integers the rim is at the vertices. -/
lemma rimPeriodic_intCast (z : ℤ) : rimPeriodic z = stdTriangleVertex (z : Fin 3) := by
  have := rimPeriodic_intCast_add z (θ := 0) (by simp)
  simpa [sidePath] using this

/-- Strictly between two integers the rim is on the side of the smaller. -/
lemma rimPeriodic_mem_side_intCast {z : ℤ} {t : ℝ} (h₀ : (z : ℝ) < t) (h₁ : t < z + 1) :
    rimPeriodic t ∈ stdTriangleSide (z : Fin 3) := by
  rw [← sidePath_image]
  refine ⟨t - z, ⟨by linarith, by linarith⟩, ?_⟩
  rw [← rimPeriodic_intCast_add z ⟨by linarith, by linarith⟩, add_sub_cancel]

/-- Each point of a side is passed between the corresponding integers. -/
lemma exists_rimPeriodic_eq_intCast (z : ℤ) {y : EuclideanPlane}
    (hy : y ∈ stdTriangleSide (z : Fin 3)) :
    ∃ t ∈ Ioo (z : ℝ) (z + 1), rimPeriodic t = y := by
  obtain ⟨θ, hθ, rfl⟩ := (sidePath_image _).superset hy
  exact ⟨z + θ, ⟨by linarith [hθ.1], by linarith [hθ.2]⟩,
    rimPeriodic_intCast_add z (Ioo_subset_Icc_self hθ)⟩

/-- A point lies on one open side at most. -/
lemma eq_of_mem_stdTriangleSide {k l : Fin 3} {y : EuclideanPlane} (hk : y ∈ stdTriangleSide k)
    (hl : y ∈ stdTriangleSide l) : k = l :=
  by_contra fun h => (disjoint_stdTriangleSide h).notMem_of_mem_left hk hl

namespace IsFaceArc

variable {ι : Type*} [Finite ι] {u : ι → ℝ → EuclideanPlane}

/-- The ends of a family of arcs across the triangle. -/
private def endSet (u : ι → ℝ → EuclideanPlane) : Set EuclideanPlane :=
  range fun p : ι × Bool => u p.1 (if p.2 then 1 else 0)

omit [Finite ι] in
private lemma endSet_spec {y : EuclideanPlane} :
    y ∈ endSet u ↔ ∃ i, u i 0 = y ∨ u i 1 = y := by
  simp [endSet, Prod.exists]

omit [Finite ι] in
/-- The arc through an end at `x` has its other end within the next period, on another side. -/
private lemma exists_other_end (hu : ∀ i, IsFaceArc (u i)) {z : ℤ} {x : ℝ}
    (hx : x ∈ Ioo (z : ℝ) (z + 1)) (he : rimPeriodic x ∈ endSet u) :
    ∃ i e, x < e ∧ e < x + 3 ∧ (z : ℝ) + 1 < e ∧ e < z + 3 ∧ rimPeriodic e ∈ endSet u ∧
      ∃ v, IsFaceArc v ∧ v '' Icc 0 1 = u i '' Icc 0 1 ∧ v 0 = rimPeriodic x ∧
        v 1 = rimPeriodic e := by
  obtain ⟨i, hi⟩ := endSet_spec.1 he
  obtain ⟨v, hv, hvi, h0, h1⟩ : ∃ v, IsFaceArc v ∧ v '' Icc 0 1 = u i '' Icc 0 1 ∧
      v 0 = rimPeriodic x ∧ v 1 ∈ endSet u := by
    rcases hi with h | h
    · exact ⟨u i, hu i, rfl, h, endSet_spec.2 ⟨i, .inr rfl⟩⟩
    · refine ⟨fun t => u i (1 - t), (hu i).reverse, ?_, by simpa using h,
        endSet_spec.2 ⟨i, .inl (by simp)⟩⟩
      rw [← image_image (u i) (fun t : ℝ => 1 - t)]
      simp
  obtain ⟨k, l, hkl, hk, hl⟩ := hv.exists_sides
  obtain rfl : k = (z : Fin 3) :=
    eq_of_mem_stdTriangleSide hk (h0 ▸ rimPeriodic_mem_side_intCast hx.1 hx.2)
  obtain ⟨e, he, hev⟩ := exists_rimPeriodic_eq z (stdTriangleSide_subset_boundary l hl)
  have hne : ¬e < z + 1 := fun h => by
    rcases he.1.eq_or_lt with h' | h'
    · subst h'
      rw [rimPeriodic_intCast] at hev
      exact stdTriangleVertex_notMem_side l _ (hev ▸ hl)
    · exact hkl (eq_of_mem_stdTriangleSide (rimPeriodic_mem_side_intCast h' h) (hev ▸ hl))
  have hne' : e ≠ z + 1 := fun h => by
    rw [h, show (z : ℝ) + 1 = ((z + 1 : ℤ) : ℝ) by push_cast; rfl, rimPeriodic_intCast] at hev
    exact stdTriangleVertex_notMem_side l _ (hev ▸ hl)
  have hlt := lt_of_le_of_ne (not_lt.1 hne) hne'.symm
  exact ⟨i, e, by linarith [hx.2], by linarith [hx.1, he.2], hlt, he.2, hev ▸ h1,
    v, hv, hvi, h0, hev.symm⟩

/-- **The arc nearest a corner, or nearest a side free of ends.** The nearest end `b` after `B`
is joined to an end `a` in `(A - 1, A)` with no end between them, if some arc joins the sides of
these two, and `B` is `A`, or `A + 1` and no end lies between. -/
theorem exists_hug (hu : ∀ i, IsFaceArc (u i))
    (hd : Pairwise (Disjoint on fun i => u i '' Icc 0 1)) {A B : ℤ}
    (hAB : B = A ∨ B = A + 1 ∧ ∀ x ∈ Ioo (A : ℝ) B, ∀ i,
      u i 0 ≠ rimPeriodic x ∧ u i 1 ≠ rimPeriodic x)
    {b : ℝ} (hb : b ∈ Ioo (B : ℝ) (B + 1))
    (hbe : ∃ i, u i 0 = rimPeriodic b ∨ u i 1 = rimPeriodic b)
    (hbn : ∀ x ∈ Ioo (B : ℝ) b, ∀ i, u i 0 ≠ rimPeriodic x ∧ u i 1 ≠ rimPeriodic x) {i₀ : ι}
    (h₀ : (u i₀ 0 ∈ stdTriangleSide ((A - 1 : ℤ) : Fin 3) ∧ u i₀ 1 ∈ stdTriangleSide (B : Fin 3)) ∨
      (u i₀ 0 ∈ stdTriangleSide (B : Fin 3) ∧ u i₀ 1 ∈ stdTriangleSide ((A - 1 : ℤ) : Fin 3))) :
    ∃ a ∈ Ioo (A - 1 : ℝ) A, ∃ i,
      ((u i 0 = rimPeriodic a ∧ u i 1 = rimPeriodic b) ∨
        (u i 0 = rimPeriodic b ∧ u i 1 = rimPeriodic a)) ∧
      ∀ x ∈ Ioo a b, ∀ j, u j 0 ≠ rimPeriodic x ∧ u j 1 ≠ rimPeriodic x := by
  -- the last end before `A`
  set X := {x ∈ Ioo (A - 1 : ℝ) A | rimPeriodic x ∈ endSet u}
  have hXf : X.Finite := by
    refine Finite.of_finite_image ((finite_range _).subset (image_subset_iff.2 fun x hx => hx.2))
      fun s hs t ht e => eq_of_rimPeriodic_eq ?_ e
    rw [abs_lt]
    constructor <;> linarith [hs.1.1, hs.1.2, ht.1.1, ht.1.2]
  obtain ⟨a₀, ha₀, b₀, hb₀, hi₀⟩ : ∃ a₀ ∈ Ioo (A - 1 : ℝ) A, ∃ b₀ ∈ Ioo (B : ℝ) (B + 1),
      ∃ v, IsFaceArc v ∧ v '' Icc 0 1 = u i₀ '' Icc 0 1 ∧ v 0 = rimPeriodic a₀ ∧
        v 1 = rimPeriodic b₀ := by
    have key : ∀ v, IsFaceArc v → v '' Icc 0 1 = u i₀ '' Icc 0 1 →
        v 0 ∈ stdTriangleSide ((A - 1 : ℤ) : Fin 3) → v 1 ∈ stdTriangleSide (B : Fin 3) →
        ∃ a₀ ∈ Ioo (A - 1 : ℝ) A, ∃ b₀ ∈ Ioo (B : ℝ) (B + 1), ∃ v, IsFaceArc v ∧
          v '' Icc 0 1 = u i₀ '' Icc 0 1 ∧ v 0 = rimPeriodic a₀ ∧ v 1 = rimPeriodic b₀ := by
      intro v hv hvi h h'
      obtain ⟨s, hs, e⟩ := exists_rimPeriodic_eq_intCast _ h
      obtain ⟨t, ht, e'⟩ := exists_rimPeriodic_eq_intCast _ h'
      push_cast at hs
      exact ⟨s, ⟨hs.1, by linarith [hs.2]⟩, t, ht, v, hv, hvi, e.symm, e'.symm⟩
    rcases h₀ with ⟨h, h'⟩ | ⟨h, h'⟩
    · exact key _ (hu i₀) rfl h h'
    · refine key _ (hu i₀).reverse ?_ (by simpa using h') (by simpa using h)
      rw [← image_image (u i₀) (fun t : ℝ => 1 - t)]
      simp
  obtain ⟨v₀, hv₀, hvi₀, hv₀0, hv₀1⟩ := hi₀
  have hend₀ : ∀ s ∈ ({0, 1} : Set ℝ), v₀ s ∈ endSet u := fun s hs => by
    obtain ⟨r, hr, e⟩ := hvi₀.subset (mem_image_of_mem v₀ (show s ∈ Icc (0 : ℝ) 1 by
      rcases hs with rfl | rfl <;> simp))
    have : ∃ x, v₀ s = rimPeriodic x := by
      rcases hs with rfl | rfl
      exacts [⟨_, hv₀0⟩, ⟨_, hv₀1⟩]
    obtain ⟨x, hx⟩ := this
    rcases (hu i₀).eq_end_of_rimPeriodic hr (e.trans hx) with rfl | rfl
    exacts [endSet_spec.2 ⟨i₀, .inl e⟩, endSet_spec.2 ⟨i₀, .inr e⟩]
  have ha₀X : a₀ ∈ X := ⟨ha₀, hv₀0 ▸ hend₀ 0 (by simp)⟩
  obtain ⟨a, ⟨ha, hae⟩, hmax⟩ := Set.exists_max_image X id hXf ⟨a₀, ha₀X⟩
  have hAB' : (A : ℝ) ≤ B ∧ (B : ℝ) ≤ A + 1 := by
    rcases hAB with rfl | ⟨rfl, -⟩ <;> push_cast <;> constructor <;> linarith
  -- no end between
  have hfree : ∀ x ∈ Ioo a b, rimPeriodic x ∉ endSet u := by
    intro x hx hxe
    obtain ⟨i, hi⟩ := endSet_spec.1 hxe
    have hside : ∀ z : ℤ, x ≠ z := fun z hz => by
      obtain ⟨k, l, -, h0, h1⟩ := (hu i).exists_sides
      rw [hz, rimPeriodic_intCast] at hi
      rcases hi with hi | hi
      exacts [stdTriangleVertex_notMem_side k _ (hi ▸ h0),
        stdTriangleVertex_notMem_side l _ (hi ▸ h1)]
    rcases lt_or_gt_of_ne (hside A) with h | h
    · exact absurd (hmax x ⟨⟨by linarith [ha.1, hx.1], h⟩, hxe⟩) (not_le.2 hx.1)
    rcases lt_or_gt_of_ne (hside B) with h' | h'
    · rcases hAB with rfl | ⟨rfl, hf⟩
      · linarith
      · rcases hi with hi | hi
        exacts [(hf x ⟨h, h'⟩ i).1 hi, (hf x ⟨h, h'⟩ i).2 hi]
    · rcases hi with hi | hi
      exacts [(hbn x ⟨h', hx.2⟩ i).1 hi, (hbn x ⟨h', hx.2⟩ i).2 hi]
  have hbe' : rimPeriodic b ∈ endSet u := endSet_spec.2 hbe
  have hbb₀ : b ≤ b₀ := not_lt.1 fun h =>
    hfree b₀ ⟨by linarith [ha.2, hb₀.1], h⟩ (hv₀1 ▸ hend₀ 1 (by simp))
  have ha₀a : a₀ ≤ a := hmax a₀ ha₀X
  have himg : ∀ {i : ι} {v : ℝ → EuclideanPlane}, v '' Icc 0 1 = u i '' Icc 0 1 →
      ∀ {j : ι} {w : ℝ → EuclideanPlane}, w '' Icc 0 1 = u j '' Icc 0 1 →
        (∃ s ∈ Icc (0 : ℝ) 1, w s ∈ v '' Icc 0 1) → i = j := by
    rintro i v hv j w hw ⟨s, hs, h⟩
    exact by_contra fun hne => (hd hne).notMem_of_mem_left (hv.subset h)
      (hw.subset (mem_image_of_mem w hs))
  have hsame : ∀ {i : ι} {x : ℝ} {v : ℝ → EuclideanPlane}, v '' Icc 0 1 = u i '' Icc 0 1 →
      rimPeriodic x ∈ v '' Icc 0 1 → u i 0 = rimPeriodic x ∨ u i 1 = rimPeriodic x := by
    intro i x v hv hx
    obtain ⟨r, hr, e⟩ := hv ▸ hx
    rcases (hu i).eq_end_of_rimPeriodic hr e with rfl | rfl
    exacts [.inl e, .inr e]
  -- the other end of the arc at `b` is before `A`
  obtain ⟨i, e, hbe₁, hbe₂, hBe, heB, hee, v, hv, hvi, hv0, hv1⟩ := exists_other_end hu hb hbe'
  have hea : e - 3 ≤ a := not_lt.1 fun h =>
    hfree (e - 3) ⟨h, by linarith⟩ (by
      rwa [show rimPeriodic (e - 3) = rimPeriodic e from
        rimPeriodic_eq_iff.2 ⟨-1, by push_cast; ring⟩])
  have he₃ : rimPeriodic (e - 3) = rimPeriodic e := rimPeriodic_eq_iff.2 ⟨-1, by push_cast; ring⟩
  have hAe : (A : ℝ) - 1 < e - 3 := by
    by_contra hle
    have hb₀e : b₀ < e := by linarith [hb₀.2]
    have hne : b ≠ b₀ := by
      rintro rfl
      obtain rfl := himg hvi hvi₀ ⟨1, by simp, ⟨0, by simp, hv0.trans hv₀1.symm⟩⟩
      obtain ⟨r, hr, er⟩ : v 1 ∈ v₀ '' Icc 0 1 :=
        (hvi.trans hvi₀.symm).subset (mem_image_of_mem v (by simp))
      rw [hv1] at er
      rcases hv₀.eq_end_of_rimPeriodic hr er with rfl | rfl
      · have := eq_of_rimPeriodic_eq (s := a₀) (t := e - 3)
          (by rw [abs_lt]; constructor <;> linarith [ha₀.1, ha₀.2, hBe, heB, hAB'.1, hAB'.2])
          (he₃ ▸ hv₀0.symm.trans er)
        linarith [ha₀.1]
      · have := eq_of_rimPeriodic_eq (s := b) (t := e)
          (by rw [abs_lt]; constructor <;> linarith [hb₀.1, hb₀.2, hBe, heB])
          (hv₀1.symm.trans er)
        linarith
    have hlt : b < b₀ := lt_of_le_of_ne hbb₀ hne
    obtain ⟨s, hs, hmem⟩ := hv.exists_mem_of_interleaved hv₀.reverse (a := b) (b := e) (c := b₀)
      (d := a₀ + 3) hv0 hv1 (by simpa using hv₀1)
      (by simpa using hv₀0.trans (rimPeriodic_eq_iff.2 ⟨-1, by push_cast; ring⟩))
      hlt hb₀e (by linarith [ha₀.1]) (by linarith [hb.1, ha₀.2, hAB'.1])
    have hij := himg hvi hvi₀ ⟨1 - s, ⟨by linarith [hs.2], by linarith [hs.1]⟩, hmem⟩
    subst hij
    have hb₀mem : rimPeriodic b₀ ∈ v '' Icc 0 1 :=
      (hvi.trans hvi₀.symm).superset ⟨1, by simp, hv₀1⟩
    obtain ⟨r, hr, er⟩ := hb₀mem
    rcases hv.eq_end_of_rimPeriodic hr er with rfl | rfl
    · exact hne (eq_of_rimPeriodic_eq
        (by rw [abs_lt]; constructor <;> linarith [hb.1, hb.2, hb₀.1, hb₀.2]) (hv0.symm.trans er))
    · have := eq_of_rimPeriodic_eq (s := e) (t := b₀)
        (by rw [abs_lt]; constructor <;> linarith [hb₀.1, hb₀.2, hBe, heB]) (hv1.symm.trans er)
      linarith
  -- and it is the last end before `A`
  have hea' : e - 3 = a := by
    by_contra hne
    have hlt : e - 3 < a := lt_of_le_of_ne hea hne
    obtain ⟨j, e', hae', he'a, hAe', he'A, -, w, hw, hwj, hw0, hw1⟩ :=
      exists_other_end hu (z := A - 1) (x := a) ⟨by push_cast; exact ha.1,
        by push_cast; linarith [ha.2]⟩ hae
    push_cast at hAe' he'A
    have hbe'' : b ≤ e' := not_lt.1 fun h => by
      obtain ⟨l, hl⟩ : ∃ l, u l 0 = rimPeriodic e' ∨ u l 1 = rimPeriodic e' :=
        ⟨j, hsame hwj ⟨1, by simp, hw1⟩⟩
      exact hfree e' ⟨by linarith [ha.2], h⟩ (endSet_spec.2 ⟨l, hl⟩)
    rcases hbe''.eq_or_lt with rfl | hbe'''
    · obtain rfl := himg hwj hvi ⟨0, by simp, ⟨1, by simp, hw1.trans hv0.symm⟩⟩
      obtain ⟨r, hr, er⟩ : w 0 ∈ v '' Icc 0 1 :=
        (hwj.trans hvi.symm).subset (mem_image_of_mem w (by simp))
      rw [hw0] at er
      rcases hv.eq_end_of_rimPeriodic hr er with rfl | rfl
      · have := eq_of_rimPeriodic_eq (s := b) (t := a)
          (by rw [abs_lt]; constructor <;> linarith [ha.1, ha.2, hb.1, hb.2, hAB'.1, hAB'.2])
          (hv0.symm.trans er)
        linarith [ha.2, hb.1, hAB'.1]
      · exact hne (eq_of_rimPeriodic_eq
          (by rw [abs_lt]; constructor <;> linarith [ha.1, ha.2, hb.1, hb.2, hAB'.1, hAB'.2])
          (he₃.trans (hv1.symm.trans er)))
    have hshift : ∀ x, rimPeriodic (x + 3) = rimPeriodic x := fun x =>
      rimPeriodic_eq_iff.2 ⟨1, by push_cast; ring⟩
    obtain ⟨s, hs, hmem⟩ := hw.exists_mem_of_interleaved hv (a := a) (b := e') (c := b) (d := e)
      hw0 hw1 hv0 hv1 (by linarith [ha.2, hb.1, hAB'.1]) hbe''' (by linarith [ha.2, hAe])
      (by linarith)
    obtain rfl := himg hwj hvi ⟨s, hs, hmem⟩
    obtain ⟨r, hr, er⟩ : v 0 ∈ w '' Icc 0 1 :=
      (hvi.trans hwj.symm).subset (mem_image_of_mem v (by simp))
    rw [hv0] at er
    rcases hw.eq_end_of_rimPeriodic hr er with rfl | rfl
    · have := eq_of_rimPeriodic_eq (s := a) (t := b)
        (by rw [abs_lt]; constructor <;> linarith [ha.1, ha.2, hb.1, hb.2, hAB'.1, hAB'.2])
        (hw0.symm.trans er)
      linarith [ha.2, hb.1, hAB'.1]
    · have := eq_of_rimPeriodic_eq (s := e') (t := b)
        (by rw [abs_lt]; constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]) (hw1.symm.trans er)
      linarith
  refine ⟨a, ha, i, ?_, fun x hx j => ⟨fun h => hfree x hx (endSet_spec.2 ⟨j, .inl h⟩),
    fun h => hfree x hx (endSet_spec.2 ⟨j, .inr h⟩)⟩⟩
  have hva : v 1 = rimPeriodic a := by rw [hv1, ← he₃, hea']
  have h0 := hsame hvi ⟨0, by simp, hv0⟩
  have h1 := hsame hvi ⟨1, by simp, hva⟩
  have hab : rimPeriodic a ≠ rimPeriodic b := fun e => by
    have := eq_of_rimPeriodic_eq (by
      rw [abs_lt]; constructor <;> linarith [ha.1, ha.2, hb.1, hb.2, hAB'.1, hAB'.2]) e
    linarith [ha.2, hb.1, hAB'.1]
  rcases h1 with h1 | h1 <;> rcases h0 with h0 | h0
  exacts [absurd (h1.symm.trans h0) hab, .inl ⟨h1, h0⟩, .inr ⟨h0, h1⟩,
    absurd (h1.symm.trans h0) hab]

end IsFaceArc

namespace IdealTriangulation

variable {S : MarkedSurface} (T : IdealTriangulation S) {k d : Fin T.numFaces × Fin 3} {A B : ℤ}
  {a b : ℝ}

/-- The parameters along two sides on one edge, from a crossing to the common end. -/
private lemma image_sideParam_Icc (f : Fin T.numFaces) (n : Fin 3) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) :
    T.sideParam f n '' Icc s t = uIcc (T.sideParam f n s) (T.sideParam f n t) := by
  have hc := T.continuousOn_sideParam f n
  have hsub : Icc s t ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc hs ht
  obtain ⟨hb, hends⟩ := T.sideParam_bijOn_and_ends f n
  have hmono : StrictMonoOn (T.sideParam f n) (Icc 0 1) ∨
      StrictAntiOn (T.sideParam f n) (Icc 0 1) := by
    refine hc.strictMonoOn_of_injOn_Icc' zero_le_one fun x hx y hy e => ?_
    rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hx with rfl | rfl | hx <;>
      rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hy with rfl | rfl | hy <;>
      first
        | rfl
        | exact hb.injOn hx hy e
        | (have h1 := hb.mapsTo hx; rcases hends with ⟨p, q⟩ | ⟨p, q⟩ <;>
            simp only [p, q, e, mem_Ioo, lt_irrefl, and_false, false_and] at h1)
        | (have h1 := hb.mapsTo hy; rcases hends with ⟨p, q⟩ | ⟨p, q⟩ <;>
            simp only [p, q, ← e, mem_Ioo, lt_irrefl, and_false, false_and] at h1)
        | (rcases hends with ⟨p, q⟩ | ⟨p, q⟩ <;> simp [p, q] at e)
  refine Subset.antisymm ?_ ?_
  · rw [← uIcc_of_le hst]
    rcases hmono with h | h
    · exact (h.monotoneOn.mono (uIcc_of_le hst ▸ hsub)).image_uIcc_subset
    · exact (h.antitoneOn.mono (uIcc_of_le hst ▸ hsub)).image_uIcc_subset
  · have := intermediate_value_uIcc (hc.mono (uIcc_of_le hst ▸ hsub))
    rwa [uIcc_of_le hst] at this

/-- The rim up to an end of a side, read on the edge. -/
private lemma edge_rim (f : Fin T.numFaces) (z : ℤ) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (ht : t ≤ 1) :
    T.face f '' (rimPeriodic '' Icc (z + s) (z + t)) = T.edge (T.side f (z : Fin 3)) ''
      uIcc (T.sideParam f (z : Fin 3) s) (T.sideParam f (z : Fin 3) t) := by
  rw [← T.image_sideParam_Icc f _ hs hst ht, ← image_const_add_Icc, image_image, image_image,
    image_image]
  refine image_congr fun x hx => ?_
  have hx' : x ∈ Icc (0 : ℝ) 1 := ⟨hs.trans hx.1, hx.2.trans ht⟩
  rw [rimPeriodic_intCast_add z hx', T.edge_sideParam f _ hx']

variable (h : T.gluing.NextCorner k d) (hA : ((A - 1 : ℤ) : Fin 3) = k.2)
  (hB : (B : Fin 3) = d.2 + 1) (ha : a ∈ Ioo (A - 1 : ℝ) A) (hb : b ∈ Ioo (B : ℝ) (B + 1))

include h hA hB ha hb in
/-- Two crossings that are one point of a glued edge cut off the same part of it towards the
vertex of the corners. -/
theorem image_face_rim_eq
    (he : T.face k.1 (rimPeriodic a) = T.face d.1 (rimPeriodic b)) :
    T.face k.1 '' (rimPeriodic '' Icc a A) = T.face d.1 '' (rimPeriodic '' Icc (B : ℝ) b) := by
  have hside : T.side d.1 (d.2 + 1) = T.side k.1 k.2 := h.1
  have hε := T.sideEnd_eq_of_side_eq (p := (d.1, d.2 + 1)) (q := k) h.2 hside
  rw [sideEnd, sideEnd, if_pos rfl,
    if_neg ((show ∀ j : Fin 3, j + 1 ≠ j by decide) k.2)] at hε
  dsimp only at hε
  obtain ⟨θ, hθ, rfl⟩ : ∃ θ ∈ Ioo (0 : ℝ) 1, a = ((A - 1 : ℤ) : ℝ) + θ :=
    ⟨a - (A - 1), ⟨by linarith [ha.1], by linarith [ha.2]⟩, by push_cast; ring⟩
  obtain ⟨η, hη, rfl⟩ : ∃ η ∈ Ioo (0 : ℝ) 1, b = (B : ℝ) + η :=
    ⟨b - B, ⟨by linarith [hb.1], by linarith [hb.2]⟩, by ring⟩
  rw [rimPeriodic_intCast_add _ (Ioo_subset_Icc_self hθ), hA,
    rimPeriodic_intCast_add _ (Ioo_subset_Icc_self hη), hB,
    ← T.edge_sideParam k.1 k.2 (Ioo_subset_Icc_self hθ),
    ← T.edge_sideParam d.1 (d.2 + 1) (Ioo_subset_Icc_self hη), hside] at he
  have he' := (T.edge _).injOn ((T.sideParam_bijOn_and_ends k.1 k.2).1.mapsTo hθ)
    ((T.sideParam_bijOn_and_ends d.1 (d.2 + 1)).1.mapsTo hη) he
  have h₁ := T.edge_rim k.1 (A - 1) hθ.1.le hθ.2.le le_rfl
  have h₂ := T.edge_rim d.1 B le_rfl hη.1.le hη.2.le
  rw [show ((A - 1 : ℤ) : ℝ) + 1 = A by push_cast; ring, hA] at h₁
  rw [add_zero, hB, hside] at h₂
  rw [h₁, h₂, he', hε, uIcc_comm]

include h hA hB ha hb in
/-- **The points of a set nearest the vertex of two following corners agree.** -/
theorem face_rim_eq_of_free {Z : Set S.carrier} (haZ : T.face k.1 (rimPeriodic a) ∈ Z)
    (hbZ : T.face d.1 (rimPeriodic b) ∈ Z)
    (hfa : ∀ x ∈ Ioo a (A : ℝ), T.face k.1 (rimPeriodic x) ∉ Z)
    (hfb : ∀ x ∈ Ioo (B : ℝ) b, T.face d.1 (rimPeriodic x) ∉ Z) :
    T.face k.1 (rimPeriodic a) = T.face d.1 (rimPeriodic b) := by
  have hside : T.side d.1 (d.2 + 1) = T.side k.1 k.2 := h.1
  have hε := T.sideEnd_eq_of_side_eq (p := (d.1, d.2 + 1)) (q := k) h.2 hside
  rw [sideEnd, sideEnd, if_pos rfl,
    if_neg ((show ∀ j : Fin 3, j + 1 ≠ j by decide) k.2)] at hε
  dsimp only at hε
  obtain ⟨θ, hθ, rfl⟩ : ∃ θ ∈ Ioo (0 : ℝ) 1, a = ((A - 1 : ℤ) : ℝ) + θ :=
    ⟨a - (A - 1), ⟨by linarith [ha.1], by linarith [ha.2]⟩, by push_cast; ring⟩
  obtain ⟨η, hη, rfl⟩ : ∃ η ∈ Ioo (0 : ℝ) 1, b = (B : ℝ) + η :=
    ⟨b - B, ⟨by linarith [hb.1], by linarith [hb.2]⟩, by ring⟩
  set φ := T.sideParam k.1 k.2
  set ψ := T.sideParam d.1 (d.2 + 1)
  have ek : ∀ x ∈ Icc (0 : ℝ) 1,
      T.face k.1 (rimPeriodic ((A - 1 : ℤ) + x)) = T.edge (T.side k.1 k.2) (φ x) := fun x hx => by
    rw [rimPeriodic_intCast_add _ hx, hA, T.edge_sideParam k.1 k.2 hx]
  have ed : ∀ x ∈ Icc (0 : ℝ) 1,
      T.face d.1 (rimPeriodic (B + x)) = T.edge (T.side k.1 k.2) (ψ x) := fun x hx => by
    rw [rimPeriodic_intCast_add _ hx, hB, ← T.edge_sideParam d.1 (d.2 + 1) hx, hside]
  have hp := (T.sideParam_bijOn_and_ends k.1 k.2).1.mapsTo hθ
  have hq := (T.sideParam_bijOn_and_ends d.1 (d.2 + 1)).1.mapsTo hη
  rw [ek θ (Ioo_subset_Icc_self hθ)] at haZ ⊢
  rw [ed η (Ioo_subset_Icc_self hη)] at hbZ ⊢
  have hnested : φ θ ∈ uIcc (ψ 0) (ψ η) ∨ ψ η ∈ uIcc (φ θ) (φ 1) := by
    rw [← hε]
    rcases (T.sideParam_bijOn_and_ends d.1 (d.2 + 1)).2 with ⟨e, -⟩ | ⟨e, -⟩ <;>
      rcases le_total (φ θ) (ψ η) with l | l <;> simp only [ψ, e, mem_uIcc] <;>
      first
        | exact .inl (.inl ⟨hp.1.le, l⟩)
        | exact .inl (.inr ⟨l, hp.2.le⟩)
        | exact .inr (.inr ⟨hq.1.le, l⟩)
        | exact .inr (.inl ⟨l, hq.2.le⟩)
  rcases hnested with hm | hm
  · rw [← T.image_sideParam_Icc d.1 _ le_rfl hη.1.le hη.2.le] at hm
    obtain ⟨x, hx, hxe⟩ := hm
    rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hx with rfl | rfl | hx'
    · rcases (T.sideParam_bijOn_and_ends d.1 (d.2 + 1)).2 with ⟨e, -⟩ | ⟨e, -⟩ <;>
        linarith [hp.1, hp.2, e.symm.trans hxe]
    · rw [show ψ x = φ θ from hxe]
    · refine absurd haZ ?_
      rw [← hxe, ← ed x ⟨hx.1, hx.2.trans hη.2.le⟩]
      exact hfb _ ⟨by linarith [hx'.1], by linarith [hx'.2]⟩
  · rw [← T.image_sideParam_Icc k.1 _ hθ.1.le hθ.2.le le_rfl] at hm
    obtain ⟨x, hx, hxe⟩ := hm
    rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hx with rfl | rfl | hx'
    · rw [show φ x = ψ η from hxe]
    · rcases (T.sideParam_bijOn_and_ends k.1 k.2).2 with ⟨-, e⟩ | ⟨-, e⟩ <;>
        linarith [hq.1, hq.2, e.symm.trans hxe]
    · refine absurd hbZ ?_
      rw [← hxe, ← ek x ⟨hθ.1.le.trans hx.1, hx.2⟩]
      exact hfa _ ⟨by linarith [hx'.1], by push_cast; linarith [hx'.2]⟩

end IdealTriangulation

end Canon

end
