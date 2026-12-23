import Canon.Other.Proofs.Knot.Diagram.Drawing
import Canon.Other.Proofs.Lemmas.Knot.DiagramCode.LinkRuns

/-!
# Drawings from runs

A code is drawn on a link by placing its crossings at the double points, provided that runs of the
link join the places as the edges join the slots and that loops without crossings are as many as
the free circles.

## Main results

* `LinkDiagram.exists_drawing_of_runs`;
* `LinkDiagram.Drawing.liesOn_of_isRun`.
-/

noncomputable section

open Set Function

namespace Canon.LinkDiagram

variable {D : LinkDiagram} {K : Link}

/-- A drawing from the places of the strands, runs along the edges and loops at marked points, the
runs and loops covering the link. -/
theorem exists_drawing_of_runs (D : LinkDiagram) (hK : K.IsGeneric)
    (pt : Fin D.numCrossings × Bool → EuclideanSpace ℝ (Fin 3)) (hmem : ∀ x, pt x ∈ K.image)
    (hinj : Injective pt) (hdbl : ∀ k v, K.IsDoublePoint (k, v) ↔ ∃ x, K.curve k v = pt x)
    (hmeets : ∀ c, ((pt (c, true)) 0, (pt (c, true)) 1) = ((pt (c, false)) 0, (pt (c, false)) 1))
    (hhigher : ∀ c, pt (c, false) 2 < pt (c, true) 2)
    (hpos : ∀ c i u j v, K.curve i u = pt (c, true) → K.curve j v = pt (c, false) →
      (D.isPositive c = true ↔
        0 < Link.planeCross (deriv (K.shadow i) u) (deriv (K.shadow j) v)))
    (Q : Fin D.numCrossings × Bool → Set (EuclideanSpace ℝ (Fin 3)))
    (hrun : ∀ c b, ∃ c' b', D.edge (c, D.outSlot c b) = (c', D.inSlot c' b') ∧
      K.IsRun (pt (c, b)) (pt (c', b')) (Q (c, b)))
    (g : Fin D.numFreeCircles → EuclideanSpace ℝ (Fin 3))
    (P : Fin D.numFreeCircles → Set (EuclideanSpace ℝ (Fin 3)))
    (hloop : ∀ n, K.IsRun (g n) (g n) (P n)) (hpt : ∀ n x, pt x ∉ P n)
    (hne : ∀ n n', g n' ∈ P n → n' = n) (hcover : K.image ⊆ (⋃ x, Q x) ∪ ⋃ n, P n) :
    ∃ W : D.Drawing K, (∀ x, K.curve (W.strand x).1 (W.strand x).2 = pt x) ∧
      ∀ n, g n ∈ range (K.curve (W.freeCircle n).1) := by
  classical
  choose ks vs hkv using fun x => mem_iUnion.1 (hmem x)
  let str : Fin D.numCrossings × Bool → Fin K.numComponents × ℝ := fun x =>
    (ks x, Int.fract (vs x))
  have hstr : ∀ x, K.curve (str x).1 (str x).2 = pt x := fun x => by
    show K.curve (ks x) (Int.fract (vs x)) = pt x
    rw [← hkv x, ← Int.self_sub_floor, sub_eq_add_neg, ← Int.cast_neg, K.curve_add_int]
  have hI : ∀ x, (str x).2 ∈ Ico (0 : ℝ) 1 := fun x => ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  have hsd : ∀ {k : Fin K.numComponents} {v : ℝ} {x},
      K.curve k v = pt x → K.shadow k v = (pt x 0, pt x 1) := fun {k v x} e => by
    simp [Link.shadow, e]
  -- the components of the loops
  have hcomp : ∀ n, ∃ i, P n = range (K.curve i) ∧ g n ∈ range (K.curve i) := by
    intro n
    obtain ⟨i, s, t, hst, hs, ht, hP, -⟩ := hloop n
    obtain ⟨-, k, hk⟩ := K.eq_imp _ _ _ _ (hs.trans ht.symm)
    have hk1 : (1 : ℝ) ≤ k := by
      have : (0 : ℤ) < k := by exact_mod_cast (show (0 : ℝ) < k by linarith)
      exact_mod_cast this
    refine ⟨i, hP ▸ ?_, s, hs⟩
    refine subset_antisymm (image_subset_range _ _) ?_
    rw [← (K.periodic i).image_Icc one_pos s]
    exact image_mono (Icc_subset_Icc le_rfl (by linarith))
  choose comp hcomp hg using hcomp
  have hfree : ∀ n x, (str x).1 ≠ comp n := fun n x e =>
    hpt n x (hcomp n ▸ e ▸ ⟨(str x).2, hstr x⟩)
  let f : Fin D.numFreeCircles → {i : Fin K.numComponents // ∀ x, (str x).1 ≠ i} :=
    fun n => ⟨comp n, hfree n⟩
  have hbij : Bijective f := by
    refine ⟨fun n n' e => (hne n n' ?_).symm, fun ⟨i, hi⟩ => ?_⟩
    · rw [hcomp n, show comp n = comp n' from congrArg Subtype.val e]
      exact hg n'
    · rcases hcover (mem_iUnion.2 ⟨i, 0, rfl⟩) with h | h
      · obtain ⟨⟨c, b⟩, hx⟩ := mem_iUnion.1 h
        obtain ⟨c', b', -, j, s, t, hst, hs, ht, hQ, -⟩ := hrun c b
        rw [← hQ] at hx
        obtain ⟨u, -, hu⟩ := hx
        obtain ⟨rfl, -⟩ := K.eq_imp _ _ _ _ hu
        exact absurd (K.eq_imp _ _ _ _ ((hstr (c, b)).trans hs.symm)).1 (hi (c, b))
      · obtain ⟨n, hn⟩ := mem_iUnion.1 h
        rw [hcomp n] at hn
        obtain ⟨u, hu⟩ := hn
        exact ⟨n, Subtype.ext (K.eq_imp _ _ _ _ hu).1⟩
  let W : D.Drawing K :=
    { generic := hK
      strand := str
      injective := fun x y e => hinj (by rw [← hstr x, ← hstr y, e])
      mem_range := fun p => by
        constructor
        · rintro ⟨x, rfl⟩
          exact ⟨hI x, (hdbl _ _).2 ⟨x, hstr x⟩⟩
        · rintro ⟨hp, hd⟩
          obtain ⟨x, hx⟩ := (hdbl _ _).1 hd
          exact ⟨x,
            K.eq_of_sameParam_of_mem (hI x) hp (K.eq_imp _ _ _ _ ((hstr x).trans hx.symm))⟩
      meets := fun c => by rw [hsd (hstr _), hsd (hstr _), hmeets c]
      higher := fun c => by rw [hstr, hstr]; exact hhigher c
      positive := fun c => hpos c _ _ _ _ (hstr _) (hstr _)
      next := fun c b => by
        obtain ⟨c', b', he, j, s, t, hst, hs, ht, -, hclear⟩ := hrun c b
        obtain ⟨hj, m, hm⟩ := K.eq_imp _ _ _ _ ((hstr (c, b)).trans hs.symm)
        obtain ⟨hj', m', hm'⟩ := K.eq_imp _ _ _ _ ((hstr (c', b')).trans ht.symm)
        refine ⟨c', b', he, hj'.trans hj.symm, t - s, sub_pos.2 hst, ?_,
          ⟨m' - m, by push_cast; linarith⟩, fun u hu hd => ?_⟩
        · by_contra h1
          refine hclear (s + 1) ⟨by linarith, by linarith [not_le.1 h1]⟩
            ((hdbl _ _).2 ⟨(c, b), ?_⟩)
          rw [K.periodic j s, hs]
        · refine hclear (u + m) ⟨by linarith [hu.1], by linarith [hu.2]⟩ ?_
          rw [K.isDoublePoint_iff_of_eq_add_int]
          rwa [← hj]
      free := by
        rw [← Nat.card_fin D.numFreeCircles]
        exact Nat.card_congr (Equiv.ofBijective f hbij)
      freeCircle := Equiv.ofBijective f hbij }
  exact ⟨W, hstr, hg⟩

/-- Where a run leaves the place of a strand, the points on it after the start, if they carry no
crossing, lie on the edge at the slot by which the strand leaves. -/
theorem Drawing.liesOn_of_isRun (W : D.Drawing K) {c : Fin D.numCrossings} {b : Bool}
    {q : EuclideanSpace ℝ (Fin 3)} {P : Set (EuclideanSpace ℝ (Fin 3))}
    (h : K.IsRun (K.curve (W.strand (c, b)).1 (W.strand (c, b)).2) q P)
    {p : Fin K.numComponents × ℝ} (hp : K.curve p.1 p.2 ∈ P) (hclear : ¬ K.IsDoublePoint p) :
    W.LiesOn (.inl (c, D.outSlot c b)) p := by
  obtain ⟨j, s, t, hst, hs, -, hP, hno⟩ := h
  rw [← hP] at hp
  obtain ⟨u, hu, hpu⟩ := hp
  obtain ⟨hj, m, hm⟩ := K.eq_imp _ _ _ _ hs
  obtain ⟨hjp, k, hk⟩ := K.eq_imp _ _ _ _ hpu
  have hb : decide (D.outSlot c b = 1 ∨ D.outSlot c b = 3) = b := by
    cases b <;> cases hp : D.isPositive c <;> simp [outSlot, hp]
  have hus : s ≠ u := fun e => hclear <| by
    refine (Link.isDoublePoint_iff_of_curve_eq (k := (W.strand (c, b)).1)
      (v := (W.strand (c, b)).2) ?_).2 ((W.mem_range _).1 ⟨(c, b), rfl⟩).2
    rw [← hpu, ← e, hs]
  simp only [LiesOn, hb, if_true]
  refine ⟨hjp.symm.trans hj, u - s, sub_pos.2 (lt_of_le_of_ne hu.1 hus),
    ⟨k - m, by push_cast; linarith⟩, fun ε hε hd => ?_⟩
  have hd' : K.IsDoublePoint (j, s + ε) := by
    refine (Link.isDoublePoint_iff_of_curve_eq ?_).2 hd
    rw [← hjp]
    conv_rhs => rw [← K.curve_add_int j _ (-m)]
    congr 1
    push_cast
    linarith
  rcases lt_or_eq_of_le (show s + ε ≤ t by linarith [hε.2, hu.2]) with e | e
  · exact hno (s + ε) ⟨by linarith [hε.1], e⟩ hd'
  · refine hclear ((Link.isDoublePoint_iff_of_curve_eq ?_).2 hd')
    rw [← hpu, show u = s + ε by linarith [hε.2, hu.2]]

end Canon.LinkDiagram
