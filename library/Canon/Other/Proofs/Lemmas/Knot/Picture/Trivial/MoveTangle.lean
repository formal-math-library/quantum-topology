import Canon.Other.Proofs.Lemmas.Knot.Drawing.Edges
import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.DrawingPiece
import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.MotionAgreement
import Canon.Other.Proofs.Lemmas.Knot.Picture.Trivial.FlatTangle

/-!
# Descending tangles read off a drawing

A drawn slice that leaves a disc is a steadily descending tangle over it if one can give levels to
the visits of the crossings, lower below and higher above, so that the edges drawn over the disc
keep the level, or if it has at most one crossing over the disc.

## Main results

* `LinkCobordism.IsSliceAt.isSteadilyDescendingOver_of_visitLevels`;
* `LinkCobordism.IsSliceAt.isSteadilyDescendingOver_of_subsingleton`.
-/

noncomputable section

open Set

namespace Canon

namespace LinkDiagram.Drawing

variable {D : LinkDiagram} {L : Link} (V : D.Drawing L)

/-- A parameter is that of at most one visit. -/
theorem eq_of_sameParam_strand {v w : Fin D.numCrossings × Bool}
    {p : Fin L.numComponents × ℝ} (hv : SameParam (V.strand v) p)
    (hw : SameParam (V.strand w) p) : v = w := by
  obtain ⟨h₁, k, hk⟩ := hv
  obtain ⟨h₁', k', hk'⟩ := hw
  have hlo : ((-1 : ℤ) : ℝ) < ((k - k' : ℤ) : ℝ) := by
    push_cast; linarith [(V.strand_mem v).2, (V.strand_mem w).1]
  have hhi : ((k - k' : ℤ) : ℝ) < ((1 : ℤ) : ℝ) := by
    push_cast; linarith [(V.strand_mem v).1, (V.strand_mem w).2]
  rw [Int.cast_lt] at hlo hhi
  obtain rfl : k = k' := by omega
  exact V.injective (Prod.ext (h₁.trans h₁'.symm) (by linarith))

/-- A visit and a parameter that is the same are at one point of the link. -/
theorem curve_eq_strand {v : Fin D.numCrossings × Bool} {i : Fin L.numComponents} {s : ℝ}
    (h : SameParam (V.strand v) (i, s)) :
    L.curve i s = L.curve (V.strand v).1 (V.strand v).2 := by
  obtain ⟨h₁, k, hk⟩ := h
  obtain rfl : (V.strand v).1 = i := h₁
  rw [show s = (V.strand v).2 + k from hk, L.curve_add_int]

/-- A visit and a parameter that is the same are drawn at the crossing. -/
theorem shadow_eq_crossingPoint {v : Fin D.numCrossings × Bool} {i : Fin L.numComponents} {s : ℝ}
    (h : SameParam (V.strand v) (i, s)) : L.shadow i s = V.crossingPoint v.1 := by
  rw [← V.shadow_strand v.1 v.2]
  exact congrArg (fun x : EuclideanSpace ℝ (Fin 3) => ((x 0, x 1) : ℝ × ℝ)) (V.curve_eq_strand h)

/-- Of two points of a link over one point of the plane, the lower is the lower visit of a
crossing and the higher the upper one. -/
theorem exists_visits_of_lt {i j : Fin L.numComponents} {s u : ℝ}
    (hsh : L.shadow i s = L.shadow j u) (hlt : L.curve i s 2 < L.curve j u 2) :
    ∃ x, SameParam (V.strand (x, false)) (i, s) ∧ SameParam (V.strand (x, true)) (j, u) := by
  obtain ⟨x, hx⟩ := V.exists_crossingPoint_eq (mem_iUnion.2 ⟨i, s, rfl⟩)
    (mem_iUnion.2 ⟨j, u, rfl⟩) (fun e => hlt.ne (congrArg (fun x => x 2) e)) hsh
  obtain ⟨b, hb, n, hn⟩ := V.exists_strand_of_shadow_eq (i := i) (s := s) hx.symm
  obtain ⟨b', hb', n', hn'⟩ := V.exists_strand_of_shadow_eq (i := j) (s := u)
    (hsh.symm.trans hx.symm)
  have h₁ : SameParam (V.strand (x, b)) (i, s) := ⟨hb, n, hn⟩
  have h₂ : SameParam (V.strand (x, b')) (j, u) := ⟨hb', n', hn'⟩
  rw [V.curve_eq_strand h₁, V.curve_eq_strand h₂] at hlt
  cases b <;> cases b'
  exacts [absurd hlt (lt_irrefl _), ⟨x, h₁, h₂⟩, absurd hlt (V.higher x).not_gt,
    absurd hlt (lt_irrefl _)]

/-- On a segment of less than a turn that is drawn over a set, a level of visits that is kept by
the edges over the set is constant. -/
theorem level_eq_of_segment {B : Set (ℝ × ℝ)} {i : Fin L.numComponents} {lo hi : ℝ}
    (hdisc : ∀ z ∈ Icc lo hi, L.shadow i z ∈ B) (hlen : hi < lo + 1)
    {lev : Fin D.numCrossings × Bool → ℝ}
    (hnext : ∀ v : Fin D.numCrossings × Bool, V.crossingPoint v.1 ∈ B →
      V.EdgeInside (v.1, D.outSlot v.1 v.2) B → lev (D.nextVisit v) = lev v)
    {v w : Fin D.numCrossings × Bool} {s u : ℝ} (hv : SameParam (V.strand v) (i, s))
    (hw : SameParam (V.strand w) (i, u)) (hs : s ∈ Icc lo hi) (hu : u ∈ Icc lo hi) :
    lev v = lev w := by
  classical
  wlog hsu : s ≤ u generalizing v w s u
  · exact (this hw hv hu hs (le_of_not_ge hsu)).symm
  let F : ℝ → Finset (Fin D.numCrossings × Bool) := fun s =>
    Finset.univ.filter fun z => ∃ p ∈ Ioc s u, SameParam (V.strand z) (i, p)
  induction hn : (F s).card using Nat.strong_induction_on generalizing v s with
  | h n ih =>
  rcases hsu.eq_or_lt with rfl | hlt
  · rw [V.eq_of_sameParam_strand hv hw]
  obtain ⟨hnc, δ, hδ, -, ⟨k, hk⟩, hgap⟩ := V.toVisits.nextVisit_spec v
  have hnocross : ∀ z p, SameParam (V.strand z) (i, p) → p ∉ Ioo s (s + δ) := by
    rintro z p ⟨hz, kz, hkz⟩ hp
    obtain ⟨hvi, m, hm⟩ := hv
    simp only at hz hkz hvi hm
    refine hgap z (kz - m) (hz.trans hvi.symm) ?_
    push_cast
    constructor <;> linarith [hp.1, hp.2]
  have hle : s + δ ≤ u := not_lt.1 fun h => hnocross w u hw ⟨hlt, h⟩
  have hv' : SameParam (V.strand (D.nextVisit v)) (i, s + δ) := by
    obtain ⟨hvi, m, hm⟩ := hv
    exact ⟨hnc.trans hvi, k + m, by simp only at hm ⊢; push_cast; linarith⟩
  have hkeep : lev (D.nextVisit v) = lev v := by
    refine hnext v (V.shadow_eq_crossingPoint hv ▸ hdisc s hs) ?_
    rintro ⟨p, q⟩ hp
    obtain ⟨hp, δ', hδ', ⟨k', hk'⟩, hfree⟩ := V.liesOn_outSlot.1 hp
    obtain ⟨hvi, m, hm⟩ := hv
    simp only at hp hk' hvi hm hfree
    have hlt' : δ' < δ := not_le.1 fun h => hfree δ ⟨hδ, h⟩
      (V.isDoublePoint_of_sameParam (x := D.nextVisit v)
        ⟨(hnc.trans hp.symm), k, hk⟩)
    obtain rfl : p = i := hp.trans hvi
    show L.shadow p q ∈ B
    rw [show q = s + δ' + ((k' - m : ℤ) : ℝ) by push_cast; linarith, L.shadow_add_int]
    exact hdisc _ ⟨by linarith [hs.1], by linarith [hu.2]⟩
  rw [← hkeep]
  refine ih _ ?_ hv' ⟨by linarith [hs.1], hle.trans hu.2⟩ hle rfl
  rw [← hn]
  refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun z hz => ?_).2
    ⟨D.nextVisit v, ?_, fun hz => ?_⟩)
  · obtain ⟨p, hp, hzp⟩ := (Finset.mem_filter.1 hz).2
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, p, ⟨by linarith [hp.1], hp.2⟩, hzp⟩
  · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, s + δ, ⟨by linarith, hle⟩, hv'⟩
  · obtain ⟨p, hp, hzp⟩ := (Finset.mem_filter.1 hz).2
    obtain ⟨-, l, hl⟩ := hv'.symm.trans hzp
    simp only at hl
    have hlo : ((0 : ℤ) : ℝ) < (l : ℝ) := by push_cast; linarith [hp.1]
    have hhi : (l : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith [hp.2, hu.2, hs.1]
    rw [Int.cast_lt] at hlo hhi
    omega

end LinkDiagram.Drawing

namespace LinkCobordism

variable {L₀ L₁ L : Link} {T : LinkCobordism L₀ L₁} {t : ℝ} {c : ℝ × ℝ} {r : ℝ}

/-- Arcs over a disc that can be ordered and directed so that of two of their points over one
point of the plane the later is the higher make a steadily descending tangle. -/
theorem IsSliceAt.isSteadilyDescendingOver_of_isRimArcs (hL : T.IsSliceAt t L)
    (hgen : T.IsGenericOver t univ) {m : ℕ} {comp : Fin m → Fin L.numComponents}
    {lo hi : Fin m → ℝ} (harc : L.IsRimArcs c r comp lo hi)
    (hleave : ∀ i, ∃ w, L.shadow i w ∉ roundDisc c r) (level : Fin m → ℝ) (rev : Fin m → Bool)
    (horder : ∀ j j', ∀ s ∈ Icc (lo j) (hi j), ∀ u ∈ Icc (lo j') (hi j'),
      L.shadow (comp j) s = L.shadow (comp j') u → L.curve (comp j) s 2 < L.curve (comp j') u 2 →
        level j < level j' ∨ j = j' ∧ if rev j then u < s else s < u) :
    T.IsSteadilyDescendingOver t c r 0 := by
  let e : Equiv.Perm (Fin m) := Tuple.sort level
  have hmono : Monotone (level ∘ e) := Tuple.monotone_sort level
  let param : Fin m → ℝ → ℝ := fun j x =>
    if rev j then hi j - x * (hi j - lo j) else lo j + x * (hi j - lo j)
  have hcar : ∀ i s, ((L.curve i s, t) : SpaceTime) ∈ T.carrier := fun i s =>
    hL.1.superset (mem_iUnion.2 ⟨i, s, rfl⟩)
  have hparam : ∀ j, ∀ x ∈ Icc (0 : ℝ) 1, param j x ∈ Icc (lo j) (hi j) := fun j x hx => by
    simp only [param]
    split_ifs <;> constructor <;> nlinarith [hx.1, hx.2, harc.lt j]
  have hinj : ∀ j x y, param j x = param j y → x = y := fun j x y h => by
    simp only [param] at h
    split_ifs at h <;> exact mul_right_cancel₀ (sub_pos.2 (harc.lt j)).ne' (by linarith)
  refine ⟨m, ∅, fun k x => L.curve (comp (e k)) (param (e k) x), rfl, ⟨fun k => ?_, ?_,
    fun k k' x hx x' hx' h => ?_, fun k hk => absurd hk (Finset.notMem_empty k),
    fun k _ x hx => ?_, fun k k' x hx x' hx' hkk hsh hne => ?_⟩,
    fun k x _ => .inl (hgen.1 _ ⟨hcar _ _, rfl, mem_univ _⟩).2⟩
  · refine ((L.smooth _).continuous.comp ?_).continuousOn
    simp only [param]
    split_ifs <;> fun_prop
  · refine subset_antisymm ?_ (iUnion_subset fun k => ?_)
    · rintro y ⟨hy, hyd⟩
      obtain ⟨i, u, rfl⟩ := mem_iUnion.1 (hL.1.subset hy)
      obtain ⟨j, n, rfl, hn⟩ := harc.cover i u (hleave i) hyd
      obtain ⟨k, rfl⟩ := e.surjective j
      have hd : 0 < hi (e k) - lo (e k) := sub_pos.2 (harc.lt _)
      refine mem_iUnion.2 ⟨k, if rev (e k) then (hi (e k) - (u + n)) / (hi (e k) - lo (e k))
        else (u + n - lo (e k)) / (hi (e k) - lo (e k)), ?_, ?_⟩
      · split_ifs <;>
          exact ⟨div_nonneg (by linarith [hn.1, hn.2]) hd.le,
            (div_le_one hd).2 (by linarith [hn.1, hn.2])⟩
      · show L.curve (comp (e k)) (param (e k) _) = L.curve (comp (e k)) u
        rw [← L.curve_add_int (comp (e k)) u n]
        congr 1
        simp only [param]
        split_ifs <;> rw [div_mul_cancel₀ _ hd.ne'] <;> ring
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨hcar _ _, harc.mem_disc _ _ (hparam _ x hx)⟩
  · obtain ⟨hk, hp⟩ := harc.eq_imp _ _ _ (hparam _ x hx) _ (hparam _ x' hx') h
    obtain rfl := e.injective hk
    exact ⟨rfl, .inl (hinj _ _ _ hp)⟩
  · refine harc.rim _ _ ?_
    rcases hx with rfl | rfl <;> simp only [param] <;> split_ifs <;> simp
  · -- the later is not the lower
    rcases lt_trichotomy (L.curve (comp (e k)) (param (e k) x) 2)
      (L.curve (comp (e k')) (param (e k') x') 2) with h | h | h
    · exact h
    · refine absurd ?_ hne
      simp only [Prod.mk.injEq] at hsh
      ext a
      fin_cases a
      exacts [hsh.1, hsh.2, h]
    · rcases horder _ _ _ (hparam _ x' hx') _ (hparam _ x hx) hsh.symm h with hl | ⟨hk, hd⟩
      · rcases hkk with hlt | ⟨rfl, -⟩
        exacts [absurd hl (hmono hlt.le).not_gt, absurd hl (lt_irrefl _)]
      · obtain rfl := e.injective hk
        have hxx : x < x' := (hkk.resolve_left (lt_irrefl _)).2
        simp only [param] at hd
        split_ifs at hd <;> nlinarith [harc.lt (e k')]

/-- A drawn slice that leaves a disc is a steadily descending tangle over it if the visits have
levels, lower below and higher above, that are kept by some sides, and no other edge at a crossing
over the disc is drawn over it. -/
theorem IsSliceAt.isSteadilyDescendingOver_of_visitLevels (hL : T.IsSliceAt t L)
    (hgen : T.IsGenericOver t univ) {D : LinkDiagram} (V : D.Drawing L)
    (hne : ∀ i s, ((L.shadow i s).1 - c.1) ^ 2 + ((L.shadow i s).2 - c.2) ^ 2 = r ^ 2 →
      L.radialSpeed c i s ≠ 0)
    (hleave : ∀ i, ∃ w, L.shadow i w ∉ roundDisc c r)
    {lev : Fin D.numCrossings × Bool → ℝ} (hlt : ∀ x, lev (x, false) < lev (x, true))
    {sides : List (Fin D.numCrossings × Fin 4)}
    (hlev : ∀ y ∈ sides, lev (D.visitOfSlot (D.edge y)) = lev (D.visitOfSlot y))
    (hside : ∀ x, V.crossingPoint x.1 ∈ roundDisc c r → V.EdgeInside x (roundDisc c r) →
      x ∈ sides ∨ D.edge x ∈ sides) :
    T.IsSteadilyDescendingOver t c r 0 := by
  classical
  obtain ⟨m, comp, lo, hi, harc⟩ := Link.exists_isRimArcs hne
  let onArc : Fin m → Fin D.numCrossings × Bool → Prop := fun j v =>
    ∃ s ∈ Icc (lo j) (hi j), SameParam (V.strand v) (comp j, s)
  have hnext : ∀ v : Fin D.numCrossings × Bool, V.crossingPoint v.1 ∈ roundDisc c r →
      V.EdgeInside (v.1, D.outSlot v.1 v.2) (roundDisc c r) → lev (D.nextVisit v) = lev v := by
    rintro ⟨x, b⟩ hx hin
    show lev (D.visitOfSlot (D.edge (x, D.outSlot x b))) = _
    rcases hside _ hx hin with h | h
    · rw [hlev _ h, D.visitOfSlot_outSlot]
    · have he := hlev _ h
      rw [D.edge_edge] at he
      rw [← he, D.visitOfSlot_outSlot]
  have hshort : ∀ j, hi j < lo j + 1 := fun j => not_le.1 fun h => by
    have := (harc.eq_imp j j _ (left_mem_Icc.2 (harc.lt j).le) _ ⟨by linarith, h⟩
      (by simpa using (L.curve_add_int (comp j) (lo j) 1).symm)).2
    linarith
  let level : Fin m → ℝ := fun j => if h : ∃ v, onArc j v then lev h.choose else 0
  have hlevel : ∀ j v, onArc j v → level j = lev v := fun j v hv => by
    obtain ⟨s, hs, hsv⟩ := hv
    have h : ∃ v, onArc j v := ⟨v, s, hs, hsv⟩
    simp only [level, dif_pos h]
    obtain ⟨s', hs', hsv'⟩ := h.choose_spec
    exact V.level_eq_of_segment (harc.mem_disc j) (hshort j) hnext hsv' hsv hs' hs
  refine hL.isSteadilyDescendingOver_of_isRimArcs hgen harc hleave level (fun _ => false)
    fun j j' s hs u hu hsh hz => .inl ?_
  obtain ⟨x, hf, ht⟩ := V.exists_visits_of_lt hsh hz
  rw [hlevel j _ ⟨s, hs, hf⟩, hlevel j' _ ⟨u, hu, ht⟩]
  exact hlt x

/-- A drawn slice that leaves a disc and has at most one crossing over it is a steadily descending
tangle there. -/
theorem IsSliceAt.isSteadilyDescendingOver_of_subsingleton (hL : T.IsSliceAt t L)
    (hgen : T.IsGenericOver t univ) {D : LinkDiagram} (V : D.Drawing L)
    (hne : ∀ i s, ((L.shadow i s).1 - c.1) ^ 2 + ((L.shadow i s).2 - c.2) ^ 2 = r ^ 2 →
      L.radialSpeed c i s ≠ 0)
    (hleave : ∀ i, ∃ w, L.shadow i w ∉ roundDisc c r)
    (hone : {x | V.crossingPoint x ∈ roundDisc c r}.Subsingleton) :
    T.IsSteadilyDescendingOver t c r 0 := by
  classical
  obtain ⟨m, comp, lo, hi, harc⟩ := Link.exists_isRimArcs hne
  have hmem : ∀ {x b j s}, s ∈ Icc (lo j) (hi j) → SameParam (V.strand (x, b)) (comp j, s) →
      V.crossingPoint x ∈ roundDisc c r := fun hs h =>
    V.shadow_eq_crossingPoint h ▸ harc.mem_disc _ _ hs
  by_cases hex : ∃ x j s j' u, s ∈ Icc (lo j) (hi j) ∧ u ∈ Icc (lo j') (hi j') ∧
      SameParam (V.strand (x, false)) (comp j, s) ∧ SameParam (V.strand (x, true)) (comp j', u)
  swap
  · refine hL.isSteadilyDescendingOver_of_isRimArcs hgen harc hleave (fun _ => 0) (fun _ => false)
      fun j j' s hs u hu hsh hz => absurd ?_ hex
    obtain ⟨x, hf, ht⟩ := V.exists_visits_of_lt hsh hz
    exact ⟨x, j, s, j', u, hs, hu, hf, ht⟩
  obtain ⟨x, j₀, s₀, j₁, u₁, hs₀, hu₁, hf₀, ht₁⟩ := hex
  refine hL.isSteadilyDescendingOver_of_isRimArcs hgen harc hleave
    (fun j => if j = j₀ then 0 else 1) (fun _ => decide (u₁ < s₀))
    fun j j' s hs u hu hsh hz => ?_
  obtain ⟨y, hf, ht⟩ := V.exists_visits_of_lt hsh hz
  obtain rfl := hone (hmem hs hf) (hmem hs₀ hf₀)
  obtain ⟨rfl, rfl⟩ := harc.eq_imp j j₀ s hs s₀ hs₀
    ((V.curve_eq_strand hf).trans (V.curve_eq_strand hf₀).symm)
  obtain ⟨rfl, rfl⟩ := harc.eq_imp j' j₁ u hu u₁ hu₁
    ((V.curve_eq_strand ht).trans (V.curve_eq_strand ht₁).symm)
  by_cases hjj : j' = j
  · subst hjj
    refine .inr ⟨rfl, ?_⟩
    rcases lt_trichotomy u s with h | h | h
    · simp [h]
    · exact absurd (h ▸ hz) (lt_irrefl _)
    · simp [h, h.le]
  · exact .inl (by simp [hjj])

end LinkCobordism

end Canon
