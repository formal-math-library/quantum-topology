import Canon.Lemmas.WFoam.Structure.WordAlgebra
import Canon.Lemmas.WFoam.StrandMap.Reword
import Mathlib.Tactic.NoncommRing

/-!
# The head invariance of arrow diagrams on strands

Remark 3.14 of Bar-Natan and Dancso, *Finite type invariants of w-knotted objects II*: an arrow
diagram on some strands commutes with the sum of the arrows from one further strand to each of
them. The head of the further arrow is moved from the bottom to the top past every arrow end,
and the steps past the tail and past the head of one arrow cancel by 4T.

* `WFoamB.ArrowAlgebra.commute_sum_arrow_placeHom`: the head invariance.
-/

namespace WFoamB

open StrandDiagram

namespace StrandWords

variable {n : ℕ} (K : Type*) [Field K]

/-- The end `x.2` standing alone on strand `x.1`, in the algebra of tuples of words. -/
noncomputable def placedPoint (x : Fin n × Letter) : WordAlg K n :=
  MonoidAlgebra.single (point x.1 x.2) 1

/-- The letters of a tuple of words with their strands, strand after strand. -/
def placedList (w : Words n) : List (Fin n × Letter) :=
  (List.finRange n).flatMap fun i => (toLists w i).map fun y => (i, y)

/-- A tuple of words is the product of its ends standing alone. -/
theorem prod_placedPoint_placedList (w : Words n) :
    ((placedList w).map (placedPoint K)).prod = MonoidAlgebra.single w 1 := by
  have h1 : ∀ L : List (Fin n × Letter), (L.map (placedPoint K)).prod =
      MonoidAlgebra.single ((L.map fun x => point x.1 x.2).prod) 1 := by
    intro L
    induction L with
    | nil => rfl
    | cons a L ih =>
      rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.prod_cons, placedPoint,
        MonoidAlgebra.single_mul_single, one_mul]
  rw [h1]
  congr 1
  funext j
  rw [Pi.list_prod_apply, List.map_map]
  refine FreeMonoid.toList.injective ?_
  rw [FreeMonoid.toList_prod, List.map_map]
  have h2 : ∀ L : List (Fin n), L.Nodup →
      ((L.flatMap fun i => (toLists w i).map fun y => (i, y)).map
        (FreeMonoid.toList ∘ (fun g : Words n => g j) ∘ fun x => point x.1 x.2)).flatten =
        if j ∈ L then toLists w j else [] := by
    intro L
    induction L with
    | nil => intro _; rfl
    | cons a L ih =>
      intro hL
      rw [List.flatMap_cons, List.map_append, List.flatten_append, ih (List.nodup_cons.1 hL).2,
        List.map_map]
      by_cases ha : a = j
      · subst ha
        rw [if_neg (List.nodup_cons.1 hL).1, List.append_nil, if_pos List.mem_cons_self]
        have : ∀ l : List Letter, (l.map ((FreeMonoid.toList ∘ (fun g : Words n => g a) ∘
            fun x => point x.1 x.2) ∘ fun y => (a, y))).flatten = l := by
          intro l
          induction l with
          | nil => rfl
          | cons y l il =>
            rw [List.map_cons, List.flatten_cons, il]
            simp [point, Pi.mulSingle_eq_same]
        exact this _
      · have : ∀ l : List Letter, (l.map ((FreeMonoid.toList ∘ (fun g : Words n => g j) ∘
            fun x => point x.1 x.2) ∘ fun y => (a, y))).flatten = [] := by
          intro l
          induction l with
          | nil => rfl
          | cons y l il =>
            rw [List.map_cons, List.flatten_cons, il]
            simp [point, Pi.mulSingle_eq_of_ne (Ne.symm ha)]
        rw [this, List.nil_append]
        simp [List.mem_cons, Ne.symm ha]
  exact (h2 _ (List.nodup_finRange n)).trans (if_pos (List.mem_finRange j))

/-- The placed letters of a tuple in which no end occurs twice have no repetition. -/
theorem nodup_placedList {w : Words n} (h : (letters w).Nodup) : (placedList w).Nodup := by
  refine List.Nodup.of_map Prod.snd ?_
  have e : (placedList w).map Prod.snd = letters w := by
    unfold placedList letters ArrowWord.ends
    rw [List.map_flatMap]
    exact List.flatMap_congr fun i _ => by rw [List.map_map]; exact List.map_id _
  rwa [e]

/-- The letter is among the placed letters on the strand that carries it. -/
theorem exists_mem_placedList {w : Words n} {x : Letter} (h : x ∈ letters w) :
    ∃ i, (i, x) ∈ placedList w := by
  obtain ⟨i, -, hi⟩ := List.mem_flatMap.1 h
  exact ⟨i, List.mem_flatMap.2 ⟨i, List.mem_finRange i, List.mem_map.2 ⟨x, hi, rfl⟩⟩⟩

/-- The product with the factor of the end `z` replaced by its commutator with `H`. -/
noncomputable def brAt (H : WordAlg K n) (L : List (Fin n × Letter)) (z : Fin n × Letter) :
    WordAlg K n :=
  (L.map fun y => if y = z then H * placedPoint K y - placedPoint K y * H
    else placedPoint K y).prod

/-- The commutator with a product is the sum of the products with one factor replaced by its
commutator. -/
theorem sum_brAt (H : WordAlg K n) : ∀ L : List (Fin n × Letter), L.Nodup →
    (L.map (brAt K H L)).sum =
      H * (L.map (placedPoint K)).prod - (L.map (placedPoint K)).prod * H
  | [], _ => by simp
  | a :: L, hL => by
    obtain ⟨ha, hL'⟩ := List.nodup_cons.1 hL
    have h1 : brAt K H (a :: L) a =
        (H * placedPoint K a - placedPoint K a * H) * (L.map (placedPoint K)).prod := by
      unfold brAt
      rw [List.map_cons, List.prod_cons, if_pos rfl]
      congr 2
      exact List.map_congr_left fun y hy => if_neg fun (e : y = a) => ha (e ▸ hy)
    have h2 : L.map (brAt K H (a :: L)) = L.map fun z => placedPoint K a * brAt K H L z := by
      refine List.map_congr_left fun z hz => ?_
      unfold brAt
      rw [List.map_cons, List.prod_cons, if_neg fun (e : a = z) => ha (e ▸ hz)]
    rw [List.map_cons, List.sum_cons, h1, h2,
      List.sum_map_mul_left, sum_brAt H L hL',
      List.map_cons, List.prod_cons]
    noncomm_ring

/-- **Head invariance in tuples of words**: for an arrow `a` that does not occur in a tuple of
words, the commutator of the sum of the heads of `a` on a set of strands that carries all the
ends of the tuple with this tuple has class zero, whatever stands below and above. -/
theorem cls_commutator_heads {w : Words n} (hw : Complete w) {a : ℕ}
    (ha : Sum.inl a ∉ letters w) (J : Finset (Fin n)) (hJ : ∀ i, toLists w i ≠ [] → i ∈ J)
    (P R : WordAlg K n) :
    cls K (P * ((∑ j ∈ J, head K j a) * MonoidAlgebra.single w 1 -
      MonoidAlgebra.single w 1 * ∑ j ∈ J, head K j a) * R) = 0 := by
  set H := ∑ j ∈ J, head K j a with hH
  set L := placedList w with hL
  have hnd : L.Nodup := nodup_placedList hw.1
  have hmemJ : ∀ z ∈ L, z.1 ∈ J := by
    intro z hz
    obtain ⟨i, -, hi⟩ := List.mem_flatMap.1 hz
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hi
    exact hJ i (List.ne_nil_of_mem hy)
  have hbr : ∀ z ∈ L, H * placedPoint K z - placedPoint K z * H =
      head K z.1 a * placedPoint K z - placedPoint K z * head K z.1 a := by
    intro z hz
    rw [hH, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_eq_single z.1 (fun j _ hj => ?_) fun h => absurd (hmemJ z hz) h
    unfold head placedPoint
    rw [MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single,
      (commute_point hj _ _).eq, sub_self]
  rw [← prod_placedPoint_placedList K w, ← sum_brAt K H L hnd, ← List.sum_toFinset _ hnd,
    Finset.mul_sum, Finset.sum_mul, map_sum]
  -- The terms of the two ends of one arrow cancel.
  refine Finset.sum_involution (fun z _ => ?_) ?_ ?_ ?_ ?_
  · exact L.find? (fun y => decide (y.2 = Sum.elim Sum.inr Sum.inl z.2)) |>.getD z
  all_goals
    intro z hz
  all_goals
    have hzL : z ∈ L := List.mem_toFinset.1 hz
    obtain ⟨i, x⟩ := z
    have hx : x ∈ letters w := by
      obtain ⟨i', -, hi⟩ := List.mem_flatMap.1 hzL
      obtain ⟨y, hy, e⟩ := List.mem_map.1 hi
      cases e
      exact mem_letters_of_mem hy
    have hx' : Sum.elim Sum.inr Sum.inl x ∈ letters w := by
      rcases x with b | b
      · exact (hw.2 b).1 hx
      · exact (hw.2 b).2 hx
    obtain ⟨i', hi'⟩ := exists_mem_placedList hx'
    obtain ⟨y, hy⟩ : ∃ y,
        L.find? (fun y => decide (y.2 = Sum.elim Sum.inr Sum.inl x)) = some y :=
      Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨_, hi', by simp⟩)
    have hy2 : y.2 = Sum.elim Sum.inr Sum.inl x := by simpa using List.find?_some hy
    have hyL : y ∈ L := List.mem_of_find?_eq_some hy
  · simp only [hy, Option.getD_some]
    obtain ⟨i₂, x₂⟩ := y
    simp only at hy2
    subst hy2
    have hne : ∀ b : ℕ, Sum.inl b ∈ letters w → a ≠ b := fun b hb e => ha (e ▸ hb)
    have key : ∀ (p q : Fin n) (b : ℕ) (hp : (p, Sum.inl b) ∈ L) (hq : (q, Sum.inr b) ∈ L),
        a ≠ b → cls K (P * brAt K H L (p, Sum.inl b) * R) +
          cls K (P * brAt K H L (q, Sum.inr b) * R) = 0 := by
      intro p q b hp hq hab
      have hb1 := hbr _ hp
      have hb2 := hbr _ hq
      change H * tail K p b - tail K p b * H =
        head K p a * tail K p b - tail K p b * head K p a at hb1
      change H * head K q b - head K q b * H =
        head K q a * head K q b - head K q b * head K q a at hb2
      obtain ⟨l₁, l₂, hsp⟩ := List.append_of_mem hp
      have hnd' := hsp ▸ hnd
      have hid : ∀ (z : Fin n × Letter) (l : List (Fin n × Letter)), z ∉ l →
          (l.map fun y => if y = z then H * placedPoint K y - placedPoint K y * H
            else placedPoint K y) = l.map (placedPoint K) := fun z l hl =>
        List.map_congr_left fun y hy => if_neg fun (e : y = z) => hl (e ▸ hy)
      have hq' : (q, Sum.inr b) ∈ l₁ ++ l₂ := by
        have h := hsp ▸ hq
        simpa using h
      rw [List.nodup_middle, List.nodup_cons] at hnd'
      have hne' : (p, (Sum.inl b : Letter)) ≠ (q, Sum.inr b) := fun e => by
        simpa using congrArg Prod.snd e
      rcases List.mem_append.1 hq' with hq1 | hq2
      · obtain ⟨m₁, m₂, rfl⟩ := List.append_of_mem hq1
        obtain ⟨hp', hnd''⟩ := hnd'
        rw [List.append_assoc, List.cons_append, List.nodup_middle, List.nodup_cons] at hnd''
        simp only [List.mem_append, List.mem_cons, not_or] at hp' hnd''
        obtain ⟨⟨hp1, -, hp2⟩, hp3⟩ := hp'
        obtain ⟨⟨hq3, hq4, hq5⟩, -⟩ := hnd''
        have e1 : brAt K H L (p, Sum.inl b) = (m₁.map (placedPoint K)).prod * (head K q b *
            ((m₂.map (placedPoint K)).prod *
              ((head K p a * tail K p b - tail K p b * head K p a) *
              (l₂.map (placedPoint K)).prod))) := by
          unfold brAt
          rw [hsp]
          simp only [List.map_append, List.map_cons, List.prod_append, List.prod_cons,
            List.append_assoc, List.cons_append, hid _ _ hp1, hid _ _ hp2, hid _ _ hp3,
            if_neg hne'.symm, if_true]
          rw [← hb1]
          rfl
        have e2 : brAt K H L (q, Sum.inr b) = (m₁.map (placedPoint K)).prod *
            ((head K q a * head K q b - head K q b * head K q a) *
              ((m₂.map (placedPoint K)).prod *
                (tail K p b * (l₂.map (placedPoint K)).prod))) := by
          unfold brAt
          rw [hsp]
          simp only [List.map_append, List.map_cons, List.prod_append, List.prod_cons,
            List.append_assoc, List.cons_append, hid _ _ hq3, hid _ _ hq4, hid _ _ hq5,
            if_neg hne', if_true]
          rw [← hb2]
          rfl
        rw [e1, e2]
        have h := cls_fourT' (P * (m₁.map (placedPoint K)).prod) ((m₂.map (placedPoint K)).prod)
          ((l₂.map (placedPoint K)).prod * R) p q hab
        simpa only [mul_assoc] using h
      · obtain ⟨m₁, m₂, rfl⟩ := List.append_of_mem hq2
        obtain ⟨hp', hnd''⟩ := hnd'
        rw [← List.append_assoc, List.nodup_middle, List.nodup_cons] at hnd''
        simp only [List.mem_append, List.mem_cons, not_or] at hp' hnd''
        obtain ⟨hp1, hp2, -, hp3⟩ := hp'
        obtain ⟨⟨⟨hq3, hq4⟩, hq5⟩, -⟩ := hnd''
        have e1 : brAt K H L (p, Sum.inl b) = (l₁.map (placedPoint K)).prod *
            ((head K p a * tail K p b - tail K p b * head K p a) *
              ((m₁.map (placedPoint K)).prod *
                (head K q b * (m₂.map (placedPoint K)).prod))) := by
          unfold brAt
          rw [hsp]
          simp only [List.map_append, List.map_cons, List.prod_append, List.prod_cons,
            hid _ _ hp1, hid _ _ hp2, hid _ _ hp3, if_neg hne'.symm, if_true]
          rw [← hb1]
          rfl
        have e2 : brAt K H L (q, Sum.inr b) = (l₁.map (placedPoint K)).prod * (tail K p b *
            ((m₁.map (placedPoint K)).prod *
              ((head K q a * head K q b - head K q b * head K q a) *
              (m₂.map (placedPoint K)).prod))) := by
          unfold brAt
          rw [hsp]
          simp only [List.map_append, List.map_cons, List.prod_append, List.prod_cons,
            hid _ _ hq3, hid _ _ hq4, hid _ _ hq5, if_neg hne', if_true]
          rw [← hb2]
          rfl
        rw [e1, e2]
        have h := cls_fourT (P * (l₁.map (placedPoint K)).prod) ((m₁.map (placedPoint K)).prod)
          ((m₂.map (placedPoint K)).prod * R) p q hab
        simpa only [mul_assoc] using h
    rcases x with b | b
    · exact key i i₂ b hzL hyL (hne b hx)
    · rw [add_comm]
      exact key i₂ i b hyL hzL (hne b hx')
  · intro _
    simp only [hy, Option.getD_some]
    intro e
    rw [e] at hy2
    rcases x with b | b <;> simp at hy2
  · simp only [hy, Option.getD_some]
    exact List.mem_toFinset.2 hyL
  · simp only [hy, Option.getD_some]
    obtain ⟨i₂, x₂⟩ := y
    simp only at hy2
    subst hy2
    have hxx : Sum.elim Sum.inr Sum.inl (Sum.elim Sum.inr Sum.inl x : Letter) = x := by
      rcases x with b | b <;> rfl
    obtain ⟨y', hy'⟩ : ∃ y', L.find? (fun y' => decide (y'.2 = x)) = some y' :=
      Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨_, hzL, by simp⟩)
    simp only [hxx, hy', Option.getD_some]
    have e1 : y'.2 = x := by simpa using List.find?_some hy'
    have e2 : L.map Prod.snd = letters w := by
      rw [hL]
      unfold placedList letters ArrowWord.ends
      rw [List.map_flatMap]
      exact List.flatMap_congr fun j _ => by rw [List.map_map]; exact List.map_id _
    exact List.inj_on_of_nodup_map (e2 ▸ hw.1) (List.mem_of_find?_eq_some hy') hzL e1

end StrandWords

namespace ArrowAlgebra

open StrandWords

variable (K : Type*) [Field K] {k n : ℕ}

/-- **Head invariance** (Remark 3.14 of the source): the sum of the arrows from a strand `q` to
the strands of an injection `f`, `q` not among them, commutes with every diagram on these
strands. -/
theorem commute_sum_arrow_placeHom (f : Fin k → Fin n) (hf : Function.Injective f) {q : Fin n}
    (hq : ∀ j, f j ≠ q) (x : ArrowAlgebra K k) :
    Commute (∑ j, of K (StrandDiagram.arrow q (f j))) (placeHom K f hf x) := by
  induction x using induction_of with
  | h0 => rw [map_zero]; exact Commute.zero_right _
  | hadd a b ha hb => rw [map_add]; exact ha.add_right hb
  | hof c D =>
    rw [map_smul]
    refine Commute.smul_right ?_ c
    rw [placeHom_of]
    set E := D.reword (collect f) with hE
    set w : Words n := fun i => FreeMonoid.ofList (E.1 i) with hwdef
    have hw : Complete w := by
      refine ⟨E.2.nodup, fun b => ?_⟩
      change Sum.inl b ∈ ArrowWord.ends E.1 ↔ Sum.inr b ∈ ArrowWord.ends E.1
      rw [E.2.mem_ends, E.2.mem_ends]
      rfl
    have hd : Sum.inl E.degree ∉ letters w := fun h => by
      have := (E.2.mem_ends (Sum.inl E.degree)).1 h
      exact lt_irrefl _ this
    have hEval : E.1 = fun p => (collect f p).flatMap D.1 := reword_val (isRewiring_collect f) D
    have hJ : ∀ i, toLists w i ≠ [] → i ∈ Finset.univ.image f := by
      intro i hi
      by_contra h
      refine hi ?_
      change E.1 i = []
      rw [hEval]
      change (collect f i).flatMap D.1 = []
      rw [collect_of_notMem fun j e => h (Finset.mem_image.2 ⟨j, Finset.mem_univ _, e⟩)]
      rfl
    have hwq : toLists w q = [] := by
      by_contra h
      obtain ⟨j, -, e⟩ := Finset.mem_image.1 (hJ q h)
      exact hq j e
    have hqw : point q (Sum.inl E.degree) * w = w * point q (Sum.inl E.degree) := by
      funext i
      by_cases hi : i = q
      · subst hi
        have : w i = 1 := FreeMonoid.toList.injective hwq
        rw [Pi.mul_apply, Pi.mul_apply, this, one_mul, mul_one]
      · rw [Pi.mul_apply, Pi.mul_apply, point, Pi.mulSingle_eq_of_ne hi, one_mul, mul_one]
    have harrow : ∀ j, (of K (StrandDiagram.arrow q (f j)) * of K E =
          cls K (tail K q E.degree * head K (f j) E.degree * MonoidAlgebra.single w 1)) ∧
        of K E * of K (StrandDiagram.arrow q (f j)) =
          cls K (tail K q E.degree * MonoidAlgebra.single w 1 * head K (f j) E.degree) := by
      intro j
      set p : Words n := point q (Sum.inl E.degree) * point (f j) (Sum.inr E.degree) with hp
      have hl : (letters p).Perm [Sum.inl E.degree, Sum.inr E.degree] := by
        refine (letters_mul_perm _ _).trans ?_
        rw [letters_point, letters_point]
        rfl
      have hpc : Complete p := by
        refine ⟨hl.nodup_iff.2 (by simp), fun b => ?_⟩
        rw [hl.mem_iff, hl.mem_iff]
        simp
      have hren : ArrowWord.rename (fun _ => 0) (toLists p) = fun i =>
          (if i = q then [Sum.inl 0] else []) ++ if i = f j then [Sum.inr 0] else [] := by
        funext i
        have h0 : toLists p i = (if i = q then [Sum.inl E.degree] else []) ++
            if i = f j then [Sum.inr E.degree] else [] := by
          change FreeMonoid.toList ((point q (Sum.inl E.degree) * point (f j) (Sum.inr E.degree)) i)
            = _
          unfold point
          rw [Pi.mul_apply, FreeMonoid.toList_mul]
          congr 1
          · by_cases hi : i = q
            · subst hi; simp
            · simp [hi]
          · by_cases hi : i = f j
            · subst hi; simp
            · simp [hi]
        unfold ArrowWord.rename
        rw [h0]
        by_cases h1 : i = q <;> by_cases h2 : i = f j <;> simp [h1, h2, hq j, Ne.symm (hq j)]
      have hcls : wordClass K p = of K (StrandDiagram.arrow q (f j)) := by
        refine (wordClass_eq_of_rename K hpc (fun _ => 0) ?_).trans (congrArg (of K) ?_)
        · refine (ArrowWord.isValid_of_perm (d := 1) ?_).2
          rw [letters_rename]
          exact (hl.map _).trans (List.Perm.refl _)
        · unfold StrandDiagram.arrow
          rw [hren]
      have hdis : ∀ b, Sum.inl b ∈ letters p → Sum.inl b ∉ letters w := by
        intro b hb
        rw [hl.mem_iff] at hb
        simp only [List.mem_cons, Sum.inl.injEq, reduceCtorEq, List.not_mem_nil, or_false] at hb
        exact hb ▸ hd
      have hdis' : ∀ b, Sum.inl b ∈ letters w → Sum.inl b ∉ letters p := fun b hb hb' =>
        hdis b hb' hb
      rw [← hcls, ← wordClass_diagram K E, ← wordClass_mul K hpc hw hdis,
        ← wordClass_mul K hw hpc hdis', hp]
      unfold head tail
      simp only [MonoidAlgebra.single_mul_single, mul_one, cls_single, one_smul]
      exact ⟨trivial, by rw [← mul_assoc, hqw]⟩
    unfold Commute SemiconjBy
    rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_congr rfl fun j _ => (harrow j).1,
      Finset.sum_congr rfl fun j _ => (harrow j).2, ← map_sum, ← map_sum,
      ← sub_eq_zero, ← map_sub]
    have h := cls_commutator_heads K hw hd (Finset.univ.image f) hJ (tail K q E.degree) 1
    rw [Finset.sum_image hf.injOn, mul_one, mul_sub, Finset.sum_mul, Finset.mul_sum,
      Finset.mul_sum, Finset.mul_sum] at h
    simpa only [mul_assoc] using h

end ArrowAlgebra

end WFoamB
