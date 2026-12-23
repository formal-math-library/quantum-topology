import Canon.Other.Proofs.FiniteType.ChordOperations
import Canon.Other.Proofs.FiniteType.ConnectSumAt
import Canon.Other.Proofs.Lemmas.FiniteType.Chord.Series
import Canon.Other.Proofs.Lemmas.FiniteType.Gluing.CapSlide

/-!
# Blocks at cups and caps slide round their circles

A diagram on the two strands of a cup or of a cap, glued, is a block spliced into the circle
through these strands. Since the place of a block does not matter, such a block may be moved from
a cap to any cup of the same circle.

## Main results

* `Canon.FiniteType.ChordSeries.glue_component_extendStrands_mul`: a series at a cap moved to a
  cup of its circle.
-/

noncomputable section

namespace Canon.FiniteType

open ChordWord

attribute [local instance 2000] instBEqOfDecidableEq

variable {α β : Type*} [DecidableEq α] [DecidableEq β] {R : Type*} [CommRing R]
  {m k n i j : ℕ} {p : Fin k → List (Fin m × Bool)}

namespace Gluing

omit [DecidableEq α] [DecidableEq β] in
/-- Lengths add, so signs multiply. -/
theorem glueSign_append (v v' : (Skeleton.strands m).Component → List α) :
    glueSign p (fun c => v c ++ v' c) = glueSign p v * glueSign p v' := by
  simp only [glueSign, ← Finset.prod_mul_distrib, ← List.prod_map_mul]
  refine Finset.prod_congr rfl fun c _ => congrArg _ (List.map_congr_left fun x _ => ?_)
  split_ifs <;> simp [pow_add]

omit [DecidableEq α] [DecidableEq β] in
theorem glueSign_map (f : α → β) (v : (Skeleton.strands m).Component → List α) :
    glueSign p (fun c => (v c).map f) = glueSign p v := by
  simp [glueSign]

/-- The pieces of a gluing other than two that follow each other are on other strands. -/
theorem IsGluing.fst_ne_of_pair (hp : IsGluing p) {c : Fin k} {a b : Fin m × Bool}
    {Q : List (Fin m × Bool)} (hc : p c ~r a :: b :: Q) :
    a.1 ≠ b.1 ∧ (∀ y ∈ Q, y.1 ≠ a.1 ∧ y.1 ≠ b.1) ∧
      ∀ d, d ≠ c → ∀ y ∈ p d, y.1 ≠ a.1 ∧ y.1 ≠ b.1 := by
  have hnd : ((a :: b :: Q).map Prod.fst).Nodup :=
    (hc.perm.map Prod.fst).nodup_iff.1 (hp.nodup c)
  simp only [List.map_cons, List.nodup_cons, List.mem_cons, List.mem_map, not_or, not_exists,
    not_and] at hnd
  obtain ⟨⟨hne, haQ⟩, hbQ, -⟩ := hnd
  refine ⟨hne, fun y hy => ⟨haQ y hy, hbQ y hy⟩, fun d hd y hy => ?_⟩
  have key : ∀ t, t ∈ p c → y.1 ≠ t.1 := fun t ht he => by
    have h1 := List.count_pos_iff.2 (List.mem_map_of_mem (f := Prod.fst) hy)
    have h2 := List.count_pos_iff.2 (List.mem_map_of_mem (f := Prod.fst) ht)
    have h3 := Finset.sum_le_sum_of_subset (f := fun e => ((p e).map Prod.fst).count t.1)
      (Finset.subset_univ {d, c})
    rw [Finset.sum_pair hd, hp] at h3
    rw [he] at h1
    omega
  exact ⟨key a (hc.mem_iff.2 List.mem_cons_self),
    key b (hc.mem_iff.2 (List.mem_cons_of_mem _ List.mem_cons_self))⟩

omit [DecidableEq α] in
/-- The sign of words on two strands that follow each other on a circle. -/
theorem glueSign_pair (hp : IsGluing p) {c : Fin k} {a b : Fin m × Bool}
    {Q : List (Fin m × Bool)} (hc : p c ~r a :: b :: Q)
    (v : (Skeleton.strands m).Component → List α)
    (hv : ∀ s, s ≠ a.1 → s ≠ b.1 → v (.inr s) = []) :
    glueSign p v = (if a.2 then 1 else (-1) ^ (v (.inr a.1)).length) *
      (if b.2 then 1 else (-1) ^ (v (.inr b.1)).length) := by
  obtain ⟨-, hQ, hd⟩ := hp.fst_ne_of_pair hc
  have one : ∀ y : Fin m × Bool, (y.1 ≠ a.1 ∧ y.1 ≠ b.1) →
      (if y.2 then (1 : ℤ) else (-1) ^ (v (.inr y.1)).length) = 1 := fun y hy => by
    simp [hv _ hy.1 hy.2]
  rw [glueSign, Finset.prod_eq_single c (fun d _ hdc => List.prod_eq_one fun z hz => by
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hz
      exact one y (hd d hdc y hy)) (fun h => absurd (Finset.mem_univ c) h),
    (hc.perm.map _).prod_eq]
  simp only [List.map_cons, List.prod_cons]
  rw [List.prod_eq_one (l := Q.map _) fun z hz => by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hz
    exact one y (hQ y hy), mul_one]

omit [DecidableEq α] [DecidableEq β] in
/-- Words added on two strands that follow each other, next to the turn between them, make a
block on their circle. -/
theorem sameOrder_glueWord_splice (hp : IsGluing p) {c : Fin k} {a b : Fin m × Bool}
    {Q : List (Fin m × Bool)} (hc : p c ~r a :: b :: Q)
    (v : (Skeleton.strands m).Component → List α) (z : (Skeleton.strands m).Component → List β)
    (V : (Skeleton.strands m).Component → List (α ⊕ β))
    (hV : ∀ s, s ≠ a.1 → s ≠ b.1 → V (.inr s) = (v (.inr s)).map .inl)
    (ha : piece V a = (piece v a).map .inl ++ (piece z a).map .inr)
    (hb : piece V b = (piece z b).map .inr ++ (piece v b).map .inl)
    (d : (Skeleton.circles k).Component) :
    (Skeleton.circles k).SameOrder d (glueWord p V d)
      (spliceWord (X := Skeleton.circles k) (.inl c)
        (Function.update (glueWord p v) (.inl c) (piece v b ++ Q.flatMap (piece v) ++ piece v a))
        (piece z a ++ piece z b) d) := by
  obtain ⟨-, hQ, hd⟩ := hp.fst_ne_of_pair hc
  have other : ∀ y : Fin m × Bool, (y.1 ≠ a.1 ∧ y.1 ≠ b.1) →
      piece V y = (piece v y).map .inl := fun y hy => by
    simp only [piece, hV _ hy.1 hy.2]
    split_ifs <;> simp
  rcases d with d | d
  swap; · exact d.elim0
  by_cases hdc : d = c
  · subst hdc
    show glueWord p V (.inl d) ~r _
    rw [spliceWord, if_pos rfl, Function.update_self]
    refine (isRotated_flatMap hc _).trans ?_
    rw [List.flatMap_cons, List.flatMap_cons, ha, hb,
      List.flatMap_congr fun y hy => other y (hQ y hy), ← List.map_flatMap]
    simp only [List.map_append]
    obtain ⟨A, hA⟩ : ∃ A, A = (piece v a).map Sum.inl ++ (piece z a).map Sum.inr ++
      (piece z b).map (Sum.inr : β → α ⊕ β) := ⟨_, rfl⟩
    convert List.isRotated_append (l := A)
      (l' := (piece v b).map Sum.inl ++ (Q.flatMap (piece v)).map Sum.inl) using 1 <;>
      simp [hA, List.append_assoc]
  · show glueWord p V (.inl d) ~r _
    rw [spliceWord, if_neg (by simpa using hdc), Function.update_of_ne (by simpa using hdc)]
    refine ⟨0, (List.rotate_zero _).trans ?_⟩
    simp only [glueWord, Sum.elim_inl, List.map_flatMap, List.map_nil, List.append_nil]
    exact List.flatMap_congr fun y hy => other y (hd d hdc y hy)

omit [DecidableEq α] in
/-- The circle through two strands that follow each other, begun after the first of them. -/
theorem sameOrder_update_glueWord {c : Fin k} {a b : Fin m × Bool} {Q : List (Fin m × Bool)}
    (hc : p c ~r a :: b :: Q) (v : (Skeleton.strands m).Component → List α)
    (d : (Skeleton.circles k).Component) :
    (Skeleton.circles k).SameOrder d
      (Function.update (glueWord p v) (.inl c) (piece v b ++ Q.flatMap (piece v) ++ piece v a) d)
      (glueWord p v d) := by
  rcases d with d | d
  swap; · exact d.elim0
  by_cases hdc : d = c
  · subst hdc
    rw [Function.update_self]
    show _ ~r (p d).flatMap (piece v)
    refine List.isRotated_append.trans (List.IsRotated.trans ?_ (isRotated_flatMap hc _).symm)
    simp only [List.flatMap_cons, List.IsRotated.refl]
  · rw [Function.update_of_ne (by simpa using hdc)]

/-- The gluing of two strands by one cup and one cap. -/
def bubble (_ : Fin 1) : List (Fin 2 × Bool) := [(0, false), (1, true)]

theorem isGluing_bubble : IsGluing bubble := by
  intro s
  fin_cases s <;> simp [bubble]

end Gluing

namespace FramedChordSpace

open Gluing

/-- A block with two rotated words is the same on every circle. -/
theorem classOf_splice_glueWord (hp : IsGluing p) (c : Fin k)
    (u : ChordWord (Skeleton.strands m) (Fin i)) (w : ChordWord (Skeleton.strands 2) (Fin j))
    (hn : i + j = n) {B : List (Fin j)} (hB : B ~r glueWord bubble w.word (.inl 0)) :
    classOf R n (spliceWord (X := Skeleton.circles k) (.inl c) (glueWord p u.word) B) =
      connectSumAt (.inl c) hn (classOf R i (glueWord p u.word))
        (classOf R j (glueWord bubble w.word)) := by
  let W : ChordWord (Skeleton.circles k) (Fin i) :=
    ⟨glueWord p u.word, fun a => by rw [count_glueWord hp, u.count_eq_two]⟩
  let V : ChordWord Skeleton.circle (Fin j) :=
    ⟨fun d => Sum.elim (fun _ => B) (fun e => e.elim0) d, fun a => by
      rw [← w.count_eq_two a, ← count_glueWord isGluing_bubble w.word a, Fintype.sum_sum_type,
        Fintype.sum_sum_type]
      simp [hB.perm.count_eq]⟩
  have hV : classOf R j (glueWord bubble w.word) = classOf R j V.word :=
    classOf_congr_order fun d => by
      rcases d with d | d
      · obtain rfl : d = 0 := Subsingleton.elim _ _
        exact hB.symm
      · exact d.elim0
  rw [hV, classOf_word_fin V, classOf_word_fin W, connectSumAt_mk]
  rfl

variable {ι : Fin 2 ↪ Fin m} {c : Fin k} {Q : List (Fin m × Bool)}

omit [DecidableEq α] in
/-- The words of a diagram on two strands that follow each other. -/
theorem extendWord_eq_nil (ι : Fin 2 ↪ Fin m)
    (w : (Skeleton.strands 2).Component → List α) (s : Fin m) (h₀ : s ≠ ι 0) (h₁ : s ≠ ι 1) :
    extendWord ι w (.inr s) = [] := by
  have h : ¬∃ t, ι t = s := by
    rintro ⟨t, rfl⟩
    fin_cases t
    exacts [h₀ rfl, h₁ rfl]
  simp [extendWord, Function.extend_apply' _ _ _ h]

omit [DecidableEq α] in
theorem extendWord_apply (ι : Fin 2 ↪ Fin m) (w : (Skeleton.strands 2).Component → List α)
    (t : Fin 2) : extendWord ι w (.inr (ι t)) = w (.inr t) :=
  by simp [extendWord, ι.injective.extend_apply]

/-- A block at a cup is spliced into its circle. -/
theorem glue_stack_cupBlock (hp : IsGluing p)
    (hc : p c ~r (ι 0, false) :: (ι 1, true) :: Q)
    (x : FramedChordSpace R (Skeleton.strands m) i)
    (y : FramedChordSpace R (Skeleton.strands 2) j) :
    glue hp (stack x (extendStrands ι y)) =
      connectSumAt (.inl c) rfl (glue hp x) (glue isGluing_bubble y) := by
  induction x using induction_on with
  | diagram D =>
    induction y using induction_on with
    | diagram E =>
      obtain ⟨u, rfl⟩ := ChordDiagram.mk_surjective D
      obtain ⟨w, rfl⟩ := ChordDiagram.mk_surjective E
      set z := extendWord ι w.word with hzdef
      have hz₀ : z (.inr (ι 0)) = w.word (.inr 0) := extendWord_apply ι w.word 0
      have hz₁ : z (.inr (ι 1)) = w.word (.inr 1) := extendWord_apply ι w.word 1
      have hz : ∀ a, ∑ d, (z d).count a = 2 := (w.extendStrands ι).count_eq_two
      set V : (Skeleton.strands m).Component → List (Fin i ⊕ Fin j) :=
        fun d => (z d).map .inr ++ (u.word d).map .inl with hVdef
      have e : extendStrands ι (ofDiagram R (.mk w)) = classOf R j z := by
        rw [extendStrands_ofDiagram]
        exact (classOf_word_fin (w.extendStrands ι)).symm
      have hV : ∀ b, ∑ d, (V d).count b = 2 := fun b => by
        rcases b with b | b
        · exact (Finset.sum_congr rfl fun d _ => (count_append_left Sum.inl_injective
            (fun _ _ => Sum.inr_ne_inl) _ _ _).2).trans (u.count_eq_two b)
        · exact (Finset.sum_congr rfl fun d _ => (count_append_left (Sum.inr_injective (α := Fin i))
            (fun _ _ => Sum.inl_ne_inr) _ _ _).1).trans (hz b)
      have hzn := extendWord_eq_nil ι w.word
      rw [e, ← classOf_word_fin u, ← classOf_word_fin w, stack_classOf u.count_eq_two hz,
        glue_classOf hp V (by simp) hV, glue_classOf hp _ (by simp) u.count_eq_two,
        glue_classOf isGluing_bubble _ (by simp) w.count_eq_two]
      simp only [glueClass, map_zsmul, LinearMap.smul_apply, smul_smul]
      refine congrArg₂ (· • ·) ?_ ?_
      · rw [hVdef, glueSign_append, glueSign_map, glueSign_map, glueSign_pair hp hc z hzn,
          glueSign_pair isGluing_bubble (c := 0) (.refl _) w.word (fun s h₀ h₁ => by
            fin_cases s <;> simp_all)]
        simp [hz₀]
      · rw [classOf_congr_order (sameOrder_glueWord_splice hp hc u.word z V
            (fun s h₀ h₁ => by
              simp [hVdef, show z (.inr s) = [] from hzn s h₀ h₁])
            (by simp [piece, hVdef]) (by simp [piece, hVdef])),
          classOf_splice_sameOrder _ (by simp) (fun a => (Finset.sum_congr rfl fun d _ =>
            (sameOrder_update_glueWord hc u.word d).perm.count_eq a).trans
              ((count_glueWord hp _ a).trans (u.count_eq_two a)))
            (fun a => ?_) (sameOrder_update_glueWord hc u.word)]
        · refine classOf_splice_glueWord hp c u w rfl ⟨0, (List.rotate_zero _).trans ?_⟩
          simp [glueWord, bubble, piece, hz₀, hz₁]
        · rw [show piece z (ι 0, false) ++ piece z (ι 1, true) =
              glueWord bubble w.word (.inl 0) by simp [glueWord, bubble, piece, hz₀, hz₁]]
          have h := (count_glueWord isGluing_bubble w.word a).trans (w.count_eq_two a)
          simpa [Fintype.sum_sum_type] using h
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | smul r a ha => simp only [map_smul, ha]
  | zero => simp
  | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  | smul r a ha => simp only [map_smul, LinearMap.smul_apply, ha]

/-- A block at a cap is spliced into its circle. -/
theorem glue_capBlock_stack (hp : IsGluing p)
    (hc : p c ~r (ι 1, true) :: (ι 0, false) :: Q)
    (x : FramedChordSpace R (Skeleton.strands m) i)
    (y : FramedChordSpace R (Skeleton.strands 2) j) :
    glue hp (stack (extendStrands ι y) x) =
      connectSumAt (.inl c) (add_comm i j) (glue hp x) (glue isGluing_bubble y) := by
  induction x using induction_on with
  | diagram D =>
    induction y using induction_on with
    | diagram E =>
      obtain ⟨u, rfl⟩ := ChordDiagram.mk_surjective D
      obtain ⟨w, rfl⟩ := ChordDiagram.mk_surjective E
      set z := extendWord ι w.word with hzdef
      have hz₀ : z (.inr (ι 0)) = w.word (.inr 0) := extendWord_apply ι w.word 0
      have hz₁ : z (.inr (ι 1)) = w.word (.inr 1) := extendWord_apply ι w.word 1
      have hz : ∀ a, ∑ d, (z d).count a = 2 := (w.extendStrands ι).count_eq_two
      set V : (Skeleton.strands m).Component → List (Fin i ⊕ Fin j) :=
        fun d => (u.word d).map .inl ++ (z d).map .inr with hVdef
      set V' : (Skeleton.strands m).Component → List (Fin j ⊕ Fin i) :=
        fun d => (u.word d).map .inr ++ (z d).map .inl with hV'def
      have e : extendStrands ι (ofDiagram R (.mk w)) = classOf R j z := by
        rw [extendStrands_ofDiagram]
        exact (classOf_word_fin (w.extendStrands ι)).symm
      have hV : ∀ b, ∑ d, (V' d).count b = 2 := fun b => by
        rcases b with b | b
        · exact (Finset.sum_congr rfl fun d _ => (count_append_left Sum.inl_injective
            (fun _ _ => Sum.inr_ne_inl) _ _ _).2).trans (hz b)
        · exact (Finset.sum_congr rfl fun d _ => (count_append_left (Sum.inr_injective (α := Fin j))
            (fun _ _ => Sum.inl_ne_inr) _ _ _).1).trans (u.count_eq_two b)
      have hzn : ∀ s, s ≠ ι 1 → s ≠ ι 0 → z (.inr s) = [] :=
        fun s h₁ h₀ => extendWord_eq_nil ι w.word s h₀ h₁
      have hmap : (fun d => (V d).map (Equiv.sumComm (Fin i) (Fin j))) = V' := by
        funext d
        simp [hVdef, hV'def, Function.comp_def]
      rw [e, ← classOf_word_fin u, ← classOf_word_fin w, stack_classOf hz u.count_eq_two,
        glue_classOf hp V' (by simp) hV, ← hmap, glueClass_map,
        glue_classOf hp _ (by simp) u.count_eq_two,
        glue_classOf isGluing_bubble _ (by simp) w.count_eq_two]
      simp only [glueClass, map_zsmul, LinearMap.smul_apply, smul_smul]
      refine congrArg₂ (· • ·) ?_ ?_
      · rw [hVdef, glueSign_append, glueSign_map, glueSign_map, glueSign_pair hp hc z hzn,
          glueSign_pair isGluing_bubble (c := 0) (.refl _) w.word (fun s h₀ h₁ => by
            fin_cases s <;> simp_all)]
        simp [hz₀, mul_comm]
      · rw [classOf_congr_order (sameOrder_glueWord_splice hp hc u.word z V
            (fun s h₁ h₀ => by simp [hVdef, show z (.inr s) = [] from hzn s h₁ h₀])
            (by simp [piece, hVdef]) (by simp [piece, hVdef])),
          classOf_splice_sameOrder _ (by simp [add_comm]) (fun a => (Finset.sum_congr rfl fun d _ =>
            (sameOrder_update_glueWord hc u.word d).perm.count_eq a).trans
              ((count_glueWord hp _ a).trans (u.count_eq_two a)))
            (fun a => ?_) (sameOrder_update_glueWord hc u.word)]
        · refine classOf_splice_glueWord hp c u w (add_comm i j) ?_
          simp only [glueWord, bubble, piece, hz₀, hz₁, Sum.elim_inl,
            List.flatMap_cons, List.flatMap_nil, List.append_nil, if_true, Bool.false_eq_true,
            if_false]
          exact List.isRotated_append
        · have h := (count_glueWord isGluing_bubble w.word a).trans (w.count_eq_two a)
          simpa [Fintype.sum_sum_type, glueWord, bubble, piece, hz₀, hz₁,
            add_comm] using h
    | zero => simp
    | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
    | smul r a ha => simp only [map_smul, LinearMap.smul_apply, ha]
  | zero => simp
  | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  | smul r a ha => simp only [map_smul, LinearMap.smul_apply, ha]

theorem glue_degreeCast (hp : IsGluing p) (h : i = j)
    (x : FramedChordSpace R (Skeleton.strands m) i) :
    glue hp (degreeCast h x) = degreeCast h (glue hp x) := by
  subst h
  rfl

theorem degreeCast_connectSumAt {X : Skeleton} (d : X.Component) {n n' : ℕ} (h : i + j = n)
    (h' : n = n') (x : FramedChordSpace R X i) (y : FramedChordSpace R Skeleton.circle j) :
    degreeCast h' (connectSumAt d h x y) = connectSumAt d (h.trans h') x y := by
  subst h'
  rfl

end FramedChordSpace

namespace ChordSeries

open Gluing FramedChordSpace

/-- The part of a product is the sum of the stacks of the parts. -/
theorem component_mul_eq_sum (x y : ChordSeries R m) (n : ℕ) :
    component R m n (x * y) = ∑ q ∈ (Finset.antidiagonal n).attach,
      degreeCast (Finset.mem_antidiagonal.1 q.2)
        (stack (component R m q.1.1 x) (component R m q.1.2 y)) := by
  rw [component, LinearMap.comp_apply, GradedCompletion.component_mul, map_sum,
    ← Finset.sum_attach (Finset.antidiagonal n)]
  refine Finset.sum_congr rfl fun ⟨q, hq⟩ _ => ?_
  obtain rfl : q.1 + q.2 = n := Finset.mem_antidiagonal.1 hq
  rw [← lof_component, ← lof_component,
    show DirectSum.lof R ℕ _ q.1 (component R m q.1 x) *
        DirectSum.lof R ℕ _ q.2 (component R m q.2 y) =
      DirectSum.lof R ℕ (FramedChordSpace R (Skeleton.strands m)) (q.1 + q.2)
        (stack (component R m q.1 x) (component R m q.2 y)) from DirectSum.of_mul_of _ _,
    DirectSum.component.lof_self]
  rfl

/-- A series on the strands of a cap may be moved to a cup of the same circle. -/
theorem glue_component_extendStrands_mul (hp : IsGluing p) {c : Fin k} {ι κ : Fin 2 ↪ Fin m}
    {Q Q' : List (Fin m × Bool)} (hcap : p c ~r (ι 1, true) :: (ι 0, false) :: Q)
    (hcup : p c ~r (κ 0, false) :: (κ 1, true) :: Q') (z : ChordSeries R 2)
    (x : ChordSeries R m) (n : ℕ) :
    glue hp (component R m n (extendStrands ι z * x)) =
      glue hp (component R m n (x * extendStrands κ z)) := by
  rw [component_mul_eq_sum, component_mul_eq_sum, map_sum, map_sum]
  refine Finset.sum_bij (fun q _ => ⟨q.1.swap, Finset.mem_antidiagonal.2
      ((add_comm _ _).trans (Finset.mem_antidiagonal.1 q.2))⟩)
    (fun q _ => Finset.mem_attach _ _) (fun q _ q' _ h => ?_)
    (fun q _ => ⟨⟨q.1.swap, Finset.mem_antidiagonal.2 ((add_comm _ _).trans
        (Finset.mem_antidiagonal.1 q.2))⟩, Finset.mem_attach _ _, ?_⟩)
    fun q _ => ?_
  · exact Subtype.ext (Prod.swap_injective (congrArg Subtype.val h))
  · exact Subtype.ext q.1.swap_swap
  · simp only [Prod.fst_swap, Prod.snd_swap, glue_degreeCast, component_extendStrands]
    rw [glue_capBlock_stack hp hcap, glue_stack_cupBlock hp hcup, degreeCast_connectSumAt,
      degreeCast_connectSumAt]

end ChordSeries

end Canon.FiniteType
