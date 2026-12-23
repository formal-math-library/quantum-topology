import Canon.Lemmas.WFoam.Structure.Generators
import Canon.Lemmas.WFoam.StrandMap.Reword

/-!
# Gluing a strand on top of another one

The last of `n + 1` strands is glued on top of the strand `p`. When the last strand carries a
single leg of a tree or a wheel, the glued class is again a sum of trees and wheels: a head
glued above the tails of `p` is the root of a tree, a tail glued above other tails is a tail,
and a tail glued above the root of a tree on `p` gives the tree plus the wheel cut at this
tail.

## Main results

* `WFoamB.StrandWords.glue`: the rewiring that glues the last strand on top of the strand `p`.
* `WFoamB.StrandWords.reword_glue_placeHom_mul`: it is multiplicative when the lower factor does
  not meet the last strand.
* `WFoamB.StrandWords.reword_glue_mem_connected`: it sends connected classes with one leg on the
  last strand to connected classes.
-/

namespace WFoamB

namespace StrandWords

variable {n m : ℕ} {K : Type*} [Field K]

/-- The tuple of words rewired along a family of lists of strands. -/
def rewordWords (g : Fin m → List (Fin n)) (w : Words n) : Words m :=
  fun k => FreeMonoid.ofList ((g k).flatMap (toLists w))

theorem letters_rewordWords {g : Fin m → List (Fin n)} (hg : IsRewiring g) (w : Words n) :
    (letters (rewordWords g w)).Perm (letters w) :=
  ArrowWord.ends_reword_perm hg (toLists w)

theorem reword_wordClass {g : Fin m → List (Fin n)} (hg : IsRewiring g) (w : Words n) :
    ArrowAlgebra.reword K g hg (wordClass K w) = wordClass K (rewordWords g w) := by
  by_cases hc : Complete w
  swap
  · have hc' : ¬Complete (rewordWords g w) := fun h =>
      hc ((complete_iff_of_perm (letters_rewordWords hg w)).1 h)
    rw [wordClass_of_not_complete K hc, map_zero, wordClass_of_not_complete K hc']
  have hc' := (complete_iff_of_perm (letters_rewordWords hg w)).2 hc
  have hv := isValid_number hc
  have hval : ArrowWord.rename (number w) (toLists (rewordWords g w)) =
      fun k => (g k).flatMap (ArrowWord.rename (number w) (toLists w)) := by
    funext k
    exact List.map_flatMap
  rw [wordClass, if_pos hc, ArrowAlgebra.reword_of,
    wordClass_eq_of_rename K hc' (number w) (by
      rw [hval]; exact (ArrowWord.isValid_reword hg hv).2), hval]
  refine congrArg (ArrowAlgebra.of K) (Subtype.ext ?_)
  rw [StrandDiagram.reword_val hg, StrandDiagram.ofWord_val hv,
    StrandDiagram.ofWord_val (ArrowWord.isValid_reword hg hv).2]

variable (K) in
/-- The linear map on the algebras of tuples of words given by a rewiring. -/
noncomputable def rewordLin (g : Fin m → List (Fin n)) : WordAlg K n →ₗ[K] WordAlg K m :=
  MonoidAlgebra.mapDomainLinearMap K K (rewordWords g)

theorem reword_cls {g : Fin m → List (Fin n)} (hg : IsRewiring g) (x : WordAlg K n) :
    ArrowAlgebra.reword K g hg (cls K x) = cls K (rewordLin K g x) := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single w c =>
    rw [cls_single, map_smul, reword_wordClass, rewordLin,
      MonoidAlgebra.mapDomainLinearMap_single, cls_single]

/-- The last strand is glued on top of the strand `p`. -/
def glue (p : Fin n) (k : Fin n) : List (Fin (n + 1)) :=
  if k = p then [k.castSucc, Fin.last n] else [k.castSucc]

theorem isRewiring_glue (p : Fin n) : IsRewiring (glue p) := by
  refine (List.perm_ext_iff_of_nodup ?_ (List.nodup_finRange _)).2 fun j =>
    ⟨fun _ => List.mem_finRange j, fun _ => ?_⟩
  · rw [List.nodup_flatMap]
    refine ⟨fun k _ => ?_, (List.nodup_finRange n).imp ?_⟩
    · unfold glue
      split_ifs <;> simp [(Fin.castSucc_lt_last k).ne]
    · intro a b hab x ha hb
      unfold glue at ha hb
      rcases Fin.eq_castSucc_or_eq_last x with ⟨y, rfl⟩ | rfl
      · have h1 : y = a := by split_ifs at ha <;> simpa [(Fin.castSucc_lt_last y).ne] using ha
        have h2 : y = b := by split_ifs at hb <;> simpa [(Fin.castSucc_lt_last y).ne] using hb
        exact hab (h1.symm.trans h2)
      · split_ifs at ha with h1
        · split_ifs at hb with h2
          · exact hab (h1.trans h2.symm)
          · simp [(Fin.castSucc_lt_last b).ne'] at hb
        · simp [(Fin.castSucc_lt_last a).ne'] at ha
  · rcases Fin.eq_castSucc_or_eq_last j with ⟨y, rfl⟩ | rfl
    · exact List.mem_flatMap.2 ⟨y, List.mem_finRange _, by unfold glue; split_ifs <;> simp⟩
    · exact List.mem_flatMap.2 ⟨p, List.mem_finRange _, by simp [glue]⟩

/-- The strand of the glued diagram that carries a strand of the diagram. -/
def glueStrand (p : Fin n) (j : Fin (n + 1)) : Fin n :=
  if h : j = Fin.last n then p else j.castPred h

theorem glueStrand_castSucc (p k : Fin n) : glueStrand p k.castSucc = k := by
  unfold glueStrand
  rw [dif_neg (Fin.castSucc_lt_last k).ne, Fin.castPred_castSucc]

theorem glueStrand_last (p : Fin n) : glueStrand p (Fin.last n) = p := dif_pos rfl

theorem castSucc_glueStrand (p : Fin n) {j : Fin (n + 1)} (hj : j ≠ Fin.last n) :
    (glueStrand p j).castSucc = j := by
  unfold glueStrand
  rw [dif_neg hj, Fin.castSucc_castPred]

theorem rewordWords_glue_apply (p : Fin n) (w : Words (n + 1)) (k : Fin n) :
    rewordWords (glue p) w k =
      if k = p then w k.castSucc * w (Fin.last n) else w k.castSucc := by
  apply FreeMonoid.toList.injective
  change (glue p k).flatMap (toLists w) = _
  unfold glue
  split_ifs <;> simp [toLists, FreeMonoid.toList_mul]

theorem rewordWords_glue_point (p : Fin n) (j : Fin (n + 1)) (x : Letter) :
    rewordWords (glue p) (point j x) = point (glueStrand p j) x := by
  funext k
  rw [rewordWords_glue_apply]
  unfold point
  rcases Fin.eq_castSucc_or_eq_last j with ⟨i, rfl⟩ | rfl
  · rw [glueStrand_castSucc, Pi.mulSingle_eq_of_ne (Fin.castSucc_lt_last i).ne', mul_one, ite_self]
    by_cases h : k = i
    · subst h
      rw [Pi.mulSingle_eq_same, Pi.mulSingle_eq_same]
    · rw [Pi.mulSingle_eq_of_ne h,
        Pi.mulSingle_eq_of_ne fun e => h (Fin.castSucc_injective n e)]
  · rw [glueStrand_last, Pi.mulSingle_eq_of_ne (Fin.castSucc_lt_last k).ne, one_mul,
      Pi.mulSingle_eq_same]
    by_cases h : k = p
    · subst h
      rw [if_pos rfl, Pi.mulSingle_eq_same]
    · rw [if_neg h, Pi.mulSingle_eq_of_ne h]

theorem rewordWords_glue_mul (p : Fin n) {w : Words (n + 1)} (hw : w (Fin.last n) = 1)
    (w' : Words (n + 1)) :
    rewordWords (glue p) (w * w') = rewordWords (glue p) w * rewordWords (glue p) w' := by
  funext k
  rw [Pi.mul_apply, rewordWords_glue_apply, rewordWords_glue_apply, rewordWords_glue_apply]
  by_cases h : k = p
  · simp only [if_pos h, Pi.mul_apply, hw, one_mul, mul_one, mul_assoc]
  · simp only [if_neg h, Pi.mul_apply]

/-- The combinations of tuples of words without letters on the last strand. -/
noncomputable def lastFree (K : Type*) [Field K] (n : ℕ) : Submodule K (WordAlg K (n + 1)) :=
  Submodule.span K {x | ∃ w : Words (n + 1), w (Fin.last n) = 1 ∧ x = MonoidAlgebra.single w 1}

theorem mul_mem_lastFree {x y : WordAlg K (n + 1)} (hx : x ∈ lastFree K n)
    (hy : y ∈ lastFree K n) : x * y ∈ lastFree K n := by
  have h : lastFree K n * lastFree K n ≤ lastFree K n := by
    unfold lastFree
    rw [Submodule.span_mul_span]
    refine Submodule.span_mono ?_
    rintro _ ⟨_, ⟨w, hw, rfl⟩, _, ⟨w', hw', rfl⟩, rfl⟩
    exact ⟨w * w', by rw [Pi.mul_apply, hw, hw', one_mul], by
      simp [MonoidAlgebra.single_mul_single]⟩
  exact h (Submodule.mul_mem_mul hx hy)

theorem one_mem_lastFree : (1 : WordAlg K (n + 1)) ∈ lastFree K n :=
  Submodule.subset_span ⟨1, rfl, rfl⟩

theorem point_last_eq_one {i : Fin (n + 1)} (h : i ≠ Fin.last n) (x : Letter) :
    point i x (Fin.last n) = 1 :=
  Pi.mulSingle_eq_of_ne (Ne.symm h) _

theorem tail_mem_lastFree {i : Fin (n + 1)} (h : i ≠ Fin.last n) (a : ℕ) :
    tail K i a ∈ lastFree K n :=
  Submodule.subset_span ⟨_, point_last_eq_one h _, rfl⟩

theorem heads_mem_lastFree {i : Fin (n + 1)} (h : i ≠ Fin.last n) (X : HeadAlg K) :
    heads K i X ∈ lastFree K n := by
  induction X using MonoidAlgebra.induction_linear with
  | zero => simp
  | add X Y hX hY => rw [map_add]; exact Submodule.add_mem _ hX hY
  | single w c =>
    rw [heads_single, ← mul_one c, ← MonoidAlgebra.smul_single']
    refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ?_, rfl⟩)
    induction w using FreeMonoid.inductionOn' with
    | one => rw [map_one]; rfl
    | of_mul a w ih =>
      rw [map_mul, Pi.mul_apply, FreeMonoid.lift_eval_of, ih, point_last_eq_one h, one_mul]

theorem tailProd_mem_lastFree (c : ℕ → Fin (n + 1)) {l : List ℕ}
    (h : ∀ b ∈ l, c b ≠ Fin.last n) : tailProd K c l ∈ lastFree K n := by
  induction l with
  | nil => exact one_mem_lastFree
  | cons a l ih =>
    rw [tailProd_cons]
    exact mul_mem_lastFree (tail_mem_lastFree (h a (List.mem_cons_self ..)) a)
      (ih fun b hb => h b (List.mem_cons_of_mem _ hb))

theorem rewordLin_glue_mul (p : Fin n) {x : WordAlg K (n + 1)} (hx : x ∈ lastFree K n)
    (y : WordAlg K (n + 1)) :
    rewordLin K (glue p) (x * y) = rewordLin K (glue p) x * rewordLin K (glue p) y := by
  induction hx using Submodule.span_induction with
  | zero => simp
  | add x x' _ _ h h' => rw [add_mul, map_add, map_add, h, h', add_mul]
  | smul c x _ h => rw [smul_mul_assoc, map_smul, map_smul, h, smul_mul_assoc]
  | mem x hx =>
    obtain ⟨w, hw, rfl⟩ := hx
    induction y using MonoidAlgebra.induction_linear with
    | zero => simp
    | add y y' h h' => rw [mul_add, map_add, map_add, h, h', mul_add]
    | single w' c =>
      simp only [rewordLin, MonoidAlgebra.single_mul_single,
        MonoidAlgebra.mapDomainLinearMap_single, rewordWords_glue_mul p hw]

theorem rewordLin_glue_tail (p : Fin n) (i : Fin (n + 1)) (a : ℕ) :
    rewordLin K (glue p) (tail K i a) = tail K (glueStrand p i) a := by
  unfold rewordLin tail
  rw [MonoidAlgebra.mapDomainLinearMap_single, rewordWords_glue_point]

theorem rewordLin_glue_one (p : Fin n) :
    rewordLin K (glue p) (1 : WordAlg K (n + 1)) = 1 := by
  rw [MonoidAlgebra.one_def, rewordLin, MonoidAlgebra.mapDomainLinearMap_single,
    MonoidAlgebra.one_def]
  congr 1
  funext k
  rw [rewordWords_glue_apply]
  split_ifs <;> simp

theorem rewordWords_glue_mul_same (p : Fin n) (i : Fin (n + 1)) (x : Letter) {w : Words (n + 1)}
    (hw : ∀ k, k ≠ i → w k = 1) :
    rewordWords (glue p) (point i x * w) =
      point (glueStrand p i) x * rewordWords (glue p) w := by
  rcases Fin.eq_castSucc_or_eq_last i with ⟨i', rfl⟩ | rfl
  · rw [rewordWords_glue_mul p (point_last_eq_one (Fin.castSucc_lt_last i').ne x),
      rewordWords_glue_point]
  · funext k
    rw [Pi.mul_apply, rewordWords_glue_apply, rewordWords_glue_apply, Pi.mul_apply, Pi.mul_apply,
      glueStrand_last, hw k.castSucc (Fin.castSucc_lt_last k).ne]
    unfold point
    rw [Pi.mulSingle_eq_of_ne (Fin.castSucc_lt_last k).ne, Pi.mulSingle_eq_same, one_mul, one_mul]
    by_cases h : k = p
    · subst h
      rw [if_pos rfl, if_pos rfl, Pi.mulSingle_eq_same, one_mul]
    · rw [if_neg h, if_neg h, Pi.mulSingle_eq_of_ne h, one_mul]

theorem lift_point_eq_one {i k : Fin n} (h : k ≠ i) (w : FreeMonoid ℕ) :
    FreeMonoid.lift (fun a => point i (Sum.inr a)) w k = 1 := by
  induction w using FreeMonoid.inductionOn' with
  | one => rw [map_one]; rfl
  | of_mul a w ih =>
    rw [map_mul, Pi.mul_apply, FreeMonoid.lift_eval_of, ih, mul_one]
    exact Pi.mulSingle_eq_of_ne h _

theorem rewordLin_glue_heads (p : Fin n) (i : Fin (n + 1)) (X : HeadAlg K) :
    rewordLin K (glue p) (heads K i X) = heads K (glueStrand p i) X := by
  induction X using MonoidAlgebra.induction_linear with
  | zero => simp
  | add X Y hX hY => simp only [map_add, hX, hY]
  | single w c =>
    rw [heads_single, heads_single, rewordLin, MonoidAlgebra.mapDomainLinearMap_single]
    congr 1
    induction w using FreeMonoid.inductionOn' with
    | one =>
      rw [map_one, map_one]
      funext k
      rw [rewordWords_glue_apply]
      split_ifs <;> simp
    | of_mul a w ih =>
      rw [map_mul, map_mul, FreeMonoid.lift_eval_of, FreeMonoid.lift_eval_of,
        rewordWords_glue_mul_same p i _ (fun k hk => lift_point_eq_one hk w), ih]

theorem rewordLin_glue_tail_mul_same (p : Fin n) (i : Fin (n + 1)) (a : ℕ) (X : HeadAlg K) :
    rewordLin K (glue p) (tail K i a * heads K i X) =
      tail K (glueStrand p i) a * heads K (glueStrand p i) X := by
  induction X using MonoidAlgebra.induction_linear with
  | zero => simp
  | add X Y hX hY => simp only [map_add, mul_add, hX, hY]
  | single w c =>
    rw [← rewordLin_glue_heads]
    simp only [tail, heads_single, rewordLin, MonoidAlgebra.single_mul_single,
      MonoidAlgebra.mapDomainLinearMap_single,
      rewordWords_glue_mul_same p i _ (fun k hk => lift_point_eq_one hk w)]

theorem rewordWords_glue_mul_self (p : Fin n) (x : Letter) {w : Words (n + 1)}
    (hw : ∀ k, k ≠ Fin.last n → w k = 1) :
    rewordWords (glue p) (w * point (Fin.last n) x) =
      rewordWords (glue p) w * point p x := by
  funext k
  rw [Pi.mul_apply, rewordWords_glue_apply, rewordWords_glue_apply, Pi.mul_apply, Pi.mul_apply,
    hw k.castSucc (Fin.castSucc_lt_last k).ne]
  unfold point
  rw [Pi.mulSingle_eq_of_ne (Fin.castSucc_lt_last k).ne, Pi.mulSingle_eq_same, one_mul, one_mul]
  by_cases h : k = p
  · subst h
    rw [if_pos rfl, if_pos rfl, Pi.mulSingle_eq_same, one_mul]
  · rw [if_neg h, if_neg h, Pi.mulSingle_eq_of_ne h, one_mul]

theorem rewordLin_glue_heads_mul_tail_last (p : Fin n) (X : HeadAlg K) (a : ℕ) :
    rewordLin K (glue p) (heads K (Fin.last n) X * tail K (Fin.last n) a) =
      heads K p X * tail K p a := by
  induction X using MonoidAlgebra.induction_linear with
  | zero => simp
  | add X Y hX hY => simp only [map_add, add_mul, hX, hY]
  | single w c =>
    have e := rewordLin_glue_heads (K := K) p (Fin.last n) (MonoidAlgebra.single w c)
    rw [glueStrand_last] at e
    rw [← e]
    simp only [tail, heads_single, rewordLin, MonoidAlgebra.single_mul_single,
      MonoidAlgebra.mapDomainLinearMap_single,
      rewordWords_glue_mul_self p _ (fun k hk => lift_point_eq_one hk w)]

theorem rewordLin_glue_tailProd (p : Fin n) (c : ℕ → Fin (n + 1)) {l : List ℕ}
    (h : ∀ b ∈ l, c b ≠ Fin.last n) :
    rewordLin K (glue p) (tailProd K c l) = tailProd K (fun b => glueStrand p (c b)) l := by
  induction l with
  | nil => exact rewordLin_glue_one p
  | cons a l ih =>
    rw [tailProd_cons, tailProd_cons,
      rewordLin_glue_mul p (tail_mem_lastFree (h a (List.mem_cons_self ..)) a),
      rewordLin_glue_tail, ih fun b hb => h b (List.mem_cons_of_mem _ hb)]

/-- Gluing is multiplicative when the lower factor does not meet the last strand. -/
theorem reword_glue_placeHom_mul (p : Fin n) (y : ArrowAlgebra K n) (z : ArrowAlgebra K (n + 1)) :
    ArrowAlgebra.reword K (glue p) (isRewiring_glue p)
        (ArrowAlgebra.placeHom K Fin.castSucc (Fin.castSucc_injective n) y * z) =
      y * ArrowAlgebra.reword K (glue p) (isRewiring_glue p) z := by
  induction y using ArrowAlgebra.induction_of with
  | h0 => simp
  | hadd a b ha hb => simp only [map_add, add_mul, ha, hb]
  | hof c D =>
    induction z using ArrowAlgebra.induction_of with
    | h0 => simp
    | hadd a b ha hb => simp only [mul_add, map_add, ha, hb]
    | hof e E =>
      simp only [map_smul, smul_mul_assoc, mul_smul_comm, ArrowAlgebra.placeHom_of,
        ← ArrowAlgebra.of_mul, ArrowAlgebra.reword_of]
      congr 2
      refine congrArg (ArrowAlgebra.of K) (Subtype.ext ?_)
      have hs : ∀ {l : ℕ} (A B : StrandDiagram l), (A * B).1 = fun i =>
          A.1 i ++ (B.1 i).map (Sum.map (· + A.degree) (· + A.degree)) :=
        fun A B => StrandDiagram.stack_val A B
      have hd : (D.reword (collect (Fin.castSucc : Fin n → Fin (n + 1)))).degree = D.degree :=
        StrandDiagram.degree_reword (isRewiring_collect _) D
      rw [StrandDiagram.reword_val (isRewiring_glue p), hs, hs, hd,
        StrandDiagram.reword_val (isRewiring_glue p),
        StrandDiagram.reword_val (isRewiring_collect _)]
      funext k
      unfold glue
      split_ifs with h
      · subst h
        simp [collect_apply (Fin.castSucc_injective n),
          collect_of_notMem (f := (Fin.castSucc : Fin n → Fin (n + 1))) (q := Fin.last n)
            fun j => (Fin.castSucc_lt_last j).ne, List.append_assoc]
      · simp [collect_apply (Fin.castSucc_injective n), h]

/-! ### Gluing of trees and wheels -/

theorem rewordWords_collect_glue (p : Fin n) {w : Words (n + 1)} (hw : w (Fin.last n) = 1) :
    rewordWords (collect Fin.castSucc) (rewordWords (glue p) w) = w := by
  funext j
  rcases Fin.eq_castSucc_or_eq_last j with ⟨k, rfl⟩ | rfl
  · unfold rewordWords
    rw [collect_apply (Fin.castSucc_injective n), List.flatMap_singleton]
    change rewordWords (glue p) w k = _
    rw [rewordWords_glue_apply, hw, mul_one, ite_self]
  · unfold rewordWords
    rw [collect_of_notMem fun j => (Fin.castSucc_lt_last j).ne, hw]
    rfl

/-- A class without letters on the last strand comes from the first `n` strands. -/
theorem placeHom_reword_glue (p : Fin n) {x : WordAlg K (n + 1)} (hx : x ∈ lastFree K n) :
    ArrowAlgebra.placeHom K Fin.castSucc (Fin.castSucc_injective n)
        (ArrowAlgebra.reword K (glue p) (isRewiring_glue p) (cls K x)) = cls K x := by
  induction hx using Submodule.span_induction with
  | zero => simp
  | add x y _ _ hx hy => simp only [map_add, hx, hy]
  | smul r x _ h => simp only [map_smul, h]
  | mem x hx =>
    obtain ⟨w, hw, rfl⟩ := hx
    rw [cls_single, one_smul, reword_wordClass]
    change ArrowAlgebra.reword K (collect Fin.castSucc)
      (isRewiring_collect _) _ = _
    rw [reword_wordClass, rewordWords_collect_glue p hw]

theorem count_map_glueStrand {p r : Fin n} (hr : r ≠ p) (M : Multiset (Fin (n + 1))) :
    (M.map (glueStrand p)).count r = M.count r.castSucc := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons j M ih =>
    rw [Multiset.map_cons, Multiset.count_cons, Multiset.count_cons, ih]
    congr 1
    rcases Fin.eq_castSucc_or_eq_last j with ⟨i, rfl⟩ | rfl
    · simp [glueStrand_castSucc]
    · simp [glueStrand_last, hr, (Fin.castSucc_lt_last r).ne]

theorem count_legs_glueStrand {p r : Fin n} (hr : r ≠ p) (c : ℕ → Fin (n + 1)) (S : Finset ℕ) :
    (S.val.map fun b => glueStrand p (c b)).count r = (S.val.map c).count r.castSucc := by
  rw [← count_map_glueStrand hr, Multiset.map_map]
  rfl

variable {R : Finset (Fin (n + 1))} {μ : Fin (n + 1) → ℕ} {R' : Finset (Fin n)}
  {μ' : Fin n → ℕ} {d : ℕ}

/-- A connected class without legs on the last strand comes from a connected class on the first
`n` strands. -/
theorem exists_placeHom_eq_of_mem_connected (p : Fin n) (hlast : Fin.last n ∈ R)
    (hl : μ (Fin.last n) = 0) (hR : ∀ r ∈ R', r.castSucc ∈ R ∧ μ r.castSucc = μ' r)
    {y : ArrowAlgebra K (n + 1)} (hy : y ∈ connected K R μ d) :
    ∃ z ∈ connected K R' μ' d,
      ArrowAlgebra.placeHom K Fin.castSucc (Fin.castSucc_injective n) z = y := by
  induction hy using Submodule.span_induction with
  | zero => exact ⟨0, Submodule.zero_mem _, map_zero _⟩
  | add y y' _ _ h h' =>
    obtain ⟨z, hz, rfl⟩ := h
    obtain ⟨z', hz', rfl⟩ := h'
    exact ⟨z + z', Submodule.add_mem _ hz hz', map_add _ _ _⟩
  | smul r y _ h =>
    obtain ⟨z, hz, rfl⟩ := h
    exact ⟨r • z, Submodule.smul_mem _ r hz, map_smul _ _ _⟩
  | mem y hy =>
    obtain ⟨S, x, rfl, hx, rfl⟩ := hy
    refine ⟨ArrowAlgebra.reword K (glue p) (isRewiring_glue p) (cls K x), ?_,
      placeHom_reword_glue p ?_⟩
    · rw [reword_cls]
      have hcount : ∀ c : ℕ → Fin (n + 1), (∀ b ∈ S, c b ≠ Fin.last n) → ∀ r : Fin n,
          (S.val.map fun b => glueStrand p (c b)).count r =
            (S.val.map c).count r.castSucc := fun c hc r => by
        rw [← Multiset.count_map_eq_count' (Fin.castSucc) _ (Fin.castSucc_injective n),
          Multiset.map_map]
        exact congrArg (Multiset.count _)
          (Multiset.map_congr rfl fun b hb => castSucc_glueStrand p (hc b hb))
      rcases hx with ⟨c, j, X, ⟨hX, hμ⟩, rfl⟩ | ⟨c, a, X, ha, ⟨hX, hμ⟩, rfl⟩
      · have h0 := hμ _ hlast
        rw [hl, Multiset.count_eq_zero, Multiset.mem_add, Multiset.mem_singleton, not_or] at h0
        have hc : ∀ b ∈ S, c b ≠ Fin.last n := fun b hb e =>
          h0.1 (e ▸ Multiset.mem_map_of_mem c hb)
        rw [treeRep, rewordLin_glue_mul p
            (tailProd_mem_lastFree c fun b hb => hc b (Finset.mem_toList.1 hb)),
          rewordLin_glue_tailProd p c fun b hb => hc b (Finset.mem_toList.1 hb),
          rewordLin_glue_heads]
        refine cls_tree_mem_connected _ _ hX (fun r hr => ?_) (List.Perm.refl _)
        rw [← (hR r hr).2, ← hμ _ (hR r hr).1, Multiset.count_add, Multiset.count_add, hcount c hc,
          Multiset.count_singleton, Multiset.count_singleton]
        congr 1
        by_cases e : r = glueStrand p j
        · rw [if_pos e, if_pos (e ▸ castSucc_glueStrand p (Ne.symm h0.2))]
        · rw [if_neg e, if_neg fun e' => e (by rw [← e', glueStrand_castSucc])]
      · have h0 := hμ _ hlast
        rw [hl, Multiset.count_eq_zero] at h0
        have hc : ∀ b ∈ S, c b ≠ Fin.last n := fun b hb e =>
          h0 (e ▸ Multiset.mem_map_of_mem c hb)
        rw [wheelRep, rewordLin_glue_mul p (tailProd_mem_lastFree c fun b hb =>
            hc b (Finset.mem_of_mem_erase (Finset.mem_toList.1 hb))),
          rewordLin_glue_tailProd p c fun b hb =>
            hc b (Finset.mem_of_mem_erase (Finset.mem_toList.1 hb)),
          br, map_sub, rewordLin_glue_mul p (heads_mem_lastFree (hc a ha) X),
          rewordLin_glue_mul p (tail_mem_lastFree (hc a ha) a), rewordLin_glue_heads,
          rewordLin_glue_tail]
        exact cls_wheel_mem_connected (fun b => glueStrand p (c b)) ha hX (fun r hr => by
          rw [hcount c hc, ← (hR r hr).2, hμ _ (hR r hr).1]) (List.Perm.refl _)
    · rcases hx with ⟨c, j, X, ⟨-, hμ⟩, rfl⟩ | ⟨c, a, X, ha, ⟨-, hμ⟩, rfl⟩
      · have h0 := hμ _ hlast
        rw [hl, Multiset.count_eq_zero, Multiset.mem_add, Multiset.mem_singleton, not_or] at h0
        exact mul_mem_lastFree (tailProd_mem_lastFree c fun b hb e =>
          h0.1 (e ▸ Multiset.mem_map_of_mem c (Finset.mem_toList.1 hb)))
          (heads_mem_lastFree (Ne.symm h0.2) X)
      · have h0 := hμ _ hlast
        rw [hl, Multiset.count_eq_zero] at h0
        have hc : ∀ b ∈ S, c b ≠ Fin.last n := fun b hb e =>
          h0 (e ▸ Multiset.mem_map_of_mem c hb)
        exact mul_mem_lastFree (tailProd_mem_lastFree c fun b hb =>
            hc b (Finset.mem_of_mem_erase (Finset.mem_toList.1 hb)))
          (Submodule.sub_mem _
            (mul_mem_lastFree (heads_mem_lastFree (hc a ha) X) (tail_mem_lastFree (hc a ha) a))
            (mul_mem_lastFree (tail_mem_lastFree (hc a ha) a) (heads_mem_lastFree (hc a ha) X)))

theorem perm_erase_concat {T : Finset ℕ} {b : ℕ} (hb : b ∈ T) :
    ((T.erase b).toList ++ [b]).Perm T.toList :=
  List.perm_append_comm.trans ((Finset.toList_cons (Finset.notMem_erase b T)).symm.trans
    (by rw [Finset.cons_eq_insert, Finset.insert_erase hb]))

variable [CharZero K]

/-- Gluing sends a connected class with one leg on the last strand to a sum of connected
classes. -/
theorem reword_glue_mem_connected {p : Fin n} (hlast : Fin.last n ∈ R)
    (hl : μ (Fin.last n) = 1)
    (hR : ∀ r ∈ R', r ≠ p ∧ r.castSucc ∈ R ∧ μ r.castSucc = μ' r)
    {y : ArrowAlgebra K (n + 1)} (hy : y ∈ connected K R μ d) :
    ArrowAlgebra.reword K (glue p) (isRewiring_glue p) y ∈ connected K R' μ' d := by
  induction hy using Submodule.span_induction with
  | zero => simp
  | add y y' _ _ h h' => rw [map_add]; exact Submodule.add_mem _ h h'
  | smul r y _ h => rw [map_smul]; exact Submodule.smul_mem _ r h
  | mem y hy =>
    obtain ⟨S, x, rfl, hx, rfl⟩ := hy
    rcases hx with ⟨c, j, X, ⟨hX, hμ⟩, rfl⟩ | ⟨c, a, X, ha, ⟨hX, hμ⟩, rfl⟩
    · have h1 := hμ _ hlast
      rw [hl, Multiset.count_add, Multiset.count_singleton] at h1
      set c' := fun b => glueStrand p (c b) with hc'
      have hlegs : ∀ r ∈ R', (S.val.map c' + {glueStrand p j}).count r = μ' r := fun r hr => by
        obtain ⟨hrp, hrR, e⟩ := hR r hr
        have := count_map_glueStrand hrp ({j} : Multiset (Fin (n + 1)))
        rw [Multiset.map_singleton] at this
        rw [Multiset.count_add, hc', count_legs_glueStrand hrp, this, ← Multiset.count_add,
          hμ _ hrR, e]
      by_cases hj : j = Fin.last n
      · subst hj
        rw [if_pos rfl, add_eq_right, Multiset.count_eq_zero] at h1
        have hc : ∀ b ∈ S.toList, c b ≠ Fin.last n := fun b hb e =>
          h1 (e ▸ Multiset.mem_map_of_mem c (Finset.mem_toList.1 hb))
        rw [reword_cls, treeRep, rewordLin_glue_mul p (tailProd_mem_lastFree c hc),
          rewordLin_glue_tailProd p c hc, rewordLin_glue_heads]
        exact cls_tree_mem_connected c' _ hX hlegs (List.Perm.refl _)
      · rw [if_neg (Ne.symm hj), add_zero] at h1
        obtain ⟨b, hb, hcb⟩ := Multiset.mem_map.1
          (Multiset.one_le_count_iff_mem.1 h1.ge)
        have hc : ∀ x ∈ (S.erase b).toList, c x ≠ Fin.last n := fun x hx e => by
          rw [← Multiset.cons_erase hb, Multiset.map_cons, hcb, Multiset.count_cons_self,
            add_eq_right, Multiset.count_eq_zero] at h1
          refine h1 (e ▸ Multiset.mem_map_of_mem c ?_)
          rw [← Finset.erase_val]
          exact Finset.mem_toList.1 hx
        have e := cls_tailProd_perm (perm_erase_concat hb) c (K := K) 1 (heads K j X)
        rw [one_mul, one_mul] at e
        rw [treeRep, ← e, reword_cls, tailProd_append, tailProd_cons, tailProd_nil, mul_one,
          mul_assoc, rewordLin_glue_mul p (tailProd_mem_lastFree c hc),
          rewordLin_glue_tailProd p c hc, hcb, ← (commute_heads_tail (K := K) hj X b).eq,
          rewordLin_glue_mul p (heads_mem_lastFree hj X), rewordLin_glue_heads,
          rewordLin_glue_tail, glueStrand_last]
        have hp : c' b = p := by rw [hc']; simp only [hcb, glueStrand_last]
        have t := cls_tree_mem_connected c' (glueStrand p j) hX hlegs (perm_erase_concat hb)
        rw [tailProd_append, tailProd_cons, tailProd_nil, mul_one, hp, mul_assoc] at t
        by_cases hjp : glueStrand p j = p
        · rw [hjp] at t hlegs ⊢
          have w := cls_wheel_mem_connected c' hb hX (R := R') (μ := μ') (fun r hr => by
            have := hlegs r hr
            rwa [Multiset.count_add, Multiset.count_singleton, if_neg (hR r hr).1, add_zero]
              at this) (List.Perm.refl _)
          rw [hp] at w
          simp only [br, mul_sub, map_sub] at w ⊢
          have := Submodule.add_mem _ w t
          rwa [sub_add_cancel] at this
        · rw [(commute_heads_tail (K := K) hjp X b).eq]
          exact t
    · have h1 := hμ _ hlast
      rw [hl] at h1
      set c' := fun b => glueStrand p (c b) with hc'
      have hlegs : ∀ r ∈ R', (S.val.map c').count r = μ' r := fun r hr => by
        rw [hc', count_legs_glueStrand (hR r hr).1, hμ _ (hR r hr).2.1, (hR r hr).2.2]
      obtain ⟨b, hb, hcb⟩ := Multiset.mem_map.1 (Multiset.one_le_count_iff_mem.1 h1.ge)
      have huniq : ∀ x ∈ S, x ≠ b → c x ≠ Fin.last n := fun x hx hxb e => by
        rw [← Multiset.cons_erase hb, Multiset.map_cons, hcb, Multiset.count_cons_self,
          add_eq_right, Multiset.count_eq_zero] at h1
        exact h1 (e ▸ Multiset.mem_map_of_mem c ((Multiset.mem_erase_of_ne hxb).2 hx))
      by_cases hab : a = b
      · subst hab
        have hc : ∀ x ∈ (S.erase a).toList, c x ≠ Fin.last n := fun x hx =>
          huniq x (Finset.mem_of_mem_erase (Finset.mem_toList.1 hx))
            (Finset.ne_of_mem_erase (Finset.mem_toList.1 hx))
        have w := cls_wheel_mem_connected c' ha hX hlegs (List.Perm.refl (S.erase a).toList)
        rw [show c' a = p by rw [hc']; simp only [hcb, glueStrand_last]] at w
        rw [reword_cls, wheelRep, rewordLin_glue_mul p (tailProd_mem_lastFree c hc),
          rewordLin_glue_tailProd p c hc, br, map_sub, hcb, rewordLin_glue_heads_mul_tail_last,
          rewordLin_glue_tail_mul_same, glueStrand_last]
        exact w
      · have hbS : b ∈ S.erase a := Finset.mem_erase.2 ⟨Ne.symm hab, hb⟩
        have hc : ∀ x ∈ ((S.erase a).erase b).toList, c x ≠ Fin.last n := fun x hx =>
          huniq x (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_toList.1 hx)))
            (Finset.ne_of_mem_erase (Finset.mem_toList.1 hx))
        have hca : c a ≠ Fin.last n := huniq a ha hab
        have e := cls_tailProd_perm (perm_erase_concat hbS) c (K := K) 1
          (br (heads K (c a) X) (tail K (c a) a))
        rw [one_mul, one_mul] at e
        have hcomm : Commute (tail K (c b) b) (br (heads K (c a) X) (tail K (c a) a)) := by
          have d1 := (commute_heads_tail (K := K) (hcb ▸ hca) X b).symm
          have d2 : Commute (tail K (c b) b) (tail K (c a) a) :=
            commute_single (commute_point (hcb ▸ Ne.symm hca) _ _) 1 1
          exact (d1.mul_right d2).sub_right (d2.mul_right d1)
        have hfree : br (heads K (c a) X) (tail K (c a) a) ∈ lastFree K n :=
          Submodule.sub_mem _
            (mul_mem_lastFree (heads_mem_lastFree hca X) (tail_mem_lastFree hca a))
            (mul_mem_lastFree (tail_mem_lastFree hca a) (heads_mem_lastFree hca X))
        rw [wheelRep, ← e, reword_cls, tailProd_append, tailProd_cons, tailProd_nil, mul_one,
          mul_assoc, hcomm.eq, rewordLin_glue_mul p (tailProd_mem_lastFree c hc),
          rewordLin_glue_tailProd p c hc, rewordLin_glue_mul p hfree, br, map_sub,
          rewordLin_glue_mul p (heads_mem_lastFree hca X),
          rewordLin_glue_mul p (tail_mem_lastFree hca a), rewordLin_glue_heads,
          rewordLin_glue_tail, rewordLin_glue_tail, hcb, glueStrand_last]
        have hp : c' b = p := by rw [hc']; simp only [hcb, glueStrand_last]
        have w := cls_wheel_mem_connected c' ha hX hlegs (perm_erase_concat hbS)
        have z := cls_wheel_tailProd hX ha c' (c' a) (l := [b])
          (fun h => hab (List.mem_singleton.1 h)) (tailProd K c' ((S.erase a).erase b).toList) 1
        rw [tailProd_cons, tailProd_nil, mul_one, hp] at z
        rw [tailProd_append, tailProd_cons, tailProd_nil, mul_one, hp] at w
        simp only [br, hc', mul_sub, sub_mul, map_sub, mul_one, mul_assoc] at w z ⊢
        rw [sub_eq_zero] at z
        rwa [z]

end StrandWords

end WFoamB
