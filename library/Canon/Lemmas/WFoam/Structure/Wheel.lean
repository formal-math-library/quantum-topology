import Canon.Lemmas.WFoam.Structure.Slide
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Data.Finset.Sort

/-!
# Wheels commute with tails

The right combs with a given last letter span the multilinear Lie elements, and a wheel, the
pair `[X, t_a]` of a bracket of heads `X` containing the head of `a` with the tail of `a`,
commutes with every tail on its strand. For a wheel with more than two tails the cut is moved to
a third tail, after which the two tails are neighbours and commute by TC; the wheel with two
tails is its own negative after the two arrows are exchanged, hence zero in characteristic zero.

## Main results

* `WFoamB.StrandWords.comb`, `LieOn.mem_span_comb`: right combs and their span.
* `WFoamB.StrandWords.cls_eq_of_complete`: an identity for classes of products with monomials as
  surroundings may assume the monomials complete the tuple.
* `WFoamB.StrandWords.cls_wheel_tail`: a wheel commutes with every tail on its strand.
-/

namespace WFoamB

namespace StrandWords

variable {n : ℕ} {K : Type*} [Field K]

variable (K) in
/-- The right comb `[x₁, [x₂, … [x_k, a] … ]]` of the labels of a list. -/
noncomputable def comb (u : List ℕ) (a : ℕ) : HeadAlg K :=
  u.foldr (fun x Z => br (gen K x) Z) (gen K a)

theorem comb_nil (a : ℕ) : comb K [] a = gen K a := rfl

theorem comb_cons (x : ℕ) (u : List ℕ) (a : ℕ) :
    comb K (x :: u) a = br (gen K x) (comb K u a) := rfl

/-- A right comb of different labels is a bracket on their set. -/
theorem lieOn_comb {u : List ℕ} {a : ℕ} (h : (u ++ [a]).Nodup) :
    LieOn (insert a u.toFinset) (comb K u a) := by
  induction u with
  | nil => simpa [comb_nil] using LieOn.gen (K := K) a
  | cons x u ih =>
    rw [List.cons_append, List.nodup_cons] at h
    have e : insert a (x :: u).toFinset = {x} ∪ insert a u.toFinset := by
      ext y
      simp
    rw [e, comb_cons]
    refine LieOn.br (Finset.disjoint_singleton_left.2 ?_) (LieOn.gen x) (ih h.2)
    simpa [or_comm] using h.1

variable (K) in
/-- The span of the right combs with last letter `a` on the labels of a multiset. -/
noncomputable def combSpan (M : Multiset ℕ) (a : ℕ) : Submodule K (HeadAlg K) :=
  Submodule.span K {x | ∃ u : List ℕ, (u : Multiset ℕ) = M ∧ x = comb K u a}

theorem br_mem_combSpan {S : Finset ℕ} {Y : HeadAlg K} (hY : LieOn S Y) {M : Multiset ℕ} {a : ℕ}
    {Z : HeadAlg K} (hZ : Z ∈ combSpan K M a) : br Y Z ∈ combSpan K (S.val + M) a := by
  induction hY generalizing M Z with
  | gen x =>
    induction hZ using Submodule.span_induction with
    | mem Z hZ =>
      obtain ⟨u, hu, rfl⟩ := hZ
      exact Submodule.subset_span ⟨x :: u, by simp [← hu], rfl⟩
    | zero => simp [br]
    | add Z Z' _ _ h h' =>
      convert Submodule.add_mem _ h h' using 1
      simp only [br, mul_add, add_mul]
      abel
    | smul c Z _ h =>
      convert Submodule.smul_mem _ c h using 1
      simp only [br, mul_smul_comm, smul_mul_assoc, smul_sub]
  | @br S T Y₁ Y₂ hd _ _ ih₁ ih₂ =>
    rw [br_br]
    have e : (S ∪ T).val = S.val + T.val := by
      rw [← Finset.disjUnion_eq_union S T hd]
      rfl
    refine Submodule.sub_mem _ ?_ ?_
    · rw [e, add_assoc]
      exact ih₁ (ih₂ hZ)
    · rw [e, add_comm S.val, add_assoc]
      exact ih₂ (ih₁ hZ)
  | zero S => simp [br]
  | add _ _ h h' =>
    convert Submodule.add_mem _ (h hZ) (h' hZ) using 1
    simp only [br, mul_add, add_mul]
    abel
  | smul c _ h =>
    convert Submodule.smul_mem _ c (h hZ) using 1
    simp only [br, mul_smul_comm, smul_mul_assoc, smul_sub]

/-- The right combs with a given last letter span the multilinear Lie elements. -/
theorem LieOn.mem_span_comb {S : Finset ℕ} {X : HeadAlg K} (hX : LieOn S X) {a : ℕ}
    (ha : a ∈ S) : X ∈ combSpan K (S.erase a).val a := by
  induction hX with
  | gen x =>
    rw [Finset.mem_singleton] at ha
    subst ha
    exact Submodule.subset_span ⟨[], by simp, rfl⟩
  | @br S₁ S₂ X₁ X₂ hd h₁ h₂ ih₁ ih₂ =>
    rcases Finset.mem_union.1 ha with ha' | ha'
    · have hn : a ∉ S₂ := Finset.disjoint_left.1 hd ha'
      have e : ((S₁ ∪ S₂).erase a).val = S₂.val + (S₁.erase a).val := by
        rw [Finset.erase_union_distrib, Finset.erase_eq_of_notMem hn, Finset.union_comm,
          ← Finset.disjUnion_eq_union _ _ (hd.symm.mono_right (Finset.erase_subset _ _))]
        rfl
      rw [br_swap, e]
      exact Submodule.neg_mem _ (br_mem_combSpan h₂ (ih₁ ha'))
    · have hn : a ∉ S₁ := Finset.disjoint_right.1 hd ha'
      have e : ((S₁ ∪ S₂).erase a).val = S₁.val + (S₂.erase a).val := by
        rw [Finset.erase_union_distrib, Finset.erase_eq_of_notMem hn,
          ← Finset.disjUnion_eq_union _ _ (hd.mono_right (Finset.erase_subset _ _))]
        rfl
      rw [e]
      exact br_mem_combSpan h₁ (ih₂ ha')
  | zero S => exact Submodule.zero_mem _
  | add _ _ h h' => exact Submodule.add_mem _ (h ha) (h' ha)
  | smul c _ h => exact Submodule.smul_mem _ c (h ha)

/-! ### Completing a product by monomials -/

variable (K) in
/-- The combinations of tuples of words with a given multiset of letters. -/
noncomputable def withLetters (s : Multiset Letter) : Submodule K (WordAlg K n) :=
  Submodule.span K {x | ∃ w : Words n, (letters w : Multiset Letter) = s ∧
    x = MonoidAlgebra.single w 1}

theorem mul_mem_withLetters {s t : Multiset Letter} {x y : WordAlg K n}
    (hx : x ∈ withLetters K s) (hy : y ∈ withLetters K t) : x * y ∈ withLetters K (s + t) := by
  have h : withLetters K (n := n) s * withLetters K t ≤ withLetters K (s + t) := by
    unfold withLetters
    rw [Submodule.span_mul_span]
    refine Submodule.span_mono ?_
    rintro _ ⟨_, ⟨w, hw, rfl⟩, _, ⟨w', hw', rfl⟩, rfl⟩
    refine ⟨w * w', ?_, by simp [MonoidAlgebra.single_mul_single]⟩
    rw [← hw, ← hw', Multiset.coe_add]
    exact Multiset.coe_eq_coe.2 (letters_mul_perm w w')
  exact h (Submodule.mul_mem_mul hx hy)

theorem one_mem_withLetters : (1 : WordAlg K n) ∈ withLetters K 0 :=
  Submodule.subset_span ⟨1, by rw [letters_one, Multiset.coe_nil], rfl⟩

theorem tail_mem_withLetters (i : Fin n) (a : ℕ) : tail K i a ∈ withLetters K {Sum.inl a} :=
  Submodule.subset_span ⟨_, by rw [letters_point]; rfl, rfl⟩

theorem head_mem_withLetters (i : Fin n) (a : ℕ) : head K i a ∈ withLetters K {Sum.inr a} :=
  Submodule.subset_span ⟨_, by rw [letters_point]; rfl, rfl⟩

theorem br_mem_withLetters {s t : Multiset Letter} {x y : WordAlg K n}
    (hx : x ∈ withLetters K s) (hy : y ∈ withLetters K t) : br x y ∈ withLetters K (s + t) := by
  refine Submodule.sub_mem _ (mul_mem_withLetters hx hy) ?_
  rw [add_comm]
  exact mul_mem_withLetters hy hx

/-- The heads of a bracket are the labels of its set. -/
theorem LieOn.heads_mem_withLetters {S : Finset ℕ} {X : HeadAlg K} (hX : LieOn S X) (i : Fin n) :
    heads K i X ∈ withLetters K (S.val.map Sum.inr) := by
  induction hX with
  | gen a => rw [heads_gen]; exact head_mem_withLetters i a
  | @br S T _ _ hd _ _ ihX ihY =>
    have e : (S ∪ T).val = S.val + T.val := by
      rw [← Finset.disjUnion_eq_union S T hd]
      rfl
    rw [map_br, e, Multiset.map_add]
    exact br_mem_withLetters ihX ihY
  | zero S => simp
  | add _ _ hX hY => rw [map_add]; exact Submodule.add_mem _ hX hY
  | smul c _ h => rw [map_smul]; exact Submodule.smul_mem _ c h

/-- An identity for classes with monomials around an element with known letters may assume
that the letters complete the monomials. -/
theorem cls_eq_of_complete {s : Multiset Letter} {x : WordAlg K n} (hx : x ∈ withLetters K s)
    (h : ∀ p q : Words n,
      ((letters p : Multiset Letter) + s + (letters q : Multiset Letter)).Nodup →
      (∀ a, Sum.inl a ∈ (letters p : Multiset Letter) + s + (letters q : Multiset Letter) ↔
        Sum.inr a ∈ (letters p : Multiset Letter) + s + (letters q : Multiset Letter)) →
      cls K (MonoidAlgebra.single p 1 * x * MonoidAlgebra.single q 1) = 0)
    (P Q : WordAlg K n) : cls K (P * x * Q) = 0 := by
  refine cls_sandwich (fun p q => ?_) P Q
  set T := (letters p : Multiset Letter) + s + (letters q : Multiset Letter) with hT
  by_cases hc : T.Nodup ∧ ∀ a, Sum.inl a ∈ T ↔ Sum.inr a ∈ T
  · exact h p q hc.1 hc.2
  refine Submodule.span_induction (p := fun x _ =>
    cls K (MonoidAlgebra.single p 1 * x * MonoidAlgebra.single q 1) = 0) ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨w, hw, rfl⟩
    rw [MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single, cls_single,
      wordClass_of_not_complete K, smul_zero]
    intro hcw
    refine hc ?_
    have e : (letters (p * w * q) : Multiset Letter) = T := by
      rw [hT, ← hw, Multiset.coe_add, Multiset.coe_add, Multiset.coe_eq_coe]
      exact (letters_mul_perm _ _).trans ((letters_mul_perm _ _).append_right _)
    rw [← e]
    exact ⟨Multiset.coe_nodup.2 hcw.1, fun a => by simpa using hcw.2 a⟩
  · simp
  · intro x y _ _ hx hy
    rw [mul_add, add_mul, map_add, hx, hy, add_zero]
  · intro c x _ hx
    rw [mul_smul_comm, smul_mul_assoc, map_smul, hx, smul_zero]

/-- A letter of a tuple of words stands alone between two tuples. -/
theorem exists_eq_mul_point_mul {w : Words n} {x : Letter} (h : x ∈ letters w) :
    ∃ (p q : Words n) (j : Fin n), w = p * point j x * q := by
  obtain ⟨j, -, hj⟩ := List.mem_flatMap.1 h
  obtain ⟨l₁, l₂, hl⟩ := List.append_of_mem hj
  refine ⟨Function.update w j (FreeMonoid.ofList l₁), Pi.mulSingle j (FreeMonoid.ofList l₂), j,
    funext fun k => ?_⟩
  unfold point
  by_cases hk : k = j
  · subst hk
    simp only [Pi.mul_apply, Function.update_self, Pi.mulSingle_eq_same]
    apply FreeMonoid.toList.injective
    simpa [toLists] using hl
  · simp [Pi.mul_apply, hk]

/-! ### A wheel commutes with every tail -/

/-- The relabelling of the arrows of tuples of words. -/
noncomputable def relabelHom (σ : ℕ → ℕ) : Words n →* Words n where
  toFun w := fun i => FreeMonoid.map (Sum.map σ σ) (w i)
  map_one' := funext fun _ => map_one _
  map_mul' _ _ := funext fun _ => map_mul _ _ _

theorem toLists_relabelHom (σ : ℕ → ℕ) (w : Words n) :
    toLists (relabelHom σ w) = ArrowWord.rename σ (toLists w) := by
  funext i
  exact FreeMonoid.toList_map _ _

theorem letters_relabelHom (σ : ℕ → ℕ) (w : Words n) :
    letters (relabelHom σ w) = (letters w).map (Sum.map σ σ) := by
  unfold letters
  rw [toLists_relabelHom, letters_rename]

/-- An injective relabelling does not change the class. -/
theorem wordClass_relabelHom {σ : ℕ → ℕ} (hσ : Function.Injective σ) (w : Words n) :
    wordClass K (relabelHom σ w) = wordClass K w := by
  have hinj : Function.Injective (Sum.map σ σ) := hσ.sumMap hσ
  have hcw : Complete (relabelHom σ w) ↔ Complete w := by
    unfold Complete
    rw [letters_relabelHom, List.nodup_map_iff hinj]
    refine and_congr_right fun hn => ⟨fun h a => ?_, fun h b => ?_⟩
    · have := h (σ a)
      rwa [show Sum.inl (σ a) = Sum.map σ σ (Sum.inl a) from rfl,
        show Sum.inr (σ a) = Sum.map σ σ (Sum.inr a) from rfl, List.mem_map_of_injective hinj,
        List.mem_map_of_injective hinj] at this
    · constructor <;> intro hb <;> obtain ⟨x, hx, e⟩ := List.mem_map.1 hb <;> cases x <;>
        simp only [Sum.map_inl, Sum.map_inr, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at e <;>
        subst e
      · exact List.mem_map.2 ⟨_, (h _).1 hx, rfl⟩
      · exact List.mem_map.2 ⟨_, (h _).2 hx, rfl⟩
  by_cases hc : Complete w
  swap
  · rw [wordClass_of_not_complete K hc, wordClass_of_not_complete K (mt hcw.1 hc)]
  have hc' := hcw.2 hc
  have e : ArrowWord.rename (number (relabelHom σ w) ∘ σ) (toLists w) =
      ArrowWord.rename (number (relabelHom σ w)) (toLists (relabelHom σ w)) := by
    rw [toLists_relabelHom]
    funext i
    simp [ArrowWord.rename, List.map_map, Sum.map_comp_map]
  rw [wordClass_eq_of_rename K hc' (number (relabelHom σ w)) (isValid_number hc'),
    wordClass_eq_of_rename K hc (number (relabelHom σ w) ∘ σ) (by rw [e]; exact isValid_number hc'),
    e]

variable (K) in
/-- The relabelling of the arrows in the algebra of tuples of words. -/
noncomputable def relabel (σ : ℕ → ℕ) : WordAlg K n →ₐ[K] WordAlg K n :=
  MonoidAlgebra.mapDomainAlgHom K K (relabelHom σ)

theorem cls_relabel {σ : ℕ → ℕ} (hσ : Function.Injective σ) (x : WordAlg K n) :
    cls K (relabel K σ x) = cls K x := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
  | single w c =>
    rw [relabel, MonoidAlgebra.mapDomainAlgHom_apply, MonoidAlgebra.mapDomain_single, cls_single,
      cls_single, wordClass_relabelHom hσ]

theorem relabel_point (σ : ℕ → ℕ) (i : Fin n) (x : Letter) :
    relabelHom σ (point i x) = point i (Sum.map σ σ x) := by
  funext k
  change FreeMonoid.map _ (point i x k) = _
  unfold point
  by_cases hk : k = i
  · subst hk
    rw [Pi.mulSingle_eq_same, Pi.mulSingle_eq_same]
    rfl
  · rw [Pi.mulSingle_eq_of_ne hk, Pi.mulSingle_eq_of_ne hk, map_one]

theorem relabel_head (σ : ℕ → ℕ) (i : Fin n) (a : ℕ) :
    relabel K σ (head K i a) = head K i (σ a) := by
  unfold relabel head
  rw [MonoidAlgebra.mapDomainAlgHom_apply, MonoidAlgebra.mapDomain_single, relabel_point]
  rfl

theorem relabel_tail (σ : ℕ → ℕ) (i : Fin n) (a : ℕ) :
    relabel K σ (tail K i a) = tail K i (σ a) := by
  unfold relabel tail
  rw [MonoidAlgebra.mapDomainAlgHom_apply, MonoidAlgebra.mapDomain_single, relabel_point]
  rfl

variable [CharZero K]

/-- The wheel with two tails commutes with both of them. -/
theorem cls_wheel_two (P Q : WordAlg K n) (i : Fin n) (a c : ℕ) :
    cls K (P * br (br (heads K i (br (gen K c) (gen K a))) (tail K i a)) (tail K i c) * Q) = 0 := by
  have hmem : br (br (heads K i (br (gen K c) (gen K a))) (tail K i a)) (tail K i c) ∈
      withLetters K
        (({Sum.inr c} + {Sum.inr a} + {Sum.inl a} + {Sum.inl c} : Multiset Letter)) := by
    rw [map_br, heads_gen, heads_gen]
    exact br_mem_withLetters (br_mem_withLetters (br_mem_withLetters (head_mem_withLetters i c)
      (head_mem_withLetters i a)) (tail_mem_withLetters i a)) (tail_mem_withLetters i c)
  refine cls_eq_of_complete hmem (fun p q hn _ => ?_) P Q
  set σ : ℕ → ℕ := ⇑(Equiv.swap a c)
  have hfix : ∀ w : Words n, (∀ x ∈ letters w, x ∈ (letters p : Multiset Letter) +
      (letters q : Multiset Letter)) → relabelHom σ w = w := by
    intro w hw
    funext k
    apply FreeMonoid.toList.injective
    change FreeMonoid.toList (FreeMonoid.map (Sum.map σ σ) (w k)) = _
    rw [FreeMonoid.toList_map]
    conv_rhs => rw [← List.map_id (FreeMonoid.toList (w k))]
    refine List.map_congr_left fun x hx => ?_
    have hx' := hw x (mem_letters_of_mem (i := k) hx)
    have hd : Disjoint ((letters p : Multiset Letter) + (letters q : Multiset Letter))
        ({Sum.inr c} + {Sum.inr a} + {Sum.inl a} + {Sum.inl c}) := by
      rw [add_right_comm] at hn
      exact (Multiset.nodup_add.1 hn).2.2
    have h1 := Multiset.disjoint_left.1 hd hx'
    simp only [Multiset.mem_add, Multiset.mem_singleton, not_or] at h1
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h1
    cases x <;> simp_all [σ, Equiv.swap_apply_of_ne_of_ne]
  set x := MonoidAlgebra.single p (1 : K) *
    br (br (heads K i (br (gen K c) (gen K a))) (tail K i a)) (tail K i c) *
      MonoidAlgebra.single q 1 with hx
  have hswap : relabel K σ x = MonoidAlgebra.single p (1 : K) *
      br (br (heads K i (br (gen K a) (gen K c))) (tail K i c)) (tail K i a) *
        MonoidAlgebra.single q 1 := by
    have hp : relabel K σ (MonoidAlgebra.single p (1 : K)) = MonoidAlgebra.single p 1 := by
      rw [relabel, MonoidAlgebra.mapDomainAlgHom_apply, MonoidAlgebra.mapDomain_single,
        hfix p fun x hx => Multiset.mem_add.2 (Or.inl hx)]
    have hq : relabel K σ (MonoidAlgebra.single q (1 : K)) = MonoidAlgebra.single q 1 := by
      rw [relabel, MonoidAlgebra.mapDomainAlgHom_apply, MonoidAlgebra.mapDomain_single,
        hfix q fun x hx => Multiset.mem_add.2 (Or.inr hx)]
    simp only [hx, map_mul, map_br, hp, hq, heads_gen, relabel_head, relabel_tail]
    simp only [σ, Equiv.swap_apply_left, Equiv.swap_apply_right]
  have e1 : br (br (heads K i (br (gen K a) (gen K c))) (tail K i c)) (tail K i a) =
      -br (br (heads K i (br (gen K c) (gen K a))) (tail K i a)) (tail K i c) -
        br (heads K i (br (gen K c) (gen K a))) (br (tail K i c) (tail K i a)) := by
    have gen_id : ∀ X t u : WordAlg K n,
        br (br (-X) u) t = -br (br X t) u - br X (br u t) := by
      intro X t u
      rw [br_br_right X t u]
      simp only [br]
      noncomm_ring
    rw [br_swap (gen K c) (gen K a), map_neg]
    exact gen_id _ _ _
  have e2 : cls K (MonoidAlgebra.single p (1 : K) *
      br (heads K i (br (gen K c) (gen K a))) (br (tail K i c) (tail K i a)) *
        MonoidAlgebra.single q 1) = 0 := by
    have t1 := cls_tc (MonoidAlgebra.single p 1 * heads K i (br (gen K c) (gen K a)))
      (MonoidAlgebra.single q 1) i c a
    have t2 := cls_tc (MonoidAlgebra.single p 1)
      (heads K i (br (gen K c) (gen K a)) * MonoidAlgebra.single q 1) i c a
    simp only [br, map_sub, mul_sub, sub_mul, mul_assoc] at t1 t2 ⊢
    linear_combination (norm := abel) t1 - t2
  have h : cls K x = -cls K x := by
    conv_lhs => rw [← cls_relabel (σ := σ) (Equiv.injective _) x, hswap, e1]
    rw [mul_sub, mul_neg, sub_mul, neg_mul, map_sub, map_neg, e2, sub_zero, hx]
  have h2 : (2 : K) • cls K x = 0 := by
    rw [two_smul]
    exact add_eq_zero_iff_eq_neg.2 h
  exact (smul_eq_zero.1 h2).resolve_left two_ne_zero

omit [CharZero K] in
/-- A wheel with more than two tails, whose bracket begins with a head different from those of
the two cuts, commutes with the tail of the second cut. -/
theorem cls_wheel_tail_first {S : Finset ℕ} {Z : HeadAlg K} (hZ : LieOn S Z) {a b c : ℕ}
    (ha : a ∈ S) (hb : b ∉ S) (hbc : b ≠ c) (i : Fin n) (P Q : WordAlg K n) :
    cls K (P * br (br (heads K i (br (gen K b) Z)) (tail K i a)) (tail K i c) * Q) = 0 := by
  have hab : a ≠ b := fun e => hb (e ▸ ha)
  have hmem : br (br (heads K i (br (gen K b) Z)) (tail K i a)) (tail K i c) ∈
      withLetters K ((({b} ∪ S).val.map Sum.inr) + {Sum.inl a} + {Sum.inl c}) :=
    br_mem_withLetters (br_mem_withLetters
      ((LieOn.br (Finset.disjoint_singleton_left.2 hb) (LieOn.gen b) hZ).heads_mem_withLetters i)
      (tail_mem_withLetters i a)) (tail_mem_withLetters i c)
  refine cls_eq_of_complete hmem (fun p q _ hiff => ?_) P Q
  have hbm : Sum.inl b ∈ (letters p : Multiset Letter) +
      ((({b} ∪ S).val.map Sum.inr) + {Sum.inl a} + {Sum.inl c}) + (letters q : Multiset Letter) :=
    (hiff b).2 (Multiset.mem_add.2 (Or.inl (Multiset.mem_add.2 (Or.inr (Multiset.mem_add.2
      (Or.inl (Multiset.mem_add.2 (Or.inl (Multiset.mem_map.2 ⟨b, by simp, rfl⟩)))))))))
  simp only [Multiset.mem_add, Multiset.mem_singleton, Multiset.mem_map, reduceCtorEq,
    and_false, exists_false, Sum.inl.injEq, hab.symm, hbc, or_false,
    Multiset.mem_coe] at hbm
  rw [br_swap Z (gen K b), map_neg]
  rcases hbm with hp | hq
  · obtain ⟨p₁, p₂, j, rfl⟩ := exists_eq_mul_point_mul hp
    have ep : MonoidAlgebra.single (p₁ * point j (Sum.inl b) * p₂) (1 : K) =
        MonoidAlgebra.single p₁ 1 * tail K j b * MonoidAlgebra.single p₂ 1 := by
      simp [tail, MonoidAlgebra.single_mul_single]
    have r1 := cls_recut' hZ ha hb i j (MonoidAlgebra.single p₁ 1) (MonoidAlgebra.single p₂ 1)
      (tail K i c * MonoidAlgebra.single q 1)
    have r2 := cls_recut' hZ ha hb i j (MonoidAlgebra.single p₁ 1)
      (MonoidAlgebra.single p₂ 1 * tail K i c) (MonoidAlgebra.single q 1)
    have t := cls_tc (MonoidAlgebra.single p₁ 1 *
      br (heads K j (graft (gen K b) a Z)) (tail K j b) * MonoidAlgebra.single p₂ 1)
      (MonoidAlgebra.single q 1) i a c
    rw [ep]
    simp only [br, mul_sub, sub_mul, mul_neg, neg_mul, map_sub, map_neg, mul_assoc] at r1 r2 t ⊢
    linear_combination (norm := abel) -r1 + r2 - t
  · obtain ⟨q₁, q₂, j, rfl⟩ := exists_eq_mul_point_mul hq
    have eq : MonoidAlgebra.single (q₁ * point j (Sum.inl b) * q₂) (1 : K) =
        MonoidAlgebra.single q₁ 1 * tail K j b * MonoidAlgebra.single q₂ 1 := by
      simp [tail, MonoidAlgebra.single_mul_single]
    have r1 := cls_recut hZ ha hb i j (MonoidAlgebra.single p 1)
      (tail K i c * MonoidAlgebra.single q₁ 1) (MonoidAlgebra.single q₂ 1)
    have r2 := cls_recut hZ ha hb i j (MonoidAlgebra.single p 1 * tail K i c)
      (MonoidAlgebra.single q₁ 1) (MonoidAlgebra.single q₂ 1)
    have t := cls_tc (MonoidAlgebra.single p 1)
      (MonoidAlgebra.single q₁ 1 * br (heads K j (graft (gen K b) a Z)) (tail K j b) *
        MonoidAlgebra.single q₂ 1) i a c
    rw [eq]
    simp only [br, mul_sub, sub_mul, mul_neg, neg_mul, map_sub, map_neg, mul_assoc] at r1 r2 t ⊢
    linear_combination (norm := abel) -r1 + r2 - t

omit [CharZero K] in
/-- A wheel commutes with the tail of an arrow whose head is not in it. -/
theorem cls_wheel_tail_of_not_mem {S : Finset ℕ} {X : HeadAlg K} (hX : LieOn S X) {a c : ℕ}
    (hc : c ∉ S) (i : Fin n) (P Q : WordAlg K n) :
    cls K (P * br (br (heads K i X) (tail K i a)) (tail K i c) * Q) = 0 := by
  have hmem : br (br (heads K i X) (tail K i a)) (tail K i c) ∈
      withLetters K (S.val.map Sum.inr + {Sum.inl a} + {Sum.inl c}) :=
    br_mem_withLetters (br_mem_withLetters (hX.heads_mem_withLetters i)
      (tail_mem_withLetters i a)) (tail_mem_withLetters i c)
  refine cls_eq_of_complete hmem (fun p q _ hiff => ?_) P Q
  have hcm : Sum.inr c ∈ (letters p : Multiset Letter) +
      (S.val.map Sum.inr + {Sum.inl a} + {Sum.inl c}) + (letters q : Multiset Letter) :=
    (hiff c).1 (Multiset.mem_add.2 (Or.inl (Multiset.mem_add.2 (Or.inr (Multiset.mem_add.2
      (Or.inr (Multiset.mem_singleton_self _)))))))
  simp only [Multiset.mem_add, Multiset.mem_singleton, Multiset.mem_map, Sum.inr.injEq,
    exists_eq_right, Finset.mem_val, hc, reduceCtorEq, or_false,
    Multiset.mem_coe] at hcm
  set P₀ := MonoidAlgebra.single p (1 : K)
  set Q₀ := MonoidAlgebra.single q (1 : K)
  have t1 := cls_tc (P₀ * heads K i X) Q₀ i a c
  have t2 := cls_tc P₀ (heads K i X * Q₀) i a c
  rw [br_br_right]
  suffices h : cls K (P₀ * br (br (heads K i X) (tail K i c)) (tail K i a) * Q₀) = 0 by
    simp only [br, mul_sub, sub_mul, mul_add, add_mul, map_sub, map_add, mul_assoc] at h t1 t2 ⊢
    linear_combination (norm := abel) h + t1 - t2
  rcases hcm with hp | hq
  · obtain ⟨p₁, p₂, j, rfl⟩ := exists_eq_mul_point_mul hp
    have ep : P₀ = MonoidAlgebra.single p₁ 1 * head K j c * MonoidAlgebra.single p₂ 1 := by
      simp [P₀, head, MonoidAlgebra.single_mul_single]
    have r1 := cls_slide' hX hc i j (MonoidAlgebra.single p₁ 1) (MonoidAlgebra.single p₂ 1)
      (tail K i a * Q₀)
    have r2 := cls_slide' hX hc i j (MonoidAlgebra.single p₁ 1)
      (MonoidAlgebra.single p₂ 1 * tail K i a) Q₀
    have t := cls_tc (MonoidAlgebra.single p₁ 1 * br (heads K j X) (head K j c) *
      MonoidAlgebra.single p₂ 1) Q₀ i c a
    rw [ep]
    simp only [br, mul_sub, sub_mul, map_sub, mul_assoc] at r1 r2 t ⊢
    linear_combination (norm := abel) r1 - r2 - t
  · obtain ⟨q₁, q₂, j, rfl⟩ := exists_eq_mul_point_mul hq
    have eq : Q₀ = MonoidAlgebra.single q₁ 1 * head K j c * MonoidAlgebra.single q₂ 1 := by
      simp [Q₀, head, MonoidAlgebra.single_mul_single]
    have r1 := cls_slide hX hc i j P₀ (tail K i a * MonoidAlgebra.single q₁ 1)
      (MonoidAlgebra.single q₂ 1)
    have r2 := cls_slide hX hc i j (P₀ * tail K i a) (MonoidAlgebra.single q₁ 1)
      (MonoidAlgebra.single q₂ 1)
    have t := cls_tc P₀ (MonoidAlgebra.single q₁ 1 * br (heads K j X) (head K j c) *
      MonoidAlgebra.single q₂ 1) i c a
    rw [eq]
    simp only [br, mul_sub, sub_mul, map_sub, mul_assoc] at r1 r2 t ⊢
    linear_combination (norm := abel) r1 - r2 - t

/-- A wheel commutes with every other tail on its strand. -/
theorem cls_wheel_tail {S : Finset ℕ} {X : HeadAlg K} (hX : LieOn S X) {a c : ℕ} (ha : a ∈ S)
    (hac : a ≠ c) (i : Fin n) (P Q : WordAlg K n) :
    cls K (P * br (br (heads K i X) (tail K i a)) (tail K i c) * Q) = 0 := by
  by_cases hc : c ∈ S
  swap
  · exact cls_wheel_tail_of_not_mem hX hc i P Q
  refine Submodule.span_induction (p := fun X _ =>
    cls K (P * br (br (heads K i X) (tail K i a)) (tail K i c) * Q) = 0) ?_ ?_ ?_ ?_
    (hX.mem_span_comb ha)
  rotate_left
  · simp [br]
  · intro x y _ _ hx hy
    simp only [br, map_add, mul_add, add_mul, mul_sub, sub_mul, map_sub] at hx hy ⊢
    linear_combination (norm := abel) hx + hy
  · intro r x _ hx
    have h := congrArg (r • ·) hx
    simp only [br, map_smul, mul_smul_comm, smul_mul_assoc, ← smul_sub, smul_zero] at h ⊢
    exact h
  rintro _ ⟨u, hu, rfl⟩
  have hnd : (u ++ [a]).Nodup := by
    rw [← Multiset.coe_nodup, ← Multiset.coe_add, hu]
    refine Multiset.nodup_add.2 ⟨(S.erase a).nodup, by simp, ?_⟩
    simp [Multiset.Nodup.notMem_erase S.nodup]
  have hcu : c ∈ u := by
    rw [← Multiset.mem_coe, hu]
    exact Finset.mem_erase.2 ⟨hac.symm, hc⟩
  rw [List.nodup_append] at hnd
  obtain ⟨hu', -, hua⟩ := hnd
  match u, hcu, hu', hua with
  | x :: u', hcu, hu', hua =>
    have hxa : x ≠ a := fun e => hua x (List.mem_cons_self ..) a (List.mem_singleton_self a) e
    have hua' : ∀ y ∈ u', y ≠ a := fun y hy e =>
      hua y (List.mem_cons_of_mem _ hy) a (List.mem_singleton_self a) e
    have hu'n := (List.nodup_cons.1 hu').2
    have hxu := (List.nodup_cons.1 hu').1
    have hL : ∀ v : List ℕ, v.Nodup → (∀ y ∈ v, y ≠ a) →
        LieOn (insert a v.toFinset) (comb K v a) := fun v hv hva =>
      lieOn_comb (List.nodup_append.2 ⟨hv, List.nodup_singleton a, fun y hy z hz e =>
        hva y hy (e.trans (List.mem_singleton.1 hz))⟩)
    rw [comb_cons]
    by_cases hxc : x = c
    swap
    · exact cls_wheel_tail_first (hL u' hu'n hua') (Finset.mem_insert_self a _)
        (by simp [hxa, hxu]) hxc i P Q
    subst hxc
    cases u' with
    | nil =>
      rw [comb_nil]
      exact cls_wheel_two P Q i a x
    | cons y v =>
      have hya : y ≠ a := hua' y (List.mem_cons_self ..)
      have hyx : y ≠ x := fun e => hxu (e ▸ List.mem_cons_self ..)
      have hv := (List.nodup_cons.1 hu'n)
      have hva : ∀ z ∈ v, z ≠ a := fun z hz => hua' z (List.mem_cons_of_mem _ hz)
      have hxv : x ∉ v := fun h => hxu (List.mem_cons_of_mem _ h)
      set Z := comb K (y :: v) a
      have hZ : LieOn (insert a (y :: v).toFinset) Z := hL _ hu'n hua'
      have haZ : a ∈ insert a (y :: v).toFinset := Finset.mem_insert_self a _
      have hxZ : x ∉ insert a (y :: v).toFinset := by simp [hxa, hyx.symm, hxv]
      -- the two Jacobi identities
      have w0 := cls_wheel_tail_of_not_mem (a := a) hZ hxZ i (P * head K i x) Q
      have w1 := cls_wheel_tail_of_not_mem (a := a) hZ hxZ i P (head K i x * Q)
      have r0 := cls_ri P (br (heads K i Z) (tail K i a) * Q) i x
      have r1 := cls_ri (P * br (heads K i Z) (tail K i a)) Q i x
      have g0 := cls_slide_lie' hZ (LieOn.gen x) haZ (by simp [hxa.symm]) i i P 1
        (tail K i x * Q)
      have g1 := cls_slide_lie' hZ (LieOn.gen x) haZ (by simp [hxa.symm]) i i (P * tail K i x) 1 Q
      have g2 := cls_slide_lie hZ (LieOn.gen x) haZ (by simp [hxa.symm]) i i P 1 (tail K i x * Q)
      have g3 := cls_slide_lie hZ (LieOn.gen x) haZ (by simp [hxa.symm]) i i (P * tail K i x) 1 Q
      have hg : graft (gen K x) a Z = br (gen K y) (graft (gen K x) a (comb K v a)) := by
        change substHead a _ (br (gen K y) (comb K v a)) = _
        rw [map_br, substHead_gen, if_neg hya]
        rfl
      have hgl : LieOn (insert a v.toFinset ∪ {x}) (graft (gen K x) a (comb K v a)) :=
        (hL v hv.2 hva).graft (LieOn.gen x) (Finset.mem_insert_self a _)
          (Finset.disjoint_singleton_right.2 (by simp [hxa, hxv]))
      have f := cls_wheel_tail_first hgl (a := a) (b := y) (c := x)
        (Finset.mem_union_left _ (Finset.mem_insert_self a _))
        (by simp [hya, hyx, hv.1]) hyx i P Q
      rw [← hg] at f
      simp only [br, map_sub, map_mul, heads_gen, mul_sub, sub_mul, mul_one, mul_assoc]
        at w0 w1 r0 r1 g0 g1 g2 g3 f ⊢
      linear_combination (norm := abel) w0 - w1 + r0 - r1 + f - g0 + g1 + g2 - g3

end StrandWords

end WFoamB
