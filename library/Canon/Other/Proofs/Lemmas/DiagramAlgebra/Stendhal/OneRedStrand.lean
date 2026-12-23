import Canon.Other.Proofs.DiagramAlgebra.KLR.ConcatGrading
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.KLR.Relabel
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.Stendhal.RedEmbedding

/-!
# The algebra of one red strand as an image of a KLR algebra

With one red strand, reading the red colour of the extended datum as the red strand gives a map of
degree zero from the KLR algebra of that datum onto `T̃`, in which a dot on the red strand is `0`.

## Main definitions

* `Canon.Stendhal.Triple.ofRedSeq`: the triple of a colour sequence with one red colour.
* `Canon.Stendhal.oneRedMap ν P lam`: the map of algebras.
-/

noncomputable section

namespace Canon.Stendhal

universe u v

variable {I : Type u} {k : Type v} [CommRing k] {D : CartanDatum I}

/-- A black colour stays, a red one is forgotten. -/
def strandOfColour : I ⊕ ℕ → Option I := Sum.elim some fun _ => none

/-- Forgetting the red numbers undoes `colours`. -/
lemma map_strandOfColour_colours : ∀ (m : ℕ) (l : List (Option I)),
    (colours m l).map strandOfColour = l
  | _, [] => rfl
  | m, none :: l => congrArg (none :: ·) (map_strandOfColour_colours (m + 1) l)
  | m, some i :: l => congrArg (some i :: ·) (map_strandOfColour_colours m l)

/-- Left of the only red strand there is no red strand. -/
lemma redCount_left_eq_zero {l l' : List (Option I)} (h : redCount (l ++ l') = 1)
    (h' : none ∈ l') : redCount l = 0 := by
  obtain ⟨a, b, rfl⟩ := List.append_of_mem h'
  rw [← List.append_assoc, redCount_append_cons] at h
  simp only [redCount_eq_card, Multiset.coe_countP, List.countP_append] at h ⊢
  omega

variable {ν : I →₀ ℕ}

/-- The triple of a colour sequence with one red colour. -/
def Triple.ofRedSeq (s : KLR.Seq (redContent ν 1)) : Triple ν 1 where
  val := s.1.map strandOfColour
  coe_val := by
    rw [← Multiset.map_coe, s.2, toMultiset_redContent, Multiset.map_add, Multiset.map_map,
      Multiset.map_map]
    rfl

@[simp] lemma Triple.ofRedSeq_val (s : KLR.Seq (redContent ν 1)) :
    (Triple.ofRedSeq s).1 = s.1.map strandOfColour := rfl

/-- The only red colour is the first. -/
lemma eq_zero_of_mem_redSeq {s : KLR.Seq (redContent ν 1)} {m : ℕ} (h : Sum.inr m ∈ s.1) :
    m = 0 := by
  rw [← Multiset.mem_coe, s.2, toMultiset_redContent, Multiset.mem_add] at h
  rcases h with h | h
  · simp at h
  · simpa using h

/-- Colour sequences with one red colour are triples. -/
lemma Triple.ofRedSeq_bijective : Function.Bijective (Triple.ofRedSeq (ν := ν)) := by
  refine ⟨fun s t h => KLR.Seq.ext ?_, fun w => ⟨w.toSeq, Triple.ext ?_⟩⟩
  · have h' : s.1.map strandOfColour = t.1.map strandOfColour := congrArg Triple.val h
    refine List.ext_getElem? fun q => ?_
    have hq := congrArg (fun l => l[q]?) h'
    simp only [List.getElem?_map] at hq
    rcases hs : s.1[q]? with _ | c <;> rcases ht : t.1[q]? with _ | c'
    · rfl
    all_goals simp only [hs, ht, Option.map_some, Option.map_none, reduceCtorEq, Option.some.injEq]
      at hq ⊢
    rcases c with i | m <;> rcases c' with j | m'
    · simpa [strandOfColour] using hq
    · simp [strandOfColour] at hq
    · simp [strandOfColour] at hq
    · rw [eq_zero_of_mem_redSeq (List.mem_of_getElem? hs),
        eq_zero_of_mem_redSeq (List.mem_of_getElem? ht)]
  · exact map_strandOfColour_colours 0 w.1

/-- Two red colours do not meet. -/
lemma not_red_red {s : KLR.Seq (redContent ν 1)} {l₁ l₂ l₃ : List (I ⊕ ℕ)} {m m' : ℕ}
    (h : s.1 = l₁ ++ Sum.inr m :: (l₂ ++ Sum.inr m' :: l₃)) : False := by
  have hw := (Triple.ofRedSeq s).redCount_eq
  simp only [Triple.ofRedSeq_val, h, List.map_append, List.map_cons, strandOfColour,
    Sum.elim_inr, redCount_append_cons] at hw
  omega

variable (P : KLRParameters D k) (lam : Fin 1 → I → ℕ) (ν)

/-- The values of the generators. -/
def oneRedGen : KLR.Gen (redContent ν 1) → StendhalAlgebra P lam ν
  | .e s => StendhalAlgebra.e P lam (Triple.ofRedSeq s)
  | .x a => StendhalAlgebra.x P lam ν a
  | .tau a => StendhalAlgebra.tau P lam ν a

variable {ν}

open scoped Classical in
/-- The quiver Hecke relations of the extended datum hold among the values. -/
lemma oneRedGen_rel ⦃a b : FreeAlgebra k (KLR.Gen (redContent ν 1))⦄
    (h : KLR.Rel (redParameters P (redValue lam)) (redContent ν 1) a b) :
    FreeAlgebra.lift k (oneRedGen ν P lam) a = FreeAlgebra.lift k (oneRedGen ν P lam) b := by
  have hval : ∀ i, redValue lam 0 i = lam 0 i := fun i => dif_pos Nat.zero_lt_one
  cases h with
  | e_mul_e s t =>
    simp only [map_mul, FreeAlgebra.lift_ι_apply, oneRedGen, StendhalAlgebra.e_mul_e,
      Triple.ofRedSeq_bijective.injective.eq_iff]
    split_ifs <;> simp [oneRedGen]
  | sum_e =>
    simp only [map_sum, FreeAlgebra.lift_ι_apply, oneRedGen, map_one]
    rw [Fintype.sum_bijective _ Triple.ofRedSeq_bijective _ _ fun _ => rfl]
    exact StendhalAlgebra.sum_e P lam
  | x_out a h =>
    rw [size_redContent] at h
    simp [oneRedGen, StendhalAlgebra.x_out P lam h]
  | tau_out a h =>
    rw [size_redContent] at h
    simp [oneRedGen, StendhalAlgebra.tau_out P lam h]
  | x_mul_e a s => simp [oneRedGen, StendhalAlgebra.x_mul_e]
  | tau_mul_e a s =>
    simp only [map_mul, FreeAlgebra.lift_ι_apply, oneRedGen, StendhalAlgebra.tau_mul_e]
    rw [show (Triple.ofRedSeq s).swap a = Triple.ofRedSeq (s.swap a) from
      Triple.ext (KLR.swapAt_map strandOfColour s.1 a)]
  | x_mul_x a b => simp [oneRedGen, StendhalAlgebra.x_mul_x P lam a b]
  | tau_mul_tau a b h => simp [oneRedGen, StendhalAlgebra.tau_mul_tau P lam h]
  | tau_mul_x a b h h' => simp [oneRedGen, StendhalAlgebra.tau_mul_x P lam h h']
  | tau_mul_x_left s l₁ l₂ i j hs =>
    have hw : (Triple.ofRedSeq s).1 = l₁.map strandOfColour ++ strandOfColour i ::
        strandOfColour j :: l₂.map strandOfColour := by simp [hs]
    have hiff : i = j ↔ strandOfColour i = strandOfColour j ∧ strandOfColour i ≠ none := by
      rcases i with i | m <;> rcases j with j | m'
      · simp [strandOfColour]
      · simp [strandOfColour]
      · simp [strandOfColour]
      · exact absurd (not_red_red (l₂ := []) hs) id
    simp only [map_mul, map_sub, FreeAlgebra.lift_ι_apply, oneRedGen,
      apply_ite (FreeAlgebra.lift k (oneRedGen ν P lam)), map_zero]
    rw [StendhalAlgebra.tau_mul_x_left P lam hw (by simp)]
    simp only [← hiff]
    split_ifs <;> rfl
  | x_mul_tau_left s l₁ l₂ i j hs =>
    have hw : (Triple.ofRedSeq s).1 = l₁.map strandOfColour ++ strandOfColour i ::
        strandOfColour j :: l₂.map strandOfColour := by simp [hs]
    have hiff : i = j ↔ strandOfColour i = strandOfColour j ∧ strandOfColour i ≠ none := by
      rcases i with i | m <;> rcases j with j | m'
      · simp [strandOfColour]
      · simp [strandOfColour]
      · simp [strandOfColour]
      · exact absurd (not_red_red (l₂ := []) hs) id
    simp only [map_mul, map_sub, FreeAlgebra.lift_ι_apply, oneRedGen,
      apply_ite (FreeAlgebra.lift k (oneRedGen ν P lam)), map_zero]
    rw [StendhalAlgebra.x_mul_tau_left P lam hw (by simp)]
    simp only [← hiff]
    split_ifs <;> rfl
  | tau_sq s l₁ l₂ i j hs =>
    have hw : (Triple.ofRedSeq s).1 = l₁.map strandOfColour ++ strandOfColour i ::
        strandOfColour j :: l₂.map strandOfColour := by simp [hs]
    have hl : (l₁.map strandOfColour).length = l₁.length := List.length_map _
    simp only [map_mul, FreeAlgebra.lift_ι_apply, oneRedGen, KLR.map_evalPair]
    rcases i with i | m <;> rcases j with j | m'
    · exact StendhalAlgebra.tau_sq_black P lam hw hl.symm
    · obtain rfl := eq_zero_of_mem_redSeq (s := s) (m := m') (by simp [hs])
      have hm : redCount (l₁.map strandOfColour) = ((0 : Fin 1) : ℕ) :=
        redCount_left_eq_zero ((congrArg redCount hw.symm).trans (Triple.ofRedSeq s).redCount_eq)
          (by simp [strandOfColour])
      rw [StendhalAlgebra.tau_sq_black_red P lam hw hm hl.symm]
      have hx : StendhalAlgebra.x P lam ν (l₁.length + 1) *
          StendhalAlgebra.e P lam (Triple.ofRedSeq s) = 0 :=
        StendhalAlgebra.x_red P lam (l₁ := l₁.map strandOfColour ++ [some i])
          (l₂ := l₂.map strandOfColour) (by simp [hs, strandOfColour]) (by simp)
      simp only [redParameters]
      by_cases hn : redValue lam 0 i = 0
      · rw [hval] at hn
        simp [hn, hval, KLR.evalPair_one]
      · rw [if_neg hn, KLR.evalPair_X_pow_add_X_pow, add_mul]
        have hpos : D.d i * redValue lam 0 i = D.d i * redValue lam 0 i - 1 + 1 := by
          have := Nat.mul_pos (D.d_pos i) (Nat.pos_of_ne_zero hn)
          omega
        rw [hpos, pow_succ _ (D.d i * redValue lam 0 i - 1), mul_assoc _ _ (StendhalAlgebra.e P lam
          (Triple.ofRedSeq s)), hx, mul_zero, add_zero, hval]
    · obtain rfl := eq_zero_of_mem_redSeq (s := s) (m := m) (by simp [hs])
      have hm : redCount (l₁.map strandOfColour) = ((0 : Fin 1) : ℕ) :=
        redCount_left_eq_zero ((congrArg redCount hw.symm).trans (Triple.ofRedSeq s).redCount_eq)
          (by simp [strandOfColour])
      rw [StendhalAlgebra.tau_sq_red_black P lam hw hm hl.symm]
      have hx : StendhalAlgebra.x P lam ν l₁.length *
          StendhalAlgebra.e P lam (Triple.ofRedSeq s) = 0 :=
        StendhalAlgebra.x_red P lam (l₁ := l₁.map strandOfColour)
          (l₂ := some j :: l₂.map strandOfColour) (by simp [hs, strandOfColour]) (by simp)
      simp only [redParameters]
      by_cases hn : redValue lam 0 j = 0
      · rw [hval] at hn
        simp [hn, hval, KLR.evalPair_one]
      · rw [if_neg hn, add_comm (MvPolynomial.X (1 : Fin 2) ^ _), KLR.evalPair_X_pow_add_X_pow,
          add_mul]
        have hpos : D.d j * redValue lam 0 j = D.d j * redValue lam 0 j - 1 + 1 := by
          have := Nat.mul_pos (D.d_pos j) (Nat.pos_of_ne_zero hn)
          omega
        rw [hpos, pow_succ _ (D.d j * redValue lam 0 j - 1), mul_assoc _ _ (StendhalAlgebra.e P lam
          (Triple.ofRedSeq s)), hx, mul_zero, zero_add, hval]
    · exact absurd (not_red_red (l₂ := []) hs) id
  | braid s l₁ l₂ i j l hs =>
    have hw : (Triple.ofRedSeq s).1 = l₁.map strandOfColour ++ strandOfColour i ::
        strandOfColour j :: strandOfColour l :: l₂.map strandOfColour := by simp [hs]
    have hl : (l₁.map strandOfColour).length = l₁.length := List.length_map _
    simp only [map_mul, map_sub, FreeAlgebra.lift_ι_apply, oneRedGen, KLR.map_dividedDiff,
      apply_ite (FreeAlgebra.lift k (oneRedGen ν P lam)), map_zero]
    rcases i with i | m
    · rcases l with l | m''
      · rcases j with j | m'
        · rw [StendhalAlgebra.braid_black P lam hw hl.symm]
          simp only [Sum.inl.injEq]
          rfl
        · obtain rfl := eq_zero_of_mem_redSeq (s := s) (m := m') (by simp [hs])
          have hm : redCount (l₁.map strandOfColour) = ((0 : Fin 1) : ℕ) :=
            redCount_left_eq_zero
              ((congrArg redCount hw.symm).trans (Triple.ofRedSeq s).redCount_eq)
              (by simp [strandOfColour])
          rw [StendhalAlgebra.braid_red_middle P lam hw hm hl.symm]
          by_cases hil : i = l
          · subst hil
            simp only [if_true, redParameters]
            by_cases hn : redValue lam 0 i = 0
            · rw [hval] at hn
              simp [hn, hval, KLR.dividedDiff_one]
            · rw [if_neg hn, KLR.dividedDiff_X_pow_add_X_pow, hval]
          · rw [if_neg hil, if_neg fun e => hil (Sum.inl.inj e)]
      · rw [StendhalAlgebra.braid_red_outer P lam hw (.inr rfl) hl.symm, if_neg (by simp)]
    · rw [StendhalAlgebra.braid_red_outer P lam hw (.inl rfl) hl.symm]
      rcases l with l | m''
      · rw [if_neg (by simp)]
      · exact absurd (not_red_red (l₂ := [j]) (by simpa using hs)) id

variable (ν) in
/-- The map of algebras that reads the one red colour as the red strand. -/
def oneRedMap : KLR.KLRAlgebra (redParameters P (redValue lam)) (redContent ν 1) →ₐ[k]
    StendhalAlgebra P lam ν :=
  KLR.lift (oneRedGen ν P lam) (oneRedGen_rel P lam)

@[simp] lemma oneRedMap_e (s : KLR.Seq (redContent ν 1)) :
    oneRedMap ν P lam (KLR.e (redParameters P (redValue lam)) s) =
      StendhalAlgebra.e P lam (Triple.ofRedSeq s) :=
  KLR.lift_mk _ _ _

@[simp] lemma oneRedMap_x (a : ℕ) :
    oneRedMap ν P lam (KLR.x (redParameters P (redValue lam)) _ a) =
      StendhalAlgebra.x P lam ν a :=
  KLR.lift_mk _ _ _

@[simp] lemma oneRedMap_tau (a : ℕ) :
    oneRedMap ν P lam (KLR.tau (redParameters P (redValue lam)) _ a) =
      StendhalAlgebra.tau P lam ν a :=
  KLR.lift_mk _ _ _

/-- A crossing of the extended datum has the degree of the Stendhal crossing. -/
lemma crossingDegree_ofRedSeq (s : KLR.Seq (redContent ν 1)) (a : ℕ) :
    crossingDegree D lam (Triple.ofRedSeq s).1 a =
      KLR.crossingDegree (redDatum D (redValue lam)) s.1 a := by
  have hs : ∀ m, some (Sum.inr m) = s.1[a]? ∨ some (Sum.inr m) = s.1[a + 1]? → m = 0 := by
    rintro m (h | h) <;> exact eq_zero_of_mem_redSeq (List.mem_of_getElem? h.symm)
  have hcount : ∀ m, some (Sum.inr m) = s.1[a]? ∨ some (Sum.inr m) = s.1[a + 1]? →
      redCount (((s.1.map strandOfColour).take a)) = 0 := by
    refine fun m h => redCount_left_eq_zero (l' := (s.1.map strandOfColour).drop a) ?_ ?_
    · rw [List.take_append_drop, ← Triple.ofRedSeq_val, Triple.redCount_eq]
    · rw [List.mem_iff_getElem?]
      rcases h with h | h
      · exact ⟨0, by simp [← h, strandOfColour]⟩
      · exact ⟨1, by simp [← h, strandOfColour]⟩
  simp only [crossingDegree, KLR.crossingDegree, Triple.ofRedSeq_val, List.getElem?_map]
  rcases h₀ : s.1[a]? with _ | ⟨i | m⟩ <;> rcases h₁ : s.1[a + 1]? with _ | ⟨j | m'⟩ <;>
    simp [strandOfColour, CartanDatum.dot, redDatum]
  · have h := hcount m' (.inr h₁.symm)
    simp only [strandOfColour] at h
    rw [h, hs m' (.inr h₁.symm)]
    simp
  · have h := hcount m (.inl h₀.symm)
    simp only [strandOfColour] at h
    rw [h, hs m (.inl h₀.symm)]
    simp
  · obtain ⟨ha, e₁⟩ := List.getElem?_eq_some_iff.1 h₁
    obtain ⟨ha₀, e₀⟩ := List.getElem?_eq_some_iff.1 h₀
    exact absurd (not_red_red (l₁ := s.1.take a) (l₂ := []) (l₃ := s.1.drop (a + 2)) (m := m)
      (m' := m') (by
        rw [List.nil_append, ← e₀, ← e₁, ← List.drop_eq_getElem_cons,
          ← List.drop_eq_getElem_cons,
          List.take_append_drop])) id

/-- The map has degree zero. -/
lemma oneRedMap_mem_degreePiece {n : ℤ}
    {r : KLR.KLRAlgebra (redParameters P (redValue lam)) (redContent ν 1)}
    (hr : r ∈ KLR.degreePiece (redParameters P (redValue lam)) (redContent ν 1) n) :
    oneRedMap ν P lam r ∈ StendhalAlgebra.degreePiece P lam ν n := by
  refine KLR.map_mem_of_generators _ (StendhalAlgebra.degreePiece P lam ν)
    (fun _ _ _ _ hy hz => SetLike.GradedMul.mul_mem hy hz) (oneRedMap ν P lam).toNonUnitalAlgHom
    ?_ (fun s => ?_) (fun a s => ?_) (fun a s => ?_) hr
  · show oneRedMap ν P lam 1 ∈ _
    rw [map_one]
    exact SetLike.GradedOne.one_mem (A := StendhalAlgebra.degreePiece P lam ν)
  · show oneRedMap ν P lam _ ∈ _
    rw [oneRedMap_e]
    exact Submodule.subset_span (HasDegree.e _)
  · show oneRedMap ν P lam _ ∈ _
    rw [map_mul, oneRedMap_x, oneRedMap_e]
    rcases h : s.1[a]? with _ | ⟨i | m⟩
    · rw [StendhalAlgebra.x_out P lam (by
        have := List.getElem?_eq_none_iff.1 h
        rwa [KLR.Seq.length_eq, size_redContent] at this), zero_mul]
      exact zero_mem _
    · have hm : StendhalAlgebra.x P lam ν a * StendhalAlgebra.e P lam (Triple.ofRedSeq s) ∈
          StendhalAlgebra.degreePiece P lam ν (dotDegree D (Triple.ofRedSeq s).1 a) :=
        Submodule.subset_span (HasDegree.x a _)
      convert hm using 2
      simp [dotDegree, KLR.dotDegree, h, strandOfColour, CartanDatum.dot, redDatum]
    · obtain ⟨ha, e⟩ := List.getElem?_eq_some_iff.1 h
      have hsplit : s.1 = s.1.take a ++ Sum.inr m :: s.1.drop (a + 1) := by
        rw [← e, ← List.drop_eq_getElem_cons, List.take_append_drop]
      rw [StendhalAlgebra.x_red P lam (l₁ := (s.1.take a).map strandOfColour)
        (l₂ := (s.1.drop (a + 1)).map strandOfColour) (by
          rw [Triple.ofRedSeq_val]
          conv_lhs => rw [hsplit]
          simp [strandOfColour])
        (by rw [List.length_map, List.length_take]; omega)]
      exact zero_mem _
  · show oneRedMap ν P lam _ ∈ _
    rw [map_mul, oneRedMap_tau, oneRedMap_e]
    have hm : StendhalAlgebra.tau P lam ν a * StendhalAlgebra.e P lam (Triple.ofRedSeq s) ∈
        StendhalAlgebra.degreePiece P lam ν (crossingDegree D lam (Triple.ofRedSeq s).1 a) :=
      Submodule.subset_span (HasDegree.tau a _)
    rwa [← crossingDegree_ofRedSeq]

end Canon.Stendhal

end
