import Canon.Lemmas.QuantumGroup.Positivity.Operators.JuxtOperators
import Canon.Lemmas.QuantumGroup.Positivity.Operators.ShuffleWords
import Canon.Lemmas.QuantumGroup.Positivity.Operators.VarLayout
import Canon.Lemmas.QuantumGroup.Positivity.Operators.YoungShuffle

/-!
# Restriction of the object of a word

The operators from the concatenations to a word `w` of weight `ν' + ν''` are free over the
juxtapositions: one generator for each term of the comultiplication of `w` in these weights, from
the concatenation of its two subwords, of degree the power of `q` of the term.

* `QuantumGroup.PositivityRoute.RestrictionBasis`: such a system of generators.
* `QuantumGroup.PositivityRoute.nonempty_restrictionBasis`: its existence.
-/

open MvPolynomial

noncomputable section

namespace QuantumGroup

namespace PositivityRoute

variable {I : Type} [Fintype I] [LinearOrder I] (C : CartanDatum I) {ν' ν'' : I → ℕ}

/-- Generators of the operators from concatenations to a word over the juxtapositions, one for
each term of its comultiplication in the two weights. -/
structure RestrictionBasis (w : Word (ν' + ν'')) where
  /-- The terms. -/
  index : Type
  /-- There are finitely many terms. -/
  [fintype : Fintype index]
  /-- The two subwords of a term. -/
  word : index → Word ν' × Word ν''
  /-- The power of `q` of a term. -/
  degree : index → ℤ
  /-- The generator of a term. -/
  map : index → Module.End ℝ (Pol (ν' + ν''))
  /-- The generators are operators of the degrees of their terms. -/
  map_mem : ∀ k, map k ∈ gradedOperators C (ν' + ν'')
    (appendWord ν' ν'' (word k).1 (word k).2) w (degree k)
  /-- The generators generate. -/
  exists_eq_sum : ∀ (v : Word ν' × Word ν'') (N : ℤ) (F : Module.End ℝ (Pol (ν' + ν''))),
    F ∈ gradedOperators C (ν' + ν'') (appendWord ν' ν'' v.1 v.2) w N →
      ∃ X : index → Module.End ℝ (Pol (ν' + ν'')),
        (∀ k, X k ∈ juxtHom C ν' ν'' v (word k) (N - degree k)) ∧ F = ∑ k, map k * X k
  /-- The generators are independent. -/
  eq_zero_of_sum : ∀ (v : Word ν' × Word ν'') (X : index → Module.End ℝ (Pol (ν' + ν''))),
    (∀ k, X k ∈ juxtOperators C ν' ν'' v (word k)) → ∑ k, map k * X k = 0 → X = 0
  /-- The terms are those of the comultiplication of the word in the two weights. -/
  terms_eq : (Finset.univ.val.map fun k => (((word k).1.1, (word k).2.1), degree k)) =
    (((splits C w.1).filter fun s => decide (∀ i, s.1.1.count i = ν' i)) :
      Multiset ((List I × List I) × ℤ))

instance RestrictionBasis.instFintypeIndex {w : Word (ν' + ν'')} (R : RestrictionBasis C w) :
    Fintype R.index :=
  R.fintype

/-- An element of a sum of submodules is one in a given term plus one in the others. -/
theorem exists_add_of_mem_iSup {ι M : Type*} [AddCommGroup M] [Module ℝ M] {p : ι → Submodule ℝ M}
    {x : M} (hx : x ∈ ⨆ i, p i) (N : ι) :
    ∃ y ∈ p N, ∃ z ∈ ⨆ (i) (_ : i ≠ N), p i, x = y + z := by
  rw [iSup_split_single p N, Submodule.mem_sup] at hx
  obtain ⟨y, hy, z, hz, rfl⟩ := hx
  exact ⟨y, hy, z, hz, rfl⟩

/-- A sum over the filtered list is a sum of the selected values. -/
theorem sum_map_filter_eq_sum_map_ite {α M : Type*} [AddCommMonoid M] (p : α → Bool) (G : α → M)
    (L : List α) :
    ((L.filter p).map G).sum = (L.map fun a => if p a then G a else 0).sum := by
  induction L with
  | nil => simp
  | cons a L ih => by_cases h : p a <;> simp [h, ih]

/-- A sum of generators after juxtapositions that has one degree is the sum of the parts of the
matching degrees. -/
theorem exists_homogeneous_sum (hC : ∀ i, C.pairing i i = 2) {κ : Type*} [Fintype κ]
    {w : Word (ν' + ν'')} {v : Word ν' × Word ν''} {u : κ → Word ν' × Word ν''} {d : κ → ℤ}
    {ι : κ → Module.End ℝ (Pol (ν' + ν''))}
    (hι : ∀ k, ι k ∈ gradedOperators C (ν' + ν'') (appendWord ν' ν'' (u k).1 (u k).2) w (d k))
    {N : ℤ} {X : κ → Module.End ℝ (Pol (ν' + ν''))}
    (hX : ∀ k, X k ∈ juxtOperators C ν' ν'' v (u k))
    (hN : ∑ k, ι k * X k ∈ shiftMaps C (ν' + ν'') (appendWord ν' ν'' v.1 v.2) w N) :
    ∃ Y : κ → Module.End ℝ (Pol (ν' + ν'')),
      (∀ k, Y k ∈ juxtHom C ν' ν'' v (u k) (N - d k)) ∧ ∑ k, ι k * X k = ∑ k, ι k * Y k := by
  choose Y hY Z hZ hXYZ using fun k =>
    exists_add_of_mem_iSup (juxtOperators_le_iSup_juxtHom C hC v (u k) (hX k)) (N - d k)
  have hmul : ∀ k M (A : Module.End ℝ (Pol (ν' + ν''))), A ∈ juxtHom C ν' ν'' v (u k) M →
      ι k * A ∈ shiftMaps C (ν' + ν'') (appendWord ν' ν'' v.1 v.2) w (M + d k) := fun k M A hA =>
    (mul_mem_gradedOperators C hC (juxtHom_le_gradedOperators C hC v (u k) M hA) (hι k)).2
  have hYmem : ∀ k,
      ι k * Y k ∈ shiftMaps C (ν' + ν'') (appendWord ν' ν'' v.1 v.2) w N := fun k => by
    simpa using hmul k _ _ (hY k)
  have hsum : ∑ k, ι k * X k = ∑ k, ι k * Y k + ∑ k, ι k * Z k := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by rw [hXYZ k, mul_add]
  refine ⟨Y, hY, ?_⟩
  rw [hsum, add_eq_left]
  refine eq_zero_of_mem_shiftMaps_of_mem_iSup C (w := appendWord ν' ν'' v.1 v.2) (w' := w) (N := N)
    ?_ (Submodule.sum_mem _ fun k _ => ?_)
  · rw [hsum] at hN
    have h := sub_mem hN (Submodule.sum_mem _ fun k (_ : k ∈ Finset.univ) => hYmem k)
    rwa [add_sub_cancel_left] at h
  · have hle : (⨆ (M) (_ : M ≠ N - d k), juxtHom C ν' ν'' v (u k) M) ≤
        (⨆ (M) (_ : M ≠ N), shiftMaps C (ν' + ν'') (appendWord ν' ν'' v.1 v.2) w M).comap
          (LinearMap.mulLeft ℝ (ι k)) :=
      iSup₂_le fun M hM A hA => Submodule.mem_comap.2 <|
        Submodule.mem_iSup_of_mem (M + d k) <| Submodule.mem_iSup_of_mem (by omega) (hmul k M A hA)
    exact hle (hZ k)

/-- The generators in the empty weight. -/
theorem nonempty_restrictionBasis_of_isEmpty (hC : ∀ i, C.pairing i i = 2)
    (w : Word (ν' + ν'')) [IsEmpty (Var (ν' + ν''))] : Nonempty (RestrictionBasis C w) := by
  have hz : ∀ i, ν' i + ν'' i = 0 := fun i => Nat.eq_zero_of_not_pos fun h =>
    (IsEmpty.false (⟨i, ⟨0, h⟩⟩ : Var (ν' + ν''))).elim
  have hnil : ∀ {ν : I → ℕ} (x : Word ν), (∀ i, ν i = 0) → x.1 = [] := fun x h =>
    List.eq_nil_iff_forall_not_mem.2 fun i hi => by
      have := List.count_pos_iff.2 hi
      rw [x.2, h] at this
      exact lt_irrefl _ this
  let u : Word ν' × Word ν'' :=
    (⟨[], fun i => by have := hz i; simp; omega⟩, ⟨[], fun i => by have := hz i; simp; omega⟩)
  have hu : ∀ v : Word ν' × Word ν'', v = u := fun v => Prod.ext
    (Subtype.ext (hnil _ fun i => by have := hz i; omega))
    (Subtype.ext (hnil _ fun i => by have := hz i; omega))
  have hw : appendWord ν' ν'' u.1 u.2 = w := Subtype.ext (hnil w fun i => hz i).symm
  refine ⟨{ index := Unit, word := fun _ => u, degree := fun _ => 0, map := fun _ => 1,
            map_mem := fun _ => ?_, exists_eq_sum := fun v N F hF => ?_,
            eq_zero_of_sum := fun v X _ h => ?_, terms_eq := ?_ }⟩
  · rw [hw]
    exact one_mem_gradedOperators C w
  · have hFj : F ∈ juxtOperators C ν' ν'' v u := by
      refine (mem_juxtOperators_iff C hC).2 ⟨fun s _ x => ?_, fun x => ?_⟩
      · obtain ⟨r, rfl⟩ := C_surjective (R := ℝ) (Var (ν' + ν'')) s
        rw [C_mul', map_smul, C_mul']
      · have h := operators_dvd C _ hF.1 x
        rwa [hu v, hw]  at h ⊢
    obtain ⟨Y, hY, hsum⟩ := exists_homogeneous_sum C hC (κ := Unit) (u := fun _ => u)
      (d := fun _ => 0) (ι := fun _ => 1) (w := w) (X := fun _ => F) (N := N)
      (fun _ => by rw [hw]; exact one_mem_gradedOperators C w) (fun _ => hFj)
      (by simpa using hF.2)
    exact ⟨Y, hY, by simpa using hsum⟩
  · funext k
    simpa using h
  · have hν : ∀ i, ν' i = 0 := fun i => Nat.eq_zero_of_add_eq_zero_right (hz i)
    simp [u, hnil w (fun i => hz i), splits_nil, hν]

/-- The generators for an ordering of the variables. -/
theorem nonempty_restrictionBasis_of_equiv (hC : ∀ i, C.pairing i i = 2) {n : ℕ}
    {e : Var (ν' + ν'') ≃ Fin (n + 1)} (he : IsVarOrder e) (w : Word (ν' + ν'')) :
    Nonempty (RestrictionBasis C w) := by
  classical
  set c := varColour e with hc_def
  set β := partBit e with hβ_def
  have hc : Monotone (Young.refine' c β) := he.monotone_refine'
  have hc' : Monotone c := he.monotone_varColour
  set p' := wordLayout e w with hp'_def
  have hp' : Young.IsLayout c p' := he.isLayout_wordLayout w
  obtain ⟨ι, hι, hbasis⟩ := Young.exists_shuffleBasis (R := ℝ) (β := β) (arrows C) hc
    (fun i => arrows_eq_zero C (lt_irrefl i)) hp'
  have hcard := card_partBit e
  let f := Young.layoutWord c p'
  let b := fun σ : Young.Shuffle c β => Young.bitVector β p' σ.1
  let u : Young.Shuffle c β → Word ν' × Word ν'' := fun σ =>
    (⟨selectLetters f (b σ) false, fun i => (Young.count_selectLetters f (b σ) false i).trans
        ((Young.count_bitVector σ.2.1 i false).trans (hcard i).1)⟩,
      ⟨selectLetters f (b σ) true, fun i => (Young.count_selectLetters f (b σ) true i).trans
        ((Young.count_bitVector σ.2.1 i true).trans (hcard i).2)⟩)
  have hmid : ∀ σ, wordLayout e (appendWord ν' ν'' (u σ).1 (u σ).2) =
      Young.concatLayout β (p' * σ.1) := fun σ =>
    Young.IsLayout.ext_of_layoutWord hc' (he.isLayout_wordLayout _)
      (Young.isLayout_concatLayout hc hp' σ.2) <| List.ofFn_injective <| by
        rw [ofFn_layoutWord_wordLayout, Young.ofFn_layoutWord_concatLayout σ.2.1]
        rfl
  have hmem : ∀ σ, (toFinEnd e).symm (ι σ) ∈ gradedOperators C (ν' + ν'')
      (appendWord ν' ν'' (u σ).1 (u σ).2) w (splitDegree C f (b σ)) := fun σ => by
    refine ⟨(mem_operators_iff C hC).2
      ⟨(isSymmetricLinear_toFinEnd_iff e _).1 ?_, (dvd_toFinEnd_iff e _ _ _).1 fun g => ?_⟩, ?_⟩
    · rw [LinearEquiv.apply_symm_apply]
      exact fun s hs g => (hι σ).1.linear hs g
    · rw [LinearEquiv.apply_symm_apply, rename_entryRoots, rename_entryRoots, hmid]
      have h := (hι σ).1.dvd g
      rwa [coeff_zero_lineProduct, coeff_zero_lineProduct] at h
    · have hs : ShiftsDegree ((toFinEnd e).symm (ι σ))
          (Young.crossingShift c (arrows C) (Young.concatLayout β (p' * σ.1)) p' σ.1) :=
        (hι σ).2.map (renameEquiv ℝ e).symm (fun h => h.rename_isHomogeneous)
          (fun h => h.rename_isHomogeneous)
      have h := mem_shiftMaps_of_shiftsDegree C (appendWord ν' ν'' (u σ).1 (u σ).2) w hs
      rwa [operatorDegree, natDegree_entryProduct C e, natDegree_entryProduct C e, hmid,
        Young.crossingShift_shuffle C hC (arrows C) (fun i k h => pairing_eq_neg_arrows C h) hc
          hp' σ.2] at h
  have hinner : ∀ (v : Word ν' × Word ν'') σ (X : Module.End ℝ (Pol (ν' + ν''))),
      X ∈ juxtOperators C ν' ν'' v (u σ) ↔
        Young.IsInnerOperator c β (arrows C) (wordLayout e (appendWord ν' ν'' v.1 v.2))
          (Young.concatLayout β (p' * σ.1)) (toFinEnd e X) := fun v σ X => by
    rw [mem_juxtOperators_iff C hC, Young.IsInnerOperator, ← hmid, ← rename_entryRoots,
      ← rename_entryRoots, dvd_toFinEnd_iff, isSymmetricLinear_refine_toFinEnd_iff]
  refine ⟨{ index := Young.Shuffle c β, word := u, degree := fun σ => splitDegree C f (b σ),
            map := fun σ => (toFinEnd e).symm (ι σ), map_mem := hmem,
            exists_eq_sum := fun v N F hF => ?_, eq_zero_of_sum := fun v X hX h => ?_,
            terms_eq := ?_ }⟩
  · have hF' := (mem_operators_iff C hC).1 hF.1
    obtain ⟨X, hX, hFX⟩ := (hbasis _ (he.isLayout_wordLayout _)
        (isConcat_wordLayout_appendWord e v.1 v.2)).1 (toFinEnd e F)
      ((isSymmetricLinear_toFinEnd_iff e F).2 hF'.1) fun g => by
        rw [← rename_entryRoots, ← rename_entryRoots]
        exact (dvd_toFinEnd_iff e F _ _).2 hF'.2 g
    have hsum : F = ∑ σ, (toFinEnd e).symm (ι σ) * (toFinEnd e).symm (X σ) :=
      (toFinEnd e).injective <| by
        simp only [map_sum, toFinEnd_mul, LinearEquiv.apply_symm_apply]
        exact hFX
    obtain ⟨Y, hY, hXY⟩ := exists_homogeneous_sum C hC (v := v) hmem
      (X := fun σ => (toFinEnd e).symm (X σ)) (N := N)
      (fun σ => (hinner v σ _).2 (by rw [LinearEquiv.apply_symm_apply]; exact hX σ))
      (hsum ▸ hF.2)
    exact ⟨Y, hY, hsum.trans hXY⟩
  · have h0 := (hbasis _ (he.isLayout_wordLayout _)
      (isConcat_wordLayout_appendWord e v.1 v.2)).2 (fun σ => toFinEnd e (X σ))
      (fun σ => (hinner v σ _).1 (hX σ)) <| by
        have h' := congrArg (toFinEnd e) h
        simpa only [map_sum, map_zero, toFinEnd_mul, LinearEquiv.apply_symm_apply] using h'
    funext σ
    exact (toFinEnd e).injective ((congrFun h0 σ).trans (map_zero _).symm)
  · have key : ∀ G : (List I × List I) × ℤ → Multiset ((List I × List I) × ℤ),
        ∑ σ, G ((((u σ).1.1), (u σ).2.1), splitDegree C f (b σ)) =
          (((splits C w.1).filter fun s => decide (∀ i, s.1.1.count i = ν' i)).map G).sum := by
      intro G
      rw [sum_map_filter_eq_sum_map_ite, ← ofFn_layoutWord_wordLayout e w, sum_map_splits,
        Young.sum_shuffle hc p' fun b =>
          G ((selectLetters f b false, selectLetters f b true), splitDegree C f b)]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp only [decide_eq_true_eq, Young.count_selectLetters, (hcard _).1, f, c, β, p']
    have h := key fun s => {s}
    rw [Finset.sum_eq_multiset_sum] at h
    rw [← Multiset.sum_map_singleton (Finset.univ.val.map _), Multiset.map_map]
    exact h.trans ((Multiset.sum_coe _).symm.trans
      ((congrArg Multiset.sum (Multiset.map_coe _ _).symm).trans (Multiset.sum_map_singleton _)))

/-- Every word has generators of the operators from concatenations over the juxtapositions. -/
theorem nonempty_restrictionBasis (hC : ∀ i, C.pairing i i = 2) (w : Word (ν' + ν'')) :
    Nonempty (RestrictionBasis C w) := by
  rcases Nat.eq_zero_or_eq_succ_pred (Fintype.card (Var (ν' + ν''))) with h | h
  · have := Fintype.card_eq_zero_iff.1 h
    exact nonempty_restrictionBasis_of_isEmpty C hC w
  · obtain ⟨e, he⟩ := exists_isVarOrder h
    exact nonempty_restrictionBasis_of_equiv C hC he w

end PositivityRoute

end QuantumGroup

end
