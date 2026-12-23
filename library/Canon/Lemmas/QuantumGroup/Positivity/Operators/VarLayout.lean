import Canon.Lemmas.QuantumGroup.Positivity.Operators.Words
import Canon.Lemmas.QuantumGroup.Positivity.Operators.ShuffleWords
import Canon.Lemmas.QuantumGroup.Positivity.Operators.YoungShuffle
import Canon.Lemmas.QuantumGroup.Positivity.Operators.Juxtaposition

/-!
# Words as layouts

An ordering of the variables of weight `ν` by vertex and level makes a word a layout of the
variables and makes the operators between words operators between layouts.  For a sum of two
weights the low levels form the low part.

* `QuantumGroup.PositivityRoute.IsVarOrder`: the orderings.
* `QuantumGroup.PositivityRoute.wordLayout`: the layout of a word.
* `QuantumGroup.PositivityRoute.toFinEnd`: the transport of operators.
-/

open MvPolynomial

noncomputable section

namespace QuantumGroup

namespace PositivityRoute

variable {I : Type} [Fintype I] [LinearOrder I] {ν : I → ℕ} {n : ℕ}

/-- An ordering of the variables by vertex and level. -/
def IsVarOrder (e : Var ν ≃ Fin (n + 1)) : Prop :=
  ∀ v w, e v ≤ e w → v.1 < w.1 ∨ (v.1 = w.1 ∧ (v.2 : ℕ) ≤ w.2)

theorem exists_isVarOrder (h : Fintype.card (Var ν) = n + 1) :
    ∃ e : Var ν ≃ Fin (n + 1), IsVarOrder e := by
  let o : Fin (n + 1) ≃o (Σₗ i, Fin (ν i)) :=
    monoEquivOfFin _ ((Fintype.card_congr toLex.symm).trans h)
  refine ⟨toLex.trans o.symm.toEquiv, fun v w hvw => ?_⟩
  have h' : toLex v ≤ toLex w := o.symm.le_iff_le.1 hvw
  obtain ⟨i, r⟩ := v
  obtain ⟨k, s⟩ := w
  rcases Sigma.Lex.le_def.1 h' with h' | ⟨h', hr⟩
  · exact Or.inl h'
  · obtain rfl : i = k := h'
    exact Or.inr ⟨rfl, hr⟩

/-- The colour of a variable in an ordering. -/
def varColour (e : Var ν ≃ Fin (n + 1)) (x : Fin (n + 1)) : I := (e.symm x).1

omit [Fintype I] [LinearOrder I] in
@[simp]
theorem varColour_apply (e : Var ν ≃ Fin (n + 1)) (v : Var ν) : varColour e (e v) = v.1 := by
  simp [varColour]

omit [Fintype I] in
theorem IsVarOrder.monotone_varColour {e : Var ν ≃ Fin (n + 1)} (he : IsVarOrder e) :
    Monotone (varColour e) := fun x y h => by
  rcases he (e.symm x) (e.symm y) (by simpa using h) with h' | h'
  · exact h'.le
  · exact h'.1.le

omit [LinearOrder I] in
theorem card_eq_of_varOrder (e : Var ν ≃ Fin (n + 1)) : ∑ i, ν i = n + 1 := by
  simpa [Fintype.card_sigma] using Fintype.card_congr e

/-- The layout of a word. -/
def wordLayout (e : Var ν ≃ Fin (n + 1)) (w : Word ν) : Equiv.Perm (Fin (n + 1)) :=
  (e.symm.trans (Equiv.ofBijective _ (place_bijective w))).trans
    (finCongr (card_eq_of_varOrder e))

theorem wordLayout_apply (e : Var ν ≃ Fin (n + 1)) (w : Word ν) (v : Var ν) :
    (wordLayout e w (e v) : ℕ) = place w v := by
  simp [wordLayout]

theorem wordLayout_lt_iff (e : Var ν ≃ Fin (n + 1)) (w : Word ν) (v v' : Var ν) :
    wordLayout e w (e v) < wordLayout e w (e v') ↔ place w v < place w v' := by
  rw [Fin.lt_def, Fin.lt_def, wordLayout_apply, wordLayout_apply]

theorem IsVarOrder.isLayout_wordLayout {e : Var ν ≃ Fin (n + 1)} (he : IsVarOrder e)
    (w : Word ν) : Young.IsLayout (varColour e) (wordLayout e w) := by
  intro x y hxy hlt
  obtain ⟨⟨i, r⟩, rfl⟩ := e.surjective x
  obtain ⟨⟨k, s⟩, rfl⟩ := e.surjective y
  rw [varColour_apply, varColour_apply] at hxy
  obtain rfl : i = k := hxy
  rw [wordLayout_lt_iff]
  refine place_lt_place w ?_
  rcases he _ _ hlt.le with h | ⟨-, h⟩
  · exact absurd h (lt_irrefl i)
  · refine lt_of_le_of_ne h fun e' => hlt.ne ?_
    rw [e']

/-- The word of the layout of a word. -/
theorem ofFn_layoutWord_wordLayout (e : Var ν ≃ Fin (n + 1)) (w : Word ν) :
    List.ofFn (Young.layoutWord (varColour e) (wordLayout e w)) = w.1 := by
  conv_rhs => rw [← ofFn_letter w]
  rw [List.ofFn_congr (card_eq_of_varOrder e).symm]
  congr 1
  funext a
  obtain ⟨v, rfl⟩ := (place_bijective w).2 a
  rw [letter_place]
  have h : (Fin.cast (card_eq_of_varOrder e) (place w v) : Fin (n + 1)) = wordLayout e w (e v) :=
    Fin.ext (wordLayout_apply e w v).symm
  simp [h, Young.layoutWord]

variable (C : CartanDatum I)

/-- The entry product of a word in an ordering of the variables. -/
theorem map_rename_entryProduct (e : Var ν ≃ Fin (n + 1)) (w : Word ν) :
    (entryProduct C ν w Polynomial.X).map (rename (R := ℝ) e).toRingHom =
      lineProduct (varColour e) (arrows C) (entries (varColour e) (wordLayout e w)) := by
  classical
  rw [entryProduct_eq_lineProduct, lineProduct, lineProduct, Polynomial.map_prod]
  refine Finset.prod_equiv (e.prodCongr e) (fun z => ?_) fun z _ => ?_
  · simp only [mem_entries, Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd, varColour_apply,
      wordLayout_lt_iff]
  · simp [Polynomial.map_pow]

/-- The roots of a word in an ordering of the variables. -/
theorem rename_entryRoots (e : Var ν ≃ Fin (n + 1)) (w : Word ν) :
    rename e (entryRoots C ν w) =
      rootProduct (varColour e) (arrows C) (entries (varColour e) (wordLayout e w)) := by
  rw [← coeff_zero_lineProduct, ← map_rename_entryProduct, Polynomial.coeff_map]
  rfl

/-- The number of entries of a word in an ordering of the variables. -/
theorem natDegree_entryProduct (e : Var ν ≃ Fin (n + 1)) (w : Word ν) :
    (entryProduct C ν w Polynomial.X).natDegree =
      ∑ z ∈ entries (varColour e) (wordLayout e w),
        arrows C (varColour e z.1) (varColour e z.2) := by
  rw [← sum_entries_eq_natDegree, ← map_rename_entryProduct]
  exact (Polynomial.natDegree_map_eq_of_injective
    (f := (rename (R := ℝ) e).toRingHom) (rename_injective _ e.injective) _).symm

omit [Fintype I] [LinearOrder I] in
/-- Operators on the polynomials in an ordering of the variables. -/
def toFinEnd (e : Var ν ≃ Fin (n + 1)) :
    Module.End ℝ (Pol ν) ≃ₗ[ℝ] Module.End ℝ (MvPolynomial (Fin (n + 1)) ℝ) :=
  (renameEquiv ℝ e).toLinearEquiv.conj

omit [Fintype I] [LinearOrder I] in
theorem toFinEnd_apply (e : Var ν ≃ Fin (n + 1)) (F : Module.End ℝ (Pol ν))
    (f : MvPolynomial (Fin (n + 1)) ℝ) :
    toFinEnd e F f = rename e (F (rename e.symm f)) := rfl

omit [Fintype I] [LinearOrder I] in
theorem toFinEnd_mul (e : Var ν ≃ Fin (n + 1)) (F G : Module.End ℝ (Pol ν)) :
    toFinEnd e (F * G) = toFinEnd e F * toFinEnd e G :=
  LinearMap.ext fun f => by simp [toFinEnd_apply, rename_rename]

omit [Fintype I] [LinearOrder I] in
/-- Polynomials symmetric at every vertex are colour symmetric, and conversely. -/
theorem isColourSymmetric_rename_iff [Fintype I] [LinearOrder I] (e : Var ν ≃ Fin (n + 1))
    (s : Pol ν) :
    Young.IsColourSymmetric (varColour e) (rename e s) ↔ s ∈ symmetricPart ν := by
  constructor
  · intro hs σ
    have h := congrArg (rename e.symm) (hs (e.permCongr (levelPerm ν σ)) fun x => by
      obtain ⟨v, rfl⟩ := e.surjective x
      simp [Equiv.permCongr_apply, levelPerm])
    simp only [rename_rename] at h
    have h1 : (⇑e.symm ∘ ⇑(e.permCongr (levelPerm ν σ))) ∘ ⇑e =
        fun v : Var ν => (⟨v.1, σ v.1 v.2⟩ : Var ν) := funext fun v => by simp [levelPerm]
    rw [Function.comp_assoc] at h1
    rw [h1, Equiv.symm_comp_self, rename_id_apply] at h
    exact h
  · intro hs u hu
    obtain ⟨σ, hσ⟩ := exists_levelPerm ν (u := e.symm.permCongr u) fun v => by
      have h := hu (e v)
      simpa [Equiv.permCongr_apply, varColour] using h
    conv_rhs => rw [← hs σ, ← hσ, rename_rename]
    rw [rename_rename]
    congr 2
    funext v
    simp [Equiv.permCongr_apply]

omit [Fintype I] [LinearOrder I] in
theorem rename_rename_symm (e : Var ν ≃ Fin (n + 1)) (s : MvPolynomial (Fin (n + 1)) ℝ) :
    rename e (rename e.symm s) = s := by
  rw [rename_rename, Equiv.self_comp_symm, rename_id_apply]

/-- Transport keeps linearity over the symmetric polynomials. -/
theorem isSymmetricLinear_toFinEnd_iff (e : Var ν ≃ Fin (n + 1)) (F : Module.End ℝ (Pol ν)) :
    Young.IsSymmetricLinear (varColour e) (toFinEnd e F) ↔
      ∀ s ∈ symmetricPart ν, ∀ f, F (s * f) = s * F f := by
  refine ⟨fun h s hs f => ?_, fun h s hs f => ?_⟩
  · have h' := h _ ((isColourSymmetric_rename_iff e s).2 hs) (rename e f)
    simp only [toFinEnd_apply, map_mul, rename_rename, Equiv.symm_comp_self, rename_id_apply]
      at h'
    exact rename_injective _ e.injective (h'.trans (map_mul _ _ _).symm)
  · have hs' : rename e.symm s ∈ symmetricPart ν := by
      rwa [← isColourSymmetric_rename_iff e, rename_rename_symm]
    rw [toFinEnd_apply, toFinEnd_apply, map_mul, h _ hs', map_mul, rename_rename_symm]

omit [Fintype I] [LinearOrder I] in
/-- Transport keeps divisibilities. -/
theorem dvd_toFinEnd_iff (e : Var ν ≃ Fin (n + 1)) (F : Module.End ℝ (Pol ν)) (d g : Pol ν) :
    (∀ f, rename e g ∣ toFinEnd e F (rename e d * f)) ↔ ∀ f, g ∣ F (d * f) := by
  refine ⟨fun h f => ?_, fun h f => ?_⟩
  · have h' := map_dvd (rename (R := ℝ) e.symm) (h (rename e f))
    simpa [toFinEnd_apply, rename_rename] using h'
  · have h' := map_dvd (rename (R := ℝ) e) (h (rename e.symm f))
    simpa [toFinEnd_apply, rename_rename] using h'

section Parts

variable {ν' ν'' : I → ℕ} (e : Var (ν' + ν'') ≃ Fin (n + 1))

/-- The high levels of a sum of two weights. -/
def partBit (x : Fin (n + 1)) : Bool := decide (ν' (e.symm x).1 ≤ ((e.symm x).2 : ℕ))

omit [Fintype I] [LinearOrder I] in
theorem partBit_low (i : I) (r : Fin (ν' i)) :
    partBit e (e (levelEquiv ν' ν'' (Sum.inl ⟨i, r⟩))) = false := by
  rw [partBit, Equiv.symm_apply_apply, levelEquiv_inl]
  simp

omit [Fintype I] [LinearOrder I] in
theorem partBit_high (i : I) (r : Fin (ν'' i)) :
    partBit e (e (levelEquiv ν' ν'' (Sum.inr ⟨i, r⟩))) = true := by
  rw [partBit, Equiv.symm_apply_apply, levelEquiv_inr]
  simp

omit [Fintype I] in
/-- The low levels of a vertex come first. -/
theorem IsVarOrder.monotone_refine' {e : Var (ν' + ν'') ≃ Fin (n + 1)} (he : IsVarOrder e) :
    Monotone (Young.refine' (varColour e) (partBit e)) := fun x y h => by
  simp only [Young.refine', Prod.Lex.toLex_le_toLex]
  rcases he (e.symm x) (e.symm y) (by simpa using h) with h' | ⟨h', h''⟩
  · exact Or.inl h'
  · refine Or.inr ⟨h', Bool.le_iff_imp.2 fun hx => ?_⟩
    simp only [partBit, decide_eq_true_eq] at hx ⊢
    exact (congrArg ν' h'.symm).trans_le (hx.trans h'')

/-- Concatenated words give layouts with the low part first. -/
theorem isConcat_wordLayout_appendWord (u : Word ν') (u' : Word ν'') :
    Young.IsConcat (partBit e) (wordLayout e (appendWord ν' ν'' u u')) := by
  intro x y h
  obtain ⟨v, rfl⟩ := e.surjective x
  obtain ⟨v', rfl⟩ := e.surjective y
  obtain ⟨⟨k, s⟩ | ⟨k, s⟩, rfl⟩ := (levelEquiv ν' ν'').surjective v
  swap
  · rw [partBit_high] at h
    exact absurd (Bool.lt_iff.1 h).1 Bool.noConfusion
  obtain ⟨⟨i, r⟩ | ⟨i, r⟩, rfl⟩ := (levelEquiv ν' ν'').surjective v'
  · rw [partBit_low, partBit_low] at h
    exact absurd h (lt_irrefl _)
  rw [wordLayout_lt_iff, levelEquiv_inl, levelEquiv_inr, ← lt_stair_iff]
  simp only [appendWord, Fin.val_castAdd, Fin.val_natAdd]
  rw [← u.2 i, stair_append_high _ _ _ _ (by rw [u'.2]; exact r.2), u.2]
  exact Nat.lt_of_lt_of_le s.2 (Nat.le_add_right _ _)

omit [Fintype I] in
/-- The number of variables of a colour in a part. -/
theorem card_partBit (j : I) :
    (Finset.univ.filter fun v => varColour e v = j ∧ partBit e v = false).card = ν' j ∧
      (Finset.univ.filter fun v => varColour e v = j ∧ partBit e v = true).card = ν'' j := by
  constructor
  · conv_rhs => rw [← Finset.card_fin (ν' j)]
    refine (Finset.card_bij (fun r _ => e (levelEquiv ν' ν'' (Sum.inl ⟨j, r⟩))) ?_ ?_ ?_).symm
    · intro r _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨by simp [levelEquiv_inl], partBit_low e j r⟩
    · intro r _ r' _ h
      simpa using h
    · intro x hx
      obtain ⟨v, rfl⟩ := e.surjective x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      obtain ⟨⟨k, s⟩ | ⟨k, s⟩, rfl⟩ := (levelEquiv ν' ν'').surjective v
      · simp only [varColour_apply, levelEquiv_inl] at hx
        obtain rfl : k = j := hx.1
        exact ⟨s, Finset.mem_univ _, rfl⟩
      · rw [partBit_high] at hx
        exact absurd hx.2 Bool.noConfusion
  · conv_rhs => rw [← Finset.card_fin (ν'' j)]
    refine (Finset.card_bij (fun r _ => e (levelEquiv ν' ν'' (Sum.inr ⟨j, r⟩))) ?_ ?_ ?_).symm
    · intro r _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨by simp [levelEquiv_inr], partBit_high e j r⟩
    · intro r _ r' _ h
      simpa using h
    · intro x hx
      obtain ⟨v, rfl⟩ := e.surjective x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      obtain ⟨⟨k, s⟩ | ⟨k, s⟩, rfl⟩ := (levelEquiv ν' ν'').surjective v
      · rw [partBit_low] at hx
        exact absurd hx.2 Bool.noConfusion
      · simp only [varColour_apply, levelEquiv_inr] at hx
        obtain rfl : k = j := hx.1
        exact ⟨s, Finset.mem_univ _, rfl⟩

omit [Fintype I] [LinearOrder I] in
/-- Polynomials fixed by the glued permutations are symmetric for the refined colouring, and
conversely. -/
theorem isColourSymmetric_refine_rename_iff (s : Pol (ν' + ν'')) :
    Young.IsColourSymmetric (Young.refine' (varColour e) (partBit e)) (rename e s) ↔
      ∀ σ τ, permLevels (glueLevels ν' ν'' σ τ) s = s := by
  constructor
  · intro hs σ τ
    have hglue : ∀ v : Var ν' ⊕ Var ν'',
        (⟨(levelEquiv ν' ν'' v).1, glueLevels ν' ν'' σ τ (levelEquiv ν' ν'' v).1
          (levelEquiv ν' ν'' v).2⟩ : Var (ν' + ν'')) =
        levelEquiv ν' ν'' (Sum.map (fun v => ⟨v.1, σ v.1 v.2⟩) (fun v => ⟨v.1, τ v.1 v.2⟩) v) := by
      rintro (⟨i, r⟩ | ⟨i, r⟩)
      · simp only [Sum.map_inl, levelEquiv_inl, glueLevels, Sigma.mk.injEq, heq_eq_eq, true_and]
        erw [Equiv.permCongr_apply, finSumFinEquiv_symm_apply_castAdd]
        rfl
      · simp only [Sum.map_inr, levelEquiv_inr, glueLevels, Sigma.mk.injEq, heq_eq_eq, true_and]
        erw [Equiv.permCongr_apply, finSumFinEquiv_symm_apply_natAdd]
        rfl
    have h := congrArg (rename e.symm) (hs
      (e.permCongr (Equiv.sigmaCongrRight (glueLevels ν' ν'' σ τ))) fun x => by
        obtain ⟨v, rfl⟩ := e.surjective x
        obtain ⟨w, rfl⟩ := (levelEquiv ν' ν'').surjective v
        have hw := hglue w
        simp only [Young.refine', Equiv.permCongr_apply, Equiv.symm_apply_apply]
        rw [show Equiv.sigmaCongrRight (glueLevels ν' ν'' σ τ) (levelEquiv ν' ν'' w) = _ from hw]
        rcases w with ⟨i, r⟩ | ⟨i, r⟩ <;>
          simp only [Sum.map_inl, Sum.map_inr, varColour_apply, partBit_low, partBit_high] <;>
          simp [levelEquiv_inl, levelEquiv_inr])
    simp only [rename_rename] at h
    have h1 : (⇑e.symm ∘ ⇑(e.permCongr (Equiv.sigmaCongrRight (glueLevels ν' ν'' σ τ)))) ∘ ⇑e =
        fun v : Var (ν' + ν'') => (⟨v.1, glueLevels ν' ν'' σ τ v.1 v.2⟩ : Var (ν' + ν'')) :=
      funext fun v => by simp [Equiv.sigmaCongrRight]
    rw [Function.comp_assoc] at h1
    rw [h1, Equiv.symm_comp_self, rename_id_apply] at h
    exact h
  · intro hs u hu
    have hu' : ∀ v, (e.symm (u (e v))).1 = v.1 ∧ partBit e (u (e v)) = partBit e (e v) :=
      fun v => by
      have h := Young.refine'_eq_iff.1 (hu (e v))
      exact ⟨by simpa [varColour] using h.1, h.2⟩
    have hlow : ∀ (i : I) (r : Fin (ν' i)), ∃ r' : Fin (ν' i),
        e.symm (u (e (levelEquiv ν' ν'' (Sum.inl ⟨i, r⟩)))) =
          levelEquiv ν' ν'' (Sum.inl ⟨i, r'⟩) := fun i r => by
      obtain ⟨h1, h2⟩ := hu' (levelEquiv ν' ν'' (Sum.inl ⟨i, r⟩))
      rw [partBit_low] at h2
      obtain ⟨⟨k, s⟩ | ⟨k, s⟩, hks⟩ := (levelEquiv ν' ν'').surjective
        (e.symm (u (e (levelEquiv ν' ν'' (Sum.inl ⟨i, r⟩)))))
      · rw [← hks, levelEquiv_inl, levelEquiv_inl] at h1
        obtain rfl : k = i := h1
        exact ⟨s, hks.symm⟩
      · rw [Equiv.eq_symm_apply] at hks
        rw [← hks, partBit_high] at h2
        exact absurd h2 Bool.noConfusion
    have hhigh : ∀ (i : I) (r : Fin (ν'' i)), ∃ r' : Fin (ν'' i),
        e.symm (u (e (levelEquiv ν' ν'' (Sum.inr ⟨i, r⟩)))) =
          levelEquiv ν' ν'' (Sum.inr ⟨i, r'⟩) := fun i r => by
      obtain ⟨h1, h2⟩ := hu' (levelEquiv ν' ν'' (Sum.inr ⟨i, r⟩))
      rw [partBit_high] at h2
      obtain ⟨⟨k, s⟩ | ⟨k, s⟩, hks⟩ := (levelEquiv ν' ν'').surjective
        (e.symm (u (e (levelEquiv ν' ν'' (Sum.inr ⟨i, r⟩)))))
      · rw [Equiv.eq_symm_apply] at hks
        rw [← hks, partBit_low] at h2
        exact absurd h2 Bool.noConfusion
      · rw [← hks, levelEquiv_inr, levelEquiv_inr] at h1
        obtain rfl : k = i := h1
        exact ⟨s, hks.symm⟩
    choose f hf using hlow
    choose g hg using hhigh
    have hfi : ∀ i, Function.Injective (f i) := fun i r r' h => by
      have := (hf i r).trans ((congrArg (fun a => levelEquiv ν' ν'' (Sum.inl ⟨i, a⟩)) h).trans
        (hf i r').symm)
      simpa using this
    have hgi : ∀ i, Function.Injective (g i) := fun i r r' h => by
      have := (hg i r).trans ((congrArg (fun a => levelEquiv ν' ν'' (Sum.inr ⟨i, a⟩)) h).trans
        (hg i r').symm)
      simpa using this
    have h := congrArg (rename e) (hs
      (fun i => Equiv.ofBijective (f i) (Finite.injective_iff_bijective.1 (hfi i)))
      (fun i => Equiv.ofBijective (g i) (Finite.injective_iff_bijective.1 (hgi i))))
    simp only [permLevels, rename_rename] at h
    conv_rhs => rw [← h]
    rw [rename_rename]
    congr 2
    funext v
    obtain ⟨⟨i, r⟩ | ⟨i, r⟩, rfl⟩ := (levelEquiv ν' ν'').surjective v
    · rw [Function.comp_apply, Function.comp_apply, ← Equiv.symm_apply_eq, hf]
      simp only [levelEquiv_inl, glueLevels, Sigma.mk.injEq, heq_eq_eq, true_and]
      erw [Equiv.permCongr_apply, finSumFinEquiv_symm_apply_castAdd]
      rfl
    · rw [Function.comp_apply, Function.comp_apply, ← Equiv.symm_apply_eq, hg]
      simp only [levelEquiv_inr, glueLevels, Sigma.mk.injEq, heq_eq_eq, true_and]
      erw [Equiv.permCongr_apply, finSumFinEquiv_symm_apply_natAdd]
      rfl

omit [Fintype I] [LinearOrder I] in
/-- Transport keeps linearity over the polynomials symmetric in both parts. -/
theorem isSymmetricLinear_refine_toFinEnd_iff (F : Module.End ℝ (Pol (ν' + ν''))) :
    Young.IsSymmetricLinear (Young.refine' (varColour e) (partBit e)) (toFinEnd e F) ↔
      ∀ s, (∀ σ τ, permLevels (glueLevels ν' ν'' σ τ) s = s) → ∀ f, F (s * f) = s * F f := by
  refine ⟨fun h s hs f => ?_, fun h s hs f => ?_⟩
  · have h' := h _ ((isColourSymmetric_refine_rename_iff e s).2 hs) (rename e f)
    simp only [toFinEnd_apply, map_mul, rename_rename, Equiv.symm_comp_self, rename_id_apply]
      at h'
    exact rename_injective _ e.injective (h'.trans (map_mul _ _ _).symm)
  · have hs' : ∀ σ τ, permLevels (glueLevels ν' ν'' σ τ) (rename e.symm s) = rename e.symm s := by
      rwa [← isColourSymmetric_refine_rename_iff e, rename_rename_symm]
    rw [toFinEnd_apply, toFinEnd_apply, map_mul, h _ hs', map_mul, rename_rename_symm]

end Parts

end PositivityRoute

end QuantumGroup

end
