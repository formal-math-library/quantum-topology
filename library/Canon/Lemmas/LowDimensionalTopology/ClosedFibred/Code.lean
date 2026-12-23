/-
Codes of closed Seifert groups and the decision of their isomorphism.
-/
import Canon.Lemmas.LowDimensionalTopology.ClosedFibred.Classification
import Canon.Lemmas.LowDimensionalTopology.Fibred.Sol.Code
import Canon.Lemmas.Manifold3.SeifertFibred.Classification

/-!
# Codes of closed Seifert groups

A code lists orientability and genus of the base, the pairs and the obstruction number.  Its
presentation has the fibre as generator `0`, and the cones and the generators of the base follow in
their order.  Validity, presentation and the test of isomorphism are primitive recursive.

## Main definitions

* `LowDimensionalTopology.ClosedFibred.SeifertCode`: the codes.
* `LowDimensionalTopology.ClosedFibred.presentation`, `isNormalCode`, `seifertTest`.

## Main results

* `LowDimensionalTopology.ClosedFibred.nonempty_presentation_iso`: the presentation presents the group.
* `LowDimensionalTopology.ClosedFibred.nonempty_code_iso_iff`: the test decides isomorphism.
-/

open NormalSurfaces.SeifertClass NormalSurfaces.Conjugacy Finset
open LowDimensionalTopology.Sol (eval gen powWord)

namespace LowDimensionalTopology.ClosedFibred

/-- A code: orientability and genus of the base, pairs, obstruction number. -/
abbrev SeifertCode : Type := (Bool × ℕ) × (List (ℕ × ℤ) × ℤ)

variable {ε : Bool} {g r : ℕ} {α : Fin r → ℕ} {β : Fin r → ℤ} {b : ℤ}

/-- The invariants of a code. -/
abbrev ofCode (c : SeifertCode) : Invariants :=
  ⟨c.1.1, c.1.2, c.2.1.length, fun i => c.2.1[i.1].1, fun i => c.2.1[i.1].2, c.2.2⟩

/-- The code of invariants. -/
def Invariants.code (I : Invariants) : SeifertCode :=
  ((I.orientable, I.genus), List.ofFn (fun i => (I.mult i, I.twist i)), I.obstruction)

/-- The invariants of the code of invariants are the invariants. -/
theorem Invariants.ofCode_code (I : Invariants) : ofCode I.code = I := by
  obtain ⟨ε, g, r, α, β, b⟩ := I
  simp only [code, ofCode, Invariants.mk.injEq, List.length_ofFn, true_and, and_true]
  constructor <;> refine Function.hfunext (by simp) fun i j h => ?_ <;>
    have e : i.1 = j.1 := (Fin.heq_ext_iff (by simp)).1 h <;>
    simp only [List.getElem_ofFn] <;> exact heq_of_eq (congrArg _ (Fin.ext e))

/-- The number of a generator. -/
def letterIndex (ε : Bool) (g r : ℕ) : Option (Gen ε g r) → ℕ
  | none => 0
  | some a => (genIndex ε g r a : ℕ) + 1

/-- The numbers of two generators differ. -/
theorem letterIndex_injective : Function.Injective (letterIndex ε g r) := by
  rintro (_ | a) (_ | a') h <;> simp [letterIndex] at h ⊢
  exact (genIndex ε g r).injective (Fin.ext h)

/-- The numbers are the small numbers. -/
theorem exists_letterIndex_eq {k : ℕ} (hk : k < genCount ε g r + 1) :
    ∃ a, letterIndex ε g r a = k := by
  obtain rfl | ⟨k, rfl⟩ : k = 0 ∨ ∃ j, k = j + 1 := by
    rcases k with _ | k <;> simp
  · exact ⟨none, rfl⟩
  · exact ⟨some ((genIndex ε g r).symm ⟨k, by omega⟩), by simp [letterIndex]⟩

/-- The numbers are below the number of generators. -/
theorem letterIndex_lt (a : Option (Gen ε g r)) : letterIndex ε g r a < genCount ε g r + 1 := by
  rcases a with _ | a <;> simp [letterIndex]

/-- The relator of the surface. -/
def surfaceLetters (ε : Bool) (g r : ℕ) : GenWord :=
  (List.range g).flatMap fun j => bif ε then
    [(r + 2 * j + 1, true), (r + 2 * j + 2, true), (r + 2 * j + 1, false), (r + 2 * j + 2, false)]
  else [(r + j + 1, true), (r + j + 1, true)]

/-- The conjugation of the fibre by a generator. -/
def conjRelator (ε : Bool) (r k : ℕ) : GenWord :=
  [(k + 1, true), (0, true), (k + 1, false), (0, !(decide (k < r) || ε))]

/-- The presentation of a code. -/
def presentation (c : SeifertCode) : Presentation :=
  (genCount c.1.1 c.1.2 c.2.1.length + 1,
    ((List.range (genCount c.1.1 c.1.2 c.2.1.length)).map (conjRelator c.1.1 c.2.1.length)) ++
      [((List.range c.2.1.length).map fun i => (i + 1, true)) ++
        surfaceLetters c.1.1 c.1.2 c.2.1.length ++ powWord [(0, true)] (-c.2.2)] ++
      (List.range c.2.1.length).map fun i =>
        powWord [(i + 1, true)] (c.2.1.getD i (0, 0)).1 ++
          powWord [(0, true)] (c.2.1.getD i (0, 0)).2)

/-- The number of a cone. -/
theorem letterIndex_cone (i : Fin r) : letterIndex ε g r (some (cone i)) = i + 1 := by
  simp [letterIndex, genIndex, cone]

/-- The relator of the surface means the word of the surface. -/
theorem eval_surfaceLetters {H : Type*} [Group H] (f : ℕ → H) :
    eval f (surfaceLetters ε g r) =
      FreeGroup.lift ((f ∘ letterIndex ε g r) ∘ some) (surfaceWord ε g r) := by
  have hflat : ∀ (l : List ℕ) (w : ℕ → GenWord),
      eval f (l.flatMap w) = (l.map fun j => eval f (w j)).prod := fun l w => by
    induction l with
    | nil => simp
    | cons a l ih => simp [ih]
  rw [surfaceLetters, hflat, ← List.map_coe_finRange_eq_range, List.map_map]
  cases ε <;> simp only [surfaceWord, map_list_prod, List.map_map] <;>
    refine congrArg List.prod (List.map_congr_left fun j _ => ?_)
  · simp [letterIndex, genIndex, condEquiv, finProdFinEquiv, pow_two]
  · simp [letterIndex, genIndex, condEquiv, finProdFinEquiv, finTwoEquiv, mul_assoc,
      Nat.add_comm, Nat.add_left_comm, show ∀ a : ℕ, 1 + (1 + a) = 2 + a by omega]

/-- **The relators mean the relations of the group.** -/
theorem presentation_relators_iff (c : SeifertCode) {H : Type*} [Group H] (f : ℕ → H) :
    (∀ w ∈ (presentation c).2, eval f w = 1) ↔
      IsSeifertFamily (ofCode c).mult (ofCode c).twist (ofCode c).obstruction
        (f ∘ letterIndex c.1.1 c.1.2 c.2.1.length) := by
  obtain ⟨⟨ε, g⟩, L, b⟩ := c
  simp only [presentation, List.forall_mem_append, List.forall_mem_map, List.mem_range,
    List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  have hsign : ∀ a : Gen ε g L.length, (f 0) ^ (baseSign a : ℤ) =
      bif decide ((genIndex ε g L.length a : ℕ) < L.length) || ε then f 0 else
          (f 0)⁻¹ := fun a => by
    rcases a with i | ⟨j, x⟩
    · simp [genIndex, baseSign]
    · have hlt : ¬ ((genIndex ε g L.length (Sum.inr (j, x)) : ℕ) < L.length) := by
        simp [genIndex]
      cases ε <;> simp [hlt, baseSign]
  have hconj : ∀ k, eval f (conjRelator ε L.length k) = 1 ↔
      f (k + 1) * f 0 * (f (k + 1))⁻¹ =
        bif decide (k < L.length) || ε then f 0 else (f 0)⁻¹ := fun k => by
    simp only [conjRelator, Sol.eval_cons, Sol.eval_nil, mul_one, cond_true, cond_false,
      ← mul_assoc]
    cases h : decide (k < L.length) || ε
    · simp [mul_eq_one_iff_eq_inv]
    · simp [mul_inv_eq_one]
  have hbase : eval f ((List.range L.length).map fun i => (i + 1, true)) =
      (List.ofFn fun i : Fin L.length => (f ∘ letterIndex ε g L.length) (some (cone i))).prod := by
    have : ∀ l : List ℕ, eval f (l.map fun i => (i + 1, true)) =
        (l.map fun i => f (i + 1)).prod := fun l => by
      induction l with
      | nil => simp
      | cons a l ih => simp [ih]
    rw [this, ← List.map_coe_finRange_eq_range, List.map_map, List.ofFn_eq_map]
    simp [letterIndex_cone, Function.comp_def]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨fun a => ?_, ?_, fun i => ?_⟩
    · have := (hconj _).1 (h1 (genIndex ε g L.length a) (Fin.is_lt _))
      rw [← hsign] at this
      exact this
    · rw [Sol.eval_append, Sol.eval_append, hbase, eval_surfaceLetters, Sol.eval_powWord,
        zpow_neg, mul_inv_eq_one] at h2
      simpa [letterIndex] using h2
    · simpa [letterIndex, genIndex] using h3 i i.isLt
  · rintro ⟨h1, h2, h3⟩
    refine ⟨⟨fun k hk => (hconj k).2 ?_, ?_⟩, fun i hi => ?_⟩
    · have := h1 ((genIndex ε g L.length).symm ⟨k, hk⟩)
      simp only [Function.comp_apply, letterIndex, hsign, Equiv.apply_symm_apply] at this
      exact this
    · rw [Sol.eval_append, Sol.eval_append, hbase, eval_surfaceLetters, Sol.eval_powWord,
        zpow_neg, mul_inv_eq_one]
      simpa [letterIndex] using h2
    · have := h3 ⟨i, hi⟩
      simpa [letterIndex, genIndex, hi] using this

/-- **The presentation of a code presents its group.** -/
theorem nonempty_presentation_iso (c : SeifertCode) :
    Nonempty ((ofCode c).group ≃* listedGroup (presentation c)) := by
  obtain ⟨⟨ε, g⟩, L, b⟩ := c
  have hF := (presentation_relators_iff ((ε, g), L, b) (gen (presentation ((ε, g), L, b)))).1
    fun _ h => Sol.eval_gen_relator h
  have hinj := letterIndex_injective (ε := ε) (g := g) (r := L.length)
  let v : Option (Gen ε g L.length) → (ofCode ((ε, g), L, b)).group := PresentedGroup.of
  obtain ⟨ψ, hψ⟩ := Sol.exists_hom_of_eval (P := presentation ((ε, g), L, b))
    (Function.extend (letterIndex ε g L.length) v 1)
    (fun k hk => by
      have hn : ¬ ∃ a, letterIndex ε g L.length a = k := fun ⟨a, ha⟩ => by
        have := letterIndex_lt (ε := ε) (g := g) (r := L.length) a
        simp only [presentation] at hk
        omega
      rw [Function.extend_apply' _ _ _ hn, Pi.one_apply])
    ((presentation_relators_iff ((ε, g), L, b) _).2
      (by
        have hext : Function.extend (letterIndex ε g L.length) v 1 ∘ letterIndex ε g L.length = v :=
          funext fun a => hinj.extend_apply _ _ a
        rw [hext]
        exact isSeifertFamily_of))
  refine ⟨hF.hom.toMulEquiv ψ (PresentedGroup.ext fun a => ?_) (Sol.hom_ext_gen fun k hk => ?_)⟩
  · rw [MonoidHom.comp_apply, MonoidHom.id_apply, hF.hom_of, Function.comp_apply, hψ,
      hinj.extend_apply]
  · obtain ⟨a, ha⟩ := exists_letterIndex_eq (ε := ε) (g := g) (r := L.length) hk
    rw [MonoidHom.comp_apply, MonoidHom.id_apply, hψ, ← ha, hinj.extend_apply, hF.hom_of]
    rfl

/-- The product of the multiplicities. -/
def multProd (L : List (ℕ × ℤ)) : ℕ :=
  L.foldr (fun p m => p.1 * m) 1

/-- Whether a code is normal. -/
def isNormalCode (c : SeifertCode) : Bool :=
  decide ((∀ p ∈ c.2.1, 0 < p.2 ∧ p.2 < (p.1 : ℤ)) ∧ (c.1.1 = true ∨ c.1.2 ≠ 0) ∧
    (c.2.1.map fun p => multProd c.2.1 / p.1).foldr (fun x m => x + m) 0 + 2 * multProd c.2.1 ≤
      genCount c.1.1 c.1.2 c.2.1.length * multProd c.2.1)

/-- **The test of normality is right.** -/
theorem isNormalCode_iff (c : SeifertCode) : isNormalCode c = true ↔ (ofCode c).IsNormal := by
  obtain ⟨⟨ε, g⟩, L, b⟩ := c
  have hmem : ∀ p ∈ L, ∃ i : Fin L.length, L[i.1] = p := fun p hp =>
    let ⟨i, hi, e⟩ := List.mem_iff_getElem.1 hp
    ⟨⟨i, hi⟩, e⟩
  have hdvd : ∀ (l : List (ℕ × ℤ)), ∀ p ∈ l, p.1 ∣ multProd l := fun l => by
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.mem_cons, forall_eq_or_imp, multProd, List.foldr_cons]
      exact ⟨dvd_mul_right _ _, fun p hp => (ih p hp).mul_left _⟩
  have key : (∀ p ∈ L, 0 < p.2 ∧ p.2 < (p.1 : ℤ)) →
      (((L.map fun p => multProd L / p.1).foldr (fun x m => x + m) 0 + 2 * multProd L ≤
          genCount ε g L.length * multProd L) ↔
        ∑ i : Fin L.length, ((L[i.1].1 : ℕ) : ℚ)⁻¹ + 2 ≤ genCount ε g L.length) := fun hr => by
    have hP : 0 < multProd L := by
      have : ∀ l : List (ℕ × ℤ), (∀ p ∈ l, 0 < p.1) → 0 < multProd l := fun l => by
        induction l with
        | nil => simp [multProd]
        | cons a l ih =>
          intro h
          simp only [multProd, List.foldr_cons]
          exact Nat.mul_pos (h a List.mem_cons_self) (ih fun p hp =>
              h p (List.mem_cons_of_mem a hp))
      exact this L fun p hp => by have := hr p hp; omega
    have hsum : (((L.map fun p => multProd L / p.1).foldr (fun x m => x + m) 0 : ℕ) : ℚ) =
        (∑ i : Fin L.length, ((L[i.1].1 : ℕ) : ℚ)⁻¹) * multProd L := by
      rw [← List.sum_eq_foldr, ← List.ofFn_getElem (xs := L.map fun p => multProd L / p.1),
        List.sum_ofFn, Nat.cast_sum, Finset.sum_mul]
      refine Fintype.sum_equiv (finCongr (by simp)) _ _ fun i => ?_
      simp only [List.getElem_map, finCongr_apply, Fin.val_cast]
      rw [Nat.cast_div (hdvd L _ (List.getElem_mem _))]
      · ring
      · have := hr (L[i.1]'(by simpa using i.2)) (List.getElem_mem _)
        exact_mod_cast (by omega : L[i.1].1 ≠ 0)
    rw [← Nat.cast_le (α := ℚ), Nat.cast_add, Nat.cast_mul, Nat.cast_mul, hsum, Nat.cast_ofNat,
      ← add_mul]
    exact mul_le_mul_iff_of_pos_right (by exact_mod_cast hP)
  simp only [isNormalCode, decide_eq_true_eq, Invariants.IsNormal]
  constructor
  · rintro ⟨hr, hc, hχ⟩
    exact ⟨fun i => hr _ (List.getElem_mem _), fun e => by simp_all, (key hr).1 hχ⟩
  · rintro ⟨hr, hc, hχ⟩
    have hr' : ∀ p ∈ L, 0 < p.2 ∧ p.2 < (p.1 : ℤ) := fun p hp => by
      obtain ⟨i, rfl⟩ := hmem p hp
      exact hr i
    exact ⟨hr', by cases ε <;> simp_all, (key hr').2 hχ⟩

/-- The pairs of the mirror. -/
def mirrorPairs (L : List (ℕ × ℤ)) : List (ℕ × ℤ) :=
  L.map fun p => (p.1, (p.1 : ℤ) - p.2)

/-- Whether two lists agree up to order. -/
def samePairs (L L' : List (ℕ × ℤ)) : Bool :=
  decide (∀ p ∈ L ++ L', (L.filter fun q => decide (q = p)).length =
    (L'.filter fun q => decide (q = p)).length)

/-- The test of agreement up to order is right. -/
theorem samePairs_iff {L L' : List (ℕ × ℤ)} : samePairs L L' = true ↔ L.Perm L' := by
  have hcount : ∀ (l : List (ℕ × ℤ)) p,
      (l.filter fun q => decide (q = p)).length = l.count p := fun l p => by
    rw [List.count, List.countP_eq_length_filter]
    exact congrArg _ (List.filter_congr fun q _ => (beq_eq_decide q p).symm)
  simp only [samePairs, decide_eq_true_eq, hcount, List.perm_iff_count]
  refine ⟨fun h p => ?_, fun h p _ => h p⟩
  by_cases hp : p ∈ L ++ L'
  · exact h p hp
  · simp only [List.mem_append, not_or] at hp
    rw [List.count_eq_zero.2 hp.1, List.count_eq_zero.2 hp.2]

/-- The code of the flat group over the Klein bottle. -/
def kleinCode : SeifertCode := ((false, 2), [], 0)

/-- The code of the flat group over the pillow. -/
def pillowCode : SeifertCode := ((true, 0), [(2, 1), (2, 1), (2, 1), (2, 1)], -2)

/-- Whether two codes are related. -/
def seifertTest (p : SeifertCode × SeifertCode) : Bool :=
  decide (p.1.1 = p.2.1) &&
      ((samePairs p.1.2.1 p.2.2.1 && decide (p.2.2.2 = p.1.2.2)) ||
        (samePairs (mirrorPairs p.1.2.1) p.2.2.1 &&
          decide (p.2.2.2 = -p.1.2.2 - (p.1.2.1.length : ℤ)))) ||
    decide (p = (kleinCode, pillowCode)) || decide (p = (pillowCode, kleinCode))

/-- Lists agree up to order exactly when a bijection of the places matches them. -/
theorem perm_iff_exists_equiv {L L' : List (ℕ × ℤ)} :
    L.Perm L' ↔ ∃ σ : Fin L.length ≃ Fin L'.length, ∀ i, L'[(σ i).1] = L[i.1] := by
  have hmap : ∀ l : List (ℕ × ℤ),
      (univ : Finset (Fin l.length)).val.map (fun i => l[i.1]) = ↑l := fun l => by
    rw [Fin.univ_val_map, List.ofFn_getElem]
  constructor
  · intro h
    exact Multiset.exists_equiv_of_map_univ_eq
      ((hmap L).trans ((Multiset.coe_eq_coe.2 h).trans (hmap L').symm))
  · rintro ⟨σ, hσ⟩
    rw [← Multiset.coe_eq_coe, ← hmap L, ← hmap L', ← Multiset.map_univ_val_equiv σ,
      Multiset.map_map]
    exact (Multiset.map_congr rfl fun i _ => hσ i).symm

/-- The flat code over the Klein bottle. -/
theorem isFlatKlein_ofCode (c : SeifertCode) : (ofCode c).IsFlatKlein ↔ c = kleinCode := by
  obtain ⟨⟨ε, g⟩, L, b⟩ := c
  simp [Invariants.IsFlatKlein, kleinCode, List.length_eq_zero_iff, and_assoc]

/-- The flat code over the pillow. -/
theorem isFlatPillow_ofCode (c : SeifertCode) : (ofCode c).IsFlatPillow ↔ c = pillowCode := by
  obtain ⟨⟨ε, g⟩, L, b⟩ := c
  constructor
  · rintro ⟨h₁, h₂, h₃, h₄, h₅⟩
    dsimp only at h₁ h₂ h₃ h₄ h₅
    subst h₁ h₂ h₄
    refine Prod.ext rfl (Prod.ext (List.eq_replicate_iff.2 ⟨h₃, fun p hp => ?_⟩) rfl)
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hp
    exact Prod.ext (h₅ ⟨i, hi⟩).1 (h₅ ⟨i, hi⟩).2
  · intro h
    simp only [pillowCode, Prod.mk.injEq] at h
    obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := h
    refine ⟨rfl, rfl, rfl, rfl, fun i => ?_⟩
    fin_cases i <;> exact ⟨rfl, rfl⟩

/-- Equal invariants up to the mirror, in lists. -/
theorem sameUpToMirror_ofCode (c d : SeifertCode) :
    (ofCode c).SameUpToMirror (ofCode d) ↔ c.1 = d.1 ∧
      (c.2.1.Perm d.2.1 ∧ d.2.2 = c.2.2 ∨
        (mirrorPairs c.2.1).Perm d.2.1 ∧ d.2.2 = -c.2.2 - (c.2.1.length : ℤ)) := by
  obtain ⟨⟨ε, g⟩, L, b⟩ := c
  obtain ⟨⟨ε', g'⟩, L', b'⟩ := d
  have hlen : (mirrorPairs L).length = L.length := List.length_map _
  simp only [Invariants.SameUpToMirror, Prod.mk.injEq, perm_iff_exists_equiv, and_assoc]
  refine and_congr_right fun _ => and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨σ, hm, ⟨ht, hb⟩ | ⟨ht, hb⟩⟩
    · exact Or.inl ⟨⟨σ, fun i => Prod.ext (hm i) (ht i)⟩, hb⟩
    · refine Or.inr ⟨⟨(finCongr hlen).trans σ, fun i => Prod.ext ?_ ?_⟩, hb⟩
      · exact (hm (finCongr hlen i)).trans (by simp [mirrorPairs]; rfl)
      · exact (ht (finCongr hlen i)).trans (by simp [mirrorPairs]; rfl)
  · rintro (⟨⟨σ, hσ⟩, hb⟩ | ⟨⟨σ, hσ⟩, hb⟩)
    · exact ⟨σ, fun i => congrArg Prod.fst (hσ i),
        Or.inl ⟨fun i => congrArg Prod.snd (hσ i), hb⟩⟩
    · refine ⟨(finCongr hlen).symm.trans σ, fun i => ?_, Or.inr ⟨fun i => ?_, hb⟩⟩
      · exact (congrArg Prod.fst (hσ ((finCongr hlen).symm i))).trans (by simp [mirrorPairs]; rfl)
      · exact (congrArg Prod.snd (hσ ((finCongr hlen).symm i))).trans (by simp [mirrorPairs]; rfl)

/-- **The test means related invariants.** -/
theorem seifertTest_iff (c d : SeifertCode) :
    seifertTest (c, d) = true ↔ (ofCode c).Related (ofCode d) := by
  rw [Invariants.Related, sameUpToMirror_ofCode, isFlatKlein_ofCode, isFlatPillow_ofCode,
    isFlatKlein_ofCode, isFlatPillow_ofCode]
  simp only [seifertTest, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, samePairs_iff,
    Prod.mk.injEq, or_assoc]

/-- **The test decides isomorphism of normal codes.** -/
theorem nonempty_code_iso_iff {c d : SeifertCode} (hc : isNormalCode c = true)
    (hd : isNormalCode d = true) :
    Nonempty (listedGroup (presentation c) ≃* listedGroup (presentation d)) ↔
      seifertTest (c, d) = true := by
  obtain ⟨e⟩ := nonempty_presentation_iso c
  obtain ⟨e'⟩ := nonempty_presentation_iso d
  rw [seifertTest_iff, ← Invariants.nonempty_mulEquiv_iff ((isNormalCode_iff c).1 hc)
    ((isNormalCode_iff d).1 hd)]
  exact ⟨fun ⟨φ⟩ => ⟨(e.trans φ).trans e'.symm⟩, fun ⟨φ⟩ => ⟨(e.symm.trans φ).trans e'⟩⟩

section Computability

open Primrec

/-- The embedding of the numbers in the integers is primitive recursive. -/
theorem primrec_natCast_int : Primrec fun n : ℕ => (n : ℤ) :=
  (int_natCast_sub.comp Primrec.id (Primrec.const 0)).of_eq fun n => by simp

/-- The parts of a code. -/
theorem primrec_parts : (Primrec fun c : SeifertCode => c.1.1) ∧
    (Primrec fun c : SeifertCode => c.1.2) ∧ (Primrec fun c : SeifertCode => c.2.1.length) ∧
    (Primrec fun c : SeifertCode => genCount c.1.1 c.1.2 c.2.1.length) :=
  ⟨fst.comp fst, snd.comp fst, list_length.comp (fst.comp snd),
    nat_add.comp (list_length.comp (fst.comp snd))
      (nat_mul.comp (snd.comp fst)
        (Primrec.cond (fst.comp fst) (Primrec.const 2) (Primrec.const 1)))⟩

/-- **The presentation is primitive recursive.** -/
theorem primrec_presentation : Primrec presentation := by
  obtain ⟨he, hg, hr, hn⟩ := primrec_parts
  have hconj : Primrec₂ fun (c : SeifertCode) k => conjRelator c.1.1 c.2.1.length k :=
    list_cons.comp ((succ.comp snd).pair (Primrec.const true))
      (list_cons.comp (Primrec.const (0, true))
        (list_cons.comp ((succ.comp snd).pair (Primrec.const false))
          (list_cons.comp ((Primrec.const 0).pair (Primrec.not.comp (Primrec.or.comp
            (Primrec.nat_lt.comp snd (hr.comp fst)).decide (he.comp fst))))
            (Primrec.const []))))
  have hj : Primrec₂ fun (c : SeifertCode) j => c.2.1.length + j := nat_add.comp (hr.comp fst) snd
  have hu : Primrec₂ fun (c : SeifertCode) j => c.2.1.length + 2 * j :=
    nat_add.comp (hr.comp fst) (nat_mul.comp (Primrec.const 2) snd)
  have hsurf : Primrec fun c : SeifertCode => surfaceLetters c.1.1 c.1.2 c.2.1.length := by
    have l1 := fun b : Bool => ((succ.comp hu).pair (Primrec.const b))
    have l2 := fun b : Bool => ((succ.comp (succ.comp hu)).pair (Primrec.const b))
    have l := (succ.comp hj).pair (Primrec.const true)
    exact list_flatMap (list_range.comp hg) (Primrec.cond (he.comp fst)
      (list_cons.comp (l1 true) (list_cons.comp (l2 true) (list_cons.comp (l1 false)
        (list_cons.comp (l2 false) (Primrec.const [])))))
      (list_cons.comp l (list_cons.comp l (Primrec.const [])))).to₂
  have hpow : Primrec₂ fun (w : GenWord) (z : ℤ) => powWord w z := by
    have hz : Primrec fun p : GenWord × ℤ => decide (0 ≤ p.2) :=
      ((Primrec.eq.comp (int_toNat.comp (int_neg.comp snd)) (Primrec.const 0)).decide).of_eq
        fun p => decide_eq_decide.2 (by omega)
    exact list_flatMap (list_range.comp (primrec_int_natAbs.comp snd))
      (Primrec.cond (hz.comp fst) (fst.comp fst) (primrec_invRev.comp (fst.comp fst))).to₂
  have hcone : Primrec₂ fun (c : SeifertCode) i =>
      powWord [(i + 1, true)] (c.2.1.getD i (0, 0)).1 ++
        powWord [(0, true)] (c.2.1.getD i (0, 0)).2 := by
    have hp : Primrec₂ fun (c : SeifertCode) i => c.2.1.getD i (0, 0) :=
      (list_getD (0, 0)).comp (fst.comp (snd.comp fst)) snd
    exact list_append.comp
      (hpow.comp (list_cons.comp ((succ.comp snd).pair (Primrec.const true)) (Primrec.const []))
        (primrec_natCast_int.comp (fst.comp hp)))
      (hpow.comp (Primrec.const _) (snd.comp hp))
  exact (succ.comp hn).pair (list_append.comp (list_append.comp
    (list_map (list_range.comp hn) hconj)
    (list_cons.comp (list_append.comp (list_append.comp
      (list_map (list_range.comp hr) ((succ.comp snd).pair (Primrec.const true)).to₂) hsurf)
      (hpow.comp (Primrec.const _) (int_neg.comp (snd.comp snd)))) (Primrec.const [])))
    (list_map (list_range.comp hr) hcone))

/-- **The test of normality is primitive recursive.** -/
theorem primrec_isNormalCode : Primrec isNormalCode := by
  obtain ⟨he, hg, hr, hn⟩ := primrec_parts
  have hL : Primrec fun c : SeifertCode => c.2.1 := fst.comp snd
  have hP : Primrec fun c : SeifertCode => multProd c.2.1 :=
    list_foldr hL (Primrec.const 1) (nat_mul.comp (fst.comp (fst.comp snd)) (snd.comp snd)).to₂
  have hsum : Primrec fun c : SeifertCode =>
      (c.2.1.map fun p => multProd c.2.1 / p.1).foldr (fun x m => x + m) 0 :=
    list_foldr (list_map hL (nat_div.comp (hP.comp fst) (fst.comp snd)).to₂) (Primrec.const 0)
      (nat_add.comp (fst.comp snd) (snd.comp snd)).to₂
  have hrange : PrimrecPred fun c : SeifertCode => ∀ p ∈ c.2.1, 0 < p.2 ∧ p.2 < (p.1 : ℤ) := by
    have h0 : PrimrecPred fun p : ℕ × ℤ => 0 < p.2 ∧ p.2 < (p.1 : ℤ) :=
      ((nat_lt.comp (Primrec.const 0) (int_toNat.comp snd)).and
        (nat_lt.comp (int_toNat.comp snd) fst)).of_eq fun p => by omega
    exact h0.forall_mem_list.comp hL
  exact (hrange.and (((Primrec.eq.comp he (Primrec.const true)).or
    (Primrec.eq.comp hg (Primrec.const 0)).not).and
    (nat_le.comp (nat_add.comp hsum (nat_mul.comp (Primrec.const 2) hP))
      (nat_mul.comp hn hP)))).decide.of_eq fun c => by simp [isNormalCode]

/-- **The test of isomorphism is primitive recursive.** -/
theorem primrec_seifertTest : Primrec seifertTest := by
  have hlen : Primrec₂ fun (p : ℕ × ℤ) (l : List (ℕ × ℤ)) =>
      (l.filter fun q => decide (q = p)).length := by
    have hfil : Primrec₂ fun (l : List (ℕ × ℤ)) (p : ℕ × ℤ) =>
        l.filter fun q => decide (q = p) :=
      (Primrec.eq (α := ℕ × ℤ)).listFilter
    exact list_length.comp (hfil.comp snd fst)
  have hrel : PrimrecRel fun (p : ℕ × ℤ) (x : List (ℕ × ℤ) × List (ℕ × ℤ)) =>
      (x.1.filter fun q => decide (q = p)).length = (x.2.filter fun q => decide (q = p)).length :=
    Primrec.eq.comp (hlen.comp fst (fst.comp snd)) (hlen.comp fst (snd.comp snd))
  have hsame : Primrec fun x : List (ℕ × ℤ) × List (ℕ × ℤ) => samePairs x.1 x.2 :=
    (hrel.forall_mem_list.comp (list_append.comp fst snd) .id).decide
  have hL := fst.comp (snd.comp (fst (α := SeifertCode) (β := SeifertCode)))
  have hL' := fst.comp (snd.comp (snd (α := SeifertCode) (β := SeifertCode)))
  have hb := snd.comp (snd.comp (fst (α := SeifertCode) (β := SeifertCode)))
  have hb' := snd.comp (snd.comp (snd (α := SeifertCode) (β := SeifertCode)))
  have hmir : Primrec fun p : SeifertCode × SeifertCode => mirrorPairs p.1.2.1 :=
    list_map hL ((fst.comp snd).pair
      (int_sub.comp (primrec_natCast_int.comp (fst.comp snd)) (snd.comp snd))).to₂
  have hlenL := primrec_natCast_int.comp (list_length.comp hL)
  have h₁ : Primrec fun p : SeifertCode × SeifertCode =>
      samePairs p.1.2.1 p.2.2.1 && decide (p.2.2.2 = p.1.2.2) :=
    Primrec.and.comp (hsame.comp (hL.pair hL')) (Primrec.eq.comp hb' hb).decide
  have h₂ : Primrec fun p : SeifertCode × SeifertCode =>
      samePairs (mirrorPairs p.1.2.1) p.2.2.1 &&
        decide (p.2.2.2 = -p.1.2.2 - (p.1.2.1.length : ℤ)) :=
    Primrec.and.comp (hsame.comp (hmir.pair hL'))
      (Primrec.eq.comp hb' (int_sub.comp (int_neg.comp hb) hlenL)).decide
  have h₃ : ∀ q : SeifertCode × SeifertCode,
      Primrec fun p : SeifertCode × SeifertCode => decide (p = q) := fun q =>
    (Primrec.and.comp (Primrec.eq.comp fst (Primrec.const q.1)).decide
      (Primrec.eq.comp snd (Primrec.const q.2)).decide).of_eq fun p => by simp [Prod.ext_iff]
  have h₄ : Primrec fun p : SeifertCode × SeifertCode => decide (p.1.1 = p.2.1) :=
    (Primrec.eq.comp (fst.comp fst) (fst.comp snd)).decide
  exact (Primrec.or.comp (Primrec.and.comp h₄ (Primrec.or.comp h₁ h₂))
    (Primrec.or.comp (h₃ (kleinCode, pillowCode)) (h₃ (pillowCode, kleinCode)))).of_eq fun p =>
        by simp [seifertTest, Bool.or_assoc]

end Computability

end LowDimensionalTopology.ClosedFibred
