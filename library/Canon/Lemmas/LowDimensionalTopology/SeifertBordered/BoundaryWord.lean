/-
The boundary circles of a bordered Seifert group in the free product of its base.
-/
import Canon.Lemmas.LowDimensionalTopology.SeifertBordered.CyclicWord
import Canon.Lemmas.LowDimensionalTopology.SeifertBordered.Torsion

/-!
# The word of the last boundary circle

Modulo the fibre all boundary circles but the last are generators of the free product, and the
last is the inverse of the product of the handles, the cones and the other circles.  This product
is cyclically reduced and has no letter twice.  Homomorphisms out of the free product are given
by values of the generators.

## Main results

* `LowDimensionalTopology.SeifertBordered.exists_lastWord`: the word.
* `LowDimensionalTopology.SeifertBordered.map_periph_last`: it is the inverse of the last circle.

This file contains lemmas and auxiliary definitions only.
-/

open NormalSurfaces.SeifertClass Monoid

noncomputable section

namespace LowDimensionalTopology.SeifertBordered

variable {ε : Bool} {g r m : ℕ} {α : Fin r → ℕ} {β : Fin r → ℤ}

/-- The letters of a handle or of a crosscap. -/
def handleLetters : (ε : Bool) → (g m : ℕ) → (α : Fin r → ℕ) → Fin g →
    List (Σ x, Multiplicative (ZMod (factorOrder ε g m α x)))
  | true, _, _, _, j =>
    [⟨.inr (.inr (j, false)), .ofAdd 1⟩, ⟨.inr (.inr (j, true)), .ofAdd 1⟩,
      ⟨.inr (.inr (j, false)), .ofAdd (-1)⟩, ⟨.inr (.inr (j, true)), .ofAdd (-1)⟩]
  | false, _, _, _, j => [⟨.inr (.inr (j, ())), .ofAdd 2⟩]

/-- The letters of the cones and the circles but the last. -/
def circleLetters (ε : Bool) (g m : ℕ) (α : Fin r → ℕ) :
    List (Σ x, Multiplicative (ZMod (factorOrder ε g m α x))) :=
  List.ofFn (fun i => ⟨.inl i, .ofAdd 1⟩) ++ List.ofFn (fun j => ⟨.inr (.inl j), .ofAdd 1⟩)

/-- The product of the letters of a handle is the value of its word. -/
theorem prod_handleLetters (j : Fin g) :
    ((handleLetters ε g m α j).map fun l => (CoprodI.of l.2 : FactorProduct ε g m α)).prod =
      (FreeGroup.lift (Sum.elim (fun _ => 1) fun p => factorUnit (.inr (.inr p)))
        (handleWord ε g (r + (m + 1)) j) : FactorProduct ε g m α) := by
  cases ε
  · simp only [handleLetters, handleWord, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one, map_pow, FreeGroup.lift_apply_of, Sum.elim_inr, factorUnit]
    refine (congrArg _ ?_).trans (map_pow (CoprodI.of
      (M := fun x => Multiplicative (ZMod (factorOrder false g m α x)))
      (i := .inr (.inr (j, ())))) _ 2)
    rfl
  · simp only [handleLetters, handleWord, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one, map_mul, map_inv, FreeGroup.lift_apply_of, Sum.elim_inr, factorUnit,
      mul_assoc]
    congr 2

/-- **The word of the last circle**: cyclically reduced, of length at least two unless the base
is small, and without a repeated letter. -/
theorem exists_lastWord (hα : ∀ i, 2 ≤ α i) (hlen : g = 0 → 2 ≤ r + m)
    (hone : ε = false → g = 1 → 1 ≤ r + m) :
    ∃ w : CoprodI.Word fun x => Multiplicative (ZMod (factorOrder ε g m α x)),
      w.prod = (lastValue (ε := ε) (g := g) (m := m) (α := α))⁻¹ ∧
      (∀ a ∈ w.toList.getLast?, ∀ b ∈ w.toList.head?, a.1 ≠ b.1) ∧ w.toList.Nodup ∧
      2 ≤ w.toList.length := by
  set H := (List.ofFn fun j => handleLetters ε g m α j).flatten with hH
  set C := circleLetters ε g m α with hC
  have hCfst : (C.map Sigma.fst).Nodup := by
    simp only [hC, circleLetters, List.map_append, List.map_ofFn, List.nodup_append,
      List.nodup_ofFn]
    refine ⟨fun i i' h => by simpa using h, fun i i' h => by simpa using h, ?_⟩
    intro a ha b hb
    simp only [List.mem_ofFn, Function.comp_apply] at ha hb
    obtain ⟨i, rfl⟩ := ha
    obtain ⟨i', rfl⟩ := hb
    simp
  have hHmem : ∀ l ∈ H, ∃ p, l.1 = .inr (.inr p) := fun l hl => by
    simp only [hH, List.mem_flatten, List.mem_ofFn] at hl
    obtain ⟨_, ⟨j, rfl⟩, hl⟩ := hl
    cases ε <;> simp only [handleLetters, List.mem_cons, List.not_mem_nil, or_false] at hl
    · exact ⟨_, by rw [hl]⟩
    · rcases hl with rfl | rfl | rfl | rfl <;> exact ⟨_, rfl⟩
  have hCmem : ∀ l ∈ C, ∀ p, l.1 ≠ .inr (.inr p) := fun l hl p => by
    simp only [hC, circleLetters, List.mem_append, List.mem_ofFn] at hl
    rcases hl with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;> simp
  have hne : ∀ l ∈ H ++ C, l.2 ≠ 1 := fun l hl => by
    rcases List.mem_append.1 hl with hl | hl
    · simp only [hH, List.mem_flatten, List.mem_ofFn] at hl
      obtain ⟨_, ⟨j, rfl⟩, hl⟩ := hl
      cases ε <;> simp only [handleLetters, List.mem_cons, List.not_mem_nil, or_false] at hl
      · subst hl
        exact fun h => absurd (congrArg Multiplicative.toAdd h) (show (2 : ℤ) ≠ 0 by decide)
      · rcases hl with rfl | rfl | rfl | rfl
        all_goals intro h; replace h := congrArg Multiplicative.toAdd h
        all_goals first
          | exact absurd h (show (1 : ℤ) ≠ 0 by decide)
          | exact absurd h (show (-1 : ℤ) ≠ 0 by decide)
    · simp only [hC, circleLetters, List.mem_append, List.mem_ofFn] at hl
      rcases hl with ⟨i, rfl⟩ | ⟨i, rfl⟩
      · intro h
        have : (1 : ZMod (α i)) = 0 := congrArg Multiplicative.toAdd h
        have := ZMod.one_eq_zero_iff.1 this
        have := hα i
        omega
      · exact fun h => absurd (congrArg Multiplicative.toAdd h) (show (1 : ℤ) ≠ 0 by decide)
  have hHchain : H.IsChain fun a b => a.1 ≠ b.1 := by
    rw [hH, List.isChain_flatten (fun h => by
      simp only [List.mem_ofFn] at h
      obtain ⟨j, hj⟩ := h
      cases ε <;> simp [handleLetters] at hj)]
    refine ⟨fun l hl => ?_, ?_⟩
    · simp only [List.mem_ofFn] at hl
      obtain ⟨j, rfl⟩ := hl
      cases ε <;> simp [handleLetters]
    · refine (List.pairwise_ofFn.2 fun i j hij => ?_).isChain
      intro a ha b hb
      cases ε <;> simp [handleLetters] at ha hb <;> subst ha hb <;> simp [hij.ne]
  have hCchain : C.IsChain fun a b => a.1 ≠ b.1 := (List.pairwise_map.1 hCfst).isChain
  have hnd : (H ++ C).Nodup := by
    refine List.nodup_append.2 ⟨?_, hCfst.of_map _, fun a ha b hb e => ?_⟩
    · rw [hH, List.nodup_flatten]
      refine ⟨fun l hl => ?_, List.pairwise_ofFn.2 fun i j hij => ?_⟩
      · simp only [List.mem_ofFn] at hl
        obtain ⟨j, rfl⟩ := hl
        cases ε <;> simp [handleLetters, Sigma.ext_iff]
        exact ⟨fun h => absurd (congrArg Multiplicative.toAdd h) (show (1 : ℤ) ≠ -1 by decide),
          fun h => absurd (congrArg Multiplicative.toAdd h) (show (1 : ℤ) ≠ -1 by decide)⟩
      · intro a ha hb
        cases ε <;> simp only [handleLetters, List.mem_cons, List.not_mem_nil, or_false] at ha hb
        · subst ha
          simp [Sigma.ext_iff, hij.ne] at hb
        · rcases ha with rfl | rfl | rfl | rfl <;> simp [Sigma.ext_iff, hij.ne] at hb
    · obtain ⟨p, hp⟩ := hHmem a ha
      exact hCmem b hb p (e ▸ hp)
  have hlength : 2 ≤ (H ++ C).length := by
    have : C.length = r + m := by simp [hC, circleLetters]
    rcases Nat.eq_zero_or_pos g with rfl | hg
    · have := hlen rfl
      simp only [List.length_append]
      omega
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hg
      simp only [hH, List.length_append, List.ofFn_succ, List.flatten_cons]
      cases ε
      · rcases k with _ | k
        · have := hone rfl rfl
          simp [handleLetters]
          omega
        · simp [handleLetters, List.ofFn_succ]
          omega
      · simp [handleLetters]
        omega
  refine ⟨⟨H ++ C, hne, List.isChain_append.2 ⟨hHchain, hCchain, fun a ha b hb e => ?_⟩⟩, ?_, ?_,
    hnd, hlength⟩
  · obtain ⟨p, hp⟩ := hHmem a (List.mem_of_getLast? ha)
    exact hCmem b (List.mem_of_head? hb) p (e ▸ hp)
  · show ((H ++ C).map fun l => (CoprodI.of l.2 : FactorProduct ε g m α)).prod = _
    rw [lastValue, mul_inv_rev, inv_inv, inv_inv, List.map_append, List.prod_append, hH,
      List.map_flatten, List.prod_flatten, List.map_ofFn, List.map_ofFn, surfaceWord_eq,
      map_list_prod, List.map_ofFn, hC, circleLetters, List.map_append, List.prod_append,
      List.map_ofFn, List.map_ofFn]
    congr 1
    exact congrArg List.prod (congrArg List.ofFn (funext fun j => prod_handleLetters j))
  · intro a ha b hb
    show a.1 ≠ b.1
    rw [List.getLast?_append] at ha
    rw [List.head?_append] at hb
    rcases Nat.eq_zero_or_pos g with rfl | hg
    · simp only [hH, List.ofFn_zero, List.flatten_nil, List.getLast?_nil, List.head?_nil,
        Option.or_none, Option.none_or, Option.mem_def] at ha hb
      rw [List.getLast?_eq_getElem?] at ha
      rw [List.head?_eq_getElem?] at hb
      obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 ha
      obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.1 hb
      intro e
      have hidx := (hCfst.getElem_inj_iff (i := C.length - 1) (j := 0) (hi := by simpa using hi)
        (hj := by simpa using hj)).1 (by simpa using e)
      have h2 := hlen rfl
      have : C.length = r + m := by simp [hC, circleLetters]
      omega
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hg
    have hb' : b ∈ (handleLetters ε (k + 1) m α 0).head? := by
      cases ε <;> simpa [hH, List.ofFn_succ, handleLetters] using hb
    rcases hca : C.getLast? with _ | c
    · rw [hca, Option.none_or] at ha
      have ha' : a ∈ (handleLetters ε (k + 1) m α (Fin.last k)).getLast? := by
        rw [hH, List.ofFn_succ', List.concat_eq_append, List.flatten_append] at ha
        cases ε <;> simpa [handleLetters, List.getLast?_append] using ha
      cases ε <;> simp [handleLetters] at ha' hb' <;> subst ha' hb'
      · rcases k with _ | k
        · have := hone rfl rfl
          have hC0 : C.length = r + m := by simp [hC, circleLetters]
          rw [List.getLast?_eq_none_iff.1 hca, List.length_nil] at hC0
          omega
        · simp [Fin.ext_iff]
      · simp
    · rw [hca, Option.some_or, Option.mem_def, Option.some_inj] at ha
      obtain ⟨p, hp⟩ : ∃ p, b.1 = .inr (.inr p) := hHmem b (by
        simp only [hH, List.mem_flatten, List.mem_ofFn]
        exact ⟨_, ⟨0, rfl⟩, List.mem_of_head? hb'⟩)
      intro e
      exact hCmem a (ha ▸ List.mem_of_getLast? hca) p (e.trans hp)

variable {ρ : BorderedGroup ε g (m + 1) α β →* FactorProduct ε g m α}

/-- The circles but the last are generators. -/
theorem map_periph_castSucc
    (hρ : ∀ x, ρ (PresentedGroup.of (some (factorGen x))) = factorUnit x) (j : Fin m) :
    ρ (periph j.castSucc) = factorUnit (.inr (.inl j)) :=
  hρ (.inr (.inl j))

/-- The last circle is the inverse of the word. -/
theorem map_periph_last (hρ : ∀ x, ρ (PresentedGroup.of (some (factorGen x))) = factorUnit x) :
    ρ (periph (Fin.last m)) = lastValue := by
  have hrel := (congrArg ρ (PresentedGroup.one_of_mem (rels := borderedRels ε g (m + 1) α β)
    (Or.inr (Set.mem_insert _ _)))).trans (map_one ρ)
  have hlift : ∀ W, ρ (PresentedGroup.mk _ (liftWord W)) =
      FreeGroup.lift (fun a => ρ (PresentedGroup.of (some a))) W := fun W =>
    DFunLike.congr_fun (FreeGroup.ext_hom ((ρ.comp (PresentedGroup.mk _)).comp liftWord) _
      fun a => by simp [liftWord, PresentedGroup.of]) W
  rw [hlift, baseWord_eq, map_mul, map_list_prod, List.map_ofFn,
    show (FreeGroup.lift fun a => ρ (PresentedGroup.of (some a)) : _ → FactorProduct ε g m α) ∘
        coneGen ε g = Fin.append (fun i => factorUnit (.inl i))
          (Fin.lastCases (ρ (periph (Fin.last m))) fun j => factorUnit (.inr (.inl j))) from
      funext fun l => by
        refine Fin.addCases (fun i => ?_) (fun j => ?_) l
        · simpa [coneGen, factorGen] using hρ (.inl i)
        · cases j using Fin.lastCases with
          | last => simp only [Function.comp_apply, coneGen, FreeGroup.lift_apply_of,
              Fin.append_right, Fin.lastCases_last, periph]
          | cast j => simpa [coneGen, factorGen] using hρ (.inr (.inl j)),
    List.ofFn_fin_append, List.prod_append, List.ofFn_succ', List.concat_eq_append,
    List.prod_append, List.prod_cons, List.prod_nil, mul_one] at hrel
  simp only [Fin.lastCases_castSucc, Fin.lastCases_last] at hrel
  have hS : FreeGroup.lift (fun a => ρ (PresentedGroup.of (some a)))
      (surfaceWord ε g (r + (m + 1))) =
      (FreeGroup.lift (Sum.elim (fun _ => 1) fun p => factorUnit (.inr (.inr p)))
        (surfaceWord ε g (r + (m + 1))) : FactorProduct ε g m α) := by
    rw [surfaceWord_eq, map_list_prod, map_list_prod, List.map_ofFn, List.map_ofFn]
    refine congrArg List.prod (congrArg List.ofFn (funext fun j => ?_))
    have hp : ∀ p, ρ (PresentedGroup.of (some (Sum.inr p))) = factorUnit (.inr (.inr p)) :=
      fun p => hρ (.inr (.inr p))
    cases ε <;> simp [handleWord, hp]
  rw [hS] at hrel
  rw [lastValue]
  rw [mul_eq_one_iff_eq_inv] at hrel
  rw [← hrel]
  group

/-- Values of the generators give a homomorphism of the free product. -/
theorem exists_factorHom {G : Type*} [Group G]
    (U : Fin r ⊕ (Fin m ⊕ Fin g × cond ε Bool Unit) → G)
    (hU : ∀ x, U x ^ factorOrder ε g m α x = 1) :
    ∃ Ψ : FactorProduct ε g m α →* G, (∀ x, Ψ (factorUnit x) = U x) ∧
      Ψ (lastValue (ε := ε) (g := g) (m := m) (α := α))⁻¹ =
        FreeGroup.lift (Sum.elim (fun _ => 1) fun p => U (.inr (.inr p)))
            (surfaceWord ε g (r + (m + 1))) *
          ((List.ofFn fun i => U (.inl i)).prod *
            (List.ofFn fun j => U (.inr (.inl j))).prod) := by
  let f : ∀ x, Multiplicative (ZMod (factorOrder ε g m α x)) →* G := fun x =>
    AddMonoidHom.toMultiplicativeLeft (ZMod.lift _
      ⟨zmultiplesHom _ (Additive.ofMul (U x)), by
        rw [zmultiplesHom_apply, ← ofMul_zpow, zpow_natCast, hU]
        rfl⟩)
  have hf : ∀ x, CoprodI.lift f (factorUnit x) = U x := fun x => by
    rw [factorUnit, CoprodI.lift_of]
    simp only [f, AddMonoidHom.toMultiplicativeLeft_apply_apply, toAdd_ofAdd]
    rw [show (1 : ZMod (factorOrder ε g m α x)) = ((1 : ℤ) : ZMod _) from Int.cast_one.symm,
      ZMod.lift_coe]
    simp
  refine ⟨CoprodI.lift f, hf, ?_⟩
  have hS : (CoprodI.lift f) (FreeGroup.lift (Sum.elim (fun _ => 1) fun p =>
      factorUnit (.inr (.inr p))) (surfaceWord ε g (r + (m + 1)))) =
      FreeGroup.lift (Sum.elim (fun _ => 1) fun p => U (.inr (.inr p)))
        (surfaceWord ε g (r + (m + 1))) :=
    DFunLike.congr_fun (FreeGroup.ext_hom ((CoprodI.lift f).comp (FreeGroup.lift _))
      (FreeGroup.lift (Sum.elim (fun _ => 1) fun p => U (.inr (.inr p)))) fun a => by
        rcases a with a | p <;> simp [hf]) _
  simp [lastValue, hS, map_list_prod, List.map_ofFn, Function.comp_def, hf, mul_assoc]

end LowDimensionalTopology.SeifertBordered

end
