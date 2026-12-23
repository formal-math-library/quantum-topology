import Canon.Other.Proofs.Lemmas.CharacterVariety.SurfaceRelator.SurfaceWord

/-!
# Non-orientable surfaces of odd Euler characteristic

An odd number `2 m + 1` of squares is a product of `m` commutators and a square, so for `m ≥ 1` a
handle word, whose group has reduced representation ring.
-/

open scoped MatrixGroups commutatorElement

namespace Canon.CharacterVariety.Relator

open Canon.SurfaceWord (orientableWord squaresWord squareWord commutatorWord Related)

/-- A product of `m` commutators followed by a square. -/
def oddWord (m : ℕ) : FreeGroup ((Fin m × Fin 2) ⊕ Unit) :=
  FreeGroup.map Sum.inl (orientableWord m) * FreeGroup.of (Sum.inr ()) ^ 2

/-- Separating the first pair, beside the generator of the square. -/
def firstHandleOddEquiv (m : ℕ) :
    Fin 2 ⊕ ((Fin m × Fin 2) ⊕ Unit) ≃ (Fin (m + 1) × Fin 2) ⊕ Unit :=
  (Equiv.sumAssoc _ _ _).symm.trans ((firstHandleEquiv m).sumCongr (Equiv.refl _))

theorem map_firstHandleOddEquiv (m : ℕ) :
    FreeGroup.map (firstHandleOddEquiv m) (handleWord (oddWord m)) = oddWord (m + 1) := by
  have h : FreeGroup.map (Sum.inl (β := Unit)) (orientableWord (m + 1)) =
      FreeGroup.map Sum.inl (FreeGroup.map (firstHandleEquiv m) (handleWord (orientableWord m))) :=
    (congrArg _ (map_firstHandleEquiv m)).symm
  simp only [oddWord, h, handleWord, map_mul, map_inv, map_pow, FreeGroup.map.of,
    FreeGroup.map.comp, mul_assoc]
  rfl

/-- An involution in `SL₂` over a field of characteristic zero is scalar. -/
theorem coe_eq_smul_one_of_mul_self {K : Type*} [Field K] [Algebra ℂ K] {X : SL(2, K)}
    (h : X * X = 1) : (X : Matrix (Fin 2) (Fin 2) K) = X.1 0 0 • 1 := by
  have h2 : (2 : K) ≠ 0 := by
    rw [← map_ofNat (algebraMap ℂ K) 2]
    exact (map_ne_zero (algebraMap ℂ K)).2 two_ne_zero
  have e : (X : Matrix (Fin 2) (Fin 2) K) = Matrix.adjugate X := by
    rw [← Matrix.SpecialLinearGroup.coe_inv, inv_eq_of_mul_eq_one_right h]
  rw [Matrix.adjugate_fin_two] at e
  have e00 := congrFun (congrFun e 0) 0
  have e01 := congrFun (congrFun e 0) 1
  have e10 := congrFun (congrFun e 1) 0
  simp at e00 e01 e10
  have h01 : X.1 0 1 = 0 :=
    (mul_eq_zero.1 (show (2 : K) * X.1 0 1 = 0 by linear_combination e01)).resolve_left h2
  have h10 : X.1 1 0 = 0 :=
    (mul_eq_zero.1 (show (2 : K) * X.1 1 0 = 0 by linear_combination e10)).resolve_left h2
  ext a b
  fin_cases a <;> fin_cases b <;> simp [h01, h10, e00]

/-- The solutions of a product of `m` commutators and a square have at most `6 m` parameters. -/
theorem hasParameterBound_oddWord : ∀ m : ℕ, HasParameterBound ℂ (oddWord m) (6 * m)
  | 0 => by
    intro K _ _ ρ h
    refine ⟨∅, by simp, ?_⟩
    rintro (⟨i, -⟩ | ⟨⟩)
    · exact i.elim0
    · refine entriesIn_of_eq_smul_one (coe_eq_smul_one_of_mul_self ?_)
      simpa [oddWord, orientableWord, List.ofFn_zero, pow_two] using h
  | m + 1 => by
    have h' := (hasParameterBound_oddWord m).handleWord.map (firstHandleOddEquiv m)
    rw [map_firstHandleOddEquiv] at h'
    refine h'.mono ?_
    simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]
    omega

/-- An odd number of squares is a product of commutators and a square. -/
theorem nonempty_mulEquiv_oddWord (m : ℕ) :
    Nonempty (PresentedGroup {squaresWord (2 * m + 1)} ≃* PresentedGroup {oddWord m}) := by
  let : BEq ((Fin m × Fin 2) ⊕ Unit) := instBEqOfDecidableEq
  let C : List (((Fin m × Fin 2) ⊕ Unit) × ((Fin m × Fin 2) ⊕ Unit)) :=
    List.ofFn fun i => (Sum.inl (i, 0), Sum.inl (i, 1))
  let c : (Fin m × Fin 2) ⊕ Unit := Sum.inr ()
  have hflat : (C.flatMap fun p => [p.1, p.2]).Nodup ∧
      ∀ z, z ∈ C.flatMap (fun p => [p.1, p.2]) ↔ ∃ q, z = Sum.inl q := by
    refine ⟨List.nodup_flatMap.2 ⟨fun p hp => ?_, ?_⟩, fun z => ?_⟩
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hp
      simp
    · exact List.pairwise_ofFn.2 fun i j hij => by
        simp [Function.onFun, Fin.ext_iff]; omega
    · simp only [C, List.mem_flatMap, List.mem_ofFn, List.mem_cons, List.not_mem_nil, or_false]
      constructor
      · rintro ⟨p, ⟨i, rfl⟩, rfl | rfl⟩ <;> exact ⟨_, rfl⟩
      · rintro ⟨⟨i, j⟩, rfl⟩
        exact ⟨_, ⟨i, rfl⟩, by fin_cases j <;> simp⟩
  have hnames : (([] : List ((Fin m × Fin 2) ⊕ Unit)) ++ [c] ++
      C.flatMap fun p => [p.1, p.2]).Nodup := by
    simp [c, hflat.1, hflat.2]
  have hcount : ∀ z : (Fin m × Fin 2) ⊕ Unit,
      (squareWord ([] ++ [c]) ++ commutatorWord C).countP
        (fun l : ((Fin m × Fin 2) ⊕ Unit) × Bool => l.1 = z) ≤ 2 :=
    fun z => by
      rw [List.countP_append, SurfaceWord.countP_squareWord, SurfaceWord.countP_commutatorWord,
        ← mul_add, ← List.count_append]
      have := List.nodup_iff_count_le_one.1 hnames z
      omega
  obtain ⟨S', c', hperm, hrel⟩ :=
    SurfaceWord.related_squareWord_commutatorWord [] C c hcount
  obtain ⟨hcard, ⟨e⟩⟩ := SurfaceWord.nonempty_mulEquiv_squaresWord (hperm.nodup_iff.2 hnames)
    fun z => by
      rw [hperm.mem_iff]
      rcases z with q | j
      · simp [hflat.2]
      · simp [c]
  obtain ⟨e'⟩ := ((SurfaceWord.related_rotate (commutatorWord C) (squareWord ([] ++ [c]))).trans
    hrel).nonempty_mulEquiv
  have hword : FreeGroup.mk (commutatorWord C ++ squareWord ([] ++ [c])) = oddWord m := by
    rw [← FreeGroup.mul_mk, SurfaceWord.mk_commutatorWord, SurfaceWord.mk_squareWord, oddWord,
      orientableWord, map_list_prod]
    simp [C, c, List.map_ofFn, Function.comp_def, map_commutatorElement]
  rw [hword] at e'
  have hlen : (S' ++ [c']).length = 2 * m + 1 := by
    rw [← hcard]
    simp [mul_comm]
  rw [hlen] at e
  exact ⟨(e'.trans e).symm⟩

/-- The representation ring of the group of a closed non-orientable surface of odd negative Euler
characteristic is reduced. -/
theorem isReduced_representationRing_squaresWord_odd {m : ℕ} (hm : 1 ≤ m) :
    IsReduced (representationRing (PresentedGroup {squaresWord (2 * m + 1)})) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  obtain ⟨e⟩ := nonempty_mulEquiv_oddWord (k + 1)
  have : IsReduced (representationRing (PresentedGroup {oddWord (k + 1)})) := by
    rw [← map_firstHandleOddEquiv]
    exact isReduced_representationRing_map (hasParameterBound_oddWord k)
      (by simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]
          omega) _
  exact isReduced_representationRing_of_mulEquiv e.symm

end Canon.CharacterVariety.Relator
