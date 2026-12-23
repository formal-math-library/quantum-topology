import Canon.Models.TangleStacking.StackingAnnuli

open Set Topology Real
open scoped unitInterval

noncomputable section

namespace TangleStacking

universe w

open RibbonTangle ChainWalk

variable {Lab : Type w} {T₁ T₂ : RibbonTangle Lab} {h : T₁.target = T₂.source}

/-- An annulus of a ribbon tangle lies strictly between the planes. -/
theorem annulus_mem_Ioo (T : RibbonTangle Lab) (a : Fin T.annuli) (p : Circle × I) :
    (T.toFun (.inr (a, p))).2.2 ∈ Ioo (0 : ℝ) 1 := by
  rcases T.mem_Ioo (.inr (a, p)) with hI | ⟨b, e, s, he⟩
  · exact hI
  · cases he

/-- A squeezed band of a factor never meets a squeezed annulus of a factor. -/
theorem pieceVal_ne_annVal (p : StackPiece T₁ T₂) (u s : I) (a : Fin T₁.annuli ⊕ Fin T₂.annuli)
    (z : Circle × I) : pieceVal T₁ T₂ p u s ≠ annVal T₁ T₂ h (.inl a) z := by
  intro he
  have hh := congrArg (fun q : ℝ × ℝ × ℝ => q.2.2) he
  rcases p with b | b <;> rcases a with a | a
  · exact Sum.inl_ne_inr (T₁.isEmbedding.injective (lowerSqueeze_injective he))
  · have h1 := T₁.mem_Icc (.inl (b, u, s))
    have h2 := annulus_mem_Ioo T₂ a z
    simp only [pieceVal, annVal, lowerSqueeze, upperSqueeze] at hh
    linarith [h1.2, h2.1]
  · have h1 := T₂.mem_Icc (.inl (b, u, s))
    have h2 := annulus_mem_Ioo T₁ a z
    simp only [pieceVal, annVal, lowerSqueeze, upperSqueeze] at hh
    linarith [h1.1, h2.2]
  · exact Sum.inl_ne_inr (T₂.isEmbedding.injective (upperSqueeze_injective he))

/-- Two squeezed annuli of the factors meet only as one annulus at one point. -/
theorem annVal_inl_inj {a a' : Fin T₁.annuli ⊕ Fin T₂.annuli} {z z' : Circle × I}
    (he : annVal T₁ T₂ h (.inl a) z = annVal T₁ T₂ h (.inl a') z') : a = a' ∧ z = z' := by
  have hh := congrArg (fun q : ℝ × ℝ × ℝ => q.2.2) he
  rcases a with a | a <;> rcases a' with a' | a'
  · have := T₁.isEmbedding.injective (lowerSqueeze_injective he)
    simp only [Sum.inr.injEq, Prod.mk.injEq] at this
    obtain ⟨rfl, rfl⟩ := this
    exact ⟨rfl, rfl⟩
  · have h1 := annulus_mem_Ioo T₁ a z
    have h2 := annulus_mem_Ioo T₂ a' z'
    simp only [annVal, lowerSqueeze, upperSqueeze] at hh
    linarith [h1.2, h2.1]
  · have h1 := annulus_mem_Ioo T₂ a z
    have h2 := annulus_mem_Ioo T₁ a' z'
    simp only [annVal, lowerSqueeze, upperSqueeze] at hh
    linarith [h1.1, h2.2]
  · have := T₂.isEmbedding.injective (upperSqueeze_injective he)
    simp only [Sum.inr.injEq, Prod.mk.injEq] at this
    obtain ⟨rfl, rfl⟩ := this
    exact ⟨rfl, rfl⟩

/-- A value of the glued map of a cycle is a squeezed value of a band of a factor. -/
theorem cycleGlue_eq_pieceVal (q : CyclePoint (stackNext T₁ T₂ h)) (x : ℝ) (s : I) :
    ∃ p u, cycleGlue T₁ T₂ h q (x, (s : ℝ)) = pieceVal T₁ T₂ p u s := by
  have hmem : x - ⌊x⌋ ∈ Icc (0 : ℝ) 1 :=
    ⟨by linarith [Int.floor_le x], by linarith [Int.lt_floor_add_one x]⟩
  exact ⟨_, _, pieceMap_coe _ ⟨x - ⌊x⌋, hmem⟩ s⟩

/-- A value of a composite band is a squeezed value of a band of a factor. -/
theorem stackBandMap_eq_pieceVal (i : Fin (stackBands T₁ T₂ h)) (t s : I) :
    ∃ p u, stackBandMap T₁ T₂ h i ((t : ℝ), (s : ℝ)) = pieceVal T₁ T₂ p u s := by
  obtain ⟨j, hj, h1, h2⟩ := exists_segment (bandLen_pos h i) t.2
  unfold stackBandMap
  exact ⟨_, _, chainMap_coe (bandLen_pos h i) (bandChain_next h i) stackWidth_pos stackWidth_le
    stackWidth_le_eps' hj h1 h2 s⟩

/-- The chosen points of two cycles on one cycle are the same. -/
theorem cycleRep_eq {c c' : Fin (stackCycles T₁ T₂ h)} {n : ℤ}
    (hn : (stackCycle T₁ T₂ h ^ n) (cycleRep T₁ T₂ h c') = cycleRep T₁ T₂ h c) : c = c' := by
  have hs : (stackCycle T₁ T₂ h).SameCycle (cycleRep T₁ T₂ h c') (cycleRep T₁ T₂ h c) := ⟨n, hn⟩
  have hq : (Quotient.mk _ (cycleRep T₁ T₂ h c') : StackCycleClass T₁ T₂ h) =
      Quotient.mk _ (cycleRep T₁ T₂ h c) := Quotient.sound hs
  simp only [cycleRep, Quotient.out_eq] at hq
  exact ((Fintype.equivFin _).symm.injective hq).symm

/-- A power of the cycle map that fixes a point is a multiple of the length of its cycle. -/
theorem cycleLen_dvd {q : CyclePoint (stackNext T₁ T₂ h)} {n : ℤ}
    (hn : (stackCycle T₁ T₂ h ^ n) q = q) : (cycleLen partialInj_stackNext q : ℤ) ∣ n := by
  have h1 : (stackCycle T₁ T₂ h ^ n) • q = q := hn
  rw [MulAction.zpow_smul_eq_iff_minimalPeriod_dvd] at h1
  exact h1

/-- Two angles in `(-π, π]` that differ by a multiple of `2π` are equal. -/
theorem arg_eq_of_add_int_mul {a a' : ℝ} (ha : a ∈ Ioc (-π) π) (ha' : a' ∈ Ioc (-π) π) {m : ℤ}
    (hm : a' = a + 2 * π * m) : a' = a := by
  have hπ := pi_pos
  rcases lt_trichotomy m 0 with h0 | h0 | h0
  · have : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h0
    nlinarith [ha.1, ha.2, ha'.1, ha'.2]
  · rw [hm, h0]
    simp
  · have : (1 : ℝ) ≤ m := by exact_mod_cast h0
    nlinarith [ha.1, ha.2, ha'.1, ha'.2]

/-- The annuli of two cycles meet only as one annulus at one point. -/
theorem annVal_inr_inj {c c' : Fin (stackCycles T₁ T₂ h)} {p p' : Circle × I}
    (he : annVal T₁ T₂ h (.inr c) p = annVal T₁ T₂ h (.inr c') p') : c = c' ∧ p = p' := by
  rw [annVal_inr, annVal_inr] at he
  obtain ⟨hs, n, hn, hx⟩ := cycleGlue_inj he
  have hcc := cycleRep_eq hn
  subst hcc
  refine ⟨rfl, ?_⟩
  obtain ⟨m, rfl⟩ := cycleLen_dvd hn
  set L := cycleLen partialInj_stackNext (cycleRep T₁ T₂ h c) with hLdef
  have hL : (0 : ℝ) < L := by exact_mod_cast cycleLen_pos partialInj_stackNext _
  have hπ : 0 < 2 * π := by positivity
  have e1 : (L : ℝ) * (Complex.arg (p'.1 : ℂ) / (2 * π)) =
      L * (Complex.arg (p.1 : ℂ) / (2 * π) + m) := by
    rw [hx]
    push_cast
    ring
  have e2 := mul_left_cancel₀ hL.ne' e1
  have e3 : Complex.arg (p'.1 : ℂ) = Complex.arg (p.1 : ℂ) + 2 * π * m := by
    field_simp at e2
    linarith
  have e4 := arg_eq_of_add_int_mul ⟨Complex.neg_pi_lt_arg _, Complex.arg_le_pi _⟩
    ⟨Complex.neg_pi_lt_arg _, Complex.arg_le_pi _⟩ e3
  exact Prod.ext (Circle.injective_arg e4.symm) hs

/-- Two annuli of the composite meet only as one annulus at one point. -/
theorem annVal_inj {k k' : AnnKind T₁ T₂ h} {p p' : Circle × I}
    (he : annVal T₁ T₂ h k p = annVal T₁ T₂ h k' p') : k = k' ∧ p = p' := by
  rcases k with a | c <;> rcases k' with a' | c'
  · obtain ⟨rfl, rfl⟩ := annVal_inl_inj he
    exact ⟨rfl, rfl⟩
  · rw [annVal_inr] at he
    obtain ⟨q, u, hq⟩ := cycleGlue_eq_pieceVal (cycleRep T₁ T₂ h c') _ p'.2
    rw [hq] at he
    exact absurd he.symm (pieceVal_ne_annVal _ _ _ _ _)
  · rw [annVal_inr] at he
    obtain ⟨q, u, hq⟩ := cycleGlue_eq_pieceVal (cycleRep T₁ T₂ h c) _ p.2
    rw [hq] at he
    exact absurd he (pieceVal_ne_annVal _ _ _ _ _)
  · obtain ⟨rfl, rfl⟩ := annVal_inr_inj he
    exact ⟨rfl, rfl⟩

/-- A composite band never meets an annulus of the composite. -/
theorem stackBandMap_ne_annVal (i : Fin (stackBands T₁ T₂ h)) (t s : I) (k : AnnKind T₁ T₂ h)
    (p : Circle × I) : stackBandMap T₁ T₂ h i ((t : ℝ), (s : ℝ)) ≠ annVal T₁ T₂ h k p := by
  rcases k with a | c
  · obtain ⟨q, u, hq⟩ := stackBandMap_eq_pieceVal i t s
    rw [hq]
    exact pieceVal_ne_annVal _ _ _ _ _
  · rw [annVal_inr]
    exact stackBandMap_ne_cycleGlue i _ t s p.2 _

variable (T₁ T₂ h) in
/-- The map of the composite: the composite bands, then the annuli of each kind. -/
def stackFun :
    (Fin (stackBands T₁ T₂ h) × I × I) ⊕ (Fin (stackAnnuli T₁ T₂ h) × Circle × I) →
      ℝ × ℝ × ℝ
  | .inl (i, p) => stackBandMap T₁ T₂ h i ((p.1 : ℝ), (p.2 : ℝ))
  | .inr (j, p) => annVal T₁ T₂ h (annEquiv T₁ T₂ h j) p

/-- The map of the composite is continuous. -/
theorem continuous_stackFun : Continuous (stackFun T₁ T₂ h) := by
  refine continuous_sum_dom.2 ⟨continuous_prod_of_discrete_left.2 fun i => ?_,
    continuous_prod_of_discrete_left.2 fun j => ?_⟩
  · simp only [Function.comp_def, stackFun]
    exact (stackBand_smooth h i).1.continuous.comp ((continuous_subtype_val.comp
      continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd))
  · simp only [Function.comp_def, stackFun]
    exact continuous_annVal _

/-- The map of the composite is injective. -/
theorem stackFun_injective : Function.Injective (stackFun T₁ T₂ h) := by
  rintro (⟨i, t, s⟩ | ⟨j, p⟩) (⟨i', t', s'⟩ | ⟨j', p'⟩) he
  · obtain ⟨rfl, rfl, rfl⟩ := stackBandMap_inj he
    rfl
  · exact absurd he (stackBandMap_ne_annVal i t s _ p')
  · exact absurd he.symm (stackBandMap_ne_annVal i' t' s' _ p)
  · obtain ⟨hk, rfl⟩ := annVal_inj he
    rw [(annEquiv T₁ T₂ h).injective hk]

/-- The map of the composite is an embedding. -/
theorem isEmbedding_stackFun : IsEmbedding (stackFun T₁ T₂ h) :=
  (continuous_stackFun.isClosedEmbedding stackFun_injective).isEmbedding

end TangleStacking
