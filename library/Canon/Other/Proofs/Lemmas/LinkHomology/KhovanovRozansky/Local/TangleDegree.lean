import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Local.TangleCoefficient

/-!
# Degrees of the chains over a tangle in a marked diagram

A monomial in the other marks of degree `d` times a homogeneous chain of the tangle is
homogeneous, of quantum degree larger by `2 d` and by the shift of the smoothed crossings that are
not in the tangle; and every homogeneous supported chain is a sum of such.
-/

noncomputable section

namespace Canon.LinkHomology.KhovanovRozansky

open MvPolynomial

/-- A substitution of variables sends monomials to monomials. -/
lemma eval₂Hom_X_comp_monomial {R S α τ : Type*} [CommRing R] [CommRing S]
    (φ : R →+* MvPolynomial τ S) (f : α → τ) (a : α →₀ ℕ) (r : R) :
    eval₂Hom φ (fun i => X (f i)) (monomial a r) = φ r * monomial (a.mapDomain f) 1 := by
  rw [eval₂Hom_monomial, monomial_eq (s := a.mapDomain f), map_one, one_mul,
    Finsupp.prod_mapDomain_index (fun _ => pow_zero _) fun _ _ _ => pow_add _ _ _]

namespace TangleEmbedding

variable {D : LinkDiagram} {b : ℕ} {T : VirtualTangleDiagram b} {μ : LinkMarking D}
  {ν : Marking T} (ι : TangleEmbedding μ ν) (n : ℕ)

/-- The exponent of a product of a monomial in the other marks, one in the marks of the tangle
and one in its boundary points. -/
def exponent (a : ι.OuterMark →₀ ℕ) (α : ν.InternalMark →₀ ℕ) (β : Fin b →₀ ℕ) :
    μ.InternalMark →₀ ℕ :=
  a.mapDomain Subtype.val + α.mapDomain (fun i => ι.mark (.inl i)) +
    β.mapDomain fun j => ι.mark (.inr j)

lemma outerMonomial_mul_eval_monomial (a : ι.OuterMark →₀ ℕ) (α : ν.InternalMark →₀ ℕ)
    (β : Fin b →₀ ℕ) (q : ℚ) :
    ι.outerMonomial a * ι.eval (monomial α (monomial β q)) =
      monomial (ι.exponent a α β) (C q) := by
  rw [exponent, outerMonomial, join, eval₂Hom_X_comp_monomial, map_one, one_mul, eval,
    Marking.evalMarks, eval₂Hom_X_comp_monomial, eval₂Hom_X_comp_monomial,
    show algebraMap ℚ μ.Ring q = C (C q) from rfl, C_mul_monomial, monomial_mul, monomial_mul]
  simp only [one_mul, mul_one, add_assoc, add_comm (β.mapDomain _)]

lemma exponent_add (a a' : ι.OuterMark →₀ ℕ) (α α' : ν.InternalMark →₀ ℕ) (β β' : Fin b →₀ ℕ) :
    ι.exponent (a + a') (α + α') (β + β') = ι.exponent a α β + ι.exponent a' α' β' := by
  simp only [exponent, Finsupp.mapDomain_add]
  abel

lemma degree_exponent (a : ι.OuterMark →₀ ℕ) (α : ν.InternalMark →₀ ℕ) (β : Fin b →₀ ℕ) :
    (ι.exponent a α β).degree = a.degree + α.degree + β.degree := by
  simp only [exponent, map_add, Finsupp.degree_mapDomain]

lemma exists_exponent_eq (e : μ.InternalMark →₀ ℕ) : ∃ a α β, ι.exponent a α β = e := by
  induction e using Finsupp.induction with
  | zero => exact ⟨0, 0, 0, by simp [exponent]⟩
  | single_add m k e _ _ ih =>
    obtain ⟨a, α, β, rfl⟩ := ih
    by_cases h : m ∈ Set.range ι.mark
    · obtain ⟨i | j, rfl⟩ := h
      · exact ⟨0 + a, Finsupp.single i k + α, 0 + β,
          by rw [exponent_add]; simp [exponent, Finsupp.mapDomain_single]⟩
      · exact ⟨0 + a, 0 + α, Finsupp.single j k + β,
          by rw [exponent_add]; simp [exponent, Finsupp.mapDomain_single]⟩
    · exact ⟨Finsupp.single ⟨m, h⟩ k + a, 0 + α, 0 + β,
        by rw [exponent_add]; simp [exponent, Finsupp.mapDomain_single]⟩

open scoped Classical in
/-- The quantum shift of the smoothed crossings that are not in the tangle. -/
def outerShift : ℤ :=
  ∑ c ∈ Finset.univ.filter fun c => c ∉ Set.range ι.crossing,
    if D.isPositive c then (n : ℤ) - 1 else 1 - n

lemma resolutionShift_map (t : Finset (Fin T.numCrossings)) :
    resolutionShift n D (t.map ι.crossing) = Marking.quantumShift T n t + ι.outerShift n := by
  classical
  rw [resolutionShift, ← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun c => c ∈ Set.range ι.crossing), outerShift]
  refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun c hc => ?_)
  · have : (Finset.univ.filter fun c => c ∈ Set.range ι.crossing) =
        Finset.univ.map ι.crossing := by
      ext c; simp
    rw [this, Finset.sum_map, Marking.quantumShift]
    exact Finset.sum_congr rfl fun x _ => by
      simp only [ι.isPositive_crossing, Finset.mem_map']
  · have : c ∉ t.map ι.crossing := fun h => (Finset.mem_filter.1 hc).2 <| by
      obtain ⟨x, -, rfl⟩ := Finset.mem_map.1 h
      exact ⟨x, rfl⟩
    rw [if_neg this, if_neg this]

lemma resolutionHeight_map (t : Finset (Fin T.numCrossings)) :
    resolutionHeight D (t.map ι.crossing) = Marking.height T t := by
  rw [resolutionHeight, Finset.sum_map, Marking.height]
  simp only [ι.isPositive_crossing]

lemma rowDegree_row (t : Finset (Fin T.numCrossings)) (r : Fin ν.numRows) :
    μ.rowDegree n (t.map ι.crossing) (ι.row r) = ν.rowDegree n t r := by
  induction r using Fin.addCases with
  | left q =>
    obtain ⟨⟨x, u⟩, rfl⟩ := finProdFinEquiv.surjective q
    rw [ι.row_crossing]
    simp only [Marking.rowDegree]
    refine (Fin.append_left _ _ _).trans (Eq.trans ?_ (Fin.append_left _ _ _).symm)
    erw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    by_cases h : x ∈ t ∧ u = 1
    · rw [if_pos h]
      exact if_pos (And.intro ((Finset.mem_map' ι.crossing).2 h.1) h.2)
    · rw [if_neg h]
      exact if_neg fun h' => h (And.intro ((Finset.mem_map' ι.crossing).1 h'.1) h'.2)
  | right q =>
    rw [ι.row_arc]
    simp only [Marking.rowDegree, Fin.append_right]

lemma quantumDegree_map (t : Finset (Fin T.numCrossings)) (S : Finset (Fin ν.numRows))
    (a : ι.OuterMark →₀ ℕ) (α : ν.InternalMark →₀ ℕ) (β : Fin b →₀ ℕ) :
    2 * ((ι.exponent a α β).degree : ℤ) + (∑ r ∈ S.map ι.row, μ.rowDegree n (t.map ι.crossing) r) -
        (t.map ι.crossing).card + resolutionShift n D (t.map ι.crossing) =
      2 * (β.degree : ℤ) + ν.stateDegree n t S α + 2 * (a.degree : ℤ) + ι.outerShift n := by
  rw [Finset.sum_map, Finset.card_map, ι.resolutionShift_map, degree_exponent,
    Marking.stateDegree, Finset.sum_congr rfl fun r _ => ι.rowDegree_row n t r]
  push_cast
  ring

/-- One monomial on a set of rows in a resolution. -/
lemma mem_part_single_monomial {s : Finset (Fin D.numCrossings)} {S : Finset (Fin μ.numRows)}
    {e : μ.InternalMark →₀ ℕ} (x : MvPolynomial (Fin 0) ℚ) :
    (Pi.single s (Pi.single S (monomial e x)) : μ.Chain) ∈
      μ.part n S.card (resolutionHeight D s)
        (2 * (e.degree : ℤ) + (∑ r ∈ S, μ.rowDegree n s r) - s.card + resolutionShift n D s) := by
  classical
  intro t U c d h
  obtain rfl : t = s := by_contra fun ht => h (by simp [ht])
  rw [Pi.single_eq_same] at h
  obtain rfl : U = S := by_contra fun hU => h (by simp [hU])
  rw [Pi.single_eq_same, coeff_monomial] at h
  split at h
  · next hec => exact ⟨rfl, rfl, by rw [hec]⟩
  · exact absurd (coeff_zero d) h

lemma outerMonomial_smul_extend_single (a : ι.OuterMark →₀ ℕ) (t : Finset (Fin T.numCrossings))
    (S : Finset (Fin ν.numRows)) (x : ν.Ring) :
    ι.outerMonomial a • ι.extend (Pi.single t (Pi.single S x)) =
      Pi.single (t.map ι.crossing) (Pi.single (S.map ι.row)
        (embeddingSign ι.crossing t * embeddingSign ι.row S * (ι.outerMonomial a * ι.eval x))) := by
  classical
  funext s U
  by_cases ht : ∃ t' : Finset (Fin T.numCrossings), t'.map ι.crossing = s
  · obtain ⟨t', rfl⟩ := ht
    rw [Pi.smul_apply, Pi.smul_apply, ι.extend_apply_map, Pi.smul_apply]
    by_cases hU : ∃ S' : Finset (Fin ν.numRows), S'.map ι.row = U
    · obtain ⟨S', rfl⟩ := hU
      rw [pushChain_apply_map]
      by_cases e : t' = t
      · subst e
        by_cases e' : S' = S
        · subst e'
          simp only [Pi.single_eq_same, smul_eq_mul]
          ring
        · simp [Pi.single_eq_of_ne e', Pi.single_eq_of_ne fun h => e' (Finset.map_injective _ h)]
      · simp [Pi.single_eq_of_ne e, Pi.single_eq_of_ne fun h => e (Finset.map_injective _ h)]
    · push Not at hU
      rw [pushChain_apply_of_forall_ne _ _ _ hU]
      by_cases e : t' = t
      · subst e
        simp [Pi.single_eq_of_ne (Ne.symm (hU S))]
      · simp [Pi.single_eq_of_ne fun h => e (Finset.map_injective _ h)]
  · push Not at ht
    rw [Pi.smul_apply, ι.extend_apply_of_forall_ne _ ht, smul_zero]
    simp [Pi.single_eq_of_ne (Ne.symm (ht t))]

/-- The signs of the reorderings as rational numbers. -/
lemma embeddingSign_eq_C {t : Finset (Fin T.numCrossings)} {S : Finset (Fin ν.numRows)} :
    (embeddingSign ι.crossing t * embeddingSign ι.row S : μ.Ring) =
      C (C (embeddingSign ι.crossing t * embeddingSign ι.row S)) := by
  simp [map_embeddingSign]

/-- A monomial in the other marks times a homogeneous chain of the tangle is homogeneous. -/
theorem outerMonomial_smul_extend_mem_part (a : ι.OuterMark →₀ ℕ) {w : ν.StateChain} {p : ZMod 2}
    {i j : ℤ} (hw : ν.IsStateHomogeneous n w p i j) :
    ι.outerMonomial a • ι.extend w ∈ μ.part n p i (j + 2 * (a.degree : ℤ) + ι.outerShift n) := by
  classical
  have hadd : ∀ u v : μ.Chain, u ∈ μ.part n p i (j + 2 * (a.degree : ℤ) + ι.outerShift n) →
      v ∈ μ.part n p i (j + 2 * (a.degree : ℤ) + ι.outerShift n) →
      u + v ∈ μ.part n p i (j + 2 * (a.degree : ℤ) + ι.outerShift n) := fun u v hu hv
          s S c d h => by
    by_cases h₁ : ((u s S).coeff c).coeff d = 0
    · exact hv s S c d (by simpa [h₁] using h)
    · exact hu s S c d h₁
  have hzero : (0 : μ.Chain) ∈ μ.part n p i (j + 2 * (a.degree : ℤ) + ι.outerShift n) :=
    fun s S c d h => absurd (by simp) h
  have hsum : w = ∑ t, ∑ S, ∑ α ∈ (w t S).support, ∑ β ∈ ((w t S).coeff α).support,
      (Pi.single t (Pi.single S (monomial α (monomial β (((w t S).coeff α).coeff β)))) :
        ν.StateChain) := by
    funext t U
    simp only [Finset.sum_apply]
    rw [Finset.sum_eq_single t (fun t' _ ht => by simp [Pi.single_eq_of_ne ht.symm]) (by simp),
      Finset.sum_eq_single U (fun S _ hS => by simp [Pi.single_eq_of_ne hS.symm]) (by simp)]
    simp only [Pi.single_eq_same, ← map_sum, ← as_sum]
  rw [hsum, map_sum, Finset.smul_sum]
  refine Finset.sum_induction _ _ hadd hzero fun t _ => ?_
  rw [map_sum, Finset.smul_sum]
  refine Finset.sum_induction _ _ hadd hzero fun S _ => ?_
  rw [map_sum, Finset.smul_sum]
  refine Finset.sum_induction _ _ hadd hzero fun α _ => ?_
  rw [map_sum, Finset.smul_sum]
  refine Finset.sum_induction _ _ hadd hzero fun β hβ => ?_
  obtain ⟨hp, hi, hj⟩ := hw t S α β (mem_support_iff.1 hβ)
  rw [ι.outerMonomial_smul_extend_single, ι.outerMonomial_mul_eval_monomial, ι.embeddingSign_eq_C,
    C_mul_monomial]
  have h := mem_part_single_monomial (μ := μ) n (s := t.map ι.crossing) (S := S.map ι.row)
    (e := ι.exponent a α β) (C (embeddingSign ι.crossing t * embeddingSign ι.row S) *
      C (((w t S).coeff α).coeff β))
  rw [Finset.card_map, hp, ι.resolutionHeight_map, hi] at h
  erw [ι.quantumDegree_map, hj] at h
  exact h

/-- A homogeneous supported chain is a sum of monomials in the other marks times homogeneous
chains of the tangle. -/
theorem induction_part {p : ZMod 2} {i j : ℤ} {P : μ.Chain → Prop} (zero : P 0)
    (add : ∀ u v, P u → P v → P (u + v))
    (monomial_smul : ∀ a w, ν.IsStateHomogeneous n w p i
      (j - 2 * (a.degree : ℤ) - ι.outerShift n) → P (ι.outerMonomial a • ι.extend w))
    {v : μ.Chain} (hs : ι.IsSupported v) (hv : v ∈ μ.part n p i j) : P v := by
  classical
  have hsum : v = ∑ s, ∑ S, ∑ e ∈ (v s S).support,
      (Pi.single s (Pi.single S (monomial e ((v s S).coeff e))) : μ.Chain) := by
    funext t U
    simp only [Finset.sum_apply]
    rw [Finset.sum_eq_single t (fun t' _ ht => by simp [Pi.single_eq_of_ne ht.symm]) (by simp),
      Finset.sum_eq_single U (fun S _ hS => by simp [Pi.single_eq_of_ne hS.symm]) (by simp)]
    simp only [Pi.single_eq_same, ← as_sum]
  rw [hsum]
  refine Finset.sum_induction _ P add zero fun s _ => Finset.sum_induction _ P add zero fun S _ =>
    Finset.sum_induction _ P add zero fun e he => ?_
  have hne : v s S ≠ 0 := fun h => by simp [h] at he
  obtain ⟨⟨t, rfl⟩, S', rfl⟩ := hs s S hne
  obtain ⟨a, α, β, rfl⟩ := ι.exists_exponent_eq e
  generalize hx : (v (t.map ι.crossing) (S'.map ι.row)).coeff (ι.exponent a α β) = x
  obtain ⟨q, rfl⟩ := C_surjective (R := ℚ) (Fin 0) x
  have hq : q ≠ 0 := fun h => mem_support_iff.1 he (by rw [hx, h, map_zero])
  obtain ⟨hp, hi, hj⟩ := hv _ _ (ι.exponent a α β) 0 (by rw [hx, coeff_C, if_pos rfl]; exact hq)
  rw [Finset.card_map] at hp
  rw [ι.resolutionHeight_map] at hi
  erw [ι.quantumDegree_map] at hj
  convert monomial_smul a (Pi.single t (Pi.single S'
    (monomial α (monomial β (embeddingSign ι.crossing t * embeddingSign ι.row S' * q))))) ?_ using 1
  · rw [ι.outerMonomial_smul_extend_single, ι.outerMonomial_mul_eval_monomial, ι.embeddingSign_eq_C,
      C_mul_monomial, ← map_mul, ← mul_assoc,
      show embeddingSign ι.crossing t * embeddingSign ι.row S' *
          (embeddingSign ι.crossing t * embeddingSign ι.row S') = (1 : ℚ) by
        linear_combination (embeddingSign ι.row S' * embeddingSign ι.row S') *
          embeddingSign_mul_self (R := ℚ) ι.crossing t +
          embeddingSign_mul_self (R := ℚ) ι.row S', one_mul]
  · intro t' U c d h
    obtain rfl : t' = t := by_contra fun ht => h (by simp [ht])
    rw [Pi.single_eq_same] at h
    obtain rfl : U = S' := by_contra fun hU => h (by simp [hU])
    rw [Pi.single_eq_same, coeff_monomial] at h
    split at h
    · next hc =>
      subst hc
      rw [coeff_monomial] at h
      split at h
      · next hd =>
        subst hd
        exact ⟨hp, hi, by linarith⟩
      · exact absurd rfl h
    · exact absurd (coeff_zero d) h

/-- The coefficients of a homogeneous supported chain are homogeneous. -/
theorem isStateHomogeneous_coefficient {p : ZMod 2} {i j : ℤ} (a : ι.OuterMark →₀ ℕ)
    {v : μ.Chain} (hs : ι.IsSupported v) (hv : v ∈ μ.part n p i j) :
    ν.IsStateHomogeneous n (ι.coefficient a v) p i
      (j - 2 * (a.degree : ℤ) - ι.outerShift n) := by
  classical
  refine ι.induction_part n (P := fun v => ν.IsStateHomogeneous n (ι.coefficient a v) p i
    (j - 2 * (a.degree : ℤ) - ι.outerShift n)) ?_ ?_ ?_ hs hv
  · intro s S c d h
    simp at h
  · intro u u' hu hu' s S c d h
    rw [map_add] at h
    by_cases h₁ : ((ι.coefficient a u s S).coeff c).coeff d = 0
    · exact hu' s S c d (by simpa [h₁] using h)
    · exact hu s S c d h₁
  · intro c w hw
    rw [ι.coefficient_outerMonomial_smul_extend]
    split
    · next h => rwa [← h]
    · intro s S c d h
      simp at h

end TangleEmbedding

end Canon.LinkHomology.KhovanovRozansky

end
