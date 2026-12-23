/-
A normal system with the loop numbers of a homotopic triangular system of the mixed cone has a
zero corner at every port.
-/
import Canon.Lemmas.Surface.IdealRealization.PantsBacktrack
import Canon.Lemmas.Surface.NormalCurve.Reverse
import Canon.Lemmas.Surface.PantsPattern.PortChain
import Canon.Lemmas.Surface.VertexSlide.States

/-!
# Systems with the least loop numbers are taut

Let `T` be a triangulation of a surface `S` by the pattern of a pants decomposition, with one
vertex on each pants curve, and `lam` its restriction to the complement `U` of the vertices.
Let a normal curve system of `lam` have corner numbers in the mixed cone, positive on the loops
and with the triangle inequalities in every pair of pants, and let a second normal curve
system correspond to it curve by curve, each curve of the first being freely homotopic in `S`
to its partner run forwards or backwards.  The first system has the least numbers of points on
the loops
(`Surface.IdealTriangulation.IsNormalSystem.ncard_le_encard_of_loopHomotopic_of_mixedCone`).
If the second system has no more points on the loops than the first, it is *taut*: at every
port of every pair of pants one of its five corner numbers vanishes.  Otherwise the arcs
nearest to the vertex would form a strand round the port
(`Surface.PantsPattern.exists_chain_of_forall_portCorner_pos`), a curve of the second system
would cross the pants curve at this port twice in a row, and it would have two more points on
this loop than its partner
(`Surface.IdealTriangulation.IsNormalSystem.ncard_add_two_le_of_loopHomotopic_of_mixedCone`).

## Main statements

* `IsNormalSystem.not_forall_portCorner_pos_of_equiv_loopHomotopic_of_mixedCone`, in the
  namespace `Surface.IdealTriangulation`: a normal system which corresponds to a triangular
  system of the mixed cone by free homotopies and has at most its numbers of points on the
  loops has a zero corner at every port.
-/

open scoped Manifold ContDiff Topology
open Set Sum TopologicalSpace

noncomputable section

namespace Surface

namespace IdealTriangulation

variable {P Γ : Type*} [DecidableEq Γ] [Finite Γ] {S : Type*} [TopologicalSpace S] {U : Opens S}
  {lam : IdealTriangulation U (P × (Bool ⊕ Fin 3)) (Γ ⊕ P × Fin 3 × Bool)} {Q : PantsPattern P Γ}
  [ChartedSpace (EuclideanHalfSpace 2) S] {V : Set S} {n n' : ℕ} {γ : Fin n → ℝ → U}
  {m : Fin n → ℕ} {t : Fin n → ℤ → ℝ} {f : Fin n → ℤ → P × (Bool ⊕ Fin 3)}
  {a b : Fin n → ℤ → Fin 3} {y : Fin n → ℤ → ℝ → Fin 3 → ℝ} {γ' : Fin n' → ℝ → U}
  {m' : Fin n' → ℕ} {t' : Fin n' → ℤ → ℝ} {f' : Fin n' → ℤ → P × (Bool ⊕ Fin 3)}
  {a' b' : Fin n' → ℤ → Fin 3} {y' : Fin n' → ℤ → ℝ → Fin 3 → ℝ}
  {x x' : P × (Bool ⊕ Fin 3) → Fin 3 → ℕ}

/-- **A system with the least loop numbers is taut.**  Let a normal curve system `γ` of the
triangulation of a pants pattern have corner numbers `x` in the mixed cone, positive on the
loops and with the triangle inequalities in every pair of pants.  Let `γ'` be a normal curve
system with corner numbers `x'` whose curves correspond bijectively to the curves of `γ`, each
curve of `γ` being freely homotopic in the surface to its partner run forwards or backwards,
and let `γ'` have at most as many points on the loop of every pants curve as `γ`.  Then at
every port of every pair of pants one of the five corner numbers of `γ'` vanishes. -/
theorem IsNormalSystem.not_forall_portCorner_pos_of_equiv_loopHomotopic_of_mixedCone
    (T : PuncturedIdealTriangulation S V (P × (Bool ⊕ Fin 3)) (Γ ⊕ P × Fin 3 × Bool))
    (hT : T.side = Q.side) (hlam : lam.side = Q.side)
    (hface : ∀ g (z : idealTriangle), (lam.faceMap g z : S) = T.faceMap g (toSimplex z))
    (hn : lam.IsNormalSystem γ)
    (hcs : ∀ i, lam.IsCutStructure (γ i) (m i) (t i) (f i) (a i) (b i) (y i))
    (hN : ∀ g k, (lam.sideParams (⋃ i, range (γ i)) g k).ncard = x g k + x g (k + 1))
    (hcone : ∀ p j, x (p, inr j) 1 = 0) (hpos : ∀ p j, 0 < x (p, inr j) 2)
    (htri : ∀ p j, x (p, inr j) 2 ≤ x (p, inr (j + 1)) 2 + x (p, inr (j + 2)) 2)
    (hn' : lam.IsNormalSystem γ')
    (hcs' : ∀ i, lam.IsCutStructure (γ' i) (m' i) (t' i) (f' i) (a' i) (b' i) (y' i))
    (hN' : ∀ g k, (lam.sideParams (⋃ i, range (γ' i)) g k).ncard = x' g k + x' g (k + 1))
    (σ : Fin n ≃ Fin n') {ε : Fin n → ℝ} (hε : ∀ i, ε i = 1 ∨ ε i = -1)
    (hH : ∀ i, LoopHomotopic (fun τ => (γ i τ : S)) fun τ => (γ' (σ i) (ε i * τ) : S))
    (hle : ∀ c, ((⋃ i, range (γ' i)) ∩ lam.edgeSet (inl c)).encard ≤
      ((⋃ i, range (γ i)) ∩ lam.edgeSet (inl c)).encard)
    (p : P) (j : Fin 3) :
    ¬ ∀ i : Fin 5, 0 < x' (Q.portCorner p j i).1 (Q.portCorner p j i).2 := by
  intro hpos5
  obtain ⟨⟨p', j'⟩, ⟨hc', hcurve⟩, -⟩ := Q.existsUnique (Q.curve p j) (!Q.colour p)
  obtain ⟨A, hA0, hAs, hA0s, hA5s, hAmid⟩ :=
    PantsPattern.exists_chain_of_forall_portCorner_pos hc' hcurve hpos5
  -- the curve of the second system through the first point of the loop
  have hP : (A 0).2.2 < (lam.sideParams (⋃ i, range (γ' i)) (A 0).1 (A 0).2.1).ncard := by
    rw [hN', hA0]
    exact Nat.lt_of_lt_of_le (hpos5 0) (Nat.le_add_right _ _)
  obtain ⟨i₁, ε₁, t₁, f₁, a₁, b₁, y₁, hε₁, hcut, h0⟩ := hn'.exists_isCutCurveOf hcs' hP
  have hNf : (fun g k => (lam.sideParams (⋃ i, range (γ' i)) g k).ncard) =
      fun g k => x' g k + x' g (k + 1) := funext fun g => funext fun k => hN' g k
  have hchain := IsItineraryStep.eq_of_chain lam.sideLeTwo (fun k => hcut.step k) (k := 0)
    (L := 5) h0.symm (by rw [hNf, hlam]; exact hAs)
  have hside : ∀ l : ℕ, l ≤ 5 → lam.side (f₁ l) (a₁ l) = Q.side (A l).1 (A l).2.1 := by
    intro l hl
    rw [hchain l hl, hlam, zero_add]
    rfl
  have hrev : ∀ k : ℤ, lam.side (f₁ (-k - 1)) (b₁ (-k - 1)) = lam.side (f₁ (-k)) (a₁ (-k)) := by
    intro k
    have h1 := hcut.cut.side_eq (-k - 1)
    rwa [show -k - 1 + 1 = -k by ring] at h1
  -- its partner in the first system, with a cut structure in the direction of the homotopy
  have hσ : σ (σ.symm i₁) = i₁ := σ.apply_symm_apply i₁
  obtain ⟨M, t₂, f₂, a₂, b₂, y₂, hδ, k₀, hk0, hk5, hkmid⟩ : ∃ (M : ℕ) (t₂ : ℤ → ℝ)
      (f₂ : ℤ → P × (Bool ⊕ Fin 3)) (a₂ b₂ : ℤ → Fin 3) (y₂ : ℤ → ℝ → Fin 3 → ℝ),
      lam.IsCutStructure (fun s => γ' (σ (σ.symm i₁)) (ε (σ.symm i₁) * s)) M t₂ f₂ a₂ b₂ y₂ ∧
      ∃ k₀ : ℤ, lam.side (f₂ k₀) (a₂ k₀) = inl (Q.curve p j) ∧
        lam.side (f₂ (k₀ + (5 : ℕ))) (a₂ (k₀ + (5 : ℕ))) = inl (Q.curve p j) ∧
        ∀ l : ℕ, 0 < l → l < 5 → ¬ (lam.side (f₂ (k₀ + l)) (a₂ (k₀ + l))).isLeft := by
    by_cases hεε : ε (σ.symm i₁) = ε₁
    · refine ⟨m' i₁, t₁, f₁, a₁, b₁, y₁, ?_, 0, ?_, ?_, fun l hl0 hl => ?_⟩
      · rw [hσ, hεε]
        exact hcut.cut
      · have h1 := hside 0 (by omega)
        rw [Nat.cast_zero] at h1
        rw [h1]
        exact hA0s
      · rw [zero_add, hside 5 le_rfl]
        exact hA5s
      · rw [zero_add, hside l hl.le]
        exact hAmid l hl0 hl
    · have hneg : ε (σ.symm i₁) = -ε₁ := by
        rcases hε (σ.symm i₁) with h | h <;> rcases hε₁ with h' | h'
        · exact absurd (h.trans h'.symm) hεε
        · rw [h, h', neg_neg]
        · rw [h, h']
        · exact absurd (h.trans h'.symm) hεε
      have e : (fun s => γ' (σ (σ.symm i₁)) (ε (σ.symm i₁) * s)) =
          fun s => (fun s => γ' i₁ (ε₁ * s)) (-s) := by
        funext s
        change γ' (σ (σ.symm i₁)) (ε (σ.symm i₁) * s) = γ' i₁ (ε₁ * -s)
        rw [hσ, hneg, neg_mul, mul_neg]
      have hr := hcut.cut.reverse
      rw [← e] at hr
      refine ⟨_, _, _, _, _, _, hr, -5, ?_, ?_, fun l hl0 hl => ?_⟩
      · have h1 := hrev (-5)
        rw [show -(-5 : ℤ) = ((5 : ℕ) : ℤ) by norm_num, hside 5 le_rfl] at h1
        exact h1.trans hA5s
      · have h1 := hrev (-5 + (5 : ℕ))
        rw [show -(-5 + ((5 : ℕ) : ℤ)) = ((0 : ℕ) : ℤ) by norm_num, hside 0 (by omega)] at h1
        exact h1.trans hA0s
      · have h1 := hrev (-5 + (l : ℤ))
        have h2 : -(-5 + (l : ℤ)) = ((5 - l : ℕ) : ℤ) := by omega
        rw [h2, hside (5 - l) (by omega)] at h1
        change ¬ (lam.side (f₁ (-(-5 + (l : ℤ)) - 1)) (b₁ (-(-5 + (l : ℤ)) - 1))).isLeft
        rw [h2, h1]
        exact hAmid (5 - l) (by omega) (by omega)
  obtain ⟨hsys, hU⟩ := hn'.toIsCurveSystem.comp_equiv_mul σ hε
  have hper := hsys.periodic (σ.symm i₁)
  have hinj : ∀ s s', γ' (σ (σ.symm i₁)) (ε (σ.symm i₁) * s) =
      γ' (σ (σ.symm i₁)) (ε (σ.symm i₁) * s') → ∃ K : ℤ, s' = s + K :=
    fun s s' h => (hsys.eq_imp (σ.symm i₁) (σ.symm i₁) s s' h).2
  have key := hn.ncard_add_two_le_of_loopHomotopic_of_mixedCone T hT hlam hface hcs hN hcone
    hpos htri (σ.symm i₁) hδ (hH (σ.symm i₁)) (by norm_num : 0 < 5) hk0 hk5 hkmid
  -- the numbers of points on the loop, curve by curve
  have hcount : ∀ i, (range (γ i) ∩ lam.edgeSet (inl (Q.curve p j))).encard ≤
      (range (fun s => γ' (σ i) (ε i * s)) ∩ lam.edgeSet (inl (Q.curve p j))).encard := by
    intro i
    rw [(hcs i).encard_range_inter_edgeSet (hn.periodic i)
        (fun s s' h => (hn.eq_imp i i s s' h).2),
      ← encard_setOf_mem_Ico_eq_of_periodic (hsys.periodic i)
        (fun s s' h => (hsys.eq_imp i i s s' h).2)]
    exact hn.ncard_le_encard_of_loopHomotopic_of_mixedCone T hT hlam hface hcs hN hcone hpos htri
      i (hH i) (Q.curve p j)
  have hcount₀ : (range (γ (σ.symm i₁)) ∩ lam.edgeSet (inl (Q.curve p j))).encard + 2 ≤
      (range (fun s => γ' (σ (σ.symm i₁)) (ε (σ.symm i₁) * s)) ∩
        lam.edgeSet (inl (Q.curve p j))).encard := by
    rw [(hcs (σ.symm i₁)).encard_range_inter_edgeSet (hn.periodic (σ.symm i₁))
        (fun s s' h => (hn.eq_imp (σ.symm i₁) (σ.symm i₁) s s' h).2),
      hδ.encard_range_inter_edgeSet hper hinj]
    exact_mod_cast key
  -- the sum over the curves
  have hdisj : ∀ {δ : Fin n → ℝ → U}, IsCurveSystem δ → Pairwise (Function.onFun Disjoint
      fun i => range (δ i) ∩ lam.edgeSet (inl (Q.curve p j))) := by
    intro δ hδ' i i' hii
    refine Set.disjoint_left.2 ?_
    rintro z ⟨⟨τ, rfl⟩, -⟩ ⟨⟨τ', hτ'⟩, -⟩
    exact hii (hδ'.eq_imp i i' τ τ' hτ'.symm).1
  have hle' := hle (Q.curve p j)
  rw [← hU, Set.iUnion_inter, Set.iUnion_inter, Set.encard_iUnion_of_finite (hdisj hsys),
    Set.encard_iUnion_of_finite (hdisj hn.toIsCurveSystem), finsum_eq_sum_of_fintype,
    finsum_eq_sum_of_fintype] at hle'
  have h1 : ∑ i, (range (γ i) ∩ lam.edgeSet (inl (Q.curve p j))).encard + 2 ≤
      ∑ i, (range (fun s => γ' (σ i) (ε i * s)) ∩ lam.edgeSet (inl (Q.curve p j))).encard := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (σ.symm i₁)),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ (σ.symm i₁)), add_right_comm]
    exact add_le_add hcount₀ (Finset.sum_le_sum fun i _ => hcount i)
  have h2 : ∑ i, (range (γ i) ∩ lam.edgeSet (inl (Q.curve p j))).encard =
      ((∑ i, {k : ℤ | 0 ≤ k ∧ k < m i ∧ lam.side (f i k) (a i k) = inl (Q.curve p j)}.ncard : ℕ) :
        ℕ∞) := by
    rw [Nat.cast_sum]
    exact Finset.sum_congr rfl fun i _ => (hcs i).encard_range_inter_edgeSet (hn.periodic i)
      (fun s s' h => (hn.eq_imp i i s s' h).2) _
  rw [h2] at h1 hle'
  have h3 := h1.trans hle'
  have h4 : ∑ i, {k : ℤ | 0 ≤ k ∧ k < m i ∧ lam.side (f i k) (a i k) = inl (Q.curve p j)}.ncard +
      2 ≤ ∑ i, {k : ℤ | 0 ≤ k ∧ k < m i ∧ lam.side (f i k) (a i k) = inl (Q.curve p j)}.ncard := by
    exact_mod_cast h3
  omega

end IdealTriangulation

end Surface
