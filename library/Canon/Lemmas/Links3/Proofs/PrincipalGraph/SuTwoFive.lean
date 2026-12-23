import Canon.Lemmas.TopologicalTheories.Subfactor.DepthTwo.SuTwoFive
import Canon.Published3.PrincipalGraph.SuTwoFive

/-!
# The principal graph of `su(2)` at level five

The proofs describe the principal graph of a standard λ-lattice from depth two on, with the modulus
and the weights.  For the lattices with `A 0 1 = ℂ` this means that the principal graph is the
official one: the modulus and the weights follow from the graph.

## Main result

* `Published3.Links.SuTwoFive.hasSuTwoFiveGraph_iff`
-/

open FarTopology.Subfactor LambdaLattice SmallIndexSubfactors

namespace Published3.Links.SuTwoFive

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄] {L : LambdaLattice 𝔄}

/-- The numbers of the official vertices in the labels of the proofs. -/
def number : Fin 3 ⊕ Fin 3 → Fin 6 :=
  Sum.elim ![0, 2, 3] ![1, 4, 5]

/-- The edges of the official graph in the labels of the proofs. -/
theorem adj_number (a b : Fin 3 ⊕ Fin 3) : suTwoFiveGraph.adj (number a) (number b) =
    if suTwoFiveGraded.topShape.adj a b then 1 else 0 := by
  revert a b
  decide

/-- The edges of the official graph as a table. -/
theorem adj_eq (i j : Fin 6) : suTwoFiveGraph.adj i j =
    ![![0, 1, 0, 0, 0, 0], ![1, 0, 1, 1, 0, 0], ![0, 1, 0, 0, 1, 1], ![0, 1, 0, 0, 0, 1],
      ![0, 0, 1, 0, 0, 0], ![0, 0, 1, 1, 0, 0]] i j := by
  revert i j
  decide

/-- The eigenvalue `d` of the graph and its weights, `a` and `b` at depth two and `y` and `t` at
depth three, are determined by the equations of an eigenvector with weights at least `1`. -/
theorem values {d a b y t : ℝ} (hd : 0 < d) (ha : 1 ≤ a) (hb : 1 ≤ b) (e1 : 1 + a + b = d * d)
    (e2 : d + y + t = d * a) (e3 : d + t = d * b) (e4 : a = d * y) (e5 : a + b = d * t) :
    d = suTwoFiveD ∧ a = d ∧ b = d - d⁻¹ ∧ y = 1 := by
  have h3 : 3 ≤ d ^ 2 := by nlinarith
  have h1 : 1 < d := by nlinarith
  have hb' : d ^ 2 * b = 2 * d ^ 2 - 1 := by linear_combination -d * e3 - e5 + e1
  have ha' : (d ^ 2 - 1) * a = 2 * d ^ 2 - 1 := by
    linear_combination -d * e2 - e4 + e1 - e5
  have hc : (d ^ 3 - 2 * d ^ 2 - d + 1) * (d ^ 3 + 2 * d ^ 2 - d - 1) = 0 := by
    linear_combination d ^ 2 * ha' + (d ^ 2 - 1) * hb' - d ^ 2 * (d ^ 2 - 1) * e1
  have hc' : d ^ 3 - 2 * d ^ 2 - d + 1 = 0 :=
    (mul_eq_zero.1 hc).resolve_right (by nlinarith)
  have had : a = d := by
    refine mul_left_cancel₀ (show d ^ 2 - 1 ≠ 0 by nlinarith) ?_
    linear_combination ha' - hc'
  have hy : y = 1 := by
    refine mul_left_cancel₀ hd.ne' ?_
    linear_combination had - e4
  refine ⟨eq_suTwoFiveD (by nlinarith) hc', had, ?_, hy⟩
  field_simp
  linear_combination d * e1 - d * had + hc'

/-- **The graph.**  A standard λ-lattice with `A 0 1 = ℂ` has the graph of the proofs if and only if
its principal graph is the official one. -/
theorem hasSuTwoFiveGraph_iff (hst : L.IsStandard) (h01 : L.alg 0 1 = ⊥) :
    HasSuTwoFiveGraph L ↔ L.principalGraph.Isomorphic suTwoFiveGraph := by
  have h := L.isGraded_wgraph hst
  constructor
  · intro hg
    obtain ⟨hb, hb'⟩ := suTwoFiveD_bounds
    obtain ⟨f, hfd, hfa, -⟩ := exists_labelling_of_hasSuTwoFiveGraph hst h01
      (by rw [hg.1]; nlinarith) (by rw [hg.1]; nlinarith) hg
    refine ⟨f.symm.trans (Equiv.ofBijective number (by decide)), ?_, fun v w => ?_⟩
    · have h0 : f (.inl 0) = L.principalGraph.base := h.eq_base _ (hfd (.inl 0))
      rw [← h0, Equiv.trans_apply, Equiv.symm_apply_apply]
      rfl
    · obtain ⟨a, rfl⟩ := f.surjective v
      obtain ⟨b, rfl⟩ := f.surjective w
      rw [Equiv.trans_apply, Equiv.trans_apply, f.symm_apply_apply, f.symm_apply_apply]
      exact (adj_number a b).trans (hfa a b).symm
  · rintro ⟨e, he, hadj⟩
    set G := L.wgraph with hG
    let c (i : Fin 6) : L.PrincipalVertex := e.symm i
    have hc (i j : Fin 6) : G.adj (c i) (c j) = suTwoFiveGraph.adj i j := by
      refine (hadj (c i) (c j)).symm.trans ?_
      rw [e.apply_symm_apply, e.apply_symm_apply]
    have hs (v : L.PrincipalVertex) : ∃ i, c i = v := ⟨e v, e.symm_apply_apply v⟩
    have hne (i j : Fin 6) (hij : i ≠ j) : c i ≠ c j := e.symm.injective.ne hij
    have hstep (i j : Fin 6) (hij : suTwoFiveGraph.adj i j ≠ 0) :
        (c j).1 = (c i).1 + 1 ∨ (c i).1 = (c j).1 + 1 := by
      by_contra hcon
      push Not at hcon
      exact hij ((hc i j).symm.trans (adj_eq_zero_of_depth L hcon.1 hcon.2))
    have hbase : L.principalGraph.base = c 0 := (e.symm_apply_apply _).symm.trans (congrArg _ he)
    have h0 (i : Fin 6) : (c i).1 = 0 ↔ i = 0 := by
      refine ⟨fun hi => ?_, ?_⟩
      · by_contra hcon
        exact hne i 0 hcon ((h.eq_base _ hi).trans hbase)
      · rintro rfl
        rw [← hbase]
        rfl
    have h1 : (c 1).1 = 1 := by
      have := hstep 0 1 (by decide)
      have := (h0 0).2 rfl
      omega
    have h2 : (c 2).1 = 2 := by
      have := hstep 1 2 (by decide)
      have := (h0 2).not.2 (by decide)
      omega
    have h3 : (c 3).1 = 2 := by
      have := hstep 1 3 (by decide)
      have := (h0 3).not.2 (by decide)
      omega
    have hfar (i : Fin 6) (hi : i ≠ 0) (hi' : suTwoFiveGraph.adj 0 i = 0) : (c i).1 ≠ 1 := by
      intro h1
      obtain ⟨u, hu, hu'⟩ := h.exists_parent (c i) (by change (c i).1 ≠ 0; omega)
      obtain ⟨j, rfl⟩ := hs u
      have hj : (c j).1 = 0 := by
        have : (c j).1 + 1 = (c i).1 := hu
        omega
      rw [(h0 j).1 hj] at hu'
      exact hu' ((hc 0 i).trans hi')
    have h4 : (c 4).1 = 3 := by
      have := hstep 2 4 (by decide)
      have := hfar 4 (by decide) (by decide)
      omega
    have h5 : (c 5).1 = 3 := by
      have := hstep 2 5 (by decide)
      have := hfar 5 (by decide) (by decide)
      omega
    have heig (i : Fin 6) :
        ∑ j, (suTwoFiveGraph.adj i j : ℝ) * G.wt (c j) = L.modulus * G.wt (c i) := by
      have := h.eigen (c i) (Finset.univ.map e.symm.toEmbedding) fun w _ => by simp
      rw [Finset.sum_map] at this
      refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) this
      rw [← hc]
      rfl
    have w0 : G.wt (c 0) = 1 := by rw [← hbase]; exact h.wt_base
    have e0 := heig 0
    have e1 := heig 1
    have e2 := heig 2
    have e3 := heig 3
    have e4 := heig 4
    have e5 := heig 5
    simp only [Fin.sum_univ_six, adj_eq, w0] at e0 e1 e2 e3 e4 e5
    simp at e0 e1 e2 e3 e4 e5
    rw [e0] at e1 e2 e3
    obtain ⟨hd, ha, hb, hy⟩ := values L.modulus_pos (h.one_le_wt (c 2)) (h.one_le_wt (c 3))
      e1 e2 e3 e4 e5
    have hdep (i : Fin 6) : (c i).1 = ![0, 1, 2, 2, 3, 3] i := by
      fin_cases i
      exacts [(h0 0).2 rfl, h1, h2, h3, h4, h5]
    refine ⟨hd, c 3, c 2, c 5, c 4, hne 3 2 (by decide), hne 5 4 (by decide), ?_, ?_, ?_,
      hc 3 5, hc 3 4, hc 2 5, hc 2 4, ha, hb, hy⟩ <;>
    · intro w
      obtain ⟨i, rfl⟩ := hs w
      simp only [hdep, c, e.symm.injective.eq_iff]
      revert i
      decide

end Published3.Links.SuTwoFive
