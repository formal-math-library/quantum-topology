/-
The localisation graphs with one edge of the stable maps to the projective line.
-/
import Canon.Lemmas.StatementNotions.GromovWitten.ConifoldGraph

/-!
# Covers of the projective line that contract curves to the fixed points

A localisation graph of the line with one edge stands for the cover `z ↦ z ^ d` with a curve of
some genus attached at each of the two fixed points.  In degree one there are no other graphs.

## Main definitions

* `StatementNotions.GromovWitten.coverGraph`: the graph of such a cover, in its four numberings.

## Main results

* `StatementNotions.GromovWitten.exists_coverGraph_eq`: these are the graphs with one edge.
* `StatementNotions.GromovWitten.finsum_coverGraph`: a sum over graphs that sees only those with one
  edge.
* `StatementNotions.GromovWitten.exists_chain`: the other graphs of genus zero and degree two.
-/

noncomputable section

open Finset GromovWitten

namespace StatementNotions.GromovWitten

/-- The graph of the covers of degree `d` with contracted curves of genus `h 0` and `h 1` at the two
fixed points.  The vertex `v` is the one over the first point, and the edge ends there with `b`. -/
abbrev coverGraph (d : ℕ) (hd : 0 < d) (h : Fin 2 → ℕ) (v : Fin 2) (b : Bool) :
    resolvedConifold.LocalizationGraph where
  numVertices := 2
  numEdges := 1
  place i := (i - v : Fin 2)
  genus i := h (i - v)
  endVertex _ c := if c = b then v else v + 1
  endAxis _ _ := 1
  degree _ := d
  degree_pos _ := hd
  adjacent _ := by
    have key : ∀ (v : Fin 2) (b : Bool), resolvedConifold.Adjacent
        (((if false = b then v else v + 1) - v : Fin 2), 1)
        (((if true = b then v else v + 1) - v : Fin 2), 1) := by
      unfold ToricTriangulation.Adjacent
      decide
    exact key v b
  connected i j := by
    have hv : Relation.EqvGen (fun x y => ∃ _ : Fin 1, (if false = b then v else v + 1) = x ∧
        (if true = b then v else v + 1) = y) v (v + 1) := by
      cases b
      · exact .rel _ _ ⟨0, rfl, rfl⟩
      · exact .symm _ _ (.rel _ _ ⟨0, rfl, rfl⟩)
    have hc : ∀ v c : Fin 2, c = v ∨ c = v + 1 := by decide
    rcases hc v i with hi | hi <;> rcases hc v j with hj | hj <;> rw [hi, hj]
    exacts [.refl _, hv, hv.symm, .refl _]
  exists_edge c := (show ∀ (v : Fin 2) (b : Bool) (c : Fin 2), ∃ (_ : Fin 1) (a : Bool),
    (if a = b then v else v + 1) = c by decide) v b c
  numEdges_pos := Nat.one_pos

variable {d : ℕ} (hd : 0 < d) (h : Fin 2 → ℕ) (v : Fin 2) (b : Bool)

theorem totalGenus_coverGraph : (coverGraph d hd h v b).totalGenus = h 0 + h 1 := by
  show (∑ i : Fin 2, h (i - v)) + 1 + 1 - 2 = _
  rw [Fin.sum_univ_two]
  fin_cases v
  · show h 0 + h 1 + 1 + 1 - 2 = _
    omega
  · show h 1 + h 0 + 1 + 1 - 2 = _
    omega

theorem curveClass_coverGraph : (coverGraph d hd h v b).curveClass = conifoldClass d := by
  show ∑ e : Fin 1, d • ToricTriangulation.curveClass ((coverGraph d hd h v b).side e) = _
  rw [Fin.sum_univ_one, GopakumarVafa.curveClass_conifold]
  rfl

/-- One end of the edge lies at each vertex. -/
theorem flags_coverGraph (i : Fin 2) :
    (coverGraph d hd h v b).flags i = [(0, if i = v then b else !b)] :=
  (show ∀ (v : Fin 2) (b : Bool) (i : Fin 2),
    ((List.finRange 1).flatMap fun e => [(e, false), (e, true)]).filter
      (fun h : Fin 1 × Bool => (if h.2 = b then v else v + 1) = i) =
        [(0, if i = v then b else !b)] by decide) v b i

variable {h v b} in
/-- The numberings of a graph with one edge are different graphs. -/
theorem coverGraph_injective {h' : Fin 2 → ℕ} {v' : Fin 2} {b' : Bool}
    (H : coverGraph d hd h v b = coverGraph d hd h' v' b') : h = h' ∧ v = v' ∧ b = b' := by
  obtain ⟨-, -, hpl, hge, hev, -⟩ := ToricTriangulation.LocalizationGraph.mk.inj H
  have hpl' (i : Fin 2) : i - v = i - v' := congrFun (eq_of_heq hpl) i
  have hge' (i : Fin 2) : h (i - v) = h' (i - v') := congrFun (eq_of_heq hge) i
  have hev' (c : Bool) : (if c = b then v else v + 1) = if c = b' then v' else v' + 1 :=
    congrFun (congrFun (eq_of_heq hev) 0) c
  obtain rfl : v = v' := by simpa using hpl' 0
  refine ⟨funext fun i => by simpa using hge' (i + v), rfl, ?_⟩
  by_contra hne
  have := hev' b
  rw [if_pos rfl, if_neg hne] at this
  exact (show ∀ v : Fin 2, v ≠ v + 1 by decide) v this

/-- **The graphs with one edge** are the graphs of covers. -/
theorem exists_coverGraph_eq (Γ : resolvedConifold.LocalizationGraph) (hE : Γ.numEdges = 1) :
    ∃ d hd h v b, coverGraph d hd h v b = Γ := by
  obtain ⟨V, E, pl, ge, ev, ea, de, hd, hadj, hcon, hex, hpos⟩ := Γ
  obtain rfl : E = 1 := hE
  have hp : ∀ p q : Fin 2 × Fin 3, resolvedConifold.Adjacent p q →
      p.2 = 1 ∧ q.2 = 1 ∧ q.1 = p.1 + 1 := by
    unfold ToricTriangulation.Adjacent
    decide
  obtain ⟨ha0, ha1, hpl⟩ := hp _ _ (hadj 0)
  simp only at ha0 ha1 hpl
  have hne : ev 0 false ≠ ev 0 true := fun h => by
    rw [h] at hpl
    exact (show ∀ c : Fin 2, c ≠ c + 1 by decide) _ hpl
  have h1 : Function.Surjective fun b => ev 0 b := fun v => by
    obtain ⟨e, b, hb⟩ := hex v
    exact ⟨b, by rw [← hb, Subsingleton.elim (0 : Fin 1) e]⟩
  have h2 : Function.Injective fun b => ev 0 b := by
    rintro (_ | _) (_ | _) h
    exacts [rfl, (hne h).elim, (hne h.symm).elim, rfl]
  obtain rfl : V = 2 := by simpa using (Fintype.card_of_bijective ⟨h2, h1⟩).symm
  obtain ⟨b, hb⟩ : ∃ b, pl (ev 0 b) = (0 : Fin 2) := by
    by_cases h : pl (ev 0 false) = (0 : Fin 2)
    · exact ⟨false, h⟩
    · exact ⟨true, hpl.trans ((show ∀ c : Fin 2, c ≠ 0 → c + 1 = 0 by decide) _ h)⟩
  have hb' : pl (ev 0 (!b)) = (1 : Fin 2) := by
    cases b
    · exact hpl.trans (congrArg (fun c : Fin 2 => c + 1) hb)
    · exact (show ∀ c : Fin 2, c + 1 = 0 → c = 1 by decide) _ (hpl.symm.trans hb)
  have hv : ev 0 (!b) = ev 0 b + 1 := by
    refine (show ∀ c d : Fin 2, c ≠ d → c = d + 1 by decide) _ _ fun h => ?_
    cases b
    exacts [hne h.symm, hne h]
  refine ⟨de 0, hd 0, fun i => ge (i + ev 0 b), ev 0 b, b, ?_⟩
  have hi (i : Fin 2) : i = ev 0 b ∨ i = ev 0 (!b) := by
    rw [hv]
    exact (show ∀ v c : Fin 2, c = v ∨ c = v + 1 by decide) _ i
  unfold coverGraph
  congr 1
  · refine funext fun i => ?_
    rcases hi i with rfl | rfl
    · rw [hb, sub_self]
    · rw [hb', hv, add_sub_cancel_left]
  · exact funext fun i => congrArg ge (sub_add_cancel i _)
  · refine funext fun e => funext fun c => ?_
    rw [Subsingleton.elim e 0]
    cases b <;> cases c <;> simp [← hv]
  · refine funext fun e => funext fun c => ?_
    rw [Subsingleton.elim e 0]
    cases c
    exacts [ha0.symm, ha1.symm]
  · exact funext fun e => congrArg de (Subsingleton.elim 0 e)

/-- A graph in the class of the line has one edge. -/
theorem numEdges_eq_one {Γ : resolvedConifold.LocalizationGraph}
    (hΓ : Γ.curveClass = conifoldClass 1) : Γ.numEdges = 1 := by
  have h1 : Γ.numEdges ≤ ∑ e, Γ.degree e := by
    simpa using card_nsmul_le_sum univ Γ.degree 1 fun e _ => Γ.degree_pos e
  have h2 := Γ.numEdges_pos
  rw [sum_degree_eq hΓ] at h1
  omega

/-- **A sum over the graphs of genus `g` and degree `d` that sees only those with one edge**: the
curves at the two fixed points have genera with the sum `g`, and each graph has four numberings. -/
theorem finsum_coverGraph {M : Type*} [AddCommMonoid M] (g : ℕ)
    (F : resolvedConifold.LocalizationGraph → M)
    (hF : ∀ Γ, Γ.totalGenus = g → Γ.curveClass = conifoldClass d → Γ.numEdges ≠ 1 → F Γ = 0) :
    ∑ᶠ Γ : {Γ : resolvedConifold.LocalizationGraph //
        Γ.totalGenus = g ∧ Γ.curveClass = conifoldClass d}, F Γ =
      ∑ p ∈ antidiagonal g, ∑ x : Fin 2 × Bool, F (coverGraph d hd ![p.1, p.2] x.1 x.2) := by
  let f : antidiagonal g × Fin 2 × Bool → {Γ : resolvedConifold.LocalizationGraph //
      Γ.totalGenus = g ∧ Γ.curveClass = conifoldClass d} := fun x =>
    ⟨coverGraph d hd ![x.1.1.1, x.1.1.2] x.2.1 x.2.2,
      (totalGenus_coverGraph ..).trans (mem_antidiagonal.1 x.1.2), curveClass_coverGraph ..⟩
  have hf : Function.Injective f := fun x y H => by
    obtain ⟨h1, h2, h3⟩ := coverGraph_injective hd (congrArg Subtype.val H)
    exact Prod.ext (Subtype.ext (Prod.ext (congrFun h1 0) (congrFun h1 1))) (Prod.ext h2 h3)
  have hs : Function.support (fun Γ : {Γ : resolvedConifold.LocalizationGraph //
      Γ.totalGenus = g ∧ Γ.curveClass = conifoldClass d} => F Γ) ⊆ Set.range f := by
    rintro ⟨Γ, hg, hc⟩ hΓ
    obtain ⟨d', hd', h, v, b, rfl⟩ := exists_coverGraph_eq Γ (not_not.1 fun h => hΓ (hF Γ hg hc h))
    obtain rfl : d' = d := GopakumarVafa.conifoldClass_injective
      ((curveClass_coverGraph hd' h v b).symm.trans hc)
    rw [totalGenus_coverGraph] at hg
    refine ⟨⟨⟨(h 0, h 1), mem_antidiagonal.2 hg⟩, v, b⟩, Subtype.ext ?_⟩
    have : ![h 0, h 1] = h := by ext i; fin_cases i <;> rfl
    simp only [f, this]
  rw [← finsum_mem_univ, ← finsum_mem_inter_support, Set.univ_inter,
    ← Set.inter_eq_right.2 hs, finsum_mem_inter_support, finsum_mem_range hf,
    finsum_eq_sum_of_fintype, Fintype.sum_prod_type, ← Finset.sum_coe_sort (antidiagonal g)]

/-- **The chains of two lines**: in genus zero and degree two a graph with more than one edge has
two edges of degree one, and one vertex lies on both. -/
theorem exists_chain {Γ : resolvedConifold.LocalizationGraph} (hg : Γ.totalGenus = 0)
    (hd : Γ.curveClass = conifoldClass 2) (hE : Γ.numEdges ≠ 1) :
    (∀ e, Γ.degree e = 1) ∧ (∀ v, Γ.genus v = 0) ∧
      ∃ v, (Γ.flags v).length = 2 ∧ ∀ w ≠ v, (Γ.flags w).length = 1 := by
  have h1 := sum_degree_eq hd
  have h2 := numVertices_le_numEdges_add_one Γ
  have h3 : Γ.numEdges ≤ ∑ e, Γ.degree e := by
    simpa using card_nsmul_le_sum univ Γ.degree 1 fun e _ => Γ.degree_pos e
  have h4 := Γ.numEdges_pos
  have hg' : (∑ v, Γ.genus v) + Γ.numEdges + 1 - Γ.numVertices = 0 := hg
  have h5 : ∑ v, (Γ.flags v).length = 2 * Γ.numEdges := by
    simpa [mul_comm] using sum_flags Γ fun _ => (1 : ℕ)
  have h6 : ∀ v ∈ univ, 1 ≤ (Γ.flags v).length := fun v _ => by
    obtain ⟨e, b, h⟩ := Γ.exists_edge v
    refine List.length_pos_of_mem (a := (e, b)) ?_
    cases b <;> simp [ToricTriangulation.LocalizationGraph.flags, h]
  refine ⟨fun e => ((sum_eq_sum_iff_of_le (f := fun _ => 1) fun e _ => Γ.degree_pos e).1 ?_ e
    (mem_univ e)).symm, fun v => sum_eq_zero_iff.1 (by omega) v (mem_univ v), ?_⟩
  · rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
    omega
  obtain ⟨v, hv⟩ : ∃ v, (Γ.flags v).length ≠ 1 := by
    by_contra! h
    simp only [h, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h5
    omega
  have h7 := add_sum_erase univ (fun v => (Γ.flags v).length) (mem_univ v)
  have h8 := card_nsmul_le_sum (univ.erase v) (fun v => (Γ.flags v).length) 1
    fun w _ => h6 w (mem_univ w)
  have h9 := h6 v (mem_univ v)
  rw [card_erase_of_mem (mem_univ v), card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h8
  refine ⟨v, by omega, fun w hw => ((sum_eq_sum_iff_of_le fun w _ => h6 w (mem_univ w)).1 ?_ w
    (mem_erase.2 ⟨hw, mem_univ w⟩)).symm⟩
  rw [sum_const, card_erase_of_mem (mem_univ v), card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
  omega

end StatementNotions.GromovWitten
