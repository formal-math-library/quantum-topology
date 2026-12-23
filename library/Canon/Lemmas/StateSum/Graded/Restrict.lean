/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.StateSum.Graded.Glue

/-!
# Restricting a positional state sum to a family of labels and states

If the weights of the labels by position vanish off the range of an injective map `ι` of labels,
and the states that contribute lie in the range of an injective map `e` of states, the positional
state sum is that of the weights pulled back along `ι` and `e`
(`StateSum.positionalSum_eq_comp`).
-/

open PreAbstractSimplicialComplex

namespace StateSum

variable {k : Type*} [Field k] {J J' I₀ I₀' : Type*} {V : Type*} [LT V] [DecidableEq V]
  {K : PreAbstractSimplicialComplex V} [K.IsOrdered] {P : Set (Fin 4 → V)}

/-- A positional sum whose labels lie in the range of `ι` and whose states lie in the range of
`e` is the sum of the weights pulled back along them. -/
theorem positionalSum_eq_comp [Finite J'] [Finite I₀'] (hfin : K.faces.Finite) {gp gn : TetWeights k J I₀}
    {gp' gn' : TetWeights k J' I₀'} {Q : Set V} {de : V → V → J → k}
    {wt : V → V → V → I₀ → k} {ι : J' → J} (hι : Function.Injective ι) {e : I₀' → I₀}
    (he : Function.Injective e)
    (hgp : ∀ a b c d f g i₀ i₁ i₂ i₃,
      gp (ι a) (ι b) (ι c) (ι d) (ι f) (ι g) (e i₀) (e i₁) (e i₂) (e i₃) =
        gp' a b c d f g i₀ i₁ i₂ i₃)
    (hgn : ∀ a b c d f g i₀ i₁ i₂ i₃,
      gn (ι a) (ι b) (ι c) (ι d) (ι f) (ι g) (e i₀) (e i₁) (e i₂) (e i₃) =
        gn' a b c d f g i₀ i₁ i₂ i₃)
    (hde : ∀ (x : K.OrdEdge) (j : J), de x.1.1 x.1.2 j ≠ 0 → j ∈ Set.range ι)
    (hg : ∀ a b c d f g i₀ i₁ i₂ i₃,
      (gp (ι a) (ι b) (ι c) (ι d) (ι f) (ι g) i₀ i₁ i₂ i₃ ≠ 0 ∨
          gn (ι a) (ι b) (ι c) (ι d) (ι f) (ι g) i₀ i₁ i₂ i₃ ≠ 0) →
        i₀ ∈ Set.range e ∧ i₁ ∈ Set.range e ∧ i₂ ∈ Set.range e ∧ i₃ ∈ Set.range e)
    (hwt : ∀ t : K.OrdTriangle, (∀ i, wt t.1.1 t.1.2.1 t.1.2.2 i ≠ 0 → i ∈ Set.range e) ∨
      ∃ σ : K.OrdTetrahedron, (∀ i, σ.toFun i ∉ Q) ∧
        (t = σ.face0 ∨ t = σ.face1 ∨ t = σ.face2 ∨ t = σ.face3)) :
    positionalSum gp gn Q de wt K P =
      positionalSum gp' gn' Q (fun x y j => de x y (ι j)) (fun x y z i => wt x y z (e i)) K P := by
  classical
  have := finite_ordEdge hfin
  have := finite_ordTriangle hfin
  have hg' : ∀ a b c d f g, a ∈ Set.range ι → b ∈ Set.range ι → c ∈ Set.range ι →
      d ∈ Set.range ι → f ∈ Set.range ι → g ∈ Set.range ι → ∀ i₀ i₁ i₂ i₃,
      (gp a b c d f g i₀ i₁ i₂ i₃ ≠ 0 ∨ gn a b c d f g i₀ i₁ i₂ i₃ ≠ 0) →
        i₀ ∈ Set.range e ∧ i₁ ∈ Set.range e ∧ i₂ ∈ Set.range e ∧ i₃ ∈ Set.range e := by
    rintro _ _ _ _ _ _ ⟨a, rfl⟩ ⟨b, rfl⟩ ⟨c, rfl⟩ ⟨d, rfl⟩ ⟨f, rfl⟩ ⟨g, rfl⟩
    exact hg a b c d f g
  let res : (K.OrdEdge → J') × (K.OrdTriangle → I₀') →
      (K.OrdEdge → J) × (K.OrdTriangle → I₀) := fun p => (ι ∘ p.1, e ∘ p.2)
  have hres : Function.Injective res := fun p q h =>
    Prod.ext (hι.comp_left (congrArg Prod.fst h)) (he.comp_left (congrArg Prod.snd h))
  have hterm : ∀ p, positionalTerm gp gn Q de wt K P (res p) =
      positionalTerm gp' gn' Q (fun x y j => de x y (ι j)) (fun x y z i => wt x y z (e i)) K P
        p := fun p => by
    have hσ : ∀ σ : K.OrdTetrahedron,
        tetScalar gp gn P (ι ∘ p.1) (e ∘ p.2) σ = tetScalar gp' gn' P p.1 p.2 σ := fun σ => by
      unfold tetScalar
      by_cases h : σ.toFun ∈ P <;> simp [h, hgp, hgn]
    simp only [positionalTerm, res, hσ, Function.comp_apply]
  rw [positionalSum_eq_finsum
      (finite_support_positionalTerm hfin (Set.finite_range ι) (Set.finite_range e) hde hg' hwt),
    positionalSum_eq_finsum (Set.toFinite _), ← finsum_congr hterm, ← finsum_mem_range hres,
    finsum_mem_def, Set.indicator_eq_self.2 fun p hp => ?_]
  obtain ⟨hσ, ht, hx⟩ := apply_ne_zero_of_positionalTerm hfin (Function.mem_support.1 hp)
  have hl : ∀ x : K.OrdEdge, p.1 x ∈ Set.range ι := fun x => hde x _ (hx x)
  have hs : ∀ t : K.OrdTriangle, p.2 t ∈ Set.range e := fun t => by
    rcases hwt t with h | ⟨σ, hQ, h⟩
    · exact h _ (ht t)
    · have hb := hg' _ _ _ _ _ _ (hl σ.face3.edge2) (hl σ.face3.edge1) (hl σ.face3.edge0)
        (hl σ.face0.edge0) (hl σ.face0.edge1) (hl σ.face1.edge1) (p.2 σ.face0) (p.2 σ.face1)
        (p.2 σ.face2) (p.2 σ.face3) (by
          have := hσ σ hQ
          unfold tetScalar at this
          split_ifs at this
          exacts [Or.inl this, Or.inr this])
      rcases h with rfl | rfl | rfl | rfl
      exacts [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2]
  choose l hl using hl
  choose s hs using hs
  exact ⟨(l, s), Prod.ext (funext hl) (funext hs)⟩

end StateSum
