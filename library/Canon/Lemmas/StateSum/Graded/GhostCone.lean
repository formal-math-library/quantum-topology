/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.SimplicialComplex.OrientedFaces
import Canon.Lemmas.StateSum.Graded.Glue

/-!
# Positional sums and ghost simplices

A complex with ordered simplices sits in a larger one, for instance in its completion by cones
with ghost apices.  If every further tetrahedron has a ghost vertex, every further edge allows
one label of weight one and every further triangle one state of weight one, then the two
positional sums are equal (`StateSum.positionalSum_eq_of_isOrdEmbedding`); so a complex and its
image under an embedding that meets every simplex have the same sum
(`StateSum.positionalSum_eq_of_forall_exists_image`).
-/

open PreAbstractSimplicialComplex

namespace StateSum

/-- A sum over a type is the sum along an injection that meets every non-zero term. -/
theorem finsum_comp_eq_of_support_subset {α β A : Type*} [AddCommMonoid A] (F : β → A)
    {i : α → β} (hi : Function.Injective i) (h : ∀ b, F b ≠ 0 → b ∈ Set.range i) :
    ∑ᶠ b, F b = ∑ᶠ a, F (i a) := by
  rw [← finsum_mem_range hi, finsum_mem_def, Set.indicator_eq_self.2 fun b hb => h b hb]

/-- A product over a type is the product along an injection outside which every factor is one. -/
theorem finprod_comp_eq_of_forall_eq_one {α β A : Type*} [CommMonoid A] (F : β → A)
    {i : α → β} (hi : Function.Injective i) (h : ∀ b ∉ Set.range i, F b = 1) :
    ∏ᶠ b, F b = ∏ᶠ a, F (i a) := by
  rw [← finprod_mem_range hi, finprod_mem_def,
    Set.mulIndicator_eq_self.2 fun b hb => by_contra fun hb' => hb (h b hb')]

variable {k : Type*} [Field k] {J I₀ : Type*} {V W : Type*} [LT V] [LT W] [DecidableEq V]
  [DecidableEq W] {K : PreAbstractSimplicialComplex V} {M : PreAbstractSimplicialComplex W}
  [K.IsOrdered] [M.IsOrdered] {f : V → W}

/-- **Ghost simplices do not count.**  If every simplex of `M` outside the image of `K` is a ghost
tetrahedron, an edge with the only label `j₀` or a triangle with the only state `i₀`, then the
positional sum over `M` is that over `K`. -/
theorem positionalSum_eq_of_isOrdEmbedding (hf : IsOrdEmbedding f K M) (hfin : M.faces.Finite)
    {gp gn : TetWeights k J I₀} {Q : Set V} {Q' : Set W} {P : Set (Fin 4 → V)}
    {P' : Set (Fin 4 → W)} {de : V → V → J → k} {de' : W → W → J → k}
    {wt : V → V → V → I₀ → k} {wt' : W → W → W → I₀ → k}
    (hQ : ∀ x, f x ∈ Q' ↔ x ∈ Q)
    (hP : ∀ σ : K.OrdTetrahedron, f ∘ σ.toFun ∈ P' ↔ σ.toFun ∈ P)
    (hde : ∀ e : K.OrdEdge, de' (f e.1.1) (f e.1.2) = de e.1.1 e.1.2)
    (hwt : ∀ t : K.OrdTriangle,
      wt' (f t.1.1) (f t.1.2.1) (f t.1.2.2) = wt t.1.1 t.1.2.1 t.1.2.2)
    (hσ : ∀ σ : M.OrdTetrahedron, σ ∉ Set.range (OrdTetrahedron.push hf) →
      ∃ i, σ.toFun i ∈ Q')
    (j₀ : J) (he : ∀ e : M.OrdEdge, e ∉ Set.range (OrdEdge.push hf) →
      de' e.1.1 e.1.2 j₀ = 1 ∧ ∀ j, j ≠ j₀ → de' e.1.1 e.1.2 j = 0)
    (i₀ : I₀) (ht : ∀ t : M.OrdTriangle, t ∉ Set.range (OrdTriangle.push hf) →
      wt' t.1.1 t.1.2.1 t.1.2.2 i₀ = 1 ∧ ∀ i, i ≠ i₀ → wt' t.1.1 t.1.2.1 t.1.2.2 i = 0) :
    positionalSum gp gn Q' de' wt' M P' = positionalSum gp gn Q de wt K P := by
  classical
  have := finite_ordEdge hfin
  have := finite_ordTriangle hfin
  have hne : ∀ {ι : Type _} [Finite ι] {F : ι → k}, ∏ᶠ a, F a ≠ 0 → ∀ a, F a ≠ 0 := by
    intro ι _ F hF a
    let := Fintype.ofFinite ι
    rw [finprod_eq_prod_of_fintype, Finset.prod_ne_zero_iff] at hF
    exact hF a (Finset.mem_univ a)
  have hiE : Function.Injective (OrdEdge.push hf) := OrdEdge.push_injective hf
  have hiT : Function.Injective (OrdTriangle.push hf) := OrdTriangle.push_injective hf
  let extE : (K.OrdEdge → J) → M.OrdEdge → J := fun ℓ =>
    Function.extend (OrdEdge.push hf) ℓ fun _ => j₀
  let extT : (K.OrdTriangle → I₀) → M.OrdTriangle → I₀ := fun s =>
    Function.extend (OrdTriangle.push hf) s fun _ => i₀
  have hextE : ∀ ℓ, extE ℓ ∘ OrdEdge.push hf = ℓ := fun ℓ =>
    funext (hiE.extend_apply ℓ fun _ => j₀)
  have hextT : ∀ s, extT s ∘ OrdTriangle.push hf = s := fun s =>
    funext (hiT.extend_apply s fun _ => i₀)
  rw [positionalSum, positionalSum, finsum_comp_eq_of_support_subset _ (i := extE)
    (fun a b h => by rw [← hextE a, ← hextE b, h]) fun ℓ hℓ => ?_]
  · refine finsum_congr fun ℓ => congrArg₂ (· * ·) ?_ ?_
    · rw [finsum_comp_eq_of_support_subset _ (i := extT)
        (fun a b h => by rw [← hextT a, ← hextT b, h]) fun s hs => ?_]
      · refine finsum_congr fun s => congrArg₂ (· * ·) ?_ ?_
        · rw [finprod_comp_eq_of_forall_eq_one _ (OrdTetrahedron.push_injective hf)
            fun σ hσ' => if_pos (hσ σ hσ')]
          refine finprod_congr fun σ => ?_
          simp only [OrdTetrahedron.toFun_push, Function.comp_apply, hQ,
            tetScalar_push hf (hP σ), hextE, hextT]
        · rw [finprod_comp_eq_of_forall_eq_one _ hiT fun t ht' => ?_]
          · refine finprod_congr fun t => ?_
            show wt' (f t.1.1) (f t.1.2.1) (f t.1.2.2) (extT s (OrdTriangle.push hf t)) = _
            rw [hwt, show extT s (OrdTriangle.push hf t) = s t from congrFun (hextT s) t]
          · show wt' _ _ _ (extT s t) = 1
            rw [show extT s t = i₀ from Function.extend_apply' _ _ _ ht']
            exact (ht t ht').1
      · refine ⟨s ∘ OrdTriangle.push hf, funext fun t => ?_⟩
        by_cases h : t ∈ Set.range (OrdTriangle.push hf)
        · obtain ⟨t', rfl⟩ := h
          exact congrFun (hextT _) t'
        · refine (Function.extend_apply' _ _ _ h).trans (Eq.symm ?_)
          by_contra hne'
          exact hne (right_ne_zero_of_mul hs) t ((ht t h).2 _ hne')
    · rw [finprod_comp_eq_of_forall_eq_one _ hiE fun e he' => ?_]
      · refine finprod_congr fun e => ?_
        show de' (f e.1.1) (f e.1.2) (extE ℓ (OrdEdge.push hf e)) = _
        rw [hde, show extE ℓ (OrdEdge.push hf e) = ℓ e from congrFun (hextE ℓ) e]
      · show de' _ _ (extE ℓ e) = 1
        rw [show extE ℓ e = j₀ from Function.extend_apply' _ _ _ he']
        exact (he e he').1
  · refine ⟨ℓ ∘ OrdEdge.push hf, funext fun e => ?_⟩
    by_cases h : e ∈ Set.range (OrdEdge.push hf)
    · obtain ⟨e', rfl⟩ := h
      exact congrFun (hextE _) e'
    · refine (Function.extend_apply' _ _ _ h).trans (Eq.symm ?_)
      by_contra hne'
      exact hne (right_ne_zero_of_mul hℓ) e ((he e h).2 _ hne')

/-- **Renaming along an embedding onto the simplices.**  If every simplex of `M` is the image of
one of `K`, the positional sums with matching weights agree. -/
theorem positionalSum_eq_of_forall_exists_image (hf : IsOrdEmbedding f K M)
    (hsurj : ∀ t ∈ M.faces, ∃ s ∈ K.faces, s.image f = t)
    {gp gn : TetWeights k J I₀} {P : Set (Fin 4 → V)} {P' : Set (Fin 4 → W)}
    {de : V → V → J → k} {de' : W → W → J → k}
    {wt : V → V → V → I₀ → k} {wt' : W → W → W → I₀ → k}
    (hP : ∀ σ : K.OrdTetrahedron, f ∘ σ.toFun ∈ P' ↔ σ.toFun ∈ P)
    (hde : ∀ e : K.OrdEdge, de' (f e.1.1) (f e.1.2) = de e.1.1 e.1.2)
    (hwt : ∀ t : K.OrdTriangle,
      wt' (f t.1.1) (f t.1.2.1) (f t.1.2.2) = wt t.1.1 t.1.2.1 t.1.2.2) :
    positionalSum gp gn ∅ de' wt' M P' = positionalSum gp gn ∅ de wt K P := by
  let eE : K.OrdEdge ≃ M.OrdEdge := Equiv.ofBijective _ ⟨OrdEdge.push_injective hf, fun e =>
    let ⟨_, hs, h⟩ := hsurj _ e.2.2
    hf.exists_push_edge e hs h⟩
  let eT : K.OrdTriangle ≃ M.OrdTriangle :=
    Equiv.ofBijective _ ⟨OrdTriangle.push_injective hf, fun t =>
      let ⟨_, hs, h⟩ := hsurj _ t.2.2.2
      hf.exists_push_triangle t hs h⟩
  let eS : K.OrdTetrahedron ≃ M.OrdTetrahedron :=
    Equiv.ofBijective _ ⟨OrdTetrahedron.push_injective hf, fun σ =>
      let ⟨_, hs, h⟩ := hsurj _ σ.2.2.2.2
      hf.exists_push_tetrahedron σ hs h⟩
  unfold positionalSum
  rw [← finsum_comp_equiv (eE.arrowCongr (Equiv.refl J))]
  refine finsum_congr fun ℓ => ?_
  have hℓ : (eE.arrowCongr (Equiv.refl J) ℓ) ∘ OrdEdge.push hf = ℓ :=
    funext fun e => congrArg ℓ (eE.symm_apply_apply e)
  refine congrArg₂ (· * ·) ?_ ?_
  · rw [← finsum_comp_equiv (eT.arrowCongr (Equiv.refl I₀))]
    refine finsum_congr fun s => ?_
    have hs : (eT.arrowCongr (Equiv.refl I₀) s) ∘ OrdTriangle.push hf = s :=
      funext fun t => congrArg s (eT.symm_apply_apply t)
    refine congrArg₂ (· * ·) ?_ ?_
    · rw [← finprod_comp_equiv eS]
      refine finprod_congr fun σ => ?_
      simp only [Set.mem_empty_iff_false, exists_false, if_false]
      exact (tetScalar_push hf (hP σ) _ _).trans (by rw [hℓ, hs])
    · rw [← finprod_comp_equiv eT]
      refine finprod_congr fun t => ?_
      exact (congrFun (hwt t) _).trans (congrArg _ (congrFun hs t))
  · rw [← finprod_comp_equiv eE]
    exact finprod_congr fun e => (congrFun (hde e) _).trans (congrArg _ (congrFun hℓ e))

end StateSum
