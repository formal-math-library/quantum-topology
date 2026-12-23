import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.UpperTimeChange

/-!
# Paths of framed bordisms from changes of the upper times

A change of the upper times along which a framed family pulls back restricts along maps of
parameters. A change over the interval of parameters, for a vertex of framed bordisms made constant
there, pulls it back to an edge whose ends are the pullbacks along the two ends of the change.

## Main results

* `Canon.Bordism.IsUpperTimeChange.reindex`: restriction along a map of parameters.
* `Canon.Bordism.StructuredFamily.upperPullback_face`: the ends of such an edge.
-/

open CategoryTheory Set Filter Opposite Simplicial
open scoped Topology

namespace Canon.Bordism

variable {n m : ℕ} {k k' : Fin n → ℕ} {a b : SimplexCategory} {i : Fin n}

/-- Changes of the upper times for a framed family restrict along maps of parameters. -/
theorem IsUpperTimeChange.reindex {σ : StructuredFamily (framingStructure n) m k b}
    {f : (Fin n → ℝ) × TopologicalSimplex b.len → Fin n → ℝ} {J : IntervalGrid k' b.len}
    (h : IsUpperTimeChange f i σ.family.intervals J σ.family.total) (u : a ⟶ b)
    {f' : (Fin n → ℝ) × TopologicalSimplex a.len → Fin n → ℝ} {J' : IntervalGrid k' a.len}
    (hJ : J' = J.reindex (fun _ ↦ OrderHom.id) u)
    (hf : ∀ t s, f' (t, s) = f (t, TopologicalSimplex.map u s)) :
    IsUpperTimeChange f' i (σ.reindex some (fun _ ↦ OrderHom.id) u).family.intervals J'
      (σ.reindex some (fun _ ↦ OrderHom.id) u).family.total := by
  subst hJ
  have hsame := BordismFamily.sameMember_reindex σ.family u
  have hpt : ∀ p : Point n a.len,
      timePoint f (p.1, TopologicalSimplex.map u p.2) =
        ((timePoint f' p).1, TopologicalSimplex.map u (timePoint f' p).2) := fun p ↦ by
    simp [timePoint, timeParam, hf]
  have hmem : ∀ p ∈ timePullback f' (J.reindex (fun _ ↦ OrderHom.id) u)
      (σ.reindex some (fun _ ↦ OrderHom.id) u).family.total,
      (p.1, TopologicalSimplex.map u p.2) ∈ timePullback f J σ.family.total := fun p hp ↦
    ⟨J.mapsTo_box_reindex _ u (x := timeParam p) hp.1,
      hpt p ▸ ((hsame p.2).mem_total_iff _).1 hp.2⟩
  have hVT : ∀ p : Point n a.len,
      verticalTangent (σ.reindex some (fun _ ↦ OrderHom.id) u).family.total (timePoint f' p) =
        verticalTangent σ.family.total (timePoint f (p.1, TopologicalSimplex.map u p.2)) :=
    fun p ↦ ((hsame p.2).verticalTangent_total _).trans (congrArg _ (hpt p).symm)
  have hpull : Continuous fun x : (Fin n → ℝ) × TopologicalSimplex a.len ↦
      (x.1, TopologicalSimplex.map u x.2) :=
    continuous_fst.prodMk ((TopologicalSimplex.map u).continuous.comp continuous_snd)
  exact
    { smooth := by
        rw [show f' = fun x ↦ f (x.1, TopologicalSimplex.map u x.2) from funext fun x ↦ hf x.1 x.2]
        exact (h.smooth.pullback (TopologicalSimplex.map u).continuous).mono (subset_univ _)
      mapsTo := fun x hx ↦ by
        have h' := h.mapsTo (J.mapsTo_box_reindex _ u hx)
        simp only [Prod.map, id] at h'
        rw [← hf] at h'
        exact h'
      apply_of_lt := fun x j hj ↦ (congrFun (hf x.1 x.2) j).trans (h.apply_of_lt _ j hj)
      congr := fun x y hxy hw j hj ↦ by
        simpa [hf] using h.congr (x.1, TopologicalSimplex.map u x.2)
          (y.1, TopologicalSimplex.map u y.2) (by rw [hxy]) hw j hj
      surjects_or_translation := fun p hp ↦ by
        rw [hVT]
        refine (h.surjects_or_translation _ (hmem p hp)).imp id fun ht ↦ ?_
        refine (hpull.continuousAt.eventually (p := fun y ↦
          fibreDeriv f y = ContinuousLinearMap.id ℝ _) ht).mono fun x hx ↦ Eq.trans ?_ hx
        simp [fibreDeriv, hf]
      submersive := fun p hp i' j hij ↦ by
        rw [hVT]
        exact h.submersive _ (hmem p hp) i' j hij }

namespace StructuredFamily

/-- Pullbacks of equal families along equal changes of time are equal. -/
theorem upperPullback_congr {σ σ' : StructuredFamily (framingStructure n) m k a}
    {f f' : (Fin n → ℝ) × TopologicalSimplex a.len → Fin n → ℝ} {J J' : IntervalGrid k' a.len}
    (hσ : σ = σ') (hf : f = f') (hJ : J = J')
    (h : IsUpperTimeChange f i σ.family.intervals J σ.family.total)
    (h' : IsUpperTimeChange f' i σ'.family.intervals J' σ'.family.total) :
    σ.upperPullback f i J h = σ'.upperPullback f' i J' h' := by
  subst hσ hf hJ
  rfl

/-- A pullback of a constant family over the interval restricts to the pullback of the vertex
along the restricted change. -/
theorem upperPullback_face (σ : StructuredFamily (framingStructure n) m k ⦋0⦌)
    (F : (Fin n → ℝ) × TopologicalSimplex (⦋1⦌ : SimplexCategory).len → Fin n → ℝ) (i : Fin n)
    (J : IntervalGrid k' (⦋1⦌ : SimplexCategory).len)
    (h : IsUpperTimeChange F i
      (σ.reindex some (fun _ ↦ OrderHom.id) (SimplexCategory.σ 0)).family.intervals J
      (σ.reindex some (fun _ ↦ OrderHom.id) (SimplexCategory.σ 0)).family.total) (d : Fin 2)
    {f : (Fin n → ℝ) × TopologicalSimplex (⦋0⦌ : SimplexCategory).len → Fin n → ℝ}
    {J' : IntervalGrid k' (⦋0⦌ : SimplexCategory).len}
    (hJ : J' = J.reindex (fun _ ↦ OrderHom.id) (SimplexCategory.δ d))
    (hf : ∀ t s, f (t, s) = F (t, TopologicalSimplex.map (SimplexCategory.δ d) s))
    (h' : IsUpperTimeChange f i σ.family.intervals J' σ.family.total) :
    ((σ.reindex some (fun _ ↦ OrderHom.id) (SimplexCategory.σ 0)).upperPullback F i J h).reindex
        some (fun _ ↦ OrderHom.id) (SimplexCategory.δ d) = σ.upperPullback f i J' h' := by
  refine (upperPullback_reindex _ F i J h some (fun _ ↦ OrderHom.id) (fun _ ↦ OrderHom.id)
    (SimplexCategory.δ d) f J' (h.reindex _ hJ hf) hJ hf).symm.trans
    (upperPullback_congr ?_ rfl rfl _ _)
  rw [reindex_reindex, show SimplexCategory.δ d ≫ SimplexCategory.σ 0 = 𝟙 _ by
    fin_cases d
    · exact SimplexCategory.δ_comp_σ_self
    · exact SimplexCategory.δ_comp_σ_succ]
  exact σ.reindex_id

end StructuredFamily

end Canon.Bordism
