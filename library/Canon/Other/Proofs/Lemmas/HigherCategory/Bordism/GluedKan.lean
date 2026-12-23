import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.HornRetraction

/-!
# Simplicial sets of families which glue are Kan complexes

A simplicial set whose simplices are known by their values at the points of the topological
simplices and glue along finite closed covers, when any two of the given simplices share a value,
is a Kan complex: a horn is filled by pulling back along the retraction of the simplex onto it.

## Main results

* `Canon.kanComplex_of_glue`
-/

open CategoryTheory Opposite Simplicial

namespace Canon

/-- A simplicial set of families known by their values which glue is a Kan complex. -/
theorem kanComplex_of_glue {X : SSet.{0}}
    (value : ∀ {l : ℕ}, X _⦋l⦌ → TopologicalSimplex l → X _⦋0⦌)
    (value_map : ∀ {q l : ℕ} (g : ⦋q⦌ ⟶ ⦋l⦌) (x : X _⦋l⦌) (s : TopologicalSimplex q),
      value (X.map g.op x) s = value x (TopologicalSimplex.map g s))
    (ext : ∀ {l : ℕ} {x y : X _⦋l⦌}, (∀ s, value x s = value y s) → x = y)
    (glue : ∀ {l l' : ℕ} {ι : Type} [Finite ι] {C : ι → Set (TopologicalSimplex l')},
      (∀ j, IsClosed (C j)) → (∀ x, ∃ j, x ∈ C j) →
      ∀ (r : ∀ j, C(C j, TopologicalSimplex l)) (σ : ι → X _⦋l⦌),
        (∀ j j', ∃ a b, value (σ j) a = value (σ j') b) →
        (∀ j j' x (h : x ∈ C j) (h' : x ∈ C j'),
          value (σ j) (r j ⟨x, h⟩) = value (σ j') (r j' ⟨x, h'⟩)) →
        ∃ τ : X _⦋l'⦌, ∀ j (x : C j), value τ x.1 = value (σ j) (r j x)) :
    SSet.KanComplex X := by
  refine SSet.KanComplex.iff.2 fun l i f hf ↦ ?_
  let σ : {j // j ≠ i} → X _⦋l⦌ := fun j ↦ SSet.yonedaEquiv (f j.1 j.2)
  have hσ : ∀ (j k : {j // j ≠ i}) a b, TopologicalSimplex.map (SimplexCategory.δ j.1) a =
      TopologicalSimplex.map (SimplexCategory.δ k.1) b → value (σ j) a = value (σ k) b :=
    horn_face_agree hf (fun x a y b ↦ value x a = value y b) (fun _ _ ↦ rfl)
      (fun _ _ _ _ ↦ Eq.symm) fun q _ x x' g g' he c ↦ by rw [← value_map, he, value_map]
  obtain ⟨C, r, hC, hcov, hface, hov⟩ := TopologicalSimplex.exists_hornRetraction i
  have hcommon : ∀ j k, ∃ a b, value (σ j) a = value (σ k) b := fun j k ↦ by
    obtain ⟨a, ha⟩ := TopologicalSimplex.exists_map_δ_eq j.1 (stdSimplex.vertex i)
      (by simp [j.2])
    obtain ⟨b, hb⟩ := TopologicalSimplex.exists_map_δ_eq k.1 (stdSimplex.vertex i)
      (by simp [k.2])
    exact ⟨a, b, hσ j k a b (ha.trans hb.symm)⟩
  obtain ⟨τ, hτ⟩ := glue hC hcov r σ hcommon fun j k x h h' ↦ hσ j k _ _ (hov j k x h h')
  refine ⟨SSet.yonedaEquiv.symm τ, fun j hj ↦ SSet.yonedaEquiv.injective ?_⟩
  refine (SSet.stdSimplex.yonedaEquiv_δ_comp _ _).trans ?_
  refine (congrArg _ (SSet.yonedaEquiv.apply_symm_apply _)).trans ?_
  refine ext fun u ↦ ?_
  obtain ⟨hu, hr⟩ := hface ⟨j, hj⟩ u
  refine (value_map (SimplexCategory.δ j) τ u).trans ?_
  exact (hτ ⟨j, hj⟩ ⟨_, hu⟩).trans (congrArg (value (σ ⟨j, hj⟩)) hr)

end Canon
