import Canon.Lemmas.StatementNotions.AmpleGenerator.TrivialBundle

/-!
# Infinitely many points

On the disjoint union of countably many copies of `Spec k` every line bundle is trivial. It is not
quasi-compact.

## Main definitions

* `StatementNotions.manyPoints`: the disjoint union, with `StatementNotions.firstPoint`.
-/

noncomputable section

open CategoryTheory Limits AlgebraicGeometry StackModule

namespace StatementNotions

open Scheme.Modules hiding pullback

variable (k : Type) [Field k]

/-- The disjoint union of countably many copies of the point. -/
def manyPoints : Over (Spec (CommRingCat.of k)) :=
  Over.mk (Sigma.desc fun _ : ℕ => 𝟙 (Spec (CommRingCat.of k)))

/-- The first of the points. -/
def firstPoint : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ manyPoints k :=
  Over.homMk (Sigma.ι (fun _ : ℕ => Spec (CommRingCat.of k)) 0) (Sigma.ι_desc _ _)

/-- The first point is an open subscheme. -/
instance : IsOpenImmersion (firstPoint k).left :=
  inferInstanceAs (IsOpenImmersion (Sigma.ι (fun _ : ℕ => Spec (CommRingCat.of k)) 0))

/-- The first point is a subscheme. -/
instance : Mono (firstPoint k) :=
  Over.mono_of_mono_left _

/-- The disjoint union is not empty. -/
instance : Nonempty (manyPoints k).left :=
  ⟨(firstPoint k).left (default : Spec (CommRingCat.of k))⟩

/-- The disjoint union is not quasi-compact. -/
theorem not_compactSpace_manyPoints : ¬ CompactSpace (manyPoints k).left := fun h => by
  have : CompactSpace ↥(∐ fun _ : ℕ => Spec (CommRingCat.of k)) := h
  have : CompactSpace (Σ _ : ℕ, Spec (CommRingCat.of k)) :=
    (sigmaMk fun _ : ℕ => Spec (CommRingCat.of k)).symm.compactSpace
  have hs : Function.Surjective (Sigma.fst : (Σ _ : ℕ, Spec (CommRingCat.of k)) → ℕ) :=
    fun n => ⟨⟨n, default⟩, rfl⟩
  exact not_compactSpace_iff.2 inferInstance
    (hs.compactSpace (continuous_sigma fun _ => continuous_const))

/-- Every line bundle on the disjoint union is trivial. -/
instance : Subsingleton (manyPoints k).left.LineClass := by
  suffices h : ∀ c : (manyPoints k).left.LineClass, c = 1 from ⟨fun a b => (h a).trans (h b).symm⟩
  intro c
  obtain ⟨N, hN, rfl⟩ := Scheme.LineClass.mk_surjective c
  let i (n : ℕ) : Spec (CommRingCat.of k) ⟶ (manyPoints k).left :=
    Sigma.ι (fun _ : ℕ => Spec (CommRingCat.of k)) n
  have (n : ℕ) : IsOpenImmersion (i n) :=
    inferInstanceAs (IsOpenImmersion (Sigma.ι (fun _ : ℕ => Spec (CommRingCat.of k)) n))
  choose U hU e he using fun n => hN.exists_isGenerator (i n default)
  have hV (n : ℕ) : (i n).opensRange ≤ U n := by
    rintro _ ⟨y, rfl⟩
    exact Subsingleton.elim y default ▸ hU n
  refine Scheme.LineClass.mk_eq_one_iff.2 (existsUnique_iso_of_generators
    (V := fun n => (i n).opensRange) (top_le_iff.1 fun x _ => ?_) (fun n => (he n).res (hV n))
    (fun _ => isGenerator_one _) fun n m x hx => ?_).exists.nonempty
  · obtain ⟨⟨n, y⟩, rfl⟩ := (sigmaMk fun _ : ℕ => Spec (CommRingCat.of k)).surjective x
    exact TopologicalSpace.Opens.mem_iSup.2
      ⟨n, y, (sigmaMk_mk (fun _ : ℕ => Spec (CommRingCat.of k)) n y).symm⟩
  · obtain rfl : n = m := by
      by_contra h
      exact (disjoint_opensRange_sigmaι (fun _ : ℕ => Spec (CommRingCat.of k)) n m h).le_bot hx
    exact ⟨_, le_rfl, 1, hx, (one_smul _ _).symm, (one_smul _ _).symm⟩

end StatementNotions

end
