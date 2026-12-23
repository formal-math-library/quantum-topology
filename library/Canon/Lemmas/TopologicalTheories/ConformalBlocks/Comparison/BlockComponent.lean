/-
Components along the glueing of two standard spheres at numbered points.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.BlockFrames
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.PairComponent

/-!
# Components of the blocks of standard spheres

When two standard spheres are glued round a block of numbered points, labels which match along
the numberings give components in the tensor product.  A vector with all components zero is zero,
every family of tensors is a family of components, and lifted half turns act on the factors.

## Main results

* `FarTopology.ConformalBlocks.isPairLabelling_block`: the labels correspond.
* `FarTopology.ConformalBlocks.eq_zero_of_components`,
  `FarTopology.ConformalBlocks.exists_forall_components`: the coordinates of any family of labels.
-/

noncomputable section

open CategoryTheory BordismB BordismB.MarkedSurface
open ModularFunctor (LabelSet)
open scoped TensorProduct DirectSum Manifold ContDiff

namespace FarTopology.ConformalBlocks

variable {Λ : Type} [LabelSet Λ]

section Block

variable {m n : ℕ} {c : BlockMap m n} {G : BlockGlueing m n c}

/-- **The labels of a block correspond**: those of the two pieces in their order, dual at the
glued points. -/
theorem isPairLabelling_block (hG : IsBlockNumbered G) (l₁ : Fin (m + 1) → Λ)
    (l₂ : Fin (n + 1) → Λ) (l : Fin (m + n) → Λ)
    (hd : l₂ 0 = LabelSet.dual (l₁ (Fin.last m)))
    (hl : ∀ j : Fin m, l (Fin.castAdd n j) = l₁ j.castSucc)
    (hr : ∀ j : Fin n, l (Fin.natAdd m j) = l₂ j.succ) :
    IsPairLabelling (A := standardLabeled l₁) (B := standardLabeled l₂) (Z := standardLabeled l)
      (a := standardNumbering (m + 1) (Fin.last m)) (b := standardNumbering (n + 1) 0) G := by
  intro x
  by_cases hp : x = sumInl _ _ (standardNumbering (m + 1) (Fin.last m))
  · subst hp
    exact (G.label_left _ _).trans rfl
  by_cases hq : x = sumInr _ _ (standardNumbering (n + 1) 0)
  · subst hq
    refine (G.label_right _ _).trans ?_
    rw [standardLabeled_label]
    exact hd.symm.trans (standardLabeled_label l₂ 0).symm
  obtain ⟨y, hy, -⟩ := G.existsUnique_collapse_eq x hp hq
  refine (G.label_collapse (standardLabeled l).label _ y x hy).trans ?_
  obtain ⟨j, rfl⟩ := (standardNumbering (m + n)).surjective y
  rw [standardLabeled_label]
  refine Fin.addCases (fun i hy => ?_) (fun i hy => ?_) j hy
  · obtain rfl : x = sumInl _ _ (standardNumbering (m + 1) i.castSucc) :=
      Subtype.ext (hy.symm.trans (hG.1 i))
    exact (hl i).trans (standardLabeled_label l₁ i.castSucc).symm
  · obtain rfl : x = sumInr _ _ (standardNumbering (n + 1) i.succ) :=
      Subtype.ext (hy.symm.trans (hG.2 i))
    exact (hr i).trans (standardLabeled_label l₂ i.succ).symm

end Block

variable [Finite Λ] {V : BordismB.ModularFunctor Λ}

section Family

variable {S T : MarkedSurface} {Z : Labeled Λ} {p : S.points} {q : T.points}
  {c : Module.RaySpace (TangentSpace (𝓡 2) (sumInl S T p : (S.union T).surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (sumInr S T q : (S.union T).surface.carrier))}
  {G : (S.union T).Glueing (sumInl _ _ p) (sumInr _ _ q) c Z.toMarkedSurface}
  (lA : Λ → S.points → Λ) (lB : Λ → T.points → Λ)
  (h : ∀ μ, IsPairLabelling (A := Labeled.mk S (lA μ)) (B := Labeled.mk T (lB μ)) (Z := Z)
    (a := p) (b := q) G)
  (hp : ∀ μ, lA μ p = μ)

include hp in
/-- **The components of a family of labels are coordinates**: a vector with no component is zero. -/
theorem eq_zero_of_components {x : V.obj Z} (hx : ∀ μ, pairComponent V (h μ) x = 0) : x = 0 := by
  refine (V.glueIso G Z.label).map_eq_zero_iff.1 (DFinsupp.ext fun μ => ?_)
  have h' := (map_pairHom_eq_zero_iff (h μ) _).1
    ((pairComponent_apply V (h μ) x).symm.trans (hx μ))
  have e : (Labeled.mk S (lA μ)).label p = μ := hp μ
  revert h'
  generalize (Labeled.mk S (lA μ)).label p = ν at e ⊢
  subst e
  exact id

include hp in
/-- An embedded tensor has no component at another member of the family. -/
theorem pairComponent_pairEmbedding_family {μ ν : Λ} (hne : μ ≠ ν)
    (y : V.obj (Labeled.mk S (lA ν)) ⊗[ℂ] V.obj (Labeled.mk T (lB ν))) :
    pairComponent V (h μ) (pairEmbedding V (h ν) y) = 0 := by
  classical
  refine (pairComponent_apply V (h μ) _).trans ((map_pairHom_eq_zero_iff (h μ) _).2 ?_)
  refine (congrArg (fun w => w ((Labeled.mk S (lA μ)).label p))
    ((V.glueIso G Z.label).apply_symm_apply _)).trans ?_
  rw [LinearMap.comp_apply, DirectSum.lof_eq_of]
  exact DirectSum.of_eq_of_ne _ _ _ fun e => hne.symm ((hp ν).symm.trans (e.symm.trans (hp μ)))

include hp in
/-- **Every family of tensors is a family of components.** -/
theorem exists_forall_components
    (y : ∀ μ, V.obj (Labeled.mk S (lA μ)) ⊗[ℂ] V.obj (Labeled.mk T (lB μ))) :
    ∃ z : V.obj Z, ∀ μ, pairComponent V (h μ) z = y μ := by
  classical
  have := Fintype.ofFinite Λ
  refine ⟨∑ μ, pairEmbedding V (h μ) (y μ), fun μ => ?_⟩
  rw [map_sum, Finset.sum_eq_single μ (fun ν _ hν => ?_)
    (fun hμ => absurd (Finset.mem_univ μ) hμ)]
  · exact pairComponent_pairEmbedding (h μ) (y μ)
  · exact pairComponent_pairEmbedding_family lA lB h hp hν.symm (y ν)

end Family

end FarTopology.ConformalBlocks
