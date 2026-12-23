import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.BoxUnions
import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.ChartDiscs
import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.DiscsCoverSifted
import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.DiscsInUnion
import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.DiscsRestrict
import Canon.Other.Proofs.Lemmas.HigherCategory.Nerve.Contraction

/-!
# The discs over a framed manifold are sifted

Inside the image of embedded discs the unions of boxes are closed under meets, hold every finite
set of points, and are themselves images of discs, over which the discs have a cofinal diagonal
over little discs. The open subsets inside images of discs cover any manifold in the same way. So
the diagonal of the discs over a manifold is cofinal.

## Main results

* `Canon.isDiagonalEquivalence_discsOverForget`
* `Canon.isSifted_discsOver`

See more: Lurie, *Higher algebra*, Section 5.5.2.
-/

open CategoryTheory Opposite Simplicial Limits TopologicalSpace Set
open Canon.FramedEmbeddingFamily (base)

universe u

namespace Canon

variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : FramedSubmanifold n E}

namespace DiscsAndOpens

/-- The diagonal of the discs in an open subset is cofinal over little discs if this holds for a
class of smaller open subsets closed under meets with finitely many points in one of them. -/
theorem isDiagonalEquivalence_of_meetClosed {U : Opens M.carrier} (G : Opens M.carrier → Prop)
    (hG : ∀ V, G V → V ≤ U) (hinf : ∀ V V', G V → G V' → G (V ⊓ V'))
    (hfin : ∀ P : Set M.carrier, P.Finite → P ⊆ U → ∃ V, G V ∧ P ⊆ V)
    (hD : ∀ V, G V → SSet.IsDiagonalEquivalence (discsOverForget (M.restrictOpen V))) :
    SSet.IsDiagonalEquivalence (discsOverForget (M.restrictOpen U)) := by
  let W : {V // G V} ⥤ Opens M.carrier := (Subtype.mono_coe G).functor
  refine isDiagonalEquivalence_of_cover W (fun V ↦ hG _ V.2) (fun P hP hPU ↦ ?_)
    (fun P ⟨V₀, hV₀⟩ ↦ ?_) fun V ↦ hD _ V.2
  · obtain ⟨V, hV, hPV⟩ := hfin P hP hPU
    exact ⟨⟨V, hV⟩, hPV⟩
  · let Q : ObjectProperty {V // G V} := fun V ↦ P ⊆ W.obj V
    let r : Q.FullSubcategory → Q.FullSubcategory := fun V ↦
      ⟨⟨V.obj.1 ⊓ V₀.1, hinf _ _ V.obj.2 V₀.2⟩, fun p hp ↦ ⟨V.property hp, hV₀ hp⟩⟩
    exact isWeakEquivalence_terminalFrom_nerve_of_subsingleton r ⟨V₀, hV₀⟩
      (fun X Y ↦ ⟨fun f g ↦ ObjectProperty.hom_ext _ (Subsingleton.elim _ _)⟩)
      (fun V ↦ ⟨ObjectProperty.homMk (homOfLE (show (r V).obj.1 ≤ V.obj.1 from inf_le_left))⟩)
      (fun V ↦ ⟨ObjectProperty.homMk (homOfLE (show (r V).obj.1 ≤ V₀.1 from inf_le_right))⟩)
      fun {V V'} f ↦ ⟨ObjectProperty.homMk (homOfLE
        (show (r V).obj.1 ≤ (r V').obj.1 from inf_le_inf_right V₀.1 f.hom.le))⟩

/-- The diagonal of the discs in the image of a framed embedding of discs is cofinal over little
discs. -/
theorem isDiagonalEquivalence_of_range_eq {U : Opens M.carrier} {c : ℕ}
    (j : FramedEmbeddingFamily M c 0)
    (hj : range (fun p : Fin c × Disc n ↦ j.toFun p.1 p.2 base) = U) :
    SSet.IsDiagonalEquivalence (discsOverForget (M.restrictOpen U)) := by
  have hU : ∀ i x s, j.toFun i x s ∈ U := fun i x s ↦ hj.le
    ⟨(i, x), congrArg (j.toFun i x) (Subsingleton.elim (α := stdSimplex ℝ (Fin 1)) _ _)⟩
  refine DiscCone.isDiagonalEquivalence_of_surjective _ (j.intoOpen hU) fun p ↦ ?_
  obtain ⟨q, hq, e⟩ := p.2
  obtain ⟨a, ha⟩ := hj.ge hq
  exact ⟨a, Subtype.ext ((congrArg Subtype.val ha).trans e)⟩

/-- The diagonal of the discs in an open subset of an image of discs is cofinal over little
discs. -/
theorem isDiagonalEquivalence_of_subset_range {U : Opens M.carrier} {c : ℕ}
    (j : FramedEmbeddingFamily M c 0)
    (hU : (U : Set M.carrier) ⊆ range fun p : Fin c × Disc n ↦ j.toFun p.1 p.2 base) :
    SSet.IsDiagonalEquivalence (discsOverForget (M.restrictOpen U)) := by
  refine isDiagonalEquivalence_of_meetClosed
    (fun V ↦ V ≤ U ∧ FramedEmbeddingFamily.IsBoxUnion j (V : Set M.carrier)) (fun V hV ↦ hV.1)
    (fun V V' h h' ↦ ⟨inf_le_left.trans h.1, h.2.inter h'.2⟩) (fun P hP hPU ↦ ?_) fun V hV ↦ ?_
  · obtain ⟨W, hW, hWU, hPW⟩ :=
      FramedEmbeddingFamily.exists_isBoxUnion_of_finite j U.2 hP hPU (hPU.trans hU)
    exact ⟨⟨W, hW.isOpen⟩, ⟨hWU, hW⟩, hPW⟩
  · obtain ⟨m, j', hj'⟩ := hV.2.exists_range_eq
    exact isDiagonalEquivalence_of_range_eq j' hj'

/-- The diagonal of the discs in an open subset is cofinal over little discs. -/
theorem isDiagonalEquivalence_restrictOpen (U : Opens M.carrier) :
    SSet.IsDiagonalEquivalence (discsOverForget (M.restrictOpen U)) := by
  refine isDiagonalEquivalence_of_meetClosed
    (fun V ↦ V ≤ U ∧ ∃ (c : ℕ) (j : FramedEmbeddingFamily M c 0),
      (V : Set M.carrier) ⊆ range fun p : Fin c × Disc n ↦ j.toFun p.1 p.2 base)
    (fun V hV ↦ hV.1)
    (fun V V' h ⟨_, _⟩ ↦ ⟨inf_le_left.trans h.1, h.2.imp fun c ↦ Exists.imp fun j hj ↦
      (show ((V ⊓ V' : Opens M.carrier) : Set M.carrier) ⊆ V from inter_subset_left).trans hj⟩)
    (fun P hP hPU ↦ ?_) fun V ⟨_, c, j, hj⟩ ↦ isDiagonalEquivalence_of_subset_range j hj
  obtain ⟨m, j, hj, hPj⟩ := FramedEmbeddingFamily.exists_range_subset_of_finite U.2 hP hPU
  refine ⟨⟨_, FramedEmbeddingFamily.isOpen_range_toFun j⟩,
    ⟨range_subset_iff.2 fun p ↦ hj _ _ _, m, j, subset_rfl⟩, hPj.trans ?_⟩
  exact range_subset_iff.2 fun i ↦ ⟨(i, _), rfl⟩

end DiscsAndOpens

/-- The diagonal of the discs over a framed manifold is cofinal over little discs. -/
theorem isDiagonalEquivalence_discsOverForget (M : FramedSubmanifold n E) :
    SSet.IsDiagonalEquivalence (discsOverForget M) :=
  (DiscsAndOpens.isDiagonalEquivalence_restrictOpen ⊤).of_iso (discsOverTopIso M)
    (discsOverTopIso_hom_discsOverForget M)

/-- **Discs over a framed manifold are sifted.** -/
theorem isSifted_discsOver (M : FramedSubmanifold n E) :
    SSet.IsSifted_o (SSet.uliftFunctor.{u, 0}.obj (discsOver M)) := by
  obtain ⟨m, j, -⟩ := FramedEmbeddingFamily.exists_range_subset_of_finite (M := M) isOpen_univ
    finite_empty (empty_subset _)
  obtain ⟨k, -⟩ := DiscCone.exists_rightAnodyne_point j
  exact (isDiagonalEquivalence_discsOverForget M).isSifted (isRightFibration_discsOverForget M)
    ⟨(SSet.yonedaEquiv k).1⟩

end Canon
