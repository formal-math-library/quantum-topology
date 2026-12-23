import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.Additivity.UnitPointing
import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.BoxDiscs
import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.DiscEdge
import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.PointCylinder
import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.SubDiscs
import Canon.Other.Proofs.Lemmas.HigherCategory.CoherentEdge
import Canon.Other.Proofs.Lemmas.HigherCategory.NerveSection.IsoArrow

/-!
# Chiral homology on small boxes over the point

A chiral homology extension on the manifold of the point sends the map of a small grid of discs
into its boxes to an equivalence: after projecting onto one box it is the map of one disc into an
open subset which is the image of a disc.

## Main results

* `Canon.SmallGrid.isEquivalenceEdge_discsToBoxes`
-/

open CategoryTheory Opposite Simplicial Set

universe u

namespace Canon

/-- The edge of an arrow of the underlying category is the edge of its vertex of maps. -/
theorem CoherentInclusion.ofUnderlying_ofNerve_mk₁ {C : Type} [EnrichedCategory SSet.{0} C]
    {X Y : ForgetEnrichment SSet.{0} C} (f : X ⟶ Y) :
    (CoherentInclusion.ofUnderlying C).ofNerve.app (op ⦋1⦌) (ComposableArrows.mk₁ f) =
      coherentEdge ((CoherentInclusion.ofUnderlying C).map f (op ⦋0⦌)) :=
  edge_ext rfl rfl (HEq.trans HEq.rfl (heq_of_eq (edgeMap_coherentEdge _).symm))

namespace SmallGrid

open Bordism

variable {n : ℕ}

/-- A box of a small grid over the point, as an open subset. -/
noncomputable abbrev boxOpen (X : SmallGrid n) (β : Fin (∏ i, (X.index i).len)) :
    TopologicalSpace.Opens (pointManifold n).carrier :=
  ((CutBoxes.pieces (pointManifold n) (MultiSimplex.zero n)
    (unitGrid (fun i ↦ (MultiSimplex.zero n i).len) 0)).obj X.toBoxes).member β

theorem eq_of_proj_eq_some {m : ℕ} {β i : Fin m} {j : Fin 1}
    (h : (SegalGamma.proj m β).toFun i = some j) : i = β := by
  by_contra hne
  simp [SegalGamma.proj, hne] at h

/-- The map of the tuple of boxes onto one of them. -/
noncomputable def projBox (X : SmallGrid n) (β : Fin (∏ i, (X.index i).len)) :
    (CutBoxes.pieces (pointManifold n) (MultiSimplex.zero n)
      (unitGrid (fun i ↦ (MultiSimplex.zero n i).len) 0)).obj X.toBoxes ⟶
        OpenTuple.one (X.boxOpen β) :=
  ⟨SegalGamma.proj _ β, fun i j h ↦ by
      obtain rfl := eq_of_proj_eq_some h
      exact le_rfl,
    fun i i' j hne h h' ↦
      absurd ((eq_of_proj_eq_some h).trans (eq_of_proj_eq_some h').symm) hne⟩

theorem isInjOff_proj (m : ℕ) (β : Fin m) : SegalGamma.IsInjOff (SegalGamma.proj m β) :=
  fun i i' hi h ↦ by
    by_cases h₁ : i = β <;> by_cases h₂ : i' = β <;>
      simp_all [SegalGamma.proj]

theorem isInert_proj (m : ℕ) (β : Fin m) : SegalGamma.IsInert (SegalGamma.proj m β) := fun j ↦ by
  refine ⟨β, ?_, fun i h ↦ ?_⟩
  · simp [SegalGamma.proj, Subsingleton.elim (α := Fin 1) j 0]
  · by_contra hi
    simp [SegalGamma.proj, hi] at h

/-- The disc in a box as one disc in that box. -/
noncomputable def discInBox (X : SmallGrid n) (β : Fin (∏ i, (X.index i).len)) (l : ℕ) :
    DiscsInOpens (pointManifold n) (SegalGamma.mk 1) (OpenTuple.one (X.boxOpen β)) l where
  map := 𝟙 _
  disc _ _ := X.boxedDisc β l
  inside _ _ _ _ x s := boxedDisc_mem_box X β x s
  disjoint a b _ _ h _ _ _ _ := absurd (Subsingleton.elim (α := Fin 1) a b) h

/-- Projecting the discs in their boxes onto one box is forgetting all discs but its one. -/
theorem discsInBoxes_postcomp_projBox (X : SmallGrid n) (β : Fin (∏ i, (X.index i).len)) (l : ℕ) :
    (X.discInBox β l).precomp
        (RectilinearFamily.ofMap n (SegalGamma.proj _ β) (isInjOff_proj _ β) l) =
      (X.discsInBoxes l).postcomp (X.projBox β) := by
  refine DiscsInOpens.ext ((Category.comp_id _).trans (Category.id_comp _).symm) fun i h₁ h₂ ↦ ?_
  have hi : i = β := by
    by_contra hne
    refine h₂ ?_
    show (some i).bind (SegalGamma.proj _ β).toFun = none
    simp [SegalGamma.proj, hne]
  subst hi
  exact FramedEmbeddingFamily.precomp_id (X := SegalGamma.mk 1) _

/-- Each box of a small grid is the image of a disc. -/
theorem exists_range_eq_boxOpen (X : SmallGrid n) (β : Fin (∏ i, (X.index i).len)) :
    ∃ j : FramedEmbeddingFamily (pointManifold n) 1 0,
      range (fun x : Disc n ↦ j.toFun (0 : Fin 1) x FramedEmbeddingFamily.base) =
        (X.boxOpen β : Set (pointManifold n).carrier) := by
  let c : Fin n → ℝ := fun i ↦ X.coord i (finPiFinEquiv.symm β i)
  let R : ℝ := (n + 1) * X.side
  have hR : 0 < R := X.radius_pos
  have hb : BallDiscs.box (fun i ↦ c i - R) (fun i ↦ c i + R) ⊆
      Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 := fun y hy ↦ by
    rw [mem_ball_zero_iff]
    refine lt_of_le_of_lt (norm_le_sum.trans (Finset.sum_le_sum
      (g := fun _ ↦ 1 / (n + 1 : ℝ)) fun i _ ↦ ?_)) ?_
    · have h := X.small i (finPiFinEquiv.symm β i)
      have h₁ := neg_abs_le (c i)
      have h₂ := le_abs_self (c i)
      exact abs_le.2 ⟨by linarith [(hy i).1], by linarith [(hy i).2]⟩
    · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one_div,
        div_lt_one (by positivity)]
      linarith
  obtain ⟨j, hj⟩ := (pointDisc (PBordFr.point n).family.isBordismFamily_total
      0).exists_range_eq_boxes
    (m := 1) (fun _ ↦ 0) (fun _ i ↦ c i - R) (fun _ i ↦ c i + R) (fun _ i ↦ by linarith)
    (fun _ ↦ hb) (fun a a' h ↦ absurd (Subsingleton.elim a a') h)
  refine ⟨j, Eq.trans ?_ (hj.trans ?_)⟩
  · refine subset_antisymm ?_ ?_
    · rintro _ ⟨x, rfl⟩
      exact ⟨(0, x), rfl⟩
    · rintro _ ⟨⟨a, x⟩, rfl⟩
      exact ⟨x, by rw [Subsingleton.elim (0 : Fin 1) a]⟩
  · rw [iUnion_const]
    refine subset_antisymm ?_ ?_
    · rintro _ ⟨y, hy, rfl⟩ i
      have h₁ := (hy i).1
      have h₂ := (hy i).2
      exact ⟨show (1 + c i - R) / 2 < (1 + y.1 i) / 2 by linarith,
        show (1 + y.1 i) / 2 < (1 + c i + R) / 2 by linarith⟩
    · intro p hp
      have hp' : ∀ i, (1 + c i - R) / 2 < p.1.2 i ∧ p.1.2 i < (1 + c i + R) / 2 := hp
      let y : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i ↦ 2 * p.1.2 i - 1
      have hy : y ∈ BallDiscs.box (fun i ↦ c i - R) (fun i ↦ c i + R) := fun i ↦
        ⟨show c i - R < 2 * p.1.2 i - 1 by linarith [(hp' i).1],
          show 2 * p.1.2 i - 1 < c i + R by linarith [(hp' i).2]⟩
      refine ⟨⟨y, hb hy⟩, hy, Subtype.ext (Prod.ext
        ((mem_thickenedManifold_point _ p.1).1 p.2).1.symm (funext fun i ↦ ?_))⟩
      show (1 + (2 * p.1.2 i - 1)) / 2 = p.1.2 i
      ring

variable {S : SymmetricMonoidalQuasicategory.{u}} {D : DiscAlgebra n S}
  {H : NerveSection (DiscsAndOpens.toGamma (pointManifold n)).toNerve S.diagram}

/-- The values of a section among discs and open subsets at the arrows of the underlying
category. -/
noncomputable abbrev underlyingSection
    (H : NerveSection (DiscsAndOpens.toGamma (pointManifold n)).toNerve S.diagram) :
    NerveSection (nerveMap (DiscsAndOpens.toGamma (pointManifold n)).underlying) S.diagram :=
  H.pullback (CoherentInclusion.ofUnderlying (DiscsAndOpens (pointManifold n))).ofNerve

/-- A chiral homology extension sends the discs of a small grid in their boxes to an
equivalence. -/
theorem isEquivalenceEdge_discsToBoxes
    (hH : D.IsChiralHomologyExtension (pointManifold n) H)
    (X : SmallGrid n) :
    SSet.IsEquivalenceEdge_o (SSet.Edge.mk'
      ((underlyingSection H).arrowValue ((discsToBoxes n).app X))) := by
  let K := ForgetEnrichment SSet.{0} (DiscsAndOpens (pointManifold n))
  let s := underlyingSection H
  have hF := S.isQuasicategory
  refine S.isEquivalenceEdge_of_proj _ _ fun β ↦ ?_
  let g := (DiscsAndOpens.ofOpens (pointManifold n)).toUnderlying.map (X.projBox β)
  let c : K := (DiscsAndOpens.ofOpens (pointManifold n)).toUnderlying.obj
    (OpenTuple.one (X.boxOpen β))
  let a' : K := ForgetEnrichment.of SSet.{0}
    (DiscsAndOpens.of (M := pointManifold n) (.inl (SegalGamma.mk 1)))
  let f' : a' ⟶ c := ForgetEnrichment.homOf SSet.{0}
    { app := fun L ↦ ↾fun _ ↦ DiscsAndOpensHom.embedding (X.discInBox β L.unop.len)
      naturality := fun _ _ _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ rfl }
  let f₀ : ForgetEnrichment.of SSet.{0} (LittleDiscs.of (n := n)
      (SegalGamma.mk (∏ i, (X.index i).len))) ⟶
      ForgetEnrichment.of SSet.{0} (LittleDiscs.of (n := n) (SegalGamma.mk 1)) :=
    ForgetEnrichment.homOf SSet.{0}
      { app := fun L ↦ ↾fun _ ↦
          RectilinearFamily.ofMap n (SegalGamma.proj _ β) (isInjOff_proj _ β) L.unop.len
        naturality := fun _ _ _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ rfl }
  let g' : (discs n).obj X ⟶ a' := ForgetEnrichment.homOf SSet.{0}
    { app := fun L ↦ ↾fun _ ↦ DiscsAndOpensHom.discs
        (RectilinearFamily.ofMap n (SegalGamma.proj _ β) (isInjOff_proj _ β) L.unop.len)
      naturality := fun _ _ _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ rfl }
  have hcomm : g' ≫ f' = (discsToBoxes n).app X ≫ g :=
    NatTrans.ext (funext fun L ↦ ConcreteCategory.hom_ext _ _ fun _ ↦
      congrArg DiscsAndOpensHom.embedding (discsInBoxes_postcomp_projBox X β L.unop.len))
  have hg : SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (s.arrowValue g)) := by
    have e : (nerveMap (DiscsAndOpens.ofOpens (pointManifold n)).toUnderlying).app (op ⦋1⦌)
        (ComposableArrows.mk₁ (X.projBox β)) = ComposableArrows.mk₁ g :=
      ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
    refine SSet.isEquivalenceEdge_of_edge_eq (e := SSet.Edge.mk' _) ?_
      (hH.inert (ComposableArrows.mk₁ (X.projBox β)) (isInert_proj _ β) fun i j h ↦ ?_)
    · exact eq_of_heq (NerveSection.app_heq s e)
    · exact congrArg ((CutBoxes.pieces (pointManifold n) (MultiSimplex.zero n)
        (unitGrid (fun i ↦ (MultiSimplex.zero n i).len) 0)).obj X.toBoxes).member
        (eq_of_proj_eq_some h)
  have hg' : SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (s.arrowValue g')) := by
    have e : (DiscsAndOpens.inclDiscs (pointManifold n)).app (op ⦋1⦌)
        ((CoherentInclusion.ofUnderlying (LittleDiscs n)).ofNerve.app _ (ComposableArrows.mk₁ f₀)) =
        (CoherentInclusion.ofUnderlying (DiscsAndOpens (pointManifold n))).ofNerve.app (op ⦋1⦌)
          (ComposableArrows.mk₁ g') :=
      edge_ext rfl rfl HEq.rfl
    refine SSet.isEquivalenceEdge_of_edge_eq (e := SSet.Edge.mk' _) ?_
      (D.inert ((CoherentInclusion.ofUnderlying (LittleDiscs n)).ofNerve.app _
        (ComposableArrows.mk₁ f₀)) (isInert_proj _ β))
    exact eq_of_heq ((heq_of_eq (hH.restrict _).symm).trans (NerveSection.app_heq H e))
  have hf' : SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (s.arrowValue f')) := by
    obtain ⟨j, hj⟩ := X.exists_range_eq_boxOpen β
    refine SSet.isEquivalenceEdge_of_edge_eq (e := SSet.Edge.mk' _) ?_
      (hH.isEquivalenceEdge_disc j hj (X.discInBox β 0) rfl)
    exact eq_of_heq (NerveSection.app_heq H (CoherentInclusion.ofUnderlying_ofNerve_mk₁ f').symm)
  exact (s.isEquivalenceEdge_comp_iff_of_right hF _ g hg).2
    ((congrArg (fun q ↦ SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (s.arrowValue q))) hcomm).mp
      ((s.isEquivalenceEdge_comp_iff_of_left hF g' f' hg').1 hf'))

end SmallGrid

end Canon
